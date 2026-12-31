# Shared by run_bloodshot_colab.sh and run_llm_colab.sh. Source it, set the traps with colab_begin,
# then call colab_job and colab_get. The session is stopped on every exit path, because an idle GPU
# session keeps costing compute units.

COLAB_BIN=${COLAB_BIN:-colab}
GPU=${GPU:-L4}
LIMIT_MIN=${LIMIT_MIN:-60} # hard limit for the remote job
SESSION="mallow-$(tr '[:upper:]' '[:lower:]' <<<"$GPU")-$$"

say() { printf '[%(%H:%M:%S)T] %s\n' -1 "$*"; }
die() { printf 'error: %s\n' "$*" >&2; exit 1; }

# The session file is our own, so this never touches sessions you started. No stdin: a missing
# sign-in then fails at once instead of waiting for a browser code.
colab_cli() { "$COLAB_BIN" --config "$WORK/colab.json" "$@" </dev/null; }

# Runs a long command so that Ctrl-C and SIGTERM are handled at once. Bash would otherwise finish
# the command first, and `timeout` moves it out of reach of the terminal's Ctrl-C.
JOB=
run_job() {
    local rc=0
    "$@" </dev/null &
    JOB=$!
    wait "$JOB" || rc=$?
    JOB=
    return "$rc"
}

colab_begin() {
    case $GPU in
        L4 | A100 | H100) ;;
        T4) die "a T4 cannot load Mallow's PTX, which targets sm_80 (error 218). Use GPU=L4, A100 or H100" ;;
        # The CLI turns a name it does not know into an A100 without asking.
        *) die "GPU must be L4, A100 or H100, not '$GPU'" ;;
    esac
    [[ $LIMIT_MIN =~ ^[1-9][0-9]*$ ]] || die "LIMIT_MIN must be a whole number of minutes"
    command -v "$COLAB_BIN" >/dev/null || die "the Colab CLI is not installed: uv tool install google-colab-cli"
    WORK=$(mktemp -d)
    trap colab_end EXIT
    trap 'exit 130' INT
    trap 'exit 143' TERM
    colab_cli sessions >"$WORK/probe.log" 2>&1 \
        || die "the Colab CLI is not signed in. Run 'colab sessions' in a terminal once, then try again"
}

colab_end() {
    local rc=$? left
    trap - EXIT
    trap '' INT TERM
    [[ -z $JOB ]] || { kill "$JOB" 2>/dev/null; wait "$JOB" 2>/dev/null; } || true
    if [[ -e $WORK/started ]]; then
        say "stopping session $SESSION"
        colab_cli stop -s "$SESSION" >"$WORK/stop.log" 2>&1 || true
        left=$(colab_cli sessions 2>&1) || left=unknown
        if [[ $left != *"No active sessions"* ]]; then
            echo "warning: Colab still reports a session, or could not be asked. It may be another one of yours." >&2
            echo "         Check with 'colab sessions' and https://colab.research.google.com" >&2
        fi
    fi
    rm -rf "$WORK"
    exit "$rc"
}

# colab_job ARCHIVE LOG COMMAND...: starts the session, unpacks ARCHIVE there and runs COMMAND in it.
colab_job() {
    local archive=$1 log=$2
    shift 2
    {
        echo 'set -euo pipefail'
        echo 'mkdir -p /content/job && tar -xzf /content/job.tgz -C /content/job && cd /content/job'
        printf '%q ' "$@"
        echo
    } >"$WORK/job.sh"
    # `colab exec` returns 0 even when the code it ran failed, so the job reports its own exit code.
    cat >"$WORK/run.py" <<'PY'
import subprocess
p = subprocess.Popen(["bash", "/content/job.sh"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
for line in p.stdout:
    print(line, end="", flush=True)
print(f"\nMALLOW_JOB_EXIT={p.wait()}", flush=True)
PY
    say "starting a session with GPU $GPU"
    : >"$WORK/started"
    if ! run_job timeout 600 "$COLAB_BIN" --config "$WORK/colab.json" new -s "$SESSION" --gpu "$GPU" >"$WORK/new.log" 2>&1; then
        tail -n 3 "$WORK/new.log" >&2
        die "no session with GPU $GPU. 'Service Unavailable' means there is none free right now"
    fi
    colab_cli upload -s "$SESSION" "$archive" /content/job.tgz
    colab_cli upload -s "$SESSION" "$WORK/job.sh" /content/job.sh
    say "running the job, at most $LIMIT_MIN minutes"
    : >"$log"
    tail -n +1 -f --pid=$$ "$log" &
    local tail_pid=$!
    run_job timeout "$((LIMIT_MIN * 60))" "$COLAB_BIN" --config "$WORK/colab.json" \
        exec -s "$SESSION" --timeout 0 -f "$WORK/run.py" >"$log" 2>&1 || true
    sleep 1 # let tail print the last lines
    kill "$tail_pid" 2>/dev/null || true
    wait "$tail_pid" 2>/dev/null || true
    grep -q '^MALLOW_JOB_EXIT=0' "$log" || die "the remote job failed or ran out of time. See $log"
}

# colab_get REMOTE LOCAL
colab_get() {
    colab_cli download -s "$SESSION" "$1" "$2"
    [[ -s $2 ]] || die "$1 did not arrive"
}

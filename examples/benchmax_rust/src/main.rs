use mallow_benchmax_rust::{
    active_backend, generate_csv_corpus, scan_csv, scan_csv_rust, words_for_len,
};
use std::hint::black_box;
use std::time::Instant;

const EDGE_LENGTHS: &[usize] = &[
    0, 1, 7, 15, 16, 31, 32, 63, 64, 65, 127, 128, 129, 4096, 1_000_000,
];
const BOOTSTRAP_RESAMPLES: usize = 10_000;
const RNG_SEED: u64 = 0x5EED_BEEF_CAFE_2026;

struct XorShift64(u64);

impl XorShift64 {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
}

fn median(values: &[f64]) -> f64 {
    let mut sorted = values.to_vec();
    sorted.sort_by(|a, b| a.total_cmp(b));
    let n = sorted.len();
    if n % 2 == 1 {
        sorted[n / 2]
    } else {
        0.5 * (sorted[n / 2 - 1] + sorted[n / 2])
    }
}

/// Paired 95% bootstrap confidence interval for `median(rust) / median(mallow)`,
/// resampling whole `(rust_i, mallow_i)` pairs with replacement.
fn paired_speedup_ci(rust_ms: &[f64], mallow_ms: &[f64], seed: u64) -> (f64, f64, f64) {
    let n = rust_ms.len();
    assert_eq!(n, mallow_ms.len());
    let point = median(rust_ms) / median(mallow_ms);

    let mut rng = XorShift64(seed);
    let mut r_sample = vec![0.0f64; n];
    let mut m_sample = vec![0.0f64; n];
    let mut ratios = Vec::with_capacity(BOOTSTRAP_RESAMPLES);

    for _ in 0..BOOTSTRAP_RESAMPLES {
        for j in 0..n {
            let idx = (rng.next() as usize) % n;
            r_sample[j] = rust_ms[idx];
            m_sample[j] = mallow_ms[idx];
        }
        ratios.push(median(&r_sample) / median(&m_sample));
    }
    ratios.sort_by(|a, b| a.total_cmp(b));
    let lo = ratios[(BOOTSTRAP_RESAMPLES as f64 * 0.025) as usize];
    let hi = ratios[(BOOTSTRAP_RESAMPLES as f64 * 0.975) as usize];
    (point, lo, hi)
}

fn run_parity_check() {
    let mut total_bytes = 0usize;
    let mut total_delims = 0u64;

    for &n in EDGE_LENGTHS {
        let data = generate_csv_corpus(n);
        let words = words_for_len(n);
        let mut out_rust = vec![0u64; words];
        let mut out_mallow = vec![0u64; words];

        let c_rust = scan_csv_rust(&data, &mut out_rust);
        let c_mallow = scan_csv(&data, &mut out_mallow);
        assert_eq!(c_mallow, c_rust, "delimiter count mismatch at len={n}");
        assert_eq!(out_mallow, out_rust, "bitmask mismatch at len={n}");

        total_bytes += n;
        total_delims += c_mallow;
    }

    println!(
        "PASS parity ({}): {} edge lengths ({} bytes, {} unquoted delimiters), 0 bytes different",
        active_backend(),
        EDGE_LENGTHS.len(),
        total_bytes,
        total_delims
    );
}

fn bench_size(size_mib: usize, rounds: usize) {
    let size = size_mib * 1024 * 1024;
    let data = generate_csv_corpus(size);
    let words = words_for_len(size);
    let mut out_rust = vec![0u64; words];
    let mut out_mallow = vec![0u64; words];

    // Confirm exact bit-for-bit parity before timing.
    let c_rust = scan_csv_rust(&data, &mut out_rust);
    let c_mallow = scan_csv(&data, &mut out_mallow);
    assert_eq!(c_mallow, c_rust, "count mismatch on {size_mib} MiB buffer");
    assert_eq!(out_mallow, out_rust, "bitmask mismatch on {size_mib} MiB buffer");

    // Warm up both implementations.
    for _ in 0..3 {
        black_box(scan_csv_rust(black_box(&data), black_box(&mut out_rust)));
        black_box(scan_csv(black_box(&data), black_box(&mut out_mallow)));
    }

    // Interleaved pairs with deterministic randomized A/B order per round.
    let mut rng = XorShift64(RNG_SEED ^ (size_mib as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
    let mut rust_ms = Vec::with_capacity(rounds);
    let mut mallow_ms = Vec::with_capacity(rounds);
    let mut wins = 0usize;

    for _ in 0..rounds {
        let mallow_first = (rng.next() & 1) == 1;
        let (tr, tm) = if mallow_first {
            let t0 = Instant::now();
            black_box(scan_csv(black_box(&data), black_box(&mut out_mallow)));
            let tm = t0.elapsed().as_secs_f64() * 1e3;

            let t1 = Instant::now();
            black_box(scan_csv_rust(black_box(&data), black_box(&mut out_rust)));
            let tr = t1.elapsed().as_secs_f64() * 1e3;
            (tr, tm)
        } else {
            let t0 = Instant::now();
            black_box(scan_csv_rust(black_box(&data), black_box(&mut out_rust)));
            let tr = t0.elapsed().as_secs_f64() * 1e3;

            let t1 = Instant::now();
            black_box(scan_csv(black_box(&data), black_box(&mut out_mallow)));
            let tm = t1.elapsed().as_secs_f64() * 1e3;
            (tr, tm)
        };
        if tm < tr {
            wins += 1;
        }
        rust_ms.push(tr);
        mallow_ms.push(tm);
    }

    let med_rust = median(&rust_ms);
    let med_mallow = median(&mallow_ms);
    let (speedup, ci_lo, ci_hi) = paired_speedup_ci(&rust_ms, &mallow_ms, RNG_SEED);
    let gb = size as f64 / 1e9;
    let rust_gbs = gb / (med_rust * 1e-3);
    let mallow_gbs = gb / (med_mallow * 1e-3);

    println!(
        "{:>2} MiB | {:7.3} ms ({:5.2} GB/s) | {:7.3} ms ({:5.2} GB/s) | {:6.2}x [{:5.2}x, {:5.2}x] | {:>2}/{} | 0 bytes diff",
        size_mib, med_rust, rust_gbs, med_mallow, mallow_gbs, speedup, ci_lo, ci_hi, wins, rounds
    );
}

fn print_usage() {
    eprintln!("Usage: mallow-benchmax-rust [--check | --bench [--rounds N] [--size-mb M]]");
}

fn main() {
    let mut args = std::env::args().skip(1);
    let mut do_bench = false;
    let mut rounds = 31usize;
    let mut single_size_mib: Option<usize> = None;

    while let Some(arg) = args.next() {
        match arg.as_str() {
            "--bench" => do_bench = true,
            "--check" => do_bench = false,
            "--rounds" => {
                let v = args.next().expect("--rounds requires a positive integer");
                rounds = v.parse::<usize>().expect("invalid --rounds value");
                assert!(rounds >= 1, "--rounds must be >= 1");
            }
            "--size-mb" => {
                let v = args.next().expect("--size-mb requires a positive integer");
                let m = v.parse::<usize>().expect("invalid --size-mb value");
                assert!(m >= 1, "--size-mb must be >= 1");
                single_size_mib = Some(m);
            }
            "-h" | "--help" => {
                print_usage();
                return;
            }
            other => {
                eprintln!("unknown argument: {other}");
                print_usage();
                std::process::exit(2);
            }
        }
    }

    run_parity_check();

    if do_bench {
        println!();
        println!(
            "Paired interleaved benchmark (backend={}, rounds={}, bootstrap={}, seed=0x{:X})",
            active_backend(),
            rounds,
            BOOTSTRAP_RESAMPLES,
            RNG_SEED
        );
        println!(
            "{:>6} | {:>21} | {:>21} | {:>24} | {:>5} | parity",
            "size", "pure Rust (median)", "Mallow SIMD (median)", "speedup (95% paired CI)", "wins"
        );
        println!("{}", "-".repeat(99));

        if let Some(m) = single_size_mib {
            bench_size(m, rounds);
        } else {
            for &m in &[1usize, 4, 16] {
                bench_size(m, rounds);
            }
        }
    }
}

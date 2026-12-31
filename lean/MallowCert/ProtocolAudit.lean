import Lean
import MallowCert.Protocol

open MallowCert MallowCert.Protocol

-- Every declaration is complete, and every theorem uses only the three core axioms.
open Lean in
run_cmd do
  let env ← getEnv
  let mut thms := #[]
  for (name, ci) in env.constants do
    let some idx := env.getModuleIdxFor? name | continue
    unless env.header.moduleNames[idx.toNat]! == `MallowCert.Protocol do continue
    if ci matches .axiomInfo _ then throwError "Unexpected Protocol axiom {name}"
    if ci.type.hasSorry || (ci.value? (allowOpaque := true)).any (·.hasSorry) then
      throwError "Incomplete Protocol declaration {name}"
    if ci.isTheorem then thms := thms.push name
  let mut stated : Nat := 0
  for name in thms do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name} depends on forbidden axiom {ax}"
    if (← Elab.Command.liftCoreM (findDeclarationRanges? name)).isSome then stated := stated + 1
  logInfo m!"Audited {thms.size} Protocol theorems, 0 forbidden axioms, 0 unexpected axioms, 0 sorry ({stated} stated in source, the rest generated)"

/-! Tables -/

#guard builtins.all (·.exclusive)
#guard builtins.all (·.wellFormed)

-- Two writers, a writer beside a reader, and the fix for each.
private def shared (a b : Access) : Protocol where
  name := "Broken"
  roles := ["Page", "Ui"]
  states := ["Idle", "Both"]
  perms
    | 1, 0 => a
    | 1, 1 => b
    | _, _ => .none
  trans := [⟨"go", 0, 0, 1⟩]
  terminal := [0]
#guard !(shared .readWrite .readWrite).exclusive
#guard !(shared .readWrite .read).exclusive
#guard !(shared .read .readWrite).exclusive
#guard (shared .read .read).exclusive
#guard (shared .readWrite .none).exclusive
-- Permissions on undeclared roles and states are inert.
#guard { shared .readWrite .none with perms := fun _ r => if r == 0 then .none else .readWrite }.access 1 7 == .none
#guard { shared .readWrite .none with perms := fun _ _ => .readWrite }.access 9 0 == .none
#guard !{ shared .read .read with terminal := [2] }.wellFormed
#guard !{ shared .read .read with trans := [⟨"go", 2, 0, 1⟩] }.wellFormed

/-! Traces. Protocol ids follow `builtins`. -/

private def ok (σ : Regions) (τ : List TraceStep) : Bool := checkTrace builtins σ τ
private def valid (σ : Regions) (τ : List TraceStep) : Bool := (run builtins σ τ).isSome

private def frame : Regions := [⟨2, 0⟩]
private def commit : List TraceStep := [.write 0 0, .step 0 0 "page_commit"]
private def present : List TraceStep := [.step 1 0 "ui_recv", .read 1 0, .step 1 0 "ui_destroy"]
#guard ok frame (commit ++ present)
#guard ok frame commit
#guard ok frame [.write 0 0, .step 0 0 "page_destroy"]
-- The UI returns the frame and the page reuses it.
#guard ok frame (commit ++ [.step 1 0 "ui_recv", .step 1 0 "ui_return", .step 0 0 "page_recv", .write 0 0] ++ commit ++ present)
-- The engine.c crash: the UI frees while the page still copies.
#guard !valid frame [.read 0 0, .step 1 0 "ui_destroy", .read 0 0]
#guard !valid frame (commit ++ present ++ [.read 0 0])
#guard !valid frame (commit ++ [.write 0 0])
#guard !valid frame (commit ++ [.read 1 0])
#guard !valid frame (commit ++ [.step 1 0 "ui_recv", .write 0 0])
#guard !valid frame [.write 0 0, .write 1 0]
-- The wrong thread cannot take a transition.
#guard !valid frame [.step 1 0 "page_commit"]
#guard !valid frame (commit ++ present ++ [.step 1 0 "ui_destroy"])
-- A frame still held by either thread at exit is a leak, though every step was valid.
#guard valid frame [.write 0 0] && !ok frame [.write 0 0]
#guard valid frame (commit ++ present.take 2) && !ok frame (commit ++ present.take 2)

private def owned : Regions := [⟨1, 0⟩]
#guard ok owned [.write 0 0, .step 0 0 "send"]
#guard ok owned [.write 0 0, .step 0 0 "destroy"]
#guard ok owned [.step 0 0 "send", .step 0 0 "recv", .write 0 0, .step 0 0 "destroy"]
#guard ok owned [.step 0 0 "freeze", .read 2 0, .read 2 0]
#guard !valid owned [.step 0 0 "send", .read 0 0]                  -- use after move
#guard !valid owned [.step 0 0 "send", .step 0 0 "destroy"]        -- double move
#guard !valid owned [.step 0 0 "destroy", .step 0 0 "destroy"]     -- double free
#guard !valid owned [.step 0 0 "destroy", .write 0 0]              -- use after free
#guard !valid owned [.step 0 0 "freeze", .write 0 0]               -- write after freeze
#guard !valid owned [.step 0 0 "freeze", .write 2 0]
#guard !valid owned [.step 0 0 "freeze", .step 0 0 "destroy"]
#guard !ok owned []                                                -- leaked handle
#guard !ok owned [.write 0 0]

private def io : Regions := [⟨0, 0⟩]
#guard ok io [.write 0 0, .step 0 0 "io_submit", .write 1 0, .step 0 0 "io_reclaim", .read 0 0]
#guard !valid io [.step 0 0 "io_submit", .read 0 0]
#guard !valid io [.step 0 0 "io_submit", .step 0 0 "io_submit"]
#guard !valid io [.write 1 0]
#guard !ok io [.step 0 0 "io_submit"]                              -- returned while in flight

private def slot : Regions := [⟨3, 0⟩]
#guard ok slot [.write 1 0, .step 1 0 "pool_put", .step 1 0 "pool_take", .write 1 0, .step 1 0 "pool_put"]
#guard !valid slot [.step 1 0 "pool_take"]                         -- empty slot
#guard !valid slot [.step 1 0 "pool_put", .step 1 0 "pool_put"]    -- overwrites a value
#guard !valid slot [.step 1 0 "pool_put", .write 1 0]              -- holder kept using it

-- Regions are independent, and unknown regions, protocols and actions are rejected.
#guard ok [⟨1, 0⟩, ⟨2, 0⟩] ([.step 0 0 "send", .write 0 1, .step 0 1 "page_commit"])
#guard !valid owned [.read 0 1]
#guard !valid [⟨9, 0⟩] [.read 0 0]
#guard !ok [⟨9, 0⟩] []
#guard !valid owned [.step 0 0 "teleport"]
-- One broken table fails the gate even if the trace never uses it.
#guard !checkTrace (builtins ++ [shared .readWrite .readWrite]) owned [.step 0 0 "destroy"]

/-! Bounded rings. The state counts match `verify/protocol_tests.blood`. -/

private def gpuRing : Protocol where
  name := "GpuRing"
  roles := ["Host", "Device"]
  states := ["Free", "CpuWriting", "GpuInFlight", "FenceSignaled"]
  perms
    | 1, 0 => .readWrite
    | 2, 1 => .readWrite
    | _, _ => .none
  trans := [⟨"begin_write", 0, 0, 1⟩, ⟨"submit", 0, 1, 2⟩, ⟨"signal", 1, 2, 3⟩, ⟨"recycle", 0, 3, 0⟩]
  terminal := [0]

#guard (reachable gpuRing 2).length == 16 && (reachable gpuRing 3).length == 64
#guard checkDeadlockFree gpuRing 3
#guard checkAlwaysCanReach gpuRing 3 (countIn 0 · == 3)
#guard checkInvariant gpuRing 2 (countIn 1 · ≤ 2)
#guard !checkInvariant gpuRing 2 (countIn 1 · ≤ 1)
#guard checkDeadlockFree ioFlightProtocol 3 && checkDeadlockFree slotPoolProtocol 3
#guard checkAlwaysCanReach slotPoolProtocol 3 (countIn 0 · == 3)
-- Without `recycle` the ring fills up and stops.
private def stuck : Protocol := { gpuRing with trans := gpuRing.trans.take 3 }
#guard !checkDeadlockFree stuck 2
#guard !checkAlwaysCanReach stuck 2 (countIn 0 · == 2)
-- A self loop is not progress.
#guard !checkDeadlockFree { stuck with trans := stuck.trans ++ [⟨"poll", 0, 3, 3⟩] } 2
-- Freed frames never come back.
#guard !checkAlwaysCanReach frameHandoffProtocol 1 (countIn 0 · == 1)
-- A search result that is not closed is refused, so lost states cannot hide a failure.
#guard !closed gpuRing 2 [initial 2]

/-! Source text. `verify/own_tests.blood` reads these literals and compares them
    with the tables its checker runs on. -/

#guard ioFlightProtocol.render == "protocol IoFlight {
  roles: Host, Device;
  slots: 1;
  states: HostOwned { Host: rw } | DeviceInFlight { Device: rw };
  terminal: HostOwned;
  transition io_submit: Host(HostOwned -> DeviceInFlight);
  transition io_reclaim: Host(DeviceInFlight -> HostOwned);
}
"
#guard ownershipProtocol.render == "protocol Ownership {
  roles: Owner, Transit, Shared;
  slots: 1;
  states: Owned { Owner: rw } | InFlight | Frozen { Shared: ro } | Freed;
  terminal: InFlight, Frozen, Freed;
  transition send: Owner(Owned -> InFlight);
  transition recv: Owner(InFlight -> Owned);
  transition freeze: Owner(Owned -> Frozen);
  transition destroy: Owner(Owned -> Freed);
}
"
#guard frameHandoffProtocol.render == "protocol FrameHandoff {
  roles: Page, Ui;
  slots: 1;
  states: PageOwned { Page: rw } | InChannel | UiOwned { Ui: rw } | Freed;
  terminal: InChannel, Freed;
  transition page_commit: Page(PageOwned -> InChannel);
  transition ui_recv: Ui(InChannel -> UiOwned);
  transition ui_return: Ui(UiOwned -> InChannel);
  transition page_recv: Page(InChannel -> PageOwned);
  transition ui_destroy: Ui(UiOwned -> Freed);
  transition page_destroy: Page(PageOwned -> Freed);
}
"
#guard slotPoolProtocol.render == "protocol SlotPool {
  roles: Pool, Holder;
  slots: 1;
  states: Empty { Holder: rw } | Occupied { Pool: rw };
  terminal: Empty, Occupied;
  transition pool_put: Holder(Empty -> Occupied);
  transition pool_take: Holder(Occupied -> Empty);
}
"

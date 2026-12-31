module

public import MobilityMatters.Survey.CollisionFreeExploration.Shared.FrozenStep
public import MobilityMatters.Survey.CollisionFreeExploration.Shared.CycStep
public import MobilityMatters.Survey.CollisionFreeExploration.Shared.CycInv
public import MobilityMatters.Survey.CollisionFreeExploration.Shared.OccEq
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.Shared.Helpers13
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2SafeSet
public import MobilityMatters.Survey.CollisionFreeExploration.Shared.TrStop
public import MobilityMatters.Survey.CollisionFreeExploration.Shared.ActiveSucc
public import MobilityMatters.Survey.CollisionFreeExploration.Shared.EntrySucc
public import MobilityMatters.Survey.CollisionFreeExploration.Shared.ObsRun
public import MobilityMatters.Survey.CollisionFreeExploration.Shared.ActiveOfMode

@[expose] public section

/-!
# Collision-free exploration with vision of radius 2: the handshake against a frozen agent (hub task 553)

Lemma file of the family `collision-free-exploration`, variant `two_radius_2` (subtask of hub
task 553, the handshake lemma `TwoRadius2Handshake.r2_handshake_safe`). An agent `P` of
`TwoRadius2Algo.r2Algo` that has just started the observation (mode 2, counter 1: the memory
`startObs` leaves) at round `s` on its base `u`, while the other agent `Q` stays on its node `v`
(asleep, stopped, observing or waiting: only its position matters, `P` sees nothing else), observes
five rounds, ends the observation at round `s + 4` with the base `v` designated by the majority,
and then either has no safe port (no safe node of `u` against `v`) and stays on `u`, or repeats
the excursion `stay, stay, go, stay, back` to the node of its least safe port, so it is on that
node exactly at the round starts `r ≥ s + 4` with `(r - (s + 4)) % 5 ∈ {3, 4}`. It never settles:
it never sees `Q` off its base.

| source | Lean name | status |
|---|---|---|
| own handshake of `TwoRadius2Algo` (observation, safe ports [Papin2026Deterministic] Def. 4.1) against a frozen agent | `frozen_cycle` | PROVED (uses the hub task 552 lemmas `safePort_viewOf_iff`, `walkFrom_viewOf`, `majority_eq`; per-round helpers adapted from `TwoRadius2BothCommon`) |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Frozen

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2SafeSet


/-! ## Helpers (the per-round lemmas of the observation and the excursion) -/

private theorem tr_stop (N : ℕ) (m0 : Mem) (v : View) (h : (tr N m0 v).2 = .stop) :
    6 ≤ (tr N m0 v).1.mode :=
  TrStop.tr_stop N m0 v h

/-- A stopped agent is in mode `6` or more. -/
private theorem stopped_mode (w : CFInstance) (i : Fin w.k) :
    ∀ t, (st w t i).stopped = true → 6 ≤ (memAt w t i).mode :=
  ActiveOfMode.stopped_mode w i

/-- An agent in a mode from `1` to `5` acts. -/
private theorem active_of_mode (w : CFInstance) (t : ℕ) (i : Fin w.k) (h1 : (memAt w t i).mode ≠ 0)
    (h6 : (memAt w t i).mode < 6) : Active w t i :=
  ActiveOfMode.active_of_mode w t i h1 h6

/-- If `P` is active at round `r` (`h`) and its transition `tr w.bound (memAt w r P) (viewOf w r P)` does not stop (`hs`), then `P` is active at round `r + 1`. -/
private theorem active_succ (w : CFInstance) (r : ℕ) (P : Fin w.k) (h : Active w r P)
    (hs : (tr w.bound (memAt w r P) (viewOf w r P)).2 ≠ .stop) : Active w (r + 1) P :=
  ActiveSucc.active_succ w r P h hs

/-- If `P` is active at round `r` (`h`), the entry at `r + 1` is given by the action of `tr w.bound (memAt w r P) (viewOf w r P)`: a `.move q` with `q < w.g.deg (st w r P).pos` sets it to `some (w.g.back (st w r P).pos q)`; a `.move q` with `q ≥ w.g.deg (st w r P).pos` and any other action keep `(st w r P).entry`. -/
private theorem entry_succ (w : CFInstance) (r : ℕ) (P : Fin w.k) (h : Active w r P) :
    (st w (r + 1) P).entry = match (tr w.bound (memAt w r P) (viewOf w r P)).2 with
      | .move q => if q < w.g.deg (st w r P).pos then some (w.g.back (st w r P).pos q)
          else (st w r P).entry
      | _ => (st w r P).entry :=
  EntrySucc.entry_succ w r P h

/-- The `entry` field of the view `viewOf w r P` is the entry of the state `(st w r P)`; the equality holds definitionally. -/
private theorem viewOf_entry (w : CFInstance) (r : ℕ) (P : Fin w.k) :
    (viewOf w r P).entry = (st w r P).entry :=
  MobilityMatters.Survey.CollisionFreeExploration.CycInvDefs.viewOf_entry w r P

/-- The **excursion invariant** of an agent with a safe port `p` of its base `b` (node `x`):
at the round start with counter `c` it is in mode 3, away exactly at `c % 5 ∈ {3, 4}`. -/
abbrev CycInv (w : CFInstance) (r : ℕ) (P : Fin w.k) (c : ℕ) (b x : Fin w.g.n) (p : ℕ)
    (wv wvx : List ℕ) (fo : Bool) : Prop :=
  MobilityMatters.Survey.CollisionFreeExploration.CycInvDefs.CycInv w r P c b x p wv wvx fo

/-- One excursion step from a `signalStep` transition. Assume `w.g.PortsOk` (`hp`), `P` active at `r` (`hact`), and `tr w.bound (memAt w r P) (viewOf w r P) = signalStep w.bound m (viewOf w r P)` (`htr`). The memory `m` carries the invariant data at counter `c`: mode `3` (`hm3`), counter `c` (`hc`), `moved = false` (`hmv`), `sx = some p` (`hsx`), walks `wv` and `wvx` (`hwv`, `hwvx`), `fSelf = decide (4 ≤ c)` (`hfs`), `away = decide (3 ≤ c % 5)` (`haw`), and `fOther = fo` (`hfo`); the port `p` satisfies `p < w.g.deg b` (`hpd`) and `w.g.nbr b p = x` (`hx`); the position is `x` when `3 ≤ c % 5` and `b` otherwise (`hpos`), with entry `some (w.g.back b p)` when away (`hent`). `off` is the occurrence flag `!(occAt (viewOf w r P) wvx)` when `3 ≤ c % 5` and `!(occAt (viewOf w r P) wv)` otherwise (`hoff`), and `hns` says the settling condition `((decide (4 ≤ c) || decide (3 ≤ c % 5)) && (fo || off))` is `false`. Then the excursion invariant `CycInv` holds at `r + 1` with counter `c + 1`, the same `b`, `x`, `p`, `wv`, `wvx`, and `fOther` updated to `fo || off`. -/
private theorem cyc_core (w : CFInstance) (hp : w.g.PortsOk) (r : ℕ) (P : Fin w.k) (m : Mem)
    (hact : Active w r P)
    (htr : tr w.bound (memAt w r P) (viewOf w r P) = signalStep w.bound m (viewOf w r P))
    (c : ℕ) (b x : Fin w.g.n) (p : ℕ) (hpd : p < w.g.deg b) (hx : w.g.nbr b p = x)
    (wv wvx : List ℕ) (fo : Bool)
    (hm3 : m.mode = 3) (hc : m.cnt = c) (hmv : m.moved = false) (hsx : m.sx = some p)
    (hwv : m.wv = wv) (hwvx : m.wvx = wvx) (hfs : m.fSelf = decide (4 ≤ c))
    (haw : m.away = decide (3 ≤ c % 5)) (hfo : m.fOther = fo)
    (hpos : (st w r P).pos = if 3 ≤ c % 5 then x else b)
    (hent : 3 ≤ c % 5 → (st w r P).entry = some (w.g.back b p))
    (off : Bool)
    (hoff : (if decide (3 ≤ c % 5) then !(occAt (viewOf w r P) wvx)
      else !(occAt (viewOf w r P) wv)) = off)
    (hns : ((decide (4 ≤ c) || decide (3 ≤ c % 5)) && (fo || off)) = false) :
    CycInv w (r + 1) P (c + 1) b x p wv wvx (fo || off) :=
  MobilityMatters.Survey.CollisionFreeExploration.CycInvDefs.cyc_core w hp r P m hact htr c b x p hpd hx wv wvx fo hm3 hc hmv hsx hwv hwvx hfs haw
    hfo hpos hent off hoff hns

/-- The **observation**: an agent in mode 2 stays and records what it sees. -/
private theorem obs_run (w : CFInstance) (s : ℕ) (P : Fin w.k) (hact : Active w s P)
    (hm : (memAt w s P).mode = 2) (hc : (memAt w s P).cnt = 1) (hmv : (memAt w s P).moved = false) :
    ∀ k, k ≤ 4 → Active w (s + k) P ∧ (memAt w (s + k) P).mode = 2 ∧
      (memAt w (s + k) P).cnt = 1 + k ∧ (memAt w (s + k) P).moved = false ∧
      (memAt w (s + k) P).seen =
        (memAt w s P).seen ++ (List.range k).map (fun j => otherAt (viewOf w (s + j) P)) ∧
      (st w (s + k) P).pos = (st w s P).pos ∧ (st w (s + k) P).entry = (st w s P).entry :=
  ObsRun.obs_run w s P hact hm hc hmv

/-- **The end of the observation** with a safe node: the least safe port `p`, the walk `wvx`
from its node to the other's base. -/
private theorem end_obs (w : CFInstance) (hp : w.g.PortsOk) (r : ℕ) (P : Fin w.k) (m : Mem)
    (hm : m.mode = 2) (hc : m.cnt = 5) (hmv : m.moved = false) (b y : Fin w.g.n)
    (hb : (st w r P).pos = b) (wv : List ℕ) (hmaj : majority m.seen = some wv)
    (hwl : wv.length ≤ 2) (hend : w.g.endNode b wv = some y) (hS : ∃ x, SafeNode w.g b y x) :
    ∃ p, p < w.g.deg b ∧ SafeNode w.g b y (w.g.nbr b p) ∧ ∃ wvx, wvx.length ≤ 2 ∧
      w.g.endNode (w.g.nbr b p) wvx = some y ∧ ∃ m' : Mem,
        tr w.bound m (viewOf w r P) = signalStep w.bound m' (viewOf w r P) ∧ m'.mode = 3 ∧
        m'.cnt = 0 ∧ m'.moved = false ∧ m'.sx = some p ∧ m'.wv = wv ∧ m'.wvx = wvx ∧
        m'.fSelf = false ∧ m'.away = false ∧
        ((∀ o ∈ m.seen, o = some wv) → m'.fOther = false) :=
  MobilityMatters.Survey.CollisionFreeExploration.CycInvDefs.end_obs w hp r P m hm hc hmv b y hb wv hmaj hwl hend hS

/-- Whether the other agent is on the end of a walk to `y`. -/
private theorem occ_eq (w : CFInstance) (hk : w.k = 2) (r : ℕ) (P Q : Fin w.k) (hQP : Q ≠ P)
    (ws : List ℕ) (y : Fin w.g.n) (hl : ws.length ≤ 2)
    (he : w.g.endNode (st w r P).pos ws = some y) :
    occAt (viewOf w r P) ws = decide ((st w r Q).pos = y) :=
  OccEq.occ_eq w hk r P Q hQP ws y hl he

/-- One excursion step from the invariant `CycInv w r P c b x p wv wvx fo` (`h`), under `w.g.PortsOk` (`hp`), `p < w.g.deg b` (`hpd`) and `w.g.nbr b p = x` (`hx`). The hypothesis `hns` is the settling condition at counter `c`, with the occurrence flag computed from `occAt (viewOf w r P) wvx` when `3 ≤ c % 5` and from `occAt (viewOf w r P) wv` otherwise; it must be `false`. Then `CycInv` holds at `r + 1` with counter `c + 1`, the same `b`, `x`, `p`, `wv`, `wvx`, and `fOther` updated by that same occurrence flag. -/
private theorem cyc_step (w : CFInstance) (hp : w.g.PortsOk) (r : ℕ) (P : Fin w.k) (c : ℕ)
    (b x : Fin w.g.n) (p : ℕ) (hpd : p < w.g.deg b) (hx : w.g.nbr b p = x)
    (wv wvx : List ℕ) (fo : Bool) (h : CycInv w r P c b x p wv wvx fo)
    (hns : ((decide (4 ≤ c) || decide (3 ≤ c % 5)) && (fo ||
      (if decide (3 ≤ c % 5) then !(occAt (viewOf w r P) wvx)
        else !(occAt (viewOf w r P) wv)))) = false) :
    CycInv w (r + 1) P (c + 1) b x p wv wvx (fo ||
      (if decide (3 ≤ c % 5) then !(occAt (viewOf w r P) wvx)
        else !(occAt (viewOf w r P) wv))) :=
  MobilityMatters.Survey.CollisionFreeExploration.CycInvDefs.cyc_step w hp r P c b x p hpd hx wv wvx fo h hns

/-- One excursion round while the other agent is on the base `y` the agent designated. -/
private theorem frozen_step (w : CFInstance) (hk : w.k = 2) (hp : w.g.PortsOk) (r : ℕ) (P Q : Fin w.k)
    (hQP : Q ≠ P) (c : ℕ) (b x y : Fin w.g.n) (p : ℕ) (hpd : p < w.g.deg b)
    (hx : w.g.nbr b p = x) (wv wvx : List ℕ) (hwl : wv.length ≤ 2)
    (hwe : w.g.endNode b wv = some y) (hxl : wvx.length ≤ 2) (hxe : w.g.endNode x wvx = some y)
    (h : CycInv w r P c b x p wv wvx false) (hQ : (st w r Q).pos = y) :
    CycInv w (r + 1) P (c + 1) b x p wv wvx false :=
  MobilityMatters.Survey.CollisionFreeExploration.CycInvDefs.frozen_step w hk hp r P Q hQP c b x y p hpd hx wv wvx hwl hwe hxl hxe h hQ

/-! ## The agent without a safe port -/

/-- The invariant of an agent without a safe port that has not seen the other off its base. -/
def NoneInv (w : CFInstance) (r : ℕ) (P : Fin w.k) (b : Fin w.g.n) (wv : List ℕ) :
    Prop :=
  Active w r P ∧ (memAt w r P).mode = 3 ∧ (memAt w r P).moved = false ∧
    (memAt w r P).sx = none ∧ (memAt w r P).wv = wv ∧ (memAt w r P).fOther = false ∧
    (memAt w r P).away = false ∧ (memAt w r P).kind = .none ∧ (st w r P).pos = b

/-- For the `signalStep` transition from memory `m` and view `v`: if `m.sx = none` (`hsx`), `m.away = false` (`haw`), `m.fOther = false` (`hfo`), `m.kind = .none` (`hkd`) and the other agent is seen at the end of `m.wv` (`occAt v m.wv = true`, `hocc`), then the action is `.stay` and the resulting memory keeps `m.mode` and `m.moved`, and has `sx = none`, `wv = m.wv`, `fOther = false`, `away = false` and `kind = .none`. -/
private theorem sig_none (N : ℕ) (m : Mem) (v : View) (hsx : m.sx = none)
    (haw : m.away = false) (hfo : m.fOther = false) (hkd : m.kind = .none)
    (hocc : occAt v m.wv = true) :
    (signalStep N m v).2 = .stay ∧ (signalStep N m v).1.mode = m.mode ∧
      (signalStep N m v).1.moved = m.moved ∧ (signalStep N m v).1.sx = none ∧
      (signalStep N m v).1.wv = m.wv ∧ (signalStep N m v).1.fOther = false ∧
      (signalStep N m v).1.away = false ∧ (signalStep N m v).1.kind = .none := by
  unfold signalStep
  simp only [haw, hsx, hfo, hocc, Bool.not_false, Bool.not_true, ite_true, Bool.or_false,
    Bool.and_false, Bool.false_eq_true, ite_false, Option.isNone_none, Bool.true_and]
  by_cases hox : otherAt v = some m.wv
  · simp [hox, signalAct, hkd]
  · by_cases h2 : (otherAt v).isSome = true
    · simp [hox, h2, signalAct, hkd]
    · simp [hox, h2, signalAct, hkd]

/-- One step for an agent without a safe port, in a two-agent instance (`hk`: `w.k = 2`) with `Q ≠ P` (`hQP`). Assume `P` is active at `r` (`hact`) and `tr w.bound (memAt w r P) (viewOf w r P) = signalStep w.bound m (viewOf w r P)` (`htr`). The memory `m` has mode `3` (`hm3`), `moved = false` (`hmv`), `sx = none` (`hsx`), `wv = wv` (`hwv`), `fOther = false` (`hfo`), `away = false` (`haw`) and `kind = .none` (`hkd`); `P` is on `b` (`hpos`); `wv` has length at most `2` (`hwl`) and ends at `y` (`hwe`); and `Q` is on `y` (`hQ`), so `occAt (viewOf w r P) wv` holds. Then the no-safe-port invariant `NoneInv` holds at `r + 1` for `P` on `b` with walk `wv`. -/
private theorem none_core (w : CFInstance) (hk : w.k = 2) (r : ℕ) (P Q : Fin w.k)
    (hQP : Q ≠ P) (m : Mem) (hact : Active w r P)
    (htr : tr w.bound (memAt w r P) (viewOf w r P) = signalStep w.bound m (viewOf w r P))
    (b y : Fin w.g.n) (wv : List ℕ) (hwl : wv.length ≤ 2) (hwe : w.g.endNode b wv = some y)
    (hm3 : m.mode = 3) (hmv : m.moved = false) (hsx : m.sx = none) (hwv : m.wv = wv)
    (hfo : m.fOther = false) (haw : m.away = false) (hkd : m.kind = .none)
    (hpos : (st w r P).pos = b) (hQ : (st w r Q).pos = y) :
    NoneInv w (r + 1) P b wv := by
  have hocc : occAt (viewOf w r P) m.wv = true := by
    rw [hwv, occ_eq w hk r P Q hQP wv y hwl (by rw [hpos]; exact hwe)]; simp [hQ]
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    sig_none w.bound m (viewOf w r P) hsx haw hfo hkd hocc
  have hmem : memAt w (r + 1) P = (signalStep w.bound m (viewOf w r P)).1 :=
    (memAt_succ_active w r P hact).trans (congrArg Prod.fst htr)
  have hpos' : (st w (r + 1) P).pos =
      w.g.after (st w r P).pos (signalStep w.bound m (viewOf w r P)).2 :=
    (pos_succ_active w r P hact).trans
      (congrArg (w.g.after (st w r P).pos) (congrArg Prod.snd htr))
  refine ⟨active_succ w r P hact (by rw [htr, h1]; simp), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hmem, h2, hm3]
  · rw [hmem, h3, hmv]
  · rw [hmem, h4]
  · rw [hmem, h5, hwv]
  · rw [hmem, h6]
  · rw [hmem, h7]
  · rw [hmem, h8]
  · rw [hpos', h1, hpos]; rfl

/-- **The end of the observation** without a safe node. -/
private theorem end_obs_none (w : CFInstance) (hp : w.g.PortsOk) (r : ℕ) (P : Fin w.k)
    (m : Mem) (hm : m.mode = 2) (hc : m.cnt = 5) (hmv : m.moved = false) (b y : Fin w.g.n)
    (hb : (st w r P).pos = b) (wv : List ℕ) (hmaj : majority m.seen = some wv)
    (hwl : wv.length ≤ 2) (hend : w.g.endNode b wv = some y)
    (hS : ∀ x, ¬ SafeNode w.g b y x) (hall : ∀ o ∈ m.seen, o = some wv) :
    ∃ m' : Mem, tr w.bound m (viewOf w r P) = signalStep w.bound m' (viewOf w r P) ∧
      m'.mode = 3 ∧ m'.moved = false ∧ m'.sx = none ∧ m'.wv = wv ∧ m'.fOther = false ∧
      m'.away = false ∧ m'.kind = m.kind := by
  subst hb
  have hfind : (List.range (viewOf w r P).deg).find? (safePort (viewOf w r P) wv) = none := by
    rw [List.find?_eq_none]
    intro q hq hsq
    have hq' : q < w.g.deg (st w r P).pos := List.mem_range.1 hq
    exact hS _ ((safePort_viewOf_iff w hp r P wv y hwl hend q hq').1 hsq)
  refine ⟨
    { m with
      mode := 3, cnt := 0, wv := wv, sx := none, wvx := [],
      fOther := m.seen.any (fun o => o ≠ some wv), fSelf := false, away := false },
    ?_, rfl, hmv, rfl, rfl, ?_, rfl, rfl⟩
  · rw [tr_end w.bound m _ hm hc hmv]
    simp only [endObs, hmaj, Option.getD_some, hfind]
  · simp only [List.any_eq_false]
    intro o ho
    simp [hall o ho]

/-- **The handshake against a frozen agent**: `P` starts the observation at round `s` on `u`
(the hypotheses `hP` are `TwoRadius2Handshake.ObsStart w s P` unfolded), `Q` stays on `v` at the
round starts `s, …, t`. Then up to round `t + 1` either `P` has no safe node and stays on `u`, or
`P` is on the node of a safe port `p` exactly at the round starts `r ≥ s + 4` with
`(r - (s + 4)) % 5 ≥ 3`, and on `u` otherwise. -/
theorem frozen_cycle (w : CFInstance) (hw : WellFormed axes_two_radius_2 w) (s : ℕ)
    (P Q : Fin w.k) (hPQ : P ≠ Q) (hd : (st w s P).pos ≠ (st w s Q).pos)
    (hnear : Near w.g (st w s P).pos (st w s Q).pos)
    (hP : (memAt w s P).mode = 2 ∧ (memAt w s P).cnt = 1 ∧
      (memAt w s P).seen = [otherAt (viewOf w s P)] ∧
      (memAt w s P).last = otherAt (viewOf w s P) ∧
      (memAt w s P).moved = false ∧ (memAt w s P).ox = none ∧ (memAt w s P).kind = .none)
    (t : ℕ) (hQ : ∀ r, s ≤ r → r ≤ t → (st w r Q).pos = (st w s Q).pos) :
    ((∀ x, ¬ SafeNode w.g (st w s P).pos (st w s Q).pos x) ∧
        ∀ r, s ≤ r → r ≤ t + 1 → (st w r P).pos = (st w s P).pos) ∨
      ∃ p, p < w.g.deg (st w s P).pos ∧
        SafeNode w.g (st w s P).pos (st w s Q).pos (w.g.nbr (st w s P).pos p) ∧
        ∀ r, s ≤ r → r ≤ t + 1 → (st w r P).pos =
          if s + 4 ≤ r ∧ 3 ≤ (r - (s + 4)) % 5 then w.g.nbr (st w s P).pos p
          else (st w s P).pos := by
  have hk : w.k = 2 := hw.2.2.2.1.1
  have hp : w.g.PortsOk := hw.1
  have hQP : Q ≠ P := Ne.symm hPQ
  obtain ⟨a1, a2, a3, -, a5, -, a7⟩ := hP
  have hact : Active w s P := active_of_mode w s P (by rw [a1]; omega) (by rw [a1]; omega)
  have hobs := obs_run w s P hact a1 a2 a5
  have hsome : (otherAt (viewOf w s P)).isSome = true :=
    (otherAt_viewOf_isSome_iff w s P Q hk hQP).2 hnear
  obtain ⟨w0, hw0⟩ := Option.isSome_iff_exists.1 hsome
  obtain ⟨hwl, hwe⟩ := otherAt_viewOf_some w s P Q hk hQP w0 hw0
  have hearly : ∀ r, s ≤ r → r ≤ s + 4 → (st w r P).pos = (st w s P).pos := by
    intro r h1 h2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
    exact (hobs k (by omega)).2.2.2.2.2.1
  by_cases ht : t + 1 ≤ s + 4
  · by_cases hS : ∃ x, SafeNode w.g (st w s P).pos (st w s Q).pos x
    · obtain ⟨x, hx⟩ := hS
      obtain ⟨p, hpd, hpx⟩ := hx.1
      right
      refine ⟨p, hpd, by rw [hpx]; exact hx, fun r h1 h2 => ?_⟩
      rw [ite_eq_right (by omega), hearly r h1 (by omega)]
    · left
      exact ⟨fun x hx => hS ⟨x, hx⟩, fun r h1 h2 => hearly r h1 (by omega)⟩
  -- the long horizon: `t ≥ s + 4`
  have hpos_all : ∀ k, k ≤ 4 → ∀ j, (st w (s + k) j).pos = (st w s j).pos := by
    intro k hk4 j
    by_cases hj : j = P
    · subst hj; exact (hobs k hk4).2.2.2.2.2.1
    · have := other_eq w hk hQP hj; subst this; exact hQ (s + k) (by omega) (by omega)
  have hoa : ∀ j, j ≤ 4 → otherAt (viewOf w (s + j) P) = some w0 := fun j hj =>
    (otherAt_congr w (s + j) s P (hpos_all j hj)).trans hw0
  have hkind : ∀ k, k ≤ 4 → (memAt w (s + k) P).kind = .none := by
    intro k
    induction k with
    | zero => intro _; exact a7
    | succ k ih =>
      intro hk4
      obtain ⟨a, m2, -, mv, -, -, -⟩ := hobs k (by omega)
      rw [← Nat.add_assoc, memAt_succ_active w (s + k) P a,
        tr_obs w.bound _ _ m2 (by have := (hobs k (by omega)).2.2.1; omega) mv]
      exact ih (by omega)
  obtain ⟨hact4, hm4, hc4, hmv4, hseen4, hpos4, -⟩ := hobs 4 le_rfl
  have hseen : (memAt w (s + 4) P).seen = [some w0, some w0, some w0, some w0, some w0] := by
    rw [hseen4, a3, hw0, show List.range 4 = [0, 1, 2, 3] from rfl]
    simp only [List.map_cons, List.map_nil]
    rw [hoa 0 (by omega), hoa 1 (by omega), hoa 2 (by omega), hoa 3 (by omega)]
    rfl
  have hmaj : majority (memAt w (s + 4) P).seen = some w0 :=
    majority_eq _ _ (by rw [hseen]; simp) (by rw [hseen]; simp)
  have hall : ∀ o ∈ (memAt w (s + 4) P).seen, o = some w0 := by
    rw [hseen]; simp
  have hQ4 : (st w (s + 4) Q).pos = (st w s Q).pos := hQ _ (by omega) (by omega)
  by_cases hS : ∃ x, SafeNode w.g (st w s P).pos (st w s Q).pos x
  · obtain ⟨p, hpd, hsp, wvx, hxl, hxe, m', htr, h3, h0, hmv', hsx, hwv, hwvx, hfs, haw, hfo⟩ :=
      end_obs w hp (s + 4) P (memAt w (s + 4) P) hm4 (by rw [hc4]) hmv4 (st w s P).pos
        (st w s Q).pos hpos4 w0 hmaj hwl hwe hS
    have hfo' := hfo hall
    have hoff0 : (if decide (3 ≤ 0 % 5) then !(occAt (viewOf w (s + 4) P) wvx)
        else !(occAt (viewOf w (s + 4) P) w0)) = false := by
      rw [occ_eq w hk (s + 4) P Q hQP w0 (st w s Q).pos hwl (by rw [hpos4]; exact hwe), hQ4]
      simp
    have hc5 : CycInv w (s + 5) P 1 (st w s P).pos (w.g.nbr (st w s P).pos p) p w0 wvx
        false := by
      have := cyc_core w hp (s + 4) P m' hact4 htr 0 _ _ p hpd rfl w0 wvx false h3 h0 hmv' hsx
        hwv hwvx (by rw [hfs]; rfl) (by rw [haw]; rfl) hfo' (by simpa using hpos4)
        (by intro h; simp at h) false hoff0 (by simp)
      simpa using this
    have hcyc : ∀ k, s + 5 + k ≤ t + 1 → CycInv w (s + 5 + k) P (1 + k) (st w s P).pos
        (w.g.nbr (st w s P).pos p) p w0 wvx false := by
      intro k
      induction k with
      | zero => intro _; exact hc5
      | succ k ih =>
        intro hk'
        have := frozen_step w hk hp (s + 5 + k) P Q hQP (1 + k) _ _ (st w s Q).pos p hpd rfl
          w0 wvx hwl hwe hxl hxe (ih (by omega)) (hQ _ (by omega) (by omega))
        rw [show s + 5 + (k + 1) = s + 5 + k + 1 by omega, show 1 + (k + 1) = 1 + k + 1 by omega]
        exact this
    right
    refine ⟨p, hpd, hsp, fun r h1 h2 => ?_⟩
    by_cases hr : r ≤ s + 4
    · rw [hearly r h1 hr, ite_eq_right (by omega)]
    · obtain ⟨k, rfl⟩ : ∃ k, r = s + 5 + k := ⟨r - (s + 5), by omega⟩
      rw [(hcyc k h2).2.2.2.2.2.2.2.2.2.2.1, show s + 5 + k - (s + 4) = 1 + k by omega]
      by_cases h : 3 ≤ (1 + k) % 5
      · rw [ite_eq_left h, ite_eq_left ⟨by omega, h⟩]
      · rw [ite_eq_right h, ite_eq_right (fun h' => h h'.2)]
  · have hS' : ∀ x, ¬ SafeNode w.g (st w s P).pos (st w s Q).pos x := fun x hx => hS ⟨x, hx⟩
    left
    refine ⟨hS', fun r h1 h2 => ?_⟩
    obtain ⟨m', htr, h3, hmv', hsx, hwv, hfo, haw, hkd⟩ :=
      end_obs_none w hp (s + 4) P _ hm4 (by rw [hc4]) hmv4 _ _ hpos4 w0 hmaj hwl hwe hS' hall
    have hn5 : NoneInv w (s + 5) P (st w s P).pos w0 :=
      none_core w hk (s + 4) P Q hQP m' hact4 htr _ _ w0 hwl hwe h3 hmv' hsx hwv hfo haw
        (hkd.trans (hkind 4 le_rfl)) hpos4 hQ4
    have hnone : ∀ k, s + 5 + k ≤ t + 1 → NoneInv w (s + 5 + k) P (st w s P).pos w0 := by
      intro k
      induction k with
      | zero => intro _; exact hn5
      | succ k ih =>
        intro hk'
        obtain ⟨ha, h3, hmv, hsx, hwv, hfo, haw, hkd, hpos⟩ := ih (by omega)
        have := none_core w hk (s + 5 + k) P Q hQP (memAt w (s + 5 + k) P) ha
          (tr_sig w.bound _ _ h3 hmv) _ _ w0 hwl hwe h3 hmv hsx hwv hfo haw hkd hpos
          (hQ _ (by omega) (by omega))
        rwa [show s + 5 + (k + 1) = s + 5 + k + 1 by omega]
    by_cases hr : r ≤ s + 4
    · exact hearly r h1 hr
    · obtain ⟨k, rfl⟩ : ∃ k, r = s + 5 + k := ⟨r - (s + 5), by omega⟩
      exact (hnone k h2).2.2.2.2.2.2.2.2

end MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Frozen

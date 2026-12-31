module

public import MobilityMatters.Survey.CollisionFreeExploration.Shared.CycStep
public import MobilityMatters.Survey.CollisionFreeExploration.Shared.FrozenStep
public import MobilityMatters.Survey.CollisionFreeExploration.Shared.OccEq
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2SafeSet

@[expose] public section

/-!
# The excursion invariant `CycInv` of the radius-2 handshake, defined once

The files `TwoRadius2Frozen` and `TwoRadius2BothCommon` each carried a copy of the excursion
invariant `CycInv` and of the one-round lemmas `cyc_core`, `cyc_step`. The copies had the same
elaborated types; they are stated here once, and the two files keep their old names as thin
applications.

| Source | Lean name | Status |
|---|---|---|
| `TwoRadius2Algo` handshake (Papin2026Deterministic, Def. 4.1, p. 5), excursion invariant | `CycInvDefs.CycInv` | DEFINED |
| entry of the view; end of the observation; frozen-agent round | `CycInvDefs.viewOf_entry`, `CycInvDefs.end_obs`, `CycInvDefs.frozen_step` | PROVED |
| one excursion round without settling | `CycInvDefs.cyc_core`, `CycInvDefs.cyc_step` | PROVED (from `CycStep`) |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.CycInvDefs

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2SafeSet

/-- The **excursion invariant** of an agent with a safe port `p` of its base `b` (node `x`):
at the round start with counter `c` it is in mode 3, away exactly at `c % 5 ∈ {3, 4}`. -/
def CycInv (w : CFInstance) (r : ℕ) (P : Fin w.k) (c : ℕ) (b x : Fin w.g.n) (p : ℕ)
    (wv wvx : List ℕ) (fo : Bool) : Prop :=
  Active w r P ∧ (memAt w r P).mode = 3 ∧ (memAt w r P).cnt = c ∧
    (memAt w r P).moved = false ∧ (memAt w r P).sx = some p ∧ (memAt w r P).wv = wv ∧
    (memAt w r P).wvx = wvx ∧ (memAt w r P).fSelf = decide (4 ≤ c) ∧
    (memAt w r P).away = decide (3 ≤ c % 5) ∧ (memAt w r P).fOther = fo ∧
    (st w r P).pos = (if 3 ≤ c % 5 then x else b) ∧
    (3 ≤ c % 5 → (st w r P).entry = some (w.g.back b p))

/-- The core step of the excursion cycle. If an active agent in round `r` follows `signalStep` with a memory `m` in mode 3 that satisfies the excursion invariant data for counter `c` (safe port `p` of base `b` leading to `x`, walks `wv`, `wvx`, flag `fo`), and the stop condition `hns` is false, then `CycInv` holds for round `r + 1` with counter `c + 1` and flag `fo || off`. -/
theorem cyc_core (w : CFInstance) (hp : w.g.PortsOk) (r : ℕ) (P : Fin w.k) (m : Mem)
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
  CycStep.cyc_core w hp r P m hact htr c b x p hpd hx wv wvx fo hm3 hc hmv hsx hwv hwvx hfs haw
    hfo hpos hent off hoff hns

/-- One excursion round from `CycInv` at counter `c`: if the agent does not settle (`hns`), then `CycInv` holds in round `r + 1` at counter `c + 1`, with the other-agent-off flag updated by the observed off-base value. -/
theorem cyc_step (w : CFInstance) (hp : w.g.PortsOk) (r : ℕ) (P : Fin w.k) (c : ℕ)
    (b x : Fin w.g.n) (p : ℕ) (hpd : p < w.g.deg b) (hx : w.g.nbr b p = x)
    (wv wvx : List ℕ) (fo : Bool) (h : CycInv w r P c b x p wv wvx fo)
    (hns : ((decide (4 ≤ c) || decide (3 ≤ c % 5)) && (fo ||
      (if decide (3 ≤ c % 5) then !(occAt (viewOf w r P) wvx)
        else !(occAt (viewOf w r P) wv)))) = false) :
    CycInv w (r + 1) P (c + 1) b x p wv wvx (fo ||
      (if decide (3 ≤ c % 5) then !(occAt (viewOf w r P) wvx)
        else !(occAt (viewOf w r P) wv))) :=
  CycStep.cyc_step w hp r P c b x p hpd hx wv wvx fo h hns

/-- The entry port in the view of an agent is its recorded entry port in the state. -/
theorem viewOf_entry (w : CFInstance) (r : ℕ) (P : Fin w.k) :
    (viewOf w r P).entry = (st w r P).entry := rfl

/-- **The end of the observation** with a safe node: the least safe port `p`, the walk `wvx`
from its node to the other's base. Shared by `TwoRadius2Frozen` and `TwoRadius2BothCommon`. -/
theorem end_obs (w : CFInstance) (hp : w.g.PortsOk) (r : ℕ) (P : Fin w.k) (m : Mem)
    (hm : m.mode = 2) (hc : m.cnt = 5) (hmv : m.moved = false) (b y : Fin w.g.n)
    (hb : (st w r P).pos = b) (wv : List ℕ) (hmaj : majority m.seen = some wv)
    (hwl : wv.length ≤ 2) (hend : w.g.endNode b wv = some y) (hS : ∃ x, SafeNode w.g b y x) :
    ∃ p, p < w.g.deg b ∧ SafeNode w.g b y (w.g.nbr b p) ∧ ∃ wvx, wvx.length ≤ 2 ∧
      w.g.endNode (w.g.nbr b p) wvx = some y ∧ ∃ m' : Mem,
        tr w.bound m (viewOf w r P) = signalStep w.bound m' (viewOf w r P) ∧ m'.mode = 3 ∧
        m'.cnt = 0 ∧ m'.moved = false ∧ m'.sx = some p ∧ m'.wv = wv ∧ m'.wvx = wvx ∧
        m'.fSelf = false ∧ m'.away = false ∧
        ((∀ o ∈ m.seen, o = some wv) → m'.fOther = false) := by
  subst hb
  have hdeg : (viewOf w r P).deg = w.g.deg (st w r P).pos := rfl
  obtain ⟨x, hx⟩ := hS
  obtain ⟨q, hq, hqx⟩ := hx.1
  have hsq : safePort (viewOf w r P) wv q = true :=
    (safePort_viewOf_iff w hp r P wv y hwl hend q hq).2 (by rw [hqx]; exact hx)
  have hsome : ((List.range (viewOf w r P).deg).find? (safePort (viewOf w r P) wv)).isSome :=
    List.find?_isSome.2 ⟨q, List.mem_range.2 (by rw [hdeg]; exact hq), hsq⟩
  obtain ⟨p, hfind⟩ := Option.isSome_iff_exists.1 hsome
  have hpd : p < w.g.deg (st w r P).pos := by
    have := List.mem_of_find?_eq_some hfind
    rw [List.mem_range, hdeg] at this; exact this
  have hsp : SafeNode w.g (st w r P).pos y (w.g.nbr (st w r P).pos p) :=
    (safePort_viewOf_iff w hp r P wv y hwl hend p hpd).1 (List.find?_some hfind)
  obtain ⟨ws, hws, hwsl, hwse⟩ := walkFrom_viewOf w hp r P wv y hwl hend p hpd hsp
  refine ⟨p, hpd, hsp, ws, hwsl, hwse,
    { m with
      mode := 3, cnt := 0, wv := wv, sx := some p, wvx := ws,
      fOther := m.seen.any (fun o => o ≠ some wv), fSelf := false, away := false },
    ?_, rfl, rfl, hmv, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · rw [tr_end w.bound m _ hm hc hmv]
    simp only [endObs, hmaj, Option.getD_some, hfind, hws]
  · intro hall
    simp only [List.any_eq_false]
    intro o ho
    simp [hall o ho]

/-- One excursion round while the other agent is on the base `y` the agent designated. Shared by `TwoRadius2Frozen` and `TwoRadius2BothCommon`. -/
theorem frozen_step (w : CFInstance) (hk : w.k = 2) (hp : w.g.PortsOk) (r : ℕ) (P Q : Fin w.k)
    (hQP : Q ≠ P) (c : ℕ) (b x y : Fin w.g.n) (p : ℕ) (hpd : p < w.g.deg b)
    (hx : w.g.nbr b p = x) (wv wvx : List ℕ) (hwl : wv.length ≤ 2)
    (hwe : w.g.endNode b wv = some y) (hxl : wvx.length ≤ 2) (hxe : w.g.endNode x wvx = some y)
    (h : CycInv w r P c b x p wv wvx false) (hQ : (st w r Q).pos = y) :
    CycInv w (r + 1) P (c + 1) b x p wv wvx false := by
  exact FrozenStep.frozen_step_abs w r P Q c b x y wv wvx hwl hwe hxl hxe
    (CycInv w r P c b x p wv wvx false) (fun fo => CycInv w (r + 1) P (c + 1) b x p wv wvx fo)
    (fun h => h.2.2.2.2.2.2.2.2.2.2.1) (fun ws z hl he => OccEq.occ_eq w hk r P Q hQP ws z hl he)
    (fun hns h => cyc_step w hp r P c b x p hpd hx wv wvx false h hns) h hQ

end MobilityMatters.Survey.CollisionFreeExploration.CycInvDefs

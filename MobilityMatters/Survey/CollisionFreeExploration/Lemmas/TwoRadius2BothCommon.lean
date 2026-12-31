module

public import MobilityMatters.Survey.CollisionFreeExploration.Shared.Count5
public import MobilityMatters.Survey.CollisionFreeExploration.Shared.FrozenStep
public import MobilityMatters.Survey.CollisionFreeExploration.Shared.CycStep
public import MobilityMatters.Survey.CollisionFreeExploration.Shared.CycInv
public import MobilityMatters.Survey.CollisionFreeExploration.Shared.OccEq
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.Shared.Helpers13
public import MobilityMatters.Survey.CollisionFreeExploration.Lemmas.TwoRadius2SafeSet
public import MobilityMatters.Survey.CollisionFreeExploration.Shared.TrStop
public import MobilityMatters.Survey.CollisionFreeExploration.Shared.SigSettle
public import MobilityMatters.Survey.CollisionFreeExploration.Shared.ActiveSucc
public import MobilityMatters.Survey.CollisionFreeExploration.Shared.EntrySucc
public import MobilityMatters.Survey.CollisionFreeExploration.Shared.ObsRun
public import MobilityMatters.Survey.CollisionFreeExploration.Shared.ActiveOfMode

@[expose] public section

/-!
# The radius-2 handshake when both bases have a safe node

The observation and excursion proof is shared by the safety and liveness parts of the
`two_radius_2` variant. The five observations identify the other base. Each agent
then follows the cycle of two stays, one move to a safe node, one stay there, and one
move back, until both agents have been off their bases. The second agent leaves its
base in round `TB + 6`. Both begin settling in round `TB + 7` and are on their bases
in mode 4 at the start of round `TB + 8`.

| Source | Lean name | Status |
|---|---|---|
| `TwoRadius2Algo` handshake, using common-neighbour priority from Papin2026Deterministic, Def. 4.1, p. 5 | `both_safe_timeline` | PROVED |
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2BothCommon

open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Run
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2SafeSet

/-! ## Helpers: one round of the observation and of the excursion -/

/-- One round of `signalStep` in which the agent settles. If the agent has a safe port `p` recorded (`m.sx = some p`), `off` is the observed off-base flag (the other agent is not on the walk `wvx` when away, or `wv` otherwise), and `(fSelf || away) && (fOther || off)` holds, then the next memory is in mode 4 with counter 1 and `away = false`. The move is `.move (v.entry.getD 0)` (back to the base) if the agent was away, and `.stay` otherwise. -/
theorem sig_settle (N : ℕ) (m : Mem) (v : View) (p : ℕ) (hsx : m.sx = some p) (off : Bool)
    (hoff : (if m.away then !(occAt v m.wvx) else !(occAt v m.wv)) = off)
    (hs : ((m.fSelf || m.away) && (m.fOther || off)) = true) :
    (signalStep N m v).1.mode = 4 ∧ (signalStep N m v).1.cnt = 1 ∧
      (signalStep N m v).1.away = false ∧
      (signalStep N m v).2 = if m.away then .move (v.entry.getD 0) else .stay :=
  SigSettle.sig_settle N m v p hsx off hoff hs

/-- If the transition `tr` of any memory `m0` in any view outputs `.stop`, the resulting memory is in mode `6` or more. The cases are split along the mode branches, using `sig_stop`, `settle_stop` and `js_stop`. -/
theorem tr_stop (N : ℕ) (m0 : Mem) (v : View) (h : (tr N m0 v).2 = .stop) :
    6 ≤ (tr N m0 v).1.mode :=
  TrStop.tr_stop N m0 v h

/-- A stopped agent is in mode `6` or more. -/
theorem stopped_mode (w : CFInstance) (i : Fin w.k) :
    ∀ t, (st w t i).stopped = true → 6 ≤ (memAt w t i).mode :=
  ActiveOfMode.stopped_mode w i

/-- An agent in a mode from `1` to `5` acts. -/
theorem active_of_mode (w : CFInstance) (t : ℕ) (i : Fin w.k) (h1 : (memAt w t i).mode ≠ 0)
    (h6 : (memAt w t i).mode < 6) : Active w t i :=
  ActiveOfMode.active_of_mode w t i h1 h6

/-- An active agent `P` that does not stop in round `r` is still active in round `r + 1`. -/
theorem active_succ (w : CFInstance) (r : ℕ) (P : Fin w.k) (h : Active w r P)
    (hs : (tr w.bound (memAt w r P) (viewOf w r P)).2 ≠ .stop) : Active w (r + 1) P :=
  ActiveSucc.active_succ w r P h hs

/-- The entry port of an active agent after round `r`: if its action is `.move q` with `q` a valid port of its node, it is the back port of `q`; otherwise it is unchanged. -/
theorem entry_succ (w : CFInstance) (r : ℕ) (P : Fin w.k) (h : Active w r P) :
    (st w (r + 1) P).entry = match (tr w.bound (memAt w r P) (viewOf w r P)).2 with
      | .move q => if q < w.g.deg (st w r P).pos then some (w.g.back (st w r P).pos q)
          else (st w r P).entry
      | _ => (st w r P).entry :=
  EntrySucc.entry_succ w r P h

/-- The entry port in the view of an agent is its recorded entry port in the state. -/
theorem viewOf_entry (w : CFInstance) (r : ℕ) (P : Fin w.k) :
    (viewOf w r P).entry = (st w r P).entry :=
  MobilityMatters.Survey.CollisionFreeExploration.CycInvDefs.viewOf_entry w r P

/-- The **excursion invariant** of an agent with a safe port `p` of its base `b` (node `x`):
at the round start with counter `c` it is in mode 3, away exactly at `c % 5 ∈ {3, 4}`. -/
abbrev CycInv (w : CFInstance) (r : ℕ) (P : Fin w.k) (c : ℕ) (b x : Fin w.g.n) (p : ℕ)
    (wv wvx : List ℕ) (fo : Bool) : Prop :=
  MobilityMatters.Survey.CollisionFreeExploration.CycInvDefs.CycInv w r P c b x p wv wvx fo

/-- The core step of the excursion cycle. If an active agent in round `r` follows `signalStep` with a memory `m` in mode 3 that satisfies the excursion invariant data for counter `c` (safe port `p` of base `b` leading to `x`, walks `wv`, `wvx`, flag `fo`), and the stop condition `hns` is false, then `CycInv` holds for round `r + 1` with counter `c + 1` and flag `fo || off`. The agent moves out at `c % 5 = 2` and back at `c % 5 = 4`, using `PortsOk` for the back port. -/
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
  MobilityMatters.Survey.CollisionFreeExploration.CycInvDefs.cyc_core w hp r P m hact htr c b x p hpd hx wv wvx fo hm3 hc hmv hsx hwv hwvx hfs haw
    hfo hpos hent off hoff hns

/-- The core settling step of the excursion. Under the same data as `cyc_core` but with the settle condition `hs` true, the agent is active in round `r + 1`, in mode 4 with counter 1 and `away = false`, and at its base `b`. If it was away it returns through its entry port; otherwise it stays. -/
theorem cyc_settle_core (w : CFInstance) (hp : w.g.PortsOk) (r : ℕ) (P : Fin w.k) (m : Mem)
    (hact : Active w r P)
    (htr : tr w.bound (memAt w r P) (viewOf w r P) = signalStep w.bound m (viewOf w r P))
    (c : ℕ) (b x : Fin w.g.n) (p : ℕ) (hpd : p < w.g.deg b) (hx : w.g.nbr b p = x)
    (wv wvx : List ℕ) (fo : Bool)
    (hsx : m.sx = some p)
    (hwv : m.wv = wv) (hwvx : m.wvx = wvx) (hfs : m.fSelf = decide (4 ≤ c))
    (haw : m.away = decide (3 ≤ c % 5)) (hfo : m.fOther = fo)
    (hpos : (st w r P).pos = if 3 ≤ c % 5 then x else b)
    (hent : 3 ≤ c % 5 → (st w r P).entry = some (w.g.back b p))
    (off : Bool)
    (hoff : (if decide (3 ≤ c % 5) then !(occAt (viewOf w r P) wvx)
      else !(occAt (viewOf w r P) wv)) = off)
    (hs : ((decide (4 ≤ c) || decide (3 ≤ c % 5)) && (fo || off)) = true) :
    Active w (r + 1) P ∧ (memAt w (r + 1) P).mode = 4 ∧ (memAt w (r + 1) P).cnt = 1 ∧
      (memAt w (r + 1) P).away = false ∧ (st w (r + 1) P).pos = b := by
  obtain ⟨h1, h2, h3, h4⟩ := sig_settle w.bound m (viewOf w r P) p hsx off
    (by rw [haw, hwvx, hwv]; exact hoff) (by rw [hfs, haw, hfo]; exact hs)
  have hmem : memAt w (r + 1) P = (signalStep w.bound m (viewOf w r P)).1 :=
    (memAt_succ_active w r P hact).trans (congrArg Prod.fst htr)
  have hpos' : (st w (r + 1) P).pos = w.g.after (st w r P).pos
      (signalStep w.bound m (viewOf w r P)).2 :=
    (pos_succ_active w r P hact).trans (congrArg (w.g.after (st w r P).pos) (congrArg Prod.snd htr))
  have hback := hp.1 b p hpd
  rw [hx] at hback
  refine ⟨active_succ w r P hact (by rw [htr, h4]; split_ifs <;> simp), by rw [hmem, h1],
    by rw [hmem, h2], by rw [hmem, h3], ?_⟩
  rw [hpos', h4, haw]
  by_cases h3c : 3 ≤ c % 5
  · simp only [h3c, decide_true, ite_true, CFGraph.after, viewOf_entry, hent h3c, Option.getD_some, hpos]
    rw [ite_eq_left hback.1]; exact hback.2.1
  · simp only [h3c, decide_false, CFGraph.after, hpos]
    simp

/-- The **observation**: an agent in mode 2 stays and records what it sees. -/
theorem obs_run (w : CFInstance) (s : ℕ) (P : Fin w.k) (hact : Active w s P)
    (hm : (memAt w s P).mode = 2) (hc : (memAt w s P).cnt = 1) (hmv : (memAt w s P).moved = false) :
    ∀ k, k ≤ 4 → Active w (s + k) P ∧ (memAt w (s + k) P).mode = 2 ∧
      (memAt w (s + k) P).cnt = 1 + k ∧ (memAt w (s + k) P).moved = false ∧
      (memAt w (s + k) P).seen =
        (memAt w s P).seen ++ (List.range k).map (fun j => otherAt (viewOf w (s + j) P)) ∧
      (st w (s + k) P).pos = (st w s P).pos ∧ (st w (s + k) P).entry = (st w s P).entry :=
  ObsRun.obs_run w s P hact hm hc hmv

/-- **The end of the observation** with a safe node: the least safe port `p`, the walk `wvx`
from its node to the other's base. -/
theorem end_obs (w : CFInstance) (hp : w.g.PortsOk) (r : ℕ) (P : Fin w.k) (m : Mem)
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
theorem occ_eq (w : CFInstance) (hk : w.k = 2) (r : ℕ) (P Q : Fin w.k) (hQP : Q ≠ P)
    (ws : List ℕ) (y : Fin w.g.n) (hl : ws.length ≤ 2)
    (he : w.g.endNode (st w r P).pos ws = some y) :
    occAt (viewOf w r P) ws = decide ((st w r Q).pos = y) :=
  OccEq.occ_eq w hk r P Q hQP ws y hl he

/-- One excursion round from `CycInv` at counter `c`: if the agent does not settle (`hns`), then `CycInv` holds in round `r + 1` at counter `c + 1`, with the other-agent-off flag updated by the observed off-base value. It is the shared `CycInvDefs.cyc_step`. -/
theorem cyc_step (w : CFInstance) (hp : w.g.PortsOk) (r : ℕ) (P : Fin w.k) (c : ℕ)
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
theorem frozen_step (w : CFInstance) (hk : w.k = 2) (hp : w.g.PortsOk) (r : ℕ) (P Q : Fin w.k)
    (hQP : Q ≠ P) (c : ℕ) (b x y : Fin w.g.n) (p : ℕ) (hpd : p < w.g.deg b)
    (hx : w.g.nbr b p = x) (wv wvx : List ℕ) (hwl : wv.length ≤ 2)
    (hwe : w.g.endNode b wv = some y) (hxl : wvx.length ≤ 2) (hxe : w.g.endNode x wvx = some y)
    (h : CycInv w r P c b x p wv wvx false) (hQ : (st w r Q).pos = y) :
    CycInv w (r + 1) P (c + 1) b x p wv wvx false :=
  MobilityMatters.Survey.CollisionFreeExploration.CycInvDefs.frozen_step w hk hp r P Q hQP c b x y p hpd hx wv wvx hwl hwe hxl hxe h hQ

/-- The settling round of an agent in the excursion that has been away and has seen the other
off its base. -/
theorem cyc_settle (w : CFInstance) (hk : w.k = 2) (hp : w.g.PortsOk) (r : ℕ) (P Q : Fin w.k)
    (hQP : Q ≠ P) (c : ℕ) (b x y : Fin w.g.n) (p : ℕ) (hpd : p < w.g.deg b)
    (hx : w.g.nbr b p = x) (wv wvx : List ℕ) (hwl : wv.length ≤ 2)
    (hwe : w.g.endNode b wv = some y) (hxl : wvx.length ≤ 2) (hxe : w.g.endNode x wvx = some y)
    (fo : Bool) (h : CycInv w r P c b x p wv wvx fo) (hc3 : 3 ≤ c)
    (hQ : fo = true ∨ (st w r Q).pos ≠ y) :
    Active w (r + 1) P ∧ (memAt w (r + 1) P).mode = 4 ∧ (memAt w (r + 1) P).cnt = 1 ∧
      (memAt w (r + 1) P).away = false ∧ (st w (r + 1) P).pos = b := by
  obtain ⟨ha, h3, hc, hmv, hsx, hwv, hwvx, hfs, haw, hfo, hpos, hent⟩ := h
  refine cyc_settle_core w hp r P (memAt w r P) ha (tr_sig w.bound _ _ h3 hmv) c b x p hpd hx
    wv wvx fo hsx hwv hwvx hfs haw hfo hpos hent _ rfl ?_
  have hS : (decide (4 ≤ c) || decide (3 ≤ c % 5)) = true := by
    by_cases h4 : 4 ≤ c
    · simp [h4]
    · simp [show c = 3 by omega]
  rw [hS, Bool.true_and]
  rcases hQ with hf | hQ
  · simp [hf]
  · by_cases h3' : 3 ≤ c % 5
    · rw [ite_eq_left h3'] at hpos
      rw [occ_eq w hk r P Q hQP wvx y hxl (by rw [hpos]; exact hxe)]
      simp [h3', hQ]
    · rw [ite_eq_right h3'] at hpos
      rw [occ_eq w hk r P Q hQP wv y hwl (by rw [hpos]; exact hwe)]
      simp [h3', hQ]

/-- Counting lemma for five observations: if each of five entries `o0 … o4` either satisfies its exceptional proposition `Pi` or equals `a`, and at most two propositions hold, then `a` occurs at least three times in the list `[o0, o1, o2, o3, o4]`. -/
theorem count5 (a : Option (List ℕ)) (o0 o1 o2 o3 o4 : Option (List ℕ)) (P0 P1 P2 P3 P4 : Prop)
    [Decidable P0] [Decidable P1] [Decidable P2] [Decidable P3] [Decidable P4]
    (h0 : P0 ∨ o0 = a) (h1 : P1 ∨ o1 = a) (h2 : P2 ∨ o2 = a) (h3 : P3 ∨ o3 = a)
    (h4 : P4 ∨ o4 = a)
    (hb : (if P0 then 1 else 0) + (if P1 then 1 else 0) + (if P2 then 1 else 0) +
      (if P3 then 1 else 0) + (if P4 then 1 else 0) ≤ 2) :
    3 ≤ [o0, o1, o2, o3, o4].count a := by
  exact Count5.count5 a o0 o1 o2 o3 o4 P0 P1 P2 P3 P4 h0 h1 h2 h3 h4 hb

/-- One excursion round on the base (counter at most 2): the agent records whether the other is
off the base `y`. -/
theorem base_step (w : CFInstance) (hk : w.k = 2) (hp : w.g.PortsOk) (r : ℕ) (P Q : Fin w.k)
    (hQP : Q ≠ P) (c : ℕ) (b x y : Fin w.g.n) (p : ℕ) (hpd : p < w.g.deg b)
    (hx : w.g.nbr b p = x) (wv wvx : List ℕ) (hwl : wv.length ≤ 2)
    (hwe : w.g.endNode b wv = some y) (fo : Bool) (h : CycInv w r P c b x p wv wvx fo)
    (hc : c ≤ 2) :
    CycInv w (r + 1) P (c + 1) b x p wv wvx (fo || !decide ((st w r Q).pos = y)) := by
  have hpos := h.2.2.2.2.2.2.2.2.2.2.1
  rw [ite_eq_right (show ¬ 3 ≤ c % 5 by omega)] at hpos
  have hoff : (if decide (3 ≤ c % 5) then !(occAt (viewOf w r P) wvx)
      else !(occAt (viewOf w r P) wv)) = !decide ((st w r Q).pos = y) := by
    rw [ite_eq_right (by simp; omega), occ_eq w hk r P Q hQP wv y hwl (by rw [hpos]; exact hwe)]
  have := cyc_step w hp r P c b x p hpd hx wv wvx fo h
    (by rw [hoff]; simp [show ¬ 4 ≤ c by omega, show ¬ 3 ≤ c % 5 by omega])
  rwa [hoff] at this


/-- When both bases have a safe node, the agents stay distinct through round `TB + 7`
and are settled at the start of round `TB + 8`. -/
theorem both_safe_timeline (w : CFInstance) (hw : WellFormed axes_two_radius_2 w)
    (T TB r0 : ℕ) (A B : Fin w.k) (hAB : A ≠ B) (hd : (st w T A).pos ≠ (st w T B).pos)
    (hnear : Near w.g (st w T A).pos (st w T B).pos)
    (hA : (memAt w T A).mode = 2 ∧ (memAt w T A).cnt = 1 ∧
      (memAt w T A).seen = [otherAt (viewOf w T A)] ∧
      (memAt w T A).last = otherAt (viewOf w T A) ∧
      (memAt w T A).moved = false ∧ (memAt w T A).ox = none ∧ (memAt w T A).kind = .none)
    (hr0 : (r0 = T ∧ TB = T) ∨ (T ≤ r0 ∧ TB = r0 + 1))
    (hBpos : ∀ r, T ≤ r → r ≤ TB → (st w r B).pos = (st w T B).pos)
    (hB : (memAt w TB B).mode = 2 ∧ (memAt w TB B).cnt = 1 ∧
      (memAt w TB B).seen = [otherAt (viewOf w r0 B)] ∧
      (memAt w TB B).last = otherAt (viewOf w r0 B) ∧
      (memAt w TB B).moved = false ∧ (memAt w TB B).ox = none ∧ (memAt w TB B).kind = .none)
    (hSA : ∃ x, SafeNode w.g (st w T A).pos (st w T B).pos x)
    (hSB : ∃ x, SafeNode w.g (st w T B).pos (st w T A).pos x) :
    (∀ t, T ≤ t → t ≤ TB + 7 → (st w t A).pos ≠ (st w t B).pos) ∧
      (Active w (TB + 8) A ∧ Active w (TB + 8) B ∧
        (memAt w (TB + 8) A).mode = 4 ∧ (memAt w (TB + 8) A).cnt = 1 ∧
        (memAt w (TB + 8) A).away = false ∧
        (memAt w (TB + 8) B).mode = 4 ∧ (memAt w (TB + 8) B).cnt = 1 ∧
        (memAt w (TB + 8) B).away = false ∧
        (st w (TB + 8) A).pos = (st w T A).pos ∧
        (st w (TB + 8) B).pos = (st w T B).pos) := by
  have hk : w.k = 2 := hw.2.2.2.1.1
  have hp : w.g.PortsOk := hw.1
  have hBA : B ≠ A := Ne.symm hAB
  obtain ⟨a1, a2, a3, -, a5, -, -⟩ := hA
  obtain ⟨b1, b2, b3, -, b5, -, -⟩ := hB
  have hTB : T ≤ TB := by omega
  have hactA : Active w T A := active_of_mode w T A (by rw [a1]; decide) (by rw [a1]; decide)
  have hactB : Active w TB B := active_of_mode w TB B (by rw [b1]; decide) (by rw [b1]; decide)
  have obsA := obs_run w T A hactA a1 a2 a5
  have obsB := obs_run w TB B hactB b1 b2 b5
  set u := (st w T A).pos with hu
  set v := (st w T B).pos with hv
  have hposA4 : ∀ k, k ≤ 4 → (st w (T + k) A).pos = u := fun k hk4 => (obsA k hk4).2.2.2.2.2.1
  -- `B` on its base up to round `TB + 4`
  have hB4 : ∀ r, T ≤ r → r ≤ TB + 4 → (st w r B).pos = v := by
    intro r h1 h2
    by_cases h : r ≤ TB
    · exact hBpos r h1 h
    · have hps := (obsB (r - TB) (by omega)).2.2.2.2.2.1
      rw [show TB + (r - TB) = r by omega] at hps
      rw [hps]; exact hBpos TB hTB le_rfl
  -- the walks to the other base
  obtain ⟨wvA, hoA⟩ := Option.isSome_iff_exists.1
    ((otherAt_viewOf_isSome_iff w T A B hk hBA).2 hnear)
  obtain ⟨hwlA, hweA⟩ := otherAt_viewOf_some w T A B hk hBA wvA hoA
  obtain ⟨wvB, hoB⟩ := Option.isSome_iff_exists.1
    ((otherAt_viewOf_isSome_iff w T B A hk hAB).2 (near_symm w.g hp hnear))
  obtain ⟨hwlB, hweB⟩ := otherAt_viewOf_some w T B A hk hAB wvB hoB
  -- `A` ends its observation
  have hseenA : ∀ o ∈ (memAt w (T + 4) A).seen, o = some wvA := by
    rw [(obsA 4 le_rfl).2.2.2.2.1, a3]
    intro o ho
    simp only [List.mem_append, List.mem_singleton, List.mem_map, List.mem_range] at ho
    rcases ho with rfl | ⟨j, hj, rfl⟩
    · exact hoA
    · rw [← hoA]
      apply otherAt_congr
      intro i
      by_cases hi : i = A
      · rw [hi, hposA4 j (by omega)]
      · rw [other_eq w hk hBA hi, hB4 (T + j) (by omega) (by omega)]
  have hlenA : (memAt w (T + 4) A).seen.length = 5 := by
    rw [(obsA 4 le_rfl).2.2.2.2.1, a3]; simp
  have hmajA : majority (memAt w (T + 4) A).seen = some wvA := by
    apply majority_eq _ _ (by omega)
    rw [List.count_eq_length.2 (fun b hb => (hseenA b hb).symm), hlenA]; omega
  obtain ⟨oa1, oa2, oa3, oa4, -, -, -⟩ := obsA 4 le_rfl
  obtain ⟨pA, hpdA, hsA, wvxA, hxlA, hxeA, mA, htrA, m3, m0, mmv, msx, mwv, mwvx, mfs, maw, mfo⟩ :=
    end_obs w hp (T + 4) A (memAt w (T + 4) A) oa2 oa3 oa4 u v (hposA4 4 le_rfl) wvA hmajA hwlA
      hweA hSA
  set xA := w.g.nbr u pA with hxA
  have C5 : CycInv w (T + 4 + 1) A (0 + 1) u xA pA wvA wvxA (false || !decide ((st w (T + 4) B).pos = v)) :=
    cyc_core w hp (T + 4) A mA oa1 htrA 0 u xA pA hpdA rfl wvA wvxA false m3 m0 mmv msx mwv mwvx
      (by rw [mfs]; decide) (by rw [maw]; decide) (mfo hseenA) (by simp [hposA4 4 le_rfl])
      (by intro h; simp at h) _
      (by rw [ite_eq_right (by decide), occ_eq w hk (T + 4) A B hBA wvA v hwlA
        (by rw [hposA4 4 le_rfl]; exact hweA)]) (by simp)
  rw [hB4 (T + 4) (by omega) (by omega)] at C5
  simp only [decide_true, Bool.not_true, Bool.or_false] at C5
  -- `A`'s excursion while `B` is on its base
  have Ainv : ∀ n, (∀ r, T ≤ r → r ≤ T + 4 + n → (st w r B).pos = v) →
      CycInv w (T + 5 + n) A (n + 1) u xA pA wvA wvxA false := by
    intro n
    induction n with
    | zero => intro _; exact C5
    | succ n ih =>
      intro hBn
      exact frozen_step w hk hp (T + 5 + n) A B hBA (n + 1) u xA v pA hpdA rfl wvA wvxA hwlA
        hweA hxlA hxeA (ih (fun r h1 h2 => hBn r h1 (by omega))) (hBn _ (by omega) (by omega))
  have hxAu : xA ≠ u := hp.2.1 u pA hpdA
  have posA : ∀ r, T ≤ r → (∀ r', T ≤ r' → r' < r → (st w r' B).pos = v) →
      (st w r A).pos = if T + 4 ≤ r ∧ 3 ≤ (r - (T + 4)) % 5 then xA else u := by
    intro r h1 hBr
    by_cases h4 : r ≤ T + 4
    · rw [ite_eq_right (by omega)]
      have := hposA4 (r - T) (by omega)
      rwa [show T + (r - T) = r by omega] at this
    · have hI := (Ainv (r - T - 5) (fun r' h1 h2 => hBr r' h1 (by omega))).2.2.2.2.2.2.2.2.2.2.1
      rw [show T + 5 + (r - T - 5) = r by omega] at hI
      rw [hI]
      have e : 3 ≤ (r - T - 5 + 1) % 5 ↔ (T + 4 ≤ r ∧ 3 ≤ (r - (T + 4)) % 5) := by
        constructor <;> intro h <;> omega
      simp only [e]
  -- `B` ends its observation: the majority is `A`'s base
  have goodB : ∀ r, T ≤ r → r ≤ TB + 3 → ¬ (T + 4 ≤ r ∧ 3 ≤ (r - (T + 4)) % 5) →
      otherAt (viewOf w r B) = some wvB := by
    intro r h1 h2 hn
    rw [← hoB]
    apply otherAt_congr
    intro i
    by_cases hi : i = A
    · rw [hi, posA r h1 (fun r' h1' h2' => hB4 r' h1' (by omega)), ite_eq_right hn]
    · rw [other_eq w hk hBA hi, hB4 r h1 (by omega)]
  have hseenB : (memAt w (TB + 4) B).seen = [otherAt (viewOf w r0 B), otherAt (viewOf w TB B),
      otherAt (viewOf w (TB + 1) B), otherAt (viewOf w (TB + 2) B),
      otherAt (viewOf w (TB + 3) B)] := by
    rw [(obsB 4 le_rfl).2.2.2.2.1, b3]; simp [List.range_succ]
  have hgood : ∀ r, T ≤ r → r ≤ TB + 3 →
      (T + 4 ≤ r ∧ 3 ≤ (r - (T + 4)) % 5) ∨ otherAt (viewOf w r B) = some wvB := by
    intro r h1 h2
    by_cases h : T + 4 ≤ r ∧ 3 ≤ (r - (T + 4)) % 5
    · exact Or.inl h
    · exact Or.inr (goodB r h1 h2 h)
  have hmajB : majority (memAt w (TB + 4) B).seen = some wvB := by
    apply majority_eq _ _ (by rw [hseenB]; simp)
    rw [hseenB]
    apply count5 _ _ _ _ _ _ _ _ _ _ _ (hgood r0 (by omega) (by omega)) (hgood TB hTB (by omega))
      (hgood (TB + 1) (by omega) (by omega)) (hgood (TB + 2) (by omega) (by omega))
      (hgood (TB + 3) (by omega) (by omega))
    split_ifs <;> omega
  obtain ⟨ob1, ob2, ob3, ob4, -, ob6, -⟩ := obsB 4 le_rfl
  have hposB4 : (st w (TB + 4) B).pos = v := hB4 (TB + 4) (by omega) le_rfl
  obtain ⟨pB, hpdB, hsB, wvxB, hxlB, hxeB, mB, htrB, n3, n0, nmv, nsx, nwv, nwvx, nfs, naw, -⟩ :=
    end_obs w hp (TB + 4) B (memAt w (TB + 4) B) ob2 ob3 ob4 v u hposB4 wvB hmajB hwlB
      hweB hSB
  set xB := w.g.nbr v pB with hxB
  have D5 : CycInv w (TB + 4 + 1) B (0 + 1) v xB pB wvB wvxB
      (mB.fOther || !decide ((st w (TB + 4) A).pos = u)) :=
    cyc_core w hp (TB + 4) B mB ob1 htrB 0 v xB pB hpdB rfl wvB wvxB _ n3 n0 nmv nsx nwv nwvx
      (by rw [nfs]; decide) (by rw [naw]; decide) rfl (by simp [hposB4])
      (by intro h; simp at h) _
      (by rw [ite_eq_right (by decide), occ_eq w hk (TB + 4) B A hAB wvB u hwlB
        (by rw [hposB4]; exact hweB)]) (by simp)
  have D6 := base_step w hk hp (TB + 4 + 1) B A hAB (0 + 1) v xB u pB hpdB rfl wvB wvxB hwlB hweB
    _ D5 (by omega)
  have D7 := base_step w hk hp (TB + 4 + 1 + 1) B A hAB (0 + 1 + 1) v xB u pB hpdB rfl wvB wvxB
    hwlB hweB _ D6 (by omega)
  have hB5 : (st w (TB + 4 + 1) B).pos = v := by
    rw [D5.2.2.2.2.2.2.2.2.2.2.1]; simp
  have hB6' : (st w (TB + 4 + 1 + 1) B).pos = v := by
    rw [D6.2.2.2.2.2.2.2.2.2.2.1]; simp
  have hB7 : (st w (TB + 4 + 1 + 1 + 1) B).pos = xB := by
    rw [D7.2.2.2.2.2.2.2.2.2.2.1]; simp
  have hB6 : ∀ r, T ≤ r → r ≤ TB + 6 → (st w r B).pos = v := by
    intro r h1 h2
    rcases (show r ≤ TB + 4 ∨ r = TB + 4 + 1 ∨ r = TB + 4 + 1 + 1 by omega) with h | h | h
    · exact hB4 r h1 h
    · rw [h]; exact hB5
    · rw [h]; exact hB6'
  have hxBv : xB ≠ v := hp.2.1 v pB hpdB
  have hxBu : xB ≠ u := hsB.2.1
  have hxAv : xA ≠ v := hsA.2.1
  have hxAB : xA ≠ xB := by
    intro h
    exact safeNode_disjoint w.g hp hsA (by rw [h]; exact hsB)
  -- `A` at the round starts up to `TB + 7`
  have posA7 : ∀ r, T ≤ r → r ≤ TB + 7 →
      (st w r A).pos = if T + 4 ≤ r ∧ 3 ≤ (r - (T + 4)) % 5 then xA else u :=
    fun r h1 h2 => posA r h1 (fun r' h1' h2' => hB6 r' h1' (by omega))
  have hAu : ∀ r, T ≤ r → r ≤ TB + 7 →
      ((st w r A).pos = u ↔ ¬ (T + 4 ≤ r ∧ 3 ≤ (r - (T + 4)) % 5)) := by
    intro r h1 h2
    rw [posA7 r h1 h2]
    split_ifs with h
    · exact ⟨fun e => absurd e hxAu, fun e => absurd h e⟩
    · exact ⟨fun _ => h, fun _ => rfl⟩
  -- both settle at round `TB + 7`
  have CA := Ainv (TB + 2 - T) (fun r h1 h2 => hB6 r h1 (by omega))
  rw [show T + 5 + (TB + 2 - T) = TB + 4 + 1 + 1 + 1 by omega] at CA
  obtain ⟨sA1, sA2, sA3, sA4, sA5⟩ := cyc_settle w hk hp (TB + 4 + 1 + 1 + 1) A B hBA
    (TB + 2 - T + 1) u xA v pA hpdA rfl wvA wvxA hwlA hweA hxlA hxeA false CA (by omega)
    (Or.inr (by rw [hB7]; exact hxBv))
  obtain ⟨sB1, sB2, sB3, sB4, sB5⟩ := cyc_settle w hk hp (TB + 4 + 1 + 1 + 1) B A hAB
    (0 + 1 + 1 + 1) v xB u pB hpdB rfl wvB wvxB hwlB hweB hxlB hxeB _ D7 (by omega) (by
      by_cases e7 : (st w (TB + 4 + 1 + 1 + 1) A).pos = u
      · left
        have h7 := (hAu _ (by omega) (by omega)).1 e7
        by_cases e4 : (st w (TB + 4) A).pos = u
        · by_cases e5 : (st w (TB + 4 + 1) A).pos = u
          · by_cases e6 : (st w (TB + 4 + 1 + 1) A).pos = u
            · exfalso
              have h4 := (hAu _ (by omega) (by omega)).1 e4
              have h5 := (hAu _ (by omega) (by omega)).1 e5
              have h6 := (hAu _ (by omega) (by omega)).1 e6
              omega
            · simp [e6]
          · simp [e5]
        · simp [e4]
      · exact Or.inr e7)
  refine ⟨?_, sA1, sB1, sA2, sA3, sA4, sB2, sB3, sB4, sA5, sB5⟩
  · intro t hTt ht
    rw [posA7 t hTt ht]
    have hBt : (st w t B).pos = if t ≤ TB + 6 then v else xB := by
      split_ifs with h
      · exact hB6 t hTt h
      · rw [show t = TB + 4 + 1 + 1 + 1 by omega]; exact hB7
    rw [hBt]
    split_ifs
    · exact hxAv
    · exact hxAB
    · exact hd
    · exact fun h => hxBu h.symm

end MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2BothCommon

module

public import MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GProtocol

@[expose] public section

/-!
# Theorem 5 of [Shibata2022Almost], gathered phase: one step of the ring-size field `nv` (hub task #3480 split)

Part of the soundness proof `KnowsKT5GSound.protocol_sound` (no agent of `KnowsKT5GProtocol`
ever reports a wrong ring size). `S t i` below abbreviates `PSt.dec ((c t).st i)`, the record of
agent `i` at round `t`; `v` is its view `viewOf home (c t) i`.

| Source | Lean name | Status |
| --- | --- | --- |
| [Shibata2022Almost] §4.1, Algorithms 4-6 (own variant): `nv` never changes once set | `nv_persist` | PROVED |
| same: the four ways `nv` is set in one step | `nv_fresh` | PROVED |

Proof: `step_rec` reads the records of rounds `t` and `t + 1` off `run_inv` (`dec_enc`,
`pStep_enc`); the record-level lemmas `rec_persist`, `rec_fresh` go by rank and mode, with the
`nv` of the minor's modes (`w_nv01`, `w_nv3`, `w_nv_keep`) and of the majors' mode 0
(`m0_nv`: `if m0S2 ≠ 0 then m0S2 else m0NT`) computed once.
-/

namespace MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GStep

open MobilityMatters.Assemble.UniformDeployment
open MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GProtocol

/-- The ring-size field `nv` after one move `tokMove k tok s` of a sweep: it is set to
`s.D + 1 - s.f` exactly when no ring size is recorded yet (`s.nv = 0`), the move sees a token
(`tok = true`) and this sighting is the `(k+1)`-st of the sweep (`s.c + 1 = k + 1`); in every
other case `nv` is kept. Definitional (`rfl`): it is the `nv` field that `tokMove` writes. Both
the minor's sweeps (`w_nv01`) and a major's mode `0` (`m0S2`) read it, and `tokMove_nv_of_ne`
turns it into the round-to-round persistence they need. -/
theorem tokMove_nv (k : ℕ) (tok : Bool) (s : PSt) : (tokMove k tok s).nv =
    if s.nv = 0 ∧ tok = true ∧ s.c + 1 = k + 1 then s.D + 1 - s.f else s.nv := rfl

/-- A sweep start (`tokStart`) restarts the move count `D` and the token count `c` of a sweep and
leaves the ring-size field `nv` as it is, with or without a token on the node. The minor reaches
it when a counter-clockwise sweep is blocked (mode `0` to `1`) and when listening ends (mode `2`
to `0`), and a major's mode-`0` step starts its sweep with it in round `0` (`m0_nv`); no restart
can set a ring size. -/
theorem tokStart_nv (tok : Bool) (s : PSt) : (tokStart tok s).nv = s.nv := rfl

/-- The TellN rounds (`tellStep`) change the round counter `t`, the "still away" flag `aw` and the
mode, so they keep the ring-size field `nv` (for every record; no rank hypothesis). The informed minor learns
`n` only in the receiving mode `3` of `wStep` (`w_nv3`), never from a TellN round; this is the
`nv` half of `m_nv_keep` for the majors' TellN mode `2`. -/
theorem tellStep_nv (s : PSt) (v : View) : (tellStep s v).1.nv = s.nv := by
  unfold tellStep; dsimp only; split_ifs <;> rfl

/-- **A recorded ring size survives a move of a sweep**: if `s.nv ≠ 0` then one `tokMove` leaves
`nv` unchanged, because the test of `tokMove_nv` requires `s.nv = 0`. Used for the minor's sweep
modes (`w_nv01`) and for a major's lockstep sweep in mode `0` (`m0S2`). -/
theorem tokMove_nv_of_ne {k : ℕ} {tok : Bool} {s : PSt} (h : s.nv ≠ 0) :
    (tokMove k tok s).nv = s.nv := by
  rw [tokMove_nv, ite_eq_right (fun h' => h h'.1)]

/-- **The minor's ring-size field in the sweep modes `0` and `1`** (`hm : s.mode = 0 ∨ s.mode = 1`):
it is kept when the minor sees all `k` agents (it switches to the listening mode `2` and stays) or
is blocked (`tokStart` in mode `0`, no move in mode `1`); otherwise the minor moves and the field
becomes `(tokMove k v.token s).nv`, which `tokMove_nv` describes as "a ring size is fixed on the
`(k+1)`-st token sighting of the sweep". The stop test comes first in `wStep`, so a stopped minor
never gets here; `rec_persist` and `rec_fresh` split on this lemma for the minor. -/
theorem w_nv01 {k : ℕ} {s : PSt} {v : View} (hm : s.mode = 0 ∨ s.mode = 1) :
    (wStep k s v).1.nv = if v.agents = k then s.nv else if v.blocked then s.nv
      else (tokMove k v.token s).nv := by
  rcases hm with hm | hm <;>
  · unfold wStep
    simp only [hm]
    split_ifs <;> simp_all [tokMove_nv, tokStart_nv]

/-- **The minor reads the ring size in the receiving mode `3`** (`hm : s.mode = 3`): when the count
of agents on its node drops below the remembered `pc` (`v.agents < s.pc`, the TellN pulse), it
records `n = s.t - s.lm - 3`, provided no ring size is recorded yet (`s.nv = 0`), and enters mode
`4`; when the count is not below `pc` (`¬ v.agents < s.pc`), and when a size was already recorded,
`nv` is kept. Here `s.t` is the field of the input record, i.e. the round before the step
(`step_rec` gives `s.t = t`), as in `nv_fresh`. -/
theorem w_nv3 {k : ℕ} {s : PSt} {v : View} (hm : s.mode = 3) :
    (wStep k s v).1.nv = if v.agents < s.pc then (if s.nv = 0 then s.t - s.lm - 3 else s.nv)
      else s.nv := by
  unfold wStep
  simp only [hm]
  split_ifs <;> simp_all

/-- **The minor's remaining modes keep the ring-size field** (`hm : s.mode = 2 ∨ 4 ≤ s.mode`):
listening after a meeting (mode `2`, which goes through `tokStart` when it resumes the sweep) and
done (modes `≥ 4`) leave `nv` unchanged; the mode `2` case is `tokStart_nv`. -/
theorem w_nv_keep {k : ℕ} {s : PSt} {v : View} (hm : s.mode = 2 ∨ 4 ≤ s.mode) :
    (wStep k s v).1.nv = s.nv := by
  rcases hm with hm | hm
  · unfold wStep
    simp only [hm, tokStart_nv]
    split_ifs <;> rfl
  · obtain ⟨m, hm'⟩ : ∃ m, s.mode = m + 4 := ⟨s.mode - 4, by omega⟩
    unfold wStep
    simp only [hm']
    split_ifs <;> rfl

/-- The value `s2.nv` of the majors' mode 0. -/
def m0S2 (k : ℕ) (s : PSt) (v : View) : ℕ :=
  if s.t = 0 then s.nv else if v.blocked then s.nv else (tokMove k v.token s).nv

/-- The majors' timing value `nT` of mode 0. -/
def m0NT (k : ℕ) (s : PSt) (v : View) : ℕ :=
  if (decide (v.agents = k) && !s.mlp) = true ∧ s.hl = true ∧
      (s.ab && (decide (s.t = 0) || v.blocked)) = true ∧ 2 < s.t - s.lm then (s.t - s.lm) / 2
  else 0

set_option maxHeartbeats 1000000 in
/-- **The majors' ring-size field in the uninformed mode `0`** (`hm : s.mode = 0`): the field is
`m0S2 k s v`, the value of the lockstep move (a token sighting, `s.nv` kept at round `0` or when
blocked), when that is nonzero, and the timing value `m0NT k s v` otherwise, which is `(s.t - s.lm)
/ 2` when every guard of the timing rule holds and `0` else. So a major sets a ring size either
from a token sighting or from the timing rule; `rec_persist` and `rec_fresh` split on this lemma
for the majors. -/
theorem m0_nv {k : ℕ} {s : PSt} {v : View} (hm : s.mode = 0) :
    (mStep k s v).1.nv = if m0S2 k s v ≠ 0 then m0S2 k s v else m0NT k s v := by
  unfold mStep m0S2 m0NT
  simp only [hm, apply_ite PSt.nv, apply_ite Prod.fst, tokMove_nv, tokStart_nv]
  split_ifs <;> rfl

/-- **An informed major keeps its ring-size field** (`hm : s.mode ≠ 0`): mode `1` (informed) and
mode `3` (done) do not touch `nv`, and the TellN mode `2` keeps it by `tellStep_nv`. -/
theorem m_nv_keep {k : ℕ} {s : PSt} {v : View} (hm : s.mode ≠ 0) :
    (mStep k s v).1.nv = s.nv := by
  obtain hm | hm | ⟨m, hm⟩ : s.mode = 1 ∨ s.mode = 2 ∨ ∃ m, s.mode = m + 3 := by
    by_cases h3 : 3 ≤ s.mode
    · exact Or.inr (Or.inr ⟨s.mode - 3, by omega⟩)
    · omega
  · unfold mStep; simp only [hm]; split_ifs <;> rfl
  · unfold mStep; simp only [hm]; exact tellStep_nv s v
  · unfold mStep; simp only [hm]

/-- **A recorded ring size is kept by one step of the record** (`h : s.nv ≠ 0`): for the minor
(`s.rk = 0`) by `w_nv01` together with `tokMove_nv_of_ne`, by `w_nv3` with `s.nv ≠ 0`, or by
`w_nv_keep`; for a major (`s.rk ≠ 0`) by `m0_nv`, where `m0S2 = s.nv` by `tokMove_nv_of_ne` and
the `ite` picks it, or by `m_nv_keep`. `nv_persist` lifts it to the run `c` with `step_rec`. -/
theorem rec_persist {k : ℕ} {s : PSt} {v : View} (h : s.nv ≠ 0) :
    (pStepS k s v).1.nv = s.nv := by
  by_cases h0 : s.rk = 0
  · rw [show pStepS k s v = wStep k s v by simp only [pStepS, h0, ↓reduceIte]]
    by_cases hm : s.mode = 0 ∨ s.mode = 1
    · rw [w_nv01 hm, tokMove_nv_of_ne h]; split_ifs <;> rfl
    by_cases hm3 : s.mode = 3
    · rw [w_nv3 hm3, ite_eq_right h]; split_ifs <;> rfl
    · exact w_nv_keep (by omega)
  · rw [show pStepS k s v = mStep k s v by simp only [pStepS, h0, ↓reduceIte]]
    by_cases hm : s.mode = 0
    · have e : m0S2 k s v = s.nv := by
        unfold m0S2; rw [tokMove_nv_of_ne h]; split_ifs <;> rfl
      rw [m0_nv hm, e, ite_eq_left h]
    · exact m_nv_keep hm

/-- **The four ways a ring size is set, at record level**: from `s.nv = 0` (`h0`) to
`(pStepS k s v).1.nv ≠ 0` (`h1`) one of these holds (the theorem states the disjunction; the
cases are in fact exclusive by rank, mode and round, but that is not proved here):
1. the minor (`s.rk = 0`) in a sweep mode `≤ 1`, not seeing all `k` agents and not blocked: the
   token sighting of the sweep gave `(tokMove k v.token s).nv`;
2. the minor in the receiving mode `3` with `v.agents < s.pc`: it read `n = s.t - s.lm - 3`;
3. a major (`s.rk ≠ 0`) in mode `0` in a round `t ≥ 1`, not blocked: a token sighting of the
   lockstep sweep gave the value;
4. a major in mode `0` seeing all `k` agents, not informed (`s.mlp = false`), at a meeting
   (`s.hl = true`, `s.ab = true`, `s.t = 0 ∨ v.blocked = true`) with `2 < s.t - s.lm`: the
   timing rule gave `(s.t - s.lm) / 2`.
`nv_fresh` lifts it to the run `c` with `step_rec`; these disjuncts are the four sources the
soundness proof has to check, and they are exhaustive. -/
theorem rec_fresh {k : ℕ} {s : PSt} {v : View} (h0 : s.nv = 0)
    (h1 : (pStepS k s v).1.nv ≠ 0) :
    (s.rk = 0 ∧ s.mode ≤ 1 ∧ v.agents ≠ k ∧ v.blocked = false ∧
        (tokMove k v.token s).nv = (pStepS k s v).1.nv) ∨
      (s.rk = 0 ∧ s.mode = 3 ∧ v.agents < s.pc ∧ (pStepS k s v).1.nv = s.t - s.lm - 3) ∨
      (s.rk ≠ 0 ∧ s.mode = 0 ∧ 1 ≤ s.t ∧ v.blocked = false ∧
        (tokMove k v.token s).nv = (pStepS k s v).1.nv) ∨
      (s.rk ≠ 0 ∧ s.mode = 0 ∧ v.agents = k ∧ s.mlp = false ∧ s.hl = true ∧ s.ab = true ∧
        (s.t = 0 ∨ v.blocked = true) ∧ 2 < s.t - s.lm ∧
        (pStepS k s v).1.nv = (s.t - s.lm) / 2) := by
  by_cases hr : s.rk = 0
  · rw [show pStepS k s v = wStep k s v by simp only [pStepS, hr, ↓reduceIte]] at h1 ⊢
    by_cases hm : s.mode = 0 ∨ s.mode = 1
    · have e := w_nv01 (k := k) (v := v) hm
      rw [e] at h1
      split_ifs at h1 with ha hb
      · exact absurd h0 h1
      · exact absurd h0 h1
      · left
        refine ⟨hr, by omega, ha, by simpa using hb, ?_⟩
        rw [e, ite_eq_right ha, ite_eq_right hb]
    by_cases hm3 : s.mode = 3
    · have e := w_nv3 (k := k) (v := v) hm3
      rw [e, ite_eq_left h0] at h1
      split_ifs at h1 with ha
      · right; left
        exact ⟨hr, hm3, ha, by rw [e, ite_eq_left ha, ite_eq_left h0]⟩
      · exact absurd h0 h1
    · rw [w_nv_keep (by omega)] at h1
      exact absurd h0 h1
  · rw [show pStepS k s v = mStep k s v by simp only [pStepS, hr, ↓reduceIte]] at h1 ⊢
    by_cases hm : s.mode = 0
    · rw [m0_nv hm] at h1
      by_cases hS : m0S2 k s v ≠ 0
      · rw [ite_eq_left hS] at h1
        right; right; left
        have hS' := hS
        unfold m0S2 at hS'
        by_cases ht0 : s.t = 0
        · rw [ite_eq_left ht0] at hS'; exact absurd h0 hS'
        by_cases hb : v.blocked = true
        · rw [ite_eq_right ht0, ite_eq_left hb] at hS'; exact absurd h0 hS'
        refine ⟨hr, hm, by omega, by simpa using hb, ?_⟩
        rw [m0_nv hm, ite_eq_left hS]
        unfold m0S2
        rw [ite_eq_right ht0, ite_eq_right hb]
      · rw [ite_eq_right hS] at h1
        right; right; right
        unfold m0NT at h1
        split_ifs at h1 with hc
        · obtain ⟨hml, hhl, hab, hlt⟩ := hc
          simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
            Bool.or_eq_true] at hml hab
          refine ⟨hr, hm, hml.1, hml.2, hhl, hab.1, hab.2, hlt, ?_⟩
          rw [m0_nv hm, ite_eq_right hS]
          unfold m0NT
          rw [ite_eq_left]
          refine ⟨?_, hhl, ?_, hlt⟩ <;> simp [hml.1, hml.2, hab.1, hab.2]
        · exact absurd rfl h1
    · rw [m_nv_keep hm] at h1
      exact absurd h0 h1

/-- **One step of the synchronous run, read off the round invariant**: for a run `c` from a gathered
start (`hs : StartOk`, `hc : IsRun`, exactly the hypotheses of `run_inv`), every agent `i` has a
record `s` with `PSt.dec ((c t).st i) = s`, `s.t = t`, and the encoded record of the next round
equal to `(pStepS k s (viewOf home (c t) i)).1`. So the record-level lemmas `rec_persist` and
`rec_fresh` apply to the run; `nv_persist` and `nv_fresh` use this and then `dec_enc`,
`pStep_enc`. -/
theorem step_rec {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (t : ℕ) (i : Fin k) :
    ∃ s : PSt, PSt.dec ((c t).st i) = s ∧ s.t = t ∧
      PSt.dec ((c (t + 1)).st i) = (pStepS k s (viewOf home (c t) i)).1 := by
  obtain ⟨s, hs', hinv⟩ := run_inv hs hc t i
  refine ⟨s, by rw [hs', dec_enc], hinv.1, ?_⟩
  have h1 : ((c t).nextN pK .undirected n k home (fun _ => true) (e t)).st i =
      (pStep k ((c t).st i) (viewOf home (c t) i)).1 := by
    simp [Conf.nextN, pK]
  rw [hc.2 t, h1, hs', pStep_enc, dec_enc]

/-- Once an agent knows a ring size, it keeps it. -/
theorem nv_persist {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (t : ℕ) (i : Fin k)
    (h : (PSt.dec ((c t).st i)).nv ≠ 0) : (PSt.dec ((c (t + 1)).st i)).nv = (PSt.dec ((c t).st i)).nv := by
  obtain ⟨s, hd, _, hn⟩ := step_rec hs hc t i
  rw [hn, hd]
  rw [hd] at h
  exact rec_persist h

/-- **The four ways `nv` is set** in round `t`: a token sighting of the minor's sweep, the
TellN read-out of the minor, a token sighting of a major, the majors' timing rule. -/
theorem nv_fresh {n k : ℕ} {home : Fin k → ZMod n} {x : ZMod n}
    {rk mm : Fin k → ℕ} {bl : Fin k → Bool} {e : ℕ → Option (ZMod n)} {c : ℕ → Conf n k ℕ}
    (hs : StartOk n k home rk) (hc : IsRun n k home x rk mm bl e c) (t : ℕ) (i : Fin k)
    (h0 : (PSt.dec ((c t).st i)).nv = 0) (h1 : (PSt.dec ((c (t + 1)).st i)).nv ≠ 0) :
    ((PSt.dec ((c t).st i)).rk = 0 ∧ (PSt.dec ((c t).st i)).mode ≤ 1 ∧ (viewOf home (c t) i).agents ≠ k ∧ (viewOf home (c t) i).blocked = false ∧
        (tokMove k (viewOf home (c t) i).token (PSt.dec ((c t).st i))).nv = (PSt.dec ((c (t + 1)).st i)).nv) ∨
      ((PSt.dec ((c t).st i)).rk = 0 ∧ (PSt.dec ((c t).st i)).mode = 3 ∧ (viewOf home (c t) i).agents < (PSt.dec ((c t).st i)).pc ∧
        (PSt.dec ((c (t + 1)).st i)).nv = t - (PSt.dec ((c t).st i)).lm - 3) ∨
      ((PSt.dec ((c t).st i)).rk ≠ 0 ∧ (PSt.dec ((c t).st i)).mode = 0 ∧ 1 ≤ t ∧ (viewOf home (c t) i).blocked = false ∧
        (tokMove k (viewOf home (c t) i).token (PSt.dec ((c t).st i))).nv = (PSt.dec ((c (t + 1)).st i)).nv) ∨
      ((PSt.dec ((c t).st i)).rk ≠ 0 ∧ (PSt.dec ((c t).st i)).mode = 0 ∧ (viewOf home (c t) i).agents = k ∧ (PSt.dec ((c t).st i)).mlp = false ∧
        (PSt.dec ((c t).st i)).hl = true ∧ (PSt.dec ((c t).st i)).ab = true ∧ (t = 0 ∨ (viewOf home (c t) i).blocked = true) ∧
        2 < t - (PSt.dec ((c t).st i)).lm ∧ (PSt.dec ((c (t + 1)).st i)).nv = (t - (PSt.dec ((c t).st i)).lm) / 2) := by
  obtain ⟨s, hd, ht, hn⟩ := step_rec hs hc t i
  rw [hn, hd]
  rw [hn] at h1
  rw [hd] at h0
  have := rec_fresh h0 h1
  rw [ht] at this
  exact this

end MobilityMatters.Survey.UniformDeploymentGraphs.KnowsKT5GStep

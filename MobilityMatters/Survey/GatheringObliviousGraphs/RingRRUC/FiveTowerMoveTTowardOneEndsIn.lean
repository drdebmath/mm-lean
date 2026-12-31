module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.TwoAdjacent

@[expose] public section

/-!
# Five-ring round-robin adversary: three-consecutive ends can step inward

| source | Lean name | status |
|---|---|---|
| Navarra2025Oblivious, Thm III.3, case lemma | `fiveTower_moveT_towardOneEndsIn` | PROVED |

Proof (hub task 1533).  Write `A` for the robots on `0`, `B` for the robots on `1` and `C` for
the robot on `3`.  The round-robin order is `C, B…, A…` (sorted by `Tuple.sort`), never
restarted.  Round `0`: `C` sees `{0, 2, 3}` in both orientations and does not stay, so one
orientation sends it to `4`.  Rounds `1, …, |B|`: every `B` is an end of the consecutive support
`{4, 0, 1}` and one orientation sends it to `0` (hypothesis `hi`).  From round `1 + |B|` only `0`
and `4` are occupied, and every activated robot steps to the other node (hypothesis `ha`, through
`ta_pair_view`).  The positions are then the explicit toggle run `ta_posF 4 β π` with `β = 0` on
`B` and `1` on `A` and `C`: its place sequence has the two boundaries `C|B` and `B|A`, and in
every round the prefix already activated in the epoch cuts at most one of them, so the other one
witnesses two different positions.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! ## The views -/

/-- The view `{0, 2, 3}` of `C`. -/
def ei_V3 : ZMod 5 → ℕ := fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0
/-- The view `{0, 1, 2}` of an end. -/
def ei_V012 : ZMod 5 → ℕ := fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0
/-- The view `{0, -1, -2}` of an end. -/
def ei_Vm : ZMod 5 → ℕ := fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0

/-! ## The first block: `C`, then every `B` -/

/-- The positions in rounds `0, …, f`: `C` on `3`, then on `4`; a `B` on `1` until its place
of the order is reached, then on `0`; every `A` on `0`. -/
def ei_Q {k : ℕ} (s : Fin k → ZMod 5) (π : Equiv.Perm (Fin k)) (t : ℕ) (j : Fin k) : ZMod 5 :=
  if s j = 3 then (if t = 0 then 3 else 4) else
    if s j = 1 then (if (π.symm j).val < t then 0 else 1) else 0

/-- The parity offsets of the toggle run: `0` on `B`, `1` on `A` and `C`. -/
def ei_β {k : ℕ} (s : Fin k → ZMod 5) (j : Fin k) : ℕ := if s j = 1 then 0 else 1

/-- In round `0` the positions `ei_Q s π 0` are the start `s`, provided every robot starts on `0`, `1` or `3` (hypothesis `hsall`): `C` is on `3`, every `B` on `1` (no place of the order is below `0`) and every `A` on `0`. -/
theorem ei_Q_zero {k : ℕ} (s : Fin k → ZMod 5) (π : Equiv.Perm (Fin k))
    (hsall : ∀ j, s j = 0 ∨ s j = 1 ∨ s j = 3) : ei_Q s π 0 = s := by
  funext j; unfold ei_Q
  rcases hsall j with h | h | h
  · rw [ite_eq_right (by rw [h]; decide), ite_eq_right (by rw [h]; decide), h]
  · rw [ite_eq_right (by rw [h]; decide), ite_eq_left h, ite_eq_right (Nat.not_lt_zero _), h]
  · rw [ite_eq_left h, ite_eq_left rfl, h]

/-- A robot `j` other than the one activated in round `t`, namely `π ⟨t, htk⟩` (hypothesis `hj`), does not move from round `t` to `t + 1`: `ei_Q s π (t + 1) j = ei_Q s π t j`. Here `hs3` says that the robots starting on `3` are exactly the one at place `0` of the order `π`, and `t < k` (`htk`). -/
theorem ei_Q_idle {k : ℕ} (s : Fin k → ZMod 5) (π : Equiv.Perm (Fin k))
    (hs3 : ∀ j, s j = 3 ↔ (π.symm j).val = 0) (t : ℕ) (htk : t < k) (j : Fin k)
    (hj : j ≠ π ⟨t, htk⟩) : ei_Q s π (t + 1) j = ei_Q s π t j := by
  have hpj : (π.symm j).val ≠ t := fun h => hj (by
    rw [← Equiv.apply_symm_apply π j]; congr 1; exact Fin.ext h)
  unfold ei_Q
  by_cases h3 : s j = 3
  · have := (hs3 j).1 h3
    rw [ite_eq_left h3, ite_eq_left h3, ite_eq_right (by omega), ite_eq_right (by omega)]
  · rw [ite_eq_right h3, ite_eq_right h3]
    by_cases h1 : s j = 1
    · rw [ite_eq_left h1, ite_eq_left h1]
      by_cases hl : (π.symm j).val < t
      · rw [ite_eq_left hl, ite_eq_left (by omega)]
      · rw [ite_eq_right hl, ite_eq_right (by omega)]
    · rw [ite_eq_right h1, ite_eq_right h1]

/-- In every round `t` with `1 ≤ t < f` (`h1t`, `htf`, `htk`) the occupied nodes of `ei_Q s π t` are exactly `4`, `0` and `1`. Hypotheses: `hs3` (`C` is the robot at place `0` of `π`), `hs1` (the robots on `1` are those at places `1, …, f - 1`), and `jA` is a robot starting on `0` (`hA`), which keeps `0` occupied. -/
theorem ei_Q_occ_mid {k f : ℕ} (s : Fin k → ZMod 5) (π : Equiv.Perm (Fin k))
    (hs3 : ∀ j, s j = 3 ↔ (π.symm j).val = 0)
    (hs1 : ∀ j, s j = 1 ↔ (1 ≤ (π.symm j).val ∧ (π.symm j).val < f))
    (jA : Fin k) (hA : s jA = 0) (t : ℕ) (h1t : 1 ≤ t) (htf : t < f) (htk : t < k) :
    ∀ x, (∃ j, ei_Q s π t j = x) ↔ (x = 4 ∨ x = 0 ∨ x = 1) := by
  intro x; constructor
  · rintro ⟨j, rfl⟩
    unfold ei_Q
    split_ifs with ha hb hc hd <;> first | omega | decide
  · rintro (rfl | rfl | rfl)
    · refine ⟨π ⟨0, by omega⟩, ?_⟩
      have h3 : s (π ⟨0, by omega⟩) = 3 := (hs3 _).2 (by simp)
      unfold ei_Q; rw [ite_eq_left h3, ite_eq_right (by omega)]
    · refine ⟨jA, ?_⟩
      unfold ei_Q; rw [ite_eq_right (by rw [hA]; decide), ite_eq_right (by rw [hA]; decide)]
    · refine ⟨π ⟨t, htk⟩, ?_⟩
      have h1 : s (π ⟨t, htk⟩) = 1 := (hs1 _).2 (by simp; omega)
      unfold ei_Q
      rw [ite_eq_right (by rw [h1]; decide), ite_eq_left h1, ite_eq_right (by simp)]

/-- Round `0` of the first block: the robot `C = π ⟨0, hk⟩` moves in `ei_Q s π` exactly as `dest .none alg` says. Its view is `ei_V3 = {0, 2, 3}` in both orientations, `h3` says that `alg.move 5 ei_V3` is not `.stay`, and the orientation used is `decide (alg.move 5 ei_V3 = .fwd)`, so `C` lands on `4`. The start `s` has robots on `0`, `1` and `3` (`hsall`, `h0`, `h1`, `h3e`) and `hs3` identifies `C`. -/
theorem ei_step0 (alg : RingProgram) (s : Fin alg.robots → ZMod 5)
    (π : Equiv.Perm (Fin alg.robots)) (hsall : ∀ j, s j = 0 ∨ s j = 1 ∨ s j = 3)
    (hs3 : ∀ j, s j = 3 ↔ (π.symm j).val = 0)
    (h0 : ∃ j, s j = 0) (h1 : ∃ j, s j = 1) (h3e : ∃ j, s j = 3)
    (h3 : alg.move 5 ei_V3 ≠ .stay) (hk : 0 < alg.robots) :
    ei_Q s π 1 (π ⟨0, hk⟩) =
      dest .none alg (ei_Q s π 0) (decide (alg.move 5 ei_V3 = .fwd)) (π ⟨0, hk⟩) := by
  have hc : s (π ⟨0, hk⟩) = 3 := (hs3 _).2 (by simp)
  have hocc : ∀ x, (∃ j, s j = x) ↔ (x = 0 ∨ x = 1 ∨ x = 3) := by
    intro x; constructor
    · rintro ⟨j, rfl⟩; exact hsall j
    · rintro (rfl | rfl | rfl) <;> assumption
  have hview : ∀ o, view .none s 3 o = ei_V3 := by
    intro o
    rw [tower5_view_indicator s _ (fun x => (hocc x).symm) 3 o]
    funext z; revert o z; decide
  rw [ei_Q_zero s π hsall]
  unfold dest
  rw [hc, hview]
  unfold ei_Q
  rw [ite_eq_left hc, ite_eq_right one_ne_zero]
  rcases hm : alg.move 5 ei_V3 with _ | _ | _
  · exact absurd hm h3
  · decide
  · decide

/-- Rounds `1, …, f - 1` of the first block: the activated robot `π ⟨t, htk⟩`, a `B` on `1`, moves in `ei_Q s π` as `dest .none alg` says, with orientation `!(decide (alg.move 5 ei_V012 = .fwd))`. The support is `{4, 0, 1}` (`ei_Q_occ_mid`, via `hs3`, `hs1`, `jA`, `hA`), the robot is an end of it, and hypothesis `hi` (`ei_V012` goes `.fwd` or `ei_Vm` goes `.bwd`) lets one orientation send it to `0`. -/
theorem ei_stepB {f : ℕ} (alg : RingProgram) (s : Fin alg.robots → ZMod 5)
    (π : Equiv.Perm (Fin alg.robots))
    (hs3 : ∀ j, s j = 3 ↔ (π.symm j).val = 0)
    (hs1 : ∀ j, s j = 1 ↔ (1 ≤ (π.symm j).val ∧ (π.symm j).val < f))
    (jA : Fin alg.robots) (hA : s jA = 0)
    (hi : alg.move 5 ei_V012 = .fwd ∨ alg.move 5 ei_Vm = .bwd)
    (t : ℕ) (h1t : 1 ≤ t) (htf : t < f) (htk : t < alg.robots) :
    ei_Q s π (t + 1) (π ⟨t, htk⟩) =
      dest .none alg (ei_Q s π t) (!(decide (alg.move 5 ei_V012 = .fwd))) (π ⟨t, htk⟩) := by
  have hsj : s (π ⟨t, htk⟩) = 1 := (hs1 _).2 (by simp; omega)
  have hpl : (π.symm (π ⟨t, htk⟩)).val = t := by simp
  have hQt : ei_Q s π t (π ⟨t, htk⟩) = 1 := by
    unfold ei_Q; rw [ite_eq_right (by rw [hsj]; decide), ite_eq_left hsj, ite_eq_right (by omega)]
  have hQt1 : ei_Q s π (t + 1) (π ⟨t, htk⟩) = 0 := by
    unfold ei_Q; rw [ite_eq_right (by rw [hsj]; decide), ite_eq_left hsj, ite_eq_left (by omega)]
  have hocc := ei_Q_occ_mid s π hs3 hs1 jA hA t h1t htf htk
  rw [hQt1]
  unfold dest
  rw [hQt]
  by_cases hfw : alg.move 5 ei_V012 = .fwd
  · have hview : view .none (ei_Q s π t) 1 false = ei_V012 := by
      rw [tower5_view_indicator _ _ (fun x => (hocc x).symm) 1 false]; funext z; revert z; decide
    rw [show (!(decide (alg.move 5 ei_V012 = .fwd))) = false by simp [hfw], hview, hfw]
    decide
  · have hb : alg.move 5 ei_Vm = .bwd := hi.resolve_left hfw
    have hview : view .none (ei_Q s π t) 1 true = ei_Vm := by
      rw [tower5_view_indicator _ _ (fun x => (hocc x).symm) 1 true]; funext z; revert z; decide
    rw [show (!(decide (alg.move 5 ei_V012 = .fwd))) = true by simp [hfw], hview, hb]
    decide

/-! ## The toggle run on `{4, 0}` -/

/-- In every round `t` the toggle run `ta_posF 4 (ei_β s) π t` on `{4, 0}` has two robots at different positions, so it is never gathered. The witnesses are the places `0` and `1` of `π` (parities `1` and `0`) or, when `t % k = 1`, the places `f - 1` and `f` (parities `0` and `1`). Hypotheses: `2 ≤ f` (`hf2`), `f < k` (`hfk`) and `hs1`, which says that the robots on `1` are those at places `1, …, f - 1`. -/
theorem ei_F_split {k f : ℕ} (s : Fin k → ZMod 5) (π : Equiv.Perm (Fin k)) (hf2 : 2 ≤ f)
    (hfk : f < k)
    (hs1 : ∀ j, s j = 1 ↔ (1 ≤ (π.symm j).val ∧ (π.symm j).val < f)) (t : ℕ) :
    ∃ i j, ta_posF (4 : ZMod 5) (ei_β s) π t i ≠ ta_posF (4 : ZMod 5) (ei_β s) π t j := by
  have hx : (4 : ZMod 5) ≠ 4 + 1 := by decide
  have b0 : ei_β s (π ⟨0, by omega⟩) = 1 := by
    unfold ei_β; rw [ite_eq_right]; intro h; have := (hs1 _).1 h
    simp only [Equiv.symm_apply_apply] at this; omega
  have b1 : ei_β s (π ⟨1, by omega⟩) = 0 := by
    unfold ei_β; rw [ite_eq_left]; rw [hs1]; simp only [Equiv.symm_apply_apply]; omega
  have bL : ei_β s (π ⟨f - 1, by omega⟩) = 0 := by
    unfold ei_β; rw [ite_eq_left]; rw [hs1]; simp only [Equiv.symm_apply_apply]; omega
  have bF : ei_β s (π ⟨f, hfk⟩) = 1 := by
    unfold ei_β; rw [ite_eq_right]; rw [hs1]; simp only [Equiv.symm_apply_apply]; omega
  by_cases hr : t % k = 1
  · refine ⟨π ⟨f - 1, by omega⟩, π ⟨f, hfk⟩, ta_node_ne hx ?_⟩
    rw [bL, bF]; simp only [Equiv.symm_apply_apply]; unfold ta_flips; split_ifs <;> omega
  · refine ⟨π ⟨0, by omega⟩, π ⟨1, by omega⟩, ta_node_ne hx ?_⟩
    rw [b0, b1]; simp only [Equiv.symm_apply_apply]; unfold ta_flips; split_ifs <;> omega

/-- One round of the toggle run on `{4, 0}`: if every round of `ta_posF 4 β π` is a pair of nodes (`hF`, `ta_PairOK`) and a robot seeing `ta_Vc 5` moves `.fwd` (`hm`), then `ta_posF 4 β π (t + 1) j` is `dest .none alg` with orientation `ta_orient …` for the activated robot `ta_act alg.robots hk0 π t`, and equals the position in round `t` for every other robot `j`. Here `3 ≤ alg.robots` (`hk3`) and `0 < alg.robots` (`hk0`). -/
theorem ei_F_step (alg : RingProgram) (hk3 : 3 ≤ alg.robots) (hk0 : 0 < alg.robots)
    (π : Equiv.Perm (Fin alg.robots)) (β : Fin alg.robots → ℕ)
    (hF : ∀ t, ta_PairOK (4 : ZMod 5) (ta_posF (4 : ZMod 5) β π t))
    (hm : alg.move 5 (ta_Vc 5) = .fwd) (t : ℕ) (j : Fin alg.robots) :
    ta_posF (4 : ZMod 5) β π (t + 1) j =
      if j = ta_act alg.robots hk0 π t then
        dest .none alg (ta_posF (4 : ZMod 5) β π t) (ta_orient (ta_posF (4 : ZMod 5) β π t) j) j
      else ta_posF (4 : ZMod 5) β π t j := by
  have h1 : (1 : ZMod 5) ≠ 0 := by decide
  have h2 : (2 : ZMod 5) ≠ 0 := by decide
  have hx : (4 : ZMod 5) ≠ 4 + 1 := by decide
  split_ifs with hj
  · subst hj
    rw [ta_dest_pair h1 h2 alg _ (hF t), hm, show (Move.fwd).delta = (1 : ZMod 5) from rfl,
      mul_one, (ta_pair_view h1 h2 _ (hF t) _).1]
    unfold ta_posF ta_act
    simp only [Equiv.symm_apply_apply]
    rw [ta_flips_self _ _ (by omega), ← add_assoc, ta_node_succ hx]
  · unfold ta_posF
    rw [ta_flips_other _ _ _ (by omega) (π.symm j).isLt
      (fun h => hj ((Equiv.symm_apply_eq π).mp (Fin.ext h)))]

/-- At the end of the first block, round `f`, the positions of the first block `ei_Q s π f` coincide with the toggle run `ta_posF 4 (ei_β s) π f`, so the run continues as the explicit toggle run. Hypotheses: all robots start on `0`, `1` or `3` (`hsall`), `hs3` for `C`, `hs1` for the `B` robots at places `1, …, f - 1`, and `2 ≤ f < k` (`hf2`, `hfk`). -/
theorem ei_QF {k f : ℕ} (s : Fin k → ZMod 5) (π : Equiv.Perm (Fin k)) (hf2 : 2 ≤ f)
    (hfk : f < k) (hsall : ∀ j, s j = 0 ∨ s j = 1 ∨ s j = 3)
    (hs3 : ∀ j, s j = 3 ↔ (π.symm j).val = 0)
    (hs1 : ∀ j, s j = 1 ↔ (1 ≤ (π.symm j).val ∧ (π.symm j).val < f)) :
    ei_Q s π f = ta_posF (4 : ZMod 5) (ei_β s) π f := by
  funext j
  have hfl : ta_flips k (π.symm j).val f = if (π.symm j).val < f then 1 else 0 := by
    unfold ta_flips; rw [Nat.div_eq_of_lt hfk, Nat.mod_eq_of_lt hfk, zero_add]
  unfold ta_posF ei_Q ei_β ta_node
  rw [hfl]
  have h3 := hs3 j; have h1 := hs1 j
  rcases hsall j with h | h | h
  · have hn3 : ¬ s j = 3 := by rw [h]; decide
    have hn1 : ¬ s j = 1 := by rw [h]; decide
    have hp : ¬ (π.symm j).val < f := by
      intro hp; apply hn1; rw [h1]; refine ⟨?_, hp⟩
      by_contra h0; exact hn3 (h3.2 (by omega))
    rw [ite_eq_right hn3, ite_eq_right hn1, ite_eq_right hn1, ite_eq_right hp]; decide
  · have hn3 : ¬ s j = 3 := by rw [h]; decide
    have hp := (h1.1 h).2
    rw [ite_eq_right hn3, ite_eq_left h, ite_eq_left hp, ite_eq_left h, ite_eq_left hp]; decide
  · have hn1 : ¬ s j = 1 := by rw [h]; decide
    have hp : (π.symm j).val < f := by rw [h3.1 h]; omega
    rw [ite_eq_left h, ite_eq_right (by omega), ite_eq_right hn1, ite_eq_left hp]; decide

/-- The node `0` of the five-node ring differs from `3`: `¬ (0 : ZMod 5) = 3`. -/
theorem ei_z03 : ¬ (0 : ZMod 5) = 3 := by decide
/-- The node `0` of the five-node ring differs from `1`: `¬ (0 : ZMod 5) = 1`. -/
theorem ei_z01 : ¬ (0 : ZMod 5) = 1 := by decide

/-! ## The main lemma -/

/-- Case lemma of Navarra2025Oblivious, Thm III.3: on the ring of five nodes (`h5`), with `axes.multiplicity = .none` (`hm`), a sequential scheduler (`hs`) and the round-robin order (`ho`), a start with robots only on `0`, `1` and `3`, at least two robots on `0`, one on `1` and exactly one on `3` (`hn`, `hc`) is not gathered by `alg` in some execution `e`: `¬ Gathers e.pos`. Hypotheses on the moves: the robot seeing `{0, 2, 3}` does not stay (`h3`); a robot on a pair `{0, 1}` moves `.fwd` and on `{0, -1}` moves `.bwd` (`ha`); and on the consecutive support `{0, 1, 2}` it moves `.fwd`, or on `{0, -1, -2}` it moves `.bwd` (`hi`), so that an end steps inward. -/
theorem fiveTower_moveT_towardOneEndsIn (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hc : ∀ i j, w.start alg.robots i = 3 → w.start alg.robots j = 3 → i = j)
    (ha : alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .fwd ∧
      alg.move w.n (fun z => if z = 0 ∨ z = -1 then 1 else 0) = .bwd)
    (hi : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .fwd ∨
      alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .bwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  rcases w with ⟨n, hn3, st⟩
  dsimp only at h5 hn h3 hc ha hi ⊢
  subst h5
  set s : Fin alg.robots → ZMod 5 := st alg.robots with hsdef
  obtain ⟨hsall, ⟨iA, iA', hiA, hA, hA'⟩, ⟨jB, hB⟩, ⟨jC, hC⟩⟩ := hn
  have h3' : alg.move 5 ei_V3 ≠ .stay := h3
  have hi' : alg.move 5 ei_V012 = .fwd ∨ alg.move 5 ei_Vm = .bwd := hi
  have hfw : alg.move 5 (ta_Vc 5) = .fwd := ha.1
  have hk0 : 0 < alg.robots := Nat.lt_of_le_of_lt (Nat.zero_le _) iA.isLt
  have n3 : ¬ s iA = 3 := by rw [hA]; exact ei_z03
  have n1 : ¬ s iA = 1 := by rw [hA]; exact ei_z01
  -- the order `C, B…, A…`
  let κ : Fin alg.robots → ℕ := fun j => if s j = 3 then 0 else if s j = 1 then 1 else 2
  have hκ2 : ∀ j, κ j ≤ 2 := fun j => by
    show (if s j = 3 then 0 else if s j = 1 then 1 else 2) ≤ 2; split_ifs <;> omega
  let π := Tuple.sort κ
  have hmono : Monotone (κ ∘ π) := Tuple.monotone_sort κ
  have hjeq : ∀ j, π ⟨(π.symm j).val, (π.symm j).isLt⟩ = j := fun j => by simp
  have hex : ∃ i, ∃ h : i < alg.robots, κ (π ⟨i, h⟩) = 2 := by
    refine ⟨(π.symm iA).val, (π.symm iA).isLt, ?_⟩
    rw [hjeq]; show (if s iA = 3 then 0 else if s iA = 1 then 1 else 2) = 2
    rw [ite_eq_right n3, ite_eq_right n1]
  classical
  let f := Nat.find hex
  obtain ⟨hfk, hfspec⟩ : ∃ h : f < alg.robots, κ (π ⟨f, h⟩) = 2 := Nat.find_spec hex
  have hlt : ∀ i (h : i < alg.robots), i < f → κ (π ⟨i, h⟩) ≠ 2 := fun i h hi hκ =>
    Nat.find_min hex hi ⟨h, hκ⟩
  have hge : ∀ i (h : i < alg.robots), f ≤ i → κ (π ⟨i, h⟩) = 2 := fun i h hi =>
    le_antisymm (hκ2 _) (hfspec ▸ hmono (show (⟨f, hfk⟩ : Fin alg.robots) ≤ ⟨i, h⟩ from hi))
  have hκ0 : κ (π ⟨0, hk0⟩) = 0 := by
    have := hmono (show (⟨0, hk0⟩ : Fin alg.robots) ≤ π.symm jC from Nat.zero_le _)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
    have hκC : κ jC = 0 := by
      show (if s jC = 3 then 0 else if s jC = 1 then 1 else 2) = 0; rw [ite_eq_left hC]
    omega
  have hC0 : s (π ⟨0, hk0⟩) = 3 := by
    by_contra hne
    have : κ (π ⟨0, hk0⟩) ≠ 0 := by
      show (if s _ = 3 then 0 else if s _ = 1 then 1 else 2) ≠ 0
      rw [ite_eq_right hne]; split_ifs <;> omega
    exact this hκ0
  have hs3 : ∀ j, s j = 3 ↔ (π.symm j).val = 0 := by
    intro j; constructor
    · intro h; rw [hc j (π ⟨0, hk0⟩) h hC0]; simp
    · intro h
      have : j = π ⟨0, hk0⟩ := by rw [← hjeq j]; congr 1; exact Fin.ext h
      rw [this]; exact hC0
  have hs1 : ∀ j, s j = 1 ↔ (1 ≤ (π.symm j).val ∧ (π.symm j).val < f) := by
    intro j
    have hκj : κ j = if s j = 3 then 0 else if s j = 1 then 1 else 2 := rfl
    have hκp : κ (π ⟨(π.symm j).val, (π.symm j).isLt⟩) = κ j := by rw [hjeq]
    constructor
    · intro h
      have h13 : ¬ s j = 3 := by rw [h]; decide
      have hp0 : (π.symm j).val ≠ 0 := fun h0 => h13 ((hs3 j).2 h0)
      refine ⟨by omega, ?_⟩
      by_contra hp
      have := hge _ (π.symm j).isLt (by omega)
      rw [hκp, hκj, ite_eq_right h13, ite_eq_left h] at this; omega
    · rintro ⟨hp1, hpf⟩
      have h13 : ¬ s j = 3 := fun h => by rw [(hs3 j).1 h] at hp1; omega
      have := hlt _ (π.symm j).isLt hpf
      rw [hκp, hκj, ite_eq_right h13] at this
      by_contra h1; rw [ite_eq_right h1] at this; exact this rfl
  have hf2 : 2 ≤ f := by have := (hs1 jB).1 hB; omega
  have hk3 : 3 ≤ alg.robots := by omega
  -- the run
  have hF : ∀ t, ta_PairOK (4 : ZMod 5) (ta_posF (4 : ZMod 5) (ei_β s) π t) := fun t => by
    obtain ⟨i, j, hij⟩ := ei_F_split s π hf2 hfk hs1 t
    exact ta_pairOK_of (fun l => ta_node_cases _ _) i j hij
  have hQF := ei_QF s π hf2 hfk hsall hs3 hs1
  let P : ℕ → Fin alg.robots → ZMod 5 := fun t =>
    if t < f then ei_Q s π t else ta_posF (4 : ZMod 5) (ei_β s) π t
  have hPQ : ∀ t, t ≤ f → P t = ei_Q s π t := fun t ht => by
    show (if t < f then ei_Q s π t else ta_posF (4 : ZMod 5) (ei_β s) π t) = _
    by_cases h : t < f
    · rw [ite_eq_left h]
    · rw [ite_eq_right h, show t = f by omega, hQF]
  have hPF : ∀ t, f ≤ t → P t = ta_posF (4 : ZMod 5) (ei_β s) π t := fun t ht => by
    show (if t < f then ei_Q s π t else ta_posF (4 : ZMod 5) (ei_β s) π t) = _
    rw [ite_eq_right (by omega)]
  have hact : ∀ t (h : t < alg.robots), ta_act alg.robots hk0 π t = π ⟨t, h⟩ := fun t h => by
    unfold ta_act; congr 1; exact Fin.ext (Nat.mod_eq_of_lt h)
  let orient : ℕ → Fin alg.robots → Bool := fun t j =>
    if t = 0 then decide (alg.move 5 ei_V3 = .fwd) else
      if t < f then !(decide (alg.move 5 ei_V012 = .fwd)) else
        ta_orient (ta_posF (4 : ZMod 5) (ei_β s) π t) j
  have hng : ∀ t, ¬ Gathered (P t) := by
    intro t
    by_cases ht : t < f
    · rw [hPQ t ht.le]
      intro hg
      have e := hg (π ⟨0, hk0⟩) iA
      unfold ei_Q at e
      rw [ite_eq_left hC0, ite_eq_right n3, ite_eq_right n1] at e
      split_ifs at e <;> revert e <;> decide
    · rw [hPF t (by omega)]
      obtain ⟨i, j, hij⟩ := ei_F_split s π hf2 hfk hs1 t
      exact fun hg => hij (hg i j)
  refine ⟨{ pos := P
            active := fun t => {ta_act alg.robots hk0 π t}
            orient := orient
            start := ?_
            step_active := ?_
            step_idle := ?_
            sched := ?_ }, not_gathers_of_forall hng⟩
  · show P 0 = s
    rw [hPQ 0 (Nat.zero_le _), ei_Q_zero s π hsall]
  · intro t j hj
    have hj' : j = ta_act alg.robots hk0 π t := hj
    subst hj'
    rw [hm]
    by_cases ht : t < f
    · rw [hPQ (t + 1) ht, hPQ t ht.le, hact t (by omega)]
      by_cases h0 : t = 0
      · subst h0
        have := ei_step0 alg s π hsall hs3 ⟨iA, hA⟩ ⟨jB, hB⟩ ⟨jC, hC⟩ h3' hk0
        convert this using 2
        show (if (0 : ℕ) = 0 then _ else _) = _
        rw [ite_eq_left rfl]
      · have := ei_stepB alg s π hs3 hs1 iA hA hi' t (by omega) ht (by omega)
        convert this using 2
        show (if t = 0 then _ else if t < f then _ else _) = _
        rw [ite_eq_right h0, ite_eq_left ht]
    · rw [hPF (t + 1) (by omega), hPF t (by omega),
        ei_F_step alg hk3 hk0 π (ei_β s) hF hfw t, ite_eq_left rfl]
      show _ = dest .none alg _ (if t = 0 then _ else if t < f then _ else _) _
      rw [ite_eq_right (by omega), ite_eq_right ht]
  · intro t j hj
    have hj' : j ≠ ta_act alg.robots hk0 π t := hj
    by_cases ht : t < f
    · rw [hPQ (t + 1) ht, hPQ t ht.le]
      rw [hact t (by omega)] at hj'
      exact ei_Q_idle s π hs3 t (by omega) j hj'
    · rw [hPF (t + 1) (by omega), hPF t (by omega),
        ei_F_step alg hk3 hk0 π (ei_β s) hF hfw t, ite_eq_right hj']
  · rw [hs, ho]
    refine ⟨⟨fun t => ⟨ta_act alg.robots hk0 π t, rfl⟩, fun r t => ?_⟩, ⟨π, fun t r hr => ?_⟩⟩
    · refine ⟨alg.robots * t + (π.symm r).val,
        le_trans (Nat.le_mul_of_pos_left t hk0) (Nat.le_add_right _ _), ?_⟩
      show r = ta_act alg.robots hk0 π _
      unfold ta_act
      refine (Equiv.symm_apply_eq π).mp (Fin.ext ?_)
      show (π.symm r).val = (alg.robots * t + (π.symm r).val) % alg.robots
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (π.symm r).isLt]
    · show ({ta_act alg.robots hk0 π t} : Set (Fin alg.robots)) = {π r}
      unfold ta_act
      rw [show (⟨t % alg.robots, Nat.mod_lt _ hk0⟩ : Fin alg.robots) = r from Fin.ext hr]

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

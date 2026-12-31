module

public import MobilityMatters.Theorems.TorusPhi1Reduction
public import MobilityMatters.Theorems.TorusThreePhi1Every
public import MobilityMatters.Theorems.TorusChiralPhi1Every
public import MobilityMatters.Theorems.TorusTwoRobotsFail
public import MobilityMatters.Theorems.TorusThreeOneColourFail
public import MobilityMatters.Survey.ExplorationLuminous.Models.TorusFsyncPerpetual
public import MobilityMatters.Survey.ExplorationLuminous.Models.TorusFsyncPerpetualChirality
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.TorusFsyncPerpetual
public import MobilityMatters.Survey.ExplorationLuminous.Models.Assumptions.TorusFsyncPerpetualChirality

@[expose] public section

/-!
# The torus rows with `φ = 1`, over the generated models

The variants "Tori, FSYNC, perpetual, no chirality, `φ = 1`" (`torus-fsync-perpetual`) and
"Tori, FSYNC, perpetual, chirality, `φ = 1`" (`torus-fsync-perpetual-chirality`) are generated on
the torus model of [Darwich2023Torus] with `φ = 1` (`Assemble/LuminousTorusPhi1.lean`: every
`C × R` torus, `C, R ≥ 3`, an algorithm of `k` robots admitting the sides `≥ k + 1`; every team,
colours and rule table on the canonical views of the four neighbours; the eight frames,
self-inconsistent, or the four rotations; FSYNC; exclusivity; a designated start).

| obligation | theorem |
|---|---|
| `Darwich2023Torus_torus_fsync_perpetual_0` (3 robots, 3 colours) | `result_A2` |
| `lb_Darwich2023Torus_torus_fsync_perpetual_0` (two robots fail) | `lb_agents` |
| `lb_Darwich2023Torus_torus_fsync_perpetual_1` (three one-colour robots fail) | `lb_colours` |
| `optimal_agents_torus_fsync_perpetual` (three) | `optimal_agents` |
| `Darwich2023Torus_torus_fsync_perpetual_chirality_0` (3 robots, 2 colours) | `result_chirality` |
| `lb_Darwich2023Torus_torus_fsync_perpetual_chirality_0` (two robots fail) | `lb_agents_chirality` |
| `lb_Darwich2023Torus_torus_fsync_perpetual_chirality_1` (three one-colour robots fail) | `lb_colours_chirality` |
| `optimal_agents_torus_fsync_perpetual_chirality` (three) | `optimal_agents_chirality` |

* **The results.**  Without chirality the witness is the paper's **A₂** (three robots, three
  colours), with chirality the search-found **c112** (three robots, two colours; not the paper's
  `A₁`): both explore every torus with sides `≥ 4 = 3 · 1 + 1`, which are the tori an algorithm of
  three robots admits (`Theorems/TorusThreePhi1Every.lean`, `a2_solves`;
  `Theorems/TorusChiralPhi1Every.lean`, `c112_solves`).
* **The lower bounds** come from the `φ = 2` impossibilities through `Theorems/TorusPhi1Reduction.lean`
  (`solves_lift`): an algorithm of the `φ = 1` model that explores a torus gives an algorithm of
  the `φ = 2` model, same team, colours and start, that explores it, because the `φ = 1`
  adversary can give every frame the `φ = 2` adversary can.  So two robots fail on the
  `N × N` torus, `N = 625 k² + 9` (`TorusTwoRobotsFail.two_robots_fail`, Theorem 1 of the paper),
  and three one-colour robots fail on the `bigN × bigN` torus, even with chirality
  (`TorusThreeOneColourFail.three_one_colour_fail`, Theorem 2); both tori are admitted.
* **Not vacuous**: A₂ meets the goal on the `4 × 4` torus in both models (`met`,
  `met_chirality`), and the smaller teams exist and admit tori (`two_inhabited`,
  `three_one_colour_inhabited`).

Not covered: `optimal_colours_torus_fsync_perpetual_chirality` (`ColourComplexityIs M 2`: its lower
half says that no team of one-colour robots, however large, explores every admitted torus with
chirality at `φ = 1`; the paper's Theorem 2 is for three robots, and four oblivious robots do
explore at `φ = 2`), and the open question `open_torus_fsync_perpetual_exploration_luminous_0`
(two colours without chirality; see `proof/torus-two-colours-status.md`).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusPhi1

open MobilityMatters.Formalization
open MobilityMatters.Assemble.LuminousTorus (allFrames rotFrames TorusWorld TConfig)
open MobilityMatters.Assemble.LuminousTorusPhi1 (paperTorusModel TorusAlgo SolvesTorus)
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Theorems.TorusPhi1Reduction (lift solves_lift Compat compat_all compat_rot
  compat_all_rot)
open MobilityMatters.Theorems.TorusThreeOneColourFail (bigN)

/-! ## The `φ = 1` impossibilities, from the `φ = 2` ones -/

lemma compat_self (F : List (Fin 8)) (hF : F = allFrames ∨ F = rotFrames) : Compat F F := by
  rcases hF with rfl | rfl
  · exact compat_all
  · exact compat_rot

lemma compat_to_rot (F : List (Fin 8)) (hF : F = allFrames ∨ F = rotFrames) :
    Compat F rotFrames := by
  rcases hF with rfl | rfl
  · exact compat_all_rot
  · exact compat_rot

/-- **Two robots fail at `φ = 1`** (Theorem 1 of the paper): an algorithm of at most two robots
and `k` colours does not explore the `N × N` torus, `N = 625 k² + 9`. -/
theorem two_robots_fail_phi1 (F : List (Fin 8)) (hF : F = allFrames ∨ F = rotFrames)
    (alg : TorusAlgo) (hr : alg.robots ≤ 2) :
    ¬ SolvesTorus F alg (625 * (alg.colours * alg.colours) + 9)
      (625 * (alg.colours * alg.colours) + 9) := fun h =>
  MobilityMatters.Theorems.TorusTwoRobotsFail.two_robots_fail F hF (lift F alg) hr
    (solves_lift (compat_self F hF) alg _ _ h)

/-- **Three one-colour robots fail at `φ = 1`**, with or without chirality (Theorem 2 of the
paper): such an algorithm does not explore the `bigN × bigN` torus. -/
theorem three_one_colour_fail_phi1 (F : List (Fin 8)) (hF : F = allFrames ∨ F = rotFrames)
    (alg : TorusAlgo) (hr : alg.robots = 3) (hc : alg.colours ≤ 1) :
    ¬ SolvesTorus F alg bigN bigN := fun h =>
  MobilityMatters.Theorems.TorusThreeOneColourFail.three_one_colour_fail (lift F alg) hr hc
    (solves_lift (compat_to_rot F hF) alg _ _ h)

/-! ## The lower bounds in the paper's model with `φ = 1` -/

/-- **No algorithm of at most two robots explores every admitted torus.** -/
theorem lb_agents_paper (asm : Assumptions) (F : List (Fin 8))
    (hF : F = allFrames ∨ F = rotFrames) :
    QuestionOn (paperTorusModel asm F) (fun _ => True) (Bound.atMost fun _ => 2) Bound.finite
      Bound.finite Bound.finite := by
  rintro ⟨alg, ha, -, -, -, ⟨w, -⟩, hall⟩
  have hr : alg.robots ≤ 2 := ha w
  exact two_robots_fail_phi1 F hF alg hr
    (hall ⟨(625 * (alg.colours * alg.colours) + 9, 625 * (alg.colours * alg.colours) + 9),
      by simp only; omega, by simp only; omega⟩ ⟨by simp only; omega, by simp only; omega⟩ trivial)

/-- **Every algorithm that explores every admitted torus has at least three robots.** -/
theorem three_le_agents_paper (asm : Assumptions) (F : List (Fin 8))
    (hF : F = allFrames ∨ F = rotFrames) (alg : TorusAlgo)
    (h : ∀ w : TorusWorld, (paperTorusModel asm F).admits alg w →
      (paperTorusModel asm F).Solves alg w) : 3 ≤ alg.robots := by
  by_contra hlt
  have hr : alg.robots ≤ 2 := by omega
  exact two_robots_fail_phi1 F hF alg hr
    (h ⟨(625 * (alg.colours * alg.colours) + 9, 625 * (alg.colours * alg.colours) + 9),
      by simp only; omega, by simp only; omega⟩ ⟨by simp only; omega, by simp only; omega⟩)

/-- The failing torus of three one-colour robots, `bigN × bigN`. -/
def wBig : TorusWorld := ⟨(bigN, bigN), by unfold bigN; norm_num, by unfold bigN; norm_num⟩

/-- **No algorithm of three robots with one colour explores every admitted torus.** -/
theorem lb_colours_paper (asm : Assumptions) (F : List (Fin 8))
    (hF : F = allFrames ∨ F = rotFrames) :
    QuestionOn (paperTorusModel asm F) (fun _ => True) (Bound.exact 3) (Bound.atMost fun _ => 1)
      Bound.finite Bound.finite := by
  rintro ⟨alg, ha, hc, -, -, -, hall⟩
  have hr : alg.robots = 3 := ha wBig
  have hk : alg.colours ≤ 1 := hc wBig
  have hadm : (paperTorusModel asm F).admits alg wBig := by
    show alg.robots + 1 ≤ bigN ∧ alg.robots + 1 ≤ bigN
    rw [hr]; unfold bigN; norm_num
  exact three_one_colour_fail_phi1 F hF alg hr hk (hall wBig hadm trivial)

/-! ## The algorithms -/

open MobilityMatters.Theorems.TorusThreePhi1Local (a2Algo)
open MobilityMatters.Theorems.TorusThreePhi1Every (a2_solves)
open MobilityMatters.Theorems.TorusChiralPhi1Local (c112Algo)
open MobilityMatters.Theorems.TorusChiralPhi1Every (c112_solves)

/-- **A₂ explores every torus it admits** (sides `≥ 4`), without chirality. -/
theorem a2_meets : ∀ w, model_torus_fsync_perpetual.admits a2Algo w →
    model_torus_fsync_perpetual.Solves a2Algo w := fun w hw =>
  a2_solves allFrames (Or.inl rfl) w.1.1 w.1.2 hw.1 hw.2

/-- **A₂ explores every torus it admits**, with chirality. -/
theorem a2_meets_chirality : ∀ w, model_torus_fsync_perpetual_chirality.admits a2Algo w →
    model_torus_fsync_perpetual_chirality.Solves a2Algo w := fun w hw =>
  a2_solves rotFrames (Or.inr rfl) w.1.1 w.1.2 hw.1 hw.2

/-- **c112 explores every torus it admits** (sides `≥ 4`), with chirality. -/
theorem c112_meets : ∀ w, model_torus_fsync_perpetual_chirality.admits c112Algo w →
    model_torus_fsync_perpetual_chirality.Solves c112Algo w := fun w hw =>
  c112_solves w.1.1 w.1.2 hw.1 hw.2

/-! ## The rows of `torus-fsync-perpetual` (no chirality) -/

/-- **[Darwich2023Torus], `torus-fsync-perpetual`: three robots with three colours explore every
admitted torus perpetually without chirality — PROVED over the generated model** (the paper's
`A₂`, on every torus with sides `≥ 4`). -/
theorem result_A2 :
    Claims.exploration_luminous.obligation_Darwich2023Torus_torus_fsync_perpetual_0
      model_torus_fsync_perpetual model_torus_fsync_perpetual_assumptions :=
  ⟨a2Algo, fun _ => le_refl 3, fun _ => le_refl 3, trivial, trivial, ⟨⟨(15, 15), by norm_num, by norm_num⟩, by decide, by decide⟩, a2_meets⟩

/-- **[Darwich2023Torus], `torus-fsync-perpetual`: at least three robots — PROVED over the
generated model** (Theorem 1). -/
theorem lb_agents :
    Claims.exploration_luminous.obligation_lb_Darwich2023Torus_torus_fsync_perpetual_0
      model_torus_fsync_perpetual model_torus_fsync_perpetual_assumptions :=
  lb_agents_paper _ allFrames (Or.inl rfl)

/-- **[Darwich2023Torus], `torus-fsync-perpetual`: three robots need two colours — PROVED over
the generated model** (Theorem 2). -/
theorem lb_colours :
    Claims.exploration_luminous.obligation_lb_Darwich2023Torus_torus_fsync_perpetual_1
      model_torus_fsync_perpetual model_torus_fsync_perpetual_assumptions :=
  lb_colours_paper _ allFrames (Or.inl rfl)

/-- **`torus-fsync-perpetual`: the agent complexity is three — PROVED over the generated
model.** -/
theorem optimal_agents :
    Claims.exploration_luminous.obligation_optimal_agents_torus_fsync_perpetual
      model_torus_fsync_perpetual model_torus_fsync_perpetual_assumptions :=
  ⟨⟨a2Algo, le_refl 3, ⟨⟨(15, 15), by norm_num, by norm_num⟩, by decide, by decide⟩, a2_meets⟩, three_le_agents_paper _ allFrames (Or.inl rfl)⟩

/-! ## The rows of `torus-fsync-perpetual-chirality` -/

/-- **[Darwich2023Torus], `torus-fsync-perpetual-chirality`: three robots with two colours explore
every admitted torus perpetually with chirality — PROVED over the generated model** (the witness
is the search-found c112, not the paper's `A₁`; every torus with sides `≥ 4`). -/
theorem result_chirality :
    Claims.exploration_luminous.obligation_Darwich2023Torus_torus_fsync_perpetual_chirality_0
      model_torus_fsync_perpetual_chirality model_torus_fsync_perpetual_chirality_assumptions :=
  ⟨c112Algo, fun _ => le_refl 3, fun _ => le_refl 2, trivial, trivial, ⟨⟨(15, 15), by norm_num, by norm_num⟩, by decide, by decide⟩, c112_meets⟩

/-- **[Darwich2023Torus], `torus-fsync-perpetual-chirality`: at least three robots — PROVED over
the generated model** (Theorem 1, with chirality). -/
theorem lb_agents_chirality :
    Claims.exploration_luminous.obligation_lb_Darwich2023Torus_torus_fsync_perpetual_chirality_0
      model_torus_fsync_perpetual_chirality model_torus_fsync_perpetual_chirality_assumptions :=
  lb_agents_paper _ rotFrames (Or.inr rfl)

/-- **[Darwich2023Torus], `torus-fsync-perpetual-chirality`: three robots need two colours —
PROVED over the generated model** (Theorem 2, with chirality). -/
theorem lb_colours_chirality :
    Claims.exploration_luminous.obligation_lb_Darwich2023Torus_torus_fsync_perpetual_chirality_1
      model_torus_fsync_perpetual_chirality model_torus_fsync_perpetual_chirality_assumptions :=
  lb_colours_paper _ rotFrames (Or.inr rfl)

/-- **`torus-fsync-perpetual-chirality`: the agent complexity is three — PROVED over the
generated model.** -/
theorem optimal_agents_chirality :
    Claims.exploration_luminous.obligation_optimal_agents_torus_fsync_perpetual_chirality
      model_torus_fsync_perpetual_chirality model_torus_fsync_perpetual_chirality_assumptions :=
  ⟨⟨c112Algo, le_refl 3, ⟨⟨(15, 15), by norm_num, by norm_num⟩, by decide, by decide⟩, c112_meets⟩, three_le_agents_paper _ rotFrames (Or.inr rfl)⟩

/-- The upper half of `optimal_colours_torus_fsync_perpetual_chirality` (`ColourComplexityIs _ 2`):
an algorithm with two colours explores every admitted torus (c112). -/
theorem colours_two_upper_chirality :
    ∃ alg, model_torus_fsync_perpetual_chirality.colours alg ≤ 2 ∧
      ∀ w, model_torus_fsync_perpetual_chirality.admits alg w →
        model_torus_fsync_perpetual_chirality.Solves alg w :=
  ⟨c112Algo, le_refl 2, c112_meets⟩

/-! ## Not vacuous -/

/-- The `4 × 4` torus. -/
def w4 : TorusWorld := ⟨(4, 4), by norm_num, by norm_num⟩

/-- **Not vacuous** (no chirality): A₂ meets the goal on the `4 × 4` torus, which it admits. -/
theorem met : QuestionOn.Met model_torus_fsync_perpetual (fun _ => True) :=
  ⟨a2Algo, w4, ⟨le_refl 4, le_refl 4⟩, trivial, a2_meets w4 ⟨le_refl 4, le_refl 4⟩⟩

/-- **Not vacuous** (chirality): c112 meets the goal on the `4 × 4` torus. -/
theorem met_chirality : QuestionOn.Met model_torus_fsync_perpetual_chirality (fun _ => True) :=
  ⟨c112Algo, w4, ⟨le_refl 4, le_refl 4⟩, trivial, c112_meets w4 ⟨le_refl 4, le_refl 4⟩⟩

/-- An algorithm of `r` robots, one colour, that stays put. -/
def still (r : ℕ) (hr : 0 < r) : TorusAlgo where
  robots := r
  colours := 1
  robots_pos := hr
  colours_pos := by norm_num
  rule _ := (0, .stay)
  start C R := fun i => ⟨((i.val : ZMod C), (0 : ZMod R)), 0⟩

/-- **The smaller values exist**: an algorithm of two robots admits the `4 × 4` torus. -/
theorem two_inhabited (asm : Assumptions) (F : List (Fin 8)) :
    ∃ alg : TorusAlgo, alg.robots = 2 ∧ ∃ w : TorusWorld, (paperTorusModel asm F).admits alg w :=
  ⟨still 2 (by norm_num), rfl, w4, by decide, by decide⟩

/-- **The class of the colour bound is inhabited**: an algorithm of three robots with one colour
admits the `4 × 4` torus. -/
theorem three_one_colour_inhabited (asm : Assumptions) (F : List (Fin 8)) :
    ∃ alg : TorusAlgo, alg.robots = 3 ∧ alg.colours = 1 ∧
      ∃ w : TorusWorld, (paperTorusModel asm F).admits alg w :=
  ⟨still 3 (by norm_num), rfl, rfl, w4, by decide, by decide⟩

end MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusPhi1

#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusPhi1.result_A2
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusPhi1.lb_agents
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusPhi1.lb_colours
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusPhi1.optimal_agents
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusPhi1.result_chirality
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusPhi1.lb_agents_chirality
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusPhi1.lb_colours_chirality
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusPhi1.optimal_agents_chirality
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusPhi1.colours_two_upper_chirality
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusPhi1.met
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusPhi1.met_chirality
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusPhi1.two_inhabited
#print axioms MobilityMatters.Survey.ExplorationLuminous.GeneratedTorusPhi1.three_one_colour_inhabited

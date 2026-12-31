module

public import MobilityMatters.Formalization.Bound.MutualVisibility.Fat
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Stmts
public import MobilityMatters.Assemble.Plane.ComposeAdmissible
public import MobilityMatters.Survey.MutualVisibility.Shared.LeastboundLe

@[expose] public section

/-!
# Mutual visibility, fat robots, ASYNC, rigid, one axis: the row from the per-run statements

Stub of hub task #924 (split, 11 Dec 2026).  **To prove**: `row_of_stmts`, the bound statement of
row `obligation_Bhagat2024Fat_fat_0` (`ClaimT model_fat (atLeast 3) (bigO 1) finite (bigO size)`)
for the program `p`, from the per-run statements of `Stmts.lean`, as hub task #1729 did for
`model_lights_async_one_axis` (`Rows/LightsAsyncOneAxis/Poudel2021FaultTolerant/Assemble.lean`).

Proof plan: the algorithm is `⟨p, Compose.Parts.uniform_admissible parts_fat axes_fat goal_fat rfl p⟩`;
on a world of team `k` the uniform run is `p.run k` (`TeamOk` from the world, `Compose.uniformRun`);
the event branch is routed (`⟨rfl, rfl⟩`); the start is `FatConfig` (`Body.Fat.boundaryMeaning`)
and injective (goal start); colours `p.c ≤ p.c * 1 + p.c`; `Solves`: the goal is
`withContact (some .touchAtRest)` of `(∀ t, FatConfig) ∧ ∃ t, sight`, from `hS`
(`SweptFree.touchAllowed`, `SweptFree.fatConfig_endpoints`), `hE` (some `T` ends `A k + B` epochs)
and `hP`; time: `timeBound k (p.run k) w (A k + B)` from `hS`, `hP`, then `leastBound ≤ A k + B
≤ (A + B) size + (A + B)` with `size = k` (injective start); a covered world: three robots of
`Compose.spreadConfig`.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Thm 1, Lemma 3.17 p. 93, from the per-run statements | `row_of_stmts` | PROVED (from the per-run statements as hypotheses) |

Status (hub task #3394): `row_of_stmts` PROVED from its hypotheses `EpochsStmt`, `SafetyStmt p`,
`ProgressStmt p A B` (the row itself rests on `Stmts.epochs_exist` #3393 and
`Algorithm.bhagat_solver` #3395), following the plan above.  Colour constant `p.c`, time constant
`A + B`; the covered world `fa_world3` is three robots three units apart (a copy of
`Compose.spreadConfig` at `n = 3`, `fa_spread3`, so that `ComposeFacts` and its goal families are
not imported).  Helpers: `fa_leastBound_le` (copy of `Poudel2021FaultTolerant.Assemble.as_leastBound_le`),
`fa_spread3_fat`, `fa_spread3_injective`, `fa_world3`.  Axioms: propext, Classical.choice,
Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Assemble

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts

/-- The least bound is at most every bound (thin application of `Shared.leastBound_le_of`, task 6552). -/
theorem fa_leastBound_le {B : ℕ → Prop} {m : ℕ} (h : B m) : Compose.leastBound B ≤ m :=
  Shared.leastBound_le_of h

/-- Three robots on a line, three units apart (as `Compose.spreadConfig`). -/
noncomputable def fa_spread3 : Config 3 := fun i => !₂[3 * (i.val : ℝ), 0]

theorem fa_spread3_x (i : Fin 3) : (fa_spread3 i) 0 = 3 * (i.val : ℝ) := by
  simp [fa_spread3]

theorem fa_spread3_fat : FatConfig fa_spread3 := by
  intro i j hij
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hx : |(fa_spread3 i) 0 - (fa_spread3 j) 0| ≤ dist (fa_spread3 i) (fa_spread3 j) := by
    rw [EuclideanSpace.dist_eq]
    refine Real.le_sqrt_of_sq_le ?_
    rw [Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
    nlinarith [sq_nonneg ((fa_spread3 i) 1 - (fa_spread3 j) 1)]
  rw [fa_spread3_x, fa_spread3_x] at hx
  have h1 : (1:ℝ) ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
    rcases Nat.lt_or_ge i.val j.val with hlt | hge
    · have hcast : (1:ℝ) + (i.val : ℝ) ≤ (j.val : ℝ) := by exact_mod_cast (by omega : 1 + i.val ≤ j.val)
      rw [abs_of_nonpos (by linarith)]; linarith
    · have hcast : (1:ℝ) + (j.val : ℝ) ≤ (i.val : ℝ) := by exact_mod_cast (by omega : 1 + j.val ≤ i.val)
      rw [abs_of_nonneg (by linarith)]; linarith
  have h3 : |3 * (i.val : ℝ) - 3 * (j.val : ℝ)| = 3 * |(i.val : ℝ) - (j.val : ℝ)| := by
    rw [show 3 * (i.val : ℝ) - 3 * (j.val : ℝ) = 3 * ((i.val : ℝ) - (j.val : ℝ)) by ring,
      abs_mul, abs_of_pos (by norm_num)]
  linarith

theorem fa_spread3_injective : Function.Injective fa_spread3 := by
  intro i j h
  have h0 := congrArg (fun q : P => q 0) h
  simp only [fa_spread3_x] at h0
  exact Fin.ext (by exact_mod_cast (by linarith : (i.val : ℝ) = j.val))

/-- A well-formed world of `model_fat` with three robots (non-vacuity of the class `atLeast 3`). -/
noncomputable def fa_world3 : model_fat.World :=
  ⟨⟨3, ⟨fa_spread3, 0⟩⟩, ⟨(by decide : 2 ≤ 3), fa_spread3_fat, fa_spread3_injective⟩⟩

/-- **The row from the per-run statements**: a team-free program that is safe and reaches mutual
visibility within `A k + B` epochs solves the row `obligation_Bhagat2024Fat_fat_0` at the
variant's model, with palette `p.c` (a constant) and time `O(size)`. -/
theorem row_of_stmts (p : PlaneUniformProgram axes_fat) (A B : ℕ) (hE : EpochsStmt)
    (hS : SafetyStmt p) (hP : ProgressStmt p A B) :
    Claims.mutual_visibility.obligation_Bhagat2024Fat_fat_0_at_model := by
  let u : model_fat.Algo := ⟨p, Compose.Parts.uniform_admissible parts_fat axes_fat goal_fat rfl p⟩
  have hev : (parts_fat.readings axes_fat goal_fat (some .touchAtRest)).events := ⟨rfl, rfl⟩
  have hrun : ∀ k (hT : TeamOk goal_fat.team k),
      Compose.uniformRun axes_fat goal_fat (parts_fat.readings axes_fat goal_fat (some .touchAtRest))
        (parts_fat.admitsIdle axes_fat goal_fat rfl) u () k = ⟨k, p.run k, u.2 k hT⟩ := by
    intro k hT
    unfold Compose.uniformRun
    exact dite_eq_left hT
  have hadmits : ∀ w : model_fat.World, model_fat.admits u w := by
    rintro ⟨⟨k, inst⟩, hwf⟩
    show (Compose.uniformRun axes_fat goal_fat
      (parts_fat.readings axes_fat goal_fat (some .touchAtRest))
        (parts_fat.admitsIdle axes_fat goal_fat rfl) u () k).1 = k
    rw [hrun k hwf.1]
  have key : ∀ w : model_fat.World, 3 ≤ model_fat.team w →
      model_fat.coloursAt u w ≤ p.c ∧ model_fat.Solves u w ∧ model_fat.timeBounded u w ∧
      model_fat.time u w ≤ (A + B) * model_fat.size w + (A + B) := by
    rintro ⟨⟨k, inst⟩, hwf⟩ hk
    have hk3 : 3 ≤ k := hk
    have hT : TeamOk goal_fat.team k := hwf.1
    have hfat : FatConfig inst.start := hwf.2.1
    have hinj : Function.Injective inst.start := hwf.2.2
    have htb : (parts_fat.events axes_fat (some .touchAtRest)).timeBound k
        (p.run k) ⟨k, inst⟩ (A * k + B) := by
      intro h r d hadm T hTe
      have hC := hS k inst hk3 hinj hfat r d hadm
      obtain ⟨t, ht, hsee⟩ := hP k inst hk3 hinj hfat r d hadm T hTe
      show ((∀ t, FatOn Finset.univ (r.posAt t)) ∧
        ∃ t ≤ T, ∀ i ∈ Finset.univ, ∀ j ∈ Finset.univ, i ≠ j → SeesFatBoundary (r.posAt t) i j) ∧
          CollisionFreeRun .touchAtRest r.posAt
      exact ⟨⟨fun t i _ j _ hij =>
          (hC t).touchAllowed.fatConfig_endpoints.1 i j hij,
        t, ht, fun i _ j _ hij => hsee i j hij⟩, hC⟩
    have hsz : (Finset.univ.image inst.start).card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    refine ⟨?_, ?_, ?_, ?_⟩
    · show (parts_fat.readings axes_fat goal_fat (some .touchAtRest)).colours
        (Compose.uniformRun axes_fat goal_fat
          (parts_fat.readings axes_fat goal_fat (some .touchAtRest))
          (parts_fat.admitsIdle axes_fat goal_fat rfl) u () k).2.1.c ≤ p.c
      rw [hrun k hT]
      exact le_rfl
    · show (Compose.modelOf axes_fat goal_fat
          (parts_fat.readings axes_fat goal_fat (some .touchAtRest))).Solves
        (Compose.uniformRun axes_fat goal_fat
          (parts_fat.readings axes_fat goal_fat (some .touchAtRest))
          (parts_fat.admitsIdle axes_fat goal_fat rfl) u () k) ⟨⟨k, inst⟩, hwf⟩
      rw [hrun k hT]
      refine ⟨rfl, ?_⟩
      rw [ite_eq_left hev]
      intro h r d hadm
      have hC := hS k inst hk3 hinj hfat r d hadm
      obtain ⟨T, hTe⟩ := hE k _ _ r d hadm (A * k + B)
      obtain ⟨t, -, hsee⟩ := hP k inst hk3 hinj hfat r d hadm T hTe
      show ((∀ t, FatConfig (r.posAt t)) ∧
        ∃ t, ∀ i j, i ≠ j → SeesFatBoundary (r.posAt t) i j) ∧
          CollisionFreeRun .touchAtRest r.posAt
      exact ⟨⟨fun t => (hC t).touchAllowed.fatConfig_endpoints.1, t, hsee⟩, hC⟩
    · show (Compose.modelOf axes_fat goal_fat
          (parts_fat.readings axes_fat goal_fat (some .touchAtRest))).timeBounded
        (Compose.uniformRun axes_fat goal_fat
          (parts_fat.readings axes_fat goal_fat (some .touchAtRest))
          (parts_fat.admitsIdle axes_fat goal_fat rfl) u () k) ⟨⟨k, inst⟩, hwf⟩
      rw [hrun k hT]
      dsimp only [Compose.modelOf]
      rw [ite_eq_left hev]
      exact ⟨A * k + B, htb⟩
    · show (Compose.modelOf axes_fat goal_fat
          (parts_fat.readings axes_fat goal_fat (some .touchAtRest))).time
        (Compose.uniformRun axes_fat goal_fat
          (parts_fat.readings axes_fat goal_fat (some .touchAtRest))
          (parts_fat.admitsIdle axes_fat goal_fat rfl) u () k) ⟨⟨k, inst⟩, hwf⟩ ≤
          (A + B) * (Finset.univ.image inst.start).card + (A + B)
      rw [hrun k hT, hsz]
      dsimp only [Compose.modelOf]
      rw [ite_eq_left hev]
      refine le_trans (fa_leastBound_le htb) ?_
      nlinarith [Nat.zero_le (B * k)]
  have hcov : ∀ w, Covers model_fat (Bound.atLeast (fun _ => 3)) 0 u w → 3 ≤ model_fat.team w :=
    fun w hw => by rw [← model_fat_teamAt u w]; exact hw.2
  refine ⟨u, 0, ⟨fa_world3, hadmits fa_world3, le_refl 3⟩,
    ⟨p.c, fun w hw => le_trans (key w (hcov w hw)).1 (by simp)⟩, trivial,
    ⟨⟨A + B, fun w hw => (key w (hcov w hw)).2.2.2⟩, fun w hw => (key w (hcov w hw)).2.2.1⟩,
    fun w hw => (key w (hcov w hw)).2.1⟩

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Assemble

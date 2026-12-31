module

public import MobilityMatters.Formalization.Previews.Scattering.WeakMultiplicity
public import MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel

@[expose] public section

/-!
# Scattering with global weak multiplicity detection: no `O(1)` expected rounds

[Bramas2017RandomBit] (arXiv version), Theorem 4.1, p.14: "There exists no scattering algorithm with
O(1) expected rounds complexity that uses only global weak multiplicity detection."  The proof is on
pp.14-15.  The theorem is proved here exactly as the accepted statement
`Previews.scattering.obligation_lb_Bramas2017RandomBit_weak_multiplicity_0` (task #66) says it.

## Proof (the source's)

Fix a program with finitely many destinations per view, and suppose its expected time is at most `E`
for every team.  All robots start at one point and are all activated in every round, with upright
unit frames, and every move reaches its destination (`fullAdv`).  With weak multiplicity detection
a robot whose team stands on a finite set `S` has only finitely many views, whatever the size of the
team, so after one round the team stands on a finite set that depends on `S` only
(`finite_next_support`).  Hence for every round `t` there is one finite set that contains all the
positions of round `t`, for every team size and every outcome of the coins
(`finite_support_at_round`).  A team with more robots than there are points in the sets of the
rounds `0, …, E` is not scattered in these rounds, for any outcome of the coins, so it needs at
least `E + 1` epochs, and so does the expectation.

The source writes the finiteness step for one set `P` of `u` points; the induction over the rounds,
which it leaves to the reader, is `finite_support_at_round`.

| source | Lean | status |
|---|---|---|
| [Bramas2017RandomBit] pp.14-15, "There is a finite number of equivalence classes, so the image of `k_A` is finite" | `finite_next_support` | PROVED |
| [Bramas2017RandomBit] p.15, "after E rounds there is a maximum number of points where robots can lie" | `finite_support_at_round` | PROVED |
| [Bramas2017RandomBit] Theorem 4.1, p.14 | `lb_Bramas2017RandomBit_weak_multiplicity_0` | PROVED |
| the same as the survey row | `obligation_lb_Bramas2017RandomBit_weak_multiplicity_0_at_model` | PROVED |

Reading of the model (the statement's, see its docstring): one program for every team size, fresh
fair coins at every activation, an adversary fixed before the coins, non-rigid moves of at least
`δ`, finitely many destinations per view (`FiniteRange`; p.5, "robots cannot use an infinite number
of random bits in a single execution").  The hard run is fully synchronous and its moves are
complete, so it is a run of every scheduler and movement the source considers.
The generated claim repeats the preview (25 Dec 2026) and does not read the model.
-/

namespace MobilityMatters.Survey.Scattering.WeakMultiplicityLower

open MeasureTheory
open scoped ENNReal
open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.CoinRuns

noncomputable section

/-- The upright unit frame centred at `p`. -/
def uprightFrame (p : P) : Frame := ⟨p, 1, one_pos, 1, by simp⟩

/-- The adversary of the hard run: every robot is active in every round, its frame is upright with
unit `1`, and every move reaches its destination. -/
def fullAdv (n : ℕ) : CoinAdv n where
  sched := fun _ => Set.univ
  frames := fun _ _ => uprightFrame 0
  travel := fun _ _ => 1

/-- The schedule of the hard run is SSYNC (it is FSYNC) when there is a robot. -/
theorem fullAdv_isSSync (n : ℕ) [NeZero n] : IsSSync (fullAdv n).sched :=
  IsFSync.isSSync fun _ => rfl

/-- One round of the hard run: each robot goes to the destination it computes. -/
theorem fullAdv_step (δ : ℝ) (A : CoinProgram .weak) {n : ℕ} (t : ℕ) (coins : Fin n → Coin)
    (c : Config n) (i : Fin n) :
    coinStep .unlimited (.nonRigid δ) A ((fullAdv n).sched t) ((fullAdv n).planeAdv t c) coins c i =
      (uprightFrame (c i)).toGlobal
        (A ⟨(uprightFrame (c i)).toLocal (c i),
          Multiplicity.observe .weak
            (visiblePositions .unlimited (uprightFrame (c i)) c i)⟩ (coins i)) := by
  exact (coinStep_active _ _ _ _ _ _ (show i ∈ (fullAdv n).sched t from Set.mem_univ i)).trans
    (dite_eq_left (le_refl (1 : ℝ)))

/-- **Finitely many views, so finitely many next positions**, whatever the size of the team: if the
robots stand on the finite set `S`, after one round of the hard run they stand on a finite set that
depends only on the program and on `S`. -/
theorem finite_next_support {A : CoinProgram .weak} (hA : FiniteRange A) (δ : ℝ) {S : Set P}
    (hS : S.Finite) :
    ∃ T : Set P, T.Finite ∧ ∀ (n t : ℕ) (coins : Fin n → Coin) (c : Config n), (∀ i, c i ∈ S) →
      ∀ i, coinStep .unlimited (.nonRigid δ) A ((fullAdv n).sched t) ((fullAdv n).planeAdv t c)
        coins c i ∈ T := by
  classical
  let cells : P → Finset (P × Occupancy) := fun p =>
    (hS.toFinset.image (uprightFrame p).toLocal) ×ˢ {Occupancy.single, Occupancy.multiple}
  refine ⟨⋃ p ∈ S, ⋃ v ∈ ((cells p).powerset : Set (Finset (P × Occupancy))),
    (uprightFrame p).toGlobal '' Set.range (A ⟨(uprightFrame p).toLocal p, v⟩), ?_, ?_⟩
  · exact hS.biUnion fun p _ => (Finset.finite_toSet _).biUnion fun v _ => (hA _).image _
  · intro n t coins c hc i
    rw [fullAdv_step]
    refine Set.mem_biUnion (hc i) (Set.mem_biUnion (x := Multiplicity.observe .weak
      (visiblePositions .unlimited (uprightFrame (c i)) c i)) ?_
      (Set.mem_image_of_mem _ (Set.mem_range_self _)))
    rw [Finset.mem_coe, Finset.mem_powerset]
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    refine Finset.mem_product.mpr ⟨?_, ?_⟩
    · have hp' := Multiset.mem_toFinset.mp hp
      rw [visiblePositions, Multiset.mem_cons, Multiset.mem_map] at hp'
      rcases hp' with rfl | ⟨j, -, rfl⟩
      · exact Finset.mem_image_of_mem _ (hS.mem_toFinset.mpr (hc i))
      · exact Finset.mem_image_of_mem _ (hS.mem_toFinset.mpr (hc j))
    · cases Occupancy.ofCount (Multiset.count p
        (visiblePositions .unlimited (uprightFrame (c i)) c i)) <;> simp

/-- **One finite set for each round**: from the start with all robots at the origin, the positions
of round `t` lie in one finite set, for every team size and every outcome of the coins. -/
theorem finite_support_at_round {A : CoinProgram .weak} (hA : FiniteRange A) (δ : ℝ) (t : ℕ) :
    ∃ S : Set P, S.Finite ∧ ∀ (n : ℕ) (ω : CoinOutcome n) (i : Fin n),
      coinRun .unlimited (.nonRigid δ) A (fun _ => 0) (fullAdv n) ω t i ∈ S := by
  induction t with
  | zero => exact ⟨{0}, Set.finite_singleton 0, fun _ _ _ => rfl⟩
  | succ t ih =>
    obtain ⟨S, hS, hrun⟩ := ih
    obtain ⟨T, hT, hstep⟩ := finite_next_support hA δ hS
    exact ⟨T, hT, fun n ω i => hstep n t (ω.tape t) _ (hrun n ω) i⟩

/-- When every robot is active in every round, every round is an epoch. -/
theorem epochsBetween_full (n : ℕ) (m s : ℕ) :
    EpochsBetween (fullAdv n).sched m s (s + m) := by
  induction m generalizing s with
  | zero => exact le_rfl
  | succ m ih =>
    refine ⟨s + 1, ⟨by omega, fun i => ⟨s, by omega, by omega, Set.mem_univ i⟩⟩, ?_⟩
    have h := ih (s + 1)
    rwa [show s + 1 + m = s + (m + 1) by omega] at h

/-- The rounds `0, …, t - 1` of the hard run contain at least `t` epochs. -/
theorem le_epochsUpTo_full (n t : ℕ) : t ≤ epochsUpTo (fullAdv n).sched t := by
  classical
  unfold epochsUpTo
  exact Nat.le_findGreatest le_rfl (by simpa using epochsBetween_full n t 0)

/-- **Every constant is exceeded surely**: for every `E` there is a non-empty team that, started at
one point, needs at least `E + 1` epochs in the hard run, for every outcome of the coins. -/
theorem exists_team_slow {A : CoinProgram .weak} (hA : FiniteRange A) (δ : ℝ) (E : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∀ ω : CoinOutcome n,
      ((E + 1 : ℕ) : ℕ∞) ≤ scatterEpochs (fullAdv n).sched
        (coinRun .unlimited (.nonRigid δ) A (fun _ => 0) (fullAdv n) ω) := by
  classical
  choose S hS hrun using finite_support_at_round hA δ
  let U : Finset P := (Finset.range (E + 1)).biUnion fun t => (hS t).toFinset
  refine ⟨U.card + 1, Nat.succ_pos _, fun ω => le_iInf₂ fun t ht => ?_⟩
  by_contra hlt
  have hle : t ≤ E := by
    by_contra h
    exact hlt (Nat.cast_le.mpr ((by omega : E + 1 ≤ t).trans (le_epochsUpTo_full _ t)))
  have hcard : (Finset.univ : Finset (Fin (U.card + 1))).card ≤ U.card :=
    Finset.card_le_card_of_injOn _
      (fun i _ => Finset.mem_biUnion.mpr
        ⟨t, Finset.mem_range.mpr (by omega), (hS t).mem_toFinset.mpr (hrun t _ ω i)⟩)
      (Function.Injective.injOn ht)
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  omega

/-- **[Bramas2017RandomBit] Theorem 4.1, p.14**: "There exists no scattering algorithm with O(1)
expected rounds complexity that uses only global weak multiplicity detection."  The accepted
statement of task #66, proved as it stands. -/
theorem lb_Bramas2017RandomBit_weak_multiplicity_0 :
    Previews.scattering.obligation_lb_Bramas2017RandomBit_weak_multiplicity_0 := by
  rintro δ - ⟨A, hA, E, hE⟩
  obtain ⟨n, hn, hslow⟩ := exists_team_slow hA δ E
  have : NeZero n := ⟨hn.ne'⟩
  have hlow : ((E + 1 : ℕ) : ℝ≥0∞) ≤
      expRounds .unlimited (.nonRigid δ) A (fun _ => 0) (fullAdv n) := by
    calc ((E + 1 : ℕ) : ℝ≥0∞) = ∫⁻ _, ((E + 1 : ℕ) : ℝ≥0∞) ∂(coinLaw n) := by simp
      _ ≤ _ := lintegral_mono fun ω => by
        have h := ENat.toENNReal_le.mpr (hslow ω)
        simpa using h
  have h := hlow.trans (hE n _ (fullAdv n) (fullAdv_isSSync n))
  have h' : E + 1 ≤ E := by exact_mod_cast h
  omega

/-- **The survey's row** "not `O(1)`" of [Bramas2017RandomBit]: the generated claim repeats the
preview, and does not read the model. -/
theorem obligation_lb_Bramas2017RandomBit_weak_multiplicity_0_at_model :
    Claims.scattering.obligation_lb_Bramas2017RandomBit_weak_multiplicity_0
      WeakMultiplicityCoinModel.model_weak_multiplicity_coins
      WeakMultiplicityCoinModel.model_weak_multiplicity_coins_assumptions :=
  lb_Bramas2017RandomBit_weak_multiplicity_0

end

end MobilityMatters.Survey.Scattering.WeakMultiplicityLower

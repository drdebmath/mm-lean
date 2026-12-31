module

public import MobilityMatters.Assemble.Plane.ProbabilisticGoal
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.MeasurableSpace.Card
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.SetTheory.Ordinal.Basic

@[expose] public section

/-!
# The adversary that sees the choices, not the unused coins (hub task #6826)

ADDITIVE MODULE beside `Assemble/Plane/ProbabilisticGoal.lean`; nothing there is changed.

[Efrima2009Partition] p. 1356 lets the adaptive adversary decide "after learning the (possibly
randomized) choices made by the algorithm". `AdaptAdv` lets its decisions be any function of the
past **coins**, with no measurability condition. The tape of one round is infinite, so with the
axiom of choice such a function can encode all later coins in the coins of round `0`
(`foresight`, `lottery_not_probOne`). An argument "every phase succeeds with positive probability",
the paper's included, is then not available. `SolvesASc` adds the premise `SeesChoices`: the
decisions depend on the goal points the robots computed (`choice`), as on p. 1356.

`choice` is defined for every robot, activated or not, so the adversary also sees what the robots
that are not activated would have chosen. This only makes the adversary stronger.

This file does not say that the rows stated with `SolvesAS` are proved or false.

The second half is the probability for programs that read one coin per round (`OneBit`): against an
adversary that sees the choices, everything it knows before round `t` is a function of finitely many
bits (`run_bitPast`), so every event used is measurable without a premise on the adversary. If the
rounds of `W` and a wanted pattern `T` of the coins are fixed before the coins of the round, then
almost surely infinitely many rounds of `W` give streaks of any length in which every round of `W`
shows the pattern (`ae_streak`), by a betting argument (`betWeight`) and Fatou's lemma.

| Source | Lean name | Status |
|---|---|---|
| [Efrima2009Partition] p. 1356, adaptive adversary | `choice`, `SeesChoices`, `SolvesASc` | DEFINED |
| `SolvesAS` implies `SolvesASc` | `SolvesAS.solvesASc` | PROVED |
| coin-independent adversaries satisfy the premise | `seesChoices_ofOblivious` | PROVED |
| finding: `AdaptAdv` can foresee the coins on a set that every probability-1 event meets | `foresight`, `lottery_not_probOne` | PROVED |
| the adversary's knowledge is a function of the bits used | `run_bitPast` | PROVED |
| infinitely many rounds show the wanted pattern; long streaks | `ae_frequently_match`, `ae_streak` | PROVED |
-/

namespace MobilityMatters.Assemble.Plane.CoinRuns

open MeasureTheory ProbabilityTheory Filter Cardinal
open scoped ENNReal
open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Schedule
open MobilityMatters.Survey.ObliviousExploration.ProbabilisticContract

noncomputable section

/-! ## The adversary that sees the choices -/

/-- The goal point, in its local coordinates, that robot `i` computes in round `t` (computed for
every robot, activated or not). -/
def choice {d : Multiplicity} (vis : Visibility) (mv : Movement) (A : CoinProgram d) {k : ℕ}
    (s : Config k) (adv : AdaptAdv k) (ω : CoinOutcome k) (t : ℕ) (i : Fin k) : P :=
  let c := adaptRun vis mv A s adv ω t
  let F := (adv.planeAdv ω t c).frames i
  A ⟨F.toLocal (c i), Multiplicity.observe d (visiblePositions vis F c i)⟩ (ω.tape t i)

/-- **The adversary learns the choices made by the algorithm, not the unused coins**
([Efrima2009Partition] p. 1356).  Schedule and frames of round `t` depend on the choices of the
rounds before `t`; travel and crashes of round `t` also on the choices of round `t`. -/
def SeesChoices {d : Multiplicity} (vis : Visibility) (mv : Movement) (A : CoinProgram d) {k : ℕ}
    (s : Config k) (adv : AdaptAdv k) : Prop :=
  ∀ t ω ω', (∀ r < t, choice vis mv A s adv ω r = choice vis mv A s adv ω' r) →
    adv.sched ω t = adv.sched ω' t ∧ adv.frames ω t = adv.frames ω' t ∧
    (choice vis mv A s adv ω t = choice vis mv A s adv ω' t →
      adv.travel ω t = adv.travel ω' t ∧ adv.crashed ω t = adv.crashed ω' t)

/-- **Solves with probability 1 against the adversary that sees the choices**: `SolvesAS` with the
additional premise `SeesChoices`. -/
def SolvesASc (d : Multiplicity) (vis : Visibility) (mv : Movement) (f : ℕ → ℕ)
    (Start : (k : ℕ) → Config k → Prop)
    (G : (k : ℕ) → Set (Fin k) → (ℕ → Config k) → Prop) : Prop :=
  ∃ A : CoinProgram d, ∀ k (s : Config k), Start k s → ∀ adv : AdaptAdv k, adv.Fair →
    CrashBound f adv → SeesChoices vis mv A s adv →
      ProbOne (coinLaw k) (fun ω => G k (correct adv ω) (adaptRun vis mv A s adv ω))

/-- A program that solves against every adaptive adversary solves against those that see only the
choices. -/
theorem SolvesAS.solvesASc {d : Multiplicity} {vis : Visibility} {mv : Movement} {f : ℕ → ℕ}
    {Start : (k : ℕ) → Config k → Prop} {G : (k : ℕ) → Set (Fin k) → (ℕ → Config k) → Prop}
    (h : SolvesAS d vis mv f Start G) : SolvesASc d vis mv f Start G :=
  let ⟨A, hA⟩ := h
  ⟨A, fun k s hs adv h1 h2 _ => hA k s hs adv h1 h2⟩

/-- A coin-independent adversary sees no more than the choices. -/
theorem seesChoices_ofOblivious {d : Multiplicity} {vis : Visibility} {mv : Movement}
    (A : CoinProgram d) {k : ℕ} (s : Config k) (a : CoinAdv k) :
    SeesChoices vis mv A s (ofOblivious a) := fun _ _ _ _ => ⟨rfl, rfl, fun _ => ⟨rfl, rfl⟩⟩

/-! ## Why the premise is needed: `AdaptAdv` alone can foresee the coins -/

/-- Injective choice from continuum-large sets indexed by at most a continuum. -/
theorem exists_injective_choice {I X : Type} (hI : #I ≤ 𝔠) (T : I → Set X)
    (hT : ∀ i, 𝔠 ≤ #(T i)) : ∃ f : I → X, (∀ i, f i ∈ T i) ∧ Function.Injective f := by
  classical
  obtain ⟨r, wo, hr⟩ := Cardinal.exists_ord_eq I
  have hlt : ∀ i, #{j // r j i} < 𝔠 := fun i => by
    have h1 : (Ordinal.typein r i).card < #I := by
      rw [← Cardinal.lt_ord, hr]; exact Ordinal.typein_lt_type r i
    exact lt_of_lt_of_le h1 hI
  have hne : ∀ i (g : {j // r j i} → X), ∃ x ∈ T i, ∀ j, g j ≠ x := by
    intro i g
    by_contra hc
    push Not at hc
    have : T i ⊆ Set.range g := fun x hx => hc x hx
    exact absurd ((hT i).trans ((Cardinal.mk_le_mk_of_subset this).trans Cardinal.mk_range_le))
      (not_le.2 (hlt i))
  let F : ∀ i, (∀ j, r j i → X) → X := fun i g => (hne i fun j => g j.1 j.2).choose
  let f : I → X := wo.wf.fix F
  have hf : ∀ i, f i = (hne i fun j => f j.1).choose := fun i => wo.wf.fix_eq F i
  have h1 : ∀ i, f i ∈ T i := fun i => by rw [hf]; exact (hne i fun j => f j.1).choose_spec.1
  have h2 : ∀ i j, r j i → f j ≠ f i := fun i j h => by
    have := (hne i fun j => f j.1).choose_spec.2 ⟨j, h⟩
    rwa [← hf] at this
  refine ⟨f, h1, fun i j hij => ?_⟩
  rcases @trichotomous _ r _ i j with h | h | h
  · exact absurd hij (h2 j i h)
  · exact h
  · exact absurd hij.symm (h2 i j h)

/-- Each face of the fair coin has probability `1 / 2`. -/
theorem fairCoin_face (b : Bool) : fairCoin {b} = 1 / 2 := by
  cases b with
  | true => exact fairCoin_true
  | false =>
    have h : ({false} : Set Bool) = {true}ᶜ := by ext b; cases b <;> simp
    rw [h, prob_compl_eq_one_sub (measurableSet_singleton true), fairCoin_true]
    simp

/-- The event that robot `i` draws the tape `x` in round `0` has probability zero. -/
theorem first_tape_null {k : ℕ} (i : Fin k) (x : Coin) :
    coinLaw k {ω | ω.tape 0 i = x} = 0 := by
  have hinj : Function.Injective (fun b : ℕ => ((0, i, b) : ℕ × Fin k × ℕ)) := by
    intro a b h; simpa using h
  have h : ∀ n : ℕ, coinLaw k {ω | ω.tape 0 i = x} ≤ (1 / 2 : ℝ≥0∞) ^ n := by
    intro n
    calc coinLaw k {ω | ω.tape 0 i = x}
        ≤ coinLaw k (Set.pi ((Finset.range n).image fun b : ℕ => ((0, i, b) : ℕ × Fin k × ℕ))
            fun q => {x q.2.2}) := by
          apply measure_mono
          rintro ω hω q hq
          obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq)
          exact congrFun hω b
      _ = ∏ q ∈ (Finset.range n).image fun b : ℕ => ((0, i, b) : ℕ × Fin k × ℕ),
            fairCoin {x q.2.2} :=
          Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)
      _ = _ := by simp [fairCoin_face, Finset.card_image_of_injective _ hinj]
  have ht : Tendsto (fun n : ℕ => (1 / 2 : ℝ≥0∞) ^ n) atTop (nhds 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by simp)
  exact le_antisymm (ge_of_tendsto' ht h) (zero_le)

/-- A measurable set of full measure has continuum many round-0 tapes of robot `i`. -/
theorem first_tapes_large {k : ℕ} (i : Fin k) {S : Set (CoinOutcome k)} (hS : MeasurableSet S)
    (h1 : coinLaw k S = 1) : 𝔠 ≤ #((fun ω : CoinOutcome k => ω.tape 0 i) '' S) := by
  obtain ⟨C, hCS, hC, hpos⟩ := hS.exists_isCompact_lt_add (μ := coinLaw k) (by simp [h1])
    (ε := 1) one_ne_zero
  have hCpos : coinLaw k C ≠ 0 := by
    intro h; rw [h1, h, zero_add] at hpos; exact lt_irrefl _ hpos
  have hcont : Continuous (fun ω : CoinOutcome k => ω.tape 0 i) := by
    unfold CoinOutcome.tape; fun_prop
  set D := (fun ω : CoinOutcome k => ω.tape 0 i) '' C with hD
  have hDc : IsClosed D := (hC.image hcont).isClosed
  have hunc : ¬ D.Countable := by
    intro hc
    apply hCpos
    refine measure_mono_null (t := ⋃ x ∈ D, {ω : CoinOutcome k | ω.tape 0 i = x}) ?_
      ((measure_biUnion_null_iff hc).2 fun x _ => first_tape_null i x)
    intro ω hω
    simp only [Set.mem_iUnion]
    exact ⟨_, ⟨ω, hω, rfl⟩, rfl⟩
  have : TopologicalSpace.IsCompletelyMetrizableSpace Bool := inferInstance
  have : PolishSpace Bool := {}
  have : PolishSpace Coin := (inferInstance : PolishSpace (ℕ → Bool))
  obtain ⟨f, hf, -, hinj⟩ := hDc.exists_nat_bool_injection_of_not_countable hunc
  have h2 : 𝔠 ≤ #D := by
    have : #(ℕ → Bool) ≤ #D :=
      Cardinal.mk_le_of_injective (f := fun x => (⟨f x, hf ⟨x, rfl⟩⟩ : D))
        (fun a b h => hinj (congrArg Subtype.val h))
    simpa using this
  exact h2.trans (Cardinal.mk_le_mk_of_subset (Set.image_mono hCS))

/-- **A set met by every event of probability 1, on which round 0 determines all coins.** -/
theorem exists_foreseen {k : ℕ} (i : Fin k) : ∃ B : Set (CoinOutcome k),
    (∀ S, MeasurableSet S → coinLaw k S = 1 → (S ∩ B).Nonempty) ∧
    ∀ ω ∈ B, ∀ ω' ∈ B, Past 1 ω ω' → ω = ω' := by
  let I := {S : Set (CoinOutcome k) // MeasurableSet S ∧ coinLaw k S = 1}
  have hI : #I ≤ 𝔠 := by
    obtain ⟨b, hbc, hb⟩ := (inferInstance :
      MeasurableSpace.CountablyGenerated (CoinOutcome k)).isCountablyGenerated
    have h1 : #{S : Set (CoinOutcome k) | MeasurableSet S} ≤ 𝔠 := by
      have := MeasurableSpace.cardinal_measurableSet_le_continuum (s := b)
        ((Cardinal.mk_le_aleph0_iff.2 hbc.to_subtype).trans Cardinal.aleph0_le_continuum)
      rwa [← hb] at this
    exact (Cardinal.mk_le_mk_of_subset
      (s := {S : Set (CoinOutcome k) | MeasurableSet S ∧ coinLaw k S = 1})
      (fun S hS => hS.1)).trans h1
  obtain ⟨f, hf, hinj⟩ := exists_injective_choice hI
    (fun S : I => (fun ω : CoinOutcome k => ω.tape 0 i) '' S.1)
    (fun S => first_tapes_large i S.2.1 S.2.2)
  choose g hgS hgf using hf
  refine ⟨Set.range g, fun S hS h1 => ⟨g ⟨S, hS, h1⟩, hgS ⟨S, hS, h1⟩, ⟨_, rfl⟩⟩, ?_⟩
  rintro _ ⟨S, rfl⟩ _ ⟨S', rfl⟩ hp
  have : f S = f S' := by
    rw [← hgf, ← hgf]; funext b; exact hp 0 Nat.zero_lt_one i b
  rw [hinj this]

/-- **Foresight**: every decision rule `h`, however it reads FUTURE coins, agrees from round 1 on
with a `BeforeCoins` rule, on a set that every probability-1 event meets.  (`P` is any condition on
single decisions, for example "the activated set is nonempty".) -/
theorem foresight {k : ℕ} (i : Fin k) : ∃ B : Set (CoinOutcome k),
    (∀ S, MeasurableSet S → coinLaw k S = 1 → (S ∩ B).Nonempty) ∧
    ∀ {α : Type} (a : α) (P : α → Prop) (_ : P a) (h : CoinOutcome k → ℕ → α)
      (_ : ∀ ω t, P (h ω t)),
      ∃ f : CoinOutcome k → ℕ → α, BeforeCoins f ∧ (∀ ω t, P (f ω t)) ∧
        ∀ ω ∈ B, ∀ t, 1 ≤ t → f ω t = h ω t := by
  classical
  obtain ⟨B, hB, huniq⟩ := exists_foreseen i
  refine ⟨B, hB, fun {α} a P ha h hP => ?_⟩
  let f : CoinOutcome k → ℕ → α := fun ω t =>
    if hc : 1 ≤ t ∧ ∃ ω' ∈ B, Past t ω ω' then h hc.2.choose t else a
  refine ⟨f, ?_, ?_, ?_⟩
  · intro t ω ω' hp
    have he : (fun x => x ∈ B ∧ Past t ω x) = (fun x => x ∈ B ∧ Past t ω' x) := by
      funext x
      refine propext (and_congr_right fun _ => ⟨fun q r hr j b => ?_, fun q r hr j b => ?_⟩)
      · rw [← hp r hr j b]; exact q r hr j b
      · rw [hp r hr j b]; exact q r hr j b
    simp only [f, he]
  · intro ω t; dsimp only [f]; split_ifs
    · exact hP _ _
    · exact ha
  · intro ω hω t ht
    have hc : 1 ≤ t ∧ ∃ ω' ∈ B, Past t ω ω' := ⟨ht, ω, hω, fun _ _ _ _ => rfl⟩
    have hs := hc.2.choose_spec
    have : hc.2.choose = ω := (huniq ω hω _ hs.1 fun r hr j b =>
      hs.2 r (lt_of_lt_of_le hr ht) j b).symm
    simp only [f, dite_eq_left hc, this]

/-- **A `BeforeCoins` bettor against fresh fair coins** for which "from round 1 on the coin differs
from the bet at least once" is NOT an event of probability 1. -/
theorem lottery_not_probOne {k : ℕ} (i : Fin k) : ∃ f : CoinOutcome k → ℕ → Bool, BeforeCoins f ∧
    ¬ ProbOne (coinLaw k) (fun ω => ∃ t, 1 ≤ t ∧ ω (t, i, 0) ≠ f ω t) := by
  obtain ⟨B, hB, hf⟩ := foresight i
  obtain ⟨f, h1, -, h2⟩ := hf false (fun _ => True) trivial (fun ω t => ω (t, i, 0))
    (fun _ _ => trivial)
  refine ⟨f, h1, ?_⟩
  rintro ⟨S, hS, hm, hG⟩
  obtain ⟨ω, hωS, hωB⟩ := hB S hS hm
  obtain ⟨t, ht, hne⟩ := hG ω hωS
  exact hne (h2 ω hωB t ht).symm

/-! ## Programs that read one coin per round -/

/-- The first coins of the rounds before `t` agree. -/
def BitPast {k : ℕ} (t : ℕ) (ω ω' : CoinOutcome k) : Prop :=
  ∀ r < t, ∀ i : Fin k, ω (r, i, 0) = ω' (r, i, 0)

/-- A decision of round `t` that reads only the first coins of the earlier rounds. -/
def BitBefore {k : ℕ} {α : Type*} (f : CoinOutcome k → ℕ → α) : Prop :=
  ∀ t ω ω', BitPast t ω ω' → f ω t = f ω' t

/-- The program reads only the first coin of the tape. -/
def OneBit {d : Multiplicity} (A : CoinProgram d) : Prop :=
  ∀ v x y, x 0 = y 0 → A v x = A v y

/-- **Everything the adversary sees is a function of the bits used.**  For a program that reads one
coin per round, against an adversary that sees the choices: the configuration, schedule and frames
of round `t`, and the travel and crashes of the rounds before `t`, depend only on the first coins of
the rounds before `t`. -/
theorem run_bitPast {d : Multiplicity} {vis : Visibility} {mv : Movement} {A : CoinProgram d}
    (hA : OneBit A) {k : ℕ} {s : Config k} {adv : AdaptAdv k} (hv : SeesChoices vis mv A s adv)
    (t : ℕ) (ω ω' : CoinOutcome k) (h : BitPast t ω ω') :
    adaptRun vis mv A s adv ω t = adaptRun vis mv A s adv ω' t ∧
    adv.sched ω t = adv.sched ω' t ∧ adv.frames ω t = adv.frames ω' t ∧
    ∀ r < t, choice vis mv A s adv ω r = choice vis mv A s adv ω' r ∧
      adv.crashed ω r = adv.crashed ω' r := by
  induction t with
  | zero =>
    have := hv 0 ω ω' (fun r hr => absurd hr (Nat.not_lt_zero r))
    exact ⟨rfl, this.1, this.2.1, fun r hr => absurd hr (Nat.not_lt_zero r)⟩
  | succ t ih =>
    obtain ⟨hc, hs, hf, hr⟩ := ih fun r hr => h r (Nat.lt_succ_of_lt hr)
    have hb : ∀ i, (ω.tape t i) 0 = (ω'.tape t i) 0 := fun i => h t (Nat.lt_succ_self t) i
    have hch : choice vis mv A s adv ω t = choice vis mv A s adv ω' t := by
      funext i
      simp only [choice, AdaptAdv.planeAdv, hc, hf]
      exact hA _ _ _ (hb i)
    obtain ⟨htr, hcr⟩ := (hv t ω ω' fun r h' => (hr r h').1).2.2 hch
    have hr' : ∀ r < t + 1, choice vis mv A s adv ω r = choice vis mv A s adv ω' r ∧
        adv.crashed ω r = adv.crashed ω' r := by
      intro r h'
      rcases Nat.lt_succ_iff_lt_or_eq.1 h' with h' | rfl
      · exact hr r h'
      · exact ⟨hch, hcr⟩
    have hn := hv (t + 1) ω ω' fun r h' => (hr' r h').1
    refine ⟨?_, hn.1, hn.2.1, hr'⟩
    have hact : adv.active ω t = adv.active ω' t := by unfold AdaptAdv.active; rw [hs, hcr]
    have hpa : ∀ c, adv.planeAdv ω t c = adv.planeAdv ω' t c := by
      intro c; unfold AdaptAdv.planeAdv; rw [hf, htr]
    rw [adaptRun_succ, adaptRun_succ, hc, hact, hpa]
    funext i
    by_cases hi : i ∈ adv.active ω' t
    · rw [coinStep_active vis mv _ _ _ _ hi, coinStep_active vis mv _ _ _ _ hi, hA _ _ _ (hb i)]
    · rw [coinStep_inactive vis mv _ _ _ _ hi, coinStep_inactive vis mv _ _ _ _ hi]

/-- The first coins of the rounds before `t`. -/
def pastBits {k : ℕ} (t : ℕ) (ω : CoinOutcome k) : Fin t × Fin k → Bool :=
  fun q => ω (q.1, q.2, 0)

/-- The first coins of round `t`. -/
def nowBits {k : ℕ} (t : ℕ) (ω : CoinOutcome k) : Fin k → Bool := fun i => ω (t, i, 0)

theorem measurable_pastBits {k : ℕ} (t : ℕ) : Measurable (pastBits (k := k) t) := by
  unfold pastBits; fun_prop

theorem measurable_nowBits {k : ℕ} (t : ℕ) : Measurable (nowBits (k := k) t) := by
  unfold nowBits; fun_prop

/-- A decision that reads only the first coins of the earlier rounds factors through them. -/
theorem BitBefore.factor {k : ℕ} {α : Type*} {f : CoinOutcome k → ℕ → α} (hf : BitBefore f)
    (t : ℕ) : ∃ g : (Fin t × Fin k → Bool) → α, ∀ ω, f ω t = g (pastBits t ω) := by
  classical
  refine ⟨fun b => f (fun q => if h : q.1 < t then b (⟨q.1, h⟩, q.2.1) else false) t,
    fun ω => hf t _ _ fun r hr i => ?_⟩
  simp [hr, pastBits]

/-- The coins of round `t` are independent of the earlier ones. -/
theorem indep_past_now {k : ℕ} (t : ℕ) :
    IndepFun (pastBits (k := k) t) (nowBits t) (coinLaw k) := by
  classical
  have h : iIndepFun (fun (q : ℕ × Fin k × ℕ) (ω : CoinOutcome k) => ω q) (coinLaw k) :=
    iIndepFun_infinitePi (P := fun _ : ℕ × Fin k × ℕ => fairCoin) (X := fun _ b => b)
      (fun _ => measurable_id)
  let S : Finset (ℕ × Fin k × ℕ) := Finset.range t ×ˢ (Finset.univ ×ˢ {0})
  let T : Finset (ℕ × Fin k × ℕ) := {t} ×ˢ (Finset.univ ×ˢ {0})
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    rintro ⟨r, i, b⟩ h1 h2
    simp [S, T] at h1 h2
    omega
  have h2 := h.indepFun_finset S T hST (fun q => measurable_pi_apply q)
  have m1 : Measurable (fun (x : S → Bool) (q : Fin t × Fin k) =>
      x ⟨(q.1, q.2, 0), by simp [S]⟩) := by fun_prop
  have m2 : Measurable (fun (x : T → Bool) (i : Fin k) => x ⟨(t, i, 0), by simp [T]⟩) := by
    fun_prop
  exact h2.comp m1 m2

/-- Every pattern of the coins of a round has probability `2⁻ᵏ`. -/
theorem nowBits_law {k : ℕ} (t : ℕ) (v : Fin k → Bool) :
    (coinLaw k).map (nowBits t) {v} = (1 / 2 : ℝ≥0∞) ^ k := by
  classical
  have hinj : Function.Injective (fun i : Fin k => ((t, i, 0) : ℕ × Fin k × ℕ)) := by
    intro a b h; simpa using h
  rw [Measure.map_apply (measurable_nowBits t) (measurableSet_singleton v)]
  have : nowBits t ⁻¹' {v} = Set.pi ((Finset.univ.image fun i : Fin k =>
      ((t, i, 0) : ℕ × Fin k × ℕ) : Finset _) : Set (ℕ × Fin k × ℕ)) fun q => {v q.2.1} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi, Finset.coe_image,
      Finset.coe_univ, Set.image_univ, Set.mem_range, forall_exists_index]
    constructor
    · rintro h _ i rfl
      exact congrFun h i
    · intro h
      funext i
      exact h _ i rfl
  rw [this]
  refine (Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)).trans ?_
  simp [fairCoin_face, Finset.card_image_of_injective _ hinj]

open Classical in
/-- The weight of the betting argument: it is multiplied by `q⁻¹` in every round of `E` whose
coins miss the pattern `T`, and falls to `0` when they show it. -/
def betWeight {k : ℕ} (q : ℝ≥0∞) (E : CoinOutcome k → ℕ → Prop)
    (T : CoinOutcome k → ℕ → Fin k → Bool) (ω : CoinOutcome k) : ℕ → ℝ≥0∞
  | 0 => 1
  | t + 1 => betWeight q E T ω t * if E ω t then (if nowBits t ω = T ω t then 0 else q⁻¹) else 1

theorem betWeight_bitBefore {k : ℕ} (q : ℝ≥0∞) {E : CoinOutcome k → ℕ → Prop}
    {T : CoinOutcome k → ℕ → Fin k → Bool} (hE : BitBefore E) (hT : BitBefore T) :
    BitBefore (betWeight q E T) := by
  intro t
  induction t with
  | zero => intro _ _ _; rfl
  | succ t ih =>
    intro ω ω' h
    have h' : BitPast t ω ω' := fun r hr => h r (Nat.lt_succ_of_lt hr)
    have hn : nowBits t ω = nowBits t ω' := funext fun i => h t (Nat.lt_succ_self t) i
    have e : E ω t = E ω' t := hE t ω ω' h'
    simp only [betWeight, ih ω ω' h', hT t ω ω' h', hn]
    by_cases h1 : E ω' t
    · have h2 : E ω t := e ▸ h1
      simp [h1, h2]
    · have h2 : ¬ E ω t := e ▸ h1
      simp [h1, h2]

theorem measurable_of_bitBefore {k : ℕ} {f : CoinOutcome k → ℕ → ℝ≥0∞} (hf : BitBefore f)
    (t : ℕ) : Measurable fun ω => f ω t := by
  obtain ⟨g, hg⟩ := hf.factor t
  simp only [hg]
  exact (measurable_of_finite g).comp (measurable_pastBits t)

/-- The expected weight never grows. -/
theorem lintegral_betWeight_le {k : ℕ} {E : CoinOutcome k → ℕ → Prop}
    {T : CoinOutcome k → ℕ → Fin k → Bool} (hE : BitBefore E) (hT : BitBefore T) (t : ℕ) :
    ∫⁻ ω, betWeight (1 - (1 / 2 : ℝ≥0∞) ^ k) E T ω t ∂(coinLaw k) ≤ 1 := by
  classical
  set q : ℝ≥0∞ := 1 - (1 / 2 : ℝ≥0∞) ^ k with hq
  induction t with
  | zero => simp [betWeight]
  | succ t ih =>
    obtain ⟨z, hz⟩ := (betWeight_bitBefore q hE hT).factor t
    obtain ⟨e, he⟩ := hE.factor t
    obtain ⟨v, hv⟩ := hT.factor t
    have hzm : Measurable z := measurable_of_finite z
    let y : (Fin t × Fin k → Bool) × (Fin k → Bool) → ℝ≥0∞ := fun p =>
      z p.1 * if e p.1 then (if p.2 = v p.1 then 0 else q⁻¹) else 1
    have hy : Measurable y := measurable_of_finite y
    have hprob : IsProbabilityMeasure ((coinLaw k).map (nowBits t)) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_nowBits t).aemeasurable).2 inferInstance
    have hmap := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pastBits t).aemeasurable
      (measurable_nowBits t).aemeasurable).1 (indep_past_now (k := k) t)
    calc ∫⁻ ω, betWeight q E T ω (t + 1) ∂(coinLaw k)
        = ∫⁻ ω, y (pastBits t ω, nowBits t ω) ∂(coinLaw k) := by
          refine lintegral_congr fun ω => ?_
          simp only [betWeight, y, hz, he, hv]
      _ = ∫⁻ p, y p ∂((coinLaw k).map fun ω => (pastBits t ω, nowBits t ω)) :=
          (lintegral_map hy ((measurable_pastBits t).prodMk (measurable_nowBits t))).symm
      _ = ∫⁻ a, ∫⁻ b, y (a, b) ∂((coinLaw k).map (nowBits t)) ∂((coinLaw k).map (pastBits t)) := by
          rw [hmap, lintegral_prod _ hy.aemeasurable]
      _ ≤ ∫⁻ a, z a ∂((coinLaw k).map (pastBits t)) := by
          refine lintegral_mono fun a => ?_
          simp only [y]
          rw [lintegral_const_mul _ (measurable_of_finite _)]
          refine mul_le_of_le_one_right' ?_
          by_cases h : e a
          · simp only [h, ite_true]
            have : ∀ b : Fin k → Bool, (if b = v a then (0 : ℝ≥0∞) else q⁻¹) =
                Set.indicator {v a}ᶜ (fun _ => q⁻¹) b := by
              intro b; by_cases hb : b = v a <;> simp [hb]
            simp only [this]
            rw [lintegral_indicator_const (measurableSet_singleton _).compl,
              prob_compl_eq_one_sub (measurableSet_singleton _), nowBits_law, ← hq]
            exact ENNReal.inv_mul_le_one q
          · simp [h]
      _ = ∫⁻ ω, betWeight q E T ω t ∂(coinLaw k) := by
          rw [lintegral_map hzm (measurable_pastBits t)]
          simp only [hz]
      _ ≤ 1 := ih

/-- **Infinitely many rounds of `E` show the pattern.**  If the rounds of `E` and the pattern `T` of
the round are fixed before the coins of the round, then almost surely: if infinitely many rounds
are in `E`, infinitely many of them show the pattern. -/
theorem ae_frequently_match {k : ℕ} {E : CoinOutcome k → ℕ → Prop}
    {T : CoinOutcome k → ℕ → Fin k → Bool} (hE : BitBefore E) (hT : BitBefore T) :
    ∀ᵐ ω ∂(coinLaw k), (∃ᶠ t in atTop, E ω t) →
      ∃ᶠ t in atTop, E ω t ∧ nowBits t ω = T ω t := by
  classical
  set q : ℝ≥0∞ := 1 - (1 / 2 : ℝ≥0∞) ^ k with hq
  have hq1 : 1 < q⁻¹ := by
    rw [ENNReal.one_lt_inv, hq]
    exact ENNReal.sub_lt_self (by simp) one_ne_zero (by simp)
  let E' : ℕ → CoinOutcome k → ℕ → Prop := fun N ω t => N ≤ t ∧ E ω t
  have hE' : ∀ N, BitBefore (E' N) := fun N t ω ω' h => by simp only [E', hE t ω ω' h]
  have hfin : ∀ᵐ ω ∂(coinLaw k), ∀ N, liminf (fun t => betWeight q (E' N) T ω t) atTop < ⊤ := by
    rw [ae_all_iff]
    intro N
    have hm := fun t => measurable_of_bitBefore (betWeight_bitBefore q (hE' N) hT) t
    refine ae_lt_top (Measurable.liminf hm) (ne_top_of_le_ne_top ENNReal.one_ne_top ?_)
    refine (lintegral_liminf_le hm).trans ?_
    refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
    obtain ⟨t, ht⟩ := hb.exists
    exact ht.trans (lintegral_betWeight_le (hE' N) hT t)
  filter_upwards [hfin] with ω hω hio
  by_contra hno
  rw [not_frequently, eventually_atTop] at hno
  obtain ⟨N, hN⟩ := hno
  have hstep : ∀ t, betWeight q (E' N) T ω (t + 1) =
      betWeight q (E' N) T ω t * if E' N ω t then q⁻¹ else 1 := by
    intro t
    by_cases h : E' N ω t
    · have : nowBits t ω ≠ T ω t := fun h' => hN t h.1 ⟨h.2, h'⟩
      simp [betWeight, h, this]
    · simp [betWeight, h]
  have hmono : Monotone (betWeight q (E' N) T ω) := by
    refine monotone_nat_of_le_succ fun t => ?_
    rw [hstep]
    refine le_mul_of_one_le_right' ?_
    split_ifs
    · exact hq1.le
    · exact le_rfl
  have hbig : ∀ j : ℕ, ∃ t, q⁻¹ ^ j ≤ betWeight q (E' N) T ω t := by
    intro j
    induction j with
    | zero => exact ⟨0, by simp [betWeight]⟩
    | succ j ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨t', h1, h2⟩ := (frequently_atTop.1 hio) (max t N)
      refine ⟨t' + 1, ?_⟩
      have h3 : E' N ω t' := ⟨(le_max_right _ _).trans h1, h2⟩
      rw [hstep, ite_eq_left h3, pow_succ]
      exact mul_le_mul_left (ht.trans (hmono ((le_max_left _ _).trans h1))) _
  have htop : Tendsto (betWeight q (E' N) T ω) atTop (nhds ⊤) := by
    have h1 := ENNReal.tendsto_pow_atTop_nhds_top_iff.2 hq1
    rw [ENNReal.tendsto_nhds_top_iff_nat] at h1 ⊢
    intro x
    obtain ⟨j, hj⟩ := (h1 x).exists
    obtain ⟨t, ht⟩ := hbig j
    filter_upwards [eventually_ge_atTop t] with u hu
    exact hj.trans_le (ht.trans (hmono hu))
  have := hω N
  rw [htop.liminf_eq] at this
  exact lt_irrefl _ this

open Classical in
/-- The number of successive rounds of `W`, since the last round of `W` that missed the pattern `T`
and counted from round `N`, that showed it. -/
def streak {k : ℕ} (W : CoinOutcome k → ℕ → Prop) (T : CoinOutcome k → ℕ → Fin k → Bool)
    (N : ℕ) (ω : CoinOutcome k) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if t < N then 0 else
      if W ω t then (if nowBits t ω = T ω t then streak W T N ω t + 1 else 0)
      else streak W T N ω t

theorem streak_bitBefore {k : ℕ} {W : CoinOutcome k → ℕ → Prop}
    {T : CoinOutcome k → ℕ → Fin k → Bool} (hW : BitBefore W) (hT : BitBefore T) (N : ℕ) :
    BitBefore (streak W T N) := by
  intro t
  induction t with
  | zero => intro _ _ _; rfl
  | succ t ih =>
    intro ω ω' h
    have h' : BitPast t ω ω' := fun r hr => h r (Nat.lt_succ_of_lt hr)
    have hn : nowBits t ω = nowBits t ω' := funext fun i => h t (Nat.lt_succ_self t) i
    have e : W ω t = W ω' t := hW t ω ω' h'
    simp only [streak, ih ω ω' h', hT t ω ω' h', hn]
    by_cases h1 : W ω' t
    · have h2 : W ω t := e ▸ h1
      simp [h1, h2]
    · have h2 : ¬ W ω t := e ▸ h1
      simp [h1, h2]

/-- **Arbitrarily long streaks.**  Almost surely, if infinitely many rounds are in `W`, then after
every round `N` there is a streak of any length `m` of successive rounds of `W` that show the
pattern. -/
theorem ae_streak {k : ℕ} {W : CoinOutcome k → ℕ → Prop}
    {T : CoinOutcome k → ℕ → Fin k → Bool} (hW : BitBefore W) (hT : BitBefore T) :
    ∀ᵐ ω ∂(coinLaw k), (∃ᶠ t in atTop, W ω t) →
      ∀ N m, ∃ᶠ t in atTop, W ω t ∧ m ≤ streak W T N ω t := by
  have hall : ∀ᵐ ω ∂(coinLaw k), ∀ N m, (∃ᶠ t in atTop, W ω t ∧ m ≤ streak W T N ω t) →
      ∃ᶠ t in atTop, (W ω t ∧ m ≤ streak W T N ω t) ∧ nowBits t ω = T ω t := by
    rw [ae_all_iff]; intro N
    rw [ae_all_iff]; intro m
    refine ae_frequently_match (E := fun ω t => W ω t ∧ m ≤ streak W T N ω t) ?_ hT
    intro t ω ω' h
    simp only [hW t ω ω' h, streak_bitBefore hW hT N t ω ω' h]
  filter_upwards [hall] with ω hω hio N m
  induction m with
  | zero => simpa using hio
  | succ m ih =>
    have h := hω N m ih
    rw [frequently_atTop] at h ⊢
    intro a
    obtain ⟨t, ht, ⟨hWt, hs⟩, hb⟩ := h (max a N)
    have hs1 : m + 1 ≤ streak W T N ω (t + 1) := by
      have : ¬ t < N := not_lt.2 ((le_max_right _ _).trans ht)
      simp [streak, this, hWt, hb, hs]
    -- the next round of `W`
    classical
    have hex : ∃ u, t + 1 ≤ u ∧ W ω u := (frequently_atTop.1 hio) (t + 1)
    obtain ⟨hu1, hu2⟩ := Nat.find_spec hex
    have hkeep : ∀ u, t + 1 ≤ u → u ≤ Nat.find hex → m + 1 ≤ streak W T N ω u := by
      intro u h1
      induction u, h1 using Nat.le_induction with
      | base => intro _; exact hs1
      | succ u h1 ih' =>
        intro h2
        have h3 : ¬ W ω u := fun h' => Nat.find_min hex (Nat.lt_of_succ_le h2) ⟨h1, h'⟩
        have h4 : ¬ u < N := by
          have := (le_max_right a N).trans ht; omega
        simp only [streak, ite_eq_right h4, ite_eq_right h3]
        exact ih' (by omega)
    exact ⟨Nat.find hex, by have := (le_max_left a N).trans ht; omega, hu2, hkeep _ hu1 le_rfl⟩

/-- An event that holds almost surely holds with probability 1 in the sense of `ProbOne`. -/
theorem ProbOne.of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {G : Ω → Prop} (h : ∀ᵐ ω ∂μ, G ω) : ProbOne μ G := by
  obtain ⟨T, hT, hTm, hT0⟩ := exists_measurable_superset_of_null (ae_iff.1 h)
  refine ⟨Tᶜ, hTm.compl, (prob_compl_eq_one_iff hTm).2 hT0, fun ω hω => ?_⟩
  by_contra hG
  exact hω (hT hG)

end

end MobilityMatters.Assemble.Plane.CoinRuns

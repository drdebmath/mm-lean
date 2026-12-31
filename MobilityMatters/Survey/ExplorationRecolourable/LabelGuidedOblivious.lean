module

public import MobilityMatters.Survey.ExplorationRecolourable.LabelGuided
public import MobilityMatters.Formalization.Claims.ExplorationRecolourable.LabelGuidedOblivious

@[expose] public section

/-!
# Exploration guided by the labels of a designer, oblivious robot (`exploration-recolourable/label-guided-oblivious`)

HAND-WRITTEN model and proofs (hub task #6815).  One robot with one state walks for ever on a connected
port-numbered graph.  A designer who knows the graph has coloured the nodes.  The robot reads the
colour of its node, the degree and the entry port (at the start: the colour and the degree), and never
changes a colour ([Cohen2008Label] Section 4, p. 123).

**Model** (`model_label_guided_oblivious`).  An instance is a `PortWorld`: a finite connected simple
graph, port numbers that are independent at the two ends of an edge, and a start node.  An algorithm
is a `LabelScheme` (#6797) whose robot has one state.  Goal: every node is visited infinitely often
(`termination = perpetual`).  Colours: the size of the palette, a true maximum over all degrees.
Memory: `⌈log₂⌉` of the number of states.  Time: the cover time.  Team: one robot.

| Source | Lean name | Status |
|---|---|---|
| [Cohen2008Label] Theorem 4.5, p. 127: for every `d > 4` and every one-state robot with at most `⌊log d⌋ - 2` colours, a simple graph of maximum degree `d` that it does not explore, whatever the colouring | `cohen_theorem_4_5` | PROVED |
| the same at the model, uniform over the graphs of each degree `d > 4` | `oblivious_colour_lower_bound`, `Cohen2008Label_thm45_at_model` | PROVED |
| [Cohen2008Label] Lemma 4.1, pp. 124-126 (pairs of ports at the centre) | `LabelGuidedOblivious.exists_pairing` | PROVED (in the form used for Theorem 4.5) |
| [Cohen2008Label] Lemmas 4.3 and 4.4, p. 127 (the ports `p` and `q`) | `LabelGuidedOblivious.exists_arm_ports` | PROVED (in the form used for Theorem 4.5; one pigeonhole instead of the induction) |
| row `obligation_lb_Cohen2008Label_label_guided_oblivious_0` (uniform since 29 Dec 2026) | `lb_Cohen2008Label_label_guided_oblivious_0_at_model` | PROVED |
| its earlier shape per instance | `lb_Cohen2008Label_label_guided_oblivious_0_false` | NEGATION PROVED (that shape only; the statement of the source is Theorem 4.5) |
| the earlier row `obligation_optimal_memory_label_guided_oblivious` (withdrawn 29 Dec 2026) | `optimal_memory_label_guided_oblivious_false` | NEGATION PROVED (see below) |
| [Cohen2008Label] Theorem 4.2, p. 126: `d/2 - 1` colours, graphs with self-loops | none | NOT FORMALISED (the graphs of the family are simple) |
| open question: how many colours are enough at maximum degree `d` | none | NOT STATED (open) |

**The statement of Theorem 4.5.**  The source chooses the graph after the robot and before the
colouring; so does `cohen_theorem_4_5`.  It is stronger than the source in three points: it counts
only the colours of the nodes of degree `d`; the robot may also stay at a node; and the colouring may
depend on the start.  The missed node is never visited, so the robot also fails to explore once.  For
`d = 5, 6, 7` the bound is `0` colours, and no robot has so few; the first real case is `d = 8` with
one colour.

**The proof** follows pp. 123-128.  The centre has an arm behind each port.  An involution `τ` on its
ports joins some arms in pairs (the loops of Theorem 4.2); the other arms are leaves.  A joined arm has
port `p` to the centre, port `q` to its partner, and leaves behind its other ports.  Either the colour
of some joined arm never lets the robot reach one of its leaves, or every pair of arms brings the robot
back to the centre as a loop would, and then the colour of the centre misses an arm.  In place of the
tour of the robot the proof uses a set of pairs (node, entry port) that is closed under the steps
(`LabelGuidedOblivious.run_closed`).

**Why the memory row is false.**  The row asks for one algorithm that explores the graphs of all
degrees.  The palette of an algorithm of this model is a fixed finite number `C`, and degree
`2 ^ (C + 3)` defeats it (`no_universal_oblivious`).  The negation comes from this fixed palette, not
from the memory, which is zero bits for every algorithm of the model (`oblivious_bits_eq_zero`).  Palettes that
grow with the degree are NOT FORMALISED; the source gives no algorithm for them either.

**Sanity.**  Admitted instance `LabelGuidedOblivious.star8`; solver `LabelGuidedOblivious.rotScheme`,
which leaves by the port after the entry port (`rot_solves_star8`); failing algorithm
`LabelGuidedOblivious.obliviousIdle` (`obliviousIdle_fails`).
-/

namespace MobilityMatters.Survey.ExplorationRecolourable

open MobilityMatters.Formalization

/-! ## The model -/

/-- **The algorithms**: a robot with one state and a bounded palette that never recolours, and the
designer's labelling, which may use the graph and the ports but not the start. -/
def ObliviousScheme := {s : LabelScheme // s.robot.1.Oblivious}

/-- **The model of `exploration-recolourable/label-guided-oblivious`.**  The goal is perpetual
exploration; the colours are the true maximum of the palette over all degrees; the memory is computed
from the number of states of the robot; the time is the cover time where there is one. -/
noncomputable def model_label_guided_oblivious : Model where
  assumptions := [("colouring", "designer"), ("direction", "undirected"), ("dynamics", "static"), ("memory", "oblivious"), ("ports", "inport"), ("recolouring", "fixed"), ("termination", "perpetual"), ("view", "own")]
  World := PortWorld
  Algo := ObliviousScheme
  goal s w := s.1.robot.1.Perpetual w (s.1.label w)
  Solves s w := s.1.robot.1.Perpetual w (s.1.label w)
  team _ := 1
  size w := w.n
  edges w := w.m
  degree w := w.G.maxDegree
  agents _ := 1
  colours s := s.1.robot.1.palette
  bits s _ := Nat.clog 2 s.1.robot.1.mem
  time s w := s.1.robot.1.coverTime w (s.1.label w)
  timeBounded s w := ∃ T, s.1.robot.1.CoveredBy w (s.1.label w) T
  diameter w := w.D

theorem model_label_guided_oblivious_assumptions : model_label_guided_oblivious.assumptions = Claims.exploration_recolourable.assumptions_label_guided_oblivious := rfl

namespace LabelGuidedOblivious

/-! ## Theorem 4.5, step 1: the ports `p` and `q` of an arm

`g : Fin d → Option (Fin d)` is the exit rule of one colour at a node of degree `d`: entry port to exit
port, `none` for a robot that stays. -/

/-- a rule that uses every exit port is a permutation of the ports -/
theorem rule_perm {d : ℕ} (g : Fin d → Option (Fin d)) (h : ∀ x, ∃ y, g y = some x) :
    ∃ σ : Equiv.Perm (Fin d), ∀ y, g y = some (σ y) := by
  choose r hr using h
  have hi : Function.Injective r := fun x y e =>
    Option.some.inj ((hr x).symm.trans ((congrArg g e).trans (hr y)))
  let ρ := Equiv.ofBijective r (Finite.injective_iff_bijective.1 hi)
  refine ⟨ρ.symm, fun y => ?_⟩
  have h1 := hr (ρ.symm y)
  rwa [show r (ρ.symm y) = y from ρ.apply_symm_apply y] at h1

/-- **A bad colour of an arm**: a robot that enters by `p` or `q` never takes some third port `x`. -/
def BadArm {d : ℕ} (g : Fin d → Option (Fin d)) (p q : Fin d) : Prop :=
  ∃ x, x ≠ p ∧ x ≠ q ∧ ∃ R : Set (Fin d), p ∈ R ∧ q ∈ R ∧
    ∀ y ∈ R, ∀ z, g y = some z → z ≠ x ∧ (z ≠ p → z ≠ q → z ∈ R)

/-- **The way through an arm**: after the entry `e` the robot leaves the arm by `q` and not by `p`
(the other ports lead to leaves, from which it comes back by the same port). -/
def Tour {d : ℕ} (g : Fin d → Option (Fin d)) (p q e : Fin d) : Prop :=
  ∃ A : Set (Fin d), e ∈ A ∧ ∀ y ∈ A, ∀ z, g y = some z → z ≠ p ∧ (z ≠ q → z ∈ A)

theorem Tour.step {d : ℕ} {g : Fin d → Option (Fin d)} {p q e z : Fin d} (h : Tour g p q e)
    (hz : g e = some z) : z ≠ p ∧ (z ≠ q → Tour g p q z) := by
  obtain ⟨A, he, hA⟩ := h
  exact ⟨(hA e he z hz).1, fun h => ⟨A, (hA e he z hz).2 h, hA⟩⟩

/-- two ports on one cycle: the robot that enters by `p` leaves by `q` -/
theorem tour_of_sameCycle {d : ℕ} {g : Fin d → Option (Fin d)} {σ : Equiv.Perm (Fin d)}
    (hg : ∀ y, g y = some (σ y)) {p q : Fin d} (hne : p ≠ q) (h : σ.SameCycle p q) :
    Tour g p q p := by
  classical
  have hex : ∃ n, (σ ^ n) p = q := by
    obtain ⟨n, _, hn⟩ := h.exists_pow_eq'
    exact ⟨n, hn⟩
  have hn := Nat.find_spec hex
  have hmin : ∀ m, (σ ^ m) p = q → Nat.find hex ≤ m := fun m => Nat.find_min' hex
  generalize Nat.find hex = n at hn hmin
  have hn0 : n ≠ 0 := fun h0 => hne (by rw [h0] at hn; exact hn)
  refine ⟨{y | ∃ j < n, y = (σ ^ j) p}, ⟨0, by omega, rfl⟩, ?_⟩
  rintro _ ⟨j, hj, rfl⟩ z hz
  rw [hg] at hz
  have hz' : z = (σ ^ (j + 1)) p := by
    rw [pow_succ', Equiv.Perm.mul_apply]; exact (Option.some.inj hz).symm
  refine ⟨fun h => ?_, fun h => ⟨j + 1, ?_, hz'⟩⟩
  · have h1 : (σ ^ (n - (j + 1))) p = q := by
      have h2 : (σ ^ (n - (j + 1))) ((σ ^ (j + 1)) p) = q := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hj, hn]
      rwa [← hz', h] at h2
    have := hmin _ h1
    omega
  · rcases Nat.lt_or_ge (j + 1) n with h3 | h3
    · exact h3
    · exact (h (by rw [hz', show j + 1 = n by omega, hn])).elim

/-- one colour: one excluded port and a two-valued test decide whether `p` and `q` are suitable -/
theorem arm_colour {d : ℕ} (x₀ : Fin d) (g : Fin d → Option (Fin d)) :
    ∃ (m : Fin d) (h : Fin d → Bool), ∀ p q, p ≠ q → p ≠ m → q ≠ m → h p = h q →
      BadArm g p q ∨ (Tour g p q p ∧ Tour g q p q) := by
  classical
  by_cases hs : ∀ x, ∃ y, g y = some x
  · obtain ⟨σ, hσ⟩ := rule_perm g hs
    have key : ∀ p q, p ≠ q → p ≠ x₀ → q ≠ x₀ →
        decide (σ.SameCycle x₀ p) = decide (σ.SameCycle x₀ q) →
        BadArm g p q ∨ (Tour g p q p ∧ Tour g q p q) := by
      intro p q hne hp hq h
      by_cases h1 : σ.SameCycle x₀ p
      · have h2 : σ.SameCycle x₀ q := by simpa [h1] using h
        exact Or.inr ⟨tour_of_sameCycle hσ hne (h1.symm.trans h2),
          tour_of_sameCycle hσ hne.symm (h2.symm.trans h1)⟩
      · have h2 : ¬ σ.SameCycle x₀ q := by simpa [h1] using h
        refine Or.inl ⟨x₀, hp.symm, hq.symm, {y | ¬ σ.SameCycle x₀ y}, h1, h2, ?_⟩
        intro y hy z hz
        rw [hσ] at hz
        have hz' : ¬ σ.SameCycle x₀ z := by
          rw [← Option.some.inj hz, Equiv.Perm.sameCycle_apply_right]; exact hy
        exact ⟨fun h => hz' (h ▸ Equiv.Perm.SameCycle.refl σ _), fun _ _ => hz'⟩
    exact ⟨x₀, _, key⟩
  · obtain ⟨m, hm⟩ := not_forall.1 hs
    exact ⟨m, fun _ => true, fun p q _ hp hq _ => Or.inl ⟨m, hp.symm, hq.symm, Set.univ, trivial,
      trivial, fun y _ z hz => ⟨fun h => hm ⟨y, h ▸ hz⟩, fun _ _ => trivial⟩⟩⟩

/-- **Lemmas 4.3 and 4.4** ([Cohen2008Label] p. 127), by one pigeonhole: two ports `p ≠ q` such that
every colour is bad for an arm or lets the robot pass through the arm in both directions. -/
theorem exists_arm_ports {d C : ℕ} (hd : 2 ^ (C + 2) ≤ d) (f : Fin C → Fin d → Option (Fin d)) :
    ∃ p q, p ≠ q ∧ ∀ s, BadArm (f s) p q ∨ (Tour (f s) p q p ∧ Tour (f s) q p q) := by
  classical
  have hC : C < 2 ^ C := Nat.lt_two_pow_self
  have hp : 2 ^ (C + 2) = 4 * 2 ^ C := by ring
  choose m h H using fun s => arm_colour (⟨0, by omega⟩ : Fin d) (f s)
  let S : Finset (Fin d) := Finset.univ \ Finset.univ.image m
  have hS : d - C ≤ S.card := by
    have h1 := Finset.le_card_sdiff (Finset.univ.image m) (Finset.univ : Finset (Fin d))
    have h2 : (Finset.univ.image m).card ≤ C := Finset.card_image_le.trans (by simp)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    change d - C ≤ (Finset.univ \ Finset.univ.image m).card
    omega
  have hcard : (Finset.univ : Finset (Fin C → Bool)).card < S.card := by
    have h1 : (Finset.univ : Finset (Fin C → Bool)).card = 2 ^ C := by simp
    omega
  obtain ⟨p, hpS, q, hqS, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (f := fun x s => h s x) hcard (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  have hm : ∀ x ∈ S, ∀ s, x ≠ m s := fun x hx s hxs =>
    (Finset.mem_sdiff.1 hx).2 (Finset.mem_image.2 ⟨s, Finset.mem_univ _, hxs.symm⟩)
  exact ⟨p, q, hne, fun s => H s p q hne (hm p hpS s) (hm q hqS s) (congrFun heq s)⟩

/-! ## Theorem 4.5, step 2: the pairs of arms at the centre -/

/-- **The step of Lemma 4.1** ([Cohen2008Label] pp. 124-126): for one more permutation `σ` at most two
ports outside `X` are joined, and the robot that enters by `p₀` stays inside the enlarged set. -/
theorem join_step {d : ℕ} (σ τ : Equiv.Perm (Fin d)) (X : Finset (Fin d)) (p₀ : Fin d)
    (hτ : ∀ x, τ (τ x) = x) (hfix : ∀ x, x ∉ X → τ x = x) :
    ∃ (τ' : Equiv.Perm (Fin d)) (X' : Finset (Fin d)), X ⊆ X' ∧ X'.card ≤ X.card + 2 ∧
      (∀ x, τ' (τ' x) = x) ∧ (∀ x ∈ X, τ' x = τ x) ∧ (∀ x, x ∉ X' → τ' x = x) ∧
      ∃ Z : Set (Fin d), p₀ ∈ Z ∧ (∀ x ∈ Z, x ∈ X') ∧ ∀ x ∈ Z, τ' (σ x) ∈ Z := by
  classical
  let φ : Equiv.Perm (Fin d) := τ * σ
  have hφ : ∀ x, φ x = τ (σ x) := fun _ => rfl
  have hord : 0 < orderOf φ := orderOf_pos φ
  by_cases h : ∃ m, ∃ u, u ∉ X ∧ (φ ^ m) u = p₀
  · obtain ⟨q, hq, hqm⟩ := Nat.find_spec h
    have hmin : ∀ k, (∃ u, u ∉ X ∧ (φ ^ k) u = p₀) → Nat.find h ≤ k := fun k => Nat.find_min' h
    generalize Nat.find h = m at hqm hmin
    have hin : ∀ j, 0 < j → j ≤ m → (φ ^ j) q ∈ X := by
      intro j hj hjm
      by_contra hx
      have := hmin (m - j) ⟨_, hx, by
        rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hjm, hqm]⟩
      omega
    have h2 : ∃ n, 0 < n ∧ (φ ^ n) q ∉ X := ⟨orderOf φ, hord, by rw [pow_orderOf_eq_one]; exact hq⟩
    obtain ⟨hn0, hnX⟩ := Nat.find_spec h2
    have hnmin : ∀ k, 0 < k → k < Nat.find h2 → (φ ^ k) q ∈ X := fun k hk hk2 => by
      by_contra hx; exact Nat.find_min h2 hk2 ⟨hk, hx⟩
    generalize Nat.find h2 = n at hn0 hnX hnmin
    have hmn : m < n := by
      by_contra hc; exact hnX (hin n hn0 (by omega))
    obtain ⟨p, hp⟩ : ∃ p, p = (φ ^ n) q := ⟨_, rfl⟩
    rw [← hp] at hnX
    have hpp := hfix p hnX
    have hqq := hfix q hq
    have hout : ∀ x, x ≠ p → x ≠ q → (τ * Equiv.swap p q) x = τ x := fun x h1 h2 => by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hP : (τ * Equiv.swap p q) p = q := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hqq]
    have hQ : (τ * Equiv.swap p q) q = p := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, hpp]
    have hX : ∀ x ∈ X, (τ * Equiv.swap p q) x = τ x := fun x hx =>
      hout x (fun h => hnX (h ▸ hx)) (fun h => hq (h ▸ hx))
    refine ⟨τ * Equiv.swap p q, insert p (insert q X),
      fun x hx => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx), ?_, ?_, hX, ?_,
      {x | ∃ j < n, x = (φ ^ j) q}, ⟨m, hmn, hqm.symm⟩, ?_, ?_⟩
    · have h1 := Finset.card_insert_le p (insert q X)
      have h3 := Finset.card_insert_le q X
      omega
    · intro x
      by_cases h1 : x = p
      · rw [h1, hP, hQ]
      by_cases h3 : x = q
      · rw [h3, hQ, hP]
      rw [hout x h1 h3, hout, hτ]
      · intro h; apply h1; rw [← hτ x, h, hpp]
      · intro h; apply h3; rw [← hτ x, h, hqq]
    · intro x hx
      have h1 : x ≠ p := fun h => hx (h ▸ Finset.mem_insert_self _ _)
      have h3 : x ≠ q := fun h => hx (h ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      rw [hout x h1 h3]
      exact hfix x fun h => hx (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    · rintro x ⟨j, hj, rfl⟩
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (hnmin j hj0 hj))
    · rintro x ⟨j, hj, rfl⟩
      have hz : τ (σ ((φ ^ j) q)) = (φ ^ (j + 1)) q := by
        rw [pow_succ', Equiv.Perm.mul_apply]; rfl
      generalize σ ((φ ^ j) q) = z at hz
      rcases Nat.lt_or_ge (j + 1) n with h3 | h3
      · have hzX : z ∈ X := by
          by_contra hc
          have h4 := hnmin (j + 1) (by omega) h3
          rw [← hz, hfix z hc] at h4
          exact hc h4
        exact ⟨j + 1, h3, by rw [hX z hzX, hz]⟩
      · have hzp : z = p := by
          rw [← hτ z, hz, show j + 1 = n by omega, ← hp, hpp]
        exact ⟨0, hn0, by rw [hzp, hP]; rfl⟩
  · refine ⟨τ, X, fun _ h => h, by omega, hτ, fun _ _ => rfl, hfix, {x | ∃ m, (φ ^ m) x = p₀},
      ⟨0, rfl⟩, ?_, ?_⟩
    · rintro x ⟨m, hm⟩
      by_contra hx
      exact h ⟨m, x, hx, hm⟩
    · rintro x ⟨m, hm⟩
      refine ⟨m + (orderOf φ - 1), ?_⟩
      have h1 : (φ ^ (m + (orderOf φ - 1))) (φ x) = (φ ^ (m + orderOf φ)) x := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ]
        congr 2
        omega
      rw [← hφ, h1, pow_add, pow_orderOf_eq_one, mul_one, hm]

/-- **Lemma 4.1** ([Cohen2008Label] p. 124): an involution `τ` on the ports of the centre (it joins the
arms `i` and `τ i`; `τ i = i` for a leaf) and a start leaf `p₀`, such that for every colour of the
centre some leaf `y ≠ p₀` is never visited. -/
theorem exists_pairing {d C : ℕ} (hd : 2 ^ (C + 2) ≤ d) (f : Fin C → Fin d → Option (Fin d)) :
    ∃ (τ : Equiv.Perm (Fin d)) (p₀ : Fin d), (∀ x, τ (τ x) = x) ∧ τ p₀ = p₀ ∧
      ∀ s, ∃ y, y ≠ p₀ ∧ τ y = y ∧ ∃ Z : Set (Fin d), p₀ ∈ Z ∧
        ∀ x ∈ Z, ∀ z, f s x = some z → z ≠ y ∧ τ z ∈ Z := by
  classical
  have hC : C < 2 ^ C := Nat.lt_two_pow_self
  have hpow : 2 ^ (C + 2) = 4 * 2 ^ C := by ring
  have hm : ∀ s, ∃ m : Fin d, (∀ y, f s y ≠ some m) ∨
      ∃ σ : Equiv.Perm (Fin d), ∀ y, f s y = some (σ y) := by
    intro s
    by_cases hs : ∀ x, ∃ y, f s y = some x
    · exact ⟨⟨0, by omega⟩, Or.inr (rule_perm _ hs)⟩
    · obtain ⟨m, hm⟩ := not_forall.1 hs
      exact ⟨m, Or.inl fun y hy => hm ⟨y, hy⟩⟩
  choose m hm using hm
  have hcm : (Finset.univ.image m).card ≤ C := Finset.card_image_le.trans (by simp)
  have hfree : ∀ X : Finset (Fin d), X.card < d → ∃ x, x ∉ X := by
    intro X hX
    by_contra hc
    have hc' : ∀ x, x ∈ X := fun x => by_contra fun h => hc ⟨x, h⟩
    rw [Finset.eq_univ_iff_forall.2 hc', Finset.card_univ, Fintype.card_fin] at hX
    omega
  obtain ⟨p₀, hp₀⟩ := hfree (Finset.univ.image m) (by omega)
  have key : ∀ T : Finset (Fin C), ∃ (τ : Equiv.Perm (Fin d)) (X : Finset (Fin d)),
      (∀ x, τ (τ x) = x) ∧ insert p₀ (Finset.univ.image m) ⊆ X ∧
      (∀ x ∈ insert p₀ (Finset.univ.image m), τ x = x) ∧ (∀ x, x ∉ X → τ x = x) ∧
      X.card ≤ C + 1 + 2 * T.card ∧
      ∀ s ∈ T, ∀ σ : Equiv.Perm (Fin d), (∀ y, f s y = some (σ y)) →
        ∃ Z : Set (Fin d), p₀ ∈ Z ∧ (∀ x ∈ Z, x ∈ X) ∧ ∀ x ∈ Z, τ (σ x) ∈ Z := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      refine ⟨1, insert p₀ (Finset.univ.image m), fun _ => rfl, fun _ h => h, fun _ _ => rfl,
        fun _ _ => rfl, ?_, fun s hs => (Finset.notMem_empty s hs).elim⟩
      have := Finset.card_insert_le p₀ (Finset.univ.image m)
      omega
    | insert s T hs ih =>
      obtain ⟨τ, X, h1, h2, h3, h4, h5, h6⟩ := ih
      have hcT : (insert s T).card = T.card + 1 := Finset.card_insert_of_notMem hs
      by_cases hσ : ∃ σ : Equiv.Perm (Fin d), ∀ y, f s y = some (σ y)
      · obtain ⟨σ, hσ⟩ := hσ
        obtain ⟨τ', X', g1, g2, g3, g4, g5, Z, g6, g7, g8⟩ :=
          join_step σ τ X p₀ h1 h4
        refine ⟨τ', X', g3, h2.trans g1, fun x hx => (g4 x (h2 hx)).trans (h3 x hx), g5, by omega, ?_⟩
        intro s' hs' σ' hσ'
        rcases Finset.mem_insert.1 hs' with rfl | hs'
        · have : σ' = σ := Equiv.ext fun y => Option.some.inj ((hσ' y).symm.trans (hσ y))
          subst this
          exact ⟨Z, g6, g7, g8⟩
        · obtain ⟨Z', k1, k2, k3⟩ := h6 s' hs' σ' hσ'
          refine ⟨Z', k1, fun x hx => g1 (k2 x hx), fun x hx => ?_⟩
          have hzX : σ' x ∈ X := by
            by_contra hc
            have := k2 _ (k3 x hx)
            rw [h4 _ hc] at this
            exact hc this
          rw [g4 _ hzX]
          exact k3 x hx
      · refine ⟨τ, X, h1, h2, h3, h4, by omega, fun s' hs' σ' hσ' => ?_⟩
        rcases Finset.mem_insert.1 hs' with rfl | hs'
        · exact (hσ ⟨σ', hσ'⟩).elim
        · exact h6 s' hs' σ' hσ'
  obtain ⟨τ, X, h1, h2, h3, h4, h5, h6⟩ := key Finset.univ
  rw [Finset.card_univ, Fintype.card_fin] at h5
  obtain ⟨y, hy⟩ := hfree X (by omega)
  refine ⟨τ, p₀, h1, h3 _ (Finset.mem_insert_self _ _), fun s => ?_⟩
  rcases hm s with hs | ⟨σ, hσ⟩
  · have hmem : m s ∈ Finset.univ.image m := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    exact ⟨m s, fun h => hp₀ (h ▸ hmem), h3 _ (Finset.mem_insert_of_mem hmem), Set.univ, trivial,
      fun x _ z hz => ⟨fun h => hs x (h ▸ hz), trivial⟩⟩
  · obtain ⟨Z, k1, k2, k3⟩ := h6 s (Finset.mem_univ _) σ hσ
    refine ⟨y, fun h => hy (h ▸ h2 (Finset.mem_insert_self _ _)), h4 y hy, Z, k1, fun x hx z hz => ?_⟩
    have hz' : σ x = z := Option.some.inj ((hσ x).symm.trans hz)
    have h7 := k3 x hx
    rw [hz'] at h7
    refine ⟨fun h => ?_, h7⟩
    subst h
    have := k2 _ h7
    rw [h4 _ hy] at this
    exact hy this

/-! ## Theorem 4.5, step 3: a port-numbered graph from a table, and closed sets of configurations -/

/-- **A port-numbered graph from a table**: `nb v i` is the node behind port `i` of `v`, and `bk v i` the
port at the other end. -/
theorem exists_world {V : Type} [Fintype V] [DecidableEq V] (ok : V → Prop) (deg : V → ℕ)
    (nb : V → ℕ → V) (bk : V → ℕ → ℕ) (s : V) (hs : ok s)
    (h1 : ∀ v, ok v → ∀ i < deg v, ok (nb v i) ∧ nb v i ≠ v ∧ bk v i < deg (nb v i) ∧
      nb (nb v i) (bk v i) = v)
    (h2 : ∀ v, ok v → ∀ i < deg v, ∀ j < deg v, nb v i = nb v j → i = j)
    (h3 : ∀ v, ok v → Relation.ReflTransGen (fun u v => ok u ∧ ∃ i < deg u, nb u i = v) s v) :
    ∃ (w : PortWorld) (e : {v // ok v} ≃ Fin w.n), w.start = e ⟨s, hs⟩ ∧
      (∀ v, w.deg (e v) = deg v.1) ∧ ∀ v (j : Fin (w.deg (e v))),
        (e.symm (w.next (e v) j)).1 = nb v.1 j.1 ∧ (w.back (e v) j).1 = bk v.1 j.1 := by
  classical
  let e : {v // ok v} ≃ Fin (Fintype.card {v // ok v}) := Fintype.equivFin _
  let G : SimpleGraph (Fin (Fintype.card {v // ok v})) :=
    { Adj := fun u v => ∃ i < deg (e.symm u).1, nb (e.symm u).1 i = (e.symm v).1
      symm := ⟨fun u v ⟨i, hi, h⟩ => by
        obtain ⟨_, _, h5, h6⟩ := h1 _ (e.symm u).2 i hi
        rw [h] at h5 h6
        exact ⟨_, h5, h6⟩⟩
      loopless := ⟨fun u ⟨i, hi, h⟩ => (h1 _ (e.symm u).2 i hi).2.1 h⟩ }
  have hdec : DecidableRel G.Adj := Classical.decRel _
  have hreach : ∀ v, Relation.ReflTransGen (fun u v => ok u ∧ ∃ i < deg u, nb u i = v) s v →
      ∀ hv : ok v, G.Reachable (e ⟨s, hs⟩) (e ⟨v, hv⟩) := by
    intro v hv
    induction hv with
    | refl => intro _; exact .refl _
    | tail _ hstep ih =>
      intro hv
      obtain ⟨hu, i, hi, h⟩ := hstep
      refine (ih hu).trans (SimpleGraph.Adj.reachable ⟨i, ?_, ?_⟩)
      · rw [e.symm_apply_apply]; exact hi
      · rw [e.symm_apply_apply, e.symm_apply_apply]; exact h
  have hconn : G.Connected := by
    have : Nonempty (Fin (Fintype.card {v // ok v})) := ⟨e ⟨s, hs⟩⟩
    have h0 : ∀ v, G.Reachable (e ⟨s, hs⟩) v := fun v => by
      have := hreach _ (h3 _ (e.symm v).2) (e.symm v).2
      rwa [show (⟨(e.symm v).1, (e.symm v).2⟩ : {v // ok v}) = e.symm v from rfl,
        e.apply_symm_apply] at this
    exact ⟨fun u v => (h0 u).symm.trans (h0 v)⟩
  have hdeg : ∀ v, G.degree v = deg (e.symm v).1 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Finset.card_range (deg (e.symm v).1)]
    symm
    refine Finset.card_bij
      (fun i hi => e ⟨nb (e.symm v).1 i, (h1 _ (e.symm v).2 i (Finset.mem_range.1 hi)).1⟩) ?_ ?_ ?_
    · intro i hi
      rw [SimpleGraph.mem_neighborFinset]
      exact ⟨i, Finset.mem_range.1 hi, by rw [e.symm_apply_apply]⟩
    · intro i hi j hj h
      exact h2 _ (e.symm v).2 i (Finset.mem_range.1 hi) j (Finset.mem_range.1 hj)
        (congrArg Subtype.val (e.injective h))
    · intro u hu
      obtain ⟨i, hi, h⟩ := (SimpleGraph.mem_neighborFinset _ _ _).1 hu
      refine ⟨i, Finset.mem_range.2 hi, ?_⟩
      apply e.symm.injective
      rw [e.symm_apply_apply]
      exact Subtype.ext h
  let P : MobilityMatters.Graphs.PortLabelling G :=
    { neighbour := fun v i => e ⟨nb (e.symm v).1 i.1,
        (h1 _ (e.symm v).2 i.1 (lt_of_lt_of_eq i.2 (hdeg v))).1⟩
      injective := fun v i j h => Fin.ext (h2 _ (e.symm v).2 i.1 (lt_of_lt_of_eq i.2 (hdeg v)) j.1
        (lt_of_lt_of_eq j.2 (hdeg v)) (congrArg Subtype.val (e.injective h)))
      adj := fun v i => ⟨i.1, lt_of_lt_of_eq i.2 (hdeg v), by rw [e.symm_apply_apply]⟩
      surjective := fun v u ⟨i, hi, h⟩ => ⟨⟨i, lt_of_lt_of_eq hi (hdeg v).symm⟩, by
        apply e.symm.injective
        rw [e.symm_apply_apply]
        exact Subtype.ext h⟩ }
  let w : PortWorld := { n := _, G := G, dec := hdec, conn := hconn, start := e ⟨s, hs⟩, ports := P }
  have hnext : ∀ (v : Fin w.n) (j : Fin (w.deg v)),
      (e.symm (w.next v j)).1 = nb (e.symm v).1 j.1 := fun v j =>
    congrArg Subtype.val (e.symm_apply_apply _)
  have hwdeg : ∀ v : Fin w.n, w.deg v = deg (e.symm v).1 := hdeg
  refine ⟨w, e, rfl, fun v => ?_, fun v j => ⟨?_, ?_⟩⟩
  · rw [hwdeg, e.symm_apply_apply]
  · rw [hnext, e.symm_apply_apply]
  · have hj : j.1 < deg v.1 := by
      have h := hwdeg (e v)
      rw [e.symm_apply_apply] at h
      exact lt_of_lt_of_eq j.2 h
    have hn : (e.symm (w.next (e v) j)).1 = nb v.1 j.1 := by rw [hnext, e.symm_apply_apply]
    obtain ⟨k1, _, k3, k4⟩ := h1 _ v.2 j.1 hj
    have hb : (w.back (e v) j).1 < deg (nb v.1 j.1) := by
      have h := hwdeg (w.next (e v) j)
      rw [hn] at h
      exact lt_of_lt_of_eq (w.back (e v) j).2 h
    refine h2 _ k1 _ hb _ k3 ?_
    have h5 := hnext (w.next (e v) j) (w.back (e v) j)
    rw [PortWorld.next_back, hn, e.symm_apply_apply] at h5
    rw [k4, ← h5]

/-- the number of the entry port -/
def ent {d : ℕ} (e : Entry true d) : Option ℕ := Option.map Fin.val (e : Option (Fin d))

/-- the exit port of a one-state robot at a node of degree `D` and colour `s`, all as numbers -/
def exitN (a : PortAgent true) (D s : ℕ) (x : Option ℕ) : Option ℕ :=
  if hs : s < a.states D then
    Option.map Fin.val (a.step D a.init ⟨s, hs⟩
      (x.bind fun k => if h : k < D then some ⟨k, h⟩ else none : Option (Fin D))).2.2
  else none

theorem exitN_act (a : PortAgent true) (h1 : a.Oblivious) (w : PortWorld) (c : a.Conf w) :
    exitN a (w.deg c.pos) (c.col c.pos).1 (ent c.entry) = Option.map Fin.val (a.act w c).2.2 := by
  have hsub : Subsingleton (Fin a.mem) := by rw [show a.mem = 1 from h1]; infer_instance
  have hm : c.mem = a.init := Subsingleton.elim _ _
  have he : ((ent c.entry).bind fun k => if h : k < w.deg c.pos then some ⟨k, h⟩ else none :
      Option (Fin (w.deg c.pos))) = c.entry := by
    rcases h : c.entry with _ | k
    · rfl
    · simp [ent]
  unfold exitN PortAgent.act
  rw [dite_eq_left (c.col c.pos).2, he, hm]

/-- **A closed set of pairs (node, entry port) contains the whole run.** -/
theorem run_closed (a : PortAgent true) (h1 : a.Oblivious) (h2 : a.NeverRecolours) (w : PortWorld)
    (c₀ : a.Colouring w) (I : Fin w.n → Option ℕ → Prop) (h0 : I w.start none)
    (hI : ∀ v x, I v x → ∀ j : Fin (w.deg v), exitN a (w.deg v) (c₀ v).1 x = some j.1 →
      I (w.next v j) (some (w.back v j).1)) (t : ℕ) :
    (a.run w c₀ t).col = c₀ ∧ I (a.run w c₀ t).pos (ent (a.run w c₀ t).entry) := by
  induction t with
  | zero => exact ⟨rfl, h0⟩
  | succ t ih =>
    rw [PortAgent.run_succ]
    generalize a.run w c₀ t = c at ih
    obtain ⟨hc, hi⟩ := ih
    have hcol : Function.update c.col c.pos (a.act w c).2.1 = c₀ := by
      rw [show (a.act w c).2.1 = c.col c.pos from h2 _ _ _ _, Function.update_eq_self, hc]
    rcases h : (a.act w c).2.2 with _ | j
    · rw [PortAgent.next_of_none _ _ _ h]
      exact ⟨hcol, hi⟩
    · rw [PortAgent.next_of_some _ _ _ h]
      refine ⟨hcol, hI _ _ hi j ?_⟩
      rw [← hc, exitN_act a h1, h]
      rfl

/-! ## Theorem 4.5, step 4: the trap graph -/

/-- the nodes: the centre, an arm for each port of the centre, and the leaves of the arms -/
inductive TrapNode (d : ℕ) where
  /-- the centre, of degree `d` -/
  | centre
  /-- the node behind port `i` of the centre -/
  | arm (i : Fin d)
  /-- the leaf behind port `j` of arm `i` -/
  | leaf (i j : Fin d)

namespace TrapNode

variable {d : ℕ}

/-- a code of the nodes -/
def code : TrapNode d → Option (Fin d × Option (Fin d))
  | centre => none
  | arm i => some (i, none)
  | leaf i j => some (i, some j)

theorem code_injective : Function.Injective (code (d := d)) := by
  intro u v h
  cases u <;> cases v <;> simp_all [code]

noncomputable instance : Fintype (TrapNode d) := Fintype.ofInjective code code_injective

/-- the leaf `(i, j)` exists if arm `i` is joined to another arm and `j` is not `p` or `q` -/
def Ok (τ : Equiv.Perm (Fin d)) (p q : Fin d) : TrapNode d → Prop
  | centre => True
  | arm _ => True
  | leaf i j => τ i ≠ i ∧ j ≠ p ∧ j ≠ q

/-- the degrees -/
def deg (τ : Equiv.Perm (Fin d)) : TrapNode d → ℕ
  | centre => d
  | arm i => if τ i = i then 1 else d
  | leaf _ _ => 1

/-- the node behind a port -/
def nb (τ : Equiv.Perm (Fin d)) (p q : Fin d) : TrapNode d → ℕ → TrapNode d
  | centre, k => if h : k < d then arm ⟨k, h⟩ else centre
  | arm i, k => if τ i = i then centre else if k = p.1 then centre else if k = q.1 then arm (τ i)
      else if h : k < d then leaf i ⟨k, h⟩ else centre
  | leaf i _, _ => arm i

/-- the port at the other end -/
def bk (τ : Equiv.Perm (Fin d)) (p q : Fin d) : TrapNode d → ℕ → ℕ
  | centre, k => if h : k < d then (if τ ⟨k, h⟩ = ⟨k, h⟩ then 0 else p.1) else 0
  | arm i, k => if τ i = i then i.1 else if k = p.1 then i.1 else if k = q.1 then q.1 else 0
  | leaf _ j, _ => j.1

variable {τ : Equiv.Perm (Fin d)} {p q : Fin d}

theorem nb_centre (z : Fin d) : nb τ p q centre z.1 = arm z := by simp [nb]
theorem bk_centre (z : Fin d) : bk τ p q centre z.1 = if τ z = z then 0 else p.1 := by simp [bk]
theorem deg_arm {i : Fin d} (h : τ i ≠ i) : deg τ (arm i) = d := by simp [deg, h]
theorem nb_arm_p {i : Fin d} : nb τ p q (arm i) p.1 = centre := by simp [nb]
theorem bk_arm_p {i : Fin d} : bk τ p q (arm i) p.1 = i.1 := by simp [bk]
theorem nb_arm_q {i : Fin d} (h : τ i ≠ i) (hpq : p ≠ q) : nb τ p q (arm i) q.1 = arm (τ i) := by
  have : q.1 ≠ p.1 := fun h => hpq (Fin.ext h.symm)
  simp [nb, h, this]
theorem bk_arm_q {i : Fin d} (h : τ i ≠ i) (hpq : p ≠ q) : bk τ p q (arm i) q.1 = q.1 := by
  have : q.1 ≠ p.1 := fun h => hpq (Fin.ext h.symm)
  simp [bk, h, this]
theorem nb_arm {i z : Fin d} (h : τ i ≠ i) (h1 : z ≠ p) (h2 : z ≠ q) :
    nb τ p q (arm i) z.1 = leaf i z := by
  have h1' : z.1 ≠ p.1 := fun h => h1 (Fin.ext h)
  have h2' : z.1 ≠ q.1 := fun h => h2 (Fin.ext h)
  simp [nb, h, h1', h2']
theorem nb_arm_leaf {i : Fin d} (h : τ i = i) (k : ℕ) : nb τ p q (arm i) k = centre := by simp [nb, h]
theorem bk_arm_leaf {i : Fin d} (h : τ i = i) (k : ℕ) : bk τ p q (arm i) k = i.1 := by simp [bk, h]

/-- the three kinds of ports of an arm -/
theorem nb_arm_cases {i : Fin d} (h : τ i ≠ i) (hpq : p ≠ q) (z : Fin d) :
    (z = p ∧ nb τ p q (arm i) z.1 = centre) ∨ (z = q ∧ nb τ p q (arm i) z.1 = arm (τ i)) ∨
      (z ≠ p ∧ z ≠ q ∧ nb τ p q (arm i) z.1 = leaf i z) := by
  by_cases h1 : z = p
  · subst h1; exact Or.inl ⟨rfl, nb_arm_p⟩
  by_cases h2 : z = q
  · subst h2; exact Or.inr (Or.inl ⟨rfl, nb_arm_q h hpq⟩)
  exact Or.inr (Or.inr ⟨h1, h2, nb_arm h h1 h2⟩)

theorem table_ok (hτ : ∀ x, τ (τ x) = x) (hpq : p ≠ q) (v : TrapNode d) (hv : Ok τ p q v) (k : ℕ)
    (hk : k < deg τ v) : Ok τ p q (nb τ p q v k) ∧ nb τ p q v k ≠ v ∧
      bk τ p q v k < deg τ (nb τ p q v k) ∧ nb τ p q (nb τ p q v k) (bk τ p q v k) = v := by
  cases v with
  | centre =>
    obtain ⟨z, rfl⟩ : ∃ z : Fin d, k = z.1 := ⟨⟨k, hk⟩, rfl⟩
    rw [nb_centre, bk_centre]
    refine ⟨trivial, by simp, ?_⟩
    by_cases h : τ z = z
    · rw [ite_eq_left h]; exact ⟨by simp [deg, h], nb_arm_leaf h _⟩
    · rw [ite_eq_right h, deg_arm h]; exact ⟨p.2, nb_arm_p⟩
  | arm i =>
    by_cases h : τ i = i
    · rw [nb_arm_leaf h, bk_arm_leaf h]
      exact ⟨trivial, by simp, i.2, nb_centre i⟩
    · rw [deg_arm h] at hk
      obtain ⟨z, rfl⟩ : ∃ z : Fin d, k = z.1 := ⟨⟨k, hk⟩, rfl⟩
      have h' : τ (τ i) ≠ τ i := fun e => h ((hτ i).symm.trans e).symm
      rcases nb_arm_cases h hpq z with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨h1, h2, h3⟩
      · rw [h1, bk_arm_p]
        exact ⟨trivial, by simp, i.2, nb_centre i⟩
      · rw [h1, bk_arm_q h hpq, deg_arm h', nb_arm_q h' hpq, hτ]
        exact ⟨trivial, by simpa using h, z.2, rfl⟩
      · have h1' : z.1 ≠ p.1 := fun h => h1 (Fin.ext h)
        have h2' : z.1 ≠ q.1 := fun h => h2 (Fin.ext h)
        rw [h3, show bk τ p q (arm i) z.1 = 0 by simp [bk, h, h1', h2']]
        exact ⟨⟨h, h1, h2⟩, by simp, Nat.one_pos, rfl⟩
  | leaf i j =>
    refine ⟨trivial, by simp [nb], ?_, nb_arm hv.1 hv.2.1 hv.2.2⟩
    change j.1 < deg τ (arm i)
    rw [deg_arm hv.1]; exact j.2

theorem table_inj (hpq : p ≠ q) (v : TrapNode d) (k : ℕ) (hk : k < deg τ v) (l : ℕ)
    (hl : l < deg τ v) (h : nb τ p q v k = nb τ p q v l) : k = l := by
  cases v with
  | centre =>
    obtain ⟨z, rfl⟩ : ∃ z : Fin d, k = z.1 := ⟨⟨k, hk⟩, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ z : Fin d, l = z.1 := ⟨⟨l, hl⟩, rfl⟩
    rw [nb_centre, nb_centre] at h
    injection h with h
    rw [h]
  | arm i =>
    by_cases hi : τ i = i
    · simp only [deg, hi, ite_true] at hk hl
      omega
    · rw [deg_arm hi] at hk hl
      obtain ⟨z, rfl⟩ : ∃ z : Fin d, k = z.1 := ⟨⟨k, hk⟩, rfl⟩
      obtain ⟨y, rfl⟩ : ∃ z : Fin d, l = z.1 := ⟨⟨l, hl⟩, rfl⟩
      rcases nb_arm_cases hi hpq z with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, _, h2⟩ <;>
      rcases nb_arm_cases hi hpq y with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨_, _, g2⟩ <;>
      rw [h2, g2] at h <;> first | cases h; done | (rw [h1, g1]) | (injection h with _ h; rw [h])
  | leaf i j =>
    simp only [deg] at hk hl
    omega

theorem table_conn (p₀ : Fin d) (h₀ : τ p₀ = p₀) (v : TrapNode d) (hv : Ok τ p q v) :
    Relation.ReflTransGen (fun u v => Ok τ p q u ∧ ∃ i < deg τ u, nb τ p q u i = v) (arm p₀) v := by
  have h1 : Relation.ReflTransGen (fun u v => Ok τ p q u ∧ ∃ i < deg τ u, nb τ p q u i = v)
      (arm p₀) centre :=
    .single ⟨trivial, 0, by simp [deg, h₀], nb_arm_leaf h₀ _⟩
  have h2 : ∀ i, Relation.ReflTransGen (fun u v => Ok τ p q u ∧ ∃ i < deg τ u, nb τ p q u i = v)
      (arm p₀) (arm i) := fun i => h1.tail ⟨trivial, i.1, i.2, nb_centre i⟩
  cases v with
  | centre => exact h1
  | arm i => exact h2 i
  | leaf i j =>
    exact (h2 i).tail ⟨trivial, j.1, by rw [deg_arm hv.1]; exact j.2, nb_arm hv.1 hv.2.1 hv.2.2⟩

end TrapNode

end LabelGuidedOblivious

open LabelGuidedOblivious LabelGuidedOblivious.TrapNode in
/-- **[Cohen2008Label] Theorem 4.5 (p. 127)**: for every `d > 4` and every one-state robot with at most
`⌊log d⌋ - 2` colours there is a simple graph of maximum degree `d`, with port numbers and a start
node, such that for every colouring of its nodes some node is never visited.  Only the colours of the
nodes of degree `d` are counted. -/
theorem cohen_theorem_4_5 (a : PortAgent true) (h1 : a.Oblivious) (hfix : a.NeverRecolours)
    (d : ℕ) (_hd : 4 < d) (hc : a.states d ≤ Nat.log2 d - 2) :
    ∃ w : PortWorld, w.G.maxDegree = d ∧
      ∀ c₀ : a.Colouring w, ∃ v, ∀ t, (a.run w c₀ t).pos ≠ v := by
  classical
  have hpos := a.states_pos d
  have hd2 : 2 ^ (a.states d + 2) ≤ d :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.log2_self_le (by omega))
  let f : Fin (a.states d) → Fin d → Option (Fin d) := fun s r => (a.step d a.init s (some r)).2.2
  have hf : ∀ s (hs : s < a.states d) (r : Fin d) k, exitN a d s (some r.1) = some k →
      ∃ z : Fin d, k = z.1 ∧ f ⟨s, hs⟩ r = some z := by
    intro s hs r k h
    unfold exitN at h
    rw [dite_eq_left hs] at h
    simp only [Option.bind_some, r.2, dite_true] at h
    obtain ⟨z, hz, hzk⟩ := Option.map_eq_some_iff.1 h
    exact ⟨z, hzk.symm, hz⟩
  obtain ⟨p, q, hpq, harm⟩ := exists_arm_ports hd2 f
  obtain ⟨τ, p₀, hτ, h₀, hcentre⟩ := exists_pairing hd2 f
  have hτ' : ∀ i, τ i ≠ i → τ (τ i) ≠ τ i := fun i h e => h ((hτ i).symm.trans e).symm
  obtain ⟨w, e, hstart, hdeg, hnext⟩ := exists_world (Ok τ p q) (deg τ) (nb τ p q) (bk τ p q)
    (arm p₀) trivial (table_ok hτ hpq) (fun v _ => table_inj hpq v) (table_conn p₀ h₀)
  refine ⟨w, ?_, fun c₀ => ?_⟩
  · apply le_antisymm
    · refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun v => ?_
      have h := hdeg (e.symm v)
      rw [e.apply_symm_apply] at h
      refine (le_of_eq h).trans ?_
      cases (e.symm v).1 with
      | centre => exact le_rfl
      | arm i => simp only [deg]; split_ifs <;> omega
      | leaf i j => simp only [deg]; omega
    · exact (hdeg ⟨centre, trivial⟩).symm.le.trans (w.G.degree_le_maxDegree _)
  -- the colours, read on the table
  let K : (v : TrapNode d) → Ok τ p q v → ℕ := fun v hv => (c₀ (e ⟨v, hv⟩)).1
  have hK : ∀ v hv, K v hv < a.states (deg τ v) := fun v hv => lt_of_lt_of_eq (c₀ (e ⟨v, hv⟩)).2 (congrArg a.states (hdeg ⟨v, hv⟩))
  have miss : ∀ (I : TrapNode d → Option ℕ → Prop), I (arm p₀) none →
      (∀ v hv x, I v x → ∀ k < deg τ v, exitN a (deg τ v) (K v hv) x = some k →
        I (nb τ p q v k) (some (bk τ p q v k))) →
      ∀ u, Ok τ p q u → (∀ x, ¬ I u x) → ∃ v, ∀ t, (a.run w c₀ t).pos ≠ v := by
    intro I h0 hI u hu hno
    refine ⟨e ⟨u, hu⟩, fun t ht => ?_⟩
    have h := (run_closed a h1 hfix w c₀ (fun v x => I (e.symm v).1 x)
      (by rw [hstart, e.symm_apply_apply]; exact h0) ?_ t).2
    · change I (e.symm (a.run w c₀ t).pos).1 _ at h
      have h2 : (e.symm (a.run w c₀ t).pos).1 = u := by rw [ht, e.symm_apply_apply]
      rw [h2] at h
      exact hno _ h
    · intro v x hx j hj
      obtain ⟨v, rfl⟩ := e.surjective v
      rw [e.symm_apply_apply] at hx
      obtain ⟨g1, g2⟩ := hnext v j
      have hlt : j.1 < deg τ v.1 := lt_of_lt_of_eq j.2 (hdeg v)
      have hj' : exitN a (deg τ v.1) (c₀ (e v)).1 x = some j.1 :=
        (congrArg (fun D => exitN a D (c₀ (e v)).1 x) (hdeg v)).symm.trans hj
      change I (e.symm (w.next (e v) j)).1 _
      rw [g1, g2]
      exact hI v.1 v.2 x hx j.1 hlt hj'
  have hKa : ∀ i, τ i ≠ i → K (arm i) trivial < a.states d := fun i hi => by
    have := hK (arm i) trivial
    rwa [deg_arm hi] at this
  by_cases hbad : ∃ (i : Fin d) (hi : τ i ≠ i), BadArm (f ⟨_, hKa i hi⟩) p q
  · -- an arm with a bad colour has a leaf that is never visited
    obtain ⟨i₀, hi₀, x, hxp, hxq, R, hpR, hqR, hR⟩ := hbad
    refine miss (fun v y => match v with
      | centre => True
      | arm i => i = i₀ → ∃ r ∈ R, y = some r.1
      | leaf i j => i = i₀ → j ∈ R ∧ j ≠ x) (fun h => (hi₀ (h ▸ h₀)).elim) ?_ (leaf i₀ x)
      ⟨hi₀, hxp, hxq⟩ (fun _ h => (h rfl).2 rfl)
    intro v hv y hy k hk hex
    cases v with
    | centre =>
      obtain ⟨z, rfl⟩ : ∃ z : Fin d, k = z.1 := ⟨⟨k, hk⟩, rfl⟩
      rw [nb_centre, bk_centre]
      rintro rfl
      exact ⟨p, hpR, by rw [ite_eq_right hi₀]⟩
    | arm i =>
      by_cases hi : τ i = i
      · rw [nb_arm_leaf hi]; trivial
      · rw [deg_arm hi] at hk hex
        obtain ⟨z, rfl⟩ : ∃ z : Fin d, k = z.1 := ⟨⟨k, hk⟩, rfl⟩
        rcases nb_arm_cases hi hpq z with ⟨h3, h2⟩ | ⟨h3, h2⟩ | ⟨h3, h4, h2⟩
        · rw [h2]; trivial
        · rw [h2, h3, bk_arm_q hi hpq]
          exact fun _ => ⟨q, hqR, rfl⟩
        · rw [h2]
          rintro rfl
          obtain ⟨r, hr, rfl⟩ := hy rfl
          obtain ⟨z', hz, hfz⟩ := hf _ (hKa i hi) r _ hex
          obtain rfl : z = z' := Fin.ext hz
          exact ⟨(hR r hr z hfz).2 h3 h4, (hR r hr z hfz).1⟩
    | leaf i j =>
      exact fun h => ⟨j, (hy h).1, rfl⟩
  · -- otherwise every pair of arms acts as a loop at the centre
    have hgood : ∀ i (hi : τ i ≠ i), Tour (f ⟨_, hKa i hi⟩) p q p ∧ Tour (f ⟨_, hKa i hi⟩) q p q :=
      fun i hi => (harm _).resolve_left fun h => hbad ⟨i, hi, h⟩
    obtain ⟨y, hy0, hyy, Z, hZ0, hZ⟩ := hcentre ⟨_, hK centre trivial⟩
    refine miss (fun v x => match v with
      | centre => ∃ r ∈ Z, x = some r.1
      | arm i => (τ i = i ∧ i ≠ y ∧ i ∈ Z) ∨ ∃ hi : τ i ≠ i, ∃ r : Fin d, x = some r.1 ∧
          ((Tour (f ⟨_, hKa i hi⟩) p q r ∧ τ i ∈ Z) ∨ (Tour (f ⟨_, hKa i hi⟩) q p r ∧ i ∈ Z))
      | leaf i j => ∃ hi : τ i ≠ i,
          ((Tour (f ⟨_, hKa i hi⟩) p q j ∧ τ i ∈ Z) ∨ (Tour (f ⟨_, hKa i hi⟩) q p j ∧ i ∈ Z)))
      (Or.inl ⟨h₀, hy0.symm, hZ0⟩) ?_ (arm y) trivial ?_
    · intro v hv x hx k hk hex
      cases v with
      | centre =>
        obtain ⟨r, hr, rfl⟩ := hx
        obtain ⟨z, rfl, hfz⟩ := hf _ (hK centre trivial) r _ hex
        obtain ⟨hzy, hzZ⟩ := hZ r hr z hfz
        rw [nb_centre, bk_centre]
        by_cases hz : τ z = z
        · exact Or.inl ⟨hz, hzy, hz ▸ hzZ⟩
        · exact Or.inr ⟨hz, p, by rw [ite_eq_right hz], Or.inl ⟨(hgood z hz).1, hzZ⟩⟩
      | arm i =>
        rcases hx with ⟨hi, _, hiZ⟩ | ⟨hi, r, rfl, hr⟩
        · rw [nb_arm_leaf hi, bk_arm_leaf hi]
          exact ⟨i, hiZ, rfl⟩
        · rw [deg_arm hi] at hk hex
          obtain ⟨z, rfl, hfz⟩ := hf _ (hKa i hi) r _ hex
          rcases hr with ⟨hT, hiZ⟩ | ⟨hT, hiZ⟩
          · obtain ⟨g1, g2⟩ := hT.step hfz
            rcases nb_arm_cases hi hpq z with ⟨h3, h2⟩ | ⟨h3, h2⟩ | ⟨h3, h4, h2⟩
            · exact (g1 h3).elim
            · rw [h2, h3, bk_arm_q hi hpq]
              exact Or.inr ⟨hτ' i hi, q, rfl, Or.inr ⟨(hgood _ (hτ' i hi)).2, hiZ⟩⟩
            · rw [h2]
              exact ⟨hi, Or.inl ⟨g2 h4, hiZ⟩⟩
          · obtain ⟨g1, g2⟩ := hT.step hfz
            rcases nb_arm_cases hi hpq z with ⟨h3, h2⟩ | ⟨h3, h2⟩ | ⟨h3, h4, h2⟩
            · rw [h2, h3, bk_arm_p]
              exact ⟨i, hiZ, rfl⟩
            · exact (g1 h3).elim
            · rw [h2]
              exact ⟨hi, Or.inr ⟨g2 h3, hiZ⟩⟩
      | leaf i j =>
        obtain ⟨hi, h⟩ := hx
        exact Or.inr ⟨hi, j, rfl, h⟩
    · rintro x (⟨_, h, _⟩ | ⟨h, _⟩)
      · exact h rfl
      · exact h hyy

/-! ## One colour on the star with eight leaves -/

namespace LabelGuidedOblivious

/-- the port after the entry port, and port `0` at the start -/
def rotPort (d : ℕ) : Option ℕ → ℕ
  | none => 0
  | some p => (p + 1) % d

theorem rotPort_lt {d : ℕ} (h : 0 < d) (x : Option ℕ) : rotPort d x < d := by
  cases x
  · exact h
  · exact Nat.mod_lt _ h

theorem rotPort_one {d : ℕ} (h : d = 1) (x : Option ℕ) : 0 = rotPort d x := by
  subst h; exact (Nat.lt_one_iff.1 (rotPort_lt Nat.one_pos _)).symm

/-- one state, one colour: leave by the port after the entry port -/
def rot : PortAgent true where
  mem := 1
  init := 0
  states _ := 1
  states_pos _ := Nat.one_pos
  step d q s e := (q, s, if h : 0 < d then
    some ⟨rotPort d (ent e), rotPort_lt h _⟩ else none)

/-- the same robot with its only labelling -/
def rotScheme : ObliviousScheme :=
  ⟨⟨⟨rot, 1, by rintro _ ⟨d, rfl⟩; exact le_rfl⟩, fun _ _ _ _ => rfl,
    fun _ _ => (0 : Fin 1), fun _ _ => rfl⟩, rfl⟩

theorem rot_next (w : PortWorld) (c : rot.Conf w) {v : Fin w.n} (hv : c.pos = v) {x : Option ℕ}
    (hx : ent c.entry = x) (j : Fin (w.deg v))
    (hj : j.1 = rotPort (w.deg v) x) :
    (rot.next w c).pos = w.next v j ∧ ent (rot.next w c).entry = some (w.back v j).1 := by
  subst hv
  have h : (rot.act w c).2.2 = some j := by
    have h0 : 0 < w.deg c.pos := j.pos
    have h1 : (rot.act w c).2.2 = some ⟨rotPort (w.deg c.pos) (ent c.entry), rotPort_lt h0 _⟩ :=
      dite_eq_left h0
    rw [h1]
    exact congrArg some (Fin.ext (by rw [hj, ← hx]))
  rw [PortAgent.next_of_some _ _ _ h]
  exact ⟨rfl, rfl⟩

/-- the star with centre `0` and eight leaves, as a graph -/
def starG : SimpleGraph (Fin 9) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by rcases h with h | h <;> exact h.2 h.1⟩

instance : DecidableRel starG.Adj := fun u v =>
  inferInstanceAs (Decidable ((u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)))

theorem starG_deg0 : starG.degree 0 = 8 := by decide
theorem starG_deg : ∀ v, v ≠ 0 → starG.degree v = 1 := by decide

/-- the star with eight leaves -/
def star8 : PortWorld where
  n := 9
  G := starG
  dec := inferInstance
  conn := by
    have h0 : ∀ v, starG.Reachable 0 v := fun v => by
      by_cases h : v = 0
      · subst h; exact .refl _
      · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, h⟩)
    have : Nonempty (Fin 9) := ⟨0⟩
    exact ⟨fun u v => (h0 u).symm.trans (h0 v)⟩
  start := 0
  ports :=
    { neighbour := fun v i => if v = 0 then Fin.ofNat 9 (i.1 + 1) else 0
      injective := fun v i j h => by
        by_cases hv : v = 0
        · subst hv
          have hi := i.2; have hj := j.2
          have hd := starG_deg0
          simp only [ite_true] at h
          have := congrArg Fin.val h
          simp only [Fin.ofNat] at this
          apply Fin.ext; omega
        · have hi := i.2; have hj := j.2
          have hd := starG_deg v hv
          apply Fin.ext; omega
      adj := fun v i => by
        by_cases hv : v = 0
        · subst hv
          have hi := i.2
          have hd := starG_deg0
          refine Or.inl ⟨rfl, ?_⟩
          simp only [ite_true]
          intro h
          have := congrArg Fin.val h
          simp only [Fin.ofNat, Fin.val_zero] at this
          omega
        · simp only [hv, ite_false]; exact Or.inr ⟨rfl, hv⟩
      surjective := fun v u h => by
        by_cases hv : v = 0
        · subst hv
          have hu : u ≠ 0 := by rcases h with h | h; exacts [h.2, (h.2 rfl).elim]
          have hu' : u.1 ≠ 0 := fun h => hu (Fin.ext h)
          have hd := starG_deg0
          refine ⟨⟨u.1 - 1, by omega⟩, ?_⟩
          simp only [ite_true]
          apply Fin.ext
          simp only [Fin.ofNat]
          omega
        · have hu : u = 0 := by rcases h with h | h; exacts [(hv h.1).elim, h.1]
          have hd := starG_deg v hv
          exact ⟨⟨0, by omega⟩, by simp [hv, hu]⟩ }

theorem star8_next0 (i : Fin (star8.deg (0 : Fin 9))) : (star8.next (0 : Fin 9) i).1 = i.1 + 1 := by
  have hi : i.1 < 8 := lt_of_lt_of_eq i.2 starG_deg0
  change (Fin.ofNat 9 (i.1 + 1)).1 = _
  simp only [Fin.ofNat]; omega

theorem star8_next (v : Fin star8.n) (hv : v ≠ (0 : Fin 9)) (i) : star8.next v i = (0 : Fin 9) :=
  ite_eq_right hv

theorem star8_port {z v : Fin star8.n} (hz : z = (0 : Fin 9)) (b : Fin (star8.deg z))
    (h : star8.next z b = v) : v.1 = b.1 + 1 := by
  subst hz; rw [← h, star8_next0]

/-- after an odd number of steps the robot is at a leaf, and the leaves come in cyclic order -/
theorem rot_star8 (c₀ : rot.Colouring star8) (j : ℕ) :
    ((rot.run star8 c₀ (2 * j + 1)).pos).1 = j % 8 + 1 := by
  have hd0 : star8.deg (0 : Fin 9) = 8 := starG_deg0
  induction j with
  | zero =>
    have h := (rot_next star8 (rot.run star8 c₀ 0) (v := (0 : Fin 9)) rfl (x := none) rfl
      ⟨0, by omega⟩ rfl).1
    rw [PortAgent.run_succ, h, star8_next0]
  | succ j ih =>
    generalize hv : (rot.run star8 c₀ (2 * j + 1)).pos = v at ih
    have hv0 : v ≠ (0 : Fin 9) := fun h => by rw [h] at ih; simp at ih
    have hd1 : star8.deg v = 1 := starG_deg v hv0
    obtain ⟨h1, h2⟩ := rot_next star8 _ hv rfl ⟨0, by omega⟩ (rotPort_one hd1 _)
    have hb := star8_port (star8_next v hv0 _) _ (star8.next_back v ⟨0, by omega⟩)
    generalize (star8.back v ⟨0, by omega⟩).1 = b at h2 hb
    have hb' : b = j % 8 := by omega
    have h3 := (rot_next star8 _ (h1.trans (star8_next v hv0 _)) h2 ⟨(b + 1) % 8, by omega⟩
      (congrArg ((b + 1) % ·) hd0.symm)).1
    have e : 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 := by ring
    rw [e, PortAgent.run_succ, PortAgent.run_succ, h3, star8_next0]
    simp only [hb']
    omega

theorem rot_solves_star8 : model_label_guided_oblivious.Solves rotScheme star8 := by
  intro v T
  by_cases hv : v.1 = 0
  · refine ⟨2 * T + 2, by omega, ?_⟩
    have h1 := rot_star8 (fun _ => (0 : Fin 1)) T
    generalize hu : (rot.run star8 (fun _ => (0 : Fin 1)) (2 * T + 1)).pos = u at h1
    have hu0 : u ≠ (0 : Fin 9) := fun h => by rw [h] at h1; simp at h1
    have hd1 : star8.deg u = 1 := starG_deg u hu0
    have h := (rot_next star8 _ hu rfl ⟨0, by omega⟩ (rotPort_one hd1 _)).1
    have h' : (rot.run star8 (fun _ => (0 : Fin 1)) (2 * T + 2)).pos = v := by
      exact (congrArg PortAgent.Conf.pos (PortAgent.run_succ rot star8 _ (2 * T + 1))).trans
        (h.trans ((star8_next u hu0 _).trans (Fin.ext hv.symm)))
    exact h'
  · have hv9 : v.1 < 9 := v.2
    refine ⟨2 * (8 * T + (v.1 - 1)) + 1, by omega, Fin.ext ?_⟩
    have := rot_star8 (fun _ => (0 : Fin 1)) (8 * T + (v.1 - 1))
    refine Eq.trans this ?_
    omega

theorem star8_degree : model_label_guided_oblivious.degree star8 = 8 := by
  change starG.maxDegree = 8
  decide

theorem rotScheme_colours : model_label_guided_oblivious.colours rotScheme = 1 := by
  change sSup (Set.range fun _ : ℕ => 1) = 1
  simp

/-- the robot of `idleScheme` (#6797), which never moves, has one state -/
def obliviousIdle : ObliviousScheme := ⟨idleScheme, rfl⟩

/-- **A failing algorithm**: the robot that never moves does not explore the star. -/
theorem obliviousIdle_fails : ¬ model_label_guided_oblivious.Solves obliviousIdle star8 := by
  intro h
  obtain ⟨t, _, ht⟩ := h (1 : Fin 9) 0
  have h1 : (0 : Fin 9) = 1 := (idle_pos star8 t).symm.trans ht
  exact absurd h1 (by decide)

end LabelGuidedOblivious

open LabelGuidedOblivious

/-! ## The rows -/

/-- **The lower bound of the source, uniform over the graphs**: for every `d > 4`, a one-state robot
with at most `⌊log d⌋ - 2` designer colours fails on some graph of maximum degree `d`. -/
theorem oblivious_colour_lower_bound (s : model_label_guided_oblivious.Algo) (d : ℕ) (hd : 4 < d)
    (hc : model_label_guided_oblivious.colours s ≤ Nat.log2 d - 2) :
    ∃ w, model_label_guided_oblivious.degree w = d ∧ ¬ model_label_guided_oblivious.Solves s w := by
  obtain ⟨w, hw, h2⟩ := cohen_theorem_4_5 s.1.robot.1 s.2 s.1.fixed d hd
    ((PortAgent.states_le_palette s.1.robot.2 d).trans hc)
  refine ⟨w, hw, fun hs => ?_⟩
  obtain ⟨v, hv⟩ := h2 (s.1.label w)
  obtain ⟨t, _, ht⟩ := hs v 0
  exact hv t ht

/-- **[Cohen2008Label] Theorem 4.5 at the model**, in the shape of the framework, for each fixed
degree `d > 4`: no algorithm with at most `⌊log d⌋ - 2` colours explores every graph of maximum
degree `d`. -/
theorem Cohen2008Label_thm45_at_model (d : ℕ) (hd : 4 < d) :
    QuestionOnT model_label_guided_oblivious
      (fun w => model_label_guided_oblivious.degree w = d)
      .finite (.atMost fun _ => Nat.log2 d - 2) .finite .finite := by
  rintro ⟨s, C, ⟨w, hw⟩, hc, -, -, hall⟩
  obtain ⟨w', hw', hn⟩ := oblivious_colour_lower_bound s d hd (hc w hw)
  exact hn (hall w' ⟨⟨trivial, trivial⟩, hw'⟩)

/-- For `d = 8`, the first degree at which the bound allows a colour, the class of
`Cohen2008Label_thm45_at_model` has an instance that a one-colour robot explores. -/
theorem Cohen2008Label_thm45_met : QuestionOnT.Met model_label_guided_oblivious
    (fun w => model_label_guided_oblivious.degree w = 8) .finite :=
  ⟨rotScheme, 0, star8, ⟨trivial, trivial⟩, star8_degree, rot_solves_star8⟩

/-- **The shape per instance of the row `obligation_lb_Cohen2008Label_label_guided_oblivious_0` is
false**: one colour is enough on the star with eight leaves, and `⌊log 8⌋ - 1 = 2`.  This refutes that
shape only; the statement of the source is `cohen_theorem_4_5`. -/
theorem lb_Cohen2008Label_label_guided_oblivious_0_false :
    ¬ ∀ alg : model_label_guided_oblivious.Algo, ∀ w : model_label_guided_oblivious.World,
      model_label_guided_oblivious.colours alg <
        Nat.log2 (model_label_guided_oblivious.degree w) - 1 →
      ¬ model_label_guided_oblivious.Solves alg w := by
  intro h
  refine h rotScheme star8 ?_ rot_solves_star8
  rw [star8_degree, rotScheme_colours]
  decide

/-- **No oblivious robot with a fixed finite palette explores every graph**: with `C` colours it fails
on a graph of maximum degree `2 ^ (C + 3)`. -/
theorem no_universal_oblivious (s : model_label_guided_oblivious.Algo) :
    ∃ w, ¬ model_label_guided_oblivious.Solves s w := by
  generalize hc : model_label_guided_oblivious.colours s = c
  have h8 : 2 ^ 3 ≤ 2 ^ (c + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨w, _, hw⟩ := oblivious_colour_lower_bound s (2 ^ (c + 3)) (by omega)
    (by rw [Nat.log2_two_pow]; omega)
  exact ⟨w, hw⟩

/-- **The row `obligation_optimal_memory_label_guided_oblivious` is false at this model.**  Its shape
asks for one robot, with one finite palette, for the graphs of all degrees.  The memory is not the
reason: every robot of the model has zero bits (`oblivious_bits_eq_zero`). -/
theorem optimal_memory_label_guided_oblivious_false :
    ¬ ClaimT model_label_guided_oblivious .finite .finite (.exact 0) .finite := by
  rintro ⟨s, C, _, _, _, _, hall⟩
  obtain ⟨w, hw⟩ := no_universal_oblivious s
  exact hw (hall w ⟨trivial, trivial⟩)

/-- The memory of the model, computed from the number of states, is zero bits. -/
theorem oblivious_bits_eq_zero (s : model_label_guided_oblivious.Algo) (w : model_label_guided_oblivious.World) :
    model_label_guided_oblivious.bits s w = 0 := by
  change Nat.clog 2 s.1.robot.1.mem = 0
  rw [show s.1.robot.1.mem = 1 from s.2]
  exact Nat.clog_one_right 2

/-- **Row `obligation_lb_Cohen2008Label_label_guided_oblivious_0`** (uniform shape since 29 Dec 2026): Theorem 4.5. -/
theorem lb_Cohen2008Label_label_guided_oblivious_0_at_model :
    Claims.exploration_recolourable.obligation_lb_Cohen2008Label_label_guided_oblivious_0
      model_label_guided_oblivious model_label_guided_oblivious_assumptions :=
  Cohen2008Label_thm45_at_model

end MobilityMatters.Survey.ExplorationRecolourable

module

public import MobilityMatters.Search.Domains
public import MobilityMatters.Survey.EvacuationDisk

@[expose] public section

/-!
# Property `P(1 + 13√3/7)` for three unit-speed robots

[Czyzowicz2017Faulty] Definition 1 and Lemma 4 p. 169-171: for any three robots that start at
the centre of the unit disk and move at speed at most 1, and any time `t < 1 + 13√3/7`, there
are two points of the unit circle at distance at least `√3`, each visited on `[0, t]` by at
most one of the robots. Subtask of hub task 430. Independent of the search engine: the robots
are any three paths.

| Source | Lean name | Status |
|---|---|---|
| Definition 1, property `P(T)` | `PropertyP` | definition (as in the stub) |
| Lemma 4, `P(1 + 13√3/7)` | `propertyP_lemma4` | PROVED |

**Proof.** Suppose no such pair exists.  The points visited by at most one robot form an open set
(`isOpen_visitedByAtMostOne`: the robots' traces on `[0, t]` are compact), so the set `V` of
their angles is open, `2π`-periodic, and any two of its angles `θ, ψ` have `cos (θ - ψ) > -1/2`
(chord `< √3`).  Instead of the paper's "`U` lies in an open arc of length `2π/3`", the
discretised `exists_avoid` takes `s` the supremum of `V` near one of its angles and shows that `V`
misses the five angles `s, s + x, s + 2π/3, s + 4π/3 - x, s + 4π/3` (the points `A, D, C, E, B`,
`cos x = 71/98`, i.e. `sin (x/2) = 3√3/14`; the paper prints `x = 4/arctan(1/(3√3))` and means
`4·arctan(1/(3√3))`).  So each of the five points is visited by two distinct robots; ten visits
by three robots put four of the points on one robot (`exists_robot_four`).  The ten chords are
`42, 98, 112, 98, 70, 110, 112, 70, 98, 42` units of `√3/98` (`ch01` ... `ch34`, exact), and every
order of every four of the five points has length at least `182·√3/98 = 13√3/7` (checked for all
twelve paths of each of the five 4-subsets, `four_bound`); with the unit from the centre to the
circle the robot needs time at least `1 + 13√3/7 > t` (`visit_four`).
-/

namespace MobilityMatters.Survey.Evacuation.Lemmas.DiskThreeByzantineLemma4

open MobilityMatters.Search

/-- The point `a` is visited on `[0, t]` by at most one of the three robots. -/
def VisitedByAtMostOne (γ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)) (t : ℝ)
    (a : EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ i j : Fin 3, (∃ s, 0 ≤ s ∧ s ≤ t ∧ γ i s = a) → (∃ s, 0 ≤ s ∧ s ≤ t ∧ γ j s = a) → i = j

/-- **Property `P(T)`** ([Czyzowicz2017Faulty] Definition 1): for any three robots that start
at the centre and move at speed at most 1, and any time `t < T`, two points of the unit circle
at distance at least `√3` are each visited on `[0, t]` by at most one robot. -/
def PropertyP (T : ℝ) : Prop :=
  ∀ γ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2), (∀ i, γ i 0 = 0) →
    (∀ i, SpeedBounded 1 (γ i)) → ∀ t, 0 ≤ t → t < T →
      ∃ a b : EuclideanSpace ℝ (Fin 2), ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ Real.sqrt 3 ≤ dist a b ∧
        VisitedByAtMostOne γ t a ∧ VisitedByAtMostOne γ t b

/-! ## Unit-speed paths -/

/-- For a path `γ` with `SpeedBounded 1 γ`, the distance travelled between any two nonnegative times `a` and `b` is at most `|a - b|`: the unit-speed bound, applied in whichever time order holds. -/
theorem speed_dist_le {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (h : SpeedBounded 1 γ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : dist (γ a) (γ b) ≤ |a - b| := by
  rcases le_total a b with hab | hab
  · have := h a b ha hab
    rw [abs_of_nonpos (by linarith)]; linarith
  · have := h b a hb hab
    rw [dist_comm, abs_of_nonneg (by linarith)]; linarith

/-- A path `γ` with `SpeedBounded 1 γ` is continuous on the interval `Set.Icc 0 t`, since `speed_dist_le` makes it `1`-Lipschitz there. -/
theorem speed_continuousOn {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (h : SpeedBounded 1 γ) (t : ℝ) :
    ContinuousOn γ (Set.Icc 0 t) := by
  have hl : LipschitzOnWith 1 γ (Set.Icc 0 t) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    exact speed_dist_le h ha.1 hb.1
  exact hl.continuousOn

/-- The points visited by at most one robot form an open set. -/
theorem isOpen_visitedByAtMostOne (γ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2))
    (hγ : ∀ i, SpeedBounded 1 (γ i)) (t : ℝ) :
    IsOpen {a | VisitedByAtMostOne γ t a} := by
  have hc : ∀ i, IsClosed (γ i '' Set.Icc 0 t) := fun i =>
    (isCompact_Icc.image_of_continuousOn (speed_continuousOn (hγ i) t)).isClosed
  have heq : {a | VisitedByAtMostOne γ t a}ᶜ =
      ⋃ i : Fin 3, ⋃ j : Fin 3, ⋃ (_ : i ≠ j), (γ i '' Set.Icc 0 t ∩ γ j '' Set.Icc 0 t) := by
    ext a
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, VisitedByAtMostOne, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_image, Set.mem_Icc]
    constructor
    · intro h
      push Not at h
      obtain ⟨i, j, ⟨s, hs0, hs1, hs⟩, ⟨s', hs0', hs1', hs'⟩, hij⟩ := h
      exact ⟨i, j, hij, ⟨s, ⟨hs0, hs1⟩, hs⟩, ⟨s', ⟨hs0', hs1'⟩, hs'⟩⟩
    · rintro ⟨i, j, hij, ⟨s, ⟨hs0, hs1⟩, hs⟩, ⟨s', ⟨hs0', hs1'⟩, hs'⟩⟩ h
      exact hij (h i j ⟨s, hs0, hs1, hs⟩ ⟨s', hs0', hs1', hs'⟩)
  rw [← isClosed_compl_iff, heq]
  exact isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
    isClosed_iUnion_of_finite fun _ => (hc i).inter (hc j)

/-! ## Angles -/

/-- On the closed arc `2 * Real.pi / 3 ≤ d ≤ 4 * Real.pi / 3`, the cosine is at most `-1 / 2` (with equality at both endpoints). -/
theorem cos_le_neg_half {d : ℝ} (h1 : 2 * Real.pi / 3 ≤ d) (h2 : d ≤ 4 * Real.pi / 3) :
    Real.cos d ≤ -1 / 2 := by
  have hc : Real.cos d = -Real.cos (d - Real.pi) := by rw [Real.cos_sub_pi]; ring
  have : 1 / 2 ≤ Real.cos (d - Real.pi) := by
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    apply Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos])
    rw [abs_le]; constructor <;> linarith
  linarith

/-- **The discretised arc lemma.** An open, `2π`-periodic set of angles whose points are pairwise
at a chord less than `√3` (`cos > -1/2`) misses, for some `s`, the five angles
`s, s + x, s + 2π/3, s + 4π/3 - x, s + 4π/3` (for `0 < x ≤ π/3`). -/
theorem exists_avoid (V : Set ℝ) (hV : IsOpen V) (hper : ∀ θ ∈ V, θ - 2 * Real.pi ∈ V)
    (hcos : ∀ θ ∈ V, ∀ ψ ∈ V, -1 / 2 < Real.cos (θ - ψ)) {x : ℝ} (hx0 : 0 < x)
    (hx : x ≤ Real.pi / 3) :
    ∃ s, s ∉ V ∧ s + x ∉ V ∧ s + 2 * Real.pi / 3 ∉ V ∧ s + (4 * Real.pi / 3 - x) ∉ V ∧
      s + 4 * Real.pi / 3 ∉ V := by
  have hpi := Real.pi_pos
  rcases V.eq_empty_or_nonempty with h | ⟨φ, hφ⟩
  · exact ⟨0, by simp [h]⟩
  set S := V ∩ Set.Icc (φ - Real.pi) (φ + Real.pi) with hS
  have hSb : BddAbove S := ⟨φ + Real.pi, fun y hy => hy.2.2⟩
  have hφS : φ ∈ S := ⟨hφ, by linarith, by linarith⟩
  have hSlt : ∀ y ∈ S, y < φ + 2 * Real.pi / 3 := by
    intro y hy
    by_contra hge
    push Not at hge
    have h1 := hcos y hy.1 φ hφ
    have h2 := cos_le_neg_half (d := y - φ) (by linarith) (by linarith [hy.2.2])
    linarith
  set s := sSup S with hs
  have hle : ∀ y ∈ S, y ≤ s := fun y hy => le_csSup hSb hy
  have hs0 : φ ≤ s := hle φ hφS
  have hs1 : s ≤ φ + 2 * Real.pi / 3 := csSup_le ⟨φ, hφS⟩ fun y hy => (hSlt y hy).le
  have happrox : ∀ ε > 0, ∃ y ∈ S, s - ε < y := fun ε hε =>
    exists_lt_of_lt_csSup ⟨φ, hφS⟩ (by linarith)
  have habove : ∀ y, s < y → y ≤ s + Real.pi / 3 → y ∉ V := by
    intro y hy1 hy2 hyV
    have hyS : y ∈ S := ⟨hyV, by linarith, by linarith⟩
    linarith [hle y hyS]
  refine ⟨s, ?_, habove _ (by linarith) (by linarith), ?_, ?_, ?_⟩
  · intro hsV
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV s hsV
    set δ := min (ε / 2) (Real.pi / 3)
    have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ1 : δ ≤ ε / 2 := min_le_left _ _
    have hδ2 : δ ≤ Real.pi / 3 := min_le_right _ _
    apply habove (s + δ) (by linarith) (by linarith)
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith
  · intro h
    obtain ⟨y, hyS, hy⟩ := happrox (Real.pi / 3) (by linarith)
    have h1 := hcos _ h y hyS.1
    have h2 := cos_le_neg_half (d := s + 2 * Real.pi / 3 - y) (by linarith [hle y hyS])
      (by linarith)
    linarith
  · intro h
    obtain ⟨y, hyS, hy⟩ := happrox x hx0
    have h1 := hcos _ h y hyS.1
    have h2 := cos_le_neg_half (d := s + (4 * Real.pi / 3 - x) - y)
      (by linarith [hle y hyS]) (by linarith)
    linarith
  · intro h
    have hq : s - 2 * Real.pi / 3 ∈ V := by
      have := hper _ h
      rwa [show s + 4 * Real.pi / 3 - 2 * Real.pi = s - 2 * Real.pi / 3 by ring] at this
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV _ hq
    set δ := min (ε / 2) (Real.pi / 3)
    have hδ0 : 0 < δ := lt_min (by linarith) (by linarith)
    have hδ1 : δ ≤ ε / 2 := min_le_left _ _
    have hδ2 : δ ≤ Real.pi / 3 := min_le_right _ _
    have hqδ : s - 2 * Real.pi / 3 - δ ∈ V := by
      apply hball
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith
    obtain ⟨y, hyS, hy⟩ := happrox δ hδ0
    have h1 := hcos y hyS.1 _ hqδ
    have h2 := cos_le_neg_half (d := y - (s - 2 * Real.pi / 3 - δ)) (by linarith)
      (by linarith [hle y hyS])
    linarith

/-! ## Pigeonhole: ten visits by three robots -/

/-- Pigeonhole for three robots and five points: if for every column `k : Fin 5` there are two distinct rows `i ≠ j` with `V i k` and `V j k`, then some robot `i` satisfies `V i k` for every `k` except possibly one excluded index `k0`. -/
theorem exists_robot_four {V : Fin 3 → Fin 5 → Prop}
    (h : ∀ k, ∃ i j, i ≠ j ∧ V i k ∧ V j k) : ∃ i k0, ∀ k, k ≠ k0 → V i k := by
  classical
  by_contra hcon
  push Not at hcon
  have hd : ∀ i i' k, ¬ V i k → ¬ V i' k → i = i' := by
    intro i i' k h1 h2
    obtain ⟨j, j', hjj, hj, hj'⟩ := h k
    have a1 : j ≠ i := fun e => h1 (e ▸ hj)
    have a2 : j ≠ i' := fun e => h2 (e ▸ hj)
    have a3 : j' ≠ i := fun e => h1 (e ▸ hj')
    have a4 : j' ≠ i' := fun e => h2 (e ▸ hj')
    by_contra hii
    have b1 := Fin.val_ne_of_ne a1
    have b2 := Fin.val_ne_of_ne a2
    have b3 := Fin.val_ne_of_ne a3
    have b4 := Fin.val_ne_of_ne a4
    have b5 := Fin.val_ne_of_ne hii
    have b6 := Fin.val_ne_of_ne hjj
    have := i.isLt; have := i'.isLt; have := j.isLt; have := j'.isLt
    omega
  let N : Fin 3 → Finset (Fin 5) := fun i => Finset.univ.filter fun k => ¬ V i k
  have hN : ∀ i, 2 ≤ (N i).card := by
    intro i
    obtain ⟨k, -, hk⟩ := hcon i 0
    obtain ⟨k', hk', hk'V⟩ := hcon i k
    have : 1 < (N i).card := Finset.one_lt_card.mpr
      ⟨k', by simp [N, hk'V], k, by simp [N, hk], hk'⟩
    omega
  have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin 3)), ∀ i' ∈ (Finset.univ : Finset (Fin 3)),
      i ≠ i' → Disjoint (N i) (N i') := by
    intro i _ i' _ hii
    rw [Finset.disjoint_left]
    intro k hk hk'
    simp only [N, Finset.mem_filter, Finset.mem_univ, true_and] at hk hk'
    exact hii (hd i i' k hk hk')
  have hcard := Finset.card_biUnion hdisj
  have hle : (Finset.univ.biUnion N).card ≤ 5 := by
    simpa using Finset.card_le_univ (Finset.univ.biUnion N)
  rw [hcard, Fin.sum_univ_three] at hle
  have := hN 0; have := hN 1; have := hN 2
  omega

/-! ## One robot through four points -/

/-- Pure order arithmetic for four visit times `τ1, τ2, τ3, τ4`. Each `τi` is at least `1` and at most `t`; each pairwise lower bound `dij` is positive and at most `|τi - τj|`; and `L` is at most each of the twelve sums `q1`–`q12`, one for each ordering of the four indices, of its three consecutive pairwise distances. Hence the first visit is at time at least `1` and the visits span at least `L`, so `1 + L ≤ t`. -/
theorem four_bound {t τ1 τ2 τ3 τ4 d12 d13 d14 d23 d24 d34 L : ℝ}
    (h1 : 1 ≤ τ1) (h2 : 1 ≤ τ2) (h3 : 1 ≤ τ3) (h4 : 1 ≤ τ4)
    (t1 : τ1 ≤ t) (t2 : τ2 ≤ t) (t3 : τ3 ≤ t) (t4 : τ4 ≤ t)
    (e12 : d12 ≤ |τ1 - τ2|) (e13 : d13 ≤ |τ1 - τ3|) (e14 : d14 ≤ |τ1 - τ4|)
    (e23 : d23 ≤ |τ2 - τ3|) (e24 : d24 ≤ |τ2 - τ4|) (e34 : d34 ≤ |τ3 - τ4|)
    (p12 : 0 < d12) (p13 : 0 < d13) (p14 : 0 < d14) (p23 : 0 < d23) (p24 : 0 < d24)
    (p34 : 0 < d34)
    (q1 : L ≤ d12 + d23 + d34) (q2 : L ≤ d12 + d24 + d34) (q3 : L ≤ d13 + d23 + d24)
    (q4 : L ≤ d13 + d34 + d24) (q5 : L ≤ d14 + d24 + d23) (q6 : L ≤ d14 + d34 + d23)
    (q7 : L ≤ d12 + d13 + d34) (q8 : L ≤ d12 + d14 + d34) (q9 : L ≤ d23 + d13 + d14)
    (q10 : L ≤ d24 + d14 + d13) (q11 : L ≤ d13 + d12 + d24) (q12 : L ≤ d23 + d12 + d14) :
    1 + L ≤ t := by
  rcases le_abs.mp e12 with e12 | e12 <;> rcases le_abs.mp e13 with e13 | e13 <;>
    rcases le_abs.mp e14 with e14 | e14 <;> rcases le_abs.mp e23 with e23 | e23 <;>
    rcases le_abs.mp e24 with e24 | e24 <;> rcases le_abs.mp e34 with e34 | e34 <;>
    linarith

/-- A unit-speed path `γ` starting at `0` visits four unit-norm points `q1, q2, q3, q4` at times in `[0, t]`. The pairwise lower bounds `dij` satisfy `dij ≤ dist qi qj` and are positive, and `L` is at most each of the twelve consecutive-pair sums `q1q12` for the orderings of the four points. Each visit to a unit-norm point takes time at least `1`, and `speed_dist_le` transfers the distance bounds to the visit times, so `four_bound` gives `1 + L ≤ t`. -/
theorem visit_four {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (h0 : γ 0 = 0) (hγ : SpeedBounded 1 γ)
    {t : ℝ} {q1 q2 q3 q4 : EuclideanSpace ℝ (Fin 2)}
    (n1 : ‖q1‖ = 1) (n2 : ‖q2‖ = 1) (n3 : ‖q3‖ = 1) (n4 : ‖q4‖ = 1)
    (v1 : ∃ s, 0 ≤ s ∧ s ≤ t ∧ γ s = q1) (v2 : ∃ s, 0 ≤ s ∧ s ≤ t ∧ γ s = q2)
    (v3 : ∃ s, 0 ≤ s ∧ s ≤ t ∧ γ s = q3) (v4 : ∃ s, 0 ≤ s ∧ s ≤ t ∧ γ s = q4)
    {d12 d13 d14 d23 d24 d34 L : ℝ}
    (e12 : d12 ≤ dist q1 q2) (e13 : d13 ≤ dist q1 q3) (e14 : d14 ≤ dist q1 q4)
    (e23 : d23 ≤ dist q2 q3) (e24 : d24 ≤ dist q2 q4) (e34 : d34 ≤ dist q3 q4)
    (p12 : 0 < d12) (p13 : 0 < d13) (p14 : 0 < d14) (p23 : 0 < d23) (p24 : 0 < d24)
    (p34 : 0 < d34)
    (q1' : L ≤ d12 + d23 + d34) (q2' : L ≤ d12 + d24 + d34) (q3' : L ≤ d13 + d23 + d24)
    (q4' : L ≤ d13 + d34 + d24) (q5' : L ≤ d14 + d24 + d23) (q6' : L ≤ d14 + d34 + d23)
    (q7' : L ≤ d12 + d13 + d34) (q8' : L ≤ d12 + d14 + d34) (q9' : L ≤ d23 + d13 + d14)
    (q10' : L ≤ d24 + d14 + d13) (q11' : L ≤ d13 + d12 + d24) (q12' : L ≤ d23 + d12 + d14) :
    1 + L ≤ t := by
  obtain ⟨τ1, a1, b1, c1⟩ := v1
  obtain ⟨τ2, a2, b2, c2⟩ := v2
  obtain ⟨τ3, a3, b3, c3⟩ := v3
  obtain ⟨τ4, a4, b4, c4⟩ := v4
  have hone : ∀ {τ : ℝ} {q : EuclideanSpace ℝ (Fin 2)}, 0 ≤ τ → γ τ = q → ‖q‖ = 1 → 1 ≤ τ := by
    intro τ q hτ hq hn
    have := speed_dist_le hγ hτ le_rfl
    rw [h0, hq, dist_zero_right, hn, sub_zero, abs_of_nonneg hτ] at this
    exact this
  have hd : ∀ {τ τ' : ℝ} {q q' : EuclideanSpace ℝ (Fin 2)} {d : ℝ}, 0 ≤ τ → 0 ≤ τ' →
      γ τ = q → γ τ' = q' → d ≤ dist q q' → d ≤ |τ - τ'| := by
    intro τ τ' q q' d hτ hτ' hq hq' hdq
    rw [← hq, ← hq'] at hdq
    exact hdq.trans (speed_dist_le hγ hτ hτ')
  exact four_bound (hone a1 c1 n1) (hone a2 c2 n2) (hone a3 c3 n3) (hone a4 c4 n4) b1 b2 b3 b4
    (hd a1 a2 c1 c2 e12) (hd a1 a3 c1 c3 e13) (hd a1 a4 c1 c4 e14) (hd a2 a3 c2 c3 e23)
    (hd a2 a4 c2 c4 e24) (hd a3 a4 c3 c4 e34) p12 p13 p14 p23 p24 p34
    q1' q2' q3' q4' q5' q6' q7' q8' q9' q10' q11' q12'

/-! ## The five points and their chords -/

/-- The angle `x` with `cos x = 71/98`, i.e. `sin (x/2) = 3√3/14` ([Czyzowicz2017Faulty]
p. 171: `x = 4 arctan (1/(3√3))`). -/
noncomputable def xAng : ℝ := Real.arccos (71 / 98)

/-- The unit of the chords, `√3/98`. -/
noncomputable def cU : ℝ := Real.sqrt 3 / 98

/-- `Real.sqrt 3 * Real.sqrt 3 = 3`. -/
theorem sqrt3_mul : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

/-- The chord unit `cU = Real.sqrt 3 / 98` is positive. -/
theorem cU_pos : 0 < cU := by unfold cU; positivity

/-- `Real.cos xAng = 71 / 98`, by the definition of `xAng` as `Real.arccos (71 / 98)`. -/
theorem cos_xAng : Real.cos xAng = 71 / 98 := by
  unfold xAng; rw [Real.cos_arccos (by norm_num) (by norm_num)]

/-- `Real.sin xAng = 39 * Real.sqrt 3 / 98`: the nonnegative square root of `1 - (71 / 98)^2`, since `xAng` lies in `[0, Real.pi]`. -/
theorem sin_xAng : Real.sin xAng = 39 * Real.sqrt 3 / 98 := by
  unfold xAng
  rw [Real.sin_arccos, show (1 : ℝ) - (71 / 98) ^ 2 = (39 / 98) ^ 2 * 3 by norm_num,
    Real.sqrt_mul' _ (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

/-- `0 < xAng`: `71 / 98 < 1`, so `Real.arccos (71 / 98)` is positive. -/
theorem xAng_pos : 0 < xAng := by unfold xAng; exact Real.arccos_pos.mpr (by norm_num)

/-- `xAng ≤ Real.pi / 3`: since `Real.cos xAng = 71 / 98 > 1 / 2 = Real.cos (Real.pi / 3)` and cosine is strictly decreasing on `[0, Real.pi]`. -/
theorem xAng_le : xAng ≤ Real.pi / 3 := by
  by_contra h
  push Not at h
  have h1 := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos])
    (Real.arccos_le_pi _) h
  rw [Real.cos_pi_div_three] at h1
  have h2 := cos_xAng
  unfold xAng at h2
  linarith

/-- The cosine of `2 * Real.pi / 3` is `-1 / 2`. -/
theorem cos_23 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]; norm_num

/-- The sine of `2 * Real.pi / 3` is `Real.sqrt 3 / 2`. -/
theorem sin_23 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
    Real.sin_pi_div_three]

/-- The cosine of `4 * Real.pi / 3` is `-1 / 2`. -/
theorem cos_43 : Real.cos (4 * Real.pi / 3) = -1 / 2 := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.cos_add_pi,
    Real.cos_pi_div_three]; norm_num

/-- The sine of `4 * Real.pi / 3` is `-(Real.sqrt 3 / 2)`. -/
theorem sin_43 : Real.sin (4 * Real.pi / 3) = -(Real.sqrt 3 / 2) := by
  rw [show 4 * Real.pi / 3 = Real.pi / 3 + Real.pi by ring, Real.sin_add_pi,
    Real.sin_pi_div_three]

/-- The cosine of the difference `2 * Real.pi / 3 - xAng` is `23 / 98`, computed from `cos_23`, `sin_23`, `cos_xAng` and `sin_xAng`. -/
theorem cos_23x : Real.cos (2 * Real.pi / 3 - xAng) = 23 / 98 := by
  rw [Real.cos_sub, cos_23, sin_23, cos_xAng, sin_xAng]
  linear_combination (39 / 196) * sqrt3_mul

/-- The cosine of the difference `4 * Real.pi / 3 - xAng` is `-47 / 49`, computed from `cos_43`, `sin_43`, `cos_xAng` and `sin_xAng`. -/
theorem cos_43x : Real.cos (4 * Real.pi / 3 - xAng) = -47 / 49 := by
  rw [Real.cos_sub, cos_43, sin_43, cos_xAng, sin_xAng]
  linear_combination (-39 / 196) * sqrt3_mul

/-- The cosine of `4 * Real.pi / 3 - 2 * xAng` is `-4273 / 4802`, computed from `cos_43`, `sin_43`, `cos_xAng`, `sin_xAng` and the double-angle formulas. -/
theorem cos_43xx : Real.cos (4 * Real.pi / 3 - 2 * xAng) = -4273 / 4802 := by
  rw [Real.cos_sub, cos_43, sin_43, Real.cos_two_mul, Real.sin_two_mul, cos_xAng, sin_xAng]
  linear_combination (-2769 / 9604) * sqrt3_mul

/-- A chord of the unit circle across the angle `d`, bounded below by `n` units `√3/98`. -/
theorem chord {a b d n : ℝ} (hn : 0 ≤ n) (hd : b - a = d)
    (h : n ^ 2 * 3 / 9604 ≤ 2 - 2 * Real.cos d) :
    n * cU ≤ dist (EvacuationDisk.circlePoint a) (EvacuationDisk.circlePoint b) := by
  have hsq := EvacuationDisk.dist_circlePoint_sq a b
  rw [show a - b = -d by linarith, Real.cos_neg] at hsq
  have hc : (n * cU) ^ 2 = n ^ 2 * 3 / 9604 := by
    unfold cU; rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring
  have h0 := dist_nonneg (x := EvacuationDisk.circlePoint a) (y := EvacuationDisk.circlePoint b)
  have h1 : 0 ≤ n * cU := mul_nonneg hn cU_pos.le
  nlinarith

/-- For every angle `θ : ℝ`, the point `EvacuationDisk.circlePoint θ` lies on the unit circle, so its norm is `1`. -/
theorem norm_circlePoint (θ : ℝ) : ‖EvacuationDisk.circlePoint θ‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (EvacuationDisk.circlePoint_mem_sphere θ)

/-- The five points `A, D, C, E, B` of [Czyzowicz2017Faulty] p. 171, from the angle `s`. -/
noncomputable def fivePts (s : ℝ) : Fin 5 → EuclideanSpace ℝ (Fin 2) :=
  ![EvacuationDisk.circlePoint s, EvacuationDisk.circlePoint (s + xAng), EvacuationDisk.circlePoint (s + 2 * Real.pi / 3),
    EvacuationDisk.circlePoint (s + (4 * Real.pi / 3 - xAng)), EvacuationDisk.circlePoint (s + 4 * Real.pi / 3)]

/-- For every base angle `s : ℝ` and every index `k : Fin 5`, the point `fivePts s k` lies on the unit circle, so its norm is `1`. -/
theorem norm_fivePts (s : ℝ) (k : Fin 5) : ‖fivePts s k‖ = 1 := by
  fin_cases k <;> exact norm_circlePoint _

/-- The first two points of `fivePts s`, at angles `s` and `s + xAng`, are at distance at least `42 * cU` apart. -/
theorem ch01 (s : ℝ) : 42 * cU ≤ dist (fivePts s 0) (fivePts s 1) :=
  chord (d := xAng) (by norm_num) (by simp) (by rw [cos_xAng]; norm_num)
/-- The first and third points of `fivePts s`, at angles `s` and `s + 2 * Real.pi / 3`, are at distance at least `98 * cU` apart. -/
theorem ch02 (s : ℝ) : 98 * cU ≤ dist (fivePts s 0) (fivePts s 2) :=
  chord (d := 2 * Real.pi / 3) (by norm_num) (by simp) (by rw [cos_23]; norm_num)
/-- The first and fourth points of `fivePts s`, at angles `s` and `s + (4 * Real.pi / 3 - xAng)`, are at distance at least `112 * cU` apart. -/
theorem ch03 (s : ℝ) : 112 * cU ≤ dist (fivePts s 0) (fivePts s 3) :=
  chord (d := 4 * Real.pi / 3 - xAng) (by norm_num) (by simp)
    (by rw [cos_43x]; norm_num)
theorem ch04 (s : ℝ) : 98 * cU ≤ dist (fivePts s 0) (fivePts s 4) :=
  chord (d := 4 * Real.pi / 3) (by norm_num) (by simp) (by rw [cos_43]; norm_num)
theorem ch12 (s : ℝ) : 70 * cU ≤ dist (fivePts s 1) (fivePts s 2) :=
  chord (d := 2 * Real.pi / 3 - xAng) (by norm_num) (by simp)
    (by rw [cos_23x]; norm_num)
theorem ch13 (s : ℝ) : 110 * cU ≤ dist (fivePts s 1) (fivePts s 3) :=
  chord (d := 4 * Real.pi / 3 - 2 * xAng) (by norm_num) (by simp; ring)
    (by rw [cos_43xx]; norm_num)
theorem ch14 (s : ℝ) : 112 * cU ≤ dist (fivePts s 1) (fivePts s 4) :=
  chord (d := 4 * Real.pi / 3 - xAng) (by norm_num) (by simp)
    (by rw [cos_43x]; norm_num)
theorem ch23 (s : ℝ) : 70 * cU ≤ dist (fivePts s 2) (fivePts s 3) :=
  chord (d := 2 * Real.pi / 3 - xAng) (by norm_num) (by simp; ring)
    (by rw [cos_23x]; norm_num)
theorem ch24 (s : ℝ) : 98 * cU ≤ dist (fivePts s 2) (fivePts s 4) :=
  chord (d := 2 * Real.pi / 3) (by norm_num) (by simp; ring)
    (by rw [cos_23]; norm_num)
theorem ch34 (s : ℝ) : 42 * cU ≤ dist (fivePts s 3) (fivePts s 4) :=
  chord (d := xAng) (by norm_num) (by simp) (by rw [cos_xAng]; norm_num)


theorem circlePoint_sub_two_pi (θ : ℝ) : EvacuationDisk.circlePoint (θ - 2 * Real.pi) = EvacuationDisk.circlePoint θ := by
  unfold EvacuationDisk.circlePoint
  simp [Real.cos_sub_two_pi, Real.sin_sub_two_pi]

theorem circlePoint_continuous : Continuous EvacuationDisk.circlePoint := by
  refine (LipschitzWith.of_dist_le_mul fun a b => ?_).continuous (K := 1)
  rw [NNReal.coe_one, one_mul, Real.dist_eq]
  exact EvacuationDisk.dist_circlePoint_le a b

theorem exists_pair_of_not {γ : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    {a : EuclideanSpace ℝ (Fin 2)} (h : ¬ VisitedByAtMostOne γ t a) :
    ∃ i j, i ≠ j ∧ (∃ s, 0 ≤ s ∧ s ≤ t ∧ γ i s = a) ∧ (∃ s, 0 ≤ s ∧ s ≤ t ∧ γ j s = a) := by
  unfold VisitedByAtMostOne at h
  push Not at h
  obtain ⟨i, j, h1, h2, h3⟩ := h
  exact ⟨i, j, h3, h1, h2⟩

/-- **[Czyzowicz2017Faulty] Lemma 4**: property `P(1 + 13√3/7)` holds. -/
theorem propertyP_lemma4 : PropertyP (1 + 13 * Real.sqrt 3 / 7) := by
  intro γ h0 hγ t ht0 htT
  by_contra H
  push Not at H
  set V : Set ℝ := {θ | VisitedByAtMostOne γ t (EvacuationDisk.circlePoint θ)} with hVdef
  have hVo : IsOpen V :=
    (isOpen_visitedByAtMostOne γ hγ t).preimage circlePoint_continuous
  have hper : ∀ θ ∈ V, θ - 2 * Real.pi ∈ V := by
    intro θ hθ
    change VisitedByAtMostOne γ t (EvacuationDisk.circlePoint (θ - 2 * Real.pi))
    rw [circlePoint_sub_two_pi]; exact hθ
  have hcos : ∀ θ ∈ V, ∀ ψ ∈ V, -1 / 2 < Real.cos (θ - ψ) := by
    intro θ hθ ψ hψ
    by_contra hc
    push Not at hc
    have hsq := EvacuationDisk.dist_circlePoint_sq θ ψ
    have h3 : Real.sqrt 3 ≤ dist (EvacuationDisk.circlePoint θ) (EvacuationDisk.circlePoint ψ) := by
      rw [← Real.sqrt_sq dist_nonneg]
      exact Real.sqrt_le_sqrt (by rw [hsq]; linarith)
    exact H _ _ (norm_circlePoint θ) (norm_circlePoint ψ) h3 hθ hψ
  obtain ⟨s, hA, hD, hC, hE, hB⟩ := exists_avoid V hVo hper hcos xAng_pos xAng_le
  have hpair : ∀ k : Fin 5, ∃ i j, i ≠ j ∧ (∃ τ, 0 ≤ τ ∧ τ ≤ t ∧ γ i τ = fivePts s k) ∧
      (∃ τ, 0 ≤ τ ∧ τ ≤ t ∧ γ j τ = fivePts s k) := by
    intro k
    fin_cases k
    · exact exists_pair_of_not hA
    · exact exists_pair_of_not hD
    · exact exists_pair_of_not hC
    · exact exists_pair_of_not hE
    · exact exists_pair_of_not hB
  obtain ⟨i, k0, hv⟩ := exists_robot_four (V := fun i k =>
    ∃ τ, 0 ≤ τ ∧ τ ≤ t ∧ γ i τ = fivePts s k) hpair
  have hc := cU_pos
  have hT : 1 + 182 * cU ≤ t := by
    have n := norm_fivePts s
    fin_cases k0
    · refine visit_four (h0 i) (hγ i) (n 1) (n 2) (n 3) (n 4) (hv 1 (by decide))
        (hv 2 (by decide)) (hv 3 (by decide)) (hv 4 (by decide))
        (ch12 s) (ch13 s) (ch14 s) (ch23 s) (ch24 s) (ch34 s) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith
    · refine visit_four (h0 i) (hγ i) (n 0) (n 2) (n 3) (n 4) (hv 0 (by decide))
        (hv 2 (by decide)) (hv 3 (by decide)) (hv 4 (by decide))
        (ch02 s) (ch03 s) (ch04 s) (ch23 s) (ch24 s) (ch34 s) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith
    · refine visit_four (h0 i) (hγ i) (n 0) (n 1) (n 3) (n 4) (hv 0 (by decide))
        (hv 1 (by decide)) (hv 3 (by decide)) (hv 4 (by decide))
        (ch01 s) (ch03 s) (ch04 s) (ch13 s) (ch14 s) (ch34 s) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith
    · refine visit_four (h0 i) (hγ i) (n 0) (n 1) (n 2) (n 4) (hv 0 (by decide))
        (hv 1 (by decide)) (hv 2 (by decide)) (hv 4 (by decide))
        (ch01 s) (ch02 s) (ch04 s) (ch12 s) (ch14 s) (ch24 s) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith
    · refine visit_four (h0 i) (hγ i) (n 0) (n 1) (n 2) (n 3) (hv 0 (by decide))
        (hv 1 (by decide)) (hv 2 (by decide)) (hv 3 (by decide))
        (ch01 s) (ch02 s) (ch03 s) (ch12 s) (ch13 s) (ch23 s) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        ?_ ?_ ?_ ?_ ?_ ?_ <;> linarith
  have : 182 * cU = 13 * Real.sqrt 3 / 7 := by unfold cU; ring
  linarith

end MobilityMatters.Survey.Evacuation.Lemmas.DiskThreeByzantineLemma4

module

public import MobilityMatters.Survey.Convergence.LimitedSsyncModel
public import MobilityMatters.Plane.SmallestDisk
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Convergence, variant `limited_ssync`: every initial visibility group converges (hub task 6474)

[Ando1999Convergence]: H. Ando, Y. Oasa, I. Suzuki, M. Yamashita, *Distributed memoryless point
convergence algorithm for mobile robots with limited visibility*, IEEE Trans. Robotics and
Automation 15(5), 1999, pp. 818-828.  The rows are over the hand-written model
`model_limited_ssync` (`Survey/Convergence/LimitedSsyncModel.lean`, hub task 370).

| source | Lean name | status |
|---|---|---|
| Theorem 1 p. 822, as the survey's row (some program with 0 colours solves every instance) | `obligation_Ando1999Convergence_limited_ssync_0` | PROVED (for an own rule, see below) |
| survey optimality, colours | `obligation_optimal_colours_limited_ssync` | PROVED (the lower half `0 ≤ colours` is trivial) |
| Lemma 2 p. 821, robots that see each other keep seeing each other | `edge_kept` | PROVED (for the own rule) |
| p. 821, from some time on no groups merge | in `groups_converge` | PROVED |
| Lemma 3 p. 821, the convex hull of a group never grows | `HalfwayRun.ball`, `HalfwayRun.halfplane` | PROVED in the form used (disks and half-planes are kept, own rule) |
| Lemmas 4 and 5 p. 821, the hull converges to a point | `HalfwayRun.converges` | PROVED by another argument (own rule) |
| the paper's step `MOVE = min(GOAL, LIMIT, σ)`, pp. 820-821 | none | NOT FORMALISED |

**Program** (`dest`, `prog`).  A robot goes to the midpoint of its own point and the centre of the
smallest enclosing disk of the points it sees, its own included.  No colour, no memory.

**Proof.**
* `centre_near`, `edge_kept`: the centre is within `1` of every robot seen, so halfway moves lose no
  visibility edge, whichever robots are active.
* `dest_frame`: in every frame the rule is a halfway move in the plane (`Halfway`).
* `groups_converge`: the visibility graph only grows, so it is constant from some time `T` on.  A
  group of the start lies in one connected component of that final graph, and the robots of the
  component see only one another.
* `HalfwayRun.exists_vertex`: a limit point `v` of the robots farthest from the origin.  The *depth*
  of a robot is its distance below the tangent at `v` (scaled by `‖v‖`, shifted by `ε`).  At every
  time some robot has depth at most `ε`, and a robot of small depth is near `v`
  (`dist_sq_le_depth`).
* `gain_le_depth`: an active robot with a neighbour of depth `b` gets depth at least `gain v b`.
* `no_lasting_gap`: on a connected graph, under any fair schedule (with no bound on the delays),
  there cannot at every time be both a robot of depth at most `a` and one of depth at least `b`,
  when `a` is small enough for `b`.  In `gap_counter` a gap in the depths is followed backwards in
  time: in every epoch it breaks, and then the number of connected pieces of the far robots goes
  up, or it does not go down and the number of near robots goes up.
* So the robots of the component are all near `v` at some time, and stay there.

**Declared deviations.**
* The rule is an own rule.  The robots of [Ando1999Convergence] move towards the same centre, but
  over the distance `min(GOAL, LIMIT, σ)`, not over half of the distance.  The row asserts that a
  program exists; the correctness of the paper's step length is not proved here.
* The bound `σ` on the length of a move (p. 819, p. 821) is not in the model.  A move of the own rule
  has length at most `1/2`, in units of `V`.
* The frames may change at every activation, reflections included (engine finding
  PE-frames-per-activation): the row is stronger than the theorem in this respect.
* Several robots may start on one point (PE1), and a robot does not see multiplicities.
* `V` is known and is the unit of distance.  Time `finite` is solvability: convergence has no
  finite completion time, and no rate is claimed.
-/

namespace MobilityMatters.Survey.Convergence.RowsLimitedSsyncAndo

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Survey.Convergence.LimitedSsyncModel
open MobilityMatters.Plane (P Frame Config PlaneAdv visiblePositions visibleRobots)
open MobilityMatters.Survey.UniformCircleFormation.AsyncCircle (IsSED center radius isSED_center
  isSED_frame)

/-! ## Counting the connected pieces outside a set of robots -/

section Pieces

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The number of connected pieces of the graph induced on the set `B`. -/
noncomputable def pieces (B : Set V) : ℕ := Nat.card (G.induce B).ConnectedComponent

/-- The induced graph on `B` has at most one connected piece per robot: `pieces G B`
counts the connected components of `G.induce B`, each piece contains at least one
vertex of `B`, and `B ⊆ V`, so the count is at most `Fintype.card V`. No hypothesis
on `G` or on `B` is needed. -/
theorem pieces_le (B : Set V) : pieces G B ≤ Fintype.card V := by
  classical
  have h1 : pieces G B ≤ Nat.card B :=
    Nat.card_le_card_of_surjective (G.induce B).connectedComponentMk Quot.mk_surjective
  have h2 : Nat.card B ≤ Nat.card V :=
    Nat.card_le_card_of_injective (Subtype.val : B → V) Subtype.val_injective
  rw [Nat.card_eq_fintype_card (α := V)] at h2
  exact h1.trans h2

/-- Removing robots that are all linked to a remaining one does not lower the number of pieces. -/
theorem pieces_mono {B B' : Set V} (hs : B' ⊆ B)
    (h : ∀ l (hl : l ∈ B), ∃ k, ∃ hk : k ∈ B', (G.induce B).Reachable ⟨l, hl⟩ ⟨k, hs hk⟩) :
    pieces G B ≤ pieces G B' := by
  refine Nat.card_le_card_of_surjective
    (SimpleGraph.ConnectedComponent.map (SimpleGraph.induceHomOfLE G hs).toHom) ?_
  intro c
  induction c using SimpleGraph.ConnectedComponent.ind with
  | _ l =>
    obtain ⟨k, hk, hr⟩ := h l.1 l.2
    exact ⟨(G.induce B').connectedComponentMk ⟨k, hk⟩, SimpleGraph.ConnectedComponent.sound hr.symm⟩

/-- Adding robots that are not adjacent to the old ones raises the number of pieces. -/
theorem pieces_lt {B B' : Set V} (hs : B ⊆ B') {p : V} (hp : p ∈ B') (hpB : p ∉ B)
    (h : ∀ q ∈ B', q ∉ B → ∀ j ∈ B, ¬ G.Adj q j) : pieces G B < pieces G B' := by
  classical
  have key : ∀ x y : B', (G.induce B').Walk x y → ∀ hx : x.1 ∈ B, ∃ hy : y.1 ∈ B,
      (G.induce B).Reachable ⟨x.1, hx⟩ ⟨y.1, hy⟩ := by
    intro x y w
    induction w with
    | nil => exact fun hx => ⟨hx, SimpleGraph.Reachable.refl _⟩
    | @cons a b c hadj _ ih =>
      intro hx
      have hadj' : G.Adj a.1 b.1 := hadj
      have hb : b.1 ∈ B := by
        by_contra hb
        exact h b.1 b.2 hb a.1 hx hadj'.symm
      obtain ⟨hy, hr⟩ := ih hb
      refine ⟨hy, SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) hr⟩
      exact hadj'
  let f := SimpleGraph.ConnectedComponent.map (SimpleGraph.induceHomOfLE G hs).toHom
  have hinj : Function.Injective f := by
    intro c c'
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ x =>
      induction c' using SimpleGraph.ConnectedComponent.ind with
      | _ y =>
        intro he
        obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact he
        obtain ⟨_, hr⟩ := key _ _ w x.2
        exact SimpleGraph.ConnectedComponent.sound hr
  have hmiss : (G.induce B').connectedComponentMk ⟨p, hp⟩ ∉ Set.range f := by
    rintro ⟨c, hc⟩
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ x =>
      obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.exact hc
      obtain ⟨hy, _⟩ := key _ _ w x.2
      exact hpB hy
  let _ := Fintype.ofFinite (G.induce B).ConnectedComponent
  let _ := Fintype.ofFinite (G.induce B').ConnectedComponent
  unfold pieces
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_injective_of_notMem f hinj hmiss

end Pieces

/-! ## Depth runs: no lasting gap -/

section Gap

variable {V : Type*} [Fintype V]

/-- A **depth run** on the graph `G`: `d t i` is the depth of robot `i` at time `t`, and `act t i`
says that it is active.  An idle robot keeps its depth; no depth more than halves in a round; a new
depth is at most the largest depth in the neighbourhood; an active robot with a neighbour of depth
`b` gets depth at least `W b`; and every robot is active between `τ m` and `τ (m + 1)`. -/
structure DepthRun (G : SimpleGraph V) (W : ℝ → ℝ) (d : ℕ → V → ℝ) (act : ℕ → V → Prop)
    (τ : ℕ → ℕ) : Prop where
  idle : ∀ t i, ¬ act t i → d (t + 1) i = d t i
  half : ∀ t i, d t i ≤ 2 * d (t + 1) i
  upper : ∀ t i u, d t i ≤ u → (∀ j, G.Adj i j → d t j ≤ u) → d (t + 1) i ≤ u
  push : ∀ t i j b, act t i → G.Adj i j → 0 < b → b ≤ d t j → W b ≤ d (t + 1) i
  fair : ∀ m i, ∃ s, τ m ≤ s ∧ s < τ (m + 1) ∧ act s i

/-- Among `card V + 1` disjoint intervals one contains no value of `f`. -/
theorem ladder {y : ℕ → ℝ} (hy : StrictAnti y) (f : V → ℝ) :
    ∃ k ≤ Fintype.card V, ∀ i, f i ≤ y (k + 1) ∨ y k ≤ f i := by
  by_contra hn
  push Not at hn
  choose g hg1 hg2 using fun k : Fin (Fintype.card V + 1) => hn k.1 (Nat.lt_succ_iff.1 k.2)
  have hlt : ∀ a b, g a = g b → ¬ a < b := by
    intro a b hab hl
    have h1 := hg1 a
    have h2 := hg2 b
    have h3 : y b.1 ≤ y (a.1 + 1) := hy.antitone hl
    rw [hab] at h1
    linarith
  have hinj : Function.Injective g := fun a b hab =>
    le_antisymm (not_lt.1 (hlt b a hab.symm)) (not_lt.1 (hlt a b hab))
  have := Fintype.card_le_of_injective g hinj
  rw [Fintype.card_fin] at this
  omega

/-- **A gap leaves traces.**  If at a time after `m` epochs every depth is at most `a` (the robots
of `S`) or at least `b`, then the counter `pieces * (card V + 1) + card S` is at least `m` below
its largest value. -/
theorem gap_counter {G : SimpleGraph V} (hG : G.Connected) {W : ℝ → ℝ} (hW : ∀ b > 0, 0 < W b)
    (m : ℕ) : ∀ b : ℝ, 0 < b → ∃ a : ℝ, 0 < a ∧ a < b ∧ ∀ d act τ, DepthRun G W d act τ →
      (∀ s, (∃ i, d s i ≤ a) ∧ ∃ i, b ≤ d s i) → ∀ t, τ m ≤ t → ∀ S : Finset V,
      (∀ i ∈ S, d t i ≤ a) → (∀ i, i ∉ S → b ≤ d t i) →
      pieces G {i | i ∉ S} * (Fintype.card V + 1) + S.card + m ≤
        Fintype.card V * (Fintype.card V + 1) + Fintype.card V := by
  classical
  induction m with
  | zero =>
    intro b hb
    refine ⟨b / 2, by linarith, by linarith, fun d act τ _ _ t _ S _ _ => ?_⟩
    have h1 := Nat.mul_le_mul_right (Fintype.card V + 1) (pieces_le G {i | i ∉ S})
    have h2 := Finset.card_le_univ S
    omega
  | succ m ih =>
    choose! A hA0 hAb hA using ih
    have pos : ∀ b : ℝ, 0 < b → ∀ k, 0 < A^[k] b := by
      intro b hb k
      induction k with
      | zero => exact hb
      | succ k ih => rw [Function.iterate_succ_apply']; exact hA0 _ ih
    have anti : ∀ b : ℝ, 0 < b → StrictAnti fun k => A^[k] b := fun b hb =>
      strictAnti_nat_of_succ_lt fun k => by
        change A^[k + 1] b < A^[k] b
        rw [Function.iterate_succ_apply']; exact hAb _ (pos b hb k)
    intro b hb
    obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card V := ⟨_, rfl⟩
    obtain ⟨bm, hbm⟩ : ∃ bm, bm = A^[N + 1] b := ⟨_, rfl⟩
    have hbm0 : 0 < bm := hbm ▸ pos b hb _
    have hbmb : bm < b := hbm ▸ anti b hb (Nat.succ_pos N)
    have hWb := hW bm hbm0
    obtain ⟨ap, hap⟩ : ∃ ap, ap = min (W bm) bm / 4 := ⟨_, rfl⟩
    have hap0 : 0 < ap := by rw [hap]; have := lt_min hWb hbm0; linarith
    have hapW : ap < W bm := by have := min_le_left (W bm) bm; linarith
    have hapb : 2 * ap ≤ bm := by have := min_le_right (W bm) bm; linarith
    obtain ⟨a, ha⟩ : ∃ a, a = A^[N + 1] ap / 2 := ⟨_, rfl⟩
    have ha0 : 0 < a := by have := pos ap hap0 (N + 1); linarith
    have haap : 2 * a < ap := by
      have : A^[N + 1] ap < ap := anti ap hap0 (Nat.succ_pos N)
      linarith
    refine ⟨a, ha0, by linarith, fun d act τ hr hex t ht S hS hSc => ?_⟩
    rw [← hN]
    obtain ⟨i0, hi0⟩ := (hex t).1
    obtain ⟨j0, hj0⟩ := (hex t).2
    have hi0S : i0 ∈ S := by
      by_contra h
      have := hSc i0 h
      linarith
    have hj0S : j0 ∉ S := fun h => by
      have := hS j0 h
      linarith
    have hfair := hr.fair m
    let Q : ℕ → Prop := fun s => (∀ i ∈ S, d s i ≤ ap) ∧ ∀ i, i ∉ S → bm ≤ d s i
    have hQt : Q t := ⟨fun i hi => by have := hS i hi; linarith,
      fun i hi => by have := hSc i hi; linarith⟩
    have hτ : τ m ≤ t := by
      obtain ⟨s, h1, h2, -⟩ := hfair i0
      omega
    by_cases hall : ∀ s, τ m ≤ s → s ≤ t → Q s
    · -- the gap lasted a whole epoch: a robot on its boundary was active
      exfalso
      obtain ⟨w⟩ := hG.preconnected i0 j0
      obtain ⟨e, -, h1, h2⟩ := w.exists_boundary_dart (S : Set V) (by simpa using hi0S)
        (by simpa using hj0S)
      have h1' : e.fst ∈ S := by simpa using h1
      have h2' : e.snd ∉ S := by simpa using h2
      obtain ⟨s, hs1, hs2, hact⟩ := hfair e.fst
      have h3 := hr.push s e.fst e.snd bm hact e.adj hbm0 ((hall s hs1 (by omega)).2 _ h2')
      have h4 := (hall (s + 1) (by omega) (by omega)).1 _ h1'
      linarith
    -- the last time before `t` at which the gap was not there
    obtain ⟨s0, hs1, hs2, hs3, hs4⟩ : ∃ s0, τ m ≤ s0 ∧ s0 < t ∧ ¬ Q s0 ∧
        ∀ s, s0 < s → s ≤ t → Q s := by
      push Not at hall
      obtain ⟨s, h1, h2, h3⟩ := hall
      have hsp := Nat.findGreatest_spec (P := fun s => τ m ≤ s ∧ ¬ Q s) h2 ⟨h1, h3⟩
      refine ⟨_, hsp.1, lt_of_le_of_ne (Nat.findGreatest_le t) ?_, hsp.2, fun u hu1 hu2 => ?_⟩
      · intro he
        have := hsp.2
        rw [he] at this
        exact this hQt
      · by_contra hu3
        exact Nat.findGreatest_is_greatest hu1 hu2 ⟨hsp.1.trans hu1.le, hu3⟩
    have hS2 : ∀ i ∈ S, d s0 i ≤ 2 * ap := fun i hi => by
      have h1 := hr.half s0 i
      have h2 := (hs4 (s0 + 1) (by omega) (by omega)).1 i hi
      linarith
    by_cases hl : ∃ l, l ∉ S ∧ d s0 l < bm
    · -- some robot outside `S` was close: more robots were close at `s0`
      obtain ⟨l0, hl0, hl0'⟩ := hl
      obtain ⟨k, hk, hkf⟩ := ladder (anti b hb) (d s0)
      rw [← hN] at hk
      have hb'0 := pos b hb k
      have hb'b : A^[k] b ≤ b := (anti b hb).antitone (Nat.zero_le k)
      have ha'bm : bm ≤ A^[k + 1] b := hbm ▸ (anti b hb).antitone (by omega : k + 1 ≤ N + 1)
      rw [Function.iterate_succ_apply'] at hkf ha'bm
      generalize A^[k] b = b' at hkf hb'0 hb'b ha'bm
      have ha'b := hAb b' hb'0
      have hrec := hA b' hb'0 d act τ hr (fun s => by
        obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hex s
        exact ⟨⟨i, by linarith⟩, ⟨j, by linarith⟩⟩) s0 hs1
        (Finset.univ.filter fun i => d s0 i ≤ A b') (fun i hi => (Finset.mem_filter.1 hi).2)
        (fun i hi => (hkf i).resolve_left fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
      generalize hS' : (Finset.univ.filter fun i => d s0 i ≤ A b') = S' at hrec
      have hmem : ∀ i, i ∈ S' ↔ d s0 i ≤ A b' := fun i => by rw [← hS']; simp
      have hsub : S ⊆ S' := fun i hi => (hmem i).2 (by have := hS2 i hi; linarith)
      have hcard : S.card < S'.card :=
        Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2
          ⟨l0, (hmem l0).2 (by linarith), hl0⟩)
      have hBs : {i | i ∉ S'} ⊆ {i | i ∉ S} := fun i hi h => hi (hsub h)
      have reach : ∀ u, s0 ≤ u → u ≤ t → ∀ l (hl : l ∈ {i | i ∉ S}), A b' < d u l →
          ∃ k, ∃ hk : k ∈ {i | i ∉ S'},
            (G.induce {i | i ∉ S}).Reachable ⟨l, hl⟩ ⟨k, hBs hk⟩ := by
        intro u hu
        induction u, hu using Nat.le_induction with
        | base =>
          intro _ l hl h
          exact ⟨l, fun h' => absurd ((hmem l).1 h') (not_le.2 h), SimpleGraph.Reachable.refl _⟩
        | succ u hu ih =>
          intro hut l hl h
          by_cases h1 : A b' < d u l
          · exact ih (by omega) l hl h1
          · obtain ⟨j, hadj, hj⟩ : ∃ j, G.Adj l j ∧ A b' < d u j := by
              by_contra hn
              push Not at hn
              exact absurd (hr.upper u l (A b') (not_lt.1 h1) hn) (not_le.2 h)
            have hjS : j ∈ {i | i ∉ S} := by
              intro hjS
              have : d u j ≤ 2 * ap := by
                rcases hu.eq_or_lt with he | hlt
                · exact he ▸ hS2 j hjS
                · have := (hs4 u hlt (by omega)).1 j hjS
                  linarith
              linarith
            obtain ⟨k, hk, hreach⟩ := ih (by omega) j hjS hj
            refine ⟨k, hk, SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) hreach⟩
            exact hadj
      have hp := pieces_mono G hBs fun l hl =>
        reach t hs2.le le_rfl l hl (by have := hSc l hl; linarith)
      have hp' := Nat.mul_le_mul_right (N + 1) hp
      rw [← hN] at hrec
      omega
    · -- all robots outside `S` were far, and some robot of `S` was not close
      push Not at hl
      obtain ⟨p, hpS, hp⟩ : ∃ p ∈ S, ap < d s0 p := by
        by_contra hn
        push Not at hn
        exact hs3 ⟨hn, hl⟩
      obtain ⟨k, hk, hkf⟩ := ladder (anti ap hap0) (d s0)
      rw [← hN] at hk
      have hb'0 := pos ap hap0 k
      have hb'b : A^[k] ap ≤ ap := (anti ap hap0).antitone (Nat.zero_le k)
      have ha'a : A^[N + 1] ap ≤ A^[k + 1] ap :=
        (anti ap hap0).antitone (by omega : k + 1 ≤ N + 1)
      have h2a : 2 * a ≤ A^[k + 1] ap := by linarith
      rw [Function.iterate_succ_apply'] at hkf h2a
      generalize A^[k] ap = b' at hkf hb'0 hb'b h2a
      have ha'b := hAb b' hb'0
      have hrec := hA b' hb'0 d act τ hr (fun s => by
        obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hex s
        exact ⟨⟨i, by linarith⟩, ⟨j, by linarith⟩⟩) s0 hs1
        (Finset.univ.filter fun i => d s0 i ≤ A b') (fun i hi => (Finset.mem_filter.1 hi).2)
        (fun i hi => (hkf i).resolve_left fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
      generalize hS' : (Finset.univ.filter fun i => d s0 i ≤ A b') = S' at hrec
      have hmem : ∀ i, i ∈ S' ↔ d s0 i ≤ A b' := fun i => by rw [← hS']; simp
      have hsub : S' ⊆ S := fun i hi => by
        by_contra h
        have h1 := hl i h
        have h2 := (hmem i).1 hi
        linarith
      have hlt := pieces_lt G (B := {i | i ∉ S}) (B' := {i | i ∉ S'})
        (fun i hi h => hi (hsub h)) (p := p)
        (fun h => by have := (hmem p).1 h; linarith) (fun h => h hpS) (by
          intro q hq hqS j hj hadj
          have hqS' : q ∈ S := not_not.1 hqS
          have hq1 : A b' < d s0 q := not_le.1 fun h => hq ((hmem q).2 h)
          have hq2 : a < d (s0 + 1) q := by have := hr.half s0 q; linarith
          obtain ⟨u, hu1, hu2, hact⟩ : ∃ u, s0 + 1 ≤ u ∧ u < t ∧ act u q := by
            by_contra hn
            push Not at hn
            have hc : ∀ u, s0 + 1 ≤ u → u ≤ t → d u q = d (s0 + 1) q := by
              intro u hu
              induction u, hu using Nat.le_induction with
              | base => exact fun _ => rfl
              | succ u hu ih =>
                exact fun h => (hr.idle u q (hn u hu (by omega))).trans (ih (by omega))
            have h1 := hc t (by omega) le_rfl
            have h2 := hS q hqS'
            linarith
          have h1 := hr.push u q j bm hact hadj hbm0 ((hs4 u (by omega) hu2.le).2 j hj)
          have h2 := (hs4 (u + 1) (by omega) (by omega)).1 q hqS'
          linarith)
      have hp' := Nat.mul_le_mul_right (N + 1) (Nat.succ_le_of_lt hlt)
      rw [Nat.succ_mul] at hp'
      have hc := Finset.card_le_univ S
      rw [← hN] at hrec hc
      omega

/-- **No lasting gap.**  For every `b > 0` there is `a > 0` such that in no depth run there is at
every time both a robot of depth at most `a` and a robot of depth at least `b`. -/
theorem no_lasting_gap {G : SimpleGraph V} (hG : G.Connected) {W : ℝ → ℝ}
    (hW : ∀ b > 0, 0 < W b) {b : ℝ} (hb : 0 < b) : ∃ a : ℝ, 0 < a ∧ ∀ d act τ,
      DepthRun G W d act τ → ¬ ∀ s, (∃ i, d s i ≤ a) ∧ ∃ i, b ≤ d s i := by
  classical
  obtain ⟨m, hm⟩ : ∃ m, m = Fintype.card V * (Fintype.card V + 1) + Fintype.card V + 1 := ⟨_, rfl⟩
  have ih := gap_counter hG hW m
  choose! A hA0 hAb hA using ih
  have pos : ∀ k, 0 < A^[k] b := by
    intro k
    induction k with
    | zero => exact hb
    | succ k ih => rw [Function.iterate_succ_apply']; exact hA0 _ ih
  have anti : StrictAnti fun k => A^[k] b :=
    strictAnti_nat_of_succ_lt fun k => by
      change A^[k + 1] b < A^[k] b
      rw [Function.iterate_succ_apply']; exact hAb _ (pos k)
  refine ⟨A^[Fintype.card V + 1] b, pos _, fun d act τ hr hex => ?_⟩
  obtain ⟨k, hk, hkf⟩ := ladder anti (d (τ m))
  have hb'b : A^[k] b ≤ b := anti.antitone (Nat.zero_le k)
  have ha' : A^[Fintype.card V + 1] b ≤ A^[k + 1] b :=
    anti.antitone (by omega : k + 1 ≤ Fintype.card V + 1)
  rw [Function.iterate_succ_apply' _ k] at hkf ha'
  have := hA _ (pos k) d act τ hr (fun s => by
    obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hex s
    exact ⟨⟨i, hi.trans ha'⟩, ⟨j, hb'b.trans hj⟩⟩) (τ m) le_rfl
    (Finset.univ.filter fun i => d (τ m) i ≤ A (A^[k] b)) (fun i hi => (Finset.mem_filter.1 hi).2)
    (fun i hi => (hkf i).resolve_left fun h => hi (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
  omega

/-- A fair schedule splits into epochs in which every robot is active. -/
theorem exists_epochs {act : ℕ → V → Prop} (h : ∀ i T, ∃ t ≥ T, act t i) :
    ∃ τ : ℕ → ℕ, ∀ m i, ∃ s, τ m ≤ s ∧ s < τ (m + 1) ∧ act s i := by
  choose g hg1 hg2 using h
  refine ⟨fun m => Nat.rec 0 (fun _ T => (Finset.univ.sup fun i => g i T) + 1) m, fun m i => ?_⟩
  refine ⟨g i _, hg1 i _, Nat.lt_succ_of_le ?_, hg2 i _⟩
  exact Finset.le_sup (f := fun i => g i _) (Finset.mem_univ i)

end Gap

/-! ## The centre of the smallest enclosing disk -/

/-- `c` is the centre of the smallest enclosing disk of the points `x j`, `N j`, in the form the
proof uses: every closed half-plane bounded by a line through `c` contains a contact point. -/
def IsCtr {V : Type*} (N : V → Prop) (x : V → P) (c : P) : Prop :=
  ∃ ρ : ℝ, (∀ j, N j → dist (x j) c ≤ ρ) ∧
    ∀ w : P, ∃ j, N j ∧ dist (x j) c = ρ ∧ 0 ≤ inner ℝ w (x j - c)

/-- **Every closed half-plane through the centre contains a contact point.** -/
theorem sed_contact {S : Finset P} (hS : S.Nonempty) {c : P} {ρ : ℝ}
    (h : (∀ x ∈ S, dist x c ≤ ρ) ∧ ∀ (c' : P) (ρ' : ℝ), (∀ x ∈ S, dist x c' ≤ ρ') → ρ ≤ ρ') (w : P) :
    ∃ x ∈ S, dist x c = ρ ∧ 0 ≤ inner ℝ w (x - c) := by
  by_contra hn
  push Not at hn
  have hρ : 0 ≤ ρ := by
    obtain ⟨x, hx⟩ := hS
    exact dist_nonneg.trans (h.1 x hx)
  have key : ∀ x ∈ S, ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      dist x (c - t • w) ^ 2 < ρ ^ 2 := by
    intro x hx
    have e : ∀ t : ℝ, dist x (c - t • w) ^ 2 =
        dist x c ^ 2 - t * (-(2 * inner ℝ w (x - c)) - t * ‖w‖ ^ 2) := fun t => by
      rw [dist_eq_norm, dist_eq_norm, show x - (c - t • w) = (x - c) + t • w by abel,
        norm_add_sq_real, inner_smul_right, real_inner_comm, norm_smul, mul_pow, Real.norm_eq_abs,
        sq_abs]
      ring
    rcases (h.1 x hx).lt_or_eq with hlt | heq
    · have hc : Filter.Tendsto (fun t : ℝ => dist x c ^ 2 -
          t * (-(2 * inner ℝ w (x - c)) - t * ‖w‖ ^ 2)) (nhds 0)
          (nhds (dist x c ^ 2 - 0 * (-(2 * inner ℝ w (x - c)) - 0 * ‖w‖ ^ 2))) :=
        Continuous.tendsto (by fun_prop) 0
      have hl : dist x c ^ 2 - 0 * (-(2 * inner ℝ w (x - c)) - 0 * ‖w‖ ^ 2) < ρ ^ 2 := by
        have := dist_nonneg (x := x) (y := c)
        nlinarith
      filter_upwards [(hc.eventually_lt_const hl).filter_mono nhdsWithin_le_nhds] with t ht
      rw [e]; exact ht
    · have hd := hn x hx heq
      have hc : Filter.Tendsto (fun t : ℝ => -(2 * inner ℝ w (x - c)) - t * ‖w‖ ^ 2) (nhds 0)
          (nhds (-(2 * inner ℝ w (x - c)) - 0 * ‖w‖ ^ 2)) := Continuous.tendsto (by fun_prop) 0
      filter_upwards [(hc.eventually_const_lt (u := 0) (by linarith)).filter_mono
        nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht ht0
      rw [e, heq]
      have := mul_pos (Set.mem_Ioi.1 ht0) ht
      linarith
  obtain ⟨t, ht⟩ := ((Finset.eventually_all S).2 key).exists
  have hlt : S.sup' hS (fun x => dist x (c - t • w)) < ρ :=
    (Finset.sup'_lt_iff hS).2 fun x hx => lt_of_pow_lt_pow_left₀ 2 hρ (ht x hx)
  exact absurd (h.2 _ _ fun x hx => Finset.le_sup' (fun x => dist x _) hx) (not_le.2 hlt)

section Ctr

variable {V : Type*} {N : V → Prop} {x : V → P} {c : P}

/-- The centre is not farther from a point `z` than some point of the set. -/
theorem IsCtr.dist_le (h : IsCtr N x c) (z : P) : ∃ j, N j ∧ dist c z ≤ dist (x j) z := by
  obtain ⟨ρ, -, h2⟩ := h
  obtain ⟨j, hj, -, h0⟩ := h2 (c - z)
  refine ⟨j, hj, ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [show x j - z = (c - z) + (x j - c) by abel, norm_add_sq_real]
  nlinarith [sq_nonneg ‖x j - c‖]

/-- The centre is not beyond every point of the set in a direction `w`. -/
theorem IsCtr.inner_le (h : IsCtr N x c) (w : P) :
    ∃ j, N j ∧ inner ℝ w c ≤ inner ℝ w (x j) := by
  obtain ⟨ρ, -, h2⟩ := h
  obtain ⟨j, hj, -, h0⟩ := h2 w
  rw [inner_sub_right] at h0
  exact ⟨j, hj, by linarith⟩

end Ctr

/-- The inner product with `w` is affine: the inner product of `w` with the midpoint
of `p` and `c` is the average of the inner products of `w` with `p` and with `c`.
No hypothesis on `w`, `p` or `c` is needed. -/
theorem inner_midpoint (w p c : P) :
    inner ℝ w (midpoint ℝ p c) = (inner ℝ w p + inner ℝ w c) / 2 := by
  rw [midpoint_eq_smul_add, inner_smul_right, inner_add_right, invOf_eq_inv]
  ring

/-- The midpoint of `p` and `c` is no farther from any point `z` than the average of
the distances of `p` and of `c` from `z`. No hypothesis on `p`, `c` or `z` is
needed. -/
theorem dist_midpoint_le (p c z : P) : dist (midpoint ℝ p c) z ≤ (dist p z + dist c z) / 2 := by
  have h := dist_midpoint_midpoint_le p c z z
  rwa [midpoint_self] at h

/-! ## Halfway moves on a connected graph converge -/

section Converge

variable {V : Type*} [Fintype V]

/-- A run in which every active robot goes halfway to the centre of the smallest enclosing disk of
its closed neighbourhood in the fixed graph `G`. -/
structure HalfwayRun (G : SimpleGraph V) (x : ℕ → V → P) (act : ℕ → V → Prop) : Prop where
  idle : ∀ t i, ¬ act t i → x (t + 1) i = x t i
  move : ∀ t i, act t i → ∃ c, IsCtr (fun j => j = i ∨ G.Adj i j) (x t) c ∧
    x (t + 1) i = midpoint ℝ (x t i) c
  fair : ∀ i T, ∃ t ≥ T, act t i

variable {G : SimpleGraph V} {x : ℕ → V → P} {act : ℕ → V → Prop}

omit [Fintype V] in
/-- Disks are kept. -/
theorem HalfwayRun.ball (h : HalfwayRun G x act) (z : P) {R : ℝ} {t : ℕ}
    (h0 : ∀ i, dist (x t i) z < R) : ∀ s ≥ t, ∀ i, dist (x s i) z < R := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact h0
  | succ s _ ih =>
    intro i
    by_cases ha : act s i
    · obtain ⟨c, hc, he⟩ := h.move s i ha
      obtain ⟨j, -, hj⟩ := hc.dist_le z
      have h1 := dist_midpoint_le (x s i) c z
      have h2 := ih i
      have h3 := ih j
      rw [he]
      linarith
    · rw [h.idle s i ha]; exact ih i

omit [Fintype V] in
/-- One round keeps a half-plane that contains the closed neighbourhood. -/
theorem HalfwayRun.halfplane_step (h : HalfwayRun G x act) (w : P) {u : ℝ} {t : ℕ} {i : V}
    (hi : inner ℝ w (x t i) ≤ u) (hj : ∀ j, G.Adj i j → inner ℝ w (x t j) ≤ u) :
    inner ℝ w (x (t + 1) i) ≤ u := by
  by_cases ha : act t i
  · obtain ⟨c, hc, he⟩ := h.move t i ha
    obtain ⟨j, hN, hle⟩ := hc.inner_le w
    have h1 : inner ℝ w (x t j) ≤ u := by
      rcases hN with rfl | hN
      · exact hi
      · exact hj j hN
    rw [he, inner_midpoint]
    linarith
  · rw [h.idle t i ha]; exact hi

omit [Fintype V] in
/-- Half-planes are kept. -/
theorem HalfwayRun.halfplane (h : HalfwayRun G x act) (w : P) {u : ℝ} {t : ℕ}
    (h0 : ∀ i, inner ℝ w (x t i) ≤ u) : ∀ s ≥ t, ∀ i, inner ℝ w (x s i) ≤ u := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact h0
  | succ s _ ih => exact fun i => h.halfplane_step w (ih i) fun j _ => ih j

/-- **An exposed limit point.**  There is a point `v` such that the robots end in every disk about
the origin of radius above `‖v‖`, and at every time some robot is beyond the tangent at `v`. -/
theorem HalfwayRun.exists_vertex [Nonempty V] (h : HalfwayRun G x act) :
    ∃ v : P, (∀ ε > 0, ∃ T, ∀ t ≥ T, ∀ i, ‖x t i‖ ^ 2 ≤ ‖v‖ ^ 2 + ε) ∧
      ∀ t, ∃ i, inner ℝ v v ≤ inner ℝ v (x t i) := by
  have hmax : ∀ t, ∃ i, ∀ j, ‖x t j‖ ≤ ‖x t i‖ := fun t => Finite.exists_max fun i => ‖x t i‖
  choose g hg using hmax
  have hbd : ∀ t, x t (g t) ∈ Metric.closedBall (0 : P) (‖x 0 (g 0)‖ + 1) := by
    intro t
    rw [Metric.mem_closedBall]
    refine (h.ball 0 (t := 0) (fun i => ?_) t (Nat.zero_le t) (g t)).le
    rw [dist_zero_right]
    have := hg 0 i
    linarith
  obtain ⟨v, -, φ, hφ, hlim⟩ := (isCompact_closedBall (0 : P) _).tendsto_subseq hbd
  refine ⟨v, fun ε hε => ?_, fun t => ?_⟩
  · have h1 : Filter.Tendsto (fun k => ‖x (φ k) (g (φ k))‖ ^ 2) Filter.atTop (nhds (‖v‖ ^ 2)) :=
      (hlim.norm).pow 2
    obtain ⟨k, hk⟩ := (h1.eventually_lt_const (by linarith : ‖v‖ ^ 2 < ‖v‖ ^ 2 + ε)).exists
    have hR : ∀ i, dist (x (φ k) i) 0 < √(‖v‖ ^ 2 + ε) := fun i => by
      rw [dist_zero_right]
      refine Real.lt_sqrt_of_sq_lt (lt_of_le_of_lt ?_ hk)
      exact pow_le_pow_left₀ (norm_nonneg _) (hg _ i) 2
    refine ⟨φ k, fun t ht i => ?_⟩
    have h2 := h.ball 0 hR t ht i
    rw [dist_zero_right] at h2
    have h3 := pow_le_pow_left₀ (norm_nonneg _) h2.le 2
    rwa [Real.sq_sqrt (by positivity)] at h3
  · by_contra hn
    push Not at hn
    obtain ⟨i, hi⟩ := Finite.exists_max fun i => inner ℝ v (x t i)
    have h1 := h.halfplane v hi
    have h2 : Filter.Tendsto (fun k => inner ℝ v (x (φ k) (g (φ k)))) Filter.atTop
        (nhds (inner ℝ v v)) := tendsto_const_nhds.inner hlim
    have h3 : inner ℝ v v ≤ inner ℝ v (x t i) := by
      refine le_of_tendsto h2 ?_
      filter_upwards [Filter.eventually_ge_atTop t] with k hk
      exact h1 _ (hk.trans (hφ.id_le k)) _
    exact absurd (hn i) (not_lt.2 h3)

/-- The depth of `y` below the tangent at `v`, shifted by `ε`. -/
noncomputable def depth (v : P) (ε : ℝ) (y : P) : ℝ := ε + inner ℝ v (v - y)

/-- Unfolding `depth v ε y = ε + inner ℝ v (v - y)`: the depth of `y` below the
tangent at `v`, shifted by `ε`, equals `ε` plus `inner ℝ v v` minus
`inner ℝ v y`. No hypothesis on `v`, `ε` or `y` is needed. -/
theorem depth_eq (v : P) (ε : ℝ) (y : P) : depth v ε y = ε + inner ℝ v v - inner ℝ v y := by
  rw [depth, inner_sub_right]; ring

/-- In the disk the squared distance to `v` is at most twice the depth. -/
theorem dist_sq_le_depth {v y : P} {ε : ℝ} (h : ‖y‖ ^ 2 ≤ ‖v‖ ^ 2 + ε) :
    dist y v ^ 2 ≤ 2 * depth v ε y - ε := by
  rw [dist_eq_norm, norm_sub_sq_real, depth_eq, real_inner_self_eq_norm_sq, real_inner_comm]
  linarith

/-- The depth gained by an active robot with a neighbour of depth `b`. -/
noncomputable def gain (v : P) (b : ℝ) : ℝ := min (b / 4) (b ^ 2 / (64 * (‖v‖ ^ 2 + 1)))

/-- The gain `gain v b = min (b / 4) (b ^ 2 / (64 * (‖v‖ ^ 2 + 1)))` is positive
whenever `b > 0` (the only hypothesis): both arguments of the minimum are then
positive. No hypothesis on `v` is needed. -/
theorem gain_pos (v : P) : ∀ b > 0, 0 < gain v b := fun b hb =>
  lt_min (by linarith) (by positivity)

omit [Fintype V] in
/-- **The centre is deep** when some point of the set is deep. -/
theorem gain_le_depth {N : V → Prop} {y : V → P} {c v : P} {ε b : ℝ} (hc : IsCtr N y c)
    (hε : 0 ≤ ε) (hy : ∀ j, ‖y j‖ ^ 2 ≤ ‖v‖ ^ 2 + ε) {j : V} (hj : N j) (hb : 0 < b)
    (hbj : b ≤ depth v ε (y j)) : gain v b ≤ depth v ε c / 2 := by
  have hcn : ‖c‖ ^ 2 ≤ ‖v‖ ^ 2 + ε := by
    obtain ⟨k, -, hk⟩ := hc.dist_le 0
    rw [dist_zero_right, dist_zero_right] at hk
    exact (pow_le_pow_left₀ (norm_nonneg _) hk 2).trans (hy k)
  have h1 := dist_sq_le_depth hcn
  obtain ⟨ρ, hρ, hcon⟩ := hc
  obtain ⟨k, -, hkρ, hk0⟩ := hcon v
  have h2 := dist_sq_le_depth (hy k)
  have hkc : depth v ε (y k) ≤ depth v ε c := by
    rw [depth_eq, depth_eq]
    rw [inner_sub_right] at hk0
    linarith
  obtain ⟨η, hη⟩ : ∃ η, η = depth v ε c := ⟨_, rfl⟩
  rw [← hη] at h1 hkc ⊢
  have hρ0 : 0 ≤ ρ := hkρ ▸ dist_nonneg
  have hρ2 : ρ ^ 2 ≤ 8 * η := by
    have h3 := dist_triangle_right (y k) c v
    rw [hkρ] at h3
    have h4 := pow_le_pow_left₀ hρ0 h3 2
    nlinarith [sq_nonneg (dist (y k) v - dist c v)]
  have h5 : b - η ≤ ‖v‖ * ρ := by
    have h6 : inner ℝ v (c - y j) ≤ ‖v‖ * ‖c - y j‖ := real_inner_le_norm _ _
    have h7 : ‖c - y j‖ ≤ ρ := by
      rw [← dist_eq_norm, dist_comm]; exact hρ j hj
    have h8 := mul_le_mul_of_nonneg_left h7 (norm_nonneg v)
    rw [inner_sub_right] at h6
    rw [depth_eq] at hbj hη
    linarith
  unfold gain
  by_cases h9 : b ≤ 2 * η
  · exact (min_le_left _ _).trans (by linarith)
  · refine (min_le_right _ _).trans ?_
    have h10 : b / 2 ≤ ‖v‖ * ρ := by linarith
    have h11 := pow_le_pow_left₀ (by linarith) h10 2
    rw [mul_pow] at h11
    have h12 := mul_le_mul_of_nonneg_left hρ2 (sq_nonneg ‖v‖)
    have h13 : 0 ≤ η := by nlinarith [sq_nonneg ρ]
    rw [div_le_iff₀ (by positivity)]
    nlinarith

/-- **Convergence to a point** of a halfway run on a connected graph, under every fair schedule. -/
theorem HalfwayRun.converges (hG : G.Connected) (h : HalfwayRun G x act) :
    ∃ p, ∀ ε > 0, ∃ T, ∀ t ≥ T, ∀ i, dist (x t i) p < ε := by
  have := hG.nonempty
  obtain ⟨v, hv1, hv2⟩ := h.exists_vertex
  refine ⟨v, ?_⟩
  by_contra hn
  push Not at hn
  obtain ⟨r, hr, hfar⟩ := hn
  have hfar' : ∀ t, ∃ i, r ≤ dist (x t i) v := by
    intro t
    by_contra hlt
    push Not at hlt
    obtain ⟨s, hs, i, hi⟩ := hfar t
    exact absurd (h.ball v hlt s hs i) (not_lt.2 hi)
  obtain ⟨a, ha, hno⟩ := no_lasting_gap hG (gain_pos v) (b := r ^ 2 / 2) (by positivity)
  obtain ⟨T, hT⟩ := hv1 a ha
  obtain ⟨τ, hτ⟩ := exists_epochs (act := fun s i => act (T + s) i) (fun i S => by
    obtain ⟨t, ht, hact⟩ := h.fair i (T + S)
    exact ⟨t - T, by omega, by rwa [show T + (t - T) = t by omega]⟩)
  have hnn : ∀ s i, 0 ≤ depth v a (x (T + s) i) := fun s i => by
    have := dist_sq_le_depth (hT (T + s) (by omega) i)
    nlinarith [sq_nonneg (dist (x (T + s) i) v)]
  refine hno (fun s i => depth v a (x (T + s) i)) (fun s i => act (T + s) i) τ
    ⟨fun s i hi => ?_, fun s i => ?_, fun s i u hi hj => ?_, fun s i j b hact hadj hb hbj => ?_,
      hτ⟩ fun s => ⟨?_, ?_⟩
  · exact congrArg (depth v a) (h.idle (T + s) i hi)
  · change depth v a (x (T + s) i) ≤ 2 * depth v a (x (T + s + 1) i)
    have h0 := hnn s i
    by_cases hact : act (T + s) i
    · obtain ⟨c, hc, he⟩ := h.move _ _ hact
      obtain ⟨j, -, hj⟩ := hc.inner_le v
      have h1 := hnn s j
      rw [he, depth_eq, depth_eq, inner_midpoint]
      rw [depth_eq] at h1
      linarith
    · rw [h.idle _ _ hact]; linarith
  · -- the depth is affine, so it is at most the largest one seen
    change depth v a (x (T + s + 1) i) ≤ u
    have := h.halfplane_step (-v) (u := u - a - inner ℝ v v) (t := T + s) (i := i)
      (by rw [inner_neg_left]; rw [depth_eq] at hi; linarith)
      (fun j hadj => by
        have := hj j hadj
        rw [depth_eq] at this
        rw [inner_neg_left]; linarith)
    rw [inner_neg_left] at this
    rw [depth_eq]
    linarith
  · change gain v b ≤ depth v a (x (T + s + 1) i)
    obtain ⟨c, hc, he⟩ := h.move _ _ hact
    have h1 := gain_le_depth hc ha.le (hT (T + s) (by omega)) (Or.inr hadj) hb hbj
    have h0 := hnn s i
    rw [he, depth_eq, inner_midpoint]
    rw [depth_eq] at h1 h0
    linarith
  · obtain ⟨i, hi⟩ := hv2 (T + s)
    exact ⟨i, by rw [depth_eq]; linarith⟩
  · obtain ⟨i, hi⟩ := hfar' (T + s)
    have h1 := dist_sq_le_depth (hT (T + s) (by omega) i)
    have h2 := pow_le_pow_left₀ hr.le hi 2
    exact ⟨i, by linarith⟩

end Converge

/-! ## Limited visibility: no visibility edge is lost -/

section Sight

variable {k : ℕ}

/-- The points that robot `i` sees at radius 1, its own included. -/
noncomputable def seen (x : Fin k → P) (i : Fin k) : Finset P :=
  (Finset.univ.filter fun j => dist (x i) (x j) ≤ 1).image x

/-- Membership in `seen x i`, the set of points at distance at most `1` from `x i`
(including `x i` itself): `q ∈ seen x i` exactly when some robot `j` is within
distance `1` of `i` and `x j = q`. No hypothesis on `x`, `i` or `q` is needed. -/
theorem mem_seen {x : Fin k → P} {i : Fin k} {q : P} :
    q ∈ seen x i ↔ ∃ j, dist (x i) (x j) ≤ 1 ∧ x j = q := by simp [seen]

/-- A robot sees its own point: `x i ∈ seen x i`, since `dist (x i) (x i) ≤ 1`.
No hypothesis on `x` or `i` is needed. -/
theorem own_mem (x : Fin k → P) (i : Fin k) : x i ∈ seen x i := mem_seen.2 ⟨i, by simp, rfl⟩

/-- **The rule**: halfway to the centre of the smallest enclosing circle of the points seen. -/
noncomputable def dest (p : P) (S : Finset P) : P := midpoint ℝ p (center S)

/-- `c` is the centre of a smallest enclosing circle of `S`. -/
def IsCentre (S : Finset P) (c : P) : Prop := ∃ ρ, IsSED S c ρ

/-- `y` is halfway between `p` and the centre of the smallest enclosing circle of `S`. -/
def Halfway (p : P) (S : Finset P) (y : P) : Prop :=
  ∃ c, IsCentre S c ∧ y = midpoint ℝ p c

/-- A frame carries the centre of a smallest enclosing circle to one. -/
theorem centre_toGlobal (F : Frame) {S : Finset P} {c : P}
    (h : IsCentre (S.image F.toLocal) c) : IsCentre S (F.toGlobal c) := by
  obtain ⟨r, h⟩ := h
  refine ⟨r / F.scale, (isSED_frame F S _ _).1 ?_⟩
  rwa [F.toLocal_toGlobal, mul_div_cancel₀ _ F.scale_pos.ne']

/-- **The rule in any frame** is a halfway move in the plane. -/
theorem dest_frame (F : Frame) (p : P) {S : Finset P} (hS : S.Nonempty) :
    Halfway p S (F.toGlobal (dest (F.toLocal p) (S.image F.toLocal))) := by
  refine ⟨_, centre_toGlobal F ⟨_, isSED_center (hS.image _)⟩, ?_⟩
  have e : ∀ u v : P, midpoint ℝ u v = Plane.midpoint u v := fun u v => by
    rw [midpoint_eq_smul_add, invOf_eq_inv, Plane.midpoint, one_div]
  unfold dest
  rw [e, e, Frame.toGlobal_midpoint, Frame.toGlobal_toLocal]

/-- The centre is within the visibility radius of every robot seen. -/
theorem centre_near {x : Fin k → P} {i j : Fin k} {c : P} (hc : IsCentre (seen x i) c)
    (h : dist (x i) (x j) ≤ 1) : dist c (x j) ≤ 1 := by
  obtain ⟨r, h1, h2⟩ := hc
  rw [dist_comm]
  refine (h1 _ (mem_seen.2 ⟨j, h, rfl⟩)).trans (h2 (x i) 1 fun q hq => ?_)
  obtain ⟨l, hl, rfl⟩ := mem_seen.1 hq
  rwa [dist_comm]

/-- **Lemma 2 of [Ando1999Convergence]**: robots that see each other keep seeing each other,
whichever of them are active. -/
theorem edge_kept {x y : Fin k → P} (hy : ∀ i, y i = x i ∨ Halfway (x i) (seen x i) (y i))
    {i j : Fin k} (h : dist (x i) (x j) ≤ 1) : dist (y i) (y j) ≤ 1 := by
  have h' : dist (x j) (x i) ≤ 1 := by rwa [dist_comm]
  rcases hy i with ei | ⟨c, hc, ei⟩ <;> rcases hy j with ej | ⟨d, hd, ej⟩ <;> rw [ei, ej]
  · exact h
  · have h1 := centre_near hd h'
    have := dist_midpoint_le (x j) d (x i)
    rw [dist_comm]
    linarith
  · have h1 := centre_near hc h
    have := dist_midpoint_le (x i) c (x j)
    linarith
  · have h1 := centre_near hc h
    have h2 := centre_near hd h'
    have := dist_midpoint_midpoint_le (x i) c d (x j)
    rw [midpoint_comm (R := ℝ) (x j)]
    rw [dist_comm] at h2
    linarith

/-- The visibility graph at radius 1. -/
def sight (x : Fin k → P) : SimpleGraph (Fin k) where
  Adj i j := i ≠ j ∧ dist (x i) (x j) ≤ 1
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [dist_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- `SameGroup 1 x i j` — a chain of robots, each at distance at most `1` from the
next, linking `i` to `j` — is exactly reachability in the visibility graph
`sight x` at radius `1`: every link of the chain is an edge of `sight x`, and
reachability is transitive. The hypothesis `h` is that chain. -/
theorem reachable_of_sameGroup {x : Fin k → P} {i j : Fin k} (h : SameGroup 1 x i j) :
    (sight x).Reachable i j := by
  induction h with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail b c _ hbc ih =>
    by_cases he : b = c
    · exact he ▸ ih
    · exact ih.trans (SimpleGraph.Adj.reachable ⟨he, hbc⟩)

/-- **Every initial group converges** in a semi-synchronous fair run of the rule. -/
theorem groups_converge (x : ℕ → Fin k → P) (A : ℕ → Set (Fin k))
    (hfair : ∀ i T, ∃ t ≥ T, i ∈ A t) (hidle : ∀ t i, i ∉ A t → x (t + 1) i = x t i)
    (hmove : ∀ t i, i ∈ A t → Halfway (x t i) (seen (x t) i) (x (t + 1) i)) :
    GoalLimitedSsync 1 x := by
  classical
  have hmono : Monotone fun t => sight (x t) := monotone_nat_of_le_succ fun t i j hij =>
    ⟨hij.1, edge_kept (fun i => by
      by_cases hi : i ∈ A t
      · exact Or.inr (hmove t i hi)
      · exact Or.inl (hidle t i hi)) hij.2⟩
  obtain ⟨T, hT⟩ := WellFoundedGT.monotone_chain_condition ⟨fun t => sight (x t), hmono⟩
  have hT' : ∀ t ≥ T, sight (x t) = sight (x T) := fun t ht => (hT t ht).symm
  rintro K ⟨a, ha⟩ hK
  obtain ⟨C, hC⟩ : ∃ C, C = (sight (x T)).connectedComponentMk a := ⟨_, rfl⟩
  have hKC : ∀ i ∈ K, i ∈ C.supp := fun i hi => by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, hC]
    exact SimpleGraph.ConnectedComponent.sound
      ((reachable_of_sameGroup (hK i hi a ha)).mono (hmono (Nat.zero_le T)))
  have hrun : HalfwayRun ((sight (x T)).induce C.supp) (fun t (i : C.supp) => x (T + t) i.1)
      (fun t i => i.1 ∈ A (T + t)) := by
    refine ⟨fun t i hi => hidle _ _ hi, fun t i hi => ?_, fun i S => ?_⟩
    · obtain ⟨c, ⟨ρ, hs⟩, hmid⟩ := hmove _ _ hi
      refine ⟨c, ?_, hmid⟩
      have hN : ∀ j, dist (x (T + t) i.1) (x (T + t) j) ≤ 1 →
          ∃ hj : j ∈ C.supp, (⟨j, hj⟩ : C.supp) = i ∨
            ((sight (x T)).induce C.supp).Adj i ⟨j, hj⟩ := by
        intro j hd
        by_cases he : j = i.1
        · subst he; exact ⟨i.2, Or.inl rfl⟩
        · have hadj : (sight (x T)).Adj i.1 j :=
            (hT' (T + t) (by omega)).le ⟨fun h => he h.symm, hd⟩
          refine ⟨?_, Or.inr hadj⟩
          have := i.2
          rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at this ⊢
          rw [← this]
          exact SimpleGraph.ConnectedComponent.sound hadj.symm.reachable
      refine ⟨ρ, fun j hj => hs.1 _ (mem_seen.2 ⟨j.1, ?_, rfl⟩),
        fun w => ?_⟩
      · rcases hj with rfl | hj
        · simp
        · have hadj : (sight (x T)).Adj i.1 j.1 := hj
          exact ((hT' (T + t) (by omega)).ge hadj).2
      · obtain ⟨q, hq, h1, h2⟩ := sed_contact ⟨_, own_mem (x (T + t)) i.1⟩ hs w
        obtain ⟨j, hd, rfl⟩ := mem_seen.1 hq
        obtain ⟨hj, hN'⟩ := hN j hd
        exact ⟨⟨j, hj⟩, hN', h1, h2⟩
    · obtain ⟨t, ht, h⟩ := hfair i.1 (T + S)
      exact ⟨t - T, by omega, by rwa [show T + (t - T) = t by omega]⟩
  obtain ⟨p, hp⟩ := hrun.converges C.connected_toSimpleGraph
  refine (groupConverges_tail_iff x K T).1 ⟨p, fun ε hε => ?_⟩
  obtain ⟨S, hS⟩ := hp ε hε
  exact ⟨S, fun t ht i hi => hS t ht ⟨i, hKC i hi⟩⟩

/-- What robot `i` observes under frame `F` is its seen set in local coordinates:
the multiplicity-free observation of the visible positions at radius `1` equals
`(seen c i).image F.toLocal`, the points of `seen c i` carried into `F`'s local
frame. No hypothesis on `F`, `c` or `i` is needed. -/
theorem seen_eq (F : Frame) (c : Config k) (i : Fin k) :
    Common.Multiplicity.observe .none (visiblePositions (.limited 1) F c i) =
      (seen c i).image F.toLocal := by
  apply Finset.ext
  intro v
  rw [Common.Multiplicity.observe_none_mem]
  simp only [visiblePositions, visibleRobots, Multiset.mem_cons, Multiset.mem_map, Finset.mem_val,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, mem_seen]
  constructor
  · rintro (rfl | ⟨j, ⟨-, hj⟩, rfl⟩)
    · exact ⟨c i, ⟨i, by simp, rfl⟩, rfl⟩
    · exact ⟨c j, ⟨j, hj, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    by_cases h : j = i
    · subst h; exact Or.inl rfl
    · exact Or.inr ⟨j, ⟨h, hj⟩, rfl⟩

end Sight

/-! ## The bridge to the model -/

noncomputable section

variable {k : ℕ}

/-- **The program**, one for every team, with one light state (no colour) and no memory. -/
def prog : PlaneUniformProgram axes_limited_ssync where
  c := 1
  init := ()
  initLight := ()
  compute := fun _ v => ((), (), dest v.own v.seen)

/-- The program as an algorithm of the model. -/
def algo : model_limited_ssync.Algo :=
  (⟨prog, Compose.Parts.uniform_admissible parts_limited_ssync axes_limited_ssync
    goal_limited_ssync rfl prog⟩ :
    Compose.UniformAlgo (parts_limited_ssync.readings axes_limited_ssync goal_limited_ssync)
      goal_limited_ssync)

/-- The readings of the model. -/
abbrev Rd : Compose.Readings axes_limited_ssync :=
  parts_limited_ssync.readings axes_limited_ssync goal_limited_ssync

/-- One step of the program from configuration `c` with active set `A`: an active
robot `i` (`hi : i ∈ A`) moves halfway to the centre of the smallest enclosing
circle of the points it sees, that is, `step` applied to the program puts it at a
`Halfway` position from its current point `(c i).1.1` towards the set
`seen (fun j => ((c j).1.1 : P)) i`. The pattern `pat` and the adversary `adv`
enter only through the program's state and the frame of `i`. -/
theorem step_position {pat : Multiset P} (A : Set (Fin k))
    (adv : (PlaneAlgo.system axes_limited_ssync ((prog.run k).at pat)).Adv)
    (c : Configuration (PlaneAlgo.system axes_limited_ssync ((prog.run k).at pat))
      (planeState axes_limited_ssync.memory)) (i : Fin k) (hi : i ∈ A) :
    Halfway ((c i).1.1 : P) (seen (fun j => ((c j).1.1 : P)) i)
      (step _ (PlaneAlgo.algorithm axes_limited_ssync ((prog.run k).at pat)) A adv c i).1.1 := by
  rw [step_active_position _ _ A adv c hi]
  change Halfway _ _ ((adv.frames i).toGlobal (dest ((adv.frames i).toLocal (c i).1.1)
    (Common.Multiplicity.observe .none (visiblePositions (.limited 1) (adv.frames i)
      (fun j => ((c j).1.1 : P)) i))))
  have hd := dest_frame (adv.frames i) ((c i).1.1 : P) ⟨_, own_mem (fun j => ((c j).1.1 : P)) i⟩
  exact (congrArg (fun S => Halfway ((c i).1.1 : P) (seen (fun j => ((c j).1.1 : P)) i)
    ((adv.frames i).toGlobal (dest ((adv.frames i).toLocal (c i).1.1) S)))
    (seen_eq (adv.frames i) (fun j => ((c j).1.1 : P)) i)).mpr hd

/-- **The program solves every instance.** -/
theorem algo_solves (w : model_limited_ssync.World) : model_limited_ssync.Solves algo w := by
  classical
  obtain ⟨⟨k, inst⟩, hwf⟩ := w
  have hok : TeamOk goal_limited_ssync.team k := hwf.1
  have hev : ¬ Rd.events :=
    fun h => Assumptions.Model.Scheduler.Ssync.eventGuard_iff.mp h.1
  have hrun : Compose.uniformRun axes_limited_ssync goal_limited_ssync Rd
      (parts_limited_ssync.admitsIdle axes_limited_ssync goal_limited_ssync rfl) algo () k =
        ⟨k, prog.run k, algo.2 k hok⟩ := by
    unfold Compose.uniformRun
    exact dite_eq_left hok
  change (Compose.compose axes_limited_ssync goal_limited_ssync parts_limited_ssync).Solves
    (Compose.uniformRun axes_limited_ssync goal_limited_ssync Rd _ algo () k) ⟨⟨k, inst⟩, hwf⟩
  rw [hrun]
  refine (Compose.solves_iff_runs _ hev _ _).mpr ⟨rfl, fun h e hadm => ?_⟩
  change GoalLimitedSsync 1 (fun t i => (e.conf t i).1.1 : ℕ → Config k)
  obtain ⟨-, hsched, -, hnf⟩ := hadm
  refine groups_converge _ e.sched (fun i T => hsched.2 i T) (fun t i hi => ?_) fun t i hi => ?_
  · exact congrArg (fun c => c.1.1) (e.inactive_unchanged (hnf t i) hi)
  · have hs := step_position (e.sched t) (e.adv t) (e.conf t) i hi
    rw [← hnf t i] at hs
    exact hs

/-! ## The rows -/

/-- **Row `Ando1999Convergence_limited_ssync_0`** ([Ando1999Convergence] Theorem 1, p. 822): one
program with no colour under which, on every admitted instance, every group of the initial
visibility graph converges to a point.  The witness of the class is two robots at distance 1. -/
theorem obligation_Ando1999Convergence_limited_ssync_0 :
    Ando1999Convergence_limited_ssync_0_at_model :=
  ⟨algo, trivial, fun _ => le_of_eq rfl, trivial, trivial, ⟨pairWorld 1, admits_all _ _⟩,
    fun w _ => algo_solves w⟩

/-- **The survey's optimality row for the colours**: `0` colours suffice; the lower half
`0 ≤ colours` is trivial. -/
theorem obligation_optimal_colours_limited_ssync :
    optimal_colours_limited_ssync_at_model :=
  ⟨⟨algo, le_of_eq rfl, ⟨pairWorld 1, admits_all _ _⟩, fun w _ => algo_solves w⟩,
    fun _ _ => Nat.zero_le _⟩

end

end MobilityMatters.Survey.Convergence.RowsLimitedSsyncAndo

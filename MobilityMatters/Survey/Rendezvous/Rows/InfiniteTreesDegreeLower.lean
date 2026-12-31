module

public import MobilityMatters.Formalization.Bound.Rendezvous.LabelledInfiniteTrees
public import MobilityMatters.Formalization.Bound.Rendezvous.LabelledInfiniteTreesSimultaneous
public import MobilityMatters.Survey.Rendezvous.PathLabelLower
public import MobilityMatters.Survey.Rendezvous.RegularBall
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Rendezvous of labelled agents in regular trees of every degree `Δ ≥ 3`: the lower bounds

Hub task #7361.  Source: [Bhagat2024Deterministic] (arXiv, PDF pages).  The two lower rows of the
variants `rendezvous/labelled-infinite-trees` and `…-simultaneous` were first proved with paths
(degree `2`) as the only witnesses.  Here every degree `Δ ≥ 3` and every distance `d ≥ 1` has its own
hard instances, where `z(d) = 1 + Δ ∑_{i<d} (Δ-1)^i` is exponential in `d`.

| source | Lean name | status |
|---|---|---|
| Theorem 2.2, p. 19: `Ω(z(d))` for each `Δ ≥ 3`, `d ≥ 1` and any two labels, simultaneous start: time at least `z(d) / 2` | `ball_simultaneous` | PROVED (finite regular trees; hypotheses: two agents, `Δ ≥ 3`, `d ≥ 1`, two distinct positive labels) |
| the same at the model with arbitrary delays | `ball_delay` | PROVED (same hypotheses; the hard run has delay `0`) |
| Theorem 2.2, the port labelling: any involution `σ` of the ports; `σ = id` (equal ports at both ends) is the source's | `ball_run` | PROVED |
| Corollary 2.3, p. 20: `Ω(z(d) + d log L)` for each `Δ ≥ 3`, `d ≥ 1`, `log₂ L = 2N ≥ 2`, with the constant `30` for all `Δ`, `d`, `N` | `corollary_simultaneous`, `corollary_delay` | PROVED (finite regular trees; hypotheses: two agents, `Δ ≥ 3`, `d ≥ 1`, `N ≥ 1`) |
| the generated rows on the regular trees of degree `Δ` only, for each `Δ ≥ 3` | `degree_row_simultaneous`, `degree_row_delay` | PROVED (hypothesis `Δ ≥ 3`) |
| the generated rows | `obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_simultaneous_0`, `obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_0` | PROVED (from the degree `3`) |
| the case `Δ = 2` (paths) | `Rows/LabelledInfiniteTrees.lean`, `Rows/LabelledInfiniteTreesSimultaneous.lean` | PROVED there |
| the same results on infinite trees | none | NOT STATED (the engine has finite graphs only, #310 M4) |

**The restriction that is left**: the trees are finite.  A witness is a ball of the infinite
`Δ`-regular tree so large that no agent comes near a leaf before the bound; all its inner nodes have
degree `Δ`, which is the source's "regular" for finite trees (§4 p. 25).  The ball of radius `d`
around a start has exactly `z(d)` nodes, as in the infinite tree (`pairOn_ball`).

"Even if agents know `d` and `L`" (p. 19): in `ball_*` and `corollary_*` the algorithm is any
two-agent algorithm; `Δ`, `d` and the label size are fixed in any order with it, and correctness is
not assumed.  A time that is not bounded is the first alternative `¬ timeBounded`.

**The proof.**  A node is a reduced word of ports (`Red`, `next`), the last port first.  Away from the
leaves the view does not depend on the node, so before a meeting the walk of an agent is a word that
depends on its label only (`lone`, `sync_lone`).
* *Ball term* (the source's proof): the end of a walk and the walk determine the start (`act_inj`),
  so each round excludes at most one start of the second agent at distance `d`, and there are
  `Δ (Δ-1)^(d-1) ≥ z(d) / 2` of them (`exists_far_start`, `card_sph`, `regularBall_le`).
* *`d log L` term*: the source says that the proof of [Dessmark2006Deterministic] for the line with
  the ports `0, 1` carries over to a tree that contains the line.  The agents can leave the line.
  Here the ports `0` and `1` are the two directions of lines (`swap01`), and the projection that
  contracts all other edges (`height`) sends both walks to walks of speed at most one on the integers,
  to which the block codes apply (`PathLabelLower.exists_close_labels`).
-/

namespace MobilityMatters.Survey.Rendezvous.InfiniteTreesDegreeLower

open MobilityMatters.Formalization MobilityMatters.Assemble MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Schedule
open MobilityMatters.Survey.Rendezvous.Models
open MobilityMatters.Survey.Rendezvous.PathLabelLower (syncAxes syncParts exists_close_labels)

/-! ## 1. The nodes of the regular tree: reduced port words -/

section words

variable {Δ : ℕ} (σ : Fin Δ → Fin Δ)

/-- The ports that lead away from the root at the node `w`: all but the port back. -/
def allowed : List (Fin Δ) → Finset (Fin Δ)
  | [] => Finset.univ
  | p :: _ => Finset.univ.erase (σ p)

/-- A **reduced word**: the ports from the root to a node, the last one first, with no step undone. -/
def Red : List (Fin Δ) → Prop
  | [] => True
  | p :: w => p ∈ allowed σ w ∧ Red w

/-- The node behind the port `q` of the node `w`. -/
def next : List (Fin Δ) → Fin Δ → List (Fin Δ)
  | [], q => [q]
  | p :: w, q => if q = σ p then w else q :: p :: w

/-- The node reached from `v` along the word `u`. -/
def act (v : List (Fin Δ)) : List (Fin Δ) → List (Fin Δ)
  | [] => v
  | p :: u => next σ (act v u) p

variable {σ}

/-- A port away from the root extends the word. -/
theorem next_of_mem {w : List (Fin Δ)} {q : Fin Δ} (h : q ∈ allowed σ w) :
    next σ w q = q :: w := by
  cases w with
  | nil => rfl
  | cons p w => exact ite_eq_right (Finset.ne_of_mem_erase h)

/-- The other port undoes the last step. -/
theorem next_of_not_mem {w : List (Fin Δ)} {q : Fin Δ} (h : q ∉ allowed σ w) :
    ∃ p w', w = p :: w' ∧ q = σ p ∧ next σ w q = w' := by
  cases w with
  | nil => exact absurd (Finset.mem_univ q) h
  | cons p w =>
    have hq : q = σ p := by
      by_contra hne
      exact h (Finset.mem_erase.2 ⟨hne, Finset.mem_univ _⟩)
    exact ⟨p, w, rfl, hq, ite_eq_left hq⟩

/-- A step keeps the word reduced. -/
theorem red_next {w : List (Fin Δ)} (hw : Red σ w) (q : Fin Δ) : Red σ (next σ w q) := by
  by_cases h : q ∈ allowed σ w
  · rw [next_of_mem h]; exact ⟨h, hw⟩
  · obtain ⟨p, w', rfl, -, h2⟩ := next_of_not_mem h
    rw [h2]; exact hw.2

/-- A step adds at most one letter. -/
theorem length_next (w : List (Fin Δ)) (q : Fin Δ) : (next σ w q).length ≤ w.length + 1 := by
  by_cases h : q ∈ allowed σ w
  · rw [next_of_mem h]; exact le_rfl
  · obtain ⟨p, w', rfl, -, h2⟩ := next_of_not_mem h
    rw [h2]; simp only [List.length_cons]; omega

/-- A walk of `|u|` steps from `v` ends at depth at most `|v| + |u|`. -/
theorem length_act (v u : List (Fin Δ)) : (act σ v u).length ≤ v.length + u.length := by
  induction u with
  | nil => exact le_rfl
  | cons p u ih =>
    have := length_next (σ := σ) (act σ v u) p
    simp only [act, List.length_cons]
    omega

/-- Distinct ports lead to distinct nodes. -/
theorem next_inj {w : List (Fin Δ)} {q q' : Fin Δ} (h : next σ w q = next σ w q') : q = q' := by
  by_cases h1 : q ∈ allowed σ w <;> by_cases h2 : q' ∈ allowed σ w
  · rw [next_of_mem h1, next_of_mem h2] at h
    exact (List.cons.inj h).1
  · obtain ⟨p, w', rfl, -, e⟩ := next_of_not_mem h2
    rw [next_of_mem h1, e] at h
    have := congrArg List.length h
    simp only [List.length_cons] at this; omega
  · obtain ⟨p, w', rfl, -, e⟩ := next_of_not_mem h1
    rw [next_of_mem h2, e] at h
    have := congrArg List.length h
    simp only [List.length_cons] at this; omega
  · obtain ⟨p, w', rfl, e, -⟩ := next_of_not_mem h1
    obtain ⟨p', w'', e2, e', -⟩ := next_of_not_mem h2
    rw [e, e', (List.cons.inj e2).1]

/-- The port `σ q` leads back. -/
theorem next_next (hσ : ∀ q, σ (σ q) = q) {w : List (Fin Δ)} (hw : Red σ w) (q : Fin Δ) :
    next σ (next σ w q) (σ q) = w := by
  by_cases h : q ∈ allowed σ w
  · rw [next_of_mem h]; exact ite_eq_left rfl
  · obtain ⟨p, w', rfl, e, h2⟩ := next_of_not_mem h
    rw [h2, e, hσ]; exact next_of_mem hw.1

/-- A walk keeps the word reduced. -/
theorem red_act {v : List (Fin Δ)} (hv : Red σ v) (u : List (Fin Δ)) : Red σ (act σ v u) := by
  induction u with
  | nil => exact hv
  | cons p u ih => exact red_next ih p

/-- One more step after the walk `u` is the walk `next u q`. -/
theorem act_next (hσ : ∀ q, σ (σ q) = q) {v : List (Fin Δ)} (hv : Red σ v) (u : List (Fin Δ))
    (q : Fin Δ) : act σ v (next σ u q) = next σ (act σ v u) q := by
  by_cases h : q ∈ allowed σ u
  · rw [next_of_mem h]; rfl
  · obtain ⟨p, w', rfl, e, h2⟩ := next_of_not_mem h
    rw [h2, e]; exact (next_next hσ (red_act hv w') p).symm

/-- From the root, a reduced word leads to itself. -/
theorem act_nil {u : List (Fin Δ)} (hu : Red σ u) : act σ [] u = u := by
  induction u with
  | nil => rfl
  | cons p u ih => simp only [act]; rw [ih hu.2, next_of_mem hu.1]

/-- **The start is determined by the walk and its end** ([Bhagat2024Deterministic] Theorem 2.2:
`v₂ = v₁(a₁, …, a_s, b_s, …, b₁)`). -/
theorem act_inj (hσ : ∀ q, σ (σ q) = q) {v v' : List (Fin Δ)} (hv : Red σ v) (hv' : Red σ v')
    (u : List (Fin Δ)) (h : act σ v u = act σ v' u) : v = v' := by
  induction u with
  | nil => exact h
  | cons p u ih =>
    apply ih
    have := congrArg (fun w => next σ w (σ p)) h
    simp only [act] at this
    rwa [next_next hσ (red_act hv u), next_next hσ (red_act hv' u)] at this

variable (σ)

/-- The nodes at depth `k`. -/
def sph : ℕ → Finset (List (Fin Δ))
  | 0 => {[]}
  | k + 1 => ((sph k).sigma fun w => allowed σ w).image fun x => x.2 :: x.1

/-- The nodes at depth at most `d`. -/
def bll (d : ℕ) : Finset (List (Fin Δ)) := (Finset.range (d + 1)).biUnion (sph σ)

variable {σ}

/-- Membership in a sphere. -/
theorem mem_sph {k : ℕ} {w : List (Fin Δ)} : w ∈ sph σ k ↔ Red σ w ∧ w.length = k := by
  induction k generalizing w with
  | zero =>
    simp only [sph, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨trivial, rfl⟩
    · exact fun h => List.length_eq_zero_iff.1 h.2
  | succ k ih =>
    simp only [sph, Finset.mem_image, Finset.mem_sigma]
    constructor
    · rintro ⟨⟨w', q⟩, ⟨h1, h2⟩, rfl⟩
      have := ih.1 h1
      exact ⟨⟨h2, this.1⟩, by simp only [List.length_cons]; rw [this.2]⟩
    · rintro ⟨h1, h2⟩
      cases w with
      | nil => simp at h2
      | cons q w' =>
        exact ⟨⟨w', q⟩, ⟨ih.2 ⟨h1.2, by simpa using h2⟩, h1.1⟩, rfl⟩

/-- Membership in a ball. -/
theorem mem_bll {d : ℕ} {w : List (Fin Δ)} : w ∈ bll σ d ↔ Red σ w ∧ w.length ≤ d := by
  simp only [bll, Finset.mem_biUnion, Finset.mem_range, mem_sph]
  constructor
  · rintro ⟨k, h1, h2, h3⟩; exact ⟨h2, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨_, by omega, h1, rfl⟩

/-- **The spheres of the `Δ`-regular tree**: `Δ (Δ-1)^k` nodes at depth `k + 1`. -/
theorem card_sph (k : ℕ) : (sph σ (k + 1)).card = Δ * (Δ - 1) ^ k := by
  have hstep : ∀ k, (sph σ (k + 1)).card = ∑ w ∈ sph σ k, (allowed σ w).card := by
    intro k
    simp only [sph]
    rw [Finset.card_image_of_injective, Finset.card_sigma]
    rintro ⟨w, q⟩ ⟨w', q'⟩ h
    obtain ⟨h1, h2⟩ := List.cons.inj h
    simp only at h1 h2
    subst h1; subst h2; rfl
  induction k with
  | zero => rw [hstep]; simp [sph, allowed]
  | succ k ih =>
    rw [hstep, Finset.sum_congr rfl (g := fun _ => Δ - 1), Finset.sum_const, ih, smul_eq_mul,
      pow_succ, mul_assoc]
    intro w hw
    have := (mem_sph.1 hw).2
    cases w with
    | nil => simp at this
    | cons p w => simp [allowed, Finset.card_erase_of_mem]

/-- **The ball of the `Δ`-regular tree**: `z(d)` nodes at depth at most `d`. -/
theorem card_bll (d : ℕ) : (bll σ d).card = regularBall Δ d := by
  unfold bll
  rw [Finset.card_biUnion]
  · rw [Finset.sum_range_succ', Finset.sum_congr rfl fun k _ => card_sph k, ← Finset.mul_sum,
      regularBall, Nat.add_comm]
    simp [sph]
  · intro a _ b _ hab
    show Disjoint (sph σ a) (sph σ b)
    rw [Finset.disjoint_left]
    intro w h1 h2
    exact hab ((mem_sph.1 h1).2.symm.trans (mem_sph.1 h2).2)

end words

/-- "The number of nodes at distance exactly `D` is larger than half of the size of the ball"
([Bhagat2024Deterministic] p. 19), for degree at least three. -/
theorem regularBall_le {Δ : ℕ} (h : 3 ≤ Δ) (d : ℕ) :
    regularBall Δ (d + 1) ≤ 2 * (Δ * (Δ - 1) ^ d) := by
  induction d with
  | zero => simp [regularBall]; omega
  | succ d ih =>
    have e : regularBall Δ (d + 1 + 1) = regularBall Δ (d + 1) + Δ * (Δ - 1) ^ (d + 1) := by
      unfold regularBall; rw [Finset.sum_range_succ _ (d + 1)]; ring
    have h2 : 2 * (Δ * (Δ - 1) ^ d) ≤ Δ * (Δ - 1) ^ (d + 1) := by
      have : (Δ * (Δ - 1) ^ d) * 2 ≤ (Δ * (Δ - 1) ^ d) * (Δ - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      calc _ = (Δ * (Δ - 1) ^ d) * 2 := by ring
        _ ≤ _ := this
        _ = _ := by rw [pow_succ]; ring
    omega

/-- The ball of radius `d` has more than `d` nodes. -/
theorem lt_regularBall {Δ : ℕ} (h : 3 ≤ Δ) (d : ℕ) : d < regularBall Δ d := by
  have : ∑ _i ∈ Finset.range d, 1 ≤ ∑ i ∈ Finset.range d, (Δ - 1) ^ i :=
    Finset.sum_le_sum fun i _ => Nat.one_le_pow _ _ (by omega)
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one] at this
  unfold regularBall
  nlinarith

/-! ## 2. The finite tree -/

/-- The data of a finite regular tree: the degree `Δ`, the depth `R` of the leaves, and the port
`σ q` at the other end of an inner edge with the port `q`. -/
structure Shape where
  /-- the degree of the inner nodes -/
  Δ : ℕ
  /-- the depth of the leaves -/
  R : ℕ
  /-- the port at the other end of an inner edge -/
  σ : Fin Δ → Fin Δ
  /-- the two ends name each other -/
  inv : ∀ q, σ (σ q) = q
  /-- the degree is at least two -/
  two_le : 2 ≤ Δ
  /-- the tree has an edge -/
  one_le : 1 ≤ R

namespace Shape

variable (S : Shape)

/-- The number of ports: `Δ` inside, one at a leaf. -/
def deg (w : List (Fin S.Δ)) : ℕ := if w.length < S.R then S.Δ else 1

/-- The neighbour through a port; a leaf has its parent only. -/
def nb (w : List (Fin S.Δ)) (q : Fin S.Δ) : List (Fin S.Δ) :=
  if w.length < S.R then next S.σ w q else w.tail

/-- The port back. -/
def rv (w : List (Fin S.Δ)) (q : Fin S.Δ) : Fin S.Δ :=
  if w.length < S.R then
    if (next S.σ w q).length < S.R then S.σ q else ⟨0, by have := S.two_le; omega⟩
  else w.headD q

variable {S}

/-- A neighbour is a node. -/
theorem nb_mem {w : List (Fin S.Δ)} (hw : w ∈ bll S.σ S.R) (q : Fin S.Δ) :
    S.nb w q ∈ bll S.σ S.R := by
  rw [mem_bll] at hw ⊢
  unfold nb
  split_ifs with h
  · exact ⟨red_next hw.1 q, (length_next w q).trans h⟩
  · cases w with
    | nil => exact hw
    | cons p w => exact ⟨hw.1.2, by have := hw.2; simp only [List.length_cons] at this; simp; omega⟩

/-- A node at the last depth is a parent's child. -/
theorem leaf_cons {w : List (Fin S.Δ)} (h : ¬ w.length < S.R) : ∃ p w', w = p :: w' := by
  cases w with
  | nil => exact absurd S.one_le (by simpa using h)
  | cons p w => exact ⟨p, w, rfl⟩

/-- The two ends of an edge are reached through each other. -/
theorem nb_rv {w : List (Fin S.Δ)} (hw : w ∈ bll S.σ S.R) (q : Fin S.Δ) :
    (S.rv w q).val < S.deg (S.nb w q) ∧ S.nb (S.nb w q) (S.rv w q) = w := by
  rw [mem_bll] at hw
  have h2 := S.two_le
  by_cases h : w.length < S.R
  · have e1 : S.nb w q = next S.σ w q := ite_eq_left h
    by_cases h' : (next S.σ w q).length < S.R
    · have e2 : S.rv w q = S.σ q := (ite_eq_left h).trans (ite_eq_left h')
      rw [e1, e2]
      exact ⟨by unfold deg; rw [ite_eq_left h']; exact (S.σ q).isLt,
        (ite_eq_left h').trans (next_next S.inv hw.1 q)⟩
    · have e2 : S.rv w q = ⟨0, by omega⟩ := (ite_eq_left h).trans (ite_eq_right h')
      rw [e1, e2]
      refine ⟨by unfold deg; rw [ite_eq_right h']; exact Nat.zero_lt_one, (ite_eq_right h').trans ?_⟩
      by_cases hq : q ∈ allowed S.σ w
      · rw [next_of_mem hq]; rfl
      · obtain ⟨p, w', rfl, -, e⟩ := next_of_not_mem hq
        rw [e] at h'
        simp only [List.length_cons] at h; omega
  · obtain ⟨p, w', rfl⟩ := leaf_cons h
    have e1 : S.nb (p :: w') q = w' := ite_eq_right h
    have e2 : S.rv (p :: w') q = p := ite_eq_right h
    have h' : w'.length < S.R := by have := hw.2; simp only [List.length_cons] at this; omega
    rw [e1, e2]
    exact ⟨by unfold deg; rw [ite_eq_left h']; exact p.isLt,
      (ite_eq_left h').trans (next_of_mem hw.1.1)⟩

variable (S)

/-- The number of nodes. -/
def size : ℕ := Fintype.card {w // w ∈ bll S.σ S.R}

/-- The word of a node. -/
noncomputable def wd (v : Fin S.size) : List (Fin S.Δ) := ((Fintype.equivFin _).symm v).1

/-- The node of a word. -/
noncomputable def nd (w : List (Fin S.Δ)) (h : w ∈ bll S.σ S.R) : Fin S.size :=
  Fintype.equivFin _ ⟨w, h⟩

variable {S}

/-- The word of the node of a word. -/
theorem wd_nd (w : List (Fin S.Δ)) (h : w ∈ bll S.σ S.R) : S.wd (S.nd w h) = w := by
  unfold wd nd; rw [Equiv.symm_apply_apply]

/-- The word of a node is a word of the ball. -/
theorem wd_mem (v : Fin S.size) : S.wd v ∈ bll S.σ S.R := ((Fintype.equivFin _).symm v).2

/-- A node is determined by its word. -/
theorem wd_inj {u v : Fin S.size} (h : S.wd u = S.wd v) : u = v :=
  (Fintype.equivFin _).symm.injective (Subtype.ext h)

variable (S)

/-- The root. -/
noncomputable def root : Fin S.size := S.nd [] (mem_bll.2 ⟨trivial, Nat.zero_le _⟩)

/-- **The port graph** of the tree. -/
noncomputable def pg : PortGraph (Fin S.size) S.Δ where
  degree v := S.deg (S.wd v)
  degree_le v := by have := S.two_le; unfold deg; split_ifs <;> omega
  nbr v q := S.nd (S.nb (S.wd v) q) (nb_mem (wd_mem v) q)
  nbr_inj v p q hp hq hpq h := by
    have h := congrArg S.wd h
    rw [wd_nd, wd_nd] at h
    unfold deg at hp hq
    unfold nb at h
    split_ifs at hp hq h
    · exact hpq (next_inj h)
    · exact hpq (Fin.ext (by omega))
  rev v q := S.rv (S.wd v) q
  rev_valid v q _ := by rw [wd_nd]; exact (nb_rv (wd_mem v) q).1
  rev_spec v q _ := by
    apply wd_inj
    rw [wd_nd, wd_nd]; exact (nb_rv (wd_mem v) q).2

/-- **The graph**: a node and its parent are adjacent. -/
def gr : SimpleGraph (Fin S.size) where
  Adj u v := (∃ p, S.wd u = p :: S.wd v) ∨ ∃ p, S.wd v = p :: S.wd u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun v h => by
    rcases h with ⟨p, h⟩ | ⟨p, h⟩ <;>
    · have := congrArg List.length h
      simp only [List.length_cons] at this; omega⟩

/-- The port graph and the graph agree. -/
theorem compat (u v : Fin S.size) :
    S.gr.Adj u v ↔ ∃ q : Fin S.Δ, q.val < S.pg.degree u ∧ S.pg.nbr u q = v := by
  have h2 := S.two_le
  have hu := mem_bll.1 (wd_mem u)
  have hv := mem_bll.1 (wd_mem v)
  constructor
  · rintro (⟨p, h⟩ | ⟨p, h⟩)
    · by_cases hl : (S.wd u).length < S.R
      · refine ⟨S.σ p, ?_, wd_inj ?_⟩
        · show (S.σ p).val < S.deg (S.wd u)
          unfold deg; rw [ite_eq_left hl]; exact (S.σ p).isLt
        · refine (wd_nd _ _).trans ((ite_eq_left hl).trans ?_)
          rw [h]; exact ite_eq_left rfl
      · refine ⟨⟨0, by omega⟩, ?_, wd_inj ?_⟩
        · show 0 < S.deg (S.wd u)
          unfold deg; rw [ite_eq_right hl]; exact Nat.zero_lt_one
        · refine (wd_nd _ _).trans ((ite_eq_right hl).trans ?_)
          rw [h]; rfl
    · have hl : (S.wd u).length < S.R := by
        have := hv.2; rw [h] at this; simpa using this
      refine ⟨p, ?_, wd_inj ?_⟩
      · show p.val < S.deg (S.wd u)
        unfold deg; rw [ite_eq_left hl]; exact p.isLt
      · refine (wd_nd _ _).trans ((ite_eq_left hl).trans ?_)
        rw [h] at hv ⊢; exact next_of_mem hv.1.1
  · rintro ⟨q, -, rfl⟩
    have e : S.wd (S.pg.nbr u q) = S.nb (S.wd u) q := wd_nd _ _
    show (∃ p, S.wd u = p :: S.wd (S.pg.nbr u q)) ∨ ∃ p, S.wd (S.pg.nbr u q) = p :: S.wd u
    rw [e]
    by_cases hl : (S.wd u).length < S.R
    · have e' : S.nb (S.wd u) q = next S.σ (S.wd u) q := ite_eq_left hl
      rw [e']
      by_cases hq : q ∈ allowed S.σ (S.wd u)
      · exact Or.inr ⟨q, next_of_mem hq⟩
      · obtain ⟨p, w', h1, -, h3⟩ := next_of_not_mem hq
        exact Or.inl ⟨p, by rw [h3]; exact h1⟩
    · obtain ⟨p, w', h⟩ := leaf_cons hl
      exact Or.inl ⟨p, by unfold nb; rw [ite_eq_right hl, h]; rfl⟩

variable {S}

/-- An edge of the graph is a step of the word. -/
theorem next_of_adj {u v : Fin S.size} (h : S.gr.Adj u v) :
    ∃ q, S.wd v = next S.σ (S.wd u) q := by
  rcases h with ⟨p, h⟩ | ⟨p, h⟩
  · exact ⟨S.σ p, by rw [h]; exact (ite_eq_left rfl).symm⟩
  · have := (mem_bll.1 (wd_mem v)).1
    rw [h] at this
    exact ⟨p, by rw [h]; exact (next_of_mem this.1).symm⟩

/-- A walk of the graph is a walk along a reduced word that is not longer. -/
theorem word_of_walk {u v : Fin S.size} (q : S.gr.Walk u v) :
    ∃ x ∈ bll S.σ q.length, S.wd v = act S.σ (S.wd u) x := by
  have key : ∀ (n : ℕ) (v : Fin S.size) (q : S.gr.Walk u v), q.length = n →
      ∃ x ∈ bll S.σ n, S.wd v = act S.σ (S.wd u) x := by
    intro n
    induction n with
    | zero =>
      intro v q hq
      obtain rfl := SimpleGraph.Walk.eq_of_length_eq_zero hq
      exact ⟨[], mem_bll.2 ⟨trivial, le_rfl⟩, rfl⟩
    | succ n ih =>
      intro v q hq
      obtain ⟨y, q', h, hq'⟩ : ∃ y, ∃ q' : S.gr.Walk u y, S.gr.Adj y v ∧ q'.length = n := by
        have hr : q.reverse.length = n + 1 := by rw [SimpleGraph.Walk.length_reverse, hq]
        cases hc : q.reverse with
        | nil => rw [hc] at hr; simp at hr
        | cons h r =>
          rw [hc, SimpleGraph.Walk.length_cons] at hr
          exact ⟨_, r.reverse, h.symm, by rw [SimpleGraph.Walk.length_reverse]; omega⟩
      obtain ⟨x, hx, e⟩ := ih y q' hq'
      obtain ⟨p, hp⟩ := next_of_adj h
      rw [mem_bll] at hx
      refine ⟨next S.σ x p, mem_bll.2 ⟨red_next hx.1 p,
        (length_next x p).trans (Nat.succ_le_succ hx.2)⟩, ?_⟩
      rw [hp, e, act_next S.inv (mem_bll.1 (wd_mem u)).1]
  exact key _ v q rfl

/-- There is a walk from the root to every node, as long as its word. -/
theorem walk_root (n : ℕ) (v : Fin S.size) (hv : (S.wd v).length = n) :
    ∃ q : S.gr.Walk S.root v, q.length = n := by
  induction n generalizing v with
  | zero =>
    obtain rfl : S.root = v := wd_inj ((wd_nd _ _).trans (List.length_eq_zero_iff.1 hv).symm)
    exact ⟨.nil, rfl⟩
  | succ n ih =>
    have hm := wd_mem v
    cases hw : S.wd v with
    | nil => rw [hw] at hv; simp at hv
    | cons p w =>
      rw [hw] at hv hm
      rw [mem_bll] at hm
      simp only [List.length_cons] at hv hm
      have hm' : w ∈ bll S.σ S.R := mem_bll.2 ⟨hm.1.2, by omega⟩
      obtain ⟨q, hq⟩ := ih (S.nd w hm') (by rw [wd_nd]; omega)
      have hadj : S.gr.Adj (S.nd w hm') v := Or.inr ⟨p, by rw [wd_nd, hw]⟩
      exact ⟨q.concat hadj, by rw [SimpleGraph.Walk.length_concat, hq]⟩

variable (S)

/-- The graph is connected. -/
theorem connected : S.gr.Connected := by
  have : Nonempty (Fin S.size) := ⟨S.root⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨p, -⟩ := walk_root _ u rfl
  obtain ⟨q, -⟩ := walk_root _ v rfl
  exact p.reachable.symm.trans q.reachable

/-- The distance from the root is the length of the word. -/
theorem dist_root (v : Fin S.size) : S.gr.dist S.root v = (S.wd v).length := by
  apply le_antisymm
  · obtain ⟨q, hq⟩ := walk_root _ v rfl
    exact (SimpleGraph.dist_le q).trans hq.le
  · obtain ⟨q, hq⟩ := (S.connected S.root v).exists_walk_length_eq_dist
    obtain ⟨x, hx, e⟩ := word_of_walk q
    rw [mem_bll] at hx
    have e0 : S.wd S.root = [] := wd_nd _ _
    rw [e0, act_nil hx.1] at e
    rw [e, ← hq]; exact hx.2

/-- **The graph is a tree**: it is connected, and its edges are the nodes other than the root. -/
theorem isTree : S.gr.IsTree := by
  classical
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨S.connected, ?_⟩
  have hroot : ∀ v, v ≠ S.root → ∃ p w, S.wd v = p :: w := by
    intro v hv
    cases h : S.wd v with
    | nil => exact absurd (wd_inj (h.trans (wd_nd _ _).symm)) hv
    | cons p w => exact ⟨p, w, rfl⟩
  have htail : ∀ v, (S.wd v).tail ∈ bll S.σ S.R := by
    intro v
    have := mem_bll.1 (wd_mem v)
    rw [mem_bll]
    cases h : S.wd v with
    | nil => exact ⟨trivial, Nat.zero_le _⟩
    | cons p w =>
      rw [h] at this
      exact ⟨this.1.2, by have := this.2; simp only [List.length_cons] at this; simp; omega⟩
  let par : Fin S.size → Fin S.size := fun v => S.nd (S.wd v).tail (htail v)
  have hpar : ∀ v, S.wd (par v) = (S.wd v).tail := fun v => wd_nd _ _
  let f : {v // v ≠ S.root} → S.gr.edgeSet := fun v => ⟨s(v.1, par v.1), by
    obtain ⟨p, w, h⟩ := hroot v.1 v.2
    rw [SimpleGraph.mem_edgeSet]
    exact Or.inl ⟨p, by rw [hpar, h]; rfl⟩⟩
  have hbij : Function.Bijective f := by
    constructor
    · rintro ⟨u, hu⟩ ⟨v, hv⟩ h
      have h := congrArg Subtype.val h
      simp only [f, Sym2.eq_iff] at h
      apply Subtype.ext
      rcases h with h | ⟨h1, h2⟩
      · exact h.1
      · obtain ⟨p, w, e⟩ := hroot u hu
        obtain ⟨p', w', e'⟩ := hroot v hv
        have a1 := congrArg (fun x => (S.wd x).length) h1
        have a2 := congrArg (fun x => (S.wd x).length) h2
        simp only [hpar, e, e', List.tail_cons, List.length_cons] at a1 a2
        omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | h u v =>
        have key : ∀ u v, (∃ p, S.wd u = p :: S.wd v) → ∃ h : u ≠ S.root, par u = v := by
          rintro u v ⟨p, h⟩
          refine ⟨fun h0 => ?_, wd_inj (by rw [hpar, h]; rfl)⟩
          rw [h0] at h
          have : S.wd S.root = [] := wd_nd _ _
          rw [this] at h; simp at h
        rw [SimpleGraph.mem_edgeSet] at he
        rcases he with he | he
        · obtain ⟨h, e⟩ := key u v he
          exact ⟨⟨u, h⟩, Subtype.ext (by simp only [f, e])⟩
        · obtain ⟨h, e⟩ := key v u he
          exact ⟨⟨v, h⟩, Subtype.ext (by simp only [f, e]; exact Sym2.eq_swap)⟩
  rw [← Nat.card_eq_of_bijective f hbij, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have : 0 < Fintype.card (Fin S.size) := Fintype.card_pos_iff.2 ⟨S.root⟩
  omega

/-- An inner node has `Δ` neighbours. -/
theorem nbrCount_inner [DecidableRel S.gr.Adj] (v : Fin S.size) (h : (S.wd v).length < S.R) :
    nbrCount S.gr v = S.Δ := by
  classical
  unfold nbrCount
  have e : Finset.univ.filter (S.gr.Adj v) = Finset.univ.image (S.pg.nbr v) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    rw [S.compat]
    refine ⟨fun ⟨q, _, hq⟩ => ⟨q, hq⟩, fun ⟨q, hq⟩ => ⟨q, ?_, hq⟩⟩
    show q.val < S.deg (S.wd v)
    unfold deg; rw [ite_eq_left h]; exact q.isLt
  rw [e, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro p q hpq
  have := congrArg S.wd hpq
  have e1 : ∀ q, S.wd (S.pg.nbr v q) = next S.σ (S.wd v) q := fun q =>
    (wd_nd _ _).trans (ite_eq_left h)
  rw [e1, e1] at this
  exact next_inj this

/-- A leaf has one neighbour. -/
theorem nbrCount_leaf [DecidableRel S.gr.Adj] (v : Fin S.size) (h : ¬ (S.wd v).length < S.R) :
    nbrCount S.gr v ≤ 1 := by
  unfold nbrCount
  rw [Finset.card_le_one]
  have e : ∀ u, S.gr.Adj v u → S.wd u = (S.wd v).tail := by
    intro u hu
    rcases hu with ⟨p, hp⟩ | ⟨p, hp⟩
    · rw [hp]; rfl
    · have := (mem_bll.1 (wd_mem u)).2
      rw [hp] at this
      simp only [List.length_cons] at this; omega
  intro a ha b hb
  exact wd_inj ((e a (Finset.mem_filter.1 ha).2).trans (e b (Finset.mem_filter.1 hb).2).symm)

end Shape

/-! ## 3. The instance -/

section inst

variable (σ₀ : Start) (S : Shape) (k : ℕ) (hk : 1 ≤ k) (st : Fin k → Fin S.size) (lab : Fin k → ℕ)

/-- **The instance**: `k` agents on the finite `Δ`-regular tree. -/
noncomputable def treeOf : GraphAgentInstance where
  n := S.size
  D := S.Δ
  G := S.pg
  H := S.gr
  hAdj := Classical.decRel _
  compat := S.compat
  team := k
  hteam := hk
  start := st
  labels := lab
  blackHole := S.root
  goodCount := k
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := S.root

/-- The instance is well formed for distinct positive labels. -/
theorem treeOf_ok (hinj : Function.Injective lab) (hpos : ∀ i, 0 < lab i) :
    (syncParts σ₀).arbitraryInstanceOk (syncAxes σ₀) (treeOf S k hk st lab) := by
  have htree := S.isTree
  exact ⟨hk, hinj, hpos, ⟨hk, le_rfl, fun _ => rfl⟩, trivial, htree, fun _ => htree.1,
    fun _ _ _ huv => huv.symm, hk,
    ⟨inferInstanceAs (Countable (Fin S.size)), fun _ => Set.toFinite _⟩, rfl,
    LabelSpaceOk.of_zero _ _ rfl⟩

/-- The class of the `Δ`-regular finite trees: every inner node has degree `Δ`
([Bhagat2024Deterministic] §4 p. 25). -/
def RegularOfDegree (Δ : ℕ) (w : GraphAgentInstance) : Prop :=
  InternalRegular w ∧ largestDegree w = Δ

/-- The instance is a regular tree of degree `Δ`. -/
theorem treeOf_regular : RegularOfDegree S.Δ (treeOf S k hk st lab) := by
  let _ : DecidableRel S.gr.Adj := Classical.decRel _
  have h2 := S.two_le
  have hroot : (S.wd S.root).length < S.R := by
    have e : S.wd S.root = [] := Shape.wd_nd _ _
    rw [e]; exact S.one_le
  have hle : ∀ v : Fin S.size, nbrCount S.gr v ≤ S.Δ := by
    intro v
    by_cases h : (S.wd v).length < S.R
    · exact (S.nbrCount_inner v h).le
    · exact (S.nbrCount_leaf v h).trans (by omega)
  refine ⟨⟨?_, S.Δ, fun v hv => ?_⟩, le_antisymm (Finset.sup_le fun v _ => hle v) ?_⟩
  · show 2 ≤ S.size
    have h := Finset.card_le_univ (Finset.univ.filter (S.gr.Adj S.root))
    have e : (Finset.univ.filter (S.gr.Adj S.root)).card = S.Δ := S.nbrCount_inner S.root hroot
    rw [e, Fintype.card_fin] at h
    omega
  · change 2 ≤ nbrCount S.gr v at hv
    by_cases h : (S.wd v).length < S.R
    · exact S.nbrCount_inner v h
    · have := S.nbrCount_leaf v h
      omega
  · refine (S.nbrCount_inner S.root hroot).ge.trans ?_
    exact Finset.le_sup (f := fun v : Fin S.size => nbrCount S.gr v) (Finset.mem_univ S.root)

end inst

/-! ## 4. The lone run -/

section solo

variable {Δ : ℕ} (σ : Fin Δ → Fin Δ) (p : GraphAgentProgram)

/-- What a lone agent sees at a node at distance at least two from the leaves: nothing that depends
on the node ([Bhagat2024Deterministic] p. 19: "an agent … cannot learn anything"). -/
def innerView (l : p.Mem Δ) : AgentSnap (Fin p.agents) (p.Mem Δ) (Fin Δ) ℕ ℕ where
  entry := l.mem.entry
  degree := Δ
  arrival := σ
  own := l
  others := fun _ => none
  board := 0
  extra := 1

/-- The effect of an action on the word walked so far. -/
def walked (u : List (Fin Δ)) : AgentAct (Fin Δ) → List (Fin Δ)
  | .stay => u
  | .leave q => next σ u q
  | .terminate => u

/-- **The lone run** of a label: state, light and reduced word walked after `t` rounds. -/
noncomputable def lone (l : ℕ) : ℕ → Fin p.states × p.Mem Δ × List (Fin Δ)
  | 0 => (p.init, ⟨(p.initLight Δ).mem, some l, (p.initLight Δ).reg⟩, [])
  | t + 1 =>
    let o := p.computeFixed Δ (lone l t).1 (innerView σ p (lone l t).2.1)
    (o.1, o.2.1, walked σ (lone l t).2.2 o.2.2)

/-- The word walked is reduced. -/
theorem lone_red (l t : ℕ) : Red σ (lone σ p l t).2.2 := by
  induction t with
  | zero => trivial
  | succ t ih =>
    show Red σ (walked σ (lone σ p l t).2.2 _)
    generalize (p.computeFixed Δ (lone σ p l t).1 (innerView σ p (lone σ p l t).2.1)).2.2 = act
    cases act with
    | stay => exact ih
    | leave q => exact red_next ih q
    | terminate => exact ih

/-- After `t` rounds the word has at most `t` letters. -/
theorem lone_length (l t : ℕ) : (lone σ p l t).2.2.length ≤ t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    show (walked σ (lone σ p l t).2.2 _).length ≤ t + 1
    generalize (p.computeFixed Δ (lone σ p l t).1 (innerView σ p (lone σ p l t).2.1)).2.2 = act
    cases act with
    | stay => exact ih.trans (Nat.le_succ t)
    | leave q => exact (length_next _ q).trans (Nat.succ_le_succ ih)
    | terminate => exact ih.trans (Nat.le_succ t)

end solo

/-! ## 5. The synchronous run -/

section sync

variable (σ₀ : Start) (S : Shape) (k : ℕ) (hk : 1 ≤ k) (st : Fin k → Fin S.size) (lab : Fin k → ℕ)
  (p : GraphAgentProgram) (h : p.agents = (treeOf S k hk st lab).team)

/-- The environment: empty whiteboards. -/
def emptyEnv : (graphAgentSystem (treeOf S k hk st lab) p).Adv := ⟨fun _ => 0, ()⟩

/-- **The synchronous run** on the tree. -/
noncomputable def syncRun :
    ℕ → Common.Configuration (graphAgentSystem (treeOf S k hk st lab) p) p.stateType
  | 0 => (syncParts σ₀).initialConf (treeOf S k hk st lab) p h
  | t + 1 => Common.step (graphAgentSystem (treeOf S k hk st lab) p)
      (p.toAlgorithm (treeOf S k hk st lab)) Set.univ (emptyEnv S k hk st lab p) (syncRun t)

/-- The view of a lone agent at a node at distance at least two from the leaves. -/
theorem look_inner (c : Fin p.agents → (graphAgentSystem (treeOf S k hk st lab) p).Pos ×
      (graphAgentSystem (treeOf S k hk st lab) p).Light) (i : Fin p.agents)
    (hapart : ∀ j, j ≠ i → (c j).1 ≠ (c i).1) (v : Fin S.size) (hv : (c i).1 = v)
    (h2 : (S.wd v).length + 2 ≤ S.R) :
    (graphAgentSystem (treeOf S k hk st lab) p).look (emptyEnv S k hk st lab p) c i =
      innerView S.σ p (c i).2 := by
  have hdeg : S.deg (S.wd v) = S.Δ := by unfold Shape.deg; exact ite_eq_left (by omega)
  show AgentSnap.mk _ _ _ _ _ _ _ _ = innerView S.σ p (c i).2
  unfold innerView
  congr 1
  · show S.deg (S.wd (c i).1) = S.Δ
    rw [hv, hdeg]
  · funext q
    show (if q.val < S.deg (S.wd (c i).1) then S.rv (S.wd (c i).1) q else q) = _
    rw [hv, hdeg]
    refine (ite_eq_left (show q.val < S.Δ from q.isLt)).trans ?_
    have := length_next (σ := S.σ) (S.wd v) q
    exact (ite_eq_left (by omega)).trans (ite_eq_left (by omega))
  · funext j
    split_ifs with h1 h2
    · rfl
    · exact absurd h2 (hapart j h1)
    · rfl
  · dsimp only
    rw [Finset.card_eq_one]
    refine ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hj => Classical.byContradiction fun hne => hapart j hne hj, fun hj => hj ▸ rfl⟩

/-- A move at an inner node is a step of the word. -/
theorem move_inner (c : Fin p.agents → (graphAgentSystem (treeOf S k hk st lab) p).Pos ×
      (graphAgentSystem (treeOf S k hk st lab) p).Light) (i : Fin p.agents)
    (a : AgentAct (Fin S.Δ)) (v v' : Fin S.size) (hv : (c i).1 = v)
    (h2 : (S.wd v).length + 2 ≤ S.R)
    (hv' : (graphAgentSystem (treeOf S k hk st lab) p).move (emptyEnv S k hk st lab p) c i a =
      v') : S.wd v' = walked S.σ (S.wd v) a := by
  have hdeg : S.deg (S.wd v) = S.Δ := by unfold Shape.deg; exact ite_eq_left (by omega)
  subst hv
  cases a with
  | stay => subst hv'; rfl
  | terminate => subst hv'; rfl
  | leave q =>
    have e : v' = S.pg.nbr (c i).1 q := by
      rw [← hv']
      refine ite_eq_left ?_
      show q.val < S.deg (S.wd (c i).1)
      rw [hdeg]; exact q.isLt
    rw [e]
    exact (Shape.wd_nd _ _).trans (ite_eq_left (by omega))

/-- **Before the agents meet, and while they are far from the leaves, the synchronous run is the
lone runs.** -/
theorem sync_lone (T : ℕ) (hst : ∀ i, (S.wd (st i)).length + T + 2 ≤ S.R) (t : ℕ) (ht : t ≤ T)
    (hapart : ∀ s < t, ∀ i j : Fin p.agents, i ≠ j →
      (syncRun σ₀ S k hk st lab p h s i).1.1 ≠ (syncRun σ₀ S k hk st lab p h s j).1.1)
    (i : Fin p.agents) :
    ∃ v : Fin S.size, (syncRun σ₀ S k hk st lab p h t i).1.1 = v ∧
      S.wd v = act S.σ (S.wd (st (Fin.cast h i))) (lone S.σ p (lab (Fin.cast h i)) t).2.2 ∧
      (syncRun σ₀ S k hk st lab p h t i).1.2 = (lone S.σ p (lab (Fin.cast h i)) t).2.1 ∧
      (syncRun σ₀ S k hk st lab p h t i).2 = (lone S.σ p (lab (Fin.cast h i)) t).1 := by
  induction t generalizing i with
  | zero => exact ⟨st (Fin.cast h i), rfl, rfl, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨v, hv, hval, hlight, hstate⟩ :=
      ih (by omega) (fun s hs => hapart s (by omega)) i
    have hlen := lone_length S.σ p (lab (Fin.cast h i)) t
    have hs := hst (Fin.cast h i)
    have h2 : (S.wd v).length + 2 ≤ S.R := by
      have := length_act (σ := S.σ) (S.wd (st (Fin.cast h i)))
        (lone S.σ p (lab (Fin.cast h i)) t).2.2
      rw [hval]; omega
    set c := syncRun σ₀ S k hk st lab p h t with hc
    have hlook := look_inner S k hk st lab p (fun j => (c j).1) i
      (fun j hj => hapart t (by omega) j i hj) v hv h2
    have hcomp : (p.toAlgorithm (treeOf S k hk st lab)).compute (c i).2
        ((graphAgentSystem (treeOf S k hk st lab) p).look (emptyEnv S k hk st lab p)
          (fun j => (c j).1) i) =
        p.computeFixed S.Δ (lone S.σ p (lab (Fin.cast h i)) t).1
          (innerView S.σ p (lone S.σ p (lab (Fin.cast h i)) t).2.1) := by
      rw [hlook, hstate]
      exact congrArg (fun z => p.computeFixed S.Δ (lone S.σ p (lab (Fin.cast h i)) t).1
        (innerView S.σ p z)) hlight
    have hpos := Common.step_active_position (graphAgentSystem (treeOf S k hk st lab) p)
      (p.toAlgorithm (treeOf S k hk st lab)) Set.univ (emptyEnv S k hk st lab p) c (Set.mem_univ i)
    have hli := Common.step_active_light (graphAgentSystem (treeOf S k hk st lab) p)
      (p.toAlgorithm (treeOf S k hk st lab)) Set.univ (emptyEnv S k hk st lab p) c (Set.mem_univ i)
    have hsta := Common.step_active (graphAgentSystem (treeOf S k hk st lab) p)
      (p.toAlgorithm (treeOf S k hk st lab)) Set.univ (emptyEnv S k hk st lab p) c (Set.mem_univ i)
    rw [hcomp] at hpos hli hsta
    refine ⟨_, rfl, ?_, hli, hsta⟩
    have hmv := move_inner S k hk st lab p (fun j => (c j).1) i _ v _ hv h2 hpos.symm
    refine hmv.trans ?_
    rw [hval]
    show _ = act S.σ _ (walked S.σ (lone S.σ p (lab (Fin.cast h i)) t).2.2 _)
    generalize (p.computeFixed S.Δ (lone S.σ p (lab (Fin.cast h i)) t).1
      (innerView S.σ p (lone S.σ p (lab (Fin.cast h i)) t).2.1)).2.2 = a
    cases a with
    | stay => rfl
    | terminate => rfl
    | leave q => exact (act_next S.inv (mem_bll.1 (Shape.wd_mem _)).1 _ q).symm

end sync

/-! ## 6. Two agents, one on the root -/

section two

variable (S : Shape) (x : List (Fin S.Δ)) (hx : x ∈ bll S.σ S.R) (a b : ℕ)

/-- The start nodes: the root and the node `x`. -/
noncomputable def rootAnd (i : Fin 2) : Fin S.size := if i.val = 0 then S.root else S.nd x hx

/-- **The witness**: label `a` on the root and label `b` on the node `x`. -/
noncomputable def pairOn : GraphAgentInstance :=
  treeOf S 2 (by norm_num) (rootAnd S x hx) (fun i => if i.val = 0 then a else b)

/-- The word of the root. -/
theorem wd_root : S.wd S.root = [] := Shape.wd_nd _ _

/-- The initial distance is the depth of `x`. -/
theorem pairOn_distance :
    GraphAgentsArbitraryLabels.startDistance (pairOn S x hx a b) = x.length := by
  have h01 : S.gr.dist (rootAnd S x hx 0) (rootAnd S x hx 1) = x.length := by
    have e0 : rootAnd S x hx 0 = S.root := rfl
    have e1 : rootAnd S x hx 1 = S.nd x hx := rfl
    rw [e0, e1, S.dist_root, Shape.wd_nd]
  apply le_antisymm
  · apply Finset.sup_le
    rintro ⟨i, j⟩ -
    change Fin 2 at i
    change Fin 2 at j
    show S.gr.dist (rootAnd S x hx i) (rootAnd S x hx j) ≤ x.length
    fin_cases i <;> fin_cases j
    · simp
    · exact h01.le
    · rw [SimpleGraph.dist_comm]; exact h01.le
    · simp
  · refine h01.ge.trans ?_
    exact Finset.le_sup (f := fun ij : Fin 2 × Fin 2 =>
      S.gr.dist (rootAnd S x hx ij.1) (rootAnd S x hx ij.2))
      (Finset.mem_univ ((0 : Fin 2), (1 : Fin 2)))

/-- **The ball around a start has `z(d)` nodes**, the ball of the infinite `Δ`-regular tree. -/
theorem pairOn_ball : startBall (pairOn S x hx a b) = regularBall S.Δ x.length := by
  classical
  have hD := pairOn_distance S x hx a b
  have hball : startBall (pairOn S x hx a b) = Finset.univ.sup fun i : Fin 2 =>
      (Finset.univ.filter fun v : Fin S.size => S.gr.Reachable (rootAnd S x hx i) v ∧
        S.gr.dist (rootAnd S x hx i) v ≤ x.length).card := by
    unfold startBall
    rw [hD]
    refine Finset.sup_congr rfl fun i _ => ?_
    congr 1
  rw [hball, ← card_bll (σ := S.σ)]
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    have hsub : ((Finset.univ.filter fun v : Fin S.size =>
        S.gr.Reachable (rootAnd S x hx i) v ∧
          S.gr.dist (rootAnd S x hx i) v ≤ x.length).image S.wd) ⊆
        (bll S.σ x.length).image (act S.σ (S.wd (rootAnd S x hx i))) := by
      intro y hy
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
      obtain ⟨-, hr, hd⟩ := Finset.mem_filter.1 hv
      obtain ⟨q, hq⟩ := hr.exists_walk_length_eq_dist
      obtain ⟨u, hu, e⟩ := Shape.word_of_walk q
      rw [mem_bll] at hu
      exact Finset.mem_image.2 ⟨u, mem_bll.2 ⟨hu.1, by omega⟩, e.symm⟩
    rw [← Finset.card_image_of_injective _ (fun _ _ => Shape.wd_inj : Function.Injective S.wd)]
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  · refine le_trans ?_ (Finset.le_sup (Finset.mem_univ (0 : Fin 2)))
    have hsub : bll S.σ x.length ⊆ (Finset.univ.filter fun v : Fin S.size =>
        S.gr.Reachable (rootAnd S x hx 0) v ∧
          S.gr.dist (rootAnd S x hx 0) v ≤ x.length).image S.wd := by
      intro y hy
      have hy' := mem_bll.1 hy
      have hm : y ∈ bll S.σ S.R := mem_bll.2 ⟨hy'.1, hy'.2.trans (mem_bll.1 hx).2⟩
      refine Finset.mem_image.2 ⟨S.nd y hm, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        S.connected _ _, ?_⟩, Shape.wd_nd _ _⟩
      have e0 : rootAnd S x hx 0 = S.root := rfl
      rw [e0, S.dist_root, Shape.wd_nd]; exact hy'.2
    exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- The larger label is the label space. -/
theorem pairOn_labelSpace :
    GraphAgentsArbitraryLabels.labelSpace (pairOn S x hx a b) = max a b := by
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    show (if i.val = 0 then a else b) ≤ _
    split_ifs
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (GraphAgentsArbitraryLabels.label_le_space (pairOn S x hx a b) (0 : Fin 2))
      (GraphAgentsArbitraryLabels.label_le_space (pairOn S x hx a b) (1 : Fin 2))

end two

/-- **A run that stays apart**: an admitted run of `p` on `w`, simultaneous start, both agents active
in every round, with the agents on different nodes in the rounds `0, …, T`. -/
def ApartRun (σ₀ : Start) (p : GraphAgentProgram) (w : GraphAgentInstance) (T : ℕ) : Prop :=
  ∃ (hag : p.agents = w.team)
    (e : Common.RelaxedExecution (graphAgentSystem w p) (p.toAlgorithm w)),
    (∀ t, e.sched t = Set.univ) ∧ e.conf 0 = (syncParts σ₀).initialConf w p hag ∧
    (syncParts σ₀).execOk (syncAxes σ₀) w hag e ∧
    ∀ t, t ≤ T → ∀ i j : Fin p.agents, i ≠ j → (e.conf t i).1.1 ≠ (e.conf t j).1.1

/-- **The reduction to the lone runs**: if the words walked by the labels `a` and `b` never lead from
the root and from `x` to one node in the rounds `0, …, T`, the agents do not meet by then. -/
theorem apart_of_words (σ₀ : Start) (S : Shape) (p : GraphAgentProgram) (hA : p.agents = 2)
    (x : List (Fin S.Δ)) (hx : x ∈ bll S.σ S.R) (a b T : ℕ) (hR : x.length + T + 2 ≤ S.R)
    (hw : ∀ t ≤ T, (lone S.σ p a t).2.2 ≠ act S.σ x (lone S.σ p b t).2.2) :
    ApartRun σ₀ p (pairOn S x hx a b) T := by
  have hag : p.agents = (pairOn S x hx a b).team := hA
  refine ⟨hag,
    { conf := syncRun σ₀ _ _ _ _ _ p hag
      sched := fun _ => Set.univ
      adv := fun _ => emptyEnv _ _ _ _ _ p },
    fun _ => rfl, rfl,
    ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ => rfl, fun hf => absurd hf
      (show ¬ GraphAgentFamily.rendezvous = .blackHoleSearch by decide)⟩, ?_⟩
  have h0 : S.wd (rootAnd S x hx 0) = [] := wd_root S
  have h1 : S.wd (rootAnd S x hx 1) = x := Shape.wd_nd _ _
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro ht
  have hst : ∀ i : Fin 2, (S.wd (rootAnd S x hx i)).length + T + 2 ≤ S.R := by
    intro i
    fin_cases i
    · show (S.wd (rootAnd S x hx 0)).length + T + 2 ≤ S.R
      rw [h0]; simp only [List.length_nil]; omega
    · show (S.wd (rootAnd S x hx 1)).length + T + 2 ≤ S.R
      rw [h1]; exact hR
  -- the agents `0` and `1` are apart
  have key : ∀ i j : Fin p.agents, i.val = 0 → j.val = 1 →
      (syncRun σ₀ S 2 (by norm_num) (rootAnd S x hx) (fun i => if i.val = 0 then a else b) p hag
        t i).1.1 ≠ (syncRun σ₀ S 2 (by norm_num) (rootAnd S x hx)
        (fun i => if i.val = 0 then a else b) p hag t j).1.1 := by
    intro i j hi hj heq
    obtain ⟨v, hv, hv', -⟩ := sync_lone σ₀ S _ _ _ _ p hag T hst t ht
      (fun s hs => ih s hs (by omega)) i
    obtain ⟨u, hu, hu', -⟩ := sync_lone σ₀ S _ _ _ _ p hag T hst t ht
      (fun s hs => ih s hs (by omega)) j
    obtain rfl : v = u := hv.symm.trans (heq.trans hu)
    have ei : Fin.cast hag i = (0 : Fin 2) := Fin.ext hi
    have ej : Fin.cast hag j = (1 : Fin 2) := Fin.ext hj
    let F : Fin 2 → List (Fin S.Δ) := fun z =>
      act S.σ (S.wd (rootAnd S x hx z)) (lone S.σ p (if z.val = 0 then a else b) t).2.2
    have hv2 : S.wd v = act S.σ (S.wd (rootAnd S x hx 0)) (lone S.σ p a t).2.2 :=
      hv'.trans (congrArg F ei)
    have hu2 : S.wd v = act S.σ (S.wd (rootAnd S x hx 1)) (lone S.σ p b t).2.2 :=
      hu'.trans (congrArg F ej)
    rw [h0, act_nil (lone_red S.σ p a t)] at hv2
    rw [h1] at hu2
    exact hw t ht (hv2.symm.trans hu2)
  intro i j hij heq
  have hi2 : i.val < 2 := hA ▸ i.isLt
  have hj2 : j.val < 2 := hA ▸ j.isLt
  have hne : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
  rcases (show (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) by omega) with ⟨hi, hj⟩ | ⟨hi, hj⟩
  · exact key i j hi hj heq
  · exact key j i hj hi heq.symm

/-! ## 7. The two terms -/

/-- **The ball term, on the words** ([Bhagat2024Deterministic] Theorem 2.2, the count): for two
labels there is a node at depth `d ≥ 1` from which the second agent does not meet the first one, from
the root, in fewer rounds than there are nodes at depth `d`. -/
theorem exists_far_start {Δ : ℕ} (σ : Fin Δ → Fin Δ) (hσ : ∀ q, σ (σ q) = q)
    (g g' : ℕ → List (Fin Δ)) (h0 : g 0 = []) (h0' : g' 0 = []) (d T : ℕ)
    (hT : T < (sph σ (d + 1)).card) :
    ∃ x ∈ sph σ (d + 1), ∀ t ≤ T, g t ≠ act σ x (g' t) := by
  classical
  by_contra hcon
  push Not at hcon
  choose! f hf using hcon
  have hcard := Finset.card_le_card_of_injOn (s := sph σ (d + 1)) (t := Finset.Icc 1 T) f
    (by
      intro x hx
      obtain ⟨h1, h2⟩ := hf x hx
      refine Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 fun hz => ?_, h1⟩)
      rw [hz, h0, h0'] at h2
      have := (mem_sph.1 hx).2
      have h3 : [] = x := h2
      rw [← h3] at this; simp at this)
    (by
      intro x hx y hy hxy
      have e1 := (hf x hx).2
      have e2 := (hf y hy).2
      rw [← hxy] at e2
      exact act_inj hσ (mem_sph.1 hx).1 (mem_sph.1 hy).1 _ (e1.symm.trans e2))
  rw [Nat.card_Icc] at hcard
  omega

/-- The tree of degree `Δ` in which the ports `0` and `1` are the two directions of lines, and every
other edge has one port number at both ends. -/
def swap01 (Δ : ℕ) (h : 2 ≤ Δ) (q : Fin Δ) : Fin Δ :=
  if q.val = 0 then ⟨1, by omega⟩ else if q.val = 1 then ⟨0, by omega⟩ else q

/-- The other end's port of the other end's port. -/
theorem swap01_inv (Δ : ℕ) (h : 2 ≤ Δ) (q : Fin Δ) : swap01 Δ h (swap01 Δ h q) = q := by
  apply Fin.ext
  unfold swap01
  by_cases h0 : q.val = 0
  · simp [h0]
  · by_cases h1 : q.val = 1
    · simp [h1]
    · simp [h0, h1]

/-- The step along the lines: port `0` forward, port `1` backward, the others not at all. -/
def sgn {Δ : ℕ} (q : Fin Δ) : ℤ := if q.val = 0 then 1 else if q.val = 1 then -1 else 0

/-- The way back has the opposite sign. -/
theorem sgn_swap (Δ : ℕ) (h : 2 ≤ Δ) (q : Fin Δ) : sgn (swap01 Δ h q) = -sgn q := by
  unfold swap01 sgn
  by_cases h0 : q.val = 0
  · simp [h0]
  · by_cases h1 : q.val = 1
    · simp [h1]
    · simp [h0, h1]

/-- **The projection to the line**: the other branches are contracted. -/
def height {Δ : ℕ} : List (Fin Δ) → ℤ
  | [] => 0
  | q :: w => height w + sgn q

/-- The projection of a step. -/
theorem height_next (Δ : ℕ) (h : 2 ≤ Δ) (w : List (Fin Δ)) (q : Fin Δ) :
    height (next (swap01 Δ h) w q) = height w + sgn q := by
  by_cases hq : q ∈ allowed (swap01 Δ h) w
  · rw [next_of_mem hq]; rfl
  · obtain ⟨p, w', rfl, e, h2⟩ := next_of_not_mem hq
    rw [h2, e, sgn_swap]; simp only [height]; ring

/-- The projection of a walk. -/
theorem height_act (Δ : ℕ) (h : 2 ≤ Δ) (v u : List (Fin Δ)) :
    height (act (swap01 Δ h) v u) = height v + height u := by
  induction u with
  | nil => simp [act, height]
  | cons p u ih => simp only [act, height]; rw [height_next, ih]; ring

/-- The node `d` steps along port `0`. -/
theorem line_red (Δ : ℕ) (h : 2 ≤ Δ) (d : ℕ) :
    Red (swap01 Δ h) (List.replicate d ⟨0, by omega⟩) := by
  induction d with
  | zero => trivial
  | succ d ih =>
    refine ⟨?_, ih⟩
    cases d with
    | zero => exact Finset.mem_univ _
    | succ d =>
      refine Finset.mem_erase.2 ⟨fun he => ?_, Finset.mem_univ _⟩
      have := congrArg Fin.val he
      simp [swap01] at this

/-- The projection of that node is `d`. -/
theorem line_height (Δ : ℕ) (h : 2 ≤ Δ) (d : ℕ) :
    height (List.replicate d (⟨0, by omega⟩ : Fin Δ)) = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp only [List.replicate_succ, height]; rw [ih]; simp [sgn]

/-- The projected lone run has speed at most one. -/
theorem height_lone (Δ : ℕ) (h : 2 ≤ Δ) (p : GraphAgentProgram) (l t : ℕ) :
    height (lone (swap01 Δ h) p l t).2.2 - 1 ≤ height (lone (swap01 Δ h) p l (t + 1)).2.2 ∧
      height (lone (swap01 Δ h) p l (t + 1)).2.2 ≤ height (lone (swap01 Δ h) p l t).2.2 + 1 := by
  show _ ≤ height (walked (swap01 Δ h) (lone (swap01 Δ h) p l t).2.2 _) ∧
    height (walked (swap01 Δ h) (lone (swap01 Δ h) p l t).2.2 _) ≤ _
  generalize (p.computeFixed Δ (lone (swap01 Δ h) p l t).1
    (innerView (swap01 Δ h) p (lone (swap01 Δ h) p l t).2.1)).2.2 = act
  cases act with
  | stay => simp only [walked]; omega
  | terminate => simp only [walked]; omega
  | leave q =>
    simp only [walked]
    rw [height_next]
    have : -1 ≤ sgn q ∧ sgn q ≤ 1 := by unfold sgn; split_ifs <;> omega
    omega

/-- What the two hard instances have in common. -/
structure Witness (σ₀ : Start) (Δ d : ℕ) (w : GraphAgentInstance) : Prop where
  /-- two agents -/
  team : w.team = 2
  /-- the instance is well formed -/
  ok : (syncParts σ₀).arbitraryInstanceOk (syncAxes σ₀) w
  /-- a regular tree of degree `Δ` -/
  regular : RegularOfDegree Δ w
  /-- the initial distance -/
  dist : GraphAgentsArbitraryLabels.startDistance w = d
  /-- the ball around a start is the ball of the infinite tree -/
  ball : startBall w = regularBall Δ d

/-- The two-agent instance is a witness. -/
theorem pairOn_witness (σ₀ : Start) (S : Shape) (x : List (Fin S.Δ)) (hx : x ∈ bll S.σ S.R)
    (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (hab : a ≠ b) :
    Witness σ₀ S.Δ x.length (pairOn S x hx a b) where
  team := rfl
  ok := by
    refine treeOf_ok σ₀ _ _ _ _ _ ?_ ?_
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      show 0 < if i.val = 0 then a else b
      split_ifs <;> assumption
  regular := treeOf_regular _ _ _ _ _
  dist := pairOn_distance S x hx a b
  ball := pairOn_ball S x hx a b

/-- **[Bhagat2024Deterministic] Theorem 2.2** (p. 19), the hard run: for every port labelling `σ` of
the inner edges (`σ = id`, equal ports at both ends, is the source's), every degree `Δ`, distance
`d + 1`, two-agent program and two labels, there is a finite tree with this labelling and a start `x`
from which the agents are apart in the rounds `0, …, Δ (Δ-1)^d - 1`. -/
theorem ball_run (σ₀ : Start) {Δ : ℕ} (hΔ : 2 ≤ Δ) (σ : Fin Δ → Fin Δ) (hσ : ∀ q, σ (σ q) = q)
    (p : GraphAgentProgram) (hA : p.agents = 2) (d a b : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) :
    ∃ (R : ℕ) (hR : 1 ≤ R) (x : List (Fin Δ)) (hx : x ∈ bll σ R),
      Witness σ₀ Δ (d + 1) (pairOn ⟨Δ, R, σ, hσ, hΔ, hR⟩ x hx a b) ∧
      GraphAgentsArbitraryLabels.labelSpace (pairOn ⟨Δ, R, σ, hσ, hΔ, hR⟩ x hx a b) = max a b ∧
      ApartRun σ₀ p (pairOn ⟨Δ, R, σ, hσ, hΔ, hR⟩ x hx a b) (Δ * (Δ - 1) ^ d - 1) := by
  have hpos : 0 < Δ * (Δ - 1) ^ d := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
  obtain ⟨T, hT⟩ : ∃ T, T = Δ * (Δ - 1) ^ d - 1 := ⟨_, rfl⟩
  obtain ⟨x, hx, hfar⟩ := exists_far_start σ hσ (fun t => (lone σ p a t).2.2)
    (fun t => (lone σ p b t).2.2) rfl rfl d T (by rw [card_sph]; omega)
  rw [← hT]
  rw [mem_sph] at hx
  obtain ⟨R, hRT⟩ : ∃ R, R = d + 1 + T + 2 := ⟨_, rfl⟩
  have hR : 1 ≤ R := by omega
  have hxS : x ∈ bll σ R := mem_bll.2 ⟨hx.1, by omega⟩
  have hw := pairOn_witness σ₀ ⟨Δ, R, σ, hσ, hΔ, hR⟩ x hxS a b ha hb hab
  rw [hx.2] at hw
  exact ⟨R, hR, x, hxS, hw, pairOn_labelSpace ⟨Δ, R, σ, hσ, hΔ, hR⟩ x hxS a b,
    apart_of_words σ₀ ⟨Δ, R, σ, hσ, hΔ, hR⟩ p hA x hxS a b T
      (by show x.length + T + 2 ≤ R; omega) hfar⟩

/-- **[Bhagat2024Deterministic] Corollary 2.3** (p. 20), the hard run of the term `d log L` for every
degree `Δ ≥ 2`: labels of `[4^N, 2·4^N)` whose agents are apart in the first `N h` rounds. -/
theorem label_run (σ₀ : Start) {Δ : ℕ} (hΔ : 2 ≤ Δ) (p : GraphAgentProgram) (hA : p.agents = 2)
    (N h d : ℕ) (hN : 1 ≤ N) (hh : 0 < h) (hd : 3 * h ≤ d ∨ (h = 1 ∧ 1 ≤ d)) :
    ∃ w, Witness σ₀ Δ d w ∧ Nat.log2 (GraphAgentsArbitraryLabels.labelSpace w) = 2 * N ∧
      ApartRun σ₀ p w (N * h) := by
  obtain ⟨a, b, ha1, ha2, hb1, hb2, hab, hclose⟩ := exists_close_labels
    (fun l t => height (lone (swap01 Δ hΔ) p l t).2.2) (fun _ => rfl)
    (fun l t => height_lone Δ hΔ p l t) N h d hN hh hd
  have h4 : 0 < 4 ^ N := by positivity
  let S : Shape := ⟨Δ, d + N * h + 2, swap01 Δ hΔ, swap01_inv Δ hΔ, hΔ, by omega⟩
  let x : List (Fin S.Δ) := List.replicate d ⟨0, by show 0 < Δ; omega⟩
  have hlen : x.length = d := List.length_replicate
  have hxS : x ∈ bll S.σ S.R :=
    mem_bll.2 ⟨line_red Δ hΔ d, by rw [hlen]; show d ≤ d + N * h + 2; omega⟩
  have hw := pairOn_witness σ₀ S x hxS a b (by omega) (by omega) hab
  rw [hlen] at hw
  refine ⟨pairOn S x hxS a b, hw, ?_, apart_of_words σ₀ S p hA x hxS a b _ (by rw [hlen]) ?_⟩
  · rw [pairOn_labelSpace]
    have e : 4 ^ N = 2 ^ (2 * N) := by rw [pow_mul]; norm_num
    rw [e] at ha1 ha2 hb1 hb2
    have h1 := (Nat.le_log2 (n := max a b) (k := 2 * N) (by omega)).2 (by omega)
    have h2 := (Nat.log2_lt (n := max a b) (k := 2 * N + 1) (by omega)).2
      (by rw [pow_succ]; omega)
    omega
  · intro t ht he
    have he := congrArg height he
    have e1 : height (act S.σ x (lone S.σ p b t).2.2) =
        height x + height (lone S.σ p b t).2.2 := height_act Δ hΔ _ _
    have e2 : height x = d := line_height Δ hΔ d
    rw [e1, e2] at he
    have h1 : height (lone S.σ p a t).2.2 - height (lone S.σ p b t).2.2 < d := (hclose t ht).1
    omega

/-! ## 8. Both terms together -/

/-- **[Bhagat2024Deterministic] Corollary 2.3 for each degree `Δ ≥ 3`**, for any time measure `τ`
that is at least the length of every run that stays apart: one constant, `30`, for all degrees `Δ`,
distances `d ≥ 1` and label sizes `log₂ L = 2N`. -/
theorem both_terms (σ₀ : Start) (p : GraphAgentProgram) (hA : p.agents = 2)
    (bd : GraphAgentInstance → Prop) (τ : GraphAgentInstance → ℕ)
    (hτ : ∀ w T, ApartRun σ₀ p w T → ¬ bd w ∨ T + 1 ≤ τ w)
    {Δ : ℕ} (hΔ : 3 ≤ Δ) (d N : ℕ) (hd : 1 ≤ d) (hN : 1 ≤ N) :
    ∃ w, Witness σ₀ Δ d w ∧ Nat.log2 (GraphAgentsArbitraryLabels.labelSpace w) = 2 * N ∧
      (¬ bd w ∨ regularBall Δ d + d * (2 * N + 1) ≤ 30 * τ w) := by
  by_cases hbig : regularBall Δ d ≤ d * (2 * N + 1)
  · obtain ⟨h, hh, hh3, hh5⟩ : ∃ h, 0 < h ∧ (3 * h ≤ d ∨ (h = 1 ∧ 1 ≤ d)) ∧ d ≤ 5 * h := by
      by_cases h3 : 3 ≤ d
      · exact ⟨d / 3, by omega, by omega, by omega⟩
      · exact ⟨1, by omega, by omega, by omega⟩
    obtain ⟨w, hw, hlog, hrun⟩ := label_run σ₀ (Δ := Δ) (by omega) p hA N h d hN hh hh3
    refine ⟨w, hw, hlog, (hτ w _ hrun).imp id fun ht => ?_⟩
    have h1 : d * (2 * N + 1) ≤ 5 * h * (3 * N) := Nat.mul_le_mul hh5 (by omega)
    have h2 : 5 * h * (3 * N) = 15 * (N * h) := by ring
    omega
  · obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
    have h4 : 4 ≤ 4 ^ N := by
      calc 4 = 4 ^ 1 := rfl
        _ ≤ 4 ^ N := Nat.pow_le_pow_right (by norm_num) hN
    obtain ⟨R, hR, x, hx, hw, hL, hrun⟩ := ball_run σ₀ (Δ := Δ) (by omega) id (fun _ => rfl) p hA e
      (4 ^ N) (4 ^ N + 1) (by omega) (by omega) (by omega)
    refine ⟨_, hw, ?_, (hτ _ _ hrun).imp id fun ht => ?_⟩
    · rw [hL, max_eq_right (Nat.le_add_right _ 1)]
      have e4 : 4 ^ N = 2 ^ (2 * N) := by rw [pow_mul]; norm_num
      rw [e4] at h4 ⊢
      have h1 := (Nat.le_log2 (n := 2 ^ (2 * N) + 1) (k := 2 * N) (by omega)).2 (by omega)
      have h2 := (Nat.log2_lt (n := 2 ^ (2 * N) + 1) (k := 2 * N + 1) (by omega)).2
        (by rw [pow_succ]; omega)
      omega
    · have h1 := regularBall_le hΔ e
      omega

/-- **From hard instances to the three terms of the row**: `Ω(z(d))`, `Ω(d log L)`, and `Ω(log L)` at
distance at most one, on a class `C`. -/
theorem three_terms (M : Model.WithNat "startBall") (C : M.World → Prop)
    (hard : ∀ alg : M.Algo,
      (∀ w, M.admits alg w → (C w ∧ M.startDistance w ≤ 1) → M.Solves alg w) →
      ∀ d N : ℕ, 1 ≤ d → 1 ≤ N → ∃ w, M.admits alg w ∧ C w ∧ M.startDistance w = d ∧
        Nat.log2 (M.labelSpace w) = 2 * N ∧ d ≤ M.q w ∧
        (¬ M.timeBounded alg w ∨ M.q w + d * (2 * N + 1) ≤ 30 * M.time alg w)) :
    NeedsOmegaTimeT M.toModel (fun w => M.q w) C ∧
      NeedsOmegaTimeT M.toModel (fun w => M.startDistance w * (Nat.log2 (M.labelSpace w) + 1)) C ∧
      NeedsOmegaTimeT M.toModel (fun w => Nat.log2 (M.labelSpace w) + 1)
        (fun w => C w ∧ M.startDistance w ≤ 1) := by
  refine ⟨fun alg hsol => ⟨30, by norm_num, fun N0 => ?_⟩,
    fun alg hsol => ⟨30, by norm_num, fun N0 => ?_⟩,
    fun alg hsol => ⟨30, by norm_num, fun N0 => ?_⟩⟩
  · obtain ⟨w, h1, h2, -, -, h5, h6⟩ :=
      hard alg (fun w ha hc => hsol w ha hc.1) (N0 + 1) 1 (by omega) le_rfl
    exact ⟨w, h1, h2, by beta_reduce; omega, h6.imp id fun h => by beta_reduce; omega⟩
  · obtain ⟨w, h1, h2, h3, h4, -, h6⟩ :=
      hard alg (fun w ha hc => hsol w ha hc.1) (N0 + 1) 1 (by omega) le_rfl
    refine ⟨w, h1, h2, ?_, h6.imp id fun h => ?_⟩
    · beta_reduce; rw [h3, h4]; omega
    · beta_reduce; rw [h3, h4]; omega
  · obtain ⟨w, h1, h2, h3, h4, -, h6⟩ := hard alg hsol 1 (N0 + 1) le_rfl (by omega)
    refine ⟨w, h1, ⟨h2, h3.le⟩, ?_, h6.imp id fun h => ?_⟩
    · beta_reduce; rw [h4]; omega
    · beta_reduce; rw [h4]; omega

/-- A lower bound on a class is a lower bound on every larger class. -/
theorem needsOmega_mono {M : Model} {f : M.World → ℕ} {P Q : M.World → Prop}
    (hPQ : ∀ w, P w → Q w) (h : NeedsOmegaTimeT M f P) : NeedsOmegaTimeT M f Q := by
  intro alg hsol
  obtain ⟨c, hc, hN⟩ := h alg fun w ha hp => hsol w ha (hPQ w hp)
  exact ⟨c, hc, fun N => let ⟨w, h1, h2, h3⟩ := hN N; ⟨w, h1, hPQ w h2, h3⟩⟩

/-- Any number of agents on the root of the star with `Δ` leaves, labelled `1, …, k`. -/
noncomputable def starTeam (Δ : ℕ) (hΔ : 2 ≤ Δ) (k : ℕ) (hk : 1 ≤ k) : GraphAgentInstance :=
  treeOf ⟨Δ, 1, id, fun _ => rfl, hΔ, le_rfl⟩ k hk (fun _ => Shape.root _) (fun i => i.val + 1)

/-- The star is well formed. -/
theorem starTeam_ok (σ₀ : Start) (Δ : ℕ) (hΔ : 2 ≤ Δ) (k : ℕ) (hk : 1 ≤ k) :
    (syncParts σ₀).arbitraryInstanceOk (syncAxes σ₀) (starTeam Δ hΔ k hk) :=
  treeOf_ok σ₀ _ _ _ _ _ (fun _ _ h => Fin.ext (Nat.succ_injective h)) fun _ => Nat.succ_pos _

/-- The star is in the class, at distance zero. -/
theorem starTeam_class (Δ : ℕ) (hΔ : 2 ≤ Δ) (k : ℕ) (hk : 1 ≤ k) :
    RegularOfDegree Δ (starTeam Δ hΔ k hk) ∧
      GraphAgentsArbitraryLabels.startDistance (starTeam Δ hΔ k hk) ≤ 1 := by
  refine ⟨treeOf_regular _ _ _ _ _, Finset.sup_le fun ij _ => ?_⟩
  show (Shape.gr _).dist (Shape.root _) (Shape.root _) ≤ 1
  simp

/-! ## 9. Simultaneous start -/

/-- A run that stays apart bounds the time of the model with simultaneous start. -/
theorem time_simultaneous (A : model_labelled_infinite_trees_simultaneous_startBall.Algo)
    (w : GraphAgentInstance) (T : ℕ) (hrun : ApartRun .simultaneous A.1.program w T) :
    ¬ model_labelled_infinite_trees_simultaneous_startBall.timeBounded A w ∨
      T + 1 ≤ model_labelled_infinite_trees_simultaneous_startBall.time A w := by
  obtain ⟨hag, e, hsched, h0, hex, hapart⟩ := hrun
  by_cases hb : model_labelled_infinite_trees_simultaneous_startBall.timeBounded A w
  · right
    obtain ⟨hag', hex'⟩ : ∃ hag : A.1.program.agents = w.team,
        ∃ t, parts_labelled_infinite_trees_simultaneous.TimeBound
          axes_labelled_infinite_trees_simultaneous A.1 w hag t := hb
    show T + 1 ≤ leastTime (parts_labelled_infinite_trees_simultaneous.TimeBound
      axes_labelled_infinite_trees_simultaneous A.1 w)
    have hleast : parts_labelled_infinite_trees_simultaneous.TimeBound
        axes_labelled_infinite_trees_simultaneous A.1 w hag'
        (leastTime (parts_labelled_infinite_trees_simultaneous.TimeBound
          axes_labelled_infinite_trees_simultaneous A.1 w)) := by
      classical
      unfold leastTime
      rw [dite_eq_left hag', dite_eq_left hex']
      exact Nat.find_spec hex'
    have hfs : IsFSync e.sched := fun t => hsched t
    obtain ⟨t, ht, i, j, -, -, hij, hpos⟩ := hleast e hfs h0 hex
    rw [execDelay_of_FSync e hfs, zero_add] at ht
    by_contra hlt
    exact hapart t (by omega) i j hij hpos
  · exact Or.inl hb

/-- **[Bhagat2024Deterministic] Theorem 2.2** (p. 19), simultaneous start: for each degree `Δ ≥ 3`,
distance `d ≥ 1` and pair of labels, every two-agent algorithm (it may depend on `Δ`, `d` and the
labels' range) needs at least `z(d) / 2` rounds on some regular tree of degree `Δ`. -/
theorem ball_simultaneous (A : model_labelled_infinite_trees_simultaneous_startBall.Algo)
    (hA : A.1.program.agents = 2) {Δ : ℕ} (hΔ : 3 ≤ Δ) (d : ℕ) (hd : 1 ≤ d) (a b : ℕ) (ha : 0 < a)
    (hb : 0 < b) (hab : a ≠ b) :
    ∃ w : GraphAgentInstance, model_labelled_infinite_trees_simultaneous_startBall.admits A w ∧
      RegularOfDegree Δ w ∧ GraphAgentsArbitraryLabels.startDistance w = d ∧
      startBall w = regularBall Δ d ∧ GraphAgentsArbitraryLabels.labelSpace w = max a b ∧
      (¬ model_labelled_infinite_trees_simultaneous_startBall.timeBounded A w ∨
        regularBall Δ d ≤ 2 * model_labelled_infinite_trees_simultaneous_startBall.time A w) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  obtain ⟨R, hR, x, hx, hw, hL, hrun⟩ := ball_run .simultaneous (Δ := Δ) (by omega) id (fun _ => rfl)
    A.1.program hA e a b ha hb hab
  refine ⟨_, ⟨hw.team.trans hA.symm, hw.ok⟩, hw.regular, hw.dist, hw.ball, hL,
    (time_simultaneous A _ _ hrun).imp id fun ht => ?_⟩
  have := regularBall_le hΔ e
  omega

/-- **[Bhagat2024Deterministic] Corollary 2.3** (p. 20), simultaneous start: for each degree `Δ ≥ 3`,
distance `d ≥ 1` and label size `log₂ L = 2N`, time at least `(z(d) + d (log₂ L + 1)) / 30`. -/
theorem corollary_simultaneous (A : model_labelled_infinite_trees_simultaneous_startBall.Algo)
    (hA : A.1.program.agents = 2) {Δ : ℕ} (hΔ : 3 ≤ Δ) (d N : ℕ) (hd : 1 ≤ d) (hN : 1 ≤ N) :
    ∃ w : GraphAgentInstance, model_labelled_infinite_trees_simultaneous_startBall.admits A w ∧
      RegularOfDegree Δ w ∧ GraphAgentsArbitraryLabels.startDistance w = d ∧
      Nat.log2 (GraphAgentsArbitraryLabels.labelSpace w) = 2 * N ∧
      startBall w = regularBall Δ d ∧
      (¬ model_labelled_infinite_trees_simultaneous_startBall.timeBounded A w ∨
        regularBall Δ d + d * (2 * N + 1) ≤
          30 * model_labelled_infinite_trees_simultaneous_startBall.time A w) := by
  obtain ⟨w, hw, hlog, ht⟩ := both_terms .simultaneous A.1.program hA _ _ (time_simultaneous A)
    hΔ d N hd hN
  exact ⟨w, ⟨hw.team.trans hA.symm, hw.ok⟩, hw.regular, hw.dist, hlog, hw.ball, ht⟩

/-- A solver of the regular trees of degree `Δ` at distance at most one has two agents. -/
theorem two_agents_simultaneous (A : model_labelled_infinite_trees_simultaneous_startBall.Algo)
    {Δ : ℕ} (hΔ : 2 ≤ Δ)
    (hsol : ∀ w : GraphAgentInstance, model_labelled_infinite_trees_simultaneous_startBall.admits A w →
      (RegularOfDegree Δ w ∧ GraphAgentsArbitraryLabels.startDistance w ≤ 1) →
      model_labelled_infinite_trees_simultaneous_startBall.Solves A w) : A.1.program.agents = 2 :=
  (hsol (starTeam Δ hΔ _ A.1.program.hagents) ⟨rfl, starTeam_ok .simultaneous _ _ _ _⟩
    (starTeam_class _ _ _ _)).2.2.2.1 rfl

/-- **The row for each degree `Δ ≥ 3`, simultaneous start**: the generated row
`obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_simultaneous_0` at its model, on the
finite regular trees of degree `Δ` only. -/
theorem degree_row_simultaneous (Δ : ℕ) (hΔ : 3 ≤ Δ) :
    Claims.rendezvous.obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_simultaneous_0
      (M := model_labelled_infinite_trees_simultaneous_startBall)
      (hassumptions := model_labelled_infinite_trees_simultaneous_assumptions)
      (instances := RegularOfDegree Δ) := by
  refine three_terms model_labelled_infinite_trees_simultaneous_startBall (RegularOfDegree Δ) ?_
  intro A hsol d N hd hN
  obtain ⟨w, h1, h2, h3, h4, h5, h6⟩ := corollary_simultaneous A
    (two_agents_simultaneous A (Δ := Δ) (by omega) hsol) hΔ d N hd hN
  have e : model_labelled_infinite_trees_simultaneous_startBall.q w = regularBall Δ d := h5
  refine ⟨w, h1, h2, h3, h4, ?_, ?_⟩
  · rw [e]; exact (lt_regularBall hΔ d).le
  · rw [e]; exact h6

/-- **The generated row, simultaneous start**, with witnesses of degree `3` (`degree_row_simultaneous`
has every degree `Δ ≥ 3`). -/
theorem obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_simultaneous_0 :
    Claims.rendezvous.obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_simultaneous_0_at_model := by
  obtain ⟨h1, h2, h3⟩ := degree_row_simultaneous 3 le_rfl
  exact ⟨needsOmega_mono (fun _ h => h.1) h1, needsOmega_mono (fun _ h => h.1) h2,
    needsOmega_mono (fun _ h => ⟨h.1.1, h.2⟩) h3⟩

/-! ## 10. Arbitrary delay -/

/-- A run that stays apart bounds the time of the model with arbitrary delays. -/
theorem time_delay (A : model_labelled_infinite_trees_startBall.Algo)
    (w : GraphAgentInstance) (T : ℕ) (hrun : ApartRun .delay A.1.program w T) :
    ¬ model_labelled_infinite_trees_startBall.timeBounded A w ∨
      T + 1 ≤ model_labelled_infinite_trees_startBall.time A w := by
  obtain ⟨hag, e, hsched, h0, hex, hapart⟩ := hrun
  by_cases hb : model_labelled_infinite_trees_startBall.timeBounded A w
  · right
    obtain ⟨_, hbd⟩ : ∃ hag : A.1.program.agents = w.team,
        ∃ t, parts_labelled_infinite_trees.TimeBoundD axes_labelled_infinite_trees A.1 w hag t := hb
    show T + 1 ≤ parts_labelled_infinite_trees.instanceTimeD axes_labelled_infinite_trees A.1 w
    have hleast : parts_labelled_infinite_trees.TimeBoundD axes_labelled_infinite_trees A.1 w hag
        (parts_labelled_infinite_trees.instanceTimeD axes_labelled_infinite_trees A.1 w) := by
      classical
      unfold Parts.instanceTimeD
      rw [dite_eq_left hag, dite_eq_left hbd]
      exact Nat.find_spec hbd
    have hdel : GraphAgentsDelay.IsDelayedFSync e.sched :=
      ⟨fun _ => 0, fun t i => by rw [hsched t]; exact iff_of_true (Set.mem_univ _) (Nat.zero_le _)⟩
    obtain ⟨t, ht, i, j, -, -, hij, hpos⟩ := hleast e hdel h0 hex
    rw [execDelay_of_FSync e hsched, zero_add] at ht
    by_contra hlt
    exact hapart t (by omega) i j hij hpos
  · exact Or.inl hb

/-- **[Bhagat2024Deterministic] Theorem 2.2** (p. 19), arbitrary delay: for each degree `Δ ≥ 3`,
distance `d ≥ 1` and pair of labels, every two-agent algorithm (it may depend on `Δ`, `d` and the
labels' range) needs at least `z(d) / 2` rounds on some regular tree of degree `Δ`. -/
theorem ball_delay (A : model_labelled_infinite_trees_startBall.Algo)
    (hA : A.1.program.agents = 2) {Δ : ℕ} (hΔ : 3 ≤ Δ) (d : ℕ) (hd : 1 ≤ d) (a b : ℕ) (ha : 0 < a)
    (hb : 0 < b) (hab : a ≠ b) :
    ∃ w : GraphAgentInstance, model_labelled_infinite_trees_startBall.admits A w ∧
      RegularOfDegree Δ w ∧ GraphAgentsArbitraryLabels.startDistance w = d ∧
      startBall w = regularBall Δ d ∧ GraphAgentsArbitraryLabels.labelSpace w = max a b ∧
      (¬ model_labelled_infinite_trees_startBall.timeBounded A w ∨
        regularBall Δ d ≤ 2 * model_labelled_infinite_trees_startBall.time A w) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  obtain ⟨R, hR, x, hx, hw, hL, hrun⟩ := ball_run .delay (Δ := Δ) (by omega) id (fun _ => rfl)
    A.1.program hA e a b ha hb hab
  refine ⟨_, ⟨hw.team.trans hA.symm, hw.ok⟩, hw.regular, hw.dist, hw.ball, hL,
    (time_delay A _ _ hrun).imp id fun ht => ?_⟩
  have := regularBall_le hΔ e
  omega

/-- **[Bhagat2024Deterministic] Corollary 2.3** (p. 20), arbitrary delay: for each degree `Δ ≥ 3`,
distance `d ≥ 1` and label size `log₂ L = 2N`, time at least `(z(d) + d (log₂ L + 1)) / 30`. -/
theorem corollary_delay (A : model_labelled_infinite_trees_startBall.Algo)
    (hA : A.1.program.agents = 2) {Δ : ℕ} (hΔ : 3 ≤ Δ) (d N : ℕ) (hd : 1 ≤ d) (hN : 1 ≤ N) :
    ∃ w : GraphAgentInstance, model_labelled_infinite_trees_startBall.admits A w ∧
      RegularOfDegree Δ w ∧ GraphAgentsArbitraryLabels.startDistance w = d ∧
      Nat.log2 (GraphAgentsArbitraryLabels.labelSpace w) = 2 * N ∧
      startBall w = regularBall Δ d ∧
      (¬ model_labelled_infinite_trees_startBall.timeBounded A w ∨
        regularBall Δ d + d * (2 * N + 1) ≤
          30 * model_labelled_infinite_trees_startBall.time A w) := by
  obtain ⟨w, hw, hlog, ht⟩ := both_terms .delay A.1.program hA _ _ (time_delay A)
    hΔ d N hd hN
  exact ⟨w, ⟨hw.team.trans hA.symm, hw.ok⟩, hw.regular, hw.dist, hlog, hw.ball, ht⟩

/-- A solver of the regular trees of degree `Δ` at distance at most one has two agents. -/
theorem two_agents_delay (A : model_labelled_infinite_trees_startBall.Algo)
    {Δ : ℕ} (hΔ : 2 ≤ Δ)
    (hsol : ∀ w : GraphAgentInstance, model_labelled_infinite_trees_startBall.admits A w →
      (RegularOfDegree Δ w ∧ GraphAgentsArbitraryLabels.startDistance w ≤ 1) →
      model_labelled_infinite_trees_startBall.Solves A w) : A.1.program.agents = 2 :=
  (hsol (starTeam Δ hΔ _ A.1.program.hagents) ⟨rfl, starTeam_ok .delay _ _ _ _⟩
    (starTeam_class _ _ _ _)).2.2.2.1 rfl

/-- **The row for each degree `Δ ≥ 3`, arbitrary delay**: the generated row
`obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_0` at its model, on the
finite regular trees of degree `Δ` only. -/
theorem degree_row_delay (Δ : ℕ) (hΔ : 3 ≤ Δ) :
    Claims.rendezvous.obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_0
      (M := model_labelled_infinite_trees_startBall)
      (hassumptions := model_labelled_infinite_trees_assumptions)
      (instances := RegularOfDegree Δ) := by
  refine three_terms model_labelled_infinite_trees_startBall (RegularOfDegree Δ) ?_
  intro A hsol d N hd hN
  obtain ⟨w, h1, h2, h3, h4, h5, h6⟩ := corollary_delay A
    (two_agents_delay A (Δ := Δ) (by omega) hsol) hΔ d N hd hN
  have e : model_labelled_infinite_trees_startBall.q w = regularBall Δ d := h5
  refine ⟨w, h1, h2, h3, h4, ?_, ?_⟩
  · rw [e]; exact (lt_regularBall hΔ d).le
  · rw [e]; exact h6

/-- **The generated row, arbitrary delay**, with witnesses of degree `3` (`degree_row_delay`
has every degree `Δ ≥ 3`). -/
theorem obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_0 :
    Claims.rendezvous.obligation_lb_Bhagat2024Deterministic_labelled_infinite_trees_0_at_model := by
  obtain ⟨h1, h2, h3⟩ := degree_row_delay 3 le_rfl
  exact ⟨needsOmega_mono (fun _ h => h.1) h1, needsOmega_mono (fun _ h => h.1) h2,
    needsOmega_mono (fun _ h => ⟨h.1.1, h.2⟩) h3⟩

end MobilityMatters.Survey.Rendezvous.InfiniteTreesDegreeLower

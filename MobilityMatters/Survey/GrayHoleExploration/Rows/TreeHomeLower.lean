module

public import MobilityMatters.Formalization.Bound.GrayHoleExploration.TreeHome
public import MobilityMatters.Survey.GrayHoleExploration.PathGame

@[expose] public section

/-!
# Five agents fail on a long path when they must explore the part with the home (hub task #6270)

Take a path with at least 4974 nodes and a protocol for at most five agents that start together at an
end of the path, the home, and communicate face to face.  For some position of the Byzantine black hole
and some activation schedule, the part of the path between the home and the hole is not explored
perpetually.  The survey's row asks that every protocol for five agents fails on some tree with at
least 145 nodes; this follows.

## Table: source → Lean name → status

| Source ([Bhattacharya2025Perpetual]) | Lean name | Status |
|---|---|---|
| Thm 7 p. 6, Thm 32 p. 28, the survey's row | `tree_home_lb` | PROVED |
| Thm 7 p. 6, Thm 32 p. 28, for every path with at least 4974 nodes, also when `n` is known | `five_agents_fail` | PROVED |
| Thm 7 p. 6, Thm 32 p. 28, for every path with 145 to 4973 nodes | none | NOT STATED |
| Lemma 30 p. 27, an agent stays near the home | `HomeGame.exists_left`, `HomeGame.two_guards` | PROVED, stronger: two agents |
| Lemma 28 p. 25, two agents that explore | `no_cross`, `HomeGame.solo_rule`, `HomeGame.pair_rule` | PROVED, in a variant: see below |
| Lemma 29 p. 25, three agents that explore | `HomeGame.enter`, `HomeGame.enter_one`, `HomeGame.enter_two` | PROVED, in a variant: see below |
| Thm 32 p. 28, case III, an agent on the far side does not help | `HomeGame.trapped` | PROVED |
| Thm 31 p. 27, four agents | `HomeGame.imp_four` | PROVED for 310 consecutive possible holes, agents on both sides |

## Proof

1. If `q` and `q + 1` are both possible holes, at least two agents are at or left of `q + 1` in every round
   (`two_guards`).  Otherwise the hole stays active from then on, and the single agent on the side of
   the home cannot tell `q` from `q + 1`.
2. By induction on the number of agents, at most four agents that are outside a long interval of
   possible holes, on either side, lose (`Imp`).  By 1 at most two of them are in the interval at a
   time.  An agent that crosses a part of it alone can be destroyed at every node of the part, and the
   others do not know at which one (`solo_rule`).  Two agents that cross together can both be
   destroyed at every node (`pair_rule`).  One of the two cases always happens (`no_cross`).
3. Five agents: by 1 at most three are right of the node 3.  By 2 three agents must be together far
   from the home.  For each pair `q`, `q + 1` of possible holes take the first round in which all three
   touch the part from `q + 1` on.  A hole that is active when the last two of them enter leaves only the
   two agents near the home, or in addition one agent on the far side that cannot tell `q` from
   `q + 1` (`enter`).  That agent does not help (`trapped`), and two agents alone lose by 1.

## Declared deviations

* The source fixes the agents that wait at the home until the first destruction.  Agents may take turns
  in waiting, so the proof here uses the number of agents near the home in each round instead.
* The constant is 4974 and not 145, because the induction is over intervals of possible holes with
  agents on both sides.  The row is about the class of all trees with at least 145 nodes, and
  one failing tree of the class suffices, so the row does not depend on the constant.
* `five_agents_fail` fixes the size before the protocol, so it covers known `n`.  The model of the
  variant has unknown `n`.
* The memory of the agents is not restricted.
-/

namespace MobilityMatters.Survey.GrayHoleExploration.Rows.TreeHomeLower

open MobilityMatters.Formalization MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GrayHole
open MobilityMatters.Survey.GrayHoleExploration.Models
open MobilityMatters.Survey.GrayHoleExploration.PathGame

/-! ## Part 1: walks on the integers -/

section Walks
variable {k : ℕ} {x : ℕ → Fin k → ℤ} {T : ℕ} {u v N : ℤ}

/-- In one round every agent moves by at most one node. -/
def Slow (x : ℕ → Fin k → ℤ) : Prop := ∀ t a, x (t + 1) a ≤ x t a + 1 ∧ x t a ≤ x (t + 1) a + 1

/-- Reflecting every position (`-x t a`) preserves `Slow`: negating reverses the
two one-step bounds but keeps each move to at most one node. -/
theorem Slow.neg (h : Slow x) : Slow fun t a => -x t a := fun t a => by
  have := h t a
  dsimp only
  omega

/-- An agent that goes from `lo` or below to `hi` or above has a last crossing. -/
theorem rise (hx : Slow x) {a : Fin k} {lo hi : ℤ} {s t : ℕ} (hst : s ≤ t) (h1 : x s a ≤ lo)
    (h2 : hi ≤ x t a) (hl : lo < hi) :
    ∃ r t', s ≤ r ∧ r ≤ t' ∧ t' ≤ t ∧ x r a = lo ∧ x t' a = hi ∧
      ∀ τ, r ≤ τ → τ ≤ t' → lo ≤ x τ a ∧ x τ a ≤ hi := by
  obtain ⟨t', h3, h4, h5, h6⟩ := firstT (fun τ => hi ≤ x τ a) hst h2
  obtain ⟨r, h7, h8, h9, h10⟩ := lastT (fun τ => x τ a ≤ lo) h1 h3 (by omega)
  have e1 : x r a = lo := by
    have := h10 (r + 1) (by omega) (by omega)
    have := (hx r a).1
    omega
  have e2 : x t' a = hi := by
    obtain ⟨m, rfl⟩ : ∃ m, t' = m + 1 := ⟨t' - 1, by omega⟩
    have := h6 m (by omega) (by omega)
    have := (hx m a).1
    omega
  refine ⟨r, t', h7, by omega, h4, e1, e2, fun τ h11 h12 => ?_⟩
  by_cases h13 : τ = r
  · subst h13; omega
  by_cases h14 : τ = t'
  · subst h14; omega
  have := h10 τ (by omega) h12
  have := h6 τ (by omega) (by omega)
  omega

/-- One agent cannot cross `N` nodes of `u, …, v` when no other agent is there. -/
def Solo (x : ℕ → Fin k → ℤ) (T : ℕ) (u v N : ℤ) : Prop :=
  ∀ a r t lo hi, r ≤ t → t ≤ T → u ≤ lo → hi ≤ v → lo + N ≤ hi →
    (∀ τ, r ≤ τ → τ ≤ t → lo ≤ x τ a ∧ x τ a ≤ hi) →
    (x r a = lo ∧ x t a = hi ∨ x r a = hi ∧ x t a = lo) →
    (∀ τ, r ≤ τ → τ ≤ t → ∀ c, c ≠ a → x τ c < lo ∨ hi < x τ c) → False

/-- Two agents cannot cross `N` nodes of `u, …, v` when no other agent is there. -/
def Pair (x : ℕ → Fin k → ℤ) (T : ℕ) (u v N : ℤ) : Prop :=
  ∀ a c z t lo hi, a ≠ c → z ≤ t → t ≤ T → u ≤ lo → hi ≤ v → lo + N ≤ hi →
    (x z a < lo ∧ x z c < lo ∧ hi ≤ x t a ∧ hi ≤ x t c ∨
      hi < x z a ∧ hi < x z c ∧ x t a ≤ lo ∧ x t c ≤ lo) →
    (∀ τ, z ≤ τ → τ ≤ t → ∀ d, d ≠ a → d ≠ c → x τ d < lo ∨ hi < x τ d) →
    (∀ τ, z < τ → τ ≤ t → ∀ d, d ≠ a → d ≠ c → x τ d ≠ x τ a ∧ x τ d ≠ x τ c) → False

/-- Reflecting positions transfers `Solo`: the interval `u, …, v` becomes
`-v, …, -u`, and the roles of `lo` and `hi` are exchanged. -/
theorem Solo.neg (h : Solo x T u v N) : Solo (fun t a => -x t a) T (-v) (-u) N := by
  intro a r t lo hi h1 h2 h3 h4 h5 h6 h7 h8
  refine h a r t (-hi) (-lo) h1 h2 (by omega) (by omega) (by omega) (fun τ h9 h10 => ?_) ?_
    fun τ h9 h10 c hc => ?_
  · have := h6 τ h9 h10
    dsimp only at this
    omega
  · dsimp only at h7
    omega
  · have := h8 τ h9 h10 c hc
    dsimp only at this
    omega

/-- Reflecting positions transfers `Pair`: the interval `u, …, v` becomes
`-v, …, -u`, and the roles of `lo` and `hi` are exchanged. -/
theorem Pair.neg (h : Pair x T u v N) : Pair (fun t a => -x t a) T (-v) (-u) N := by
  intro a c z t lo hi hac h1 h2 h3 h4 h5 h6 h7 h8
  refine h a c z t (-hi) (-lo) hac h1 h2 (by omega) (by omega) (by omega) ?_
    (fun τ h9 h10 d hd hd' => ?_) fun τ h9 h10 d hd hd' => ?_
  · dsimp only at h6
    omega
  · have := h7 τ h9 h10 d hd hd'
    dsimp only at this
    omega
  · have := h8 τ h9 h10 d hd hd'
    dsimp only at this
    omega

/-- A single upward crossing of a long interval contradicts `Solo`: `a` goes
from at or below `lo` at round `r` to at or above `hi` at round `t`, with
`lo + N ≤ hi` and every other agent outside `[lo, hi]` throughout; `rise`
extracts an exact `lo`-to-`hi` crossing to which `Solo` applies. -/
theorem Solo.up (h : Solo x T u v N) (hx : Slow x) (hN : 1 ≤ N) {a : Fin k} {r t : ℕ} {lo hi : ℤ}
    (h1 : r ≤ t) (h2 : t ≤ T) (h3 : u ≤ lo) (h4 : hi ≤ v) (h5 : lo + N ≤ hi) (h6 : x r a ≤ lo)
    (h7 : hi ≤ x t a)
    (h8 : ∀ τ, r ≤ τ → τ ≤ t → ∀ c, c ≠ a → x τ c < lo ∨ hi < x τ c) : False := by
  obtain ⟨r', t', g1, g2, g3, g4, g5, g6⟩ := rise hx h1 h6 h7 (by omega)
  exact h a r' t' lo hi g2 (by omega) h3 h4 h5 g6 (.inl ⟨g4, g5⟩)
    fun τ g7 g8 => h8 τ (by omega) (by omega)

/-- The first joint visit of two agents to the part from `p` on: `e` is at `p` in round `ρ` and `f`
in round `σ`, and they do not meet in between. -/
theorem joint_up (hx : Slow x) {a c : Fin k} {p : ℤ} {z t : ℕ} (hzt : z ≤ t)
    (h1 : x z a < p) (h2 : x z c < p) (h3 : p ≤ x t a) (h4 : p ≤ x t c) :
    ∃ ρ σ e f, (e = a ∧ f = c ∨ e = c ∧ f = a) ∧ z ≤ ρ ∧ ρ ≤ σ ∧ σ < t ∧
      (x ρ e = p ∨ x (ρ + 1) e = p) ∧ (x σ f = p ∨ x (σ + 1) f = p) ∧
      (ρ < σ → x ρ f ≠ p ∧ x (ρ + 1) f ≠ p) ∧ ∀ τ, ρ < τ → τ ≤ σ → x τ e ≠ x τ f := by
  have hzt' : z ≠ t := by rintro rfl; omega
  obtain ⟨t, rfl⟩ : ∃ m, t = m + 1 := ⟨t - 1, by omega⟩
  obtain ⟨σ, h5, h6, ⟨h7, h8⟩, h9⟩ := firstT (fun τ => (p ≤ x τ a ∨ p ≤ x (τ + 1) a) ∧
    (p ≤ x τ c ∨ p ≤ x (τ + 1) c)) (s := z) (t := t) (by omega) ⟨.inr h3, .inr h4⟩
  have key : ∀ e f, (e = a ∧ f = c ∨ e = c ∧ f = a) → p ≤ x σ e → x σ f < p →
      ∃ ρ σ e f, (e = a ∧ f = c ∨ e = c ∧ f = a) ∧ z ≤ ρ ∧ ρ ≤ σ ∧ σ < t + 1 ∧
      (x ρ e = p ∨ x (ρ + 1) e = p) ∧ (x σ f = p ∨ x (σ + 1) f = p) ∧
      (ρ < σ → x ρ f ≠ p ∧ x (ρ + 1) f ≠ p) ∧ ∀ τ, ρ < τ → τ ≤ σ → x τ e ≠ x τ f := by
    intro e f hef he hf
    have ze : x z e < p := by rcases hef with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> assumption
    obtain ⟨ρ, g1, g2, g3, g4⟩ := lastT (fun τ => x τ e < p) ze h5 (by omega)
    have low : ∀ τ, ρ ≤ τ → τ ≤ σ → x τ f < p := by
      intro τ g5 g6
      by_contra g7
      have g8 : τ ≠ σ := by rintro rfl; omega
      have g9 := h9 τ (by omega) (by omega)
      have g10 := g4 (τ + 1) (by omega) (by omega)
      rcases hef with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact g9 ⟨.inr (by omega), .inl (by omega)⟩
      · exact g9 ⟨.inl (by omega), .inr (by omega)⟩
    refine ⟨ρ, σ, e, f, hef, g1, by omega, by omega, .inr ?_, .inr ?_, fun g5 => ⟨?_, ?_⟩,
      fun τ g5 g6 => ?_⟩
    · have := g4 (ρ + 1) (by omega) (by omega)
      have := (hx ρ e).1
      omega
    · have := (hx σ f).1
      rcases hef with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    · have := low ρ le_rfl (by omega); omega
    · have := low (ρ + 1) (by omega) (by omega); omega
    · have := low τ (by omega) g6
      have := g4 τ g5 g6
      omega
  by_cases ha : p ≤ x σ a
  · by_cases hc : p ≤ x σ c
    · exfalso
      have : σ ≠ z := by rintro rfl; omega
      obtain ⟨σ, rfl⟩ : ∃ m, σ = m + 1 := ⟨σ - 1, by omega⟩
      exact h9 σ (by omega) (by omega) ⟨.inr ha, .inr hc⟩
    · exact key a c (.inl ⟨rfl, rfl⟩) ha (by omega)
  · by_cases hc : p ≤ x σ c
    · exact key c a (.inr ⟨rfl, rfl⟩) hc (by omega)
    · have := (hx σ a).1
      have := (hx σ c).1
      exact ⟨σ, σ, a, c, .inl ⟨rfl, rfl⟩, h5, le_rfl, by omega, .inr (by omega), .inr (by omega),
        fun h => absurd h (lt_irrefl _), fun τ g1 g2 => by omega⟩

/-- The downward analogue of `joint_up`: both `a` and `c` start above `p` at
round `z` and are at or below `p` at round `t`. The conclusion gives the first
joint visit of the two agents to `p` from above, with the same ordering,
non-meeting and first-hit conditions, by applying `joint_up` to `-x`. -/
theorem joint_down (hx : Slow x) {a c : Fin k} {p : ℤ} {z t : ℕ} (hzt : z ≤ t)
    (h1 : p < x z a) (h2 : p < x z c) (h3 : x t a ≤ p) (h4 : x t c ≤ p) :
    ∃ ρ σ e f, (e = a ∧ f = c ∨ e = c ∧ f = a) ∧ z ≤ ρ ∧ ρ ≤ σ ∧ σ < t ∧
      (x ρ e = p ∨ x (ρ + 1) e = p) ∧ (x σ f = p ∨ x (σ + 1) f = p) ∧
      (ρ < σ → x ρ f ≠ p ∧ x (ρ + 1) f ≠ p) ∧ ∀ τ, ρ < τ → τ ≤ σ → x τ e ≠ x τ f := by
  obtain ⟨ρ, σ, e, f, g1, g2, g3, g4, g5, g6, g7, g8⟩ := joint_up hx.neg (a := a) (c := c)
    (p := -p) hzt (by omega) (by omega) (by omega)
    (by omega)
  refine ⟨ρ, σ, e, f, g1, g2, g3, g4, by omega, by omega, fun h => ?_, fun τ h h' => ?_⟩
  · have := g7 h; omega
  · have := g8 τ h h'; omega

/-- At most two agents are in the region `u, …, v` in each round, and none at the start.  Then no
agent from the left is the first one at a node `w` far inside. -/
theorem half (hx : Slow x) (hS : Solo x T u v N) (hP : Pair x T u v N) (hN : 1 ≤ N)
    (two : ∀ τ, τ ≤ T → ∀ a b c, a ≠ b → a ≠ c → b ≠ c → u ≤ x τ a → x τ a ≤ v → u ≤ x τ b →
      x τ b ≤ v → u ≤ x τ c → x τ c ≤ v → False)
    (out : ∀ a, x 0 a < u ∨ v < x 0 a) {w : ℤ} (hw : u + 4 * N + 5 ≤ w) (hwv : w ≤ v)
    {a : Fin k} (ha : x 0 a < u) (hit : x T a = w) (first : ∀ τ, τ < T → ∀ c, x τ c ≠ w) :
    False := by
  have lt : ∀ c, x 0 c < u → ∀ τ, τ < T → x τ c < w := by
    intro c hc τ
    induction τ with
    | zero => intro _; omega
    | succ τ ih =>
      intro h
      have := ih (by omega)
      have := (hx τ c).1
      have := first (τ + 1) h c
      omega
  have le : ∀ c, x 0 c < u → ∀ τ, τ ≤ T → x τ c ≤ w := by
    intro c hc τ h
    obtain _ | τ := τ
    · omega
    · have := lt c hc τ (by omega)
      have := (hx τ c).1
      omega
  have gt : ∀ c, v < x 0 c → ∀ τ, τ ≤ T → w ≤ x τ c := by
    intro c hc τ
    induction τ with
    | zero => intro _; omega
    | succ τ ih =>
      intro h
      have := ih (by omega)
      have := (hx τ c).2
      have := first τ (by omega) c
      omega
  have left : ∀ c τ, τ ≤ T → x τ c < w → x 0 c < u := by
    intro c τ h1 h2
    rcases out c with h | h
    · exact h
    · have := gt c h τ h1
      omega
  -- one agent deep in the region, all others outside
  have alone : ∀ z, z < T → ∀ f, x 0 f < u → u + 2 * N + 2 < x z f →
      (∀ d, d ≠ f → x z d ≤ u ∨ v ≤ x z d) → False := by
    intro z hz f hf hzf hd
    obtain ⟨ζ, -, h2, h3, h4⟩ := lastT (fun τ => x τ f ≤ u + N + 2) (s := 0) (t := z) (by omega)
      (Nat.zero_le z) (by omega)
    have h5 : ∀ τ, ζ ≤ τ → τ ≤ z → u + N + 2 ≤ x τ f := by
      intro τ h6 h7
      by_cases h8 : τ = ζ
      · subst h8
        have := h4 (τ + 1) (by omega) (by omega)
        have := (hx τ f).1
        omega
      · have := h4 τ (by omega) h7
        omega
    by_cases hc : ∀ τ, ζ ≤ τ → τ ≤ z → ∀ c, c ≠ f → x τ c < u + N + 2 ∨ u + 2 * N + 2 < x τ c
    · exact hS.up hx hN (lo := u + N + 2) (hi := u + 2 * N + 2) h2.le hz.le (by omega) (by omega)
        (by omega) h3 (by omega) hc
    · push Not at hc
      obtain ⟨τ, h6, h7, g, hg, h8, h9⟩ := hc
      have hg0 := left g τ (by omega) (by omega)
      have hgz : x z g ≤ u := by
        have := lt g hg0 z hz
        rcases hd g hg with h | h
        · exact h
        · omega
      obtain ⟨r, t', g1, g2, g3, g4, g5, g6⟩ := rise hx.neg (a := g) (lo := -(u + N + 1))
        (hi := -(u + 1)) h7 (by omega) (by omega) (by omega)
      refine hS g r t' (u + 1) (u + N + 1) g2 (by omega) (by omega) (by omega) (by omega)
        (fun τ' h10 h11 => by have := g6 τ' h10 h11; omega) (.inr (by omega))
        fun τ' h10 h11 c hcg => ?_
      by_cases hcf : c = f
      · subst hcf
        have := h5 τ' (by omega) (by omega)
        omega
      · by_contra h12
        have := h5 τ' (by omega) (by omega)
        have := lt f hf τ' (by omega)
        have := g6 τ' h10 h11
        exact two τ' (by omega) c g f hcg hcf hg (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega)
  obtain ⟨r, -, h2, h3, h4⟩ := lastT (fun τ => x τ a ≤ u + 3 * N + 4) (s := 0) (t := T) (by omega)
    (Nat.zero_le T) (by omega)
  by_cases hc : ∀ τ, r ≤ τ → τ ≤ T → ∀ c, c ≠ a → x τ c < u + 3 * N + 4 ∨ u + 4 * N + 4 < x τ c
  · exact hS.up hx hN h2.le le_rfl (by omega) (by omega) (by omega) h3 (by omega) hc
  push Not at hc
  obtain ⟨t', h5, h6, c, hca, h7, h8⟩ := hc
  have hc0 := left c t' h6 (by omega)
  have ha' : u + 3 * N + 4 ≤ x t' a := by
    by_cases h : t' = r
    · subst h
      have := h4 (t' + 1) (by omega) (by omega)
      have := (hx t' a).1
      omega
    · have := h4 t' (by omega) h6
      omega
  obtain ⟨z, -, z2, z3, z4⟩ := lastT (fun τ => ¬ (u ≤ x τ a ∧ u ≤ x τ c)) (s := 0) (t := t')
    (by omega) (Nat.zero_le t') (fun h => h ⟨by omega, by omega⟩)
  have z4 : ∀ τ, z < τ → τ ≤ t' → u ≤ x τ a ∧ u ≤ x τ c := fun τ h h' => not_not.1 (z4 τ h h')
  have oth : ∀ τ, z < τ → τ ≤ t' → ∀ d, d ≠ a → d ≠ c → x τ d < u ∨ v < x τ d := by
    intro τ h9 h10 d hd hd'
    by_contra h11
    have := z4 τ h9 h10
    have := le a ha τ (by omega)
    have := le c hc0 τ (by omega)
    exact two τ (by omega) a c d (Ne.symm hca) (Ne.symm hd) (Ne.symm hd') (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
  have othz : ∀ d, d ≠ a → d ≠ c → x z d ≤ u ∨ v ≤ x z d := by
    intro d hd hd'
    have := oth (z + 1) (by omega) (by omega) d hd hd'
    have := hx z d
    omega
  by_cases hya : u + 2 * N + 2 < x z a
  · refine alone z (by omega) a ha hya fun d hd => ?_
    by_cases hdc : d = c
    · subst hdc; omega
    · exact othz d hd hdc
  by_cases hyc : u + 2 * N + 2 < x z c
  · refine alone z (by omega) c hc0 hyc fun d hd => ?_
    by_cases hda : d = a
    · subst hda; omega
    · exact othz d hda hd
  refine hP a c z t' (u + 2 * N + 3) (u + 3 * N + 3) (Ne.symm hca) z2.le h6 (by omega) (by omega)
    (by omega) (.inl (by omega)) (fun τ h9 h10 d hd hd' => ?_) fun τ h9 h10 d hd hd' => ?_
  · by_cases h : τ = z
    · subst h
      have := othz d hd hd'
      omega
    · have := oth τ (by omega) h10 d hd hd'
      omega
  · have := oth τ h9 h10 d hd hd'
    have := z4 τ h9 h10
    have := le a ha τ (by omega)
    have := le c hc0 τ (by omega)
    omega

/-- **At most two agents do not cross a long region**, from either side. -/
theorem no_cross (hx : Slow x) (hS : Solo x T u v N) (hP : Pair x T u v N) (hN : 1 ≤ N)
    (two : ∀ τ, τ ≤ T → ∀ a b c, a ≠ b → a ≠ c → b ≠ c → u ≤ x τ a → x τ a ≤ v → u ≤ x τ b →
      x τ b ≤ v → u ≤ x τ c → x τ c ≤ v → False)
    (out : ∀ a, x 0 a < u ∨ v < x 0 a) {w : ℤ} (hw : u + 4 * N + 5 ≤ w) (hwv : w + 4 * N + 5 ≤ v) :
    ∀ τ, τ ≤ T → ∀ a, x τ a ≠ w := by
  intro τ hτ a ha
  obtain ⟨t, -, h2, ⟨c, hc⟩, h4⟩ := firstT (fun τ => ∃ a, x τ a = w) (Nat.zero_le τ) ⟨a, ha⟩
  have h4 : ∀ τ, τ < t → ∀ c, x τ c ≠ w := fun τ h c h' => h4 τ (Nat.zero_le τ) h ⟨c, h'⟩
  have hS' : Solo x t u v N := fun a r t' lo hi h1 h2' => hS a r t' lo hi h1 (by omega)
  have hP' : Pair x t u v N := fun a c z t' lo hi h0 h1 h2' => hP a c z t' lo hi h0 h1 (by omega)
  rcases out c with h | h
  · exact half hx hS' hP' hN (fun τ h => two τ (by omega)) out hw (by omega) h hc h4
  · refine half hx.neg hS'.neg hP'.neg hN (fun τ h a b c h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_)
      (fun a => ?_) (w := -w) (by omega) (by omega) (a := c) (by omega)
      (by omega) fun τ h c => ?_
    · exact two τ (by omega) a b c h1 h2 h3 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega)
    · have := out a
      omega
    · have := h4 τ h c
      omega

end Walks

/-! ## Part 2: the game with the target `home` -/

namespace HomeGame
variable {k n : ℕ} {Γ : Game k n}

/-- A round in which the hole `b` is active. -/
def kill (Γ : Game k n) (b : ℕ) (A : Γ.S) : Γ.S :=
  Γ.restr (Γ.step A) fun a => Γ.X A a ≠ b ∧ Γ.X (Γ.step A) a ≠ b

/-- **The target is the part with the home**: all nodes left of the hole are visited, when the hole is
never active and when it is always active. -/
structure Home (Γ : Game k n) : Prop where
  run : ∀ b A, Γ.W b A → ∀ v, 1 ≤ v → v < b → ∃ t a, Γ.x A t a = v
  act : ∀ b A, Γ.W b A → ∀ v, 1 ≤ v → v < b → ∃ t a, Γ.X ((kill Γ b)^[t] A) a = v

/-- The agents left of `b`. -/
def lft (Γ : Game k n) (b : ℕ) (A : Γ.S) : Γ.S := Γ.restr A fun a => Γ.X A a < b

/-- The position of `a` after `Γ.restr A R`: unchanged when `R a` holds, and
`0` (dead) when it does not. -/
theorem X_restr (A : Γ.S) (R : Fin k → Prop) (a : Fin k) :
    (R a → Γ.X (Γ.restr A R) a = Γ.X A a) ∧ (¬ R a → Γ.X (Γ.restr A R) a = 0) :=
  ⟨Γ.restr_in _ _ _, Γ.restr_out _ _ _⟩

/-- The two cases of `X_restr` as a disjunction: either `R a` holds and the
position is unchanged, or `R a` fails and the position is `0`. -/
theorem X_restr_or (A : Γ.S) (R : Fin k → Prop) (a : Fin k) :
    R a ∧ Γ.X (Γ.restr A R) a = Γ.X A a ∨ ¬ R a ∧ Γ.X (Γ.restr A R) a = 0 := by
  by_cases h : R a
  · exact .inl ⟨h, (X_restr A R a).1 h⟩
  · exact .inr ⟨h, (X_restr A R a).2 h⟩

/-- After `kill Γ b`, no agent is at `b`: an agent is kept only if it was
away from `b` both before and after the step, and otherwise it is sent to `0`,
which differs from `b` since `2 ≤ b`. -/
theorem kill_ne {b : ℕ} (hb : 2 ≤ b) (A : Γ.S) (a : Fin k) : Γ.X (kill Γ b A) a ≠ b := by
  unfold kill
  rcases X_restr_or (Γ.step A) (fun a => Γ.X A a ≠ b ∧ Γ.X (Γ.step A) a ≠ b) a with
    ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [h']; exact h.2
  · omega

/-- An agent already dead (at `0`) stays dead after `kill Γ b`: either it is
kept, in which case dead agents stay dead, or the restriction sends it to `0`. -/
theorem kill_dead {b : ℕ} {A : Γ.S} {a : Fin k} (h : Γ.X A a = 0) : Γ.X (kill Γ b A) a = 0 := by
  unfold kill
  rcases X_restr_or (Γ.step A) (fun a => Γ.X A a ≠ b ∧ Γ.X (Γ.step A) a ≠ b) a with
    ⟨-, h'⟩ | ⟨-, h'⟩
  · rw [h']; exact (Γ.dead A a).2 h
  · exact h'

/-- If no agent is at `b` before or after the step, `kill Γ b A` keeps every
agent, so it is just `Γ.step A`. -/
theorem kill_idle {b : ℕ} {A : Γ.S} (h : ∀ a, Γ.X A a ≠ b ∧ Γ.X (Γ.step A) a ≠ b) :
    kill Γ b A = Γ.step A := by
  unfold kill
  rw [Γ.restr_congr _ _ (fun _ => True) fun a _ => ⟨fun _ => trivial, fun _ => h a⟩, Γ.restr_top]

/-- With an always active hole the agents right of it do not matter. -/
theorem lft_kill {b : ℕ} (hb : 2 ≤ b) {A : Γ.S} (hA : ∀ a, Γ.X A a ≠ b) :
    lft Γ b (kill Γ b A) = kill Γ b (lft Γ b A) := by
  have hs : Γ.step (lft Γ b A) = Γ.restr (Γ.step A) fun a => Γ.X A a < b := by
    refine Γ.sep _ _ fun a c h1 h2 h3 => ?_
    omega
  have e : kill Γ b (lft Γ b A) = Γ.restr (Γ.step A) fun a => Γ.X A a < b ∧
      (Γ.X (lft Γ b A) a ≠ b ∧ Γ.X (Γ.step (lft Γ b A)) a ≠ b) := by
    unfold kill
    rw [hs, Γ.restr_restr]
  rw [e]
  show Γ.restr (Γ.restr (Γ.step A) _) _ = _
  rw [Γ.restr_restr]
  refine Γ.restr_congr _ _ _ fun a h0 => ?_
  have h1 := Γ.cont_up A a
  have h2 := Γ.cont_down A a
  have h3 := hA a
  rw [hs]
  unfold lft kill
  rcases X_restr_or A (fun a => Γ.X A a < b) a with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;>
  rcases X_restr_or (Γ.step A) (fun a => Γ.X A a < b) a with ⟨h6, h7⟩ | ⟨h6, h7⟩ <;>
  rcases X_restr_or (Γ.step A) (fun a => Γ.X A a ≠ b ∧ Γ.X (Γ.step A) a ≠ b) a with
    ⟨h8, h9⟩ | ⟨h8, h9⟩ <;>
  rw [h5, h7, h9] <;> omega

/-- Restricting to the agents left of `b` commutes with iterating `kill Γ b`,
provided no agent starts at `b`: for every `t`, the left agents of
`(kill Γ b)^[t] A` are exactly `(kill Γ b)^[t] (lft Γ b A)`, and no agent is
at `b` in the iterated state. -/
theorem lft_kills {b : ℕ} (hb : 2 ≤ b) {A : Γ.S} (hA : ∀ a, Γ.X A a ≠ b) :
    ∀ t, lft Γ b ((kill Γ b)^[t] A) = (kill Γ b)^[t] (lft Γ b A) ∧
      ∀ a, Γ.X ((kill Γ b)^[t] A) a ≠ b
  | 0 => ⟨rfl, hA⟩
  | t + 1 => by
    obtain ⟨h1, h2⟩ := lft_kills hb hA t
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', lft_kill hb h2, h1]
    exact ⟨rfl, kill_ne hb _⟩

/-- `Γ.W b` is preserved by `kill Γ b` at every iterate: if `A` is a winning
state for hole `b`, so is `(kill Γ b)^[t] A` for all `t`. -/
theorem win_kills {b : ℕ} {A : Γ.S} (h : Γ.W b A) : ∀ t, Γ.W b ((kill Γ b)^[t] A)
  | 0 => h
  | t + 1 => by rw [Function.iterate_succ_apply']; exact Γ.win_kill _ _ (win_kills h t)

variable (hH : Home Γ)
include hH

/-- With an always active hole the agents left of it visit all nodes left of it. -/
theorem act_left {b : ℕ} {A : Γ.S} (h : Γ.W b A) (hA : ∀ a, Γ.X A a ≠ b) {v : ℕ} (h1 : 1 ≤ v)
    (h2 : v < b) : ∃ t a, Γ.X ((kill Γ b)^[t] (lft Γ b A)) a = v := by
  obtain ⟨t, a, ha⟩ := hH.act b A h v h1 h2
  refine ⟨t, a, ?_⟩
  rw [← (lft_kills (Γ.win_range _ _ h).1 hA t).1]
  exact ((X_restr _ _ a).1 (by omega)).trans ha

/-- **Some agent is left of the hole**, on the side of the home. -/
theorem exists_left {b : ℕ} {A : Γ.S} (h : Γ.W b A) : ∃ a, Γ.X A a ≠ 0 ∧ Γ.X A a < b := by
  by_contra hno
  push Not at hno
  have hb := (Γ.win_range _ _ h).1
  have hk : Γ.W b (kill Γ b A) := Γ.win_kill _ _ h
  obtain ⟨t, a, ha⟩ := act_left hH hk (kill_ne hb A) le_rfl hb
  have h0 : ∀ a, Γ.X (lft Γ b (kill Γ b A)) a = 0 := by
    intro a
    unfold lft
    rcases X_restr_or (kill Γ b A) (fun a => Γ.X (kill Γ b A) a < b) a with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · rw [h5]
      by_cases h6 : Γ.X A a = 0
      · exact kill_dead h6
      have h7 := hno a h6
      have h8 := Γ.cont_down A a
      unfold kill at h4 ⊢
      rcases X_restr_or (Γ.step A) (fun a => Γ.X A a ≠ b ∧ Γ.X (Γ.step A) a ≠ b) a with
        ⟨h9, h10⟩ | ⟨h9, h10⟩
      · rw [h10] at h4
        omega
      · exact h10
    · exact h5
  have h1 : ∀ t a, Γ.X ((kill Γ b)^[t] (lft Γ b (kill Γ b A))) a = 0 := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih => intro a; rw [Function.iterate_succ_apply']; exact kill_dead (ih a)
  rw [h1] at ha
  omega

/-- **One agent alone on the side of the home does not know which of two adjacent nodes is the
hole.** -/
theorem solo_left {q : ℕ} {A₁ A₂ : Γ.S} (h1 : Γ.W q A₁) (h2 : Γ.W (q + 1) A₂)
    (n1 : ∀ a, Γ.X A₁ a ≠ q) (n2 : ∀ a, Γ.X A₂ a ≠ q + 1) (e : lft Γ q A₁ = lft Γ (q + 1) A₂)
    (one : ∀ a c, a ≠ c → Γ.X (lft Γ q A₁) a = 0 ∨ Γ.X (lft Γ q A₁) c = 0) : False := by
  have hq := (Γ.win_range _ _ h1).1
  obtain ⟨t, a, ha⟩ := act_left hH h2 n2 (v := q) (by omega) (by omega)
  rw [← e] at ha
  obtain ⟨t, -, -, ⟨a, ha⟩, hf⟩ := firstT
    (fun t => ∃ a, Γ.X ((kill Γ (q + 1))^[t] (lft Γ q A₁)) a = q) (Nat.zero_le t) ⟨a, ha⟩
  have hB : ∀ a, Γ.X (lft Γ q A₁) a < q := by
    intro a
    unfold lft
    rcases X_restr_or A₁ (fun a => Γ.X A₁ a < q) a with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> omega
  have step_le : ∀ (C : Γ.S) (b : ℕ) (a : Fin k), Γ.X (kill Γ b C) a ≤ Γ.X C a + 1 := by
    intro C b a
    unfold kill
    have := Γ.cont_up C a
    rcases X_restr_or (Γ.step C) (fun a => Γ.X C a ≠ b ∧ Γ.X (Γ.step C) a ≠ b) a with
      ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> omega
  have same : ∀ s, s < t → (kill Γ q)^[s] (lft Γ q A₁) = (kill Γ (q + 1))^[s] (lft Γ q A₁) ∧
      ∀ a, Γ.X ((kill Γ (q + 1))^[s] (lft Γ q A₁)) a < q := by
    intro s
    induction s with
    | zero => exact fun _ => ⟨rfl, hB⟩
    | succ s ih =>
      intro hs
      obtain ⟨i1, i2⟩ := ih (by omega)
      have i3 : ∀ a, Γ.X ((kill Γ (q + 1))^[s + 1] (lft Γ q A₁)) a < q := by
        intro a
        have h3 := hf (s + 1) (by omega) hs
        have h4 : Γ.X ((kill Γ (q + 1))^[s + 1] (lft Γ q A₁)) a ≠ q := fun h => h3 ⟨a, h⟩
        have h5 := i2 a
        rw [Function.iterate_succ_apply'] at h4 ⊢
        have := step_le ((kill Γ (q + 1))^[s] (lft Γ q A₁)) (q + 1) a
        omega
      refine ⟨?_, i3⟩
      have k1 : kill Γ (q + 1) ((kill Γ (q + 1))^[s] (lft Γ q A₁)) =
          Γ.step ((kill Γ (q + 1))^[s] (lft Γ q A₁)) := by
        refine kill_idle fun a => ?_
        have h5 := i2 a
        have := Γ.cont_up ((kill Γ (q + 1))^[s] (lft Γ q A₁)) a
        omega
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', i1, k1]
      refine kill_idle fun a => ?_
      have h5 := i2 a
      have h6 := i3 a
      rw [Function.iterate_succ_apply', k1] at h6
      omega
  obtain _ | s := t
  · have := hB a
    have ha : Γ.X (lft Γ q A₁) a = q := ha
    omega
  obtain ⟨i1, i2⟩ := same s (Nat.lt_succ_self s)
  have w := win_kills h1 (s + 1)
  obtain ⟨c, hc0, hc⟩ := exists_left hH w
  have hc' : Γ.X (lft Γ q ((kill Γ q)^[s + 1] A₁)) c ≠ 0 := by
    rw [show Γ.X (lft Γ q ((kill Γ q)^[s + 1] A₁)) c = _ from (X_restr _ _ c).1 hc]
    exact hc0
  rw [(lft_kills hq n1 (s + 1)).1, Function.iterate_succ_apply', i1] at hc'
  have dead : ∀ (s : ℕ) (d : Fin k), Γ.X (lft Γ q A₁) d = 0 →
      Γ.X ((kill Γ (q + 1))^[s] (lft Γ q A₁)) d = 0 := by
    intro s d hd
    induction s with
    | zero => exact hd
    | succ s ih => rw [Function.iterate_succ_apply']; exact kill_dead ih
  by_cases hca : c = a
  · subst hca
    have h3 := i2 c
    rw [Function.iterate_succ_apply'] at ha
    generalize (kill Γ (q + 1))^[s] (lft Γ q A₁) = C at ha hc' h3
    unfold kill at ha hc'
    rcases X_restr_or (Γ.step C) (fun a => Γ.X C a ≠ q + 1 ∧ Γ.X (Γ.step C) a ≠ q + 1) c with
      ⟨-, h5⟩ | ⟨-, h5⟩ <;>
    rcases X_restr_or (Γ.step C) (fun a => Γ.X C a ≠ q ∧ Γ.X (Γ.step C) a ≠ q) c with
      ⟨h6, h7⟩ | ⟨-, h7⟩ <;> omega
  · rcases one c a hca with h3 | h3
    · exact hc' (kill_dead (dead s c h3))
    · have := dead (s + 1) a h3
      omega

/-- **Two agents always stay near the home**, left of two adjacent possible holes. -/
theorem two_guards {q : ℕ} {A : Γ.S} (h1 : Γ.W q A) (h2 : Γ.W (q + 1) A) :
    ∃ a c, a ≠ c ∧ Γ.X A a ≠ 0 ∧ Γ.X A a ≤ q + 1 ∧ Γ.X A c ≠ 0 ∧ Γ.X A c ≤ q + 1 := by
  obtain ⟨a, ha, ha'⟩ := exists_left hH h1
  by_contra hno
  have oth : ∀ c, c ≠ a → Γ.X A c = 0 ∨ q + 1 < Γ.X A c := by
    intro c hc
    by_contra h
    exact hno ⟨a, c, Ne.symm hc, ha, by omega, by omega, by omega⟩
  refine solo_left hH h1 h2 (fun c => ?_) (fun c => ?_) ?_ fun c d hcd => ?_
  · by_cases hc : c = a
    · subst hc; omega
    · have := oth c hc
      have := (Γ.win_range _ _ h1).1
      omega
  · by_cases hc : c = a
    · subst hc; omega
    · have := oth c hc
      omega
  · refine Γ.restr_congr _ _ _ fun c hc0 => ?_
    by_cases hc : c = a
    · subst hc; omega
    · have := oth c hc
      omega
  · unfold lft
    have key : ∀ c, c ≠ a → Γ.X (Γ.restr A fun a => Γ.X A a < q) c = 0 := by
      intro c hc
      have := oth c hc
      rcases X_restr_or A (fun a => Γ.X A a < q) c with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> omega
    by_cases hc : c = a
    · exact .inr (key d (by rintro rfl; exact hcd hc))
    · exact .inl (key c hc)

omit hH

/-! ### At most `m` agents are left -/

/-- At most `m` agents are left. -/
def Few (Γ : Game k n) (A : Γ.S) (m : ℕ) : Prop :=
  (Finset.univ.filter fun a => Γ.X A a ≠ 0).card ≤ m

theorem Few.tr {A : Γ.S} {m : ℕ} (h : Few Γ A m) (t : ℕ) : Few Γ (Γ.tr A t) m := by
  refine le_trans (Finset.card_le_card fun a ha => ?_) h
  rw [Finset.mem_filter] at ha ⊢
  exact ⟨ha.1, fun h => ha.2 ((Game.x_dead A a t).2 h)⟩

theorem Few.restr {A : Γ.S} {m : ℕ} (h : Few Γ A (m + 1)) {R : Fin k → Prop} {a : Fin k}
    (ha : Γ.X A a ≠ 0) (hR : ¬ R a) : Few Γ (Γ.restr A R) m := by
  have h1 : (Finset.univ.filter fun c => Γ.X (Γ.restr A R) c ≠ 0) ⊆
      (Finset.univ.filter fun c => Γ.X A c ≠ 0).erase a := by
    intro c hc
    rw [Finset.mem_filter] at hc
    rw [Finset.mem_erase, Finset.mem_filter]
    rcases X_restr_or A R c with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · exact ⟨by rintro rfl; exact hR h4, hc.1, by rw [← h5]; exact hc.2⟩
    · exact absurd h5 hc.2
  have h2 := Finset.card_le_card h1
  rw [Finset.card_erase_of_mem (by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, ha⟩)] at h2
  unfold Few at h ⊢
  omega

theorem Few.restr2 {A : Γ.S} {m : ℕ} (h : Few Γ A (m + 2)) {R : Fin k → Prop} {a c : Fin k}
    (hac : a ≠ c) (ha : Γ.X A a ≠ 0) (hc : Γ.X A c ≠ 0) (hR : ¬ R a) (hR' : ¬ R c) :
    Few Γ (Γ.restr A R) m := by
  have h1 : Few Γ (Γ.restr A fun d => d ≠ a) (m + 1) := h.restr ha (by simp)
  have h2 := h1.restr (R := R) (a := c) (by rwa [(X_restr A (fun d => d ≠ a) c).1 (Ne.symm hac)]) hR'
  rw [Γ.restr_restr] at h2
  rwa [Γ.restr_congr A R (fun d => d ≠ a ∧ R d) fun d _ =>
    ⟨fun h => ⟨by rintro rfl; exact hR h, h⟩, fun h => h.2⟩]

theorem Few.not_list {A : Γ.S} {m : ℕ} (h : Few Γ A m) {l : List (Fin k)} (hl : l.Nodup)
    (h0 : ∀ a ∈ l, Γ.X A a ≠ 0) : l.length ≤ m := by
  rw [← List.toFinset_card_of_nodup hl]
  refine le_trans (Finset.card_le_card fun a ha => ?_) h
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_univ _, h0 a (List.mem_toFinset.1 ha)⟩

/-- `m` agents outside the interval `lo, …, hi` of possible holes lose, if it has more than `N`
nodes. -/
def Imp (Γ : Game k n) (m N : ℕ) : Prop :=
  ∀ A lo hi, 2 ≤ lo → lo + N ≤ hi → Few Γ A m → (∀ a, Γ.X A a < lo ∨ hi < Γ.X A a) →
    (∀ p, lo ≤ p → p ≤ hi → Γ.W p A) → False

theorem Imp.mono {m N N' : ℕ} (h : Imp Γ m N) (hN : N ≤ N') : Imp Γ m N' :=
  fun A lo hi h1 h2 => h A lo hi h1 (by omega)

/-- The nodes of the agents in the benign run, as integers. -/
def pos (Γ : Game k n) (A : Γ.S) (t : ℕ) (a : Fin k) : ℤ := (Γ.x A t a : ℤ)

theorem pos_slow (A : Γ.S) : Slow (pos Γ A) := fun t a => by
  have := Game.x_up A t a
  have := Game.x_down A t a
  unfold pos
  omega

variable {A : Γ.S} {T u v m N : ℕ}

/-- An agent that crosses alone can be destroyed at every node. -/
theorem solo_rule (hu : 2 ≤ u) (hN : 1 ≤ N) (hI : Imp Γ m N) (hF : Few Γ A (m + 1))
    (hW : ∀ p, u ≤ p → p ≤ v → Γ.W p A) : Solo (pos Γ A) T u v N := by
  intro a r t lo hi h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨lo, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ lo by omega)
  obtain ⟨hi, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ hi by omega)
  unfold pos at h6 h7 h8
  have hrt : r ≠ t := by rintro rfl; omega
  have g : ∀ p, lo ≤ p → p ≤ hi → Γ.Gd A p t fun c => c ≠ a := by
    intro p hp hp'
    have hq : ∃ q, r ≤ q ∧ q ≤ t ∧ Γ.x A q a = p := by
      rcases h7 with ⟨h7, h7'⟩ | ⟨h7, h7'⟩
      · obtain ⟨q, g1, g2, g3, g4⟩ := firstT (fun τ => p ≤ Γ.x A τ a) h1 (by omega)
        refine ⟨q, g1, g2, ?_⟩
        by_cases hqr : q = r
        · subst hqr; omega
        obtain ⟨q, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
        have := g4 q (by omega) (by omega)
        have := Game.x_up A q a
        omega
      · obtain ⟨q, g1, g2, g3, g4⟩ := firstT (fun τ => Γ.x A τ a ≤ p) h1 (by omega)
        refine ⟨q, g1, g2, ?_⟩
        by_cases hqr : q = r
        · subst hqr; omega
        obtain ⟨q, rfl⟩ : ∃ m, q = m + 1 := ⟨q - 1, by omega⟩
        have := g4 q (by omega) (by omega)
        have := Game.x_down A q a
        omega
    obtain ⟨q, hq1, hq2, hq3⟩ := hq
    obtain ⟨ρ, g1, g2, g3⟩ : ∃ ρ, r ≤ ρ ∧ ρ < t ∧ (Γ.x A ρ a = p ∨ Γ.x A (ρ + 1) a = p) := by
      by_cases hqt : q = t
      · subst hqt
        exact ⟨q - 1, by omega, by omega, .inr (by rwa [Nat.sub_add_cancel (by omega)])⟩
      · exact ⟨q, hq1, by omega, .inl hq3⟩
    refine Game.solo_kill (hW p (by omega) (by omega)) g2 g3 (fun c hc => ?_) fun τ h9 h10 c hc h11 => ?_
    · have := h8 ρ (by omega) (by omega) c hc
      have := h8 (ρ + 1) (by omega) (by omega) c hc
      omega
    · have := h8 τ (by omega) (by omega) c hc
      have := h6 τ (by omega) (by omega)
      omega
  refine hI _ lo hi (by omega) (by omega) ((hF.tr t).restr (a := a) ?_ (by simp)) (fun c => ?_) g
  · have := h6 t h1 le_rfl
    show Γ.x A t a ≠ 0
    omega
  · rcases X_restr_or (Γ.tr A t) (fun c => c ≠ a) c with ⟨h9, h10⟩ | ⟨h9, h10⟩
    · have := h8 t h1 le_rfl c h9
      rw [h10]
      show Γ.x A t c < lo ∨ hi < Γ.x A t c
      omega
    · omega

/-- Two agents that cross together can both be destroyed at every node. -/
theorem pair_rule (hu : 2 ≤ u) (hN : 1 ≤ N) (hI : Imp Γ m N) (hF : Few Γ A (m + 2))
    (hW : ∀ p, u ≤ p → p ≤ v → Γ.W p A) : Pair (pos Γ A) T u v N := by
  intro a c z t lo hi hac h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨lo, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ lo by omega)
  obtain ⟨hi, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ hi by omega)
  have g : ∀ p, lo ≤ p → p ≤ hi → Γ.Gd A p t fun d => d ≠ a ∧ d ≠ c := by
    intro p hp hp'
    obtain ⟨ρ, σ, e, f, g1, g2, g3, g4, g5, g6, g7, g8⟩ :
      ∃ ρ σ e f, (e = a ∧ f = c ∨ e = c ∧ f = a) ∧ z ≤ ρ ∧ ρ ≤ σ ∧ σ < t ∧
      (pos Γ A ρ e = p ∨ pos Γ A (ρ + 1) e = p) ∧ (pos Γ A σ f = p ∨ pos Γ A (σ + 1) f = p) ∧
      (ρ < σ → pos Γ A ρ f ≠ p ∧ pos Γ A (ρ + 1) f ≠ p) ∧
      ∀ τ, ρ < τ → τ ≤ σ → pos Γ A τ e ≠ pos Γ A τ f := by
      rcases h6 with h6 | h6
      · exact joint_up (pos_slow A) h1 (by omega) (by omega) (by omega) (by omega)
      · exact joint_down (pos_slow A) h1 (by omega) (by omega) (by omega) (by omega)
    unfold pos at h6 h7 h8 g5 g6 g7 g8
    have hef : ∀ d, (d ≠ a ∧ d ≠ c) ↔ (d ≠ e ∧ d ≠ f) := by
      intro d
      rcases g1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Iff.rfl
      · exact and_comm
    have nt : ∀ τ, z ≤ τ → τ < t → ∀ d, d ≠ e → d ≠ f → Γ.x A τ d ≠ p ∧ Γ.x A (τ + 1) d ≠ p := by
      intro τ g9 g10 d hd hd'
      obtain ⟨hd, hd'⟩ := (hef d).2 ⟨hd, hd'⟩
      have := h7 τ g9 (by omega) d hd hd'
      have := h7 (τ + 1) (by omega) (by omega) d hd hd'
      omega
    have nm : ∀ τ, z < τ → τ ≤ t → ∀ d, d ≠ e → d ≠ f →
        Γ.x A τ d ≠ Γ.x A τ e ∧ Γ.x A τ d ≠ Γ.x A τ f := by
      intro τ g9 g10 d hd hd'
      obtain ⟨hd, hd'⟩ := (hef d).2 ⟨hd, hd'⟩
      have := h8 τ g9 g10 d hd hd'
      rcases g1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have w := hW p (by omega) (by omega)
    have s1 : Γ.Gd A p (σ + 1) fun d => d ≠ e ∧ d ≠ f := by
      by_cases hρ : ρ = σ
      · subst hρ
        refine Game.gd_congr (Game.gd_kill_top w ρ) fun d _ => ⟨fun h => ⟨?_, ?_⟩, fun h => ?_⟩
        · rintro rfl; omega
        · rintro rfl; omega
        · exact nt ρ g2 g4 d h.1 h.2
      · have s0 : Γ.Gd A p σ fun d => d ≠ e := by
          refine Game.solo_kill (r := ρ) (t := σ) (a := e) w (by omega) (by omega) (fun d hd => ?_) fun τ g9 g10 d hd g11 => ?_
          · by_cases hdf : d = f
            · subst hdf
              have := g7 (by omega)
              omega
            · exact nt ρ g2 (by omega) d hd hdf
          · by_cases hdf : d = f
            · subst hdf
              have := g8 τ g9 (by omega)
              omega
            · exact absurd g11 (nm τ (by omega) (by omega) d hd hdf).1
        refine Game.gd_congr (Game.gd_kill s0 fun d d' hd hd' g11 => ?_)
          fun d _ => ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, nt σ (by omega) g4 d h.1 h.2⟩⟩
        · have hd : d ≠ e := hd
          obtain rfl : d' = e := not_not.1 hd'
          by_cases hdf : d = f
          · subst hdf
            have := g8 σ (by omega) le_rfl
            omega
          · exact absurd g11 (nm σ (by omega) (by omega) d hd hdf).1
        · rintro rfl
          have := h.2
          omega
    refine Game.gd_congr (Game.gd_run s1 g4 fun τ g9 g10 d d' hd hd' g11 => ?_)
      fun d _ => (hef d).symm
    exfalso
    have := nm τ (by omega) (by omega) d hd.1 hd.2
    by_cases h : d' = e
    · subst h; omega
    · by_cases h' : d' = f
      · subst h'; omega
      · exact hd' ⟨h, h'⟩
  unfold pos at h6 h7 h8
  have al : ∀ d, d = a ∨ d = c → Γ.X (Γ.tr A t) d ≠ 0 := by
    intro d hd h
    have h9 : Γ.x A t d = 0 := h
    have h10 := (Game.x_dead' A d z t).1 h9
    rcases hd with rfl | rfl <;> omega
  refine hI _ lo hi (by omega) (by omega) ((hF.tr t).restr2 hac (al a (.inl rfl)) (al c (.inr rfl))
    (by simp) (by simp)) (fun d => ?_) g
  rcases X_restr_or (Γ.tr A t) (fun d => d ≠ a ∧ d ≠ c) d with ⟨h9, h10⟩ | ⟨h9, h10⟩
  · have := h7 t h1 le_rfl d h9.1 h9.2
    rw [h10]
    show Γ.x A t d < lo ∨ hi < Γ.x A t d
    omega
  · omega

/-- `no_cross` in the game. -/
theorem no_visit (hu : 2 ≤ u) (hN : 1 ≤ N) (h1 : Imp Γ (m + 1) N) (h2 : Imp Γ m N)
    (hF : Few Γ A (m + 2)) (hW : ∀ p, u ≤ p → p ≤ v → Γ.W p A)
    (two : ∀ τ, τ ≤ T → ∀ a b c, a ≠ b → a ≠ c → b ≠ c → u ≤ Γ.x A τ a → Γ.x A τ a ≤ v →
      u ≤ Γ.x A τ b → Γ.x A τ b ≤ v → u ≤ Γ.x A τ c → Γ.x A τ c ≤ v → False)
    (out : ∀ a, Γ.X A a < u ∨ v < Γ.X A a) {w : ℕ} (hw : u + 4 * N + 5 ≤ w)
    (hwv : w + 4 * N + 5 ≤ v) : ∀ τ, τ ≤ T → ∀ a, Γ.x A τ a ≠ w := by
  intro τ hτ a ha
  refine no_cross (T := T) (pos_slow A) (solo_rule (v := v) hu hN h1 hF hW)
    (pair_rule hu hN h2 hF hW) (by omega) (fun τ h a b c h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_)
    (fun a => ?_) (w := (w : ℤ)) (by omega) (by omega) τ hτ a (by unfold pos; omega)
  · unfold pos at h4 h5 h6 h7 h8 h9
    exact two τ h a b c h1 h2 h3 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  · have := out a
    show (Γ.x A 0 a : ℤ) < u ∨ (v : ℤ) < Γ.x A 0 a
    have e : Γ.x A 0 a = Γ.X A a := rfl
    omega

include hH

theorem imp_one : Imp Γ 1 1 := by
  intro A lo hi h1 h2 hF _ hW
  obtain ⟨a, c, hac, ha, -, hc, -⟩ := two_guards hH (hW lo le_rfl (by omega))
    (hW (lo + 1) (by omega) (by omega))
  have := hF.not_list (l := [a, c]) (by simp [hac]) (by simp [ha, hc])
  simp at this

theorem imp_two : Imp Γ 2 3 := by
  intro A lo hi h1 h2 hF _ hW
  obtain ⟨t, b, hb⟩ := hH.run _ _ (hW (lo + 3) (by omega) (by omega)) (lo + 2) (by omega) (by omega)
  obtain ⟨a, c, hac, ha, ha', hc, hc'⟩ := two_guards hH
    (Game.win_tr (hW lo le_rfl (by omega)) t) (Game.win_tr (hW (lo + 1) (by omega) (by omega)) t)
  have hb : Γ.X (Γ.tr A t) b = lo + 2 := hb
  have := (hF.tr t).not_list (l := [a, c, b])
    (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hac, by rintro rfl; omega⟩, by rintro rfl; omega⟩)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨ha, hc, by omega⟩)
  simp at this

omit hH in
/-- Five different agents. -/
theorem five_ne {a b c d e : Fin k} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : b ≠ c) (h4 : d ≠ e)
    (h5 : d ≠ a) (h6 : d ≠ b) (h7 : d ≠ c) (h8 : e ≠ a) (h9 : e ≠ b) (h10 : e ≠ c) :
    [a, b, c, d, e].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, not_false_eq_true, and_true]
  exact ⟨⟨h1, h2, Ne.symm h5, Ne.symm h8⟩, ⟨h3, Ne.symm h6, Ne.symm h9⟩, ⟨Ne.symm h7, Ne.symm h10⟩, h4⟩

theorem imp_step (hm : m ≤ 2) (hN : 1 ≤ N) (h1 : Imp Γ (m + 1) N) (h2 : Imp Γ m N) :
    Imp Γ (m + 2) (8 * N + 13) := by
  intro A lo hi h3 h4 hF hO hW
  obtain ⟨t, b, hb⟩ := hH.run _ _ (hW hi (by omega) le_rfl) (lo + 2 + (4 * N + 5)) (by omega)
    (by omega)
  refine no_visit (T := t) (u := lo + 2) (v := hi) (by omega) hN h1 h2 hF
    (fun p h h' => hW p (by omega) h') (fun τ _ a b c h5 h6 h7 h8 _ h10 _ h12 _ => ?_)
    (fun a => by have := hO a; omega) (by omega) (by omega) t le_rfl b hb
  obtain ⟨d, e, hde, hd, hd', he, he'⟩ := two_guards hH
    (Game.win_tr (hW lo le_rfl (by omega)) τ) (Game.win_tr (hW (lo + 1) (by omega) (by omega)) τ)
  have r : ∀ a, Γ.x A τ a = Γ.X (Γ.tr A τ) a := fun _ => rfl
  rw [r] at h8 h10 h12
  have := (hF.tr τ).not_list (l := [a, b, c, d, e])
    (five_ne h5 h6 h7 hde (by rintro rfl; omega) (by rintro rfl; omega) (by rintro rfl; omega)
      (by rintro rfl; omega) (by rintro rfl; omega) (by rintro rfl; omega))
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨by omega, by omega, by omega, hd, he⟩)
  simp only [List.length_cons, List.length_nil] at this
  omega

theorem imp_three : Imp Γ 3 37 :=
  imp_step hH (by omega) (by omega) (imp_two hH) ((imp_one hH).mono (by omega))

/-- **Four agents, on both sides of 310 possible holes, lose.** -/
theorem imp_four : Imp Γ 4 309 :=
  imp_step hH (by omega) (by omega) (imp_three hH) ((imp_two hH).mono (by omega))

/-! ### An agent on the far side of the hole -/

/-- **An agent on the far side that does not know which of `q`, `q + 1` is the hole does not help two
agents on the side of the home.** -/
theorem trapped {q : ℕ} {B : Γ.S} {f : Fin k} (h1 : Γ.W q B) (h2 : Γ.W (q + 1) B)
    (hf : q + 2 ≤ Γ.X B f) (ho : ∀ a, a ≠ f → Γ.X B a < q)
    (two : Few Γ (Γ.restr B fun a => a ≠ f) 2) :
    (∃ t a, Γ.x (Γ.restr B fun a => a ≠ f) t a = q) ∧
      ∀ t a, q + 1 ≤ Γ.x (Γ.restr B fun a => a ≠ f) t a →
        Γ.W (q + 1) (Γ.tr (Γ.restr B fun a => a ≠ f) t) := by
  have hq := (Γ.win_range _ _ h1).1
  have stay : ∀ t, (∀ τ, τ ≤ t → ∀ a, Γ.x B τ a ≠ q + 1) →
      q + 2 ≤ Γ.x B t f ∧ ∀ a, a ≠ f → Γ.x B t a ≤ q := by
    intro t
    induction t with
    | zero => exact fun _ => ⟨hf, fun a ha => (ho a ha).le⟩
    | succ t ih =>
      intro h
      obtain ⟨h3, h4⟩ := ih fun τ hτ => h τ (by omega)
      refine ⟨?_, fun a ha => ?_⟩
      · have := h (t + 1) le_rfl f
        have := Game.x_down B t f
        omega
      · have := h (t + 1) le_rfl a
        have := Game.x_up B t a
        have := h4 a ha
        omega
  have eq : ∀ t, (∀ τ, τ < t → ∀ a, Γ.x B τ a ≠ q + 1) →
      Γ.tr (Γ.restr B fun a => a ≠ f) t = Γ.restr (Γ.tr B t) fun a => a ≠ f := by
    intro t h
    refine Game.tr_restr fun τ hτ a c ha hc hac => ?_
    obtain ⟨h3, h4⟩ := stay τ fun τ' h' => h τ' (by omega)
    obtain rfl : c = f := not_not.1 hc
    have := h4 a ha
    omega
  have low : ∀ t, (∀ τ, τ ≤ t → ∀ a, Γ.x B τ a ≠ q + 1) → ∀ a,
      Γ.x (Γ.restr B fun a => a ≠ f) t a ≤ q := by
    intro t h a
    unfold Game.x
    rw [eq t fun τ hτ => h τ (by omega)]
    rcases X_restr_or (Γ.tr B t) (fun a => a ≠ f) a with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · rw [h4]; exact (stay t h).2 a h3
    · omega
  by_cases hit : ∃ t a, Γ.x B t a = q + 1
  · obtain ⟨t, hit⟩ := hit
    obtain ⟨t, -, -, ⟨b, hb⟩, hfi⟩ := firstT (fun t => ∃ a, Γ.x B t a = q + 1) (Nat.zero_le t) hit
    have hfi : ∀ τ, τ < t → ∀ a, Γ.x B τ a ≠ q + 1 := fun τ h a h' => hfi τ (Nat.zero_le τ) h ⟨a, h'⟩
    obtain _ | u := t
    · exfalso
      have hb : Γ.X B b = q + 1 := hb
      by_cases hbf : b = f
      · subst hbf; omega
      · have := ho b hbf; omega
    obtain ⟨sf, so⟩ := stay u fun τ hτ => hfi τ (by omega)
    have sf' := Game.x_down B u f
    by_cases hg : ∃ g, g ≠ f ∧ Γ.x B (u + 1) g = q + 1
    · exfalso
      obtain ⟨g, hgf, hg⟩ := hg
      have hgu : Γ.x B u g = q := by
        have := so g hgf
        have := Game.x_up B u g
        omega
      have w1 := Game.gd_kill_top h1 u
      have w2 := Game.gd_kill_top h2 u
      obtain ⟨e, he0, he⟩ := exists_left hH w1
      have r1 := fun a => X_restr_or (Γ.tr B (u + 1))
        (fun a => Γ.x B u a ≠ q ∧ Γ.x B (u + 1) a ≠ q) a
      have r2 := fun a => X_restr_or (Γ.tr B (u + 1))
        (fun a => Γ.x B u a ≠ q + 1 ∧ Γ.x B (u + 1) a ≠ q + 1) a
      have rx : ∀ a, Γ.X (Γ.tr B (u + 1)) a = Γ.x B (u + 1) a := fun _ => rfl
      simp only [rx] at r1 r2
      have he1 := r1 e
      have hef : e ≠ f := by rintro rfl; omega
      have heg : e ≠ g := by rintro rfl; omega
      have dead : ∀ a, a ≠ f → a ≠ g → a ≠ e → Γ.x B (u + 1) a = 0 := by
        intro a haf hag hae
        by_contra h0
        have al : ∀ a, a ≠ f → Γ.x B (u + 1) a ≠ 0 → Γ.X (Γ.restr B fun a => a ≠ f) a ≠ 0 := by
          intro a ha h3
          rw [(X_restr B (fun a => a ≠ f) a).1 ha]
          exact fun h4 => h3 ((Game.x_dead B a (u + 1)).2 h4)
        have := two.not_list (l := [g, e, a])
          (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
                List.nodup_nil, not_false_eq_true, and_true]
              exact ⟨⟨Ne.symm heg, Ne.symm hag⟩, Ne.symm hae⟩)
          (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
              exact ⟨al g hgf (by omega), al e hef (by omega), al a haf h0⟩)
        simp at this
      refine solo_left hH w1 w2 (fun a => ?_) (fun a => ?_) ?_ ?_
      · have := r1 a; omega
      · have := r2 a; omega
      · unfold lft
        rw [Γ.restr_restr, Γ.restr_restr]
        refine Γ.restr_congr _ _ _ fun a ha => ?_
        rw [rx] at ha
        have a1 := r1 a
        have a2 := r2 a
        by_cases haf : a = f
        · subst haf; omega
        by_cases hag : a = g
        · subst hag; omega
        by_cases hae : a = e
        · subst hae
          have := so a hef
          omega
        · exact absurd (dead a haf hag hae) ha
      · have key : ∀ a, a ≠ e → Γ.X (lft Γ q (Γ.restr (Γ.tr B (u + 1)) fun a =>
            Γ.x B u a ≠ q ∧ Γ.x B (u + 1) a ≠ q)) a = 0 := by
          intro a hae
          unfold lft
          have a1 := r1 a
          rcases X_restr_or (Γ.restr (Γ.tr B (u + 1)) fun a =>
            Γ.x B u a ≠ q ∧ Γ.x B (u + 1) a ≠ q) (fun a => Γ.X (Γ.restr (Γ.tr B (u + 1)) fun a =>
            Γ.x B u a ≠ q ∧ Γ.x B (u + 1) a ≠ q) a < q) a with ⟨h4, h5⟩ | ⟨h4, h5⟩
          · rw [h5]
            by_cases haf : a = f
            · subst haf; omega
            by_cases hag : a = g
            · subst hag; omega
            have := dead a haf hag hae
            omega
          · exact h5
        intro a c hac
        by_cases hae : a = e
        · exact .inr (key c fun h => hac (hae.trans h.symm))
        · exact .inl (key a hae)
    · have hbf : b = f := by
        by_contra h
        exact hg ⟨b, h, hb⟩
      subst hbf
      have w : Γ.W (q + 1) (Γ.tr (Γ.restr B fun a => a ≠ b) (u + 1)) := by
        rw [eq (u + 1) hfi]
        refine Game.gd_congr (Game.gd_kill_top h2 u) fun a _ => ⟨?_, fun ha => ?_⟩
        · rintro h rfl
          exact h.2 hb
        · exact ⟨hfi u (Nat.lt_succ_self u) a, fun h => hg ⟨a, ha, h⟩⟩
      refine ⟨?_, fun t a ha => ?_⟩
      · obtain ⟨t, a, ha⟩ := hH.run _ _ w q (by omega) (by omega)
        refine ⟨u + 1 + t, a, ?_⟩
        unfold Game.x at ha ⊢
        rwa [Game.tr_add] at ha
      · by_cases htu : t ≤ u
        · have := low t (fun τ hτ => hfi τ (by omega)) a
          omega
        · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show u + 1 ≤ t by omega)
          rw [← Game.tr_add]
          exact Game.win_tr w d
  · have nh : ∀ t a, Γ.x B t a ≠ q + 1 := fun t a h => hit ⟨t, a, h⟩
    refine ⟨?_, fun t a ha => ?_⟩
    · obtain ⟨t, a, ha⟩ := hH.run _ _ h2 q (by omega) (by omega)
      refine ⟨t, a, ?_⟩
      have haf : a ≠ f := by
        rintro rfl
        have := (stay t fun τ _ => nh τ).1
        omega
      unfold Game.x
      rw [eq t fun τ _ => nh τ, (X_restr _ (fun a => a ≠ f) a).1 haf]
      exact ha
    · have := low t (fun τ _ => nh τ) a
      omega

omit hH

/-! ### Three agents enter together -/

/-- The result of the entry of three agents in round `T`, for the holes `q` and `q + 1`: only the
agents of `L` are left, or in addition one agent on the far side that cannot tell `q` from `q + 1`. -/
def Entry (Γ : Game k n) (A : Γ.S) (q T : ℕ) (L : Fin k → Prop) : Prop :=
  Γ.Gd A (q + 1) (T + 1) L ∨ ∃ B f, Γ.W q B ∧ Γ.W (q + 1) B ∧ q + 2 ≤ Γ.X B f ∧
    (Γ.restr B fun a => a ≠ f) = Γ.restr (Γ.tr A (T + 1)) L

section Enter
variable {q s c₀ : ℕ} {L : Fin k → Prop}

/-- Two of the three agents enter in round `T`. -/
theorem enter_two (w0 : Γ.W q A) (w1 : Γ.W (q + 1) A) (hc₀ : c₀ < q) {a b c : Fin k}
    (hab : a ≠ b) (hac : a ≠ c) (hL : ∀ d, L d ↔ d ≠ a ∧ d ≠ b ∧ d ≠ c)
    (ha : Γ.Tch A (q + 1) T a) (hb : Γ.Tch A (q + 1) T b) (hc : Γ.Tch A (q + 1) T c)
    (hb' : Γ.x A T b ≤ q) (hc' : Γ.x A T c ≤ q)
    (lowL : ∀ d, L d → Γ.x A T d < c₀ ∧ Γ.x A (T + 1) d < c₀) : Entry Γ A q T L := by
  unfold Game.Tch at ha hb hc
  have := Game.x_up A T a
  have := Game.x_down A T a
  have := Game.x_up A T b
  have := Game.x_up A T c
  have all : ∀ d, d = a ∨ d = b ∨ d = c ∨ L d := by
    intro d
    rw [hL]
    by_cases h1 : d = a
    · exact .inl h1
    by_cases h2 : d = b
    · exact .inr (.inl h2)
    by_cases h3 : d = c
    · exact .inr (.inr (.inl h3))
    exact .inr (.inr (.inr ⟨h1, h2, h3⟩))
  by_cases h : Γ.x A T a = q + 1 ∨ Γ.x A (T + 1) a = q + 1
  · refine .inl (Game.gd_congr (Game.gd_kill_top w1 T) fun d _ => ⟨fun hd => ?_, fun hd => ?_⟩)
    · rcases all d with rfl | rfl | rfl | h1
      · omega
      · omega
      · omega
      · exact h1
    · have := lowL d hd
      omega
  · refine .inr ⟨Γ.restr (Γ.tr A (T + 1)) fun d => d ≠ b ∧ d ≠ c, a, ?_, ?_, ?_, ?_⟩
    · refine Game.gd_congr (Game.gd_kill_top w0 T) fun d _ => ⟨fun hd => ⟨?_, ?_⟩, fun hd => ?_⟩
      · rintro rfl; omega
      · rintro rfl; omega
      · rcases all d with rfl | rfl | rfl | h1
        · omega
        · exact absurd rfl hd.1
        · exact absurd rfl hd.2
        · have := lowL d h1; omega
    · refine Game.gd_congr (Game.gd_kill_top w1 T) fun d _ => ⟨fun hd => ⟨?_, ?_⟩, fun hd => ?_⟩
      · rintro rfl; omega
      · rintro rfl; omega
      · rcases all d with rfl | rfl | rfl | h1
        · omega
        · exact absurd rfl hd.1
        · exact absurd rfl hd.2
        · have := lowL d h1; omega
    · rw [(X_restr _ (fun d => d ≠ b ∧ d ≠ c) a).1 ⟨hab, hac⟩]
      show q + 2 ≤ Γ.x A (T + 1) a
      omega
    · rw [Γ.restr_restr]
      exact Γ.restr_congr _ _ _ fun d _ => by rw [hL]; tauto

/-- One of the three agents enters in round `T`; `e` was the last of the other two to enter, in round
`m`.  The hole is active in the rounds `m` and `T`, and once more if `f` comes to it alone. -/
theorem enter_one (w0 : Γ.W q A) (w1 : Γ.W (q + 1) A) (hc₀ : c₀ < q) {e f c : Fin k}
    (hef : e ≠ f) (hec : e ≠ c) (hfc : f ≠ c) (hL : ∀ d, L d ↔ d ≠ e ∧ d ≠ f ∧ d ≠ c)
    (hc : Γ.Tch A (q + 1) T c) (hc' : Γ.x A T c ≤ q) {m : ℕ} (hsm : s ≤ m) (hm : m < T)
    (hme : Γ.x A m e ≤ q) (hin : ∀ τ, m < τ → τ ≤ T → q + 1 ≤ Γ.x A τ e ∧ q + 1 ≤ Γ.x A τ f)
    (hfi : ∀ τ, s ≤ τ → τ < T → ∀ a b c, a ≠ b → a ≠ c → b ≠ c → Γ.Tch A (q + 1) τ a →
      Γ.Tch A (q + 1) τ b → Γ.Tch A (q + 1) τ c → False)
    (iso : ∀ m, s ≤ m → m ≤ T → (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Γ.Tch A q m a ∧ Γ.Tch A q m b ∧
      Γ.Tch A q m c) → ∀ τ, m ≤ τ → τ ≤ T + 1 → ∀ d, (L d → Γ.x A τ d < c₀) ∧
        (¬ L d → c₀ < Γ.x A τ d))
    (lowL : ∀ d, L d → Γ.x A T d < c₀ ∧ Γ.x A (T + 1) d < c₀) : Entry Γ A q T L := by
  have em : Γ.x A m e = q ∧ Γ.x A (m + 1) e = q + 1 := by
    have := (hin (m + 1) (by omega) (by omega)).1
    have := Game.x_up A m e
    omega
  have ec : Γ.x A T c = q ∧ Γ.x A (T + 1) c = q + 1 := by
    unfold Game.Tch at hc
    have := Game.x_up A T c
    omega
  have all : ∀ d, d = e ∨ d = f ∨ d = c ∨ L d := by
    intro d
    rw [hL]
    by_cases h1 : d = e
    · exact .inl h1
    by_cases h2 : d = f
    · exact .inr (.inl h2)
    by_cases h3 : d = c
    · exact .inr (.inr (.inl h3))
    exact .inr (.inr (.inr ⟨h1, h2, h3⟩))
  have olow : ∀ τ, m ≤ τ → τ ≤ T → ∀ d, d ≠ e → d ≠ f → Γ.x A τ d ≤ q := by
    intro τ h1 h2 d hd hd'
    by_contra h3
    by_cases h4 : τ = m
    · subst h4
      have := hin (τ + 1) (by omega) (by omega)
      exact hfi τ hsm hm e f d hef (Ne.symm hd) (Ne.symm hd') (.inr this.1) (.inr this.2)
        (.inl (by omega))
    · obtain ⟨τ, rfl⟩ : ∃ m, τ = m + 1 := ⟨τ - 1, by omega⟩
      have := hin (τ + 1) (by omega) (by omega)
      exact hfi τ (by omega) (by omega) e f d hef (Ne.symm hd) (Ne.symm hd') (.inr this.1)
        (.inr this.2) (.inr (by omega))
  have sepA : ∀ τ, m < τ → τ ≤ T → Γ.Sep A τ fun d => d ≠ e ∧ d ≠ f := by
    intro τ h1 h2 d d' hd hd' h3
    exfalso
    have := olow τ h1.le h2 d hd.1 hd.2
    have := hin τ h1 h2
    by_cases h4 : d' = e
    · subst h4; omega
    · by_cases h5 : d' = f
      · subst h5; omega
      · exact hd' ⟨h4, h5⟩
  have finish : ∀ τ, m + 1 ≤ τ → τ ≤ T → Γ.Gd A (q + 1) τ (fun d => d ≠ e ∧ d ≠ f) →
      Entry Γ A q T L := by
    intro τ h1 h2 g
    have g := Game.gd_kill (Game.gd_run g h2 fun τ' h3 h4 => sepA τ' (by omega) (by omega))
      (sepA T hm le_rfl)
    refine .inl (Game.gd_congr g fun d _ => ⟨fun hd => ?_, fun hd => ?_⟩)
    · rw [hL]
      refine ⟨hd.1.1, hd.1.2, ?_⟩
      rintro rfl
      omega
    · have := lowL d hd
      rw [hL] at hd
      exact ⟨⟨hd.1, hd.2.1⟩, by omega, by omega⟩
  have fm := (hin (m + 1) (by omega) (by omega)).2
  have fm' := Game.x_up A m f
  by_cases F0 : Γ.x A m f = q + 1 ∨ Γ.x A (m + 1) f = q + 1
  · refine finish (m + 1) le_rfl (by omega) (Game.gd_congr (Game.gd_kill_top w1 m) fun d _ =>
      ⟨fun hd => ⟨?_, ?_⟩, fun hd => ?_⟩)
    · rintro rfl; omega
    · rintro rfl; omega
    · have := olow m le_rfl hm.le d hd.1 hd.2
      have := olow (m + 1) (by omega) (by omega) d hd.1 hd.2
      omega
  -- from here on `f` is right of `q + 1` in round `m`
  obtain ⟨C, hC⟩ : ∃ C, C = Γ.restr (Γ.tr A (m + 1)) fun d => d ≠ e := ⟨_, rfl⟩
  have split : ∀ t, m + 1 + t ≤ T + 1 → (∀ τ, τ < t → q + 2 ≤ Γ.x C τ f) →
      (Γ.restr (Γ.tr C t) fun d => d ≠ f) = Γ.restr (Γ.tr A (m + 1 + t)) fun d => d ≠ e ∧ d ≠ f := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro ht hf
      have e1 : (Γ.restr C fun d => d ≠ f) = Γ.restr (Γ.tr A (m + 1)) fun d => d ≠ e ∧ d ≠ f := by
        rw [hC, Γ.restr_restr]
      rw [← Game.tr_restr (A := C) (t := t) (R := fun d => d ≠ f), e1,
        Game.tr_restr_from fun τ h1 h2 => sepA τ (by omega) (by omega)]
      intro τ hτ a a' ha ha' haa
      exfalso
      obtain rfl : a' = f := not_not.1 ha'
      have h1 := ih τ hτ (by omega) fun τ' h => hf τ' (by omega)
      have h2 := (X_restr (Γ.tr C τ) (fun d => d ≠ a') a).1 ha
      rw [h1] at h2
      have h3 := hf τ hτ
      have h4 : Γ.X (Γ.tr C τ) a = Γ.x C τ a := rfl
      have h5 : Γ.X (Γ.tr A (m + 1 + τ)) a = Γ.x A (m + 1 + τ) a := rfl
      rcases X_restr_or (Γ.tr A (m + 1 + τ)) (fun d => d ≠ e ∧ d ≠ a') a with ⟨h6, h7⟩ | ⟨h6, h7⟩
      · have := olow (m + 1 + τ) (by omega) (by omega) a h6.1 h6.2
        omega
      · omega
  have posC : ∀ t, m + 1 + t ≤ T + 1 → (∀ τ, τ < t → q + 2 ≤ Γ.x C τ f) → ∀ d, d ≠ f →
      (d ≠ e → Γ.x C t d = Γ.x A (m + 1 + t) d) ∧ (d = e → Γ.x C t d = 0) := by
    intro t ht hf d hd
    have h1 := split t ht hf
    have h2 := (X_restr (Γ.tr C t) (fun d => d ≠ f) d).1 hd
    rw [h1] at h2
    have h4 : Γ.X (Γ.tr C t) d = Γ.x C t d := rfl
    have h5 : Γ.X (Γ.tr A (m + 1 + t)) d = Γ.x A (m + 1 + t) d := rfl
    rcases X_restr_or (Γ.tr A (m + 1 + t)) (fun d => d ≠ e ∧ d ≠ f) d with ⟨h6, h7⟩ | ⟨h6, h7⟩
    · exact ⟨fun _ => by omega, fun h => absurd h h6.1⟩
    · exact ⟨fun h => absurd ⟨h, hd⟩ h6, fun _ => by omega⟩
  have C1 : Γ.W (q + 1) C := by
    rw [hC]
    refine Game.gd_congr (Game.gd_kill_top w1 m) fun d _ => ⟨fun hd => ?_, fun hd => ?_⟩
    · rintro rfl; omega
    · by_cases hdf : d = f
      · subst hdf; omega
      · have := olow m le_rfl hm.le d hd hdf
        have := olow (m + 1) (by omega) (by omega) d hd hdf
        omega
  have C0f : q + 2 ≤ Γ.x C 0 f := by
    show q + 2 ≤ Γ.X C f
    rw [hC, (X_restr _ (fun d => d ≠ e) f).1 (Ne.symm hef)]
    show q + 2 ≤ Γ.x A (m + 1) f
    omega
  obtain ⟨δ, rfl⟩ : ∃ δ, T = m + 1 + δ := Nat.exists_eq_add_of_le hm
  have last : ∀ t, t = δ + 1 → (∀ τ, τ < t → q + 2 ≤ Γ.x C τ f) → ∀ R : Fin k → Prop,
      (∀ d, d ≠ e → (R d ↔ d ≠ f ∧ d ≠ c)) →
      Γ.restr (Γ.tr C t) R = Γ.restr (Γ.tr A (m + 1 + δ + 1)) L := by
    rintro t rfl hf R hR
    have h1 := split (δ + 1) (by omega) hf
    have h2 : Γ.restr (Γ.tr C (δ + 1)) R =
        Γ.restr (Γ.restr (Γ.tr C (δ + 1)) fun d => d ≠ f) fun d => d ≠ c := by
      rw [Γ.restr_restr]
      refine Γ.restr_congr _ _ _ fun d hd => hR d fun hde => hd ?_
      exact (posC (δ + 1) (by omega) hf d (by rw [hde]; exact hef)).2 hde
    rw [h2, h1, Γ.restr_restr]
    exact Γ.restr_congr _ _ _ fun d _ => by rw [hL]; tauto
  by_cases H : ∀ t, t ≤ δ + 1 → q + 2 ≤ Γ.x C t f
  · have H' : ∀ t, t ≤ δ + 1 → ∀ τ, τ < t → q + 2 ≤ Γ.x C τ f := fun t h τ h' => H τ (by omega)
    have cδ := (posC δ (by omega) (H' δ (by omega)) c (Ne.symm hfc)).1 (Ne.symm hec)
    have cδ' := (posC (δ + 1) (by omega) (H' _ le_rfl) c (Ne.symm hfc)).1 (Ne.symm hec)
    have e' : m + 1 + (δ + 1) = m + 1 + δ + 1 := rfl
    rw [e'] at cδ'
    have nt : ∀ d, d ≠ c → ∀ j, j = q ∨ j = q + 1 → Γ.x C δ d ≠ j ∧ Γ.x C (δ + 1) d ≠ j := by
      intro d hd j hj
      have hq : 2 ≤ q := (Γ.win_range _ _ w0).1
      by_cases hdf : d = f
      · subst hdf
        have := H δ (by omega)
        have := H (δ + 1) le_rfl
        omega
      have p1 := posC δ (by omega) (H' δ (by omega)) d hdf
      have p2 := posC (δ + 1) (by omega) (H' _ le_rfl) d hdf
      rw [e'] at p2
      by_cases hde : d = e
      · have := p1.2 hde
        have := p2.2 hde
        omega
      · have := lowL d ((hL d).2 ⟨hde, hdf, hd⟩)
        have := p1.1 hde
        have := p2.1 hde
        omega
    have fin : ∀ j, j = q ∨ j = q + 1 → Γ.W j C → Γ.W j (Γ.restr (Γ.tr C (δ + 1)) fun d => d ≠ c) := by
      intro j hj w
      refine Game.gd_congr (Game.gd_kill_top w δ) fun d _ => ⟨fun hd => ?_, fun hd => nt d hd j hj⟩
      rintro rfl
      omega
    refine .inr ⟨Γ.restr (Γ.tr C (δ + 1)) fun d => d ≠ c, f, ?_, fin _ (.inr rfl) C1, ?_, ?_⟩
    · by_cases K : ∃ d, d ≠ e ∧ d ≠ f ∧ (Γ.x A m d = q ∨ Γ.x A (m + 1) d = q)
      · obtain ⟨d, hde, hdf, hd⟩ := K
        have I := iso m hsm hm.le ⟨e, f, d, hef, Ne.symm hde, Ne.symm hdf, .inl (by omega),
          .inr (by omega), by unfold Game.Tch; omega⟩
        have dc : d = c := by
          by_contra h
          have hl := (hL d).2 ⟨hde, hdf, h⟩
          have := (I m le_rfl (by omega) d).1 hl
          have := (I (m + 1) (by omega) (by omega) d).1 hl
          omega
        subst dc
        have g0 : Γ.Gd C q 0 fun a => a ≠ d := by
          show Γ.W q (Γ.restr C _)
          rw [hC, Γ.restr_restr]
          refine Game.gd_congr (Game.gd_kill_top w0 m) fun a _ => ⟨fun ha => ⟨?_, ?_⟩, fun ha => ?_⟩
          · rintro rfl; omega
          · rintro rfl; omega
          · rcases all a with rfl | rfl | rfl | hl
            · exact absurd rfl ha.1
            · omega
            · exact absurd rfl ha.2
            · have := (I m le_rfl (by omega) a).1 hl
              have := (I (m + 1) (by omega) (by omega) a).1 hl
              omega
        refine Game.gd_run g0 (Nat.zero_le _) fun τ _ hτ a a' ha ha' haa => ?_
        obtain rfl : a' = d := not_not.1 ha'
        have p1 := (posC τ (by omega) (H' τ (by omega)) a' hdf).1 hde
        have p2 := olow (m + 1 + τ) (by omega) (by omega) a' hde hdf
        have p3 := (I (m + 1 + τ) (by omega) (by omega) a').2 fun hl => ((hL a').1 hl).2.2 rfl
        rcases all a with h | h | h | hl
        · exact (posC τ (by omega) (H' τ (by omega)) a (by rw [h]; exact hef)).2 h
        · subst h
          have := H τ (by omega)
          omega
        · exact absurd h ha
        · have := (I (m + 1 + τ) (by omega) (by omega) a).1 hl
          have hl := (hL a).1 hl
          have := (posC τ (by omega) (H' τ (by omega)) a hl.2.1).1 hl.1
          omega
      · refine fin _ (.inl rfl) ?_
        rw [hC]
        refine Game.gd_congr (Game.gd_kill_top w0 m) fun d _ => ⟨fun hd => ?_, fun hd => ?_⟩
        · rintro rfl; omega
        · by_cases hdf : d = f
          · subst hdf; omega
          · exact ⟨fun h => K ⟨d, hd, hdf, .inl h⟩, fun h => K ⟨d, hd, hdf, .inr h⟩⟩
    · rw [(X_restr _ (fun d => d ≠ c) f).1 hfc]
      exact H (δ + 1) le_rfl
    · rw [Γ.restr_restr]
      exact last _ rfl (H' _ le_rfl) _ fun d _ => and_comm
  · push Not at H
    obtain ⟨t, ht, hft⟩ := H
    obtain ⟨t, -, ht', hft, hf⟩ := firstT (fun t => Γ.x C t f < q + 2) (Nat.zero_le t) hft
    have hf : ∀ τ, τ < t → q + 2 ≤ Γ.x C τ f := fun τ h => not_lt.1 (hf τ (Nat.zero_le τ) h)
    obtain _ | u := t
    · omega
    have fu := hf u (Nat.lt_succ_self u)
    have fu' := Game.x_down C u f
    have pu := fun d hd => posC u (by omega) (fun τ h => hf τ (by omega)) d hd
    have pu' := fun d hd => posC (u + 1) (by omega) hf d hd
    have g := Game.gd_kill_top C1 u
    by_cases huδ : u = δ
    · subst huδ
      left
      show Γ.W (q + 1) _
      rw [← last (u + 1) rfl hf (fun d => Γ.x C u d ≠ q + 1 ∧ Γ.x C (u + 1) d ≠ q + 1) ?_]
      · exact g
      intro d hde
      refine ⟨fun hd => ⟨?_, ?_⟩, fun hd => ?_⟩
      · rintro rfl; omega
      · rintro rfl
        have : Γ.x C (u + 1) d = Γ.x A (m + 1 + u + 1) d := (pu' d (Ne.symm hfc)).1 hde
        omega
      · have := lowL d ((hL d).2 ⟨hde, hd.1, hd.2⟩)
        have := (pu d hd.1).1 hde
        have : Γ.x C (u + 1) d = Γ.x A (m + 1 + u + 1) d := (pu' d hd.1).1 hde
        omega
    · refine finish (m + 1 + (u + 1)) (by omega) (by omega) ?_
      show Γ.W (q + 1) _
      rw [← split (u + 1) (by omega) hf]
      refine Game.gd_congr g fun d _ => ⟨fun hd => ?_, fun hd => ?_⟩
      · rintro rfl; omega
      · by_cases hde : d = e
        · have := (pu d hd).2 hde
          have := (pu' d hd).2 hde
          omega
        · have := (pu d hd).1 hde
          have := (pu' d hd).1 hde
          have := olow (m + 1 + u) (by omega) (by omega) d hde hd
          have := olow (m + 1 + (u + 1)) (by omega) (by omega) d hde hd
          omega

/-- **Three agents enter the part from `q + 1` on**; `T` is the first round in which all three touch
it. -/
theorem enter (w0 : Γ.W q A) (w1 : Γ.W (q + 1) A) (hc₀ : c₀ < q) {a b c : Fin k}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hL : ∀ d, L d ↔ d ≠ a ∧ d ≠ b ∧ d ≠ c) (hsT : s ≤ T)
    (h0 : ∀ a, Γ.x A s a ≤ q)
    (ha : Γ.Tch A (q + 1) T a) (hb : Γ.Tch A (q + 1) T b) (hc : Γ.Tch A (q + 1) T c)
    (hfi : ∀ τ, s ≤ τ → τ < T → ∀ a b c, a ≠ b → a ≠ c → b ≠ c → Γ.Tch A (q + 1) τ a →
      Γ.Tch A (q + 1) τ b → Γ.Tch A (q + 1) τ c → False)
    (iso : ∀ m, s ≤ m → m ≤ T → (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Γ.Tch A q m a ∧ Γ.Tch A q m b ∧
      Γ.Tch A q m c) → ∀ τ, m ≤ τ → τ ≤ T + 1 → ∀ d, (L d → Γ.x A τ d < c₀) ∧
        (¬ L d → c₀ < Γ.x A τ d)) : Entry Γ A q T L := by
  have mono : ∀ {a}, Γ.Tch A (q + 1) T a → Γ.Tch A q T a := by
    intro a h
    unfold Game.Tch at h ⊢
    omega
  have lowL : ∀ d, L d → Γ.x A T d < c₀ ∧ Γ.x A (T + 1) d < c₀ := by
    intro d hd
    have I := iso T hsT le_rfl ⟨a, b, c, hab, hac, hbc, mono ha, mono hb, mono hc⟩
    exact ⟨(I T le_rfl (by omega) d).1 hd, (I (T + 1) (by omega) le_rfl d).1 hd⟩
  have one : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → (∀ d, L d ↔ d ≠ a ∧ d ≠ b ∧ d ≠ c) →
      Γ.Tch A (q + 1) T c → Γ.x A T c ≤ q → q < Γ.x A T a → q < Γ.x A T b → Entry Γ A q T L := by
    intro a b c hab hac hbc hL hc hc3 ha3 hb3
    obtain ⟨m, h1, h2, h3, h4⟩ := lastT (fun τ => ¬ (q + 1 ≤ Γ.x A τ a ∧ q + 1 ≤ Γ.x A τ b))
      (s := s) (t := T) (fun h => by have := h0 a; omega) hsT (fun h => h ⟨ha3, hb3⟩)
    have h4 := fun τ h5 h6 => not_not.1 (h4 τ h5 h6)
    by_cases h5 : Γ.x A m a ≤ q
    · exact enter_one w0 w1 hc₀ hab hac hbc hL hc hc3 h1 h2 h5 h4 hfi iso lowL
    · exact enter_one w0 w1 hc₀ (Ne.symm hab) hbc hac (fun d => by rw [hL]; tauto) hc hc3 h1 h2
        (by omega) (fun τ h6 h7 => (h4 τ h6 h7).symm) hfi iso lowL
  rcases Nat.lt_or_ge q (Γ.x A T a) with ha3 | ha3 <;>
    rcases Nat.lt_or_ge q (Γ.x A T b) with hb3 | hb3 <;>
    rcases Nat.lt_or_ge q (Γ.x A T c) with hc3 | hc3
  · exfalso
    have : T ≠ s := by rintro rfl; have := h0 a; omega
    obtain ⟨u, rfl⟩ : ∃ u, T = u + 1 := ⟨T - 1, by omega⟩
    exact hfi u (by omega) (Nat.lt_succ_self u) a b c hab hac hbc (.inr ha3) (.inr hb3) (.inr hc3)
  · exact one a b c hab hac hbc hL hc hc3 ha3 hb3
  · exact one a c b hac hab (Ne.symm hbc) (fun d => by rw [hL]; tauto) hb hb3 ha3 hc3
  · exact enter_two w0 w1 hc₀ hab hac hL ha hb hc hb3 hc3 lowL
  · exact one b c a hbc (Ne.symm hab) (Ne.symm hac) (fun d => by rw [hL]; tauto) ha ha3 hb3 hc3
  · exact enter_two w0 w1 hc₀ (Ne.symm hab) hbc (fun d => by rw [hL]; tauto) hb ha hc ha3 hc3 lowL
  · exact enter_two w0 w1 hc₀ (Ne.symm hac) (Ne.symm hbc) (fun d => by rw [hL]; tauto) hc ha hb ha3
      hb3 lowL
  · exact enter_two w0 w1 hc₀ hab hac hL ha hb hc hb3 hc3 lowL

end Enter

theorem Few.restr3 {A : Γ.S} {m : ℕ} (h : Few Γ A (m + 3)) {R : Fin k → Prop} {a b c : Fin k}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : Γ.X A a ≠ 0) (hb : Γ.X A b ≠ 0)
    (hc : Γ.X A c ≠ 0) (hR : ¬ R a) (hR' : ¬ R b) (hR'' : ¬ R c) : Few Γ (Γ.restr A R) m := by
  have h1 : Few Γ (Γ.restr A fun d => d ≠ a) (m + 2) := h.restr ha (by simp)
  have h2 := h1.restr2 (R := R) hbc
    (by rwa [(X_restr A (fun d => d ≠ a) b).1 (Ne.symm hab)])
    (by rwa [(X_restr A (fun d => d ≠ a) c).1 (Ne.symm hac)]) hR' hR''
  rw [Γ.restr_restr] at h2
  rwa [Γ.restr_congr A R (fun d => d ≠ a ∧ R d) fun d _ =>
    ⟨fun h => ⟨by rintro rfl; exact hR h, h⟩, fun h => h.2⟩]

include hH

/-- After the entry in round `T` the agents of `L` are apart from the others until round `θ`.  From then
on they visit `q`, and `q + 1` is a possible hole for them as soon as one of them passes `q`. -/
theorem entry_good {q T θ c₀ : ℕ} {L : Fin k → Prop} (E : Entry Γ A q T L) (hq : c₀ < q)
    (hTθ : T + 1 ≤ θ) (hL : ∀ τ, T + 1 ≤ τ → τ ≤ θ → ∀ d, L d ↔ Γ.x A τ d < c₀)
    (few : Few Γ (Γ.restr (Γ.tr A (T + 1)) L) 2) :
    (∃ t a, Γ.x (Γ.restr (Γ.tr A θ) L) t a = q) ∧
      ∀ t a, q + 1 ≤ Γ.x (Γ.restr (Γ.tr A θ) L) t a →
        Γ.W (q + 1) (Γ.tr (Γ.restr (Γ.tr A θ) L) t) := by
  have rx : ∀ τ a, Γ.X (Γ.tr A τ) a = Γ.x A τ a := fun _ _ => rfl
  have sp : ∀ τ, T + 1 ≤ τ → τ < θ → Γ.Sep A τ L := by
    intro τ h1 h2 d d' hd hd' h3
    rw [hL τ h1 h2.le] at hd hd'
    omega
  rcases E with g | ⟨B, f, g0, g1, hf, hB⟩
  · have g : Γ.W (q + 1) _ := Game.gd_run g hTθ sp
    have := (Γ.win_range _ _ g).1
    exact ⟨hH.run _ _ g q (by omega) (by omega), fun t _ _ => Game.win_tr g t⟩
  · have lowB : ∀ d, d ≠ f → Γ.X B d < q := by
      intro d hd
      rw [← (X_restr B (fun a => a ≠ f) d).1 hd, hB]
      rcases X_restr_or (Γ.tr A (T + 1)) L d with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h2, rx]
        have := (hL (T + 1) le_rfl hTθ d).1 h1
        omega
      · omega
    obtain ⟨t1, t2⟩ := trapped hH g0 g1 hf lowB (by rw [hB]; exact few)
    rw [hB] at t1 t2
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hTθ
    have tC : ∀ j, j ≤ d → Γ.tr (Γ.restr (Γ.tr A (T + 1)) L) j = Γ.restr (Γ.tr A (T + 1 + j)) L :=
      fun j hj => Game.tr_restr_from fun τ h1 h2 => sp τ h1 (by omega)
    have tC' : ∀ j, Γ.tr (Γ.restr (Γ.tr A (T + 1)) L) (d + j) = Γ.tr (Γ.restr (Γ.tr A θ) L) j := by
      intro j
      rw [← Game.tr_add, tC d le_rfl, ← hd]
    refine ⟨?_, fun t a h => ?_⟩
    · obtain ⟨t, a, h⟩ := t1
      by_cases htd : t ≤ d
      · exfalso
        unfold Game.x at h
        rw [tC t htd] at h
        rcases X_restr_or (Γ.tr A (T + 1 + t)) L a with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [h2, rx] at h
          have := (hL (T + 1 + t) (by omega) (by omega) a).1 h1
          omega
        · omega
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ t by omega)
        refine ⟨j, a, ?_⟩
        unfold Game.x at h
        rwa [tC'] at h
    · rw [← tC' t]
      refine t2 (d + t) a ?_
      show q + 1 ≤ Γ.X (Γ.tr _ (d + t)) a
      rw [tC']
      exact h

include hH

/-- At most three agents are right of the node 3. -/
theorem four_right (hF : Few Γ A 5) (hW : ∀ p, 2 ≤ p → p ≤ 4974 → Γ.W p A) :
    ∀ τ a b c d, a ≠ b → a ≠ c → b ≠ c → d ≠ a → d ≠ b → d ≠ c → 4 ≤ Γ.x A τ a →
      4 ≤ Γ.x A τ b → 4 ≤ Γ.x A τ c → 4 ≤ Γ.x A τ d → False := by
  have rx : ∀ τ a, Γ.X (Γ.tr A τ) a = Γ.x A τ a := fun _ _ => rfl
  intro τ a b c d h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  obtain ⟨e, f, hef, he, he', hf, hf'⟩ := two_guards hH
    (Game.win_tr (hW 2 le_rfl (by omega)) τ) (Game.win_tr (hW 3 (by omega) (by omega)) τ)
  rw [rx] at he he' hf hf'
  have := (hF.tr τ).not_list (l := [d, a, b, c, e, f])
    (List.nodup_cons.2 ⟨by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
      exact ⟨h4, h5, h6, by rintro rfl; omega, by rintro rfl; omega⟩,
      five_ne h1 h2 h3 hef (by rintro rfl; omega) (by rintro rfl; omega) (by rintro rfl; omega)
        (by rintro rfl; omega) (by rintro rfl; omega) (by rintro rfl; omega)⟩)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, rx]
        exact ⟨by omega, by omega, by omega, by omega, he, hf⟩)
  simp at this

/-- From the moment three agents are right of 2486, nobody comes to the node 1245. -/
theorem no_return (hF : Few Γ A 5) (hW : ∀ p, 2 ≤ p → p ≤ 4974 → Γ.W p A)
    {s t' θ : ℕ} (hs : ∀ a, Γ.x A s a < 2487)
    (hold : ∀ τ, s < τ → τ ≤ t' → ∃ a, 2487 ≤ Γ.x A τ a) (hθ : θ ≤ t') :
    ∀ T, s ≤ T → T ≤ θ → (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ 2487 ≤ Γ.x A T a ∧
      2487 ≤ Γ.x A T b ∧ 2487 ≤ Γ.x A T c) → ∀ τ, T ≤ τ → τ ≤ θ → ∀ d, Γ.x A τ d ≠ 1245 := by
  have rx : ∀ τ a, Γ.X (Γ.tr A τ) a = Γ.x A τ a := fun _ _ => rfl
  have i4 := imp_four hH
  have i3 : Imp Γ 3 309 := (imp_three hH).mono (by omega)
  have four := four_right hH hF hW
  rintro T h1 h2 ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩ τ h3 h4 d hd
  have hsT : s < T := by
    by_contra h
    obtain rfl : T = s := by omega
    have := hs a
    omega
  refine no_visit (A := Γ.tr A T) (T := θ - T) (u := 4) (v := 2486) (w := 1245) (N := 309)
    (m := 3) (by omega) (by omega) i4 i3 (hF.tr T)
    (fun p h h' => Game.win_tr (hW p (by omega) (by omega)) T)
    (fun τ hτ a b c h1 h2 h3 h4 h5 h6 h7 h8 h9 => ?_) (fun e => ?_) (by omega) (by omega)
    (τ - T) (by omega) d ?_
  · unfold Game.x at h4 h5 h6 h7 h8 h9
    rw [Game.tr_add, rx] at h4 h5 h6 h7 h8 h9
    obtain ⟨e, he⟩ := hold (T + τ) (by omega) (by omega)
    exact four (T + τ) a b c e h1 h2 h3 (by rintro rfl; omega) (by rintro rfl; omega)
      (by rintro rfl; omega) h4 h6 h8 (by omega)
  · rw [rx]
    by_cases hea : e = a
    · subst hea; omega
    by_cases heb : e = b
    · subst heb; omega
    by_cases hec : e = c
    · subst hec; omega
    by_contra h5
    exact four T a b c e hab hac hbc hea heb hec (by omega) (by omega) (by omega) (by omega)
  · unfold Game.x
    rw [Game.tr_add, Nat.add_sub_cancel' h3]
    exact hd

/-- So nobody changes sides. -/
theorem same_side (hF : Few Γ A 5) (hW : ∀ p, 2 ≤ p → p ≤ 4974 → Γ.W p A)
    {s t' θ : ℕ} (hs : ∀ a, Γ.x A s a < 2487)
    (hold : ∀ τ, s < τ → τ ≤ t' → ∃ a, 2487 ≤ Γ.x A τ a) (hθ : θ ≤ t') :
    ∀ T, s ≤ T → T ≤ θ → (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ 2487 ≤ Γ.x A T a ∧
      2487 ≤ Γ.x A T b ∧ 2487 ≤ Γ.x A T c) → ∀ τ, T ≤ τ → τ ≤ θ → ∀ d,
        (Γ.x A τ d < 1245 ↔ Γ.x A θ d < 1245) := by
  have noc := no_return hH hF hW hs hold hθ
  intro T h1 h2 h3 τ h4 h5 d
  have n := fun τ h h' => noc T h1 h2 h3 τ h h' d
  have key : ∀ j, τ + j ≤ θ → (Γ.x A τ d < 1245 ↔ Γ.x A (τ + j) d < 1245) := by
    intro j
    induction j with
    | zero => exact fun _ => Iff.rfl
    | succ j ih =>
      intro h
      rw [ih (by omega)]
      have := n (τ + j) (by omega) (by omega)
      have := n (τ + (j + 1)) (by omega) h
      have := Game.x_up A (τ + j) d
      have := Game.x_down A (τ + j) d
      rw [← Nat.add_assoc] at *
      omega
  have := key (θ - τ) (by omega)
  rwa [Nat.add_sub_cancel' h5] at this

/-- After a round in which three agents touch the part from `q` on, both sides stay apart. -/
theorem sides (hF : Few Γ A 5) (hW : ∀ p, 2 ≤ p → p ≤ 4974 → Γ.W p A)
    {s t' θ : ℕ} (hs : ∀ a, Γ.x A s a < 2487)
    (hold : ∀ τ, s < τ → τ ≤ t' → ∃ a, 2487 ≤ Γ.x A τ a) (hθ : θ ≤ t') :
    ∀ q, 2488 ≤ q → ∀ T, T + 1 ≤ θ → ∀ m, s ≤ m → m ≤ T →
      (∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Γ.Tch A q m a ∧ Γ.Tch A q m b ∧ Γ.Tch A q m c) →
        ∀ τ, m ≤ τ → τ ≤ T + 1 → ∀ d, (Γ.x A θ d < 1245 → Γ.x A τ d < 1245) ∧
          (¬ Γ.x A θ d < 1245 → 1245 < Γ.x A τ d) := by
  rintro q hq T hT m h1 h2 ⟨a, b, c, h3, h4, h5, h6, h7, h8⟩ τ h9 h10 d
  have up : ∀ a, Γ.Tch A q m a → 2487 ≤ Γ.x A m a := by
    intro a h
    unfold Game.Tch at h
    have := Game.x_up A m a
    omega
  have h3' : ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ 2487 ≤ Γ.x A m a ∧ 2487 ≤ Γ.x A m b ∧
      2487 ≤ Γ.x A m c := ⟨a, b, c, h3, h4, h5, up a h6, up b h7, up c h8⟩
  have e1 := same_side hH hF hW hs hold hθ m h1 (by omega) h3' τ h9 (by omega) d
  have e2 := no_return hH hF hW hs hold hθ m h1 (by omega) h3' τ h9 (by omega) d
  exact ⟨e1.2, fun h => by have := mt e1.1 h; omega⟩

/-- What each pair `q`, `q + 1` of possible holes gives for the two agents near the home. -/
theorem pair_good (hF : Few Γ A 5) (hW : ∀ p, 2 ≤ p → p ≤ 4974 → Γ.W p A)
    {s t' θ : ℕ} (hs : ∀ a, Γ.x A s a < 2487)
    (hold : ∀ τ, s < τ → τ ≤ t' → ∃ a, 2487 ≤ Γ.x A τ a) (hθ : θ ≤ t') (hsθ : s < θ)
    (trio : ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ 2492 ≤ Γ.x A θ a ∧ 2492 ≤ Γ.x A θ b ∧
      2492 ≤ Γ.x A θ c) :
    ∀ q, 2488 ≤ q → q ≤ 2491 →
      (∃ t a, Γ.x (Γ.restr (Γ.tr A θ) fun d => Γ.x A θ d < 1245) t a = q) ∧
      ∀ t a, q + 1 ≤ Γ.x (Γ.restr (Γ.tr A θ) fun d => Γ.x A θ d < 1245) t a →
        Γ.W (q + 1) (Γ.tr (Γ.restr (Γ.tr A θ) fun d => Γ.x A θ d < 1245) t) := by
  obtain ⟨a₀, b₀, d₀, hab₀, had₀, hbd₀, ha₀, hb₀, hd₀⟩ := trio
  have four := four_right hH hF hW
  have side := same_side hH hF hW hs hold hθ
  intro q hq hq'
  have w0 := hW q (by omega) (by omega)
  have w1 := hW (q + 1) (by omega) (by omega)
  obtain ⟨T, hsT, hTθ, ⟨a, b, c, hab, hac, hbc, ha, hb, hc⟩, hfi⟩ := firstT
    (fun τ => ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ Γ.Tch A (q + 1) τ a ∧ Γ.Tch A (q + 1) τ b ∧
      Γ.Tch A (q + 1) τ c) (s := s) (t := θ - 1) (by omega)
    ⟨a₀, b₀, d₀, hab₀, had₀, hbd₀, by
      unfold Game.Tch
      rw [Nat.sub_add_cancel (by omega)]
      omega⟩
  have up : ∀ {j τ a}, Γ.Tch A (j + 1) τ a → j ≤ Γ.x A τ a := by
    intro j τ a h
    unfold Game.Tch at h
    have := Game.x_up A τ a
    omega
  have ha' := up ha
  have hb' := up hb
  have hc' := up hc
  have sT := side T hsT (by omega) ⟨a, b, c, hab, hac, hbc, by omega, by omega, by omega⟩
  have hL : ∀ d, Γ.x A θ d < 1245 ↔ d ≠ a ∧ d ≠ b ∧ d ≠ c := by
    intro d
    rw [← sT T le_rfl (by omega) d]
    refine ⟨fun h => ⟨?_, ?_, ?_⟩, fun h => ?_⟩
    · rintro rfl; omega
    · rintro rfl; omega
    · rintro rfl; omega
    · by_contra h'
      exact four T a b c d hab hac hbc h.1 h.2.1 h.2.2 (by omega) (by omega) (by omega) (by omega)
  have E : Entry Γ A q T fun d => Γ.x A θ d < 1245 := by
    refine enter (s := s) (c₀ := 1245) w0 w1 (by omega) hab hac hbc hL hsT
      (fun a => by have := hs a; omega) ha hb hc
      (fun τ h1 h2 a b c h3 h4 h5 h6 h7 h8 => hfi τ h1 h2 ⟨a, b, c, h3, h4, h5, h6, h7, h8⟩) 
      (sides hH hF hW hs hold hθ q hq T (by omega))
  have al : ∀ d, q ≤ Γ.x A T d → Γ.X (Γ.tr A (T + 1)) d ≠ 0 := by
    intro d hd h
    have := (Game.x_dead' A d T (T + 1)).1 h
    omega
  exact entry_good hH E (c₀ := 1245) (by omega) (by omega)
    (fun τ h1 h2 d => (sT τ (by omega) h2 d).symm)
    ((hF.tr (T + 1)).restr3 hab hac hbc (al a ha') (al b hb') (al c hc')
      (fun h => ((hL a).1 h).1 rfl) (fun h => ((hL b).1 h).2.1 rfl) fun h => ((hL c).1 h).2.2 rfl)

/-- **Five agents at the end of a path with 4973 possible holes lose.** -/
theorem no_home (hF : Few Γ A 5) (h0 : ∀ a, Γ.X A a ≤ 1)
    (hW : ∀ p, 2 ≤ p → p ≤ 4974 → Γ.W p A) : False := by
  have i4 := imp_four hH
  have i3 : Imp Γ 3 309 := (imp_three hH).mono (by omega)
  have rx : ∀ τ a, Γ.X (Γ.tr A τ) a = Γ.x A τ a := fun _ _ => rfl
  -- the first visit to the node 3733, and the last time at which all agents are left of 2487
  obtain ⟨t', b, hb⟩ := hH.run _ _ (hW 4974 (by omega) le_rfl) 3733 (by omega) (by omega)
  obtain ⟨s, -, hst, hs, hs'⟩ := lastT (fun τ => ∀ a, Γ.x A τ a < 2487) (s := 0) (t := t')
    (fun a => by have := h0 a; have e : Γ.x A 0 a = Γ.X A a := rfl; omega) (Nat.zero_le _)
    (fun h => by have := h b; omega)
  have hold : ∀ τ, s < τ → τ ≤ t' → ∃ a, 2487 ≤ Γ.x A τ a := by
    intro τ h1 h2
    have := hs' τ h1 h2
    push Not at this
    exact this
  -- three agents are together in the part from 2492 on
  have trio : ∃ θ, s < θ ∧ θ ≤ t' ∧ ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ 2492 ≤ Γ.x A θ a ∧
      2492 ≤ Γ.x A θ b ∧ 2492 ≤ Γ.x A θ c := by
    by_contra hno
    refine no_visit (A := Γ.tr A s) (T := t' - s) (u := 2492) (v := 4974) (w := 3733) (N := 309)
      (m := 3) (by omega) (by omega) i4 i3 (hF.tr s)
      (fun p h h' => Game.win_tr (hW p (by omega) h') s) (fun τ hτ a b c h1 h2 h3 h4 _ h6 _ h8 _ => ?_)
      (fun a => .inl (by have := hs a; rw [rx]; omega)) (by omega) (by omega) (t' - s) le_rfl b ?_
    · unfold Game.x at h4 h6 h8
      rw [Game.tr_add, rx] at h4 h6 h8
      refine hno ⟨s + τ, ?_, by omega, a, b, c, h1, h2, h3, h4, h6, h8⟩
      by_contra h9
      obtain rfl : τ = 0 := by omega
      have := hs a
      rw [Nat.add_zero] at h4
      omega
    · unfold Game.x
      rw [Game.tr_add, Nat.add_sub_cancel' hst.le]
      exact hb
  obtain ⟨θ, hsθ, hθ, a₀, b₀, d₀, hab₀, had₀, hbd₀, ha₀, hb₀, hd₀⟩ := trio
  have good := pair_good hH hF hW hs hold hθ hsθ ⟨a₀, b₀, d₀, hab₀, had₀, hbd₀, ha₀, hb₀, hd₀⟩
  -- the two agents near the home cannot explore alone
  obtain ⟨t, a, ha⟩ := (good 2491 (by omega) le_rfl).1
  obtain ⟨e, f, hef, he, he', hf, hf'⟩ := two_guards hH
    ((good 2488 le_rfl (by omega)).2 t a (by omega))
    ((good 2489 (by omega) (by omega)).2 t a (by omega))
  have hθ3 : ∀ d, 2492 ≤ Γ.x A θ d → Γ.X (Γ.tr A θ) d ≠ 0 := by
    intro d h
    rw [rx]
    omega
  have few : Few Γ (Γ.restr (Γ.tr A θ) fun d => Γ.x A θ d < 1245) 2 :=
    (hF.tr θ).restr3 hab₀ had₀ hbd₀ (hθ3 _ ha₀) (hθ3 _ hb₀) (hθ3 _ hd₀) (by omega) (by omega)
      (by omega)
  have ha' : Γ.X (Γ.tr (Γ.restr (Γ.tr A θ) fun d => Γ.x A θ d < 1245) t) a = 2491 := ha
  have := (few.tr t).not_list (l := [a, e, f])
    (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨by rintro rfl; omega, by rintro rfl; omega⟩, hef⟩)
    (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
        exact ⟨by omega, he, hf⟩)
  simp at this

end HomeGame

/-! ## Part 3: the engine plays the game -/

section Bridge
variable {k n D : ℕ} {G : PortGraph (Fin n) D} {P : Proto}

/-- The protocol explores the part between the node `0` and the hole `b` from `A`, against every
activation schedule. -/
def WH (G : PortGraph (Fin n) D) (P : Proto) (b : ℕ)
    (A : Fin k → Option (Fin n × Option ℕ × ℕ)) : Prop :=
  ∃ g : Fin n, g.val + 1 = b ∧ g.val ≠ 0 ∧ ∀ act : ℕ → Bool, ∀ v : Fin n, v.val < g.val →
    ∀ T, ∃ t, T ≤ t ∧ ∃ i, XS (runS G P b act A t) i = v.val + 1

theorem WH_round {b : ℕ} {A : Fin k → Option (Fin n × Option ℕ × ℕ)} (h : WH G P b A) (c : Bool) :
    WH G P b (if c = true then killS G P b A else stepS G P A) := by
  obtain ⟨g, h1, h2, h3⟩ := h
  refine ⟨g, h1, h2, fun act v hv T => ?_⟩
  obtain ⟨t, ht, i, hi⟩ := h3 (fun t => Nat.casesOn t c act) v hv (T + 1)
  obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
  rw [runS_shift] at hi
  exact ⟨t, by omega, i, hi⟩

theorem runS_always (b : ℕ) (A : Fin k → Option (Fin n × Option ℕ × ℕ)) :
    ∀ t, runS G P b (fun _ => true) A t = (killS G P b)^[t] A
  | 0 => rfl
  | t + 1 => by
    rw [runS, runS_always b A t, Function.iterate_succ_apply']
    simp

/-- All nodes left of the hole are visited, with a hole that is never or always active. -/
theorem WH_visits {b : ℕ} {A : Fin k → Option (Fin n × Option ℕ × ℕ)} (h : WH G P b A) (c : Bool)
    {v : ℕ} (h1 : 1 ≤ v) (h2 : v < b) : ∃ t a, XS (runS G P b (fun _ => c) A t) a = v := by
  obtain ⟨g, h3, -, h4⟩ := h
  have := g.isLt
  obtain ⟨t, -, i, hi⟩ := h4 (fun _ => c) ⟨v - 1, by omega⟩ (by show v - 1 < g.val; omega) 0
  exact ⟨t, i, by rw [hi]; show v - 1 + 1 = v; omega⟩

theorem WH_run {b : ℕ} {A : Fin k → Option (Fin n × Option ℕ × ℕ)} (h : WH G P b A) {v : ℕ}
    (h1 : 1 ≤ v) (h2 : v < b) : ∃ t a, XS ((stepS G P)^[t] A) a = v := by
  obtain ⟨t, a, ha⟩ := WH_visits h false h1 h2
  rw [runS_idle] at ha
  exact ⟨t, a, ha⟩

theorem WH_act {b : ℕ} {A : Fin k → Option (Fin n × Option ℕ × ℕ)} (h : WH G P b A) {v : ℕ}
    (h1 : 1 ≤ v) (h2 : v < b) : ∃ t a, XS ((killS G P b)^[t] A) a = v := by
  obtain ⟨t, a, ha⟩ := WH_visits h true h1 h2
  rw [runS_always] at ha
  exact ⟨t, a, ha⟩

/-- **The game of a protocol on a path**, with the target `home`. -/
noncomputable def homeGame (k : ℕ) (hG : PathLike G) (P : Proto) : Game k n :=
  gameOf k hG P (WH G P)
    (fun b A h => by simpa using WH_round h false)
    (fun b A h => by
      have := WH_round h true
      simp only [ite_true] at this
      exact this)
    (fun b A h => by
      obtain ⟨g, h1, h2, -⟩ := h
      have := g.isLt
      omega)
    fun _ _ h => .inl fun _ h1 h2 => WH_run h h1 h2

theorem homeGame_home (hG : PathLike G) : HomeGame.Home (homeGame k hG P) where
  run _ _ h _ h1 h2 := WH_run h h1 h2
  act _ _ h _ h1 h2 := WH_act h h1 h2

/-- A protocol that explores the part with the home when the hole is `g` wins the game with the hole
`g`. -/
theorem win_of_solves (hG : PathLike G) {g h : Fin n} (hh : h.val = 0) (hg : g.val ≠ 0)
    (c0 : Config n k) (hc : ∀ i, c0.carry i = 0)
    (S : ∀ ha, GoalMet (some .home) G g h (VisitedIO ((envS k G P g ha).run c0) ∅)) :
    WH G P (g.val + 1) (absS c0) := by
  refine ⟨g, rfl, hg, fun act v hv T => ?_⟩
  obtain ⟨t, ht, i, -, hal, hpos⟩ := S ⟨act, fun _ => false⟩ v
    (reach_side hG (.inl ⟨by omega, hv⟩)) T
  refine ⟨t, ht, i, ?_⟩
  rw [← (abs_run g ⟨act, fun _ => false⟩ c0 hc t).1]
  rw [XS_some (l := (v, _, _)) (by unfold absS; rw [hal, hpos]; rfl)]

end Bridge

/-! ## Part 4: the row -/

open MobilityMatters.Survey.Dispersion.PathInstance (pathPG)

/-- **Five agents fail on every path with at least 4974 nodes** ([Bhattacharya2025Perpetual] Thm 32
p. 28, there for at least 145 nodes): for every size `m + 2 ≥ 4974` and every protocol, at most five
agents that start at the home, an end of the path, fail for some position of the hole.  The size is
fixed before the protocol. -/
theorem five_agents_fail (m k : ℕ) (hm : 4974 ≤ m + 2) (hk : k ≤ 5) (P : Proto) :
    ∃ g, ∃ hg : g ≠ 0, ¬ SolvesW axes_tree_home P (pathInst m k g hg) := by
  by_contra hcon
  push Not at hcon
  let c0 : Config (m + 2) k := initConfig .none .none P 0 fun _ => 0
  refine HomeGame.no_home (Γ := homeGame k (path_pathLike m) P) (A := absS c0)
    (homeGame_home (path_pathLike m)) ?_ (fun a => ?_) fun j h1 h2 => ?_
  · refine le_trans (Finset.card_le_univ _) ?_
    rw [Fintype.card_fin]
    exact hk
  · show XS (absS c0) a ≤ 1
    rw [XS_some (l := (0, none, P.init a.val)) rfl]
    exact le_rfl
  · obtain ⟨g, hgj⟩ : ∃ g : Fin (m + 2), g.val + 1 = j := ⟨⟨j - 1, by omega⟩, by
      show j - 1 + 1 = j
      omega⟩
    have hg0 : g.val ≠ 0 := by omega
    have hg : g ≠ 0 := fun h => hg0 (by rw [h]; rfl)
    subst hgj
    refine win_of_solves (path_pathLike m) (h := 0) rfl hg0 c0 (fun _ => rfl) fun ha => ?_
    exact hcon g hg ha ∅ advIdle (by simp)

/-- **The survey's row** ([Bhattacharya2025Perpetual] Thm 7 p. 6, Thm 32 p. 28): five agents do not
solve perpetual exploration of the part with the home on all trees with at least 145 nodes. -/
theorem tree_home_lb :
    Claims.gray_hole_exploration.obligation_lb_Bhattacharya2025Perpetual_tree_home_0_at_model := by
  rintro ⟨alg, ha, -, -, -, ⟨w, -, -⟩, hall⟩
  have hk : (alg : GHAlgo).k ≤ 5 := ha w
  obtain ⟨g, hg, hno⟩ := five_agents_fail 4972 (alg : GHAlgo).k (by omega) hk (alg : GHAlgo).P
  have hfit : Fits axes_tree_home (pathInst 4972 (alg : GHAlgo).k g hg) :=
    ⟨path_tree 4972, fun _ => rfl, fun _ _ => rfl⟩
  refine hno (solves_iff.1 (hall ⟨_, hfit⟩ (admits_iff.2 ⟨rfl, ?_, ?_⟩) (show 145 ≤ 4972 + 2 by omega)))
  · intro h
    exact absurd h (by decide)
  · intro h
    exact absurd h (by decide)

end MobilityMatters.Survey.GrayHoleExploration.Rows.TreeHomeLower

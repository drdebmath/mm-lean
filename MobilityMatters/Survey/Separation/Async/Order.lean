module

public import MobilityMatters.Survey.Separation.Async.Program

@[expose] public section

/-!
# `separation/async`, P2: one destination per case; the x-order and collision-freedom are FALSE

Hub task 6871.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored
Robots", Sections II to IV, pp. 184-189.  The program is `program` of `Async/Program.lean` (task 6852),
"SEPARATELINES with corrections".  **P2 is refuted for the program of #6852, not for the printed
algorithm, and Theorem 2 is not refuted** (p. 189).  All results here are about that program.
By the coordinator's ruling of 24 Dec 2026 the program will be revised; P2 for the revised program is
a separate task.

| source | Lean name | status |
|---|---|---|
| the grid rules (pp. 187-188) give at most one destination | `gridStep_unique` | PROVED |
| a leader on a grid has a destination in every case | `leaderStep_exists` | PROVED |
| the rules give exactly one destination, or the robot is a follower on a grid to which no rule applies, and then none | `step_existsUnique_or_waits` | PROVED |
| `worldDest` is the destination of the rules; it stays by default only for such a follower | `worldDest_spec` | PROVED |
| these results apply to all configurations of distinct positions of the model's worlds (p. 184) | `scene_of_world` | PROVED |
| P2, the x-order is kept (task 6852) | `P2_order` | REFUTED: `not_P2_order` |
| P2, no collision (task 6852; ours, not in Theorem 2) | `P2_collision` | REFUTED: `not_P2_collision` |
| two robots meet, a robot passes its neighbour | `exists_meeting`, `exists_passing` | PROVED |
| the invariant that lists all pending targets | none | NOT STATED (it was to imply P2, which is false) |
| P3 to P7, Theorem 2 for this program | none | NOT STATED here |

## One destination per case

`step_existsUnique_or_waits` holds for every number of robots and of colours, for distinct positions
with every colour on at least two robots.  Cases of the table in `Async/Program.lean`: `Spread`, `Rise`,
`Four`, `Line` and every leader rule give exactly one destination.  A follower on a grid has at most one,
also when several colours could be its own (`last_unique`); it has none (`Waits`) if its leader does not
signal to it and no colour gives a final reading without an active signal.

## The counterexample

Six robots, colours `1 0 0 0 0 1`, minimum move `δ = 1/1000`, compass frames (`cexWorld`).  Robots `0`
and `5` are the leaders.  The start is a grid of spacing `1`; the leaders are outside their bases.

1. (`reach_row`)  Both leaders look and return to their bases (`Service`).  Robot `0` arrives.  Now all
   robots are on one row, not equidistant, since robot `5` is still on its way.  Robot `3` looks and
   gets, by `Line` (p. 187), a target `9/50` to its right.  It is slow from now on.  Robot `5` arrives:
   the row is a grid of spacing `1`.
2. (`Reach.cycle`)  On the row of spacing `a`: both leaders look and start a signal (p. 188); the
   adversary stops them on the way, inside their bases (non-rigid moves, p. 185).  Robot `3` is seen
   after a step of `a/250`, so there is no grid.  The leaders look and go up to the row (`Rise`),
   still inside their bases.  Robots `1`, `2`, `4` look and go to the equidistant places (`Line`).  The
   stops are such that robot `3` is on its new place too.  The row is a grid of spacing `19/20 a`.
3. After 46 cycles the spacing is less than the way that robot `3` still has to go.  It meets robot
   `4` and passes it.

So an old target of `Line` can stay pending while the grid is built again with a smaller spacing.  Two
facts of the rules make this possible: robots look with `Line` while a leader still moves on the row,
and `Rise` leaves the leaders inside their bases.  The runs of task 6852 did not find it: it needs one
robot that is slow over many cycles, and exact stops.
-/

namespace MobilityMatters.Survey.Separation.Async

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

variable {m : ℕ}

/-! ## One destination per case: the grid rules -/

/-- The abscissa `v` belongs to column `i`: exactly, or less than `1/3` from it for a leader. -/
def Col (n i : ℕ) (v : ℝ) : Prop :=
  Sel (Base n (i - half n)) (Near v (i - half n)) (v = i - half n)

theorem Col.near {n i : ℕ} {v : ℝ} (h : Col n i v) : |v - (i - half n)| < 1 / 3 := by
  rcases h with ⟨-, h⟩ | ⟨-, h⟩
  · exact h
  · rw [h]; norm_num

theorem Col.index {n i j : ℕ} {v : ℝ} (h : Col n i v) (h' : |v - (j - half n)| < 1 / 3) :
    i = j := by
  have h1 := abs_lt.1 h.near
  have h2 := abs_lt.1 h'
  have a : (i : ℝ) < j + 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
  have b : (j : ℝ) < i + 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
  have a' : i < j + 1 := by exact_mod_cast a
  have b' : j < i + 1 := by exact_mod_cast b
  omega

theorem base_index {n : ℕ} (hn : 0 < n) {b : ℝ} (hb : Base n b) :
    ∃ j < n, b = (j : ℝ) - half n := by
  unfold Base at hb
  split_ifs at hb with ho
  · obtain ⟨k, rfl⟩ := ho
    refine ⟨k, by omega, ?_⟩
    rw [hb]; unfold half; push_cast; ring
  · rcases hb with rfl | rfl
    · refine ⟨n - 1, by omega, ?_⟩
      rw [Nat.cast_sub (by omega)]; unfold half; push_cast; ring
    · exact ⟨0, hn, by push_cast; ring⟩

theorem Col.foll {n i : ℕ} {v : ℝ} (h : Col n i v) (hf : Foll n v) :
    v = i - half n ∧ ¬ Base n (i - half n) := by
  rcases h with ⟨hb, h⟩ | ⟨hb, h⟩
  · exact absurd h (hf _ hb)
  · exact ⟨h, hb⟩

theorem foll_of_col {n i : ℕ} (hn : 0 < n) (hb : ¬ Base n (i - half n)) {v : ℝ} (h : Col n i v) :
    Foll n v := by
  intro b hb' hnear
  obtain ⟨j, -, rfl⟩ := base_index hn hb'
  exact hb (h.index hnear ▸ hb')

/-- What the rules need to know of the other robots `Q` of a grid, seen by the robot at `u`. -/
structure GridFacts (n : ℕ) (K : Finset (Fin m)) (Q : GridView m) (u : ℝ) : Prop where
  n5 : 5 ≤ n
  col : ∀ q ∈ Q, ∃ i < n, Col n i q.1.1
  colu : ∃ i < n, Col n i u
  inj : ∀ q ∈ Q, ∀ q' ∈ Q, ∀ i, Col n i q.1.1 → Col n i q'.1.1 → q = q'
  full : ∀ i < n, Col n i u ∨ ∃ q ∈ Q, Col n i q.1.1

theorem base_unique {n : ℕ} (hn : 0 < n) {b b' u : ℝ} (hb : Base n b) (hb' : Base n b')
    (h : Near u b) (h' : Near u b') : b = b' := by
  obtain ⟨j, -, rfl⟩ := base_index hn hb
  obtain ⟨j', -, rfl⟩ := base_index hn hb'
  unfold Near at h h'
  have h1 := abs_lt.1 h
  have h2 := abs_lt.1 h'
  have a : (j : ℝ) < j' + 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
  have b : (j' : ℝ) < j + 1 := by linarith [h1.1, h1.2, h2.1, h2.2]
  have a' : j < j' + 1 := by exact_mod_cast a
  have b' : j' < j + 1 := by exact_mod_cast b
  rw [show j = j' by omega]

namespace GridFacts

variable {n : ℕ} {K : Finset (Fin m)} {Q : GridView m} {u : ℝ}

theorem pos (h : GridFacts n K Q u) : 0 < n := by have := h.n5; omega

/-- Two robots near one base are one robot. -/
theorem near_unique (h : GridFacts n K Q u) {b : ℝ} (hb : Base n b) {q q' : (ℝ × ℝ) × Fin m}
    (hq : q ∈ Q) (hq' : q' ∈ Q) (h1 : Near q.1.1 b) (h2 : Near q'.1.1 b) : q = q' := by
  obtain ⟨j, -, rfl⟩ := base_index h.pos hb
  exact h.inj q hq q' hq' j (.inl ⟨hb, h1⟩) (.inl ⟨hb, h2⟩)

/-- Two robots with one abscissa are one robot. -/
theorem abs_unique (h : GridFacts n K Q u) {q q' : (ℝ × ℝ) × Fin m}
    (hq : q ∈ Q) (hq' : q' ∈ Q) (e : q.1.1 = q'.1.1) : q = q' := by
  obtain ⟨i, -, hi⟩ := h.col q hq
  exact h.inj q hq q' hq' i hi (e ▸ hi)

/-- A leader serves at least one follower. -/
theorem served (h : GridFacts n K Q u) {b : ℝ} (hb : Base n b) (hu : Near u b) :
    ∃ q ∈ Q, Foll n q.1.1 ∧ Own b q.1.1 := by
  have hn := h.n5
  have hnr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have key : ∀ i < n, ¬ Base n (i - half n) → Own b (i - half n) →
      ∃ q ∈ Q, Foll n q.1.1 ∧ Own b q.1.1 := by
    intro i hi hbi ho
    rcases h.full i hi with hc | ⟨q, hq, hc⟩
    · exact absurd hu (foll_of_col h.pos hbi hc b hb)
    · have hf := foll_of_col h.pos hbi hc
      exact ⟨q, hq, hf, by rw [(hc.foll hf).1]; exact ho⟩
  have hb0 := hb
  unfold Base at hb0
  by_cases ho : Odd n
  · rw [ite_eq_left ho] at hb0
    refine key 0 h.pos ?_ ?_
    · unfold Base; rw [ite_eq_left ho]; unfold half; push_cast; intro e; linarith
    · unfold Own; rw [hb0]; simp
  · rw [ite_eq_right ho] at hb0
    have hnb : ∀ i : ℕ, 0 < i → i + 1 < n → ¬ Base n ((i : ℝ) - half n) := by
      intro i h0 h1 hbi
      unfold Base at hbi
      rw [ite_eq_right ho] at hbi
      have h0' : (1 : ℝ) ≤ i := by exact_mod_cast h0
      have h1' : (i : ℝ) + 2 ≤ n := by exact_mod_cast h1
      unfold half at hbi
      rcases hbi with e | e <;> linarith
    rcases hb0 with rfl | rfl
    · refine key (n - 2) (by omega) (hnb _ (by omega) (by omega)) ?_
      rw [Nat.cast_sub (by omega)]
      unfold Own half; push_cast
      exact mul_nonneg (by linarith) (by linarith)
    · refine key 1 (by omega) (hnb _ (by omega) (by omega)) ?_
      unfold Own half; push_cast
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

/-- A follower sees another follower. -/
theorem other_follower (h : GridFacts n K Q u) : ∃ q ∈ Q, Foll n q.1.1 := by
  have hn := h.n5
  have hnr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨i, hi, hc⟩ := h.colu
  have key : ∀ j < n, j ≠ i → ¬ Base n (j - half n) → ∃ q ∈ Q, Foll n q.1.1 := by
    intro j hj hji hb
    rcases h.full j hj with hc' | ⟨q, hq, hc'⟩
    · exact absurd (hc'.index hc.near) hji
    · exact ⟨q, hq, foll_of_col h.pos hb hc'⟩
  by_cases ho : Odd n
  · have hb : ∀ j : ℕ, j < 2 → ¬ Base n ((j : ℝ) - half n) := by
      intro j hj; unfold Base; rw [ite_eq_left ho]; unfold half
      have : (j : ℝ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hj
      intro e; linarith
    by_cases h0 : i = 0
    · exact key 1 (by omega) (by omega) (hb 1 (by norm_num))
    · exact key 0 (by omega) (by omega) (hb 0 (by norm_num))
  · have hb : ∀ j : ℕ, 0 < j → j < 3 → ¬ Base n ((j : ℝ) - half n) := by
      intro j h0 hj hbj
      unfold Base at hbj
      rw [ite_eq_right ho] at hbj
      have h1 : (1 : ℝ) ≤ j := by exact_mod_cast h0
      have h2 : (j : ℝ) ≤ 2 := by exact_mod_cast Nat.lt_succ_iff.1 hj
      unfold half at hbj
      rcases hbj with e | e <;> linarith
    by_cases h0 : i = 1
    · exact key 2 (by omega) (by omega) (hb 2 (by norm_num) (by norm_num))
    · exact key 1 (by omega) (by omega) (hb 1 (by norm_num) (by norm_num))

end GridFacts

theorem rk_inj {K : Finset (Fin m)} {c c' : Fin m} (hc : c ∈ K) (hc' : c' ∈ K)
    (h : rk K c = rk K c') : c = c' := by
  have key : ∀ {a b : Fin m}, b ∈ K → a < b → rk K a < rk K b := by
    intro a b hb hab
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨b, ?_, ?_⟩)
    · intro z hz
      rw [Finset.mem_filter] at hz ⊢
      exact ⟨hz.1, hz.2.trans hab.le⟩
    · exact Finset.mem_filter.2 ⟨hb, le_rfl⟩
    · rw [Finset.mem_filter]; exact fun e => absurd e.2 (not_le.2 hab)
  rcases lt_trichotomy c c' with hl | hl | hl
  · exact absurd h (key hc' hl).ne
  · exact hl
  · exact absurd h (key hc hl).ne'

/-- The reading of the final phase is unique. -/
theorem final_unique {n : ℕ} {K : Finset (Fin m)} {Q : GridView m} {Ξ Ξ' : ℝ}
    (h : Final n K Q Ξ) (h' : Final n K Q Ξ') : Ξ = Ξ' := by
  obtain ⟨p, l, x⟩ := h
  obtain ⟨p', l', x'⟩ := h'
  have hl : Legit n K Q Ξ ↔ Legit n K Q Ξ' := by
    constructor
    · intro g; rcases l' with l' | l'
      · exact l'
      · exact absurd g (l' Ξ p)
    · intro g; rcases l with l | l
      · exact l
      · exact absurd g (l Ξ' p')
  exact le_antisymm (x' Ξ p hl.2) (x Ξ' p' hl.1)

/-- The signal angles that a leader uses are in the first quadrant. -/
theorem ang_bounds {n κ k i : ℕ} (hn : 0 < n) {b : ℝ} (hb : Base n b) (hi : i < n)
    (hnb : ¬ Base n (i - half n)) (ho : Own b (i - half n)) (h1 : 1 ≤ k) (h2 : k ≤ κ) :
    0 ≤ ang n κ b (i - half n) k ∧ ang n κ b (i - half n) k ≤ Real.pi := by
  have hp := Real.pi_pos
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hκ : (0 : ℝ) < κ := by exact_mod_cast (h1.trans h2)
  have h1' : (1 : ℝ) ≤ k := by exact_mod_cast h1
  have h2' : (k : ℝ) ≤ κ := by exact_mod_cast h2
  have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  obtain ⟨j, hj, rfl⟩ := base_index hn hb
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hne : i ≠ j := by rintro rfl; exact hnb hb
  have e : ((i : ℝ) - half n) - ((j : ℝ) - half n) = i - j := by ring
  have hlow : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    rcases lt_or_gt_of_ne hne with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]; linarith
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]; linarith
  have hup : |(i : ℝ) - j| ≤ n := abs_le.2 ⟨by linarith, by linarith⟩
  unfold ang
  rw [e]
  have hq : 0 < Real.pi / (n * κ) := by positivity
  constructor
  · have : 0 ≤ (|(i : ℝ) - j| - 1) * κ := mul_nonneg (by linarith) hκ.le
    exact mul_nonneg (by linarith) hq.le
  · calc _ ≤ (n * κ : ℝ) * (Real.pi / (n * κ)) := by
          refine mul_le_mul_of_nonneg_right ?_ hq.le
          nlinarith
      _ = Real.pi := by field_simp

/-- A signal point names one row. -/
theorem obey_unique {n : ℕ} {K : Finset (Fin m)} {Q : GridView m} {u : ℝ}
    (h : GridFacts n K Q u) {t t' : ℝ × ℝ} (ht : Obey n K Q u t) (ht' : Obey n K Q u t') :
    t = t' := by
  obtain ⟨b, hb, l, hl, hlb, Ξ, k, ⟨e, k1, k2, ho, hf, -⟩, rfl⟩ := ht
  obtain ⟨b', hb', l', hl', hlb', Ξ', k', ⟨e', k1', k2', ho', -, -⟩, rfl⟩ := ht'
  obtain ⟨i, hi, hc⟩ := h.colu
  obtain ⟨hu, hnb⟩ := hc.foll hf
  have hbb : b = b' := by
    unfold Own at ho ho'
    unfold Base at hb hb'
    split_ifs at hb hb' with hodd
    · rw [hb, hb']
    · have hn := h.n5
      have hnr : (5 : ℝ) ≤ n := by exact_mod_cast hn
      have hh : 0 < half n := by unfold half; linarith
      have hu0 : u ≠ 0 := by
        rw [hu]; intro e0
        apply hodd
        refine ⟨i, ?_⟩
        have : (n : ℝ) = ((2 * i + 1 : ℕ) : ℝ) := by unfold half at e0; push_cast; linarith
        exact_mod_cast this
      simp only at ho ho'
      rcases hb with rfl | rfl <;> rcases hb' with rfl | rfl
      · rfl
      · exfalso; apply hu0; nlinarith
      · exfalso; apply hu0; nlinarith
      · rfl
  subst hbb
  have hll := h.near_unique hb hl hl' hlb hlb'
  subst hll
  rw [e] at e'
  simp only [hu] at e' ho
  have a1 := ang_bounds h.pos hb hi hnb ho k1 k2
  have a2 := ang_bounds h.pos hb hi hnb ho k1' k2'
  have hsgn : Real.sign ((i : ℝ) - half n - b) ≠ 0 := by
    rw [Ne, Real.sign_eq_zero_iff]
    intro e0; apply hnb; rwa [show (i : ℝ) - half n = b by linarith]
  have ex := congrArg Prod.fst e'
  have ey := congrArg Prod.snd e'
  simp only [sig] at ex ey
  have hcos : Real.cos (ang n K.card b (i - half n) k) =
      Real.cos (ang n K.card b (i - half n) k') := by
    have := mul_left_cancel₀ hsgn (add_left_cancel ex)
    linarith
  have hang := Real.injOn_cos ⟨a1.1, a1.2⟩ ⟨a2.1, a2.2⟩ hcos
  rw [hang] at ey
  have hΞ : Ξ = Ξ' := by linarith
  have hkk : (k : ℝ) = k' := by
    unfold ang at hang
    have hq : Real.pi / (n * K.card) ≠ 0 := by
      have h1 : (0 : ℝ) < n := by exact_mod_cast h.pos
      have h2 : (0 : ℝ) < K.card := by exact_mod_cast (k1.trans k2)
      have := Real.pi_pos
      positivity
    have := mul_right_cancel₀ hq hang
    linarith
  rw [hΞ, show k = k' by exact_mod_cast hkk]

/-- The last-signal rule gives one destination, whatever colour the robot takes for its own. -/
theorem last_unique {n : ℕ} {K : Finset (Fin m)} {Q : GridView m} {u : ℝ}
    (h : GridFacts n K Q u) (hu : Foll n u) {c c' : Fin m} (hc : c ∈ K) (hc' : c' ∈ K) {Ξ Ξ' : ℝ}
    {t t' : ℝ × ℝ} (ht : LastAs n K (insert ((u, 0), c) Q) u c Ξ t)
    (ht' : LastAs n K (insert ((u, 0), c') Q) u c' Ξ' t') : t = t' := by
  obtain ⟨hF, -, hs⟩ := ht
  obtain ⟨hF', -, hs'⟩ := ht'
  obtain ⟨j, hj, hjf⟩ := h.other_follower
  have key : ∀ {c c' : Fin m} {Ξ Ξ' : ℝ}, Final n K (insert ((u, 0), c) Q) Ξ →
      Final n K (insert ((u, 0), c') Q) Ξ' → ¬ rk K c < rk K c' := by
    intro c c' Ξ Ξ' hF hF' hlt
    have hlt' : (rk K c : ℝ) + 1 ≤ rk K c' := by exact_mod_cast hlt
    have hall := hF.1.2.1
    have hall' := hF'.1.2.1
    have s1 := abs_le.1 (hall _ (Finset.mem_insert_self _ _) hu).1
    have s2 := abs_le.1 (hall' _ (Finset.mem_insert_self _ _) hu).1
    have hfar : ∀ q ∈ Q, Foll n q.1.1 → Right K Ξ q → False := by
      intro q hq hqf hr
      have r2 := abs_le.1 (hall' q (Finset.mem_insert_of_mem hq) hqf).1
      unfold Right at hr
      unfold off row at s1 s2 r2
      unfold row at hr
      simp only at s1 s2
      linarith [s1.1, s1.2, s2.1, s2.2, r2.1, r2.2]
    obtain ⟨q, hq, hqf, hr⟩ := hF.1.1
    rcases Finset.mem_insert.1 hq with rfl | hq
    · have r1 := abs_le.1 (hall j (Finset.mem_insert_of_mem hj) hjf).1
      have r2 := abs_le.1 (hall' j (Finset.mem_insert_of_mem hj) hjf).1
      unfold Right row at hr
      unfold off row at s2 r1 r2
      simp only at hr s2
      linarith [s2.1, s2.2, r1.1, r1.2, r2.1, r2.2]
    · exact hfar q hq hqf hr
  have hcc : c = c' := rk_inj hc hc' (le_antisymm (not_lt.1 (key hF' hF)) (not_lt.1 (key hF hF')))
  subst hcc
  have hΞ := final_unique hF hF'
  subst hΞ
  rcases hs with ⟨p, rfl⟩ | ⟨p, ⟨q, rfl⟩ | ⟨q, rfl⟩⟩ <;>
    rcases hs' with ⟨p', rfl⟩ | ⟨p', ⟨q', rfl⟩ | ⟨q', rfl⟩⟩ <;>
    first | rfl | exact absurd p p' | exact absurd p' p | exact absurd q q' | exact absurd q' q

/-- At most one value satisfies `X`. -/
def AtMostOne {T : Type*} (X : T → Prop) : Prop := ∀ t t', X t → X t' → t = t'

theorem sel_unique {T : Type*} {A : Prop} {X Y : T → Prop} (hX : A → AtMostOne X)
    (hY : ¬ A → AtMostOne Y) : AtMostOne fun t => Sel A (X t) (Y t) := by
  intro t t' h h'
  rcases h with ⟨a, h⟩ | ⟨a, h⟩ <;> rcases h' with ⟨a', h'⟩ | ⟨a', h'⟩
  · exact hX a _ _ h h'
  · exact absurd a a'
  · exact absurd a' a
  · exact hY a _ _ h h'

theorem sel_exists {T : Type*} {A : Prop} {X Y : T → Prop} (hX : A → ∃ t, X t)
    (hY : ¬ A → ∃ t, Y t) : ∃ t, Sel A (X t) (Y t) := by
  by_cases a : A
  · obtain ⟨t, h⟩ := hX a; exact ⟨t, .inl ⟨a, h⟩⟩
  · obtain ⟨t, h⟩ := hY a; exact ⟨t, .inr ⟨a, h⟩⟩

theorem eq_unique {T : Type*} {p : T} : AtMostOne (fun t => t = p) :=
  fun _ _ h h' => h.trans h'.symm

/-- A follower has at most one destination. -/
theorem followerStep_unique {n : ℕ} {K : Finset (Fin m)} {Q : GridView m} {u : ℝ}
    (h : GridFacts n K Q u) (hu : Foll n u) : AtMostOne (FollowerStep n K Q u) := by
  refine sel_unique (fun _ _ _ => obey_unique h) (fun _ t t' => ?_)
  rintro ⟨c, hc, Ξ, h1⟩ ⟨c', hc', Ξ', h2⟩
  exact last_unique h hu hc hc' h1 h2

/-- The row `Ξ` of the signalling phase is unique. -/
theorem service_unique {n : ℕ} {K : Finset (Fin m)} {Q : GridView m} {u b : ℝ}
    (h : GridFacts n K Q u) (hb : Base n b) (hu : Near u b) {Ξ Ξ' : ℝ}
    (hs : Service n K Q b u Ξ) (hs' : Service n K Q b u Ξ') : Ξ = Ξ' := by
  obtain ⟨⟨g, a1, a2, -⟩, -⟩ := hs
  obtain ⟨⟨g', a1', a2', -⟩, -⟩ := hs'
  simp only at a1 a2 a1' a2'
  obtain ⟨q, hq, hf, ho⟩ := h.served hb hu
  have b1 : Ξ ≤ 1 / 3 := by nlinarith [sq_nonneg |u - b|]
  have b2 : Ξ' ≤ 1 / 3 := by nlinarith [sq_nonneg |u - b|]
  have k0 : (0 : ℝ) ≤ rk K q.2 := Nat.cast_nonneg _
  rcases g q hq hf ho with e | e <;> rcases g' q hq hf ho with e' | e'
  · rw [← e, ← e']
  · unfold Right row at e'; linarith
  · unfold Right row at e; linarith
  · unfold Right row at e e'; linarith

theorem before_eq {σ b : ℝ} (hσ : σ = 1 ∨ σ = -1) {q q' : (ℝ × ℝ) × Fin m}
    (h : Before σ b q q') (h' : Before σ b q' q) : q.1.1 = q'.1.1 := by
  unfold Before at h h'
  have e : σ * q.1.1 = σ * q'.1.1 := by
    rcases h with h | h <;> rcases h' with h' | h' <;> linarith [h, h']
  rcases hσ with rfl | rfl <;> linarith

theorem sig_circle {n κ : ℕ} {b Ξ v : ℝ} {k : ℕ} (hv : v ≠ b) :
    ((sig n κ b Ξ v k).1 - b) ^ 2 + ((sig n κ b Ξ v k).2 - Ξ) ^ 2 = 1 / 9 := by
  have hs : Real.sign (v - b) ^ 2 = 1 := by
    rcases lt_or_gt_of_ne (sub_ne_zero.2 hv) with h | h
    · rw [Real.sign_of_neg h]; norm_num
    · rw [Real.sign_of_pos h]; norm_num
  have h1 := Real.sin_sq_add_cos_sq (ang n κ b v k)
  simp only [sig]
  linear_combination (Real.cos (ang n κ b v k) ^ 2 / 9) * hs + h1 / 9

/-- The rule SIGNAL gives at most one destination. -/
theorem signalStep_unique {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {n : ℕ} {K : Finset (Fin m)}
    {Q : GridView m} {u b Ξ : ℝ} (h : GridFacts n K Q u) (hb : Base n b) :
    AtMostOne (SignalStep σ n K Q b u Ξ) := by
  refine sel_unique (fun _ => sel_unique (fun _ t t' => ?_) fun _ => eq_unique)
    (fun _ => sel_unique (fun _ t t' => ?_) fun _ => eq_unique)
  · rintro ⟨q, hq, hd, hf, rfl⟩ ⟨q', hq', hd', hf', rfl⟩
    rw [h.abs_unique hq hq' (before_eq hσ (hf q' hq' hd') (hf' q hq hd))]
  · rintro ⟨q, hq, hd, ⟨s, hs, e1, e2⟩, rfl⟩ ⟨q', hq', hd', ⟨s', hs', e1', e2'⟩, rfl⟩
    have hne : ∀ q : (ℝ × ℝ) × Fin m, Todo n K b Ξ q → q.1.1 ≠ b := fun q hd e =>
      hd.1 b hb (by unfold Near; rw [e]; norm_num)
    have c1 := sig_circle (n := n) (κ := K.card) (Ξ := Ξ) (k := rk K q.2) (hne q hd)
    have c2 := sig_circle (n := n) (κ := K.card) (Ξ := Ξ) (k := rk K q'.2) (hne q' hd')
    unfold sigOf at e1 e2 e1' e2' ⊢
    generalize sig n K.card b Ξ q.1.1 (rk K q.2) = p at *
    generalize sig n K.card b Ξ q'.1.1 (rk K q'.2) = p' at *
    have a1 : (u - b) ^ 2 + (0 - Ξ) ^ 2 = s ^ 2 / 9 := by
      rw [e1, e2]; linear_combination s ^ 2 * c1
    have a2 : (u - b) ^ 2 + (0 - Ξ) ^ 2 = s' ^ 2 / 9 := by
      rw [e1', e2']; linear_combination s' ^ 2 * c2
    have hss : s = s' := by
      have : s ^ 2 = s' ^ 2 := by linarith
      exact (sq_eq_sq₀ hs.le hs'.le).1 this
    subst hss
    rw [e1] at e1'
    rw [e2] at e2'
    have f1 := mul_left_cancel₀ hs.ne' e1'
    have f2 := mul_left_cancel₀ hs.ne' e2'
    exact Prod.ext (by linarith) (by linarith)

/-- A leader has at most one destination. -/
theorem leaderStep_unique {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {n : ℕ} {K : Finset (Fin m)}
    {Q : GridView m} {u b : ℝ} (h : GridFacts n K Q u) (hb : Base n b) (hu : Near u b) :
    AtMostOne (LeaderStep σ n K Q b u) := by
  refine sel_unique (fun _ => eq_unique) (fun _ => sel_unique ?_ fun _ =>
    sel_unique (fun _ => eq_unique) fun _ => sel_unique ?_ ?_)
  · rintro - t t' ⟨Ξ, h1, h2⟩ ⟨Ξ', h1', h2'⟩
    obtain rfl := service_unique h hb hu h1 h1'
    exact signalStep_unique hσ h hb _ _ h2 h2'
  · rintro - t t' ⟨Ξ, h1, h2⟩ ⟨Ξ', h1', h2'⟩
    obtain rfl := final_unique h1 h1'
    have key : AtMostOne (FinalStep n K Q b u Ξ) := by
      refine sel_unique (fun _ => eq_unique) (fun _ => sel_unique (fun _ => eq_unique)
        fun _ => sel_unique ?_ fun _ => eq_unique)
      rintro hk t t' ⟨k, hk1, rfl⟩ ⟨k', hk1', rfl⟩
      rw [hk.unique hk1 hk1']
    exact key _ _ h2 h2'
  · intro _
    have key : AtMostOne (BreakStep σ n Q b u) := by
      refine sel_unique (fun _ => sel_unique (fun _ => eq_unique) ?_)
        (fun _ => sel_unique (fun _ => eq_unique) fun _ => eq_unique)
      rintro - t t' ⟨q, hq, hf, hl, rfl⟩ ⟨q', hq', hf', hl', rfl⟩
      rw [le_antisymm (hl q' hq' hf') (hl' q hq hf)]
    exact key

/-- **The grid rules give at most one destination.** -/
theorem gridStep_unique {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {n : ℕ} {K : Finset (Fin m)}
    {Q : GridView m} {u : ℝ} (h : GridFacts n K Q u) :
    AtMostOne (GridStep σ n K Q u) := by
  refine sel_unique (fun hu => followerStep_unique h hu) (fun _ t t' => ?_)
  rintro ⟨b, hb, hn, h1⟩ ⟨b', hb', hn', h2⟩
  obtain rfl := base_unique h.pos hb hb' hn hn'
  exact leaderStep_unique hσ h hb hn _ _ h1 h2

/-- A nonempty finite set has a first element for a total preorder. -/
theorem exists_first {T : Type*} (s : Finset T) (hs : s.Nonempty) (r : T → T → Prop)
    (htot : ∀ a b, r a b ∨ r b a) (htr : ∀ a b c, r a b → r b c → r a c) :
    ∃ a ∈ s, ∀ b ∈ s, r a b := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    exact ⟨a, by simp, fun b hb => by rw [Finset.mem_singleton.1 hb]; exact (htot a a).elim id id⟩
  | cons a s ha hs ih =>
    obtain ⟨x, hx, hxs⟩ := ih
    rcases htot a x with h | h
    · refine ⟨a, by simp, fun b hb => ?_⟩
      rcases Finset.mem_cons.1 hb with rfl | hb
      · exact (htot b b).elim id id
      · exact htr _ _ _ h (hxs b hb)
    · refine ⟨x, by simp [hx], fun b hb => ?_⟩
      rcases Finset.mem_cons.1 hb with rfl | hb
      · exact h
      · exact hxs b hb

theorem lex_total (f g : ℝ → ℝ) (a b : ℝ) :
    (f a < f b ∨ (f a = f b ∧ g b ≤ g a)) ∨ (f b < f a ∨ (f b = f a ∧ g a ≤ g b)) := by
  rcases lt_trichotomy (f a) (f b) with h | h | h
  · exact .inl (.inl h)
  · rcases le_total (g b) (g a) with h' | h'
    · exact .inl (.inr ⟨h, h'⟩)
    · exact .inr (.inr ⟨h.symm, h'⟩)
  · exact .inr (.inl h)

theorem lex_trans (f g : ℝ → ℝ) (a b c : ℝ) (h : f a < f b ∨ (f a = f b ∧ g b ≤ g a))
    (h' : f b < f c ∨ (f b = f c ∧ g c ≤ g b)) : f a < f c ∨ (f a = f c ∧ g c ≤ g a) := by
  rcases h with h | ⟨h, k⟩ <;> rcases h' with h' | ⟨h', k'⟩
  · exact .inl (h.trans h')
  · exact .inl (h' ▸ h)
  · exact .inl (h ▸ h')
  · exact .inr ⟨h.trans h', k'.trans k⟩

/-- **A leader has a destination in every case of the table.** -/
theorem leaderStep_exists {σ : ℝ} {n : ℕ} {K : Finset (Fin m)} {Q : GridView m} {u b : ℝ}
    (h : GridFacts n K Q u) (hb : Base n b) (hu : Near u b) :
    ∃ t, LeaderStep σ n K Q b u t := by
  refine sel_exists (fun _ => ⟨_, rfl⟩) fun _ => sel_exists ?_ fun _ =>
    sel_exists (fun _ => ⟨_, rfl⟩) fun _ => sel_exists ?_ fun _ => ?_
  · rintro ⟨Ξ, hs⟩
    have : ∃ t, SignalStep σ n K Q b u Ξ t := by
      refine sel_exists (fun _ => sel_exists ?_ fun _ => ⟨_, rfl⟩)
        fun _ => sel_exists ?_ fun _ => ⟨_, rfl⟩
      · rintro ⟨q, hq, hd⟩
        obtain ⟨a, ha, hf⟩ := exists_first (Q.filter (Todo n K b Ξ))
          ⟨q, Finset.mem_filter.2 ⟨hq, hd⟩⟩ (Before σ b)
          (fun a b' => lex_total (fun x => |x - b|) (fun x => σ * x) a.1.1 b'.1.1)
          (fun a b' c => lex_trans (fun x => |x - b|) (fun x => σ * x) a.1.1 b'.1.1 c.1.1)
        rw [Finset.mem_filter] at ha
        exact ⟨_, a, ha.1, ha.2, fun q' hq' hd' => hf q' (Finset.mem_filter.2 ⟨hq', hd'⟩), rfl⟩
      · rintro ⟨q, hq, hd, hr⟩
        exact ⟨_, q, hq, hd, hr, rfl⟩
    obtain ⟨t, ht⟩ := this
    exact ⟨t, Ξ, hs, ht⟩
  · rintro ⟨Ξ, hs⟩
    have : ∃ t, FinalStep n K Q b u Ξ t := by
      refine sel_exists (fun _ => ⟨_, rfl⟩) fun _ => sel_exists (fun _ => ⟨_, rfl⟩) fun _ =>
        sel_exists ?_ fun _ => ⟨_, rfl⟩
      rintro ⟨k, hk, -⟩
      exact ⟨_, k, hk, rfl⟩
    obtain ⟨t, ht⟩ := this
    exact ⟨t, Ξ, hs, ht⟩
  · refine sel_exists (fun _ => sel_exists (fun _ => ⟨_, rfl⟩) fun _ => ?_)
      fun _ => sel_exists (fun _ => ⟨_, rfl⟩) fun _ => ⟨_, rfl⟩
    obtain ⟨q, hq, hf, -⟩ := h.served hb hu
    obtain ⟨a, ha, hl⟩ := (Q.filter fun q => Foll n q.1.1).exists_min_image (fun q => q.1.2)
      ⟨q, Finset.mem_filter.2 ⟨hq, hf⟩⟩
    rw [Finset.mem_filter] at ha
    exact ⟨_, a, ha.1, ha.2, fun q' hq' hf' => hl q' (Finset.mem_filter.2 ⟨hq', hf'⟩), rfl⟩

/-! ## One destination per case: the rules in the plane -/

/-- What a robot at `own` with colour `c₀` sees in a world of the model: the positions are distinct
and every colour is on at least two robots. -/
structure Scene (own : P) (c₀ : Fin m) (O : Seen m) : Prop where
  own_ne : ∀ q ∈ O, q.1 ≠ own
  inj : ∀ q ∈ O, ∀ q' ∈ O, q.1 = q'.1 → q = q'
  mine : ∃ q ∈ O, q.2 = c₀
  twice : ∀ q ∈ O, q.2 = c₀ ∨ ∃ q' ∈ O, q' ≠ q ∧ q'.2 = q.2

/-- Every configuration of distinct positions of a world of the model gives a `Scene`. -/
theorem scene_of_world {w : ColouredWorld} (hw : w.WellFormed) {p : Config w.n}
    (hp : Function.Injective p) (i : Fin w.n) :
    Scene (p i) (w.col i) (othersOf (fun j => (p j, w.col j)) i) := by
  have hm : ∀ q, q ∈ othersOf (fun j => (p j, w.col j)) i ↔ ∃ j, j ≠ i ∧ (p j, w.col j) = q := by
    intro q; simp [othersOf]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨j, hj, rfl⟩ := (hm q).1 hq
    exact fun e => hj (hp e)
  · intro q hq q' hq' e
    obtain ⟨j, hj, rfl⟩ := (hm q).1 hq
    obtain ⟨j', hj', rfl⟩ := (hm q').1 hq'
    rw [hp e]
  · obtain ⟨j, hj, hc⟩ := hw.2.2 i
    exact ⟨_, (hm _).2 ⟨j, hj, rfl⟩, hc⟩
  · intro q hq
    obtain ⟨j, hj, rfl⟩ := (hm q).1 hq
    obtain ⟨k, hk, hc⟩ := hw.2.2 j
    by_cases hki : k = i
    · left; rw [← hki]; exact hc.symm
    · refine .inr ⟨_, (hm _).2 ⟨k, hki, rfl⟩, fun e => hk (hp (congrArg Prod.fst e)), hc⟩

section plane

variable {own : P} {c₀ : Fin m} {O : Seen m}

theorem own_mem : own ∈ pos own O := Finset.mem_insert_self _ _

theorem mem_pos {q : P × Fin m} (hq : q ∈ O) : q.1 ∈ pos own O :=
  Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq)

theorem of_mem_pos {p : P} (hp : p ∈ pos own O) : p = own ∨ ∃ q ∈ O, q.1 = p := by
  rcases Finset.mem_insert.1 hp with h | h
  · exact .inl h
  · exact .inr (Finset.mem_image.1 h)

theorem Scene.card_pos (h : Scene own c₀ O) : (pos own O).card = O.card + 1 := by
  unfold pos
  rw [Finset.card_insert_of_notMem, Finset.card_image_of_injOn]
  · exact fun a ha b hb e => h.inj a ha b hb e
  · rw [Finset.mem_image]; rintro ⟨q, hq, e⟩; exact h.own_ne q hq e

/-- With two colours there are at least four robots. -/
theorem Scene.three_le (h : Scene own c₀ O) (hK : ¬ (pal O).card ≤ 1) : 3 ≤ O.card := by
  obtain ⟨a, ha, hac⟩ := h.mine
  obtain ⟨c, hc, hne⟩ := Finset.exists_mem_ne (not_le.1 hK) c₀
  obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hc
  rcases h.twice q hq with e | ⟨q', hq', hqq, e⟩
  · exact absurd e hne
  · have h1 : a ≠ q := by rintro rfl; exact hne hac
    have h2 : a ≠ q' := by rintro rfl; exact hne (e ▸ hac)
    have hs : ({a, q, q'} : Finset (P × Fin m)) ⊆ O := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> assumption
    calc 3 = ({a, q, q'} : Finset (P × Fin m)).card := by
          rw [Finset.card_eq_three.2 ⟨a, q, q', h1, h2, hqq.symm, rfl⟩]
      _ ≤ _ := Finset.card_le_card hs

/-- Rule `Spread` gives exactly one destination. -/
theorem spread_existsUnique {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : Scene own c₀ O) :
    ∃! t, Spread σ own O t := by
  obtain ⟨a, ha, -⟩ := h.mine
  refine existsUnique_of_exists_of_unique (sel_exists (fun _ => ?_) fun _ => ⟨_, rfl⟩) ?_
  · by_cases hc : AllCol own O
    · obtain ⟨q, hq, hl⟩ := O.exists_min_image (fun q => q.1 1) ⟨a, ha⟩
      exact ⟨!₂[own 0 + σ * (q.1 1 - own 1), own 1], by simp, .inl ⟨hc, q, hq, hl, by simp⟩⟩
    · have hc' := hc
      unfold AllCol at hc'
      push Not at hc'
      obtain ⟨z, hz, hz0⟩ := hc'
      obtain ⟨q, hq, hl⟩ := exists_first (O.filter fun q => q.1 0 ≠ own 0)
        ⟨z, Finset.mem_filter.2 ⟨hz, hz0⟩⟩ (fun a b => Nearer σ own a.1 b.1)
        (fun a b => lex_total (fun x => |x - own 0|) (fun x => σ * (x - own 0)) (a.1 0) (b.1 0))
        (fun a b c => lex_trans (fun x => |x - own 0|) (fun x => σ * (x - own 0))
          (a.1 0) (b.1 0) (c.1 0))
      rw [Finset.mem_filter] at hq
      exact ⟨!₂[own 0 + (q.1 0 - own 0) / 5, own 1], by simp, .inr ⟨hc, q, hq.1, hq.2,
        fun q' hq' h0 => hl q' (Finset.mem_filter.2 ⟨hq', h0⟩), by simp⟩⟩
  · have key : AtMostOne (Spread σ own O) := ?_
    · exact key
    refine sel_unique (fun _ t t' => ?_) (fun _ => eq_unique)
    rintro ⟨e1, s1⟩ ⟨e2, s2⟩
    refine AxisMap.ext_P ?_ (e1.trans e2.symm)
    rcases s1 with ⟨c, q, hq, hl, e⟩ | ⟨c, q, hq, h0, hl, e⟩ <;>
      rcases s2 with ⟨c', q', hq', hl', e'⟩ | ⟨c', q', hq', h0', hl', e'⟩
    · have := le_antisymm (hl q' hq') (hl' q hq)
      rw [this] at e; linarith
    · exact absurd c c'
    · exact absurd c' c
    · have a1 := hl q' hq' h0'
      have a2 := hl' q hq h0
      unfold Nearer at a1 a2
      have es : σ * (q.1 0 - own 0) = σ * (q'.1 0 - own 0) := by
        rcases a1 with a1 | a1 <;> rcases a2 with a2 | a2 <;> linarith [a1, a2]
      have e0 : q.1 0 = q'.1 0 := by rcases hσ with rfl | rfl <;> linarith
      rw [e0] at e; linarith

/-- Rule `Rise` gives exactly one destination. -/
theorem rise_existsUnique : ∃! t, Rise own O t := by
  obtain ⟨p, hp, hl⟩ := (pos own O).exists_max_image (fun p => p 1) ⟨own, own_mem⟩
  refine ⟨!₂[own 0, p 1], ⟨by simp, ⟨p, hp, by simp⟩, fun z hz => by simpa using hl z hz⟩, ?_⟩
  rintro t ⟨h0, ⟨p', hp', h1⟩, h2⟩
  refine AxisMap.ext_P (by simpa using h0) ?_
  have := le_antisymm (h1 ▸ hl p' hp') (h2 p hp)
  simpa using this

theorem Scene.ownColour (h : Scene own c₀ O) {c : Fin m} (hc : OwnColour O c) : c = c₀ := by
  obtain ⟨q, hq, rfl, hu⟩ := hc
  rcases h.twice q hq with e | ⟨q', hq', hne, e⟩
  · exact e
  · exact absurd (h.inj q' hq' q hq (hu q' hq' e)) hne

/-- Rule `Four` gives exactly one destination: with four robots and two colours the robot can
tell its own colour. -/
theorem four_existsUnique (h : Scene own c₀ O) (hK : ¬ (pal O).card ≤ 1) (h3 : O.card = 3) :
    ∃! t, Four own O t := by
  obtain ⟨a, ha, hac⟩ := h.mine
  -- the own colour is seen once
  have hone : OwnColour O c₀ := by
    refine ⟨a, ha, hac, fun a' ha' hac' => ?_⟩
    by_contra hne
    have haa : a' ≠ a := fun e => hne (congrArg Prod.fst e)
    obtain ⟨c, hc, hcne⟩ := Finset.exists_mem_ne (not_le.1 hK) c₀
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hc
    rcases h.twice q hq with e | ⟨q', hq', hqq, e⟩
    · exact hcne e
    · have n1 : a ≠ q := by rintro rfl; exact hcne hac
      have n2 : a ≠ q' := by rintro rfl; exact hcne (e ▸ hac)
      have n3 : a' ≠ q := by rintro rfl; exact hcne hac'
      have n4 : a' ≠ q' := by rintro rfl; exact hcne (e ▸ hac')
      have hs : ({a, a', q, q'} : Finset (P × Fin m)) ⊆ O := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl <;> assumption
      have hc4 : ({a, a', q, q'} : Finset (P × Fin m)).card = 4 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simpa using hqq.symm
        · simp [n3, n4]
        · simp [haa.symm, n1, n2]
      have := Finset.card_le_card hs
      omega
  -- the first colour and its top robot
  have hpn : (pal O).Nonempty := ⟨_, Finset.mem_image_of_mem _ ha⟩
  have hfirst : First (pal O) ((pal O).min' hpn) := fun c hc => Finset.min'_le _ _ hc
  obtain ⟨f, hf, hfc⟩ := Finset.mem_image.1 (Finset.min'_mem _ hpn)
  obtain ⟨r, hr, hrm⟩ := ((insert (own, c₀) O).filter fun q => First (pal O) q.2).exists_max_image
    (fun q => q.1 1) ⟨f, Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem hf, by rw [hfc]; exact hfirst⟩⟩
  rw [Finset.mem_filter] at hr
  obtain ⟨pp, hpp, hppm⟩ := ((pos own O) ×ˢ (pos own O)).exists_max_image
    (fun z => |z.1 0 - z.2 0|) ⟨(own, own), Finset.mem_product.2 ⟨own_mem, own_mem⟩⟩
  rw [Finset.mem_product] at hpp
  refine existsUnique_of_exists_of_unique ?_ ?_
  · have hrm' : ∀ q ∈ insert (own, c₀) O, First (pal O) q.2 → q.1 1 ≤ r.1 1 := fun q hq hq1 =>
      hrm q (Finset.mem_filter.2 ⟨hq, hq1⟩)
    by_cases hc : First (pal O) c₀
    · exact ⟨!₂[own 0, r.1 1], by simp, c₀, hone, r, hr.1, hr.2, hrm', .inl ⟨hc, by simp⟩⟩
    · exact ⟨!₂[own 0, r.1 1 - |pp.1 0 - pp.2 0|], by simp, c₀, hone, r, hr.1, hr.2, hrm',
        .inr ⟨hc, pp.1, hpp.1, pp.2, hpp.2, fun z hz z' hz' =>
          hppm (z, z') (Finset.mem_product.2 ⟨hz, hz'⟩), by simp⟩⟩
  · rintro t t' ⟨h0, c, hc, r1, hr1, f1, m1, s1⟩ ⟨h0', c', hc', r2, hr2, f2, m2, s2⟩
    obtain rfl := h.ownColour hc
    obtain rfl := h.ownColour hc'
    have er : r1.1 1 = r2.1 1 := le_antisymm (m2 r1 hr1 f1) (m1 r2 hr2 f2)
    refine AxisMap.ext_P (h0.trans h0'.symm) ?_
    rcases s1 with ⟨a1, e1⟩ | ⟨a1, p, hp, p', hp', hw, e1⟩ <;>
      rcases s2 with ⟨a2, e2⟩ | ⟨a2, z, hz, z', hz', hw', e2⟩
    · rw [e1, e2, er]
    · exact absurd a1 a2
    · exact absurd a2 a1
    · rw [e1, e2, er, le_antisymm (hw' p hp p' hp') (hw z hz z' hz')]

/-- Rule `Line` gives exactly one destination. -/
theorem line_existsUnique (h : Scene own c₀ O) (hs : ¬ Shared own O) : ∃! t, Line own O t := by
  obtain ⟨a, ha, -⟩ := h.mine
  obtain ⟨p, hp, hpm⟩ := (pos own O).exists_min_image (fun p => p 0) ⟨own, own_mem⟩
  obtain ⟨p', hp', hpm'⟩ := (pos own O).exists_max_image (fun p => p 0) ⟨own, own_mem⟩
  have hlr : (0 : ℝ) < (leftOf (pos own O) (own 0) : ℝ) + rightOf (pos own O) (own 0) := by
    have : 0 < leftOf (pos own O) (own 0) + rightOf (pos own O) (own 0) := by
      have hne : a.1 0 ≠ own 0 := fun e =>
        hs ⟨a.1, mem_pos ha, own, own_mem, h.own_ne a ha, e⟩
      rcases lt_or_gt_of_ne hne with hl | hl
      · have : 0 < leftOf (pos own O) (own 0) :=
          Finset.card_pos.2 ⟨a.1, Finset.mem_filter.2 ⟨mem_pos ha, hl⟩⟩
        omega
      · have : 0 < rightOf (pos own O) (own 0) :=
          Finset.card_pos.2 ⟨a.1, Finset.mem_filter.2 ⟨mem_pos ha, hl⟩⟩
        omega
    exact_mod_cast this
  refine existsUnique_of_exists_of_unique ?_ ?_
  · obtain ⟨z, hz⟩ : ∃ z, IsSpot (pos own O) own p p' z :=
      ⟨(rightOf (pos own O) (own 0) * p 0 + leftOf (pos own O) (own 0) * p' 0) /
        ((leftOf (pos own O) (own 0) : ℝ) + rightOf (pos own O) (own 0)), by
        unfold IsSpot; field_simp⟩
    by_cases hw : ∃ q ∈ O, (q.1 0 - own 0) * (q.1 0 - z) ≤ 0
    · exact ⟨own, rfl, p, hp, p', hp', fun q hq => ⟨hpm q hq, hpm' q hq⟩, z, hz, .inl ⟨hw, rfl⟩⟩
    · exact ⟨!₂[z, own 1], by simp, p, hp, p', hp', fun q hq => ⟨hpm q hq, hpm' q hq⟩, z, hz,
        .inr ⟨hw, by simp⟩⟩
  · rintro t t' ⟨h1, p1, hp1, p2, hp2, hb, z, hz, s1⟩ ⟨h1', p1', hp1', p2', hp2', hb', z', hz', s2⟩
    have e1 : p1 0 = p1' 0 := le_antisymm (hb _ hp1').1 (hb' _ hp1).1
    have e2 : p2 0 = p2' 0 := le_antisymm (hb' _ hp2).2 (hb _ hp2').2
    unfold IsSpot at hz hz'
    rw [← e1, ← e2, ← hz] at hz'
    obtain rfl := mul_left_cancel₀ hlr.ne' hz'
    refine AxisMap.ext_P ?_ (h1.trans h1'.symm)
    rcases s1 with ⟨a1, e1⟩ | ⟨a1, e1⟩ <;> rcases s2 with ⟨a2, e2⟩ | ⟨a2, e2⟩
    · rw [e1, e2]
    · exact absurd a1 a2
    · exact absurd a2 a1
    · rw [e1, e2]

/-- The robots of a grid in the order of the columns. -/
theorem grid_order {S : Finset P} {α c : ℝ}
    (hg : IsGrid S.card α c S) :
    ∃ f : Fin S.card → P, (∀ i, f i ∈ S) ∧ (∀ p ∈ S, ∃ i, f i = p) ∧
      StrictMono (fun i => f i 0) ∧ ∀ i : Fin S.card, Col S.card i ((f i 0 - c) / α) := by
  have h' : ∀ i : Fin S.card, ∃ p ∈ S, Col S.card i ((p 0 - c) / α) := fun i => hg.2 i i.isLt
  choose f hf hc using h'
  have hm : StrictMono (fun i => f i 0) := by
    intro i j hij
    have h1 := abs_lt.1 (hc i).near
    have h2 := abs_lt.1 (hc j).near
    have h3 : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast hij
    have : (f i 0 - c) / α < (f j 0 - c) / α := by linarith [h1.2, h2.1]
    rw [div_lt_div_iff_of_pos_right hg.1] at this
    show f i 0 < f j 0
    linarith
  have hinj : Function.Injective f := fun i j e => hm.injective (congrArg (fun p : P => p 0) e)
  have himg : Finset.univ.image f = S := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp; obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hp; exact hf i
    · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  refine ⟨f, hf, fun p hp => ?_, hm, hc⟩
  rw [← himg] at hp
  obtain ⟨i, -, e⟩ := Finset.mem_image.1 hp
  exact ⟨i, e⟩

/-- The spacing and the line of symmetry of a grid of at least five robots are unique. -/
theorem grid_unique {S : Finset P} (h5 : 5 ≤ S.card)
    {α c α' c' : ℝ} (hg : IsGrid S.card α c S) (hg' : IsGrid S.card α' c' S) :
    α = α' ∧ c = c' := by
  obtain ⟨f, hf, hfs, hm, hc⟩ := grid_order hg
  obtain ⟨f', hf', hfs', hm', hc'⟩ := grid_order hg'
  have hff : (fun i => f i 0) = fun i => f' i 0 := by
    rw [← hm.range_inj_of_wellFoundedLT hm']
    ext z
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, e⟩ := hfs' _ (hf i)
      exact ⟨j, by simp [e]⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, e⟩ := hfs _ (hf' i)
      exact ⟨j, by simp [e]⟩
  have h5r : (5 : ℝ) ≤ S.card := by exact_mod_cast h5
  obtain ⟨j, hj, hb1, hb2⟩ : ∃ j : ℕ, j + 1 < S.card ∧ ¬ Base S.card (j - half S.card) ∧
      ¬ Base S.card ((j + 1 : ℕ) - half S.card) := by
    by_cases ho : Odd S.card
    · refine ⟨0, by omega, ?_, ?_⟩ <;> unfold Base half <;> rw [ite_eq_left ho] <;> push_cast <;>
        intro e <;> linarith
    · refine ⟨1, by omega, ?_, ?_⟩ <;> unfold Base half <;> rw [ite_eq_right ho] <;> push_cast <;>
        rintro (e | e) <;> linarith
  have key : ∀ i : Fin S.card, ¬ Base S.card (((i : ℕ) : ℝ) - half S.card) →
      c + α * ((i : ℕ) - half S.card) = c' + α' * ((i : ℕ) - half S.card) := by
    intro i hb
    have e1 : (f i 0 - c) / α = (i : ℕ) - half S.card := by
      rcases hc i with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h hb
      · exact h
    have e2 : (f' i 0 - c') / α' = (i : ℕ) - half S.card := by
      rcases hc' i with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h hb
      · exact h
    rw [div_eq_iff hg.1.ne'] at e1
    rw [div_eq_iff hg'.1.ne'] at e2
    have e3 : f i 0 = f' i 0 := congrFun hff i
    linarith
  have k1 := key ⟨j, by omega⟩ hb1
  have k2 := key ⟨j + 1, hj⟩ hb2
  simp only at k1 k2
  push_cast at k2
  have hα : α = α' := by linarith
  subst hα
  exact ⟨rfl, by linarith⟩

/-- What the robot sees of a grid, in grid units. -/
theorem gridFacts (h : Scene own c₀ O) (h5 : 5 ≤ O.card + 1) {α c : ℝ}
    (hg : IsGrid (O.card + 1) α c (pos own O)) :
    GridFacts (O.card + 1) (pal O) (unitView α c (own 1) O) (unit α c (own 1) own).1 := by
  rw [← h.card_pos] at hg h5 ⊢
  obtain ⟨f, hf, hfs, hm, hc⟩ := grid_order hg
  have hcol : ∀ p ∈ pos own O, ∃ i < (pos own O).card, Col (pos own O).card i ((p 0 - c) / α) := by
    intro p hp
    obtain ⟨i, rfl⟩ := hfs p hp
    exact ⟨i, i.isLt, hc i⟩
  have hQ : ∀ q ∈ unitView α c (own 1) O, ∃ z ∈ O, q = (unit α c (own 1) z.1, z.2) := by
    intro q hq
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hq
    exact ⟨z, hz, rfl⟩
  refine ⟨h5, ?_, hcol own own_mem, ?_, ?_⟩
  · intro q hq
    obtain ⟨z, hz, rfl⟩ := hQ q hq
    exact hcol z.1 (mem_pos hz)
  · intro q hq q' hq' i hi hi'
    obtain ⟨z, hz, rfl⟩ := hQ q hq
    obtain ⟨z', hz', rfl⟩ := hQ q' hq'
    obtain ⟨j, hj⟩ := hfs z.1 (mem_pos hz)
    obtain ⟨j', hj'⟩ := hfs z'.1 (mem_pos hz')
    have hi1 : Col (pos own O).card i ((z.1 0 - c) / α) := hi
    have hi2 : Col (pos own O).card i ((z'.1 0 - c) / α) := hi'
    rw [← hj] at hi1
    rw [← hj'] at hi2
    have a1 := hi1.index (hc j).near
    have a2 := hi2.index (hc j').near
    have : j = j' := Fin.ext (a1.symm.trans a2)
    rw [h.inj z hz z' hz' (by rw [← hj, ← hj', this])]
  · intro i hi
    rcases of_mem_pos (hf ⟨i, hi⟩) with e | ⟨q, hq, e⟩
    · left
      have := hc ⟨i, hi⟩
      rw [e] at this
      exact this
    · refine .inr ⟨(unit α c (own 1) q.1, q.2), Finset.mem_image_of_mem _ hq, ?_⟩
      have := hc ⟨i, hi⟩
      rw [← e] at this
      exact this

theorem unit_inj {α c v : ℝ} (hα : 0 < α) {t t' : P} (h : unit α c v t = unit α c v t') :
    t = t' := by
  have h0 := congrArg Prod.fst h
  have h1 := congrArg Prod.snd h
  simp only [unit] at h0 h1
  rw [div_left_inj' hα.ne'] at h0 h1
  exact AxisMap.ext_P (by linarith) (by linarith)

theorem unit_surj {α c v : ℝ} (hα : 0 < α) (z : ℝ × ℝ) : ∃ t : P, unit α c v t = z := by
  refine ⟨!₂[c + α * z.1, v + α * z.2], ?_⟩
  unfold unit
  ext <;> simp <;> field_simp

/-- The robot is a follower on a grid, and neither a signal nor a final phase concerns it. -/
def Waits (own : P) (O : Seen m) : Prop :=
  ∃ α c, IsGrid (O.card + 1) α c (pos own O) ∧
    Foll (O.card + 1) (unit α c (own 1) own).1 ∧
      ∀ t, ¬ FollowerStep (O.card + 1) (pal O) (unitView α c (own 1) O)
        (unit α c (own 1) own).1 t

/-- **One destination per case.**  In every configuration of distinct positions of a world of the
model, `Step` gives exactly one destination, or the robot is a follower on a grid to which no rule
applies; then `Step` gives none. -/
theorem step_existsUnique_or_waits {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : Scene own c₀ O) :
    (∃! t, Step σ own O t) ∨ (Waits own O ∧ ∀ t, ¬ Step σ own O t) := by
  have sel_l : ∀ {A : Prop} {X Y : P → Prop}, A → ((∃! t, X t) ∨ (Waits own O ∧ ∀ t, ¬ X t)) →
      ((∃! t, Sel A (X t) (Y t)) ∨ (Waits own O ∧ ∀ t, ¬ Sel A (X t) (Y t))) := by
    intro A X Y a hx
    have : ∀ t, Sel A (X t) (Y t) ↔ X t := fun t => by simp [Sel, a]
    simpa only [this] using hx
  have sel_r : ∀ {A : Prop} {X Y : P → Prop}, ¬ A → ((∃! t, Y t) ∨ (Waits own O ∧ ∀ t, ¬ Y t)) →
      ((∃! t, Sel A (X t) (Y t)) ∨ (Waits own O ∧ ∀ t, ¬ Sel A (X t) (Y t))) := by
    intro A X Y a hy
    have : ∀ t, Sel A (X t) (Y t) ↔ Y t := fun t => by simp [Sel, a]
    simpa only [this] using hy
  unfold Step
  by_cases h1 : (pal O).card ≤ 1 ∧ (AllRow own O ∨ AllCol own O)
  · exact sel_l h1 (.inl existsUnique_eq)
  refine sel_r h1 ?_
  by_cases h2 : Shared own O
  · exact sel_l h2 (.inl (spread_existsUnique hσ h))
  refine sel_r h2 ?_
  by_cases h3 : (pal O).card ≤ 1
  · exact sel_l h3 (.inl rise_existsUnique)
  refine sel_r h3 ?_
  by_cases h4 : O.card = 3
  · exact sel_l h4 (.inl (four_existsUnique h h3 h4))
  refine sel_r h4 ?_
  by_cases h5 : AllRow own O ∧ ¬ ∃ α c, Equi (O.card + 1) α c (pos own O)
  · exact sel_l h5 (.inl (line_existsUnique h h2))
  refine sel_r h5 ?_
  by_cases h6 : ∃ α c, IsGrid (O.card + 1) α c (pos own O)
  swap
  · exact sel_r h6 (.inl rise_existsUnique)
  refine sel_l h6 ?_
  obtain ⟨α, c, hg⟩ := h6
  have hn : 5 ≤ O.card + 1 := by have := h.three_le h3; omega
  have hf := gridFacts h hn hg
  have hon : ∀ t, OnGrid σ own O t ↔ GridStep σ (O.card + 1) (pal O) (unitView α c (own 1) O)
      (unit α c (own 1) own).1 (unit α c (own 1) t) := by
    intro t
    constructor
    · rintro ⟨α', c', hg', hs⟩
      have hg1 := hg
      rw [← h.card_pos] at hg1 hg' hn
      obtain ⟨rfl, rfl⟩ := grid_unique hn hg1 hg'
      exact hs
    · exact fun hs => ⟨α, c, hg, hs⟩
  simp only [hon]
  by_cases hex : ∃ z, GridStep σ (O.card + 1) (pal O) (unitView α c (own 1) O)
      (unit α c (own 1) own).1 z
  · left
    obtain ⟨z, hz⟩ := hex
    obtain ⟨t, rfl⟩ := unit_surj (c := c) (v := own 1) hg.1 z
    exact ⟨t, hz, fun t' ht' => unit_inj hg.1 (gridStep_unique hσ hf _ _ ht' hz)⟩
  · right
    push Not at hex
    have hfol : Foll (O.card + 1) (unit α c (own 1) own).1 := by
      by_contra hnf
      have hnf' := hnf
      unfold Foll at hnf'
      push Not at hnf'
      obtain ⟨b, hb, hu⟩ := hnf'
      obtain ⟨t, ht⟩ := leaderStep_exists (σ := σ) hf hb hu
      exact hex t (.inr ⟨hnf, b, hb, hu, ht⟩)
    exact ⟨⟨α, c, hg, hfol, fun t ht => hex t (.inl ⟨hfol, ht⟩)⟩, fun t => hex _⟩

/-- **At most one destination.** -/
theorem step_unique {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : Scene own c₀ O) {t t' : P}
    (ht : Step σ own O t) (ht' : Step σ own O t') : t = t' := by
  rcases step_existsUnique_or_waits hσ h with hu | ⟨-, hn⟩
  · exact hu.unique ht ht'
  · exact absurd ht (hn t)

/-- `worldDest` is the destination of the rules; it is the own position by default only for a robot
that `Waits`. -/
theorem worldDest_spec {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (h : Scene own c₀ O) :
    Step σ own O (worldDest σ own O) ∨ (Waits own O ∧ worldDest σ own O = own) := by
  rcases step_existsUnique_or_waits hσ h with ⟨t, ht, hu⟩ | ⟨hw, hn⟩
  · left; rwa [worldDest_eq ht hu]
  · refine .inr ⟨hw, ?_⟩
    have : ¬ ∃! t, Step σ own O t := fun ⟨t, ht, _⟩ => hn t ht
    rw [worldDest, dite_eq_right this]

end plane

/-! ## The two statements P2, as in the docstring of `Async/Program.lean` -/

/-- P2, first part, as stated in task 6852: distinct abscissae keep their order for ever. -/
def P2_order : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld)
  (r : SepERun (axesAt δ) program w.1 w.junk), EAdmitted (axesAt δ) w.1 r → ∀ t,
  Function.Injective (fun i => r.posAt t i 0) → ∀ t' ≥ t, ∀ i j,
    r.posAt t i 0 < r.posAt t j 0 → r.posAt t' i 0 < r.posAt t' j 0

/-- P2, second part, as stated in task 6852: no two robots ever meet. -/
def P2_collision : Prop := CollisionFree program

/-! ## The instance -/

/-- The point `(x, y)`. -/
def pt (x y : ℝ) : P := !₂[x, y]

@[simp] theorem pt_zero (x y : ℝ) : pt x y 0 = x := by simp [pt]
@[simp] theorem pt_one (x y : ℝ) : pt x y 1 = y := by simp [pt]

theorem eq_pt {p : P} {x y : ℝ} (h0 : p 0 = x) (h1 : p 1 = y) : p = pt x y :=
  AxisMap.ext_P (by simpa using h0) (by simpa using h1)

/-- Six robots: the two leaders have colour `1`, the four followers colour `0`. -/
def cexCol : Fin 6 → Fin 2 := ![1, 0, 0, 0, 0, 1]

/-- The positions with abscissae `x` and heights `y`. -/
def cexPos (x y : Fin 6 → ℝ) : Fin 6 → P := fun i => pt (x i) (y i)

/-- The abscissae of the start. -/
def startX : Fin 6 → ℝ := ![-3 - 1 / 20, -2, -1, 0, 1, 2 + 3 / 10]

/-- The heights of the start: the left leader is a little lower. -/
def startY : Fin 6 → ℝ := ![-(1 / 10), 0, 0, 0, 0, 0]

/-- The world of the counterexample. -/
def cexWorld : ColouredWorld := ⟨6, 2, cexCol, cexPos startX startY⟩

theorem strictMono6 {x : Fin 6 → ℝ} (h0 : x 0 < x 1) (h1 : x 1 < x 2) (h2 : x 2 < x 3)
    (h3 : x 3 < x 4) (h4 : x 4 < x 5) : StrictMono x := by
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem startX_mono : StrictMono startX := by
  apply strictMono6 <;> norm_num [startX, Matrix.cons_val]

theorem cexPos_inj {x y : Fin 6 → ℝ} (hx : StrictMono x) : Function.Injective (cexPos x y) :=
  fun i j h => hx.injective (by simpa [cexPos] using congrArg (fun p : P => p 0) h)

theorem cexWorld_wf : cexWorld.WellFormed :=
  ⟨by decide, cexPos_inj startX_mono, by
    show ∀ i : Fin 6, ∃ j, j ≠ i ∧ cexCol j = cexCol i
    decide⟩

/-- The world, with its conditions. -/
def cexW : SepWorld := ⟨cexWorld, cexWorld_wf⟩

/-! ## Reachable states, and the fair continuation of a finite prefix -/

/-- The event runs of the program on the instance, for the minimum move `δ`. -/
abbrev CexRun (δ : ℝ) := SepERun (axesAt δ) program cexW.1 cexW.junk

/-- The states of these runs. -/
abbrev CexState (δ : ℝ) := EState (colouredSystem (axesAt δ) 6 2) (Fin 2)

/-- The frames of the axes. -/
def FramesFine (δ : ℝ) (r : CexRun δ) : Prop :=
  ∀ t, FramesOk (framesValue (axesAt δ).frames) (r.adv t)

/-- The state `s` occurs in a run from the start with frames of the axes. -/
def Occurs (δ : ℝ) (s : CexState δ) : Prop :=
  ∃ r : CexRun δ, r.c₀ = startConf (axesAt δ) cexWorld ∧ FramesFine δ r ∧ ∃ N, r.state N = s

section generic

variable {sys : System (Fin 6)} {S : Type*} {alg : Algorithm sys S} {paths : Paths sys}

/-- The run `r` up to time `N`, then the events `e` with the choices `a`. -/
def glue (r : ERun sys alg paths) (N : ℕ) (e : ℕ → Ev 6 sys.Pos) (a : ℕ → sys.Adv) :
    ERun sys alg paths where
  c₀ := r.c₀
  ev k := if k < N then r.ev k else e (k - N)
  adv k := if k < N then r.adv k else a (k - N)

theorem glue_state (r : ERun sys alg paths) (N : ℕ) (e : ℕ → Ev 6 sys.Pos) (a : ℕ → sys.Adv) :
    ∀ k ≤ N, (glue r N e a).state k = r.state k
  | 0, _ => rfl
  | k + 1, h => by
    have hk : k < N := h
    have h1 : (glue r N e a).ev k = r.ev k := ite_eq_left hk
    have h2 : (glue r N e a).adv k = r.adv k := ite_eq_left hk
    show ((glue r N e a).state k).run _ _ ((glue r N e a).adv k) ((glue r N e a).ev k) =
      (r.state k).run _ _ (r.adv k) (r.ev k)
    rw [glue_state r N e a k hk.le, h1, h2]

theorem glue_ev (r : ERun sys alg paths) (N : ℕ) (e : ℕ → Ev 6 sys.Pos) (a : ℕ → sys.Adv)
    (u : ℕ) : (glue r N e a).ev (N + u) = e u := by
  have h : (glue r N e a).ev (N + u) = e (N + u - N) := ite_eq_right (by omega)
  rw [h, Nat.add_sub_cancel_left]

theorem glue_adv (r : ERun sys alg paths) (N : ℕ) (e : ℕ → Ev 6 sys.Pos) (a : ℕ → sys.Adv)
    (X : sys.Adv → Prop) (h : ∀ k, X (r.adv k)) (h' : ∀ k, X (a k)) (k : ℕ) :
    X ((glue r N e a).adv k) := by
  by_cases hk : k < N
  · have : (glue r N e a).adv k = r.adv k := ite_eq_left hk
    rw [this]; exact h k
  · have : (glue r N e a).adv k = a (k - N) := ite_eq_right hk
    rw [this]; exact h' _

theorem glue_succ (r : ERun sys alg paths) (N : ℕ) (e : Ev 6 sys.Pos) (a : sys.Adv) :
    (glue r N (fun _ => e) (fun _ => a)).state (N + 1) = (r.state N).run alg paths a e := by
  have h1 : (glue r N (fun _ => e) (fun _ => a)).ev N = e := ite_eq_right (lt_irrefl N)
  have h2 : (glue r N (fun _ => e) (fun _ => a)).adv N = a := ite_eq_right (lt_irrefl N)
  show ((glue r N _ _).state N).run _ _ ((glue r N _ _).adv N) ((glue r N _ _).ev N) = _
  rw [glue_state r N _ _ N le_rfl, h1, h2]

theorem run_look (s : EState sys S) (a : sys.Adv) (i : Fin 6) (h : s.phase i = .idle) :
    s.run alg paths a (.look i) =
      { s with phase := Function.update s.phase i (.looked a s.seen) } := by
  simp only [EState.run, h]

theorem run_compute (s : EState sys S) (a a' : sys.Adv) (cf : Fin 6 → sys.Pos × sys.Light)
    (i : Fin 6) (h : s.phase i = .looked a cf) :
    s.run alg paths a' (.compute i) =
      { conf := Function.update s.conf i
          (((s.conf i).1.1, paths.write (sys.look a cf i) (s.conf i).1.2
            (alg.compute (s.conf i).2 (sys.look a cf i)).2.1),
            (alg.compute (s.conf i).2 (sys.look a cf i)).1)
        phase := Function.update s.phase i
          (.moving (sys.move a cf i (alg.compute (s.conf i).2 (sys.look a cf i)).2.2)) } := by
  simp only [EState.run, h]

theorem run_look_compute (s : EState sys S) (a a' : sys.Adv) (i : Fin 6) (h : s.phase i = .idle) :
    (s.run alg paths a (.look i)).run alg paths a' (.compute i) =
      { conf := Function.update s.conf i
          (((s.conf i).1.1, paths.write (sys.look a s.seen i) (s.conf i).1.2
            (alg.compute (s.conf i).2 (sys.look a s.seen i)).2.1),
            (alg.compute (s.conf i).2 (sys.look a s.seen i)).1)
        phase := Function.update s.phase i
          (.moving (sys.move a s.seen i
            (alg.compute (s.conf i).2 (sys.look a s.seen i)).2.2)) } := by
  rw [run_look s a i h, run_compute _ a a' s.seen i (by simp)]
  simp only [Function.update_idem]

theorem run_progress (s : EState sys S) (a : sys.Adv) (i : Fin 6) (y q : sys.Pos)
    (h : s.phase i = .moving y) (hq : paths.on (s.conf i).1.1 y q) :
    s.run alg paths a (.progress i q) =
      { s with conf := Function.update s.conf i ((q, (s.conf i).1.2), (s.conf i).2) } := by
  simp only [EState.run, h, hq, ite_true]

theorem run_arrive (s : EState sys S) (a : sys.Adv) (i : Fin 6) (y : sys.Pos)
    (h : s.phase i = .moving y) :
    s.run alg paths a (.arrive i) =
      { conf := Function.update s.conf i ((y, (s.conf i).1.2), (s.conf i).2)
        phase := Function.update s.phase i .idle } := by
  simp only [EState.run, h]

/-- The fair continuation: robot after robot ends its cycle and does a complete one. -/
def tailEv {Q : Type*} (k : ℕ) : Ev 6 Q :=
  if k % 4 = 0 then .arrive ⟨k / 4 % 6, Nat.mod_lt _ (by norm_num)⟩
  else if k % 4 = 1 then .look ⟨k / 4 % 6, Nat.mod_lt _ (by norm_num)⟩
  else if k % 4 = 2 then .compute ⟨k / 4 % 6, Nat.mod_lt _ (by norm_num)⟩
  else .arrive ⟨k / 4 % 6, Nat.mod_lt _ (by norm_num)⟩

theorem glue_fair (r : ERun sys alg paths) (N : ℕ) (a : ℕ → sys.Adv) :
    (glue r N tailEv a).Fair := by
  intro i T
  have hev := glue_ev r N tailEv a
  generalize glue r N tailEv a = g at hev
  have hi : i.val < 6 := i.isLt
  obtain ⟨K, hK⟩ : ∃ K, K = 4 * (6 * T + i.val) := ⟨_, rfl⟩
  have hrob : ∀ u < 4, (⟨(K + u) / 4 % 6, Nat.mod_lt _ (by norm_num)⟩ : Fin 6) = i := fun u hu =>
    Fin.ext (by show (K + u) / 4 % 6 = i.val; omega)
  have e0 : g.ev (N + K) = .arrive i := by
    rw [hev, ← hrob 0 (by norm_num)]
    exact ite_eq_left (by omega)
  have e1 : g.ev (N + K + 1) = .look i := by
    rw [Nat.add_assoc, hev, ← hrob 1 (by norm_num)]
    exact (ite_eq_right (by omega)).trans (ite_eq_left (by omega))
  have e2 : g.ev (N + K + 2) = .compute i := by
    rw [Nat.add_assoc, hev, ← hrob 2 (by norm_num)]
    exact (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans
      (ite_eq_left (by omega)))
  have e3 : g.ev (N + K + 3) = .arrive i := by
    rw [Nat.add_assoc, hev, ← hrob 3 (by norm_num)]
    exact (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans
      (ite_eq_right (by omega)))
  have s1 : ∀ y, (g.state (N + K + 1)).phase i ≠ .moving y := by
    intro y
    show ((g.state (N + K)).run alg paths (g.adv (N + K)) (g.ev (N + K))).phase i ≠ _
    rw [e0]
    cases hp : (g.state (N + K)).phase i with
    | idle => simp [EState.run, hp]
    | looked a cf => simp [EState.run, hp]
    | moving z => simp [EState.run, hp]
  have s2 : ∃ a cf, (g.state (N + K + 2)).phase i = .looked a cf := by
    show ∃ a cf, ((g.state (N + K + 1)).run alg paths (g.adv (N + K + 1))
      (g.ev (N + K + 1))).phase i = _
    rw [e1]
    cases hp : (g.state (N + K + 1)).phase i with
    | idle => exact ⟨g.adv (N + K + 1), (g.state (N + K + 1)).seen, by simp [EState.run, hp]⟩
    | looked a cf => exact ⟨a, cf, by simp [EState.run, hp]⟩
    | moving z => exact absurd hp (s1 z)
  have s3 : ∃ y, (g.state (N + K + 3)).phase i = .moving y := by
    obtain ⟨a, cf, hp⟩ := s2
    show ∃ y, ((g.state (N + K + 2)).run alg paths (g.adv (N + K + 2))
      (g.ev (N + K + 2))).phase i = _
    rw [e2, run_compute _ a _ cf i hp]
    exact ⟨_, Function.update_self ..⟩
  exact ⟨N + K + 3, by omega, e3, s3⟩

end generic

/-- The compass frames, with the stop at the fraction `τ`. -/
def stopAdv (τ : ℝ) : PlaneAdv 6 := ⟨fun _ => compassFrame, fun _ => τ⟩

theorem stopAdv_ok (δ τ : ℝ) : FramesOk (framesValue (axesAt δ).frames) (stopAdv τ) :=
  fun _ => (framesValue (axesAt δ).frames).frames.one_mem

theorem Occurs.step {δ : ℝ} {s : CexState δ} (h : Occurs δ s) (τ : ℝ) (e : Ev 6 P) :
    Occurs δ (s.run (progAlg (axesAt δ) program 6 2 cexW.junk) (colouredPaths (axesAt δ) 6 2)
      (stopAdv τ) e) := by
  obtain ⟨r, h0, hf, N, rfl⟩ := h
  exact ⟨glue r N (fun _ => e) (fun _ => stopAdv τ), h0,
    glue_adv r N _ _ _ hf fun _ => stopAdv_ok δ τ, N + 1, glue_succ r N e (stopAdv τ)⟩

theorem occurs_admitted {δ : ℝ} {s : CexState δ} (h : Occurs δ s) :
    ∃ r : CexRun δ, EAdmitted (axesAt δ) cexW.1 r ∧ ∃ N, r.state N = s := by
  obtain ⟨r, h0, hf, N, rfl⟩ := h
  exact ⟨glue r N tailEv (fun _ => stopAdv 1), ⟨h0, glue_fair r N _,
    glue_adv r N _ _ _ hf fun _ => stopAdv_ok δ 1⟩, N, glue_state r N _ _ N le_rfl⟩

theorem Occurs.congr {δ : ℝ} {s s' : CexState δ} (h : Occurs δ s) (e : s' = s) : Occurs δ s' :=
  e ▸ h

theorem update_ext {β : Type*} {f g : Fin 6 → β} {i : Fin 6} {v : β} (h1 : f i = v)
    (h2 : ∀ j, j ≠ i → f j = g j) : f = Function.update g i v := by
  funext j
  by_cases hj : j = i
  · subst hj; rw [Function.update_self, h1]
  · rw [Function.update_of_ne hj, h2 j hj]

/-! ## The states of the counterexample -/

/-- The phase of a robot with the pending target `t`. -/
def phaseOf (δ : ℝ) : Option P → Phase (colouredSystem (axesAt δ) 6 2)
  | none => .idle
  | some y => .moving y

/-- The state with abscissae `x`, heights `y` and pending targets `t`. -/
def stateOf (δ : ℝ) (x y : Fin 6 → ℝ) (t : Fin 6 → Option P) : CexState δ :=
  ⟨fun i => ((cexPos x y i, cexCol i), cexCol i), fun i => phaseOf δ (t i)⟩

/-- The robots can be at `(x, y)` with the pending targets `t`. -/
def Reach (δ : ℝ) (x y : Fin 6 → ℝ) (t : Fin 6 → Option P) : Prop := Occurs δ (stateOf δ x y t)

/-- What robot `i` sees. -/
abbrev sees (x y : Fin 6 → ℝ) (i : Fin 6) : Seen 2 :=
  othersOf (fun j => (cexPos x y j, cexCol j)) i

theorem reach_start (δ : ℝ) : Reach δ startX startY (fun _ => none) := by
  obtain ⟨r, hr⟩ := exists_admitted (axesAt δ) program cexWorld cexW.junk (by decide)
  refine ⟨r, hr.1, hr.2.2, 0, ?_⟩
  show (⟨r.c₀, fun _ => .idle⟩ : CexState δ) = _
  rw [hr.1]
  rfl

theorem stop_eq {δ τ : ℝ} {p D q : P}
    (h : q = D ∧ τ = 1 ∨ 0 ≤ τ ∧ τ < 1 ∧ δ ≤ τ * dist p D ∧ q = p + τ • (D - p)) :
    stopPoint p D τ δ = q := by
  rcases h with ⟨rfl, rfl⟩ | ⟨h0, h1, h2, rfl⟩
  · simp [stopPoint]
  · unfold stopPoint
    rw [dite_eq_right (not_le.2 h1), dite_eq_left ⟨h0, h2⟩]

/-- *Look* and *Compute* of an idle robot. -/
theorem Reach.look {δ : ℝ} {x y : Fin 6 → ℝ} {t : Fin 6 → Option P} (h : Reach δ x y t)
    (i : Fin 6) (hi : t i = none) (τ : ℝ) {D q : P}
    (hD : worldDest 1 (cexPos x y i) (sees x y i) = D)
    (hq : q = D ∧ τ = 1 ∨ 0 ≤ τ ∧ τ < 1 ∧ δ ≤ τ * dist (cexPos x y i) D ∧
      q = cexPos x y i + τ • (D - cexPos x y i)) :
    Reach δ x y (Function.update t i (some q)) := by
  have hp : (stateOf δ x y t).phase i = .idle := by
    show phaseOf δ (t i) = _
    rw [hi]; rfl
  have h2 := (Occurs.step h τ (.look i)).step τ (.compute i)
  have hl := program_look δ (stopAdv τ) (fun j => (cexPos x y j, cexCol j)) i (stopAdv_ok δ τ)
  have hR : ((stopAdv τ).frames i).R 0 0 = 1 := by simp [stopAdv, compassFrame]
  rw [hR] at hl
  have e := run_look_compute (alg := progAlg (axesAt δ) program 6 2 cexW.junk)
    (paths := colouredPaths (axesAt δ) 6 2) _ (stopAdv τ) (stopAdv τ) i hp
  refine (h2.congr e.symm).congr (EState.ext' (update_ext rfl fun _ _ => rfl) (update_ext ?_ fun j hj => ?_))
  · show phaseOf δ (Function.update t i (some q) i) = _
    rw [Function.update_self]
    refine congrArg Phase.moving ?_
    rw [← stop_eq hq, ← hD, ← hl]
    rfl
  · show phaseOf δ (Function.update t i (some q) j) = phaseOf δ (t j)
    rw [Function.update_of_ne hj]

theorem conf_update (δ : ℝ) (x y : Fin 6 → ℝ) (t : Fin 6 → Option P) (i : Fin 6) (a b : ℝ) :
    (stateOf δ (Function.update x i a) (Function.update y i b) t).conf =
      Function.update (stateOf δ x y t).conf i
        ((pt a b, ((stateOf δ x y t).conf i).1.2), ((stateOf δ x y t).conf i).2) := by
  refine update_ext ?_ fun j hj => ?_
  · show ((pt (Function.update x i a i) (Function.update y i b i), cexCol i), cexCol i) = _
    rw [Function.update_self, Function.update_self]; rfl
  · show ((pt (Function.update x i a j) (Function.update y i b j), cexCol j), cexCol j) = _
    rw [Function.update_of_ne hj, Function.update_of_ne hj]; rfl

/-- A moving robot is seen at a point of its way. -/
theorem Reach.progress {δ : ℝ} {x y : Fin 6 → ℝ} {t : Fin 6 → Option P} (h : Reach δ x y t)
    (i : Fin 6) {z : P} (hi : t i = some z) (a b : ℝ)
    (hq : pt a b ∈ segment ℝ (cexPos x y i) z) :
    Reach δ (Function.update x i a) (Function.update y i b) t := by
  have hp : (stateOf δ x y t).phase i = .moving z := by
    show phaseOf δ (t i) = _
    rw [hi]; rfl
  have h2 := Occurs.step h 1 (.progress i (pt a b))
  have e := run_progress (alg := progAlg (axesAt δ) program 6 2 cexW.junk)
    (paths := colouredPaths (axesAt δ) 6 2) _ (stopAdv 1) i z (pt a b) hp hq
  exact (h2.congr e.symm).congr (EState.ext' (conf_update δ x y t i a b) rfl)

/-- A moving robot ends its *Move*. -/
theorem Reach.arrive {δ : ℝ} {x y : Fin 6 → ℝ} {t : Fin 6 → Option P} (h : Reach δ x y t)
    (i : Fin 6) (a b : ℝ) (hi : t i = some (pt a b)) :
    Reach δ (Function.update x i a) (Function.update y i b) (Function.update t i none) := by
  have hp : (stateOf δ x y t).phase i = .moving (pt a b) := by
    show phaseOf δ (t i) = _
    rw [hi]; rfl
  have h2 := Occurs.step h 1 (.arrive i)
  have e := run_arrive (alg := progAlg (axesAt δ) program 6 2 cexW.junk)
    (paths := colouredPaths (axesAt δ) 6 2) _ (stopAdv 1) i (pt a b) hp
  refine (h2.congr e.symm).congr (EState.ext' (conf_update δ x y t i a b) (update_ext ?_ fun j hj => ?_))
  · show phaseOf δ (Function.update t i none i) = _
    rw [Function.update_self]; rfl
  · show phaseOf δ (Function.update t i none j) = phaseOf δ (t j)
    rw [Function.update_of_ne hj]

/-! ## What a robot sees -/

section view

variable {x y : Fin 6 → ℝ}

theorem all_sees {i : Fin 6} {p : P × Fin 2 → Prop} :
    (∀ q ∈ sees x y i, p q) ↔ ∀ j, j ≠ i → p (cexPos x y j, cexCol j) := by
  simp [sees, othersOf]

theorem ex_sees {i : Fin 6} {p : P × Fin 2 → Prop} :
    (∃ q ∈ sees x y i, p q) ↔ ∃ j, j ≠ i ∧ p (cexPos x y j, cexCol j) := by
  simp [sees, othersOf]

theorem mem_pos_sees {i : Fin 6} {p : P} :
    p ∈ pos (cexPos x y i) (sees x y i) ↔ ∃ j, p = cexPos x y j := by
  unfold pos
  rw [Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro (h | ⟨q, hq, rfl⟩)
    · exact ⟨i, h⟩
    · simp only [sees, othersOf, Finset.mem_image] at hq
      obtain ⟨j, -, rfl⟩ := hq
      exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    by_cases hj : j = i
    · exact .inl (by rw [hj])
    · refine .inr ⟨(cexPos x y j, cexCol j), ?_, rfl⟩
      simp only [sees, othersOf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨j, hj, rfl⟩

theorem all_pos6 {i : Fin 6} {p : P → Prop} :
    (∀ q ∈ pos (cexPos x y i) (sees x y i), p q) ↔ ∀ j, p (cexPos x y j) := by
  simp only [mem_pos_sees, forall_exists_index, forall_eq_apply_imp_iff]

theorem ex_pos6 {i : Fin 6} {p : P → Prop} :
    (∃ q ∈ pos (cexPos x y i) (sees x y i), p q) ↔ ∃ j, p (cexPos x y j) := by
  constructor
  · rintro ⟨q, hq, h⟩
    obtain ⟨j, rfl⟩ := mem_pos_sees.1 hq
    exact ⟨j, h⟩
  · rintro ⟨j, h⟩
    exact ⟨_, mem_pos_sees.2 ⟨j, rfl⟩, h⟩

theorem pal_sees (i : Fin 6) : pal (sees x y i) = Finset.univ := by
  have key : ∀ (i : Fin 6) (c : Fin 2), ∃ j, j ≠ i ∧ cexCol j = c := by decide
  ext c
  obtain ⟨j, hj, hc⟩ := key i c
  simp only [pal, sees, othersOf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    iff_true]
  exact ⟨_, ⟨j, hj, rfl⟩, hc⟩

theorem card_sees (hx : StrictMono x) (i : Fin 6) : (sees x y i).card = 5 := by
  unfold sees othersOf
  rw [Finset.card_image_of_injective _ fun a b h => cexPos_inj hx (congrArg Prod.fst h),
    Finset.filter_ne' Finset.univ i, Finset.card_erase_of_mem (Finset.mem_univ _)]
  rfl

theorem not_shared (hx : StrictMono x) (i : Fin 6) : ¬ Shared (cexPos x y i) (sees x y i) := by
  unfold Shared
  simp only [ex_pos6]
  rintro ⟨j, k, hne, h⟩
  exact hne (by rw [hx.injective (show x j = x k by simpa [cexPos] using h)])

/-- The rules on this instance: no shared column, two colours, six robots. -/
theorem step_sees (hx : StrictMono x) (i : Fin 6) (t : P) :
    Step 1 (cexPos x y i) (sees x y i) t ↔
      Sel (AllRow (cexPos x y i) (sees x y i) ∧
          ¬ ∃ α c, Equi 6 α c (pos (cexPos x y i) (sees x y i)))
        (Line (cexPos x y i) (sees x y i) t)
        (Sel (∃ α c, IsGrid 6 α c (pos (cexPos x y i) (sees x y i)))
          (OnGrid 1 (cexPos x y i) (sees x y i) t) (Rise (cexPos x y i) (sees x y i) t)) := by
  have h2 : ¬ (Finset.univ : Finset (Fin 2)).card ≤ 1 := by decide
  unfold Step
  rw [pal_sees, card_sees hx]
  simp only [Sel, not_shared hx, h2, false_and, not_false_eq_true, true_and, false_or,
    show ¬ (5 : ℕ) = 3 by norm_num, show 5 + 1 = 6 from rfl]

/-- Robots in the order of their abscissae are on the columns in this order. -/
theorem sorted_columns (hx : StrictMono x) {i : Fin 6} {α c : ℝ} (hα : 0 < α)
    {R : ℕ → ℝ → Prop} (hR : ∀ k v, R k v → |v - ((k : ℝ) - half 6)| < 1 / 3)
    (h : ∀ k < 6, ∃ p ∈ pos (cexPos x y i) (sees x y i), R k ((p 0 - c) / α)) :
    ∀ k : Fin 6, R k ((x k - c) / α) := by
  have h' : ∀ k : Fin 6, ∃ j : Fin 6, R k ((x j - c) / α) := fun k => by
    obtain ⟨p, hp, hr⟩ := h k k.isLt
    obtain ⟨j, rfl⟩ := mem_pos_sees.1 hp
    exact ⟨j, by simpa [cexPos] using hr⟩
  choose f hf using h'
  have hm : StrictMono f := by
    intro a b hab
    have ha := abs_lt.1 (hR _ _ (hf a))
    have hb := abs_lt.1 (hR _ _ (hf b))
    have hc : ((a : ℕ) : ℝ) + 1 ≤ ((b : ℕ) : ℝ) := by exact_mod_cast hab
    have : (x (f a) - c) / α < (x (f b) - c) / α := by linarith [ha.2, hb.1]
    rw [div_lt_div_iff_of_pos_right hα] at this
    exact hx.lt_iff_lt.1 (by linarith)
  have hid : ∀ k, f k = k := by
    have l0 := Fin.lt_def.1 (hm (show (0 : Fin 6) < 1 by decide))
    have l1 := Fin.lt_def.1 (hm (show (1 : Fin 6) < 2 by decide))
    have l2 := Fin.lt_def.1 (hm (show (2 : Fin 6) < 3 by decide))
    have l3 := Fin.lt_def.1 (hm (show (3 : Fin 6) < 4 by decide))
    have l4 := Fin.lt_def.1 (hm (show (4 : Fin 6) < 5 by decide))
    have l5 := (f 5).isLt
    intro k
    apply Fin.ext
    fin_cases k
    · show (f 0).val = 0; omega
    · show (f 1).val = 1; omega
    · show (f 2).val = 2; omega
    · show (f 3).val = 3; omega
    · show (f 4).val = 4; omega
    · show (f 5).val = 5; omega
  intro k
  have := hf k
  rwa [hid k] at this

theorem half6 : half 6 = 5 / 2 := by unfold half; norm_num

theorem base6 (b : ℝ) : Base 6 b ↔ b = 5 / 2 ∨ b = -(5 / 2) := by
  unfold Base
  rw [ite_eq_right (by decide), half6]

theorem equi_gaps (hx : StrictMono x) {i : Fin 6} {α c : ℝ}
    (h : Equi 6 α c (pos (cexPos x y i) (sees x y i))) (k : Fin 6) :
    x k = c + α * (k - 5 / 2) := by
  have := sorted_columns hx h.1 (R := fun k v => v = k - half 6)
    (fun k v e => by rw [e]; norm_num) h.2 k
  rw [half6, div_eq_iff h.1.ne'] at this
  linarith

theorem grid_gaps (hx : StrictMono x) {i : Fin 6} {α c : ℝ}
    (h : IsGrid 6 α c (pos (cexPos x y i) (sees x y i))) (k : Fin 6) (h0 : k ≠ 0) (h5 : k ≠ 5) :
    x k = c + α * (k - 5 / 2) := by
  have := sorted_columns hx h.1
    (R := fun k v => Sel (Base 6 (k - half 6)) (Near v (k - half 6)) (v = k - half 6))
    (fun k v e => by
      rcases e with ⟨-, e⟩ | ⟨-, e⟩
      · exact e
      · rw [e]; norm_num) h.2 k
  rcases this with ⟨hb, -⟩ | ⟨-, e⟩
  · exfalso
    rw [base6, half6] at hb
    rcases hb with hb | hb
    · have : ((k : ℕ) : ℝ) = (5 : ℕ) := by push_cast; linarith
      exact h5 (Fin.ext (Nat.cast_injective this))
    · have : ((k : ℕ) : ℝ) = (0 : ℕ) := by push_cast; linarith
      exact h0 (Fin.ext (Nat.cast_injective this))
  · rw [half6, div_eq_iff h.1.ne'] at e
    linarith

/-! ## The cases `Line` and `Rise` -/

theorem leftOf_sees (hx : StrictMono x) (i : Fin 6) :
    leftOf (pos (cexPos x y i) (sees x y i)) (x i) = i := by
  have : (pos (cexPos x y i) (sees x y i)).filter (fun p => p 0 < x i) =
      (Finset.univ.filter (· < i)).image (cexPos x y) := by
    ext p
    simp only [Finset.mem_filter, mem_pos_sees, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, rfl⟩, h⟩
      exact ⟨j, hx.lt_iff_lt.1 (by simpa [cexPos] using h), rfl⟩
    · rintro ⟨j, h, rfl⟩
      exact ⟨⟨j, rfl⟩, by simpa [cexPos] using hx h⟩
  unfold leftOf
  rw [this, Finset.card_image_of_injective _ (cexPos_inj hx)]
  fin_cases i <;> decide

theorem rightOf_sees (hx : StrictMono x) (i : Fin 6) :
    rightOf (pos (cexPos x y i) (sees x y i)) (x i) = 5 - i := by
  have : (pos (cexPos x y i) (sees x y i)).filter (fun p => x i < p 0) =
      (Finset.univ.filter (i < ·)).image (cexPos x y) := by
    ext p
    simp only [Finset.mem_filter, mem_pos_sees, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨j, rfl⟩, h⟩
      exact ⟨j, hx.lt_iff_lt.1 (by simpa [cexPos] using h), rfl⟩
    · rintro ⟨j, h, rfl⟩
      exact ⟨⟨j, rfl⟩, by simpa [cexPos] using hx h⟩
  unfold rightOf
  rw [this, Finset.card_image_of_injective _ (cexPos_inj hx)]
  fin_cases i <;> decide

/-- **Case `Line`**: all robots on the row `0`, not equidistant, and the way to the spot `z` free. -/
theorem dest_line (hx : StrictMono x) (hy : ∀ j, y j = 0) (i : Fin 6)
    (hne : ¬ ∃ α c : ℝ, ∀ k : Fin 6, x k = c + α * (k - 5 / 2)) {z : ℝ}
    (hz : 5 * z = (5 - (i : ℕ) : ℝ) * x 0 + (i : ℕ) * x 5)
    (hl : ∀ j < i, x j < z) (hr : ∀ j > i, z < x j) :
    worldDest 1 (cexPos x y i) (sees x y i) = pt z 0 := by
  have hrow : AllRow (cexPos x y i) (sees x y i) := by
    unfold AllRow; rw [all_sees]; intro j _; simp [cexPos, hy]
  have heq : ¬ ∃ α c, Equi 6 α c (pos (cexPos x y i) (sees x y i)) := by
    rintro ⟨α, c, h⟩; exact hne ⟨α, c, equi_gaps hx h⟩
  have key : ∀ t, Step 1 (cexPos x y i) (sees x y i) t ↔ Line (cexPos x y i) (sees x y i) t := by
    intro t; rw [step_sees hx]; simp [Sel, hrow, heq]
  have hfree : ¬ ∃ q ∈ sees x y i, (q.1 0 - cexPos x y i 0) * (q.1 0 - z) ≤ 0 := by
    rw [ex_sees]
    rintro ⟨j, hj, h⟩
    simp only [cexPos, pt_zero] at h
    rcases lt_or_gt_of_ne hj with hj | hj
    · nlinarith [hx hj, hl j hj]
    · nlinarith [hx hj, hr j hj]
  have hi5 : ((5 - (i : ℕ) : ℕ) : ℝ) = 5 - (i : ℕ) := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hspot : ∀ (j k : Fin 6) (z' : ℝ),
      IsSpot (pos (cexPos x y i) (sees x y i)) (cexPos x y i) (cexPos x y j) (cexPos x y k) z' ↔
        5 * z' = (5 - (i : ℕ) : ℝ) * x j + (i : ℕ) * x k := by
    intro j k z'
    unfold IsSpot
    have e : cexPos x y i 0 = x i := by simp [cexPos]
    rw [e, leftOf_sees hx, rightOf_sees hx, hi5]
    simp only [cexPos, pt_zero]
    constructor <;> intro h <;> linarith
  refine worldDest_eq ((key _).2 ⟨by simp [cexPos, hy], ?_⟩) fun t' ht' => ?_
  · rw [ex_pos6]
    refine ⟨0, ?_⟩
    rw [ex_pos6]
    refine ⟨5, ?_, z, (hspot 0 5 z).2 hz, .inr ⟨hfree, by simp⟩⟩
    rw [all_pos6]
    intro j
    simp only [cexPos, pt_zero]
    exact ⟨hx.monotone (Fin.zero_le j), hx.monotone (Fin.le_last j)⟩
  · obtain ⟨h1, h⟩ := (key _).1 ht'
    rw [ex_pos6] at h
    obtain ⟨j, h⟩ := h
    rw [ex_pos6] at h
    obtain ⟨k, hb, z', hz', hs⟩ := h
    rw [all_pos6] at hb
    simp only [cexPos, pt_zero] at hb
    have hj : x j = x 0 := le_antisymm (hb 0).1 (hx.monotone (Fin.zero_le j))
    have hk : x k = x 5 := le_antisymm (hx.monotone (Fin.le_last k)) (hb 5).2
    rw [hspot, hj, hk, ← hz] at hz'
    have hzz : z' = z := by linarith
    subst hzz
    rcases hs with ⟨hf, -⟩ | ⟨-, e⟩
    · exact absurd hf hfree
    · exact eq_pt e (by rw [h1]; simp [cexPos, hy])

/-- **Case `Rise`**: a robot below the row `0`, the abscissae on no grid. -/
theorem dest_rise (hx : StrictMono x) (i j0 : Fin 6) (hi : y i < 0) (hj0 : y j0 = 0)
    (hy : ∀ j, y j ≤ 0)
    (hne : ¬ ∃ α c : ℝ, ∀ k : Fin 6, k ≠ 0 → k ≠ 5 → x k = c + α * (k - 5 / 2)) :
    worldDest 1 (cexPos x y i) (sees x y i) = pt (x i) 0 := by
  have hrow : ¬ AllRow (cexPos x y i) (sees x y i) := by
    unfold AllRow; rw [all_sees]; intro h
    have := h j0 (by rintro rfl; linarith)
    simp only [cexPos, pt_one] at this
    linarith
  have hg : ¬ ∃ α c, IsGrid 6 α c (pos (cexPos x y i) (sees x y i)) := by
    rintro ⟨α, c, h⟩; exact hne ⟨α, c, grid_gaps hx h⟩
  have key : ∀ t, Step 1 (cexPos x y i) (sees x y i) t ↔ Rise (cexPos x y i) (sees x y i) t := by
    intro t; rw [step_sees hx]; simp [Sel, hrow, hg]
  refine worldDest_eq ((key _).2 ⟨by simp [cexPos], ?_, ?_⟩) fun t' ht' => ?_
  · rw [ex_pos6]; exact ⟨j0, by simp [cexPos, hj0]⟩
  · rw [all_pos6]; intro j; simpa [cexPos] using hy j
  · obtain ⟨h0, h1, h2⟩ := (key _).1 ht'
    rw [ex_pos6] at h1
    rw [all_pos6] at h2
    obtain ⟨j, h1⟩ := h1
    have h3 := h2 j0
    simp only [cexPos, pt_one] at h1 h3
    exact eq_pt (by simpa [cexPos] using h0) (le_antisymm (h1 ▸ hy j) (hj0 ▸ h3))

end view

/-! ## The case of the signalling phase, in grid units -/

/-- The other robots, seen by a leader in its own height `0`: the followers on the row `h`, the
other leader at `(u', h')`. -/
def gridQ (h u' h' : ℝ) : GridView 2 :=
  {((-(3 / 2), h), 0), ((-(1 / 2), h), 0), ((1 / 2, h), 0), ((3 / 2, h), 0), ((u', h'), 1)}

theorem all_gridQ {h u' h' : ℝ} {p : (ℝ × ℝ) × Fin 2 → Prop} :
    (∀ q ∈ gridQ h u' h', p q) ↔ p ((-(3 / 2), h), 0) ∧ p ((-(1 / 2), h), 0) ∧
      p ((1 / 2, h), 0) ∧ p ((3 / 2, h), 0) ∧ p ((u', h'), 1) := by
  simp only [gridQ, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]

theorem ex_gridQ {h u' h' : ℝ} {p : (ℝ × ℝ) × Fin 2 → Prop} :
    (∃ q ∈ gridQ h u' h', p q) ↔ p ((-(3 / 2), h), 0) ∨ p ((-(1 / 2), h), 0) ∨
      p ((1 / 2, h), 0) ∨ p ((3 / 2, h), 0) ∨ p ((u', h'), 1) := by
  simp only [gridQ, Finset.exists_mem_insert, Finset.mem_singleton, exists_eq_left]

theorem foll6 (u : ℝ) : Foll 6 u ↔ 1 / 3 ≤ |u - 5 / 2| ∧ 1 / 3 ≤ |u + 5 / 2| := by
  unfold Foll Near
  simp only [base6, not_lt]
  constructor
  · intro h
    refine ⟨h _ (.inl rfl), ?_⟩
    have := h _ (.inr rfl)
    rwa [sub_neg_eq_add] at this
  · rintro ⟨h1, h2⟩ b (rfl | rfl)
    · exact h1
    · rwa [sub_neg_eq_add]

theorem foll_a : Foll 6 (-(3 / 2)) := by rw [foll6]; constructor <;> norm_num [abs_le, le_abs]
theorem foll_b : Foll 6 (-(1 / 2)) := by rw [foll6]; constructor <;> norm_num [abs_le, le_abs]
theorem foll_c : Foll 6 (1 / 2) := by rw [foll6]; constructor <;> norm_num [abs_le, le_abs]
theorem foll_d : Foll 6 (3 / 2) := by rw [foll6]; constructor <;> norm_num [abs_le, le_abs]

theorem not_foll {b u : ℝ} (hb : Base 6 b) (h : Near u b) : ¬ Foll 6 u := fun hf => hf b hb h

theorem rk0 : rk (Finset.univ : Finset (Fin 2)) 0 = 1 := by unfold rk; decide

/-- An angle of a follower that the leader serves is less than a right angle. -/
theorem ang_lt {b u : ℝ} {k : ℕ} (hb : Base 6 b) (ho : Own b u) (hf : Foll 6 u) (hk : k ≤ 2)
    (h1 : 1 ≤ k) (hu : u = -(3 / 2) ∨ u = -(1 / 2) ∨ u = 1 / 2 ∨ u = 3 / 2) :
    (u - b) * b < 0 ∧ 0 < ang 6 2 b u k ∧ ang 6 2 b u k < Real.pi / 2 := by
  have hp := Real.pi_pos
  have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  have h1' : (1 : ℝ) ≤ k := by exact_mod_cast h1
  have key : (u - b) * b < 0 ∧ 1 ≤ |u - b| ∧ |u - b| ≤ 2 := by
    unfold Own at ho
    rw [base6] at hb
    rcases hb with rfl | rfl <;> rcases hu with rfl | rfl | rfl | rfl <;>
      first
        | (exfalso; norm_num at ho; done)
        | (clear ho; norm_num [abs_of_nonneg, abs_of_neg])
  refine ⟨key.1, ?_, ?_⟩
  · unfold ang
    have : 0 < (|u - b| - 1) * ((2 : ℕ) : ℝ) + k := by push_cast; linarith [key.2.1]
    positivity
  · unfold ang
    have : (|u - b| - 1) * ((2 : ℕ) : ℝ) + k ≤ 4 := by push_cast; linarith [key.2.2]
    calc _ ≤ 4 * (Real.pi / (((6 : ℕ) : ℝ) * ((2 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right this (by positivity)
      _ < Real.pi / 2 := by push_cast; linarith

/-- Signal points are inside the base; so a leader at its base or outside gives no signal. -/
theorem not_active {h u' h' b : ℝ} {l : ℝ × ℝ} {Ξ : ℝ} (hb : Base 6 b) (hu' : ¬ Foll 6 u')
    (hl : 0 ≤ (l.1 - b) * b) : ¬ ActiveAt 6 Finset.univ (gridQ h u' h') b l Ξ := by
  unfold ActiveAt
  have key : ∀ u : ℝ, (u = -(3 / 2) ∨ u = -(1 / 2) ∨ u = 1 / 2 ∨ u = 3 / 2) → ∀ v k,
      ¬ Signals 6 Finset.univ (gridQ h u' h') b l Ξ (u, v) k := by
    rintro u hu v k ⟨e, h1, h2, ho, hf, -⟩
    have h2' : k ≤ 2 := h2
    obtain ⟨hs, ha0, ha1⟩ := ang_lt hb ho hf h2' h1 hu
    have hc : 0 < Real.cos (ang 6 2 b u k) := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha1⟩
    have e1 : l.1 - b = Real.sign (u - b) * (Real.cos (ang 6 2 b u k) / 3) := by
      rw [e]; simp [sig]
    rw [e1] at hl
    have : Real.sign (u - b) * b < 0 := by
      rcases lt_trichotomy (u - b) 0 with hn | hn | hn
      · rw [Real.sign_of_neg hn]; nlinarith
      · rw [hn] at hs; norm_num at hs
      · rw [Real.sign_of_pos hn]; nlinarith
    nlinarith
  rw [ex_gridQ]
  rintro (⟨k, hk, -⟩ | ⟨k, hk, -⟩ | ⟨k, hk, -⟩ | ⟨k, hk, -⟩ | ⟨k, hk, -⟩)
  · exact key _ (.inl rfl) _ _ hk
  · exact key _ (.inr (.inl rfl)) _ _ hk
  · exact key _ (.inr (.inr (.inl rfl))) _ _ hk
  · exact key _ (.inr (.inr (.inr rfl))) _ _ hk
  · exact hu' hk.2.2.2.2.1

theorem base_other {b b' : ℝ} (hb : Base 6 b) (hb' : Base 6 b') (hne : b' ≠ b) : b' = -b := by
  rw [base6] at hb hb'
  rcases hb with rfl | rfl <;> rcases hb' with rfl | rfl <;>
    first | exact absurd rfl hne | norm_num

/-- **The signalling phase on a clean row**: a leader at its base or outside of it, in the half disc
below the row `h` of the followers, with the other leader in the same position, follows
`SignalStep` with the row `h`. -/
theorem leader_service {h u u' h' b : ℝ} {t : ℝ × ℝ} (hb : Base 6 b) (h0 : 0 ≤ h) (hh' : h' ≤ h)
    (hn : Near u b) (hn' : Near u' (-b))
    (hd : |u - b| ^ 2 + (0 - h) ^ 2 ≤ (1 / 3) ^ 2)
    (hd' : |u' - -b| ^ 2 + (h' - h) ^ 2 ≤ (1 / 3) ^ 2)
    (ho : 0 ≤ (u - b) * b) (ho' : 0 ≤ (u' - -b) * -b)
    (he : u = b → 0 = h) (he' : u' = -b → h' = h) :
    GridStep 1 6 Finset.univ (gridQ h u' h') u t ↔
      SignalStep 1 6 Finset.univ (gridQ h u' h') b u h t := by
  have hb' : Base 6 (-b) := (base_neg 6 b).2 hb
  have hf : ¬ Foll 6 u := not_foll hb hn
  have hf' : ¬ Foll 6 u' := not_foll hb' hn'
  have hbb : -b ≠ b := by
    rw [base6] at hb; rcases hb with rfl | rfl <;> norm_num
  have hact : ∀ Ξ, ¬ ActiveAt 6 Finset.univ (gridQ h u' h') b (u, 0) Ξ := fun Ξ =>
    not_active hb hf' ho
  have hoth : ∀ Ξ, ¬ OtherActive 6 Finset.univ (gridQ h u' h') b Ξ := by
    rintro Ξ ⟨b', hb1, hne, l, hl, hnl, ha⟩
    have hbe : b' = -b := base_other hb hb1 hne
    subst hbe
    have hl' : l = ((u', h'), 1) := by
      have key : ∀ q ∈ gridQ h u' h', Near q.1.1 (-b) → q = ((u', h'), 1) := by
        rw [all_gridQ]
        exact ⟨fun h => absurd h (foll_a _ hb'), fun h => absurd h (foll_b _ hb'),
          fun h => absurd h (foll_c _ hb'), fun h => absurd h (foll_d _ hb'), fun _ => rfl⟩
      exact key l hl hnl
    subst hl'
    exact not_active hb' hf' ho' ha
  have hgood : ∀ b', ∀ q ∈ gridQ h u' h', Foll 6 q.1.1 → Own b' q.1.1 →
      Good Finset.univ h q := by
    intro b'
    rw [all_gridQ]
    exact ⟨fun _ _ => .inl rfl, fun _ _ => .inl rfl, fun _ _ => .inl rfl, fun _ _ => .inl rfl,
      fun h => absurd h hf'⟩
  have hserv : Service 6 Finset.univ (gridQ h u' h') b u h := by
    refine ⟨⟨hgood b, h0, hd, he⟩, .inr ⟨fun ⟨Ξ, h⟩ => hoth Ξ h, ?_, ?_⟩⟩
    · intro b' hb1 hne l hl hnl
      have hbe : b' = -b := base_other hb hb1 hne
      subst hbe
      have key : ∀ q ∈ gridQ h u' h', Near q.1.1 (-b) → q = ((u', h'), 1) := by
        rw [all_gridQ]
        exact ⟨fun h => absurd h (foll_a _ hb'), fun h => absurd h (foll_b _ hb'),
          fun h => absurd h (foll_c _ hb'), fun h => absurd h (foll_d _ hb'), fun _ => rfl⟩
      rw [key l hl hnl]
      exact ⟨hgood _, hh', hd', he'⟩
    · rw [ex_gridQ]
      refine .inl ⟨foll_a, ?_⟩
      show ¬ h = row h (rk Finset.univ 0)
      rw [rk0]; unfold row; push_cast; intro e; linarith
  have huni : ∀ Ξ, Service 6 Finset.univ (gridQ h u' h') b u Ξ → Ξ = h := by
    rintro Ξ ⟨⟨hg, h1, h2, -⟩, -⟩
    have h1' : (0 : ℝ) ≤ Ξ := h1
    have h2' : |u - b| ^ 2 + (0 - Ξ) ^ 2 ≤ (1 / 3) ^ 2 := h2
    have hΞ : Ξ ≤ 1 / 3 := by nlinarith [sq_nonneg |u - b|]
    rw [all_gridQ] at hg
    have hor : Good Finset.univ Ξ ((((-(3 / 2) : ℝ), h), 0) : (ℝ × ℝ) × Fin 2) ∨
        Good Finset.univ Ξ ((((3 / 2 : ℝ), h), 0) : (ℝ × ℝ) × Fin 2) := by
      rw [base6] at hb
      rcases hb with rfl | rfl
      · exact .inr (hg.2.2.2.1 foll_d (by unfold Own; norm_num))
      · exact .inl (hg.1 foll_a (by unfold Own; norm_num))
    have hor' : h = Ξ ∨ h = row Ξ (rk (Finset.univ : Finset (Fin 2)) 0) := by
      rcases hor with h | h <;> exact h
    rcases hor' with e | e
    · exact e.symm
    · rw [rk0] at e; unfold row at e; push_cast at e; linarith
  unfold GridStep
  constructor
  · rintro (⟨h1, -⟩ | ⟨-, b', hb1, hnb, hs⟩)
    · exact absurd h1 hf
    · obtain rfl := (base_unique (by norm_num) hb hb1 hn hnb).symm
      rcases hs with ⟨⟨Ξ, h1⟩, -⟩ | ⟨-, hs⟩
      · exact absurd h1 (hact Ξ)
      · rcases hs with ⟨-, Ξ, h1, h2⟩ | ⟨h1, -⟩
        · rwa [huni Ξ h1] at h2
        · exact absurd ⟨h, hserv⟩ h1
  · intro hs
    exact .inr ⟨hf, b, hb, hn, .inr ⟨fun ⟨Ξ, h1⟩ => hact Ξ h1, .inl ⟨⟨h, hserv⟩, h, hserv, hs⟩⟩⟩

/-- A leader outside its base returns to the base. -/
theorem signal_return {h u u' h' b : ℝ} {t : ℝ × ℝ} (hb : Base 6 b) (hf' : ¬ Foll 6 u')
    (ho : 0 < (u - b) * b) :
    SignalStep 1 6 Finset.univ (gridQ h u' h') b u h t ↔ t = (b, h) := by
  have hne : u ≠ b := by rintro rfl; norm_num at ho
  have hray : ¬ ∃ q ∈ gridQ h u' h', Todo 6 Finset.univ b h q ∧ OnRay 6 Finset.univ b u h q := by
    have key : ∀ w : ℝ, (w = -(3 / 2) ∨ w = -(1 / 2) ∨ w = 1 / 2 ∨ w = 3 / 2) →
        ¬ (Todo 6 Finset.univ b h ((w, h), (0 : Fin 2)) ∧
          OnRay 6 Finset.univ b u h ((w, h), (0 : Fin 2))) := by
      rintro w hw ⟨⟨hfw, how, -⟩, s, hs, e, -⟩
      obtain ⟨hsg, ha0, ha1⟩ := ang_lt (k := 1) hb how hfw (by norm_num) le_rfl hw
      have hc : 0 < Real.cos (ang 6 2 b w 1) := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha1⟩
      have e1 : u - b = s * (Real.sign (w - b) * (Real.cos (ang 6 2 b w 1) / 3)) := by
        rw [e]; unfold sigOf; rw [rk0]; simp [sig]
      have : Real.sign (w - b) * b < 0 := by
        rcases lt_trichotomy (w - b) 0 with hn | hn | hn
        · rw [Real.sign_of_neg hn]; simp only [] at hsg; nlinarith
        · simp only [] at hsg; rw [hn] at hsg; norm_num at hsg
        · rw [Real.sign_of_pos hn]; simp only [] at hsg; nlinarith
      have hpos : 0 < s * (Real.cos (ang 6 2 b w 1) / 3) := by positivity
      rw [e1] at ho
      nlinarith
    rw [ex_gridQ]
    rintro (h | h | h | h | h)
    · exact key _ (.inl rfl) h
    · exact key _ (.inr (.inl rfl)) h
    · exact key _ (.inr (.inr (.inl rfl))) h
    · exact key _ (.inr (.inr (.inr rfl))) h
    · exact hf' h.1.1
  unfold SignalStep Sel
  simp only [hne, false_and, not_false_eq_true, true_and, false_or, hray]

/-- A leader at its base signals to the robot next to it. -/
theorem signal_first {u' h' b : ℝ} {t : ℝ × ℝ} (hb : Base 6 b) (hf' : ¬ Foll 6 u') :
    SignalStep 1 6 Finset.univ (gridQ 0 u' h') b b 0 t ↔
      t = (b - Real.sign b * (Real.cos (Real.pi / 12) / 3), -(Real.sin (Real.pi / 12) / 3)) := by
  have hnr : ∀ w : ℝ, ¬ Right Finset.univ 0 ((w, (0 : ℝ)), (0 : Fin 2)) := by
    intro w
    show ¬ (0 : ℝ) = row 0 (rk Finset.univ 0)
    rw [rk0]; unfold row; norm_num
  have hang : ∀ w : ℝ, |w - b| = 1 → ang 6 2 b w 1 = Real.pi / 12 := by
    intro w hw; unfold ang; rw [hw]; push_cast; ring
  have hcard : (Finset.univ : Finset (Fin 2)).card = 2 := rfl
  unfold SignalStep Sel
  simp only [true_and, not_true_eq_false, false_and, or_false, and_self]
  rw [base6] at hb
  rcases hb with rfl | rfl
  · have hT : Todo 6 Finset.univ (5 / 2) 0 (((3 / 2 : ℝ), (0 : ℝ)), (0 : Fin 2)) :=
      ⟨foll_d, by unfold Own; norm_num, hnr _⟩
    have hs : sigOf 6 Finset.univ (5 / 2) 0 (((3 / 2 : ℝ), (0 : ℝ)), (0 : Fin 2)) =
        (5 / 2 - Real.sign (5 / 2) * (Real.cos (Real.pi / 12) / 3),
          -(Real.sin (Real.pi / 12) / 3)) := by
      unfold sigOf sig
      rw [rk0, hcard, hang _ (by norm_num [abs_of_neg]), Real.sign_of_neg (by norm_num),
        Real.sign_of_pos (by norm_num)]
      ext
      · simp; ring
      · simp
    have hex : ∃ q ∈ gridQ 0 u' h', Todo 6 Finset.univ (5 / 2) 0 q := by
      rw [ex_gridQ]; exact .inr (.inr (.inr (.inl hT)))
    simp only [hex, not_true_eq_false, false_and, or_false, true_and]
    constructor
    · rintro ⟨q, hq, hq1, hq2, rfl⟩
      rw [← hs]
      rw [all_gridQ] at hq2
      have hbf := hq2.2.2.2.1 hT
      have key : ∀ q ∈ gridQ 0 u' h', Todo 6 Finset.univ (5 / 2) 0 q →
          Before 1 (5 / 2) q (((3 / 2 : ℝ), (0 : ℝ)), (0 : Fin 2)) →
          q = (((3 / 2 : ℝ), (0 : ℝ)), (0 : Fin 2)) := by
        rw [all_gridQ]
        refine ⟨fun h => ?_, fun h => ?_, fun _ h => ?_, fun _ _ => rfl, fun h => ?_⟩
        · have := h.2.1; unfold Own at this; norm_num at this
        · have := h.2.1; unfold Own at this; norm_num at this
        · unfold Before at h; norm_num [abs_of_neg] at h
        · exact absurd h.1 hf'
      rw [key q hq hq1 hbf]
    · rintro rfl
      refine ⟨_, ?_, hT, ?_, hs.symm⟩
      · simp [gridQ]
      · rw [all_gridQ]
        refine ⟨fun h => ?_, fun h => ?_, fun _ => ?_, fun _ => ?_, fun h => ?_⟩
        · have := h.2.1; unfold Own at this; norm_num at this
        · have := h.2.1; unfold Own at this; norm_num at this
        · left; norm_num [abs_of_neg]
        · right; exact ⟨rfl, le_rfl⟩
        · exact absurd h.1 hf'
  · have hT : Todo 6 Finset.univ (-(5 / 2)) 0 (((-(3 / 2) : ℝ), (0 : ℝ)), (0 : Fin 2)) :=
      ⟨foll_a, by unfold Own; norm_num, hnr _⟩
    have hs : sigOf 6 Finset.univ (-(5 / 2)) 0 (((-(3 / 2) : ℝ), (0 : ℝ)), (0 : Fin 2)) =
        (-(5 / 2) - Real.sign (-(5 / 2)) * (Real.cos (Real.pi / 12) / 3),
          -(Real.sin (Real.pi / 12) / 3)) := by
      unfold sigOf sig
      rw [rk0, hcard, hang _ (by norm_num [abs_of_pos]), Real.sign_of_pos (by norm_num),
        Real.sign_of_neg (by norm_num)]
      ext <;> simp
    have hex : ∃ q ∈ gridQ 0 u' h', Todo 6 Finset.univ (-(5 / 2)) 0 q := by
      rw [ex_gridQ]; exact .inl hT
    simp only [hex, not_true_eq_false, false_and, or_false, true_and]
    constructor
    · rintro ⟨q, hq, hq1, hq2, rfl⟩
      rw [← hs]
      rw [all_gridQ] at hq2
      have hbf := hq2.1 hT
      have key : ∀ q ∈ gridQ 0 u' h', Todo 6 Finset.univ (-(5 / 2)) 0 q →
          Before 1 (-(5 / 2)) q (((-(3 / 2) : ℝ), (0 : ℝ)), (0 : Fin 2)) →
          q = (((-(3 / 2) : ℝ), (0 : ℝ)), (0 : Fin 2)) := by
        rw [all_gridQ]
        refine ⟨fun _ _ => rfl, fun _ h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
        · unfold Before at h; norm_num [abs_of_pos] at h
        · have := h.2.1; unfold Own at this; norm_num at this
        · have := h.2.1; unfold Own at this; norm_num at this
        · exact absurd h.1 hf'
      rw [key q hq hq1 hbf]
    · rintro rfl
      refine ⟨_, ?_, hT, ?_, hs.symm⟩
      · simp [gridQ]
      · rw [all_gridQ]
        refine ⟨fun _ => ?_, fun _ => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
        · right; exact ⟨rfl, le_rfl⟩
        · left; norm_num [abs_of_pos]
        · have := h.2.1; unfold Own at this; norm_num at this
        · have := h.2.1; unfold Own at this; norm_num at this
        · exact absurd h.1 hf'

/-! ## The leaders' looks in the plane -/

/-- The followers are on the columns `s - 2a, …, s + a` of the row `0`, the leaders less than `a/3`
from the end columns `s - 3a` and `s + 2a`. -/
structure Rowed (x y : Fin 6 → ℝ) (s a : ℝ) : Prop where
  ha : 0 < a
  h1 : x 1 = s - 2 * a
  h2 : x 2 = s - a
  h3 : x 3 = s
  h4 : x 4 = s + a
  n0 : Near ((x 0 - (s - a / 2)) / a) (-(5 / 2))
  n5 : Near ((x 5 - (s - a / 2)) / a) (5 / 2)
  y1 : y 1 = 0
  y2 : y 2 = 0
  y3 : y 3 = 0
  y4 : y 4 = 0

namespace Rowed

variable {x y : Fin 6 → ℝ} {s a : ℝ}

theorem mono (h : Rowed x y s a) : StrictMono x := by
  have ha := h.ha
  have n0 := (abs_lt.1 h.n0).2
  have n5 := (abs_lt.1 h.n5).1
  have e0 : (x 0 - (s - a / 2)) / a < -2 := by linarith
  have e5 : 2 < (x 5 - (s - a / 2)) / a := by linarith
  rw [div_lt_iff₀ ha] at e0
  rw [lt_div_iff₀ ha] at e5
  refine strictMono6 ?_ ?_ ?_ ?_ ?_
  · rw [h.h1]; linarith
  · rw [h.h1, h.h2]; linarith
  · rw [h.h2, h.h3]; linarith
  · rw [h.h3, h.h4]; linarith
  · rw [h.h4]; linarith

theorem isGrid (h : Rowed x y s a) (i : Fin 6) :
    IsGrid 6 a (s - a / 2) (pos (cexPos x y i) (sees x y i)) := by
  have ha := h.ha
  refine ⟨ha, fun k hk => ?_⟩
  rw [ex_pos6]
  refine ⟨⟨k, hk⟩, ?_⟩
  have e : cexPos x y ⟨k, hk⟩ 0 = x ⟨k, hk⟩ := by simp [cexPos]
  rw [e, half6]
  have hin : ∀ (j : Fin 6), j ≠ 0 → j ≠ 5 → x j = s + ((j : ℕ) - 3) * a →
      Sel (Base 6 ((j : ℕ) - 5 / 2)) (Near ((x j - (s - a / 2)) / a) ((j : ℕ) - 5 / 2))
        ((x j - (s - a / 2)) / a = (j : ℕ) - 5 / 2) := by
    intro j j0 j5 hj
    refine .inr ⟨?_, ?_⟩
    · rw [base6]
      rintro (hb | hb)
      · have : ((j : ℕ) : ℝ) = (5 : ℕ) := by push_cast; linarith
        exact j5 (Fin.ext (Nat.cast_injective this))
      · have : ((j : ℕ) : ℝ) = (0 : ℕ) := by push_cast; linarith
        exact j0 (Fin.ext (Nat.cast_injective this))
    · rw [div_eq_iff ha.ne', hj]; ring
  interval_cases k
  · refine .inl ⟨(base6 _).2 (.inr (by norm_num)), ?_⟩
    have := h.n0
    simpa using this
  · exact hin 1 (by decide) (by decide) (by rw [h.h1]; norm_num; ring)
  · exact hin 2 (by decide) (by decide) (by rw [h.h2]; norm_num; ring)
  · exact hin 3 (by decide) (by decide) (by rw [h.h3]; norm_num)
  · exact hin 4 (by decide) (by decide) (by rw [h.h4]; norm_num)
  · refine .inl ⟨(base6 _).2 (.inl (by norm_num)), ?_⟩
    have := h.n5
    have e' : (((5 : ℕ) : ℝ) - 5 / 2) = 5 / 2 := by norm_num
    rw [e']
    exact this

theorem grid_unique (h : Rowed x y s a) {i : Fin 6} {α c : ℝ}
    (hg : IsGrid 6 α c (pos (cexPos x y i) (sees x y i))) : α = a ∧ c = s - a / 2 := by
  have e1 := grid_gaps h.mono hg 1 (by decide) (by decide)
  have e2 := grid_gaps h.mono hg 2 (by decide) (by decide)
  rw [h.h1] at e1
  rw [h.h2] at e2
  norm_num at e1 e2
  constructor <;> linarith

/-- On the grid, a robot that does not see a row to equalise follows `GridStep`. -/
theorem step_iff (h : Rowed x y s a) (i : Fin 6)
    (hrow : ¬ AllRow (cexPos x y i) (sees x y i) ∨
      ∃ α c, Equi 6 α c (pos (cexPos x y i) (sees x y i))) (t : P) :
    Step 1 (cexPos x y i) (sees x y i) t ↔
      GridStep 1 6 Finset.univ (unitView a (s - a / 2) (y i) (sees x y i))
        ((x i - (s - a / 2)) / a) (unit a (s - a / 2) (y i) t) := by
  have h1 : ¬ (AllRow (cexPos x y i) (sees x y i) ∧
      ¬ ∃ α c, Equi 6 α c (pos (cexPos x y i) (sees x y i))) := by
    rintro ⟨e, e'⟩
    exact hrow.elim (fun f => f e) e'
  have ex : ∃ α c, IsGrid 6 α c (pos (cexPos x y i) (sees x y i)) := ⟨_, _, h.isGrid i⟩
  have hy : cexPos x y i 1 = y i := by simp [cexPos]
  have hu : (unit a (s - a / 2) (y i) (cexPos x y i)).1 = (x i - (s - a / 2)) / a := by
    simp [unit, cexPos]
  rw [step_sees h.mono]
  unfold Sel
  simp only [h1, false_and, not_false_eq_true, true_and, false_or, ex, not_true_eq_false, or_false]
  unfold OnGrid
  rw [card_sees h.mono, pal_sees, hy]
  constructor
  · rintro ⟨α, c, hg, hs⟩
    obtain ⟨rfl, rfl⟩ := h.grid_unique hg
    rwa [hu] at hs
  · intro hs
    exact ⟨_, _, h.isGrid i, by rwa [hu]⟩

theorem unit_foll (h : Rowed x y s a) (v : ℝ) (j : Fin 6) (k : ℝ) (hx : x j = s + (k - 3) * a)
    (hy : y j = 0) : unit a (s - a / 2) v (cexPos x y j) = (k - 5 / 2, -v / a) := by
  have := h.ha.ne'
  unfold unit
  ext
  · simp only [cexPos, pt_zero, hx]; field_simp; ring
  · simp only [cexPos, pt_one, hy]; ring

theorem view0 (h : Rowed x y s a) : unitView a (s - a / 2) (y 0) (sees x y 0) =
    gridQ (-y 0 / a) ((x 5 - (s - a / 2)) / a) ((y 5 - y 0) / a) := by
  have e1 := h.unit_foll (y 0) 1 1 (by rw [h.h1]; ring) h.y1
  have e2 := h.unit_foll (y 0) 2 2 (by rw [h.h2]; ring) h.y2
  have e3 := h.unit_foll (y 0) 3 3 (by rw [h.h3]; ring) h.y3
  have e4 := h.unit_foll (y 0) 4 4 (by rw [h.h4]; ring) h.y4
  have e5 : unit a (s - a / 2) (y 0) (cexPos x y 5) =
      ((x 5 - (s - a / 2)) / a, (y 5 - y 0) / a) := by simp [unit, cexPos]
  have hf : (Finset.univ.filter (· ≠ (0 : Fin 6))) = {1, 2, 3, 4, 5} := by
    ext j; fin_cases j <;> simp
  unfold unitView sees othersOf gridQ
  rw [hf]
  simp only [Finset.image_insert, Finset.image_singleton, Prod.map, id, e1, e2, e3, e4, e5]
  norm_num [cexCol, Matrix.cons_val]

theorem view5 (h : Rowed x y s a) : unitView a (s - a / 2) (y 5) (sees x y 5) =
    gridQ (-y 5 / a) ((x 0 - (s - a / 2)) / a) ((y 0 - y 5) / a) := by
  have e1 := h.unit_foll (y 5) 1 1 (by rw [h.h1]; ring) h.y1
  have e2 := h.unit_foll (y 5) 2 2 (by rw [h.h2]; ring) h.y2
  have e3 := h.unit_foll (y 5) 3 3 (by rw [h.h3]; ring) h.y3
  have e4 := h.unit_foll (y 5) 4 4 (by rw [h.h4]; ring) h.y4
  have e0 : unit a (s - a / 2) (y 5) (cexPos x y 0) =
      ((x 0 - (s - a / 2)) / a, (y 0 - y 5) / a) := by simp [unit, cexPos]
  have hf : (Finset.univ.filter (· ≠ (5 : Fin 6))) = {1, 2, 3, 4, 0} := by
    ext j; fin_cases j <;> simp
  unfold unitView sees othersOf gridQ
  rw [hf]
  simp only [Finset.image_insert, Finset.image_singleton, Prod.map, id, e1, e2, e3, e4, e0]
  norm_num [cexCol, Matrix.cons_val]

end Rowed

/-- The destination, when the rules allow exactly the point `(p, q)` in grid units. -/
theorem dest_of_unit {a c v p q : ℝ} (ha : 0 < a) {own : P} {O : Seen 2}
    (h : ∀ t, Step 1 own O t ↔ unit a c v t = (p, q)) :
    worldDest 1 own O = pt (c + a * p) (v + a * q) := by
  have ha' := ha.ne'
  refine worldDest_eq ((h _).2 ?_) fun t' ht' => ?_
  · unfold unit; ext <;> simp <;> field_simp
  · have e := (h _).1 ht'
    unfold unit at e
    have e0 := congrArg Prod.fst e
    have e1 := congrArg Prod.snd e
    simp only at e0 e1
    rw [div_eq_iff ha'] at e0 e1
    exact eq_pt (by linarith) (by linarith)

/-! ### The first two looks -/

theorem start_rowed : Rowed startX startY 0 1 where
  ha := one_pos
  h1 := by norm_num [startX, Matrix.cons_val]
  h2 := by norm_num [startX, Matrix.cons_val]
  h3 := by norm_num [startX, Matrix.cons_val]
  h4 := by norm_num [startX, Matrix.cons_val]
  n0 := by unfold Near; norm_num [startX, Matrix.cons_val, abs_lt]
  n5 := by unfold Near; norm_num [startX, Matrix.cons_val, abs_lt]
  y1 := by norm_num [startY, Matrix.cons_val]
  y2 := by norm_num [startY, Matrix.cons_val]
  y3 := by norm_num [startY, Matrix.cons_val]
  y4 := by norm_num [startY, Matrix.cons_val]

theorem start_look0 : worldDest 1 (cexPos startX startY 0) (sees startX startY 0) = pt (-3) 0 := by
  have h := start_rowed
  have hrow : ¬ AllRow (cexPos startX startY 0) (sees startX startY 0) := by
    unfold AllRow; rw [all_sees]; intro h
    have := h 1 (by decide)
    norm_num [cexPos, startY, Matrix.cons_val] at this
  have x0 : startX 0 = -3 - 1 / 20 := rfl
  have x5 : startX 5 = 2 + 3 / 10 := rfl
  have y0 : startY 0 = -(1 / 10) := rfl
  have y5 : startY 5 = 0 := rfl
  have hb : Base 6 (-(5 / 2)) := (base6 _).2 (.inr rfl)
  have n0 := h.n0
  have n5 := h.n5
  have key := dest_of_unit (own := cexPos startX startY 0) (O := sees startX startY 0)
    (a := 1) (c := 0 - 1 / 2) (v := startY 0) (p := -(5 / 2)) (q := -startY 0 / 1) one_pos
    fun t => by
      rw [h.step_iff 0 (.inl hrow), h.view0, leader_service hb, signal_return hb]
      · exact not_foll ((base6 _).2 (.inl rfl)) n5
      · rw [x0]; norm_num
      · rw [y0]; norm_num
      · rw [y0, y5]; norm_num
      · exact n0
      · rw [neg_neg]; exact n5
      · rw [x0, y0]; norm_num [abs_of_neg]
      · rw [x5, y0, y5]; norm_num [abs_of_pos]
      · rw [x0]; norm_num
      · rw [x5]; norm_num
      · rw [x0]; norm_num
      · rw [x5]; norm_num
  rw [key, y0]
  congr 1 <;> norm_num

theorem start_look5 : worldDest 1 (cexPos startX startY 5) (sees startX startY 5) = pt 2 0 := by
  have h := start_rowed
  have hrow : ¬ AllRow (cexPos startX startY 5) (sees startX startY 5) := by
    unfold AllRow; rw [all_sees]; intro h
    have := h 0 (by decide)
    norm_num [cexPos, startY, Matrix.cons_val] at this
  have x0 : startX 0 = -3 - 1 / 20 := rfl
  have x5 : startX 5 = 2 + 3 / 10 := rfl
  have y0 : startY 0 = -(1 / 10) := rfl
  have y5 : startY 5 = 0 := rfl
  have hb : Base 6 (5 / 2) := (base6 _).2 (.inl rfl)
  have n0 := h.n0
  have n5 := h.n5
  have key := dest_of_unit (own := cexPos startX startY 5) (O := sees startX startY 5)
    (a := 1) (c := 0 - 1 / 2) (v := startY 5) (p := 5 / 2) (q := -startY 5 / 1) one_pos
    fun t => by
      rw [h.step_iff 5 (.inl hrow), h.view5, leader_service hb, signal_return hb]
      · exact not_foll ((base6 _).2 (.inr rfl)) n0
      · rw [x5]; norm_num
      · rw [y5]; norm_num
      · rw [y0, y5]; norm_num
      · exact n5
      · exact n0
      · rw [x5, y5]; norm_num [abs_of_pos]
      · rw [x0, y0, y5]; norm_num [abs_of_neg]
      · rw [x5]; norm_num
      · rw [x0]; norm_num
      · rw [x5]; norm_num
      · rw [x0]; norm_num
  rw [key, y5]
  congr 1 <;> norm_num

/-! ## The cycle -/

/-- The row with spacing `a` around the slow robot at `s`. -/
def rowX (s a : ℝ) : Fin 6 → ℝ := ![s - 3 * a, s - 2 * a, s - a, s, s + a, s + 2 * a]

/-- All heights `0`. -/
def flat : Fin 6 → ℝ := fun _ => 0

theorem rowX_rowed {s a : ℝ} (ha : 0 < a) : Rowed (rowX s a) flat s a := by
  have e0 : (rowX s a 0 - (s - a / 2)) / a = -(5 / 2) := by
    show (s - 3 * a - (s - a / 2)) / a = _
    field_simp; ring
  have e5 : (rowX s a 5 - (s - a / 2)) / a = 5 / 2 := by
    show (s + 2 * a - (s - a / 2)) / a = _
    field_simp; ring
  exact
    { ha := ha, h1 := rfl, h2 := rfl, h3 := rfl, h4 := rfl
      n0 := by rw [e0]; unfold Near; norm_num
      n5 := by rw [e5]; unfold Near; norm_num
      y1 := rfl, y2 := rfl, y3 := rfl, y4 := rfl }

theorem rowX_equi {s a : ℝ} (ha : 0 < a) (i : Fin 6) :
    ∃ α c, Equi 6 α c (pos (cexPos (rowX s a) flat i) (sees (rowX s a) flat i)) := by
  refine ⟨a, s - a / 2, ha, fun k hk => ?_⟩
  rw [ex_pos6]
  refine ⟨⟨k, hk⟩, ?_⟩
  rw [half6, div_eq_iff ha.ne']
  simp only [cexPos, pt_zero]
  interval_cases k
  · show s - 3 * a - _ = _; push_cast; ring
  · show s - 2 * a - _ = _; push_cast; ring
  · show s - a - _ = _; push_cast; ring
  · show s - _ = _; push_cast; ring
  · show s + a - _ = _; push_cast; ring
  · show s + 2 * a - _ = _; push_cast; ring

/-- The leaders' signals on the equidistant row, with `C = cos (π/12) / 3`, `D = sin (π/12) / 3`. -/
theorem row_look0 {s a : ℝ} (ha : 0 < a) :
    worldDest 1 (cexPos (rowX s a) flat 0) (sees (rowX s a) flat 0) =
      pt (s - 3 * a + a * (Real.cos (Real.pi / 12) / 3)) (-(a * (Real.sin (Real.pi / 12) / 3))) := by
  have h := rowX_rowed (s := s) ha
  have e0 : (rowX s a 0 - (s - a / 2)) / a = -(5 / 2) := by
    show (s - 3 * a - (s - a / 2)) / a = _
    field_simp; ring
  have e5 : (rowX s a 5 - (s - a / 2)) / a = 5 / 2 := by
    show (s + 2 * a - (s - a / 2)) / a = _
    field_simp; ring
  have hb : Base 6 (-(5 / 2)) := (base6 _).2 (.inr rfl)
  have f0 : flat 0 = 0 := rfl
  have f5 : flat 5 = 0 := rfl
  have key := dest_of_unit (own := cexPos (rowX s a) flat 0) (O := sees (rowX s a) flat 0)
    (a := a) (c := s - a / 2) (v := flat 0)
    (p := -(5 / 2) - Real.sign (-(5 / 2)) * (Real.cos (Real.pi / 12) / 3))
    (q := -(Real.sin (Real.pi / 12) / 3)) ha fun t => by
      rw [h.step_iff 0 (.inr (rowX_equi ha 0)), h.view0, e0, e5, f0, f5]
      simp only [neg_zero, sub_zero, zero_div]
      rw [leader_service hb, signal_first hb]
      · exact not_foll ((base6 _).2 (.inl rfl)) (by unfold Near; norm_num)
      · exact le_rfl
      · exact le_rfl
      · unfold Near; norm_num
      · unfold Near; norm_num
      all_goals norm_num
  rw [key, f0, Real.sign_of_neg (by norm_num)]
  congr 1 <;> ring

theorem row_look5 {s a : ℝ} (ha : 0 < a) :
    worldDest 1 (cexPos (rowX s a) flat 5) (sees (rowX s a) flat 5) =
      pt (s + 2 * a - a * (Real.cos (Real.pi / 12) / 3)) (-(a * (Real.sin (Real.pi / 12) / 3))) := by
  have h := rowX_rowed (s := s) ha
  have e0 : (rowX s a 0 - (s - a / 2)) / a = -(5 / 2) := by
    show (s - 3 * a - (s - a / 2)) / a = _
    field_simp; ring
  have e5 : (rowX s a 5 - (s - a / 2)) / a = 5 / 2 := by
    show (s + 2 * a - (s - a / 2)) / a = _
    field_simp; ring
  have hb : Base 6 (5 / 2) := (base6 _).2 (.inl rfl)
  have f0 : flat 0 = 0 := rfl
  have f5 : flat 5 = 0 := rfl
  have key := dest_of_unit (own := cexPos (rowX s a) flat 5) (O := sees (rowX s a) flat 5)
    (a := a) (c := s - a / 2) (v := flat 5)
    (p := 5 / 2 - Real.sign (5 / 2) * (Real.cos (Real.pi / 12) / 3))
    (q := -(Real.sin (Real.pi / 12) / 3)) ha fun t => by
      rw [h.step_iff 5 (.inr (rowX_equi ha 5)), h.view5, e0, e5, f0, f5]
      simp only [neg_zero, sub_zero, zero_div]
      rw [leader_service hb, signal_first hb]
      · exact not_foll ((base6 _).2 (.inr rfl)) (by unfold Near; norm_num)
      · exact le_rfl
      · exact le_rfl
      · unfold Near; norm_num
      · unfold Near; norm_num
      all_goals norm_num
  rw [key, f5, Real.sign_of_pos (by norm_num)]
  congr 1 <;> ring

/-- The abscissae after the leaders' stops and a small step of the slow robot. -/
def bentX (s a s' a' : ℝ) : Fin 6 → ℝ :=
  ![s' - 3 * a', s - 2 * a, s - a, s', s + a, s' + 2 * a']

theorem segment_row {p q z : ℝ} (h1 : p ≤ q) (h2 : q ≤ z) : pt q 0 ∈ segment ℝ (pt p 0) (pt z 0) := by
  rcases eq_or_lt_of_le (h1.trans h2) with h | h
  · obtain rfl : q = p := by linarith
    exact left_mem_segment ℝ _ _
  · have hz : 0 < z - p := by linarith
    refine ⟨(z - q) / (z - p), (q - p) / (z - p), div_nonneg (by linarith) hz.le,
      div_nonneg (by linarith) hz.le, by field_simp; ring, ?_⟩
    apply eq_pt
    · simp; field_simp; ring
    · simp

theorem cos_big : 1 / 2 ≤ Real.cos (Real.pi / 12) := by
  rw [← Real.cos_pi_div_three]
  apply Real.cos_le_cos_of_nonneg_of_le_pi <;> linarith [Real.pi_pos]

theorem sin_pos12 : 0 < Real.sin (Real.pi / 12) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

theorem abs_le_dist (p q : P) : |q 0 - p 0| ≤ dist p q := by
  rw [dist_comm, dist_eq_norm]
  simpa using PiLp.norm_apply_le (q - p) 0

/-- The adversary stops a leader on its way to the signal, after the horizontal distance `d a`. -/
theorem stop_on_way {δ a d e x0 : ℝ} (ha : 0 < a) (hd : 0 < d) (hd' : d < 1 / 6)
    (he : e = 1 ∨ e = -1) (hδ : δ ≤ d * a) :
    ∃ τ v : ℝ, v < 0 ∧ 0 ≤ τ ∧ τ < 1 ∧
      δ ≤ τ * dist (pt x0 0) (pt (x0 + e * (a * (Real.cos (Real.pi / 12) / 3)))
        (-(a * (Real.sin (Real.pi / 12) / 3)))) ∧
      pt (x0 + e * (d * a)) v = pt x0 0 + τ • (pt (x0 + e * (a * (Real.cos (Real.pi / 12) / 3)))
        (-(a * (Real.sin (Real.pi / 12) / 3))) - pt x0 0) := by
  have hc := cos_big
  have hs := sin_pos12
  set C := Real.cos (Real.pi / 12) / 3 with hC
  set D := Real.sin (Real.pi / 12) / 3 with hD
  have hC' : 1 / 6 ≤ C := by rw [hC]; linarith
  have hC0 : 0 < C := by linarith
  have hD0 : 0 < D := by rw [hD]; linarith
  refine ⟨d / C, -(d / C * (a * D)), by have : 0 < d / C * (a * D) := by positivity
                                        linarith, by positivity,
    (div_lt_one hC0).2 (by linarith), ?_, ?_⟩
  · have h1 := abs_le_dist (pt x0 0) (pt (x0 + e * (a * C)) (-(a * D)))
    have h2 : |pt (x0 + e * (a * C)) (-(a * D)) 0 - pt x0 0 0| = a * C := by
      simp only [pt_zero, add_sub_cancel_left]
      rcases he with rfl | rfl
      · rw [one_mul, abs_of_pos (by positivity)]
      · rw [neg_one_mul, abs_neg, abs_of_pos (by positivity)]
    rw [h2] at h1
    calc δ ≤ d * a := hδ
      _ = d / C * (a * C) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  · symm
    apply eq_pt
    · simp; field_simp
    · simp

/-- The pending target of the slow robot. -/
def slowT : Fin 6 → Option P := ![none, none, none, some (pt (9 / 50) 0), none, none]

theorem bentX_mono {s a s' a' : ℝ} (ha : 0 < a) (hs : s' = s + a / 250) (ha' : a' = 19 / 20 * a) :
    StrictMono (bentX s a s' a') := by
  subst hs ha'
  refine strictMono6 ?_ ?_ ?_ ?_ ?_
  · show s + a / 250 - 3 * (19 / 20 * a) < s - 2 * a; linarith
  · show s - 2 * a < s - a; linarith
  · show s - a < s + a / 250; linarith
  · show s + a / 250 < s + a; linarith
  · show s + a < s + a / 250 + 2 * (19 / 20 * a); linarith

theorem bentX_not_grid {s a s' a' : ℝ} (ha : 0 < a) (hs : s' = s + a / 250) :
    ¬ ∃ α c : ℝ, ∀ k : Fin 6, k ≠ 0 → k ≠ 5 → bentX s a s' a' k = c + α * (k - 5 / 2) := by
  rintro ⟨α, c, h⟩
  have h1 : s - 2 * a = c + α * (((1 : Fin 6) : ℕ) - 5 / 2) := h 1 (by decide) (by decide)
  have h2 : s - a = c + α * (((2 : Fin 6) : ℕ) - 5 / 2) := h 2 (by decide) (by decide)
  have h3 : s' = c + α * (((3 : Fin 6) : ℕ) - 5 / 2) := h 3 (by decide) (by decide)
  norm_num at h1 h2 h3
  linarith

set_option linter.unusedSimpArgs false in
set_option linter.unnecessarySeqFocus false in
/-- **One cycle**: from the row with spacing `a` around `s` to the row with spacing `19/20 a` around
`s + a/250`; the slow robot keeps its old target. -/
theorem Reach.cycle {δ s a : ℝ} (hr : Reach δ (rowX s a) flat slowT) (ha : 0 < a)
    (hz : s + a / 250 ≤ 9 / 50) (hδ : δ ≤ 12 / 125 * a) :
    Reach δ (rowX (s + a / 250) (19 / 20 * a)) flat slowT := by
  set s' := s + a / 250 with hs'
  set a' := 19 / 20 * a with ha'
  obtain ⟨τ0, v0, hv0, t0, t0', td0, tq0⟩ := stop_on_way (δ := δ) (a := a) (d := 77 / 500) (e := 1)
    (x0 := s - 3 * a) ha (by norm_num) (by norm_num) (.inl rfl) (by linarith)
  obtain ⟨τ5, v5, hv5, t5, t5', td5, tq5⟩ := stop_on_way (δ := δ) (a := a) (d := 12 / 125) (e := -1)
    (x0 := s + 2 * a) ha (by norm_num) (by norm_num) (.inr rfl) (by linarith)
  have x0e : s - 3 * a + 1 * (77 / 500 * a) = s' - 3 * a' := by rw [hs', ha']; ring
  have x5e : s + 2 * a + -1 * (12 / 125 * a) = s' + 2 * a' := by rw [hs', ha']; ring
  rw [x0e] at tq0
  rw [x5e] at tq5
  -- the leaders look and are stopped on the way
  have r1 := hr.look 0 rfl τ0 (row_look0 ha) (q := pt (s' - 3 * a') v0)
    (.inr ⟨t0, t0', by rw [one_mul] at td0; exact td0, by rw [one_mul] at tq0; exact tq0⟩)
  have r2 := r1.look 5 rfl τ5 (row_look5 ha) (q := pt (s' + 2 * a') v5)
    (.inr ⟨t5, t5', by rw [neg_one_mul, ← sub_eq_add_neg] at td5; exact td5,
      by rw [neg_one_mul, ← sub_eq_add_neg] at tq5; exact tq5⟩)
  have r3 := (r2.arrive 0 _ _ rfl).arrive 5 _ _ rfl
  -- the slow robot is seen a little further
  have r4 := r3.progress 3 (z := pt (9 / 50) 0) rfl s' 0
    (segment_row (p := s) (by rw [hs']; linarith) hz)
  have ex : (Function.update (Function.update (Function.update (rowX s a) 0 (s' - 3 * a')) 5
      (s' + 2 * a')) 3 s') = bentX s a s' a' := by
    funext j; fin_cases j <;> rfl
  have ey : (Function.update (Function.update (Function.update flat 0 v0) 5 v5) 3 0) =
      ![v0, 0, 0, 0, 0, v5] := by
    funext j; fin_cases j <;> rfl
  have et : (Function.update (Function.update (Function.update (Function.update slowT 0
      (some (pt (s' - 3 * a') v0))) 5 (some (pt (s' + 2 * a') v5))) 0 none) 5 none) = slowT := by
    funext j; fin_cases j <;> rfl
  rw [ex, ey, et] at r4
  have hm := bentX_mono (s := s) ha hs' ha'
  have hng := bentX_not_grid (s := s) (a' := a') ha hs'
  have hy : ∀ j, (![v0, 0, 0, 0, 0, v5] : Fin 6 → ℝ) j ≤ 0 := by
    intro j; fin_cases j
    · exact hv0.le
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact hv5.le
  -- the leaders rise to the row
  have r5 := r4.look 0 rfl 1 (dest_rise hm 0 1 hv0 rfl hy hng) (.inl ⟨rfl, rfl⟩)
  have r6 := r5.look 5 rfl 1 (dest_rise hm 5 1 hv5 rfl hy hng) (.inl ⟨rfl, rfl⟩)
  have r7 := (r6.arrive 0 _ _ rfl).arrive 5 _ _ rfl
  have ex2 : (Function.update (Function.update (bentX s a s' a') 0 (bentX s a s' a' 0)) 5
      (bentX s a s' a' 5)) = bentX s a s' a' := by
    funext j; fin_cases j <;> rfl
  have ey2 : (Function.update (Function.update (![v0, 0, 0, 0, 0, v5] : Fin 6 → ℝ) 0 0) 5 0) =
      flat := by
    funext j; fin_cases j <;> rfl
  have et2 : (Function.update (Function.update (Function.update (Function.update slowT 0
      (some (pt (bentX s a s' a' 0) 0))) 5 (some (pt (bentX s a s' a' 5) 0))) 0 none) 5 none) =
      slowT := by
    funext j; fin_cases j <;> rfl
  rw [ex2, ey2, et2] at r7
  -- the three other followers go to the equidistant places
  have hne : ¬ ∃ α c : ℝ, ∀ k : Fin 6, bentX s a s' a' k = c + α * (k - 5 / 2) := by
    rintro ⟨α, c, h⟩; exact hng ⟨α, c, fun k _ _ => h k⟩
  have b0 : bentX s a s' a' 0 = s' - 3 * a' := rfl
  have b1 : bentX s a s' a' 1 = s - 2 * a := rfl
  have b2 : bentX s a s' a' 2 = s - a := rfl
  have b3 : bentX s a s' a' 3 = s' := rfl
  have b4 : bentX s a s' a' 4 = s + a := rfl
  have b5 : bentX s a s' a' 5 = s' + 2 * a' := rfl
  have l1 := dest_line hm (y := flat) (fun _ => rfl) 1 hne (z := s' - 2 * a')
    (by rw [b0, b5]; norm_num; ring)
    (by intro j hj; fin_cases j <;> simp at hj ⊢ <;>
          simp only [b0, b1, b2, b3, b4, b5, hs', ha'] <;> linarith)
    (by intro j hj; fin_cases j <;> simp at hj ⊢ <;>
          simp only [b0, b1, b2, b3, b4, b5, hs', ha'] <;> linarith)
  have l2 := dest_line hm (y := flat) (fun _ => rfl) 2 hne (z := s' - a')
    (by rw [b0, b5]; norm_num; ring)
    (by intro j hj; fin_cases j <;> simp at hj ⊢ <;>
          simp only [b0, b1, b2, b3, b4, b5, hs', ha'] <;> linarith)
    (by intro j hj; fin_cases j <;> simp at hj ⊢ <;>
          simp only [b0, b1, b2, b3, b4, b5, hs', ha'] <;> linarith)
  have l4 := dest_line hm (y := flat) (fun _ => rfl) 4 hne (z := s' + a')
    (by rw [b0, b5]; norm_num; ring)
    (by intro j hj; fin_cases j <;> simp at hj ⊢ <;>
          simp only [b0, b1, b2, b3, b4, b5, hs', ha'] <;> linarith)
    (by intro j hj; fin_cases j <;> simp at hj ⊢ <;>
          simp only [b0, b1, b2, b3, b4, b5, hs', ha'] <;> linarith)
  have r8 := ((r7.look 1 rfl 1 l1 (.inl ⟨rfl, rfl⟩)).look 2 rfl 1 l2 (.inl ⟨rfl, rfl⟩)).look 4 rfl 1
    l4 (.inl ⟨rfl, rfl⟩)
  have r9 := ((r8.arrive 1 _ _ rfl).arrive 2 _ _ rfl).arrive 4 _ _ rfl
  convert r9 using 1
  · funext j; fin_cases j <;> rfl
  · funext j; fin_cases j <;> rfl
  · funext j; fin_cases j <;> rfl

/-! ## The run -/

set_option linter.unnecessarySeqFocus false in
/-- The slow robot gets the target `9/50`, and all robots are on the row with spacing `1`. -/
theorem reach_row (δ : ℝ) : Reach δ (rowX 0 1) flat slowT := by
  have r1 := (reach_start δ).look 5 rfl 1 start_look5 (.inl ⟨rfl, rfl⟩)
  have r2 := r1.look 0 rfl 1 start_look0 (.inl ⟨rfl, rfl⟩)
  have r3 := r2.arrive 0 _ _ rfl
  have ex : Function.update startX 0 (-3) = ![-3, -2, -1, 0, 1, 2 + 3 / 10] := by
    funext j; fin_cases j <;> rfl
  have ey : Function.update startY 0 0 = flat := by
    funext j; fin_cases j <;> rfl
  rw [ex, ey] at r3
  have hm : StrictMono (![-3, -2, -1, 0, 1, 2 + 3 / 10] : Fin 6 → ℝ) := by
    apply strictMono6 <;> norm_num [Matrix.cons_val]
  have l3 := dest_line hm (y := flat) (fun _ => rfl) 3 (z := 9 / 50)
    (by
      rintro ⟨α, c, h⟩
      have h3 : (0 : ℝ) = c + α * (((3 : Fin 6) : ℕ) - 5 / 2) := h 3
      have h4 : (1 : ℝ) = c + α * (((4 : Fin 6) : ℕ) - 5 / 2) := h 4
      have h5 : (2 + 3 / 10 : ℝ) = c + α * (((5 : Fin 6) : ℕ) - 5 / 2) := h 5
      norm_num at h3 h4 h5
      linarith)
    (by show 5 * (9 / 50 : ℝ) = (5 - ((3 : Fin 6) : ℕ)) * (-3) + ((3 : Fin 6) : ℕ) * (2 + 3 / 10)
        norm_num)
    (by intro j hj; fin_cases j <;> simp at hj ⊢ <;> norm_num [Matrix.cons_val])
    (by intro j hj; fin_cases j <;> simp at hj ⊢ <;> norm_num [Matrix.cons_val])
  have r4 := (r3.look 3 rfl 1 l3 (.inl ⟨rfl, rfl⟩)).arrive 5 _ _ rfl
  convert r4 using 1
  · funext j; fin_cases j <;> norm_num [rowX, Function.update, Matrix.cons_val]
  · funext j; fin_cases j <;> rfl
  · funext j; fin_cases j <;> rfl

/-- After `k ≤ 46` cycles the spacing is `(19/20)^k`, and the slow robot is still before `2/25`. -/
theorem reach_cycles : ∀ k ≤ 46,
    Reach (1 / 1000) (rowX (2 / 25 * (1 - (19 / 20) ^ k)) ((19 / 20) ^ k)) flat slowT
  | 0, _ => by simpa using reach_row (1 / 1000)
  | k + 1, hk => by
    have hp : (0 : ℝ) < (19 / 20) ^ k := by positivity
    have hle : ((19 : ℝ) / 20) ^ 46 ≤ (19 / 20) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h46 : (1 : ℝ) / 20 ≤ (19 / 20) ^ 46 := by norm_num
    have h := (reach_cycles k (by omega)).cycle hp (by linarith) (by linarith)
    convert h using 2
    · rw [pow_succ]; ring
    · rw [pow_succ]; ring

/-- The row in which the spacing is less than the way that the slow robot still has to go. -/
theorem reach_narrow : ∃ s a : ℝ, 0 < a ∧ s + a < 9 / 50 ∧
    Reach (1 / 1000) (rowX s a) flat slowT := by
  refine ⟨_, _, by positivity, ?_, reach_cycles 46 le_rfl⟩
  norm_num

/-- The world has distinct abscissae at the start, in every run. -/
theorem start_posAt {δ : ℝ} {r : CexRun δ} (hr : EAdmitted (axesAt δ) cexW.1 r) (i : Fin 6) :
    r.posAt 0 i = pt (startX i) (startY i) := by
  show (r.c₀ i).1.1 = _
  rw [hr.1]
  rfl

theorem state_posAt {δ : ℝ} {r : CexRun δ} {N : ℕ} {x y : Fin 6 → ℝ} {t : Fin 6 → Option P}
    (h : r.state N = stateOf δ x y t) (i : Fin 6) : r.posAt N i = pt (x i) (y i) := by
  show ((r.state N).conf i).1.1 = _
  rw [h]
  rfl

/-- **Two robots meet**: an admitted run of the program, for `δ = 1/1000`, from six robots with
distinct abscissae, in which robots `3` and `4` are at one point at some time. -/
theorem exists_meeting : ∃ r : CexRun (1 / 1000), EAdmitted (axesAt (1 / 1000)) cexW.1 r ∧
    ∃ N, r.posAt N (3 : Fin 6) = r.posAt N (4 : Fin 6) := by
  obtain ⟨s, a, ha, hz, h⟩ := reach_narrow
  have h1 := h.progress 3 (z := pt (9 / 50) 0) rfl (s + a) 0
    (segment_row (p := s) (by linarith) hz.le)
  obtain ⟨r, hr, N, hN⟩ := occurs_admitted h1
  exact ⟨r, hr, N, by rw [state_posAt hN, state_posAt hN]; rfl⟩

/-- **A robot passes its neighbour**: an admitted run of the same kind in which robot `3`, at the
start on the left of robot `4`, is later on the right of it. -/
theorem exists_passing : ∃ r : CexRun (1 / 1000), EAdmitted (axesAt (1 / 1000)) cexW.1 r ∧
    ∃ N, r.posAt N (4 : Fin 6) 0 < r.posAt N (3 : Fin 6) 0 := by
  obtain ⟨s, a, ha, hz, h⟩ := reach_narrow
  obtain ⟨r, hr, N, hN⟩ := occurs_admitted (h.arrive 3 _ _ rfl)
  refine ⟨r, hr, N, ?_⟩
  rw [state_posAt hN, state_posAt hN, pt_zero, pt_zero]
  exact hz

/-- **P2, second part, is false** for the program of task 6852. -/
theorem not_P2_collision : ¬ P2_collision := by
  intro h
  obtain ⟨r, hr, N, hN⟩ := exists_meeting
  have := h (1 / 1000) (by norm_num) cexW r hr N hN
  have e : (3 : ℕ) = 4 := congrArg Fin.val this
  omega

/-- **P2, first part, is false** for the program of task 6852. -/
theorem not_P2_order : ¬ P2_order := by
  intro h
  obtain ⟨r, hr, N, hN⟩ := exists_passing
  refine lt_asymm hN (h (1 / 1000) (by norm_num) cexW r hr 0 ?_ N (Nat.zero_le _) (3 : Fin 6)
    (4 : Fin 6) ?_)
  · intro i j hij
    refine startX_mono.injective ?_
    have e : r.posAt 0 i 0 = r.posAt 0 j 0 := hij
    rwa [start_posAt hr i, start_posAt hr j, pt_zero, pt_zero] at e
  · rw [start_posAt hr, start_posAt hr, pt_zero, pt_zero]
    exact startX_mono (by decide)

end

end MobilityMatters.Survey.Separation.Async

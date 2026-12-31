module

public import MobilityMatters.Theorems.GridPerpetualTwoColourTable

@[expose] public section

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

/-!
# The two-colour table: one round at a time, and the crossings

Linkage (audit task 328): class (b), a supporting file of the two-colour table family.  Its users
are `GridPerpetualTwoColourTableMain.lean` and `GridPerpetualTwoColourTableTwo.lean`, both for
`twoColAlgo_solves` (`GridPerpetualTwoColourTableSolves.lean`, class (a)), which the bridge
`Survey/ExplorationLuminous/GeneratedGridPerpetualRefute.lean` (`twoColAlgo_admitted`,
`not_lb_colours_chirality`) uses to refute
`obligation_lb_Bramas2023Chirality_grid_fsync_perpetual_chirality_1` (record
`exploration-luminous/grid-fsync-perpetual-chirality/lower_bound/Bramas2023Chirality#eb751469b5cdc6163909a578db8e668cf8bc4af274725d0703ad183c37dad7e5`).
Also imported by `Survey/ExplorationLuminous/GridTwoColourFixed.lean` (the fixed-start port to
`model_grid_fsync_stop_chirality`).  Reachable (root import).

Companion of `GridPerpetualTwoColourTable.lean`.  Notation: rows grow southwards, directions
`0` north, `1` east, `2` south, `3` west; `SR c` is the pair of robots on row `1`, columns `c` and
`c + 1`, colours `0` and `1` (it runs south); `NR c` is the pair on row `m - 2`, columns `c` and
`c + 1`, colours `1` and `0` (it runs north).

* **One round** (`mvR_adj`, `mvR_far`, `nextS_mk`): the move of a robot is the rule applied to
  the walls it sees and to the other robot, if it is a neighbour.
* **The crossing** `V1`: from `SR c` (`1 ≤ c ≤ n - 4`) the run reaches `NR (n - 3 - c)` in
  `m + n + 1` rounds: the pair runs south (`m - 2` rounds), splits on the south wall (one round),
  the two robots walk to the two corners and back, each on its own (`n - 3` rounds), and meet
  again at the mirror place, from which they leave northwards (five rounds).  On the way, the
  columns `c`, `c + 1` and the whole south row are occupied.
* **The turn** `T`: from `SR (n - 3)` the run reaches the pair `Z` on column `1`, rows `m - 4`,
  `m - 3`, which runs east (`m ≥ 4`).
-/

namespace MobilityMatters.Theorems.GridPerpetualTwoColourTable

open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir rot nbrPos Move allNodes)
open MobilityMatters.Assemble.LuminousGrid (GCell GBot GConfig countG contentG nbhdG GridAlgo
  StartOnGrid)
open MobilityMatters.Assemble.LuminousGridVariants (moveG)
open MobilityMatters.Theorems.GridPerpetualVTwo22 (sig nbr_sig sig_lt)
open MobilityMatters.Theorems.GridPerpetualVOne32 (nb0 nb1 nb2 nb3 nbr_cases ex ex0 ex1 ex2 ex3)

/-! ## One round, robot by robot -/

def robC (c : Fin 2) : Cl := if c = 0 then .r0 else .r1

def e4 (a b c d : Bool) : Dir → Bool := fun j =>
  if j.val = 0 then a else if j.val = 1 then b else if j.val = 2 then c else d

/-- What a robot sees: the walls `e` (`true`: a node), the other robot (colour `cb`) at `r`. -/
def gW (e : Dir → Bool) (r : Option Dir) (cb : Fin 2) : Dir → Cl := fun d =>
  if r = some d then robC cb else if e d then .emp else .wall

lemma ex_e4' {m n r c : ℕ} (hr : r < m) (hc : c < n) :
    ex m n (r, c) = e4 (decide (1 ≤ r)) (decide (c + 1 < n)) (decide (r + 1 < m))
      (decide (1 ≤ c)) := by
  funext d
  fin_cases d
  · show ex m n (r, c) 0 = _
    rw [ex0 hr hc]; rfl
  · show ex m n (r, c) 1 = _
    rw [ex1 hr hc]; rfl
  · show ex m n (r, c) 2 = _
    rw [ex2 hr hc]; rfl
  · show ex m n (r, c) 3 = _
    rw [ex3 hr hc]; rfl

lemma ex_e4 {m n r c : ℕ} (hr : r < m) (hc : c < n) {b0 b1 b2 b3 : Bool}
    (h0 : decide (1 ≤ r) = b0) (h1 : decide (c + 1 < n) = b1) (h2 : decide (r + 1 < m) = b2)
    (h3 : decide (1 ≤ c) = b3) : ex m n (r, c) = e4 b0 b1 b2 b3 := by
  funext d
  fin_cases d
  · show ex m n (r, c) 0 = e4 b0 b1 b2 b3 0
    rw [ex0 hr hc, h0]; rfl
  · show ex m n (r, c) 1 = e4 b0 b1 b2 b3 1
    rw [ex1 hr hc, h1]; rfl
  · show ex m n (r, c) 2 = e4 b0 b1 b2 b3 2
    rw [ex2 hr hc, h2]; rfl
  · show ex m n (r, c) 3 = e4 b0 b1 b2 b3 3
    rw [ex3 hr hc, h3]; rfl

lemma tw_fc {s : St} {x y : ℕ × ℕ} (hs : (s.p = x ∧ s.q = y) ∨ (s.q = x ∧ s.p = y))
    (hxy : x ≠ y) : tw (fc s x) = false := by
  obtain ⟨p, a, q, b⟩ := s
  simp only at hs
  unfold fc tw
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> fin_cases a <;> fin_cases b <;>
    simp [hxy, Ne.symm hxy]

/-- The class of a neighbour `z` of the robot on `x`, when the other robot (colour `cb`) is on
`y`. -/
lemma cl_fc {s : St} {x y z : ℕ × ℕ} {cb : Fin 2}
    (hs : (s.p = x ∧ s.q = y ∧ s.b = cb) ∨ (s.q = x ∧ s.p = y ∧ s.a = cb)) (hzx : z ≠ x)
    (hxy : x ≠ y) : cl (fc s z) = if z = y then robC cb else .emp := by
  obtain ⟨p, a, q, b⟩ := s
  simp only at hs
  rcases hs with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · by_cases hz : z = q
    · subst hz; unfold fc cl robC; fin_cases a <;> fin_cases b <;> simp [hxy]
    · unfold fc cl; simp [hz, hzx, Ne.symm hz, Ne.symm hzx]
  · by_cases hz : z = p
    · subst hz; unfold fc cl robC; fin_cases a <;> fin_cases b <;> simp [hxy]
    · unfold fc cl; simp [hz, hzx, Ne.symm hz, Ne.symm hzx]

lemma nbr_ne {m n : ℕ} {x z : ℕ × ℕ} {d : Dir} (h : nbrPos m n x d = some z) : z ≠ x := by
  obtain ⟨-, -, h⟩ := nbr_cases m n x z d h
  intro h'; subst h'; omega

lemma nbr_inj' {m n : ℕ} {x y : ℕ × ℕ} {d d' : Dir} (h : nbrPos m n x d = some y)
    (h' : nbrPos m n x d' = some y) : d = d' := by
  obtain ⟨-, -, h1⟩ := nbr_cases m n x y d h
  obtain ⟨-, -, h2⟩ := nbr_cases m n x y d' h'
  rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
  rcases h2 with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> first | rfl | omega

/-- The robot on `x` (colour `c`) sees the other robot (colour `cb`) on its neighbour `y` in the
direction `d0`. -/
lemma mvR_adj {m n : ℕ} {s : St} {x y : ℕ × ℕ} {c cb c' : Fin 2} {d0 : Dir} {e : Dir → Bool}
    {mv : Move}
    (hs : (s.p = x ∧ s.q = y ∧ s.b = cb) ∨ (s.q = x ∧ s.p = y ∧ s.a = cb))
    (hy : nbrPos m n x d0 = some y) (he : ex m n x = e)
    (hR : Rw c false (gW e (some d0) cb) = (c', mv)) :
    mvR m n s x c = moveG m n x (c', mv) id := by
  have hxy : x ≠ y := fun h => nbr_ne hy h.symm
  unfold mvR
  have htw : tw (fc s x) = false := by
    apply tw_fc (y := y) _ hxy
    rcases hs with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  have hg : (fun d => cl (fn m n s x d)) = gW e (some d0) cb := by
    funext d
    unfold fn gW
    rw [← he]
    cases hz : nbrPos m n x d with
    | none =>
      have : ¬ (some d0 = some d) := by
        intro h; simp only [Option.some.injEq] at h; subst h; rw [hy] at hz; cases hz
      simp [this, ex, hz, cl]
    | some z =>
      simp only
      rw [cl_fc hs (nbr_ne hz) hxy]
      by_cases hzy : z = y
      · subst hzy
        have : d0 = d := nbr_inj' hy hz
        simp [this]
      · have : ¬ (some d0 = some d) := by
          intro h; simp only [Option.some.injEq] at h; subst h; rw [hy] at hz
          exact hzy (Option.some.inj hz).symm
        simp [this, hzy, ex, hz]
  rw [htw, hg, hR]

/-- The robot on `x` (colour `c`) does not see the other robot. -/
lemma mvR_far {m n : ℕ} {s : St} {x y : ℕ × ℕ} {c cb c' : Fin 2} {e : Dir → Bool} {mv : Move}
    (hs : (s.p = x ∧ s.q = y ∧ s.b = cb) ∨ (s.q = x ∧ s.p = y ∧ s.a = cb)) (hxy : x ≠ y)
    (hfar : ∀ d, nbrPos m n x d ≠ some y) (he : ex m n x = e)
    (hR : Rw c false (gW e none 0) = (c', mv)) :
    mvR m n s x c = moveG m n x (c', mv) id := by
  have hR' : Rw c false (gW e none cb) = (c', mv) := by
    rw [← hR]; congr 1
  clear hR
  unfold mvR
  have htw : tw (fc s x) = false := by
    apply tw_fc (y := y) _ hxy
    rcases hs with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr ⟨h1, h2⟩
  have hg : (fun d => cl (fn m n s x d)) = gW e none cb := by
    funext d
    unfold fn gW
    rw [← he]
    cases hz : nbrPos m n x d with
    | none => simp [ex, hz, cl]
    | some z =>
      simp only
      rw [cl_fc hs (nbr_ne hz) hxy]
      have hzy : z ≠ y := fun h' => hfar d (by rw [hz, h'])
      simp [hzy, ex, hz]
  rw [htw, hg, hR']

lemma far_of {m n : ℕ} {x y : ℕ × ℕ}
    (h : ¬ ((y.1 + 1 = x.1 ∧ y.2 = x.2) ∨ (y.1 = x.1 ∧ y.2 = x.2 + 1) ∨
      (y.1 = x.1 + 1 ∧ y.2 = x.2) ∨ (y.1 = x.1 ∧ y.2 + 1 = x.2))) :
    ∀ d, nbrPos m n x d ≠ some y := by
  intro d hd
  obtain ⟨-, -, h'⟩ := nbr_cases m n x y d hd
  apply h
  rcases h' with ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩ | ⟨-, h1⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h1))
  · exact Or.inr (Or.inr (Or.inr h1))

lemma moveG_step {m n : ℕ} {x z : ℕ × ℕ} {d : Dir} (h : nbrPos m n x d = some z) (c : Fin 2) :
    moveG m n x (c, .step d) id = ⟨z, c⟩ := by
  simp only [moveG, id, h]

lemma moveG_stay {m n : ℕ} (x : ℕ × ℕ) (c : Fin 2) : moveG m n x (c, .stay) id = ⟨x, c⟩ := rfl

lemma nextS_mk {m n : ℕ} {x y x' y' : ℕ × ℕ} {a b a' b' : Fin 2}
    (h0 : mvR m n ⟨x, a, y, b⟩ x a = ⟨x', a'⟩) (h1 : mvR m n ⟨x, a, y, b⟩ y b = ⟨y', b'⟩) :
    nextS m n ⟨x, a, y, b⟩ = ⟨x', a', y', b'⟩ := by
  unfold nextS
  simp only
  rw [h0, h1]

/-- The walls around `(r, c)`. -/
macro "exs" : term => `(ex_e4' (by omega) (by omega))

/-- The rule, once the walls are decided by `omega`. -/
macro "trule" : tactic => `(tactic| (simp (disch := omega) only [decide_eq_true, decide_eq_false]
  <;> decide))

/-- The other robot is not a neighbour, by `omega`. -/
macro "farr" : term => `(far_of (by simp only; omega))

/-- Robot `0` sees robot `1` on its neighbour in the direction `d`, then moves. -/
macro "padj" d:term:max nb:term:max mvnb:term:max : term =>
  `(Eq.trans (mvR_adj (d0 := $d) (Or.inl ⟨rfl, rfl, rfl⟩) $nb exs (by trule)) (moveG_step $mvnb _))

/-- Robot `1` sees robot `0` on its neighbour in the direction `d`, then moves. -/
macro "qadj" d:term:max nb:term:max mvnb:term:max : term =>
  `(Eq.trans (mvR_adj (d0 := $d) (Or.inr ⟨rfl, rfl, rfl⟩) $nb exs (by trule)) (moveG_step $mvnb _))

/-- Robot `0` sees robot `1` on its neighbour in the direction `d`, and stays. -/
macro "padjs" d:term:max nb:term:max : term =>
  `(Eq.trans (mvR_adj (d0 := $d) (Or.inl ⟨rfl, rfl, rfl⟩) $nb exs (by trule)) (moveG_stay _ _))

/-- Robot `1` sees robot `0` on its neighbour in the direction `d`, and stays. -/
macro "qadjs" d:term:max nb:term:max : term =>
  `(Eq.trans (mvR_adj (d0 := $d) (Or.inr ⟨rfl, rfl, rfl⟩) $nb exs (by trule)) (moveG_stay _ _))

/-- Robot `0` does not see robot `1`, then moves. -/
macro "pfar" mvnb:term:max : term =>
  `(Eq.trans (mvR_far (Or.inl ⟨rfl, rfl, rfl⟩) (by simp only [ne_eq, Prod.mk.injEq]; omega) farr exs
    (by trule)) (moveG_step $mvnb _))

/-- Robot `1` does not see robot `0`, then moves. -/
macro "qfar" mvnb:term:max : term =>
  `(Eq.trans (mvR_far (Or.inr ⟨rfl, rfl, rfl⟩) (by simp only [ne_eq, Prod.mk.injEq]; omega) farr exs
    (by trule)) (moveG_step $mvnb _))

/-- Robot `0` does not see robot `1`, and stays. -/
macro "pfars" : term =>
  `(Eq.trans (mvR_far (Or.inl ⟨rfl, rfl, rfl⟩) (by simp only [ne_eq, Prod.mk.injEq]; omega) farr exs
    (by trule)) (moveG_stay _ _))

/-- Robot `1` does not see robot `0`, and stays. -/
macro "qfars" : term =>
  `(Eq.trans (mvR_far (Or.inr ⟨rfl, rfl, rfl⟩) (by simp only [ne_eq, Prod.mk.injEq]; omega) farr exs
    (by trule)) (moveG_stay _ _))

section steps

variable {m n : ℕ}

/-! ### The run south, and the split -/

/-- **The run south** (in the open). -/
lemma st_run {r c : ℕ} (h1 : 1 ≤ r) (h2 : r + 1 < m) (h3 : 1 ≤ c) (h4 : c + 2 < n) :
    nextS m n ⟨(r, c), 0, (r, c + 1), 1⟩ = ⟨(r + 1, c), 0, (r + 1, c + 1), 1⟩ :=
  nextS_mk (padj 1 (nb1 (by omega) (by omega)) (nb2 (by omega) (by omega)))
    (qadj 3 (nb3 (by omega) (by omega) (by omega)) (nb2 (by omega) (by omega)))

/-- The south run from row `1` reaches row `1 + k`. -/
lemma iter_run {c : ℕ} (h3 : 1 ≤ c) (h4 : c + 2 < n) :
    ∀ k, 1 + k < m → (nextS m n)^[k] ⟨(1, c), 0, (1, c + 1), 1⟩ =
      ⟨(1 + k, c), 0, (1 + k, c + 1), 1⟩ := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    rw [Function.iterate_succ_apply', ih (by omega), st_run (by omega) (by omega) h3 h4]
    simp only [St.mk.injEq, Prod.mk.injEq, and_true, true_and]; omega

/-- **The split** on the south wall (row `r + 1`, the last one). -/
lemma st_split {r c : ℕ} (hm : r + 2 = m) (h1 : 1 ≤ r + 1) (h4 : c + 4 ≤ n) :
    nextS m n ⟨(r + 1, c + 1), 0, (r + 1, c + 2), 1⟩ = ⟨(r + 1, c), 0, (r + 1, c + 3), 1⟩ :=
  nextS_mk (padj 1 (nb1 (by omega) (by omega)) (nb3 (by omega) (by omega) (by omega)))
    (qadj 3 (nb3 (by omega) (by omega) (by omega)) (nb1 (by omega) (by omega)))

/-! ### A robot alone on the south wall -/

/-- The walk of a robot alone on the south row: colour `0` walks west, colour `1` east; in a
corner it turns back and changes its colour. -/
def Ls (n : ℕ) (x : ℕ × Fin 2) : ℕ × Fin 2 :=
  if x.2 = 0 then (if x.1 = 0 then (1, 1) else (x.1 - 1, 0))
  else (if x.1 + 1 = n then (x.1 - 1, 0) else (x.1 + 1, 1))

/-- The states of the walk that occur: colour `0` never in the south-east corner, colour `1`
never in the south-west corner. -/
def LsOk (n : ℕ) (x : ℕ × Fin 2) : Prop := x.1 < n ∧ (x.2 = 0 → x.1 + 1 < n) ∧ (x.2 = 1 → 1 ≤ x.1)

lemma lone_S {r y : ℕ} {s : St} {c : Fin 2} {z : ℕ × ℕ} {cz : Fin 2} (hm : r + 2 = m)
    (hn : 3 ≤ n) (hv : LsOk n (y, c))
    (hs : (s.p = (r + 1, y) ∧ s.q = z ∧ s.b = cz) ∨ (s.q = (r + 1, y) ∧ s.p = z ∧ s.a = cz))
    (hz : (r + 1, y) ≠ z) (hfar : ∀ d, nbrPos m n (r + 1, y) d ≠ some z) :
    mvR m n s (r + 1, y) c = ⟨(r + 1, (Ls n (y, c)).1), (Ls n (y, c)).2⟩ := by
  obtain ⟨hy, h0, h1⟩ := hv
  obtain rfl | rfl : c = 0 ∨ c = 1 := by fin_cases c <;> simp
  · simp only at h0 h1 ⊢
    have hy' : y + 1 < n := by simpa using h0
    by_cases hy0 : y = 0
    · subst hy0
      have hL : Ls n (0, 0) = (1, 1) := by simp [Ls]
      rw [hL]
      exact Eq.trans (mvR_far hs hz hfar exs (by trule)) (moveG_step (nb1 (by omega) (by omega)) _)
    · obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
      have hL : Ls n (y' + 1, 0) = (y', 0) := by simp [Ls]
      rw [hL]
      exact Eq.trans (mvR_far hs hz hfar exs (by trule))
        (moveG_step (nb3 (by omega) (by omega) (by omega)) _)
  · simp only at h0 h1 ⊢
    have hy1 : 1 ≤ y := by simpa using h1
    by_cases hyn : y + 1 = n
    · have hL : Ls n (y, 1) = (y - 1, 0) := by simp [Ls, hyn]
      rw [hL]
      exact Eq.trans (mvR_far hs hz hfar exs (by trule))
        (moveG_step (nb3 (by omega) (by omega) (by omega)) _)
    · have hL : Ls n (y, 1) = (y + 1, 1) := by simp [Ls, hyn]
      rw [hL]
      exact Eq.trans (mvR_far hs hz hfar exs (by trule)) (moveG_step (nb1 (by omega) (by omega)) _)

lemma lsOk_next {n : ℕ} (hn : 2 ≤ n) {x : ℕ × Fin 2} (h : LsOk n x) : LsOk n (Ls n x) := by
  obtain ⟨y, c⟩ := x
  obtain ⟨hy, h0, h1⟩ := h
  fin_cases c <;> simp only [Ls] at h0 h1 ⊢ <;> split_ifs <;> simp_all [LsOk] <;> omega

/-- **Two robots alone on the south wall** walk independently. -/
lemma st_lone2 {r y z : ℕ} {a b : Fin 2} (hm : r + 2 = m) (hn : 3 ≤ n) (hy : LsOk n (y, a))
    (hz : LsOk n (z, b)) (hyz : y + 2 ≤ z ∨ z + 2 ≤ y) :
    nextS m n ⟨(r + 1, y), a, (r + 1, z), b⟩ =
      ⟨(r + 1, (Ls n (y, a)).1), (Ls n (y, a)).2, (r + 1, (Ls n (z, b)).1), (Ls n (z, b)).2⟩ :=
  nextS_mk (lone_S hm hn hy (Or.inl ⟨rfl, rfl, rfl⟩) (by simp; omega) (far_of (by simp; omega)))
    (lone_S hm hn hz (Or.inr ⟨rfl, rfl, rfl⟩) (by simp; omega) (far_of (by simp; omega)))

/-! ### The two walkers of a crossing -/

/-- The west walker, from column `c` with colour `0`. -/
def pw (c t : ℕ) : ℕ × Fin 2 := if t ≤ c then (c - t, 0) else (t - c, 1)

/-- The east walker, from column `c + 3` with colour `1`, on a row of `n` nodes. -/
def qw (n c t : ℕ) : ℕ × Fin 2 := if t + c + 4 ≤ n then (c + 3 + t, 1) else (2 * n - 5 - c - t, 0)

lemma pw_ok {n c t : ℕ} (hc : c + 4 ≤ n) (ht : t + 3 ≤ n) : LsOk n (pw c t) := by
  unfold pw LsOk
  by_cases h : t ≤ c
  · rw [if_pos h]; simp; omega
  · rw [if_neg h]; simp; omega

lemma qw_ok {n c t : ℕ} (hc : c + 4 ≤ n) (ht : t + 3 ≤ n) : LsOk n (qw n c t) := by
  unfold qw LsOk
  by_cases h : t + c + 4 ≤ n
  · rw [if_pos h]; simp; omega
  · rw [if_neg h]; simp; omega

lemma pw_next {n c t : ℕ} (hc : c + 4 ≤ n) (ht : t + 3 ≤ n) : Ls n (pw c t) = pw c (t + 1) := by
  unfold pw Ls
  rcases lt_trichotomy t c with h | h | h
  · rw [if_pos (le_of_lt h), if_pos (show t + 1 ≤ c by omega)]
    simp only [ite_true]
    rw [if_neg (show c - t ≠ 0 by omega)]
    simp only [Prod.mk.injEq, and_true]; omega
  · subst h
    rw [if_pos le_rfl, if_neg (show ¬ t + 1 ≤ t by omega)]
    simp
  · rw [if_neg (show ¬ t ≤ c by omega), if_neg (show ¬ t + 1 ≤ c by omega)]
    simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, one_ne_zero]
    rw [if_neg (show ¬ t - c + 1 = n by omega)]
    simp only [Prod.mk.injEq, and_true]; omega

lemma qw_next {n c t : ℕ} (hc : c + 4 ≤ n) (ht : t + 4 ≤ n) :
    Ls n (qw n c t) = qw n c (t + 1) := by
  unfold qw Ls
  by_cases h1 : t + c + 4 ≤ n
  · rw [if_pos h1]
    simp only [Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ite_false, one_ne_zero]
    by_cases h2 : t + c + 4 = n
    · rw [if_pos (show c + 3 + t + 1 = n by omega), if_neg (show ¬ t + 1 + c + 4 ≤ n by omega)]
      simp only [Prod.mk.injEq, and_true]; omega
    · rw [if_neg (show ¬ c + 3 + t + 1 = n by omega), if_pos (show t + 1 + c + 4 ≤ n by omega)]
      simp only [Prod.mk.injEq, and_true]; omega
  · rw [if_neg h1, if_neg (show ¬ t + 1 + c + 4 ≤ n by omega)]
    simp only [ite_true]
    rw [if_neg (show 2 * n - 5 - c - t ≠ 0 by omega)]
    simp only [Prod.mk.injEq, and_true]; omega

lemma pw_qw_far {n c t : ℕ} (hc : c + 4 ≤ n) (ht : t + 4 ≤ n) :
    (pw c t).1 + 2 ≤ (qw n c t).1 ∨ (qw n c t).1 + 2 ≤ (pw c t).1 := by
  left
  unfold pw qw
  by_cases h1 : t ≤ c <;> by_cases h2 : t + c + 4 ≤ n <;> simp only [h1, h2, if_true, if_false] <;>
    omega

/-- The walkers' state at time `t`. -/
def wst (r n c t : ℕ) : St :=
  ⟨(r + 1, (pw c t).1), (pw c t).2, (r + 1, (qw n c t).1), (qw n c t).2⟩

/-- **The walk of a crossing**: from the split (columns `c`, `c + 3`) to the meeting (columns
`n - 3 - c`, `n - 2 - c`), in `n - 3` rounds. -/
lemma tour_walkers {r c : ℕ} (hm : r + 2 = m) (hc : c + 4 ≤ n) :
    Tour m n (wst r n c 0) (wst r n c (n - 3))
      (fun v => ∃ i ≤ n - 3, Occ (wst r n c i) v) :=
  tour_walk (wst r n c) (n - 3) (fun i hi => by
    have e := st_lone2 (m := m) (r := r) (y := (pw c i).1) (a := (pw c i).2) (z := (qw n c i).1)
      (b := (qw n c i).2) hm (by omega) (pw_ok hc (by omega)) (qw_ok hc (by omega))
      (pw_qw_far hc (by omega))
    rw [pw_next hc (by omega), qw_next hc (by omega)] at e
    exact e)

lemma wst_zero {r n c : ℕ} (hc : c + 4 ≤ n) : wst r n c 0 = ⟨(r + 1, c), 0, (r + 1, c + 3), 1⟩ := by
  simp [wst, pw, qw, hc]

lemma wst_end {r n c : ℕ} (hc : c + 4 ≤ n) :
    wst r n c (n - 3) = ⟨(r + 1, n - 3 - c), 1, (r + 1, n - 2 - c), 0⟩ := by
  unfold wst pw qw
  have h1 : ¬ n - 3 ≤ c := by omega
  have h2 : ¬ n - 3 + c + 4 ≤ n := by omega
  simp only [h1, h2, if_false, St.mk.injEq, Prod.mk.injEq, true_and, and_true]
  omega

/-- The walkers occupy the whole south row. -/
lemma walkers_cover {r n c y : ℕ} (hc : c + 4 ≤ n) (hy : y < n) (hy' : y ≠ c + 1)
    (hy'' : y ≠ c + 2) : ∃ i ≤ n - 3, Occ (wst r n c i) (r + 1, y) := by
  by_cases h : y ≤ c
  · refine ⟨c - y, by omega, Or.inl ?_⟩
    unfold wst pw; simp; omega
  · refine ⟨y - c - 3, by omega, Or.inr ?_⟩
    unfold wst qw
    have : y - c - 3 + c + 4 ≤ n := by omega
    simp [this]; omega

/-! ### The meeting -/

lemma st_meet1 {r y : ℕ} (hm : r + 2 = m) (hy : y + 4 ≤ n) :
    nextS m n ⟨(r + 1, y + 1), 1, (r + 1, y + 2), 0⟩ = ⟨(r + 1, y), 0, (r + 1, y + 1), 0⟩ :=
  nextS_mk (padj 1 (nb1 (by omega) (by omega)) (nb3 (by omega) (by omega) (by omega)))
    (qadj 3 (nb3 (by omega) (by omega) (by omega)) (nb3 (by omega) (by omega) (by omega)))

lemma st_meet2 {r y : ℕ} (hm : r + 2 = m) (h1 : 1 ≤ y) (hy : y + 3 ≤ n) :
    nextS m n ⟨(r + 1, y), 0, (r + 1, y + 1), 0⟩ = ⟨(r + 1, y), 1, (r, y + 1), 0⟩ :=
  nextS_mk (padjs 1 (nb1 (by omega) (by omega)))
    (qadj 3 (nb3 (by omega) (by omega) (by omega)) (nb0 (by omega) (by omega) (by omega)))

lemma st_meet3 {r y : ℕ} (hm : r + 2 = m) (h1 : 1 ≤ y) (hr : 1 ≤ r) (hy : y + 3 ≤ n) :
    nextS m n ⟨(r + 1, y), 1, (r, y + 1), 0⟩ = ⟨(r + 1, y + 1), 1, (r, y + 1), 1⟩ :=
  nextS_mk (pfar (nb1 (by omega) (by omega))) qfars

lemma st_meet4 {r y : ℕ} (hm : r + 2 = m) (h1 : 1 ≤ y) (hr : 1 ≤ r) (hy : y + 3 ≤ n) :
    nextS m n ⟨(r + 1, y + 1), 1, (r, y + 1), 1⟩ = ⟨(r + 1, y), 1, (r + 1, y + 1), 1⟩ :=
  nextS_mk (padj 0 (nb0 (by omega) (by omega) (by omega)) (nb3 (by omega) (by omega) (by omega)))
    (qadj 2 (nb2 (by omega) (by omega)) (nb2 (by omega) (by omega)))

lemma st_meet5 {r y : ℕ} (hm : r + 2 = m) (h1 : 1 ≤ y) (hr : 1 ≤ r) (hy : y + 3 ≤ n) :
    nextS m n ⟨(r + 1, y), 1, (r + 1, y + 1), 1⟩ = ⟨(r, y), 1, (r, y + 1), 0⟩ :=
  nextS_mk (padj 1 (nb1 (by omega) (by omega)) (nb0 (by omega) (by omega) (by omega)))
    (qadj 3 (nb3 (by omega) (by omega) (by omega)) (nb0 (by omega) (by omega) (by omega)))

/-! ### The crossing `V1` -/

/-- What a crossing occupies: the south row, and the two columns of the run below row `0`. -/
def Cv (m n c : ℕ) (v : ℕ × ℕ) : Prop :=
  (v.1 + 1 = m ∧ v.2 < n) ∨ (1 ≤ v.1 ∧ v.1 < m ∧ (v.2 = c ∨ v.2 = c + 1))

lemma tour_cast {s t s' t' : St} {V : ℕ × ℕ → Prop} (h : Tour m n s t V) (hs : s = s')
    (ht : t = t') : Tour m n s' t' V := by subst hs; subst ht; exact h

lemma tour_iter (k : ℕ) (s : St) :
    Tour m n s ((nextS m n)^[k] s) (fun v => ∃ i ≤ k, Occ ((nextS m n)^[i] s) v) :=
  ⟨k, Or.inl rfl, fun v h => h⟩

/-- The south run and the split: from `SR (c + 1)` to the two walkers on the south row. -/
lemma tour_runsplit {r c : ℕ} (hm : r + 2 = m) (hc : c + 4 ≤ n) :
    Tour m n ⟨(1, c + 1), 0, (1, c + 2), 1⟩ ⟨(r + 1, c), 0, (r + 1, c + 3), 1⟩
      (fun v => (1 ≤ v.1 ∧ v.1 < m ∧ (v.2 = c + 1 ∨ v.2 = c + 2))) := by
  have h1 := tour_iter (m := m) (n := n) r ⟨(1, c + 1), 0, (1, c + 2), 1⟩
  have e1 : (nextS m n)^[r] ⟨(1, c + 1), 0, (1, c + 2), 1⟩ = ⟨(r + 1, c + 1), 0, (r + 1, c + 2), 1⟩ := by
    rw [iter_run (m := m) (n := n) (c := c + 1) (by omega) (by omega) r (by omega)]
    simp only [St.mk.injEq, Prod.mk.injEq, and_true, true_and]; omega
  rw [e1] at h1
  have h2 := tour_step (st_split (m := m) (n := n) (r := r) (c := c) hm (by omega) (by omega))
  refine tour_mono (tour_trans h1 h2) (fun v hv => ?_)
  obtain ⟨x, y⟩ := v
  obtain ⟨hv1, hv2, hv3⟩ := hv
  simp only at hv1 hv2 hv3
  refine Or.inl ⟨x - 1, by omega, ?_⟩
  rw [iter_run (m := m) (n := n) (c := c + 1) (by omega) (by omega) (x - 1) (by omega)]
  unfold Occ
  rcases hv3 with rfl | rfl
  · left; simp only [Prod.mk.injEq, and_true]; omega
  · right; simp only [Prod.mk.injEq, and_true]; omega

/-- **The crossing `V1`**: from `SR (c + 1)` to `NR (n - 4 - c)`, for `c + 5 ≤ n`, on a grid of
`m = r + 2 ≥ 3` rows.  It occupies the south row and the columns `c + 1`, `c + 2`. -/
lemma tour_V1 {r c : ℕ} (hm : r + 2 = m) (hr : 1 ≤ r) (hc : c + 5 ≤ n) :
    Tour m n ⟨(1, c + 1), 0, (1, c + 2), 1⟩ ⟨(r, n - 4 - c), 1, (r, n - 3 - c), 0⟩
      (Cv m n (c + 1)) := by
  have h1 := tour_runsplit (m := m) (n := n) (r := r) (c := c) hm (by omega)
  have h2 := tour_cast (tour_walkers (m := m) (n := n) (r := r) (c := c) hm (by omega)) (wst_zero (n := n) (by omega))
    (wst_end (n := n) (by omega))
  obtain ⟨y, hy⟩ : ∃ y, y + 1 = n - 3 - c := ⟨n - 4 - c, by omega⟩
  have e1 : (⟨(r + 1, n - 3 - c), 1, (r + 1, n - 2 - c), 0⟩ : St) =
      ⟨(r + 1, y + 1), 1, (r + 1, y + 2), 0⟩ := by
    simp only [St.mk.injEq, Prod.mk.injEq, and_true, true_and]; omega
  rw [e1] at h2
  have h3 := tour_step (st_meet1 (m := m) (n := n) (r := r) (y := y) hm (by omega))
  have h4 := tour_step (st_meet2 (m := m) (n := n) (r := r) (y := y) hm (by omega) (by omega))
  have h5 := tour_step (st_meet3 (m := m) (n := n) (r := r) (y := y) hm (by omega) hr (by omega))
  have h6 := tour_step (st_meet4 (m := m) (n := n) (r := r) (y := y) hm (by omega) hr (by omega))
  have h7 := tour_step (st_meet5 (m := m) (n := n) (r := r) (y := y) hm (by omega) hr (by omega))
  have e2 : (⟨(r, y), 1, (r, y + 1), 0⟩ : St) = ⟨(r, n - 4 - c), 1, (r, n - 3 - c), 0⟩ := by
    simp only [St.mk.injEq, Prod.mk.injEq, and_true, true_and]; omega
  rw [e2] at h7
  refine tour_mono (tour_trans h1 (tour_trans h2 (tour_trans h3 (tour_trans h4 (tour_trans h5
    (tour_trans h6 h7)))))) (fun v hv => ?_)
  obtain ⟨x, z⟩ := v
  rcases hv with ⟨hx, hz⟩ | ⟨hx1, hx2, hz⟩
  · simp only at hx hz
    by_cases hz1 : z = c + 1
    · exact Or.inl ⟨by simp; omega, by simp; omega, by simp; omega⟩
    · by_cases hz2 : z = c + 2
      · exact Or.inl ⟨by simp; omega, by simp; omega, by simp; omega⟩
      · right; left
        have := walkers_cover (r := r) (n := n) (c := c) (y := z) (by omega) hz hz1 hz2
        rw [show x = r + 1 by omega]
        exact this
  · simp only at hx1 hx2 hz
    exact Or.inl ⟨hx1, hx2, by omega⟩

/-! ### The turn `T` -/

lemma st_t2 {r : ℕ} (hm : r + 2 = m) (hr : 1 ≤ r) (hn : 4 ≤ n) :
    nextS m n ⟨(r + 1, 0), 0, (r + 1, 1), 0⟩ = ⟨(r, 0), 0, (r, 1), 0⟩ :=
  nextS_mk (padj 1 (nb1 (by omega) (by omega)) (nb0 (by omega) (by omega) (by omega)))
    (qadj 3 (nb3 (by omega) (by omega) (by omega)) (nb0 (by omega) (by omega) (by omega)))

lemma st_t3 {k : ℕ} (hk : k + 2 < m) (hn : 4 ≤ n) :
    nextS m n ⟨(k + 1, 0), 0, (k + 1, 1), 0⟩ = ⟨(k, 0), 1, (k, 1), 1⟩ :=
  nextS_mk (padj 1 (nb1 (by omega) (by omega)) (nb0 (by omega) (by omega) (by omega)))
    (qadj 3 (nb3 (by omega) (by omega) (by omega)) (nb0 (by omega) (by omega) (by omega)))

lemma st_t4 {k : ℕ} (hk : k + 2 < m) (hn : 4 ≤ n) :
    nextS m n ⟨(k + 1, 0), 1, (k + 1, 1), 1⟩ = ⟨(k, 0), 1, (k + 1, 0), 1⟩ :=
  nextS_mk (padj 1 (nb1 (by omega) (by omega)) (nb0 (by omega) (by omega) (by omega)))
    (qadj 3 (nb3 (by omega) (by omega) (by omega)) (nb3 (by omega) (by omega) (by omega)))

lemma st_t5 {k : ℕ} (hk1 : 1 ≤ k) (hk : k + 2 < m) (hn : 4 ≤ n) :
    nextS m n ⟨(k, 0), 1, (k + 1, 0), 1⟩ = ⟨(k, 1), 1, (k + 1, 1), 0⟩ :=
  nextS_mk (padj 2 (nb2 (by omega) (by omega)) (nb1 (by omega) (by omega)))
    (qadj 0 (nb0 (by omega) (by omega) (by omega)) (nb1 (by omega) (by omega)))

lemma st_t5c (hm : 3 ≤ m) (hn : 4 ≤ n) :
    nextS m n ⟨(0, 0), 1, (1, 0), 1⟩ = ⟨(0, 1), 1, (1, 1), 0⟩ :=
  nextS_mk (padj 2 (nb2 (by omega) (by omega)) (nb1 (by omega) (by omega)))
    (qadj 0 (nb0 (by omega) (by omega) (by omega)) (nb1 (by omega) (by omega)))

/-- The pair on column `1`, rows `k`, `k + 1`, colours `1`, `0`: it runs east. -/
def Zs (k : ℕ) : St := ⟨(k, 1), 1, (k + 1, 1), 0⟩

/-- What the turn occupies besides `Cv`: columns `0`, `1` of the rows `k … k + 2`. -/
def Ct (k : ℕ) (v : ℕ × ℕ) : Prop := k ≤ v.1 ∧ v.1 ≤ k + 2 ∧ v.2 ≤ 1

/-- **The turn `T`**: from `SR (n - 3)` to `Zs (m - 4)`, on a grid with `m = k + 4 ≥ 4` rows and
`n ≥ 4` columns. -/
lemma tour_T {k : ℕ} (hm : k + 4 = m) (hn : 4 ≤ n) :
    Tour m n ⟨(1, n - 3), 0, (1, n - 2), 1⟩ (Zs k) (fun v => Cv m n (n - 3) v ∨ Ct k v) := by
  have h1 := tour_runsplit (m := m) (n := n) (r := k + 2) (c := n - 4) (by omega) (by omega)
  have e0 : (⟨(1, n - 4 + 1), 0, (1, n - 4 + 2), 1⟩ : St) = ⟨(1, n - 3), 0, (1, n - 2), 1⟩ := by
    simp only [St.mk.injEq, Prod.mk.injEq, and_true, true_and]; omega
  rw [e0] at h1
  have h2 := tour_cast (tour_walkers (m := m) (n := n) (r := k + 2) (c := n - 4) (by omega)
    (by omega)) (wst_zero (n := n) (by omega)) (wst_end (n := n) (by omega))
  have e1 : (⟨(k + 2 + 1, n - 3 - (n - 4)), 1, (k + 2 + 1, n - 2 - (n - 4)), 0⟩ : St) =
      ⟨(k + 2 + 1, 0 + 1), 1, (k + 2 + 1, 0 + 2), 0⟩ := by
    simp only [St.mk.injEq, Prod.mk.injEq, and_true, true_and]; omega
  rw [e1] at h2
  have h3 := tour_step (st_meet1 (m := m) (n := n) (r := k + 2) (y := 0) (by omega) (by omega))
  have h4 := tour_step (st_t2 (m := m) (n := n) (r := k + 2) (by omega) (by omega) hn)
  have h5 := tour_step (st_t3 (m := m) (n := n) (k := k + 1) (by omega) hn)
  have h6 := tour_step (st_t4 (m := m) (n := n) (k := k) (by omega) hn)
  have h7 : Tour m n ⟨(k, 0), 1, (k + 1, 0), 1⟩ (Zs k)
      (fun v => Occ ⟨(k, 0), 1, (k + 1, 0), 1⟩ v ∨ Occ (Zs k) v) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact tour_step (st_t5c (m := m) (n := n) (by omega) hn)
    · exact tour_step (st_t5 (m := m) (n := n) (k := k) hk (by omega) hn)
  refine tour_mono (tour_trans h1 (tour_trans h2 (tour_trans h3 (tour_trans h4 (tour_trans h5
    (tour_trans h6 h7)))))) (fun v hv => ?_)
  obtain ⟨x, z⟩ := v
  rcases hv with ⟨⟨hx, hz⟩ | ⟨hx1, hx2, hz⟩⟩ | ⟨hx1, hx2, hz⟩
  · simp only at hx hz
    by_cases hz1 : z = n - 4 + 1
    · exact Or.inl ⟨by simp; omega, by simp; omega, by simp; omega⟩
    · by_cases hz2 : z = n - 4 + 2
      · exact Or.inl ⟨by simp; omega, by simp; omega, by simp; omega⟩
      · right; left
        have := walkers_cover (r := k + 2) (n := n) (c := n - 4) (y := z) (by omega) hz hz1 hz2
        rw [show x = k + 2 + 1 by omega]
        exact this
  · simp only at hx1 hx2 hz
    exact Or.inl ⟨hx1, hx2, by omega⟩
  · simp only at hx1 hx2 hz
    unfold Occ Zs
    rcases (show x = k ∨ x = k + 1 ∨ x = k + 2 by omega) with rfl | rfl | rfl <;>
      rcases (show z = 0 ∨ z = 1 by omega) with rfl | rfl
    · right; right; right; right; right; right; left; simp
    · right; right; right; right; right; right; right; left; simp
    · right; right; right; right; right; left; simp
    · right; right; right; right; right; left; simp
    · right; right; right; right; left; simp
    · right; right; right; right; left; simp

/-! ### The crossing northwards, the image of `V1` by the half turn -/

/-- A tour carried by the half turn, with its occupied nodes read back. -/
lemma tour_psi' {s t : St} {V W : ℕ × ℕ → Prop} (hs : OnG m n s) (h : Tour m n s t V)
    (hW : ∀ v : ℕ × ℕ, v.1 < m → v.2 < n → W v → V (m - 1 - v.1, n - 1 - v.2)) :
    Tour m n (psiS m n s) (psiS m n t) (fun v => v.1 < m ∧ v.2 < n ∧ W v) := by
  refine tour_mono (tour_psi hs h) (fun v ⟨h1, h2, h3⟩ => ⟨(m - 1 - v.1, n - 1 - v.2), hW v h1 h2 h3, ?_⟩)
  rw [psi_eq m n _ (by simp; omega) (by simp; omega)]
  obtain ⟨x, y⟩ := v
  simp only at h1 h2 ⊢
  simp only [Prod.mk.injEq]; omega

/-- **The crossing northwards**: from `NR (n - 3 - c)` to `SR (c + 2)` (the image of `V1` by the
half turn); it occupies the north row and the columns `n - 3 - c`, `n - 2 - c` above row
`m - 1`. -/
lemma tour_N {r c : ℕ} (hm : r + 2 = m) (hr : 1 ≤ r) (hc : c + 5 ≤ n) :
    Tour m n ⟨(r, n - 3 - c), 1, (r, n - 2 - c), 0⟩ ⟨(1, c + 2), 0, (1, c + 3), 1⟩
      (fun v => v.1 < m ∧ v.2 < n ∧ Cv m n (c + 1) (m - 1 - v.1, n - 1 - v.2)) := by
  have h := tour_psi' (m := m) (n := n) (W := fun v => Cv m n (c + 1) (m - 1 - v.1, n - 1 - v.2))
    (by unfold OnG; simp; omega) (tour_V1 (m := m) (n := n) (r := r) (c := c) hm hr hc)
    (fun v _ _ h => h)
  rw [psiS_eq m n _ (by unfold OnG; simp; omega), psiS_eq m n _ (by unfold OnG; simp; omega)] at h
  have e1 : (⟨(m - 1 - 1, n - 1 - (c + 1)), 0, (m - 1 - 1, n - 1 - (c + 2)), 1⟩ : St) =
      swap ⟨(r, n - 3 - c), 1, (r, n - 2 - c), 0⟩ := by
    simp only [swap, St.mk.injEq, Prod.mk.injEq, and_true, true_and]; omega
  have e2 : (⟨(m - 1 - r, n - 1 - (n - 4 - c)), 1, (m - 1 - r, n - 1 - (n - 3 - c)), 0⟩ : St) =
      swap ⟨(1, c + 2), 0, (1, c + 3), 1⟩ := by
    simp only [swap, St.mk.injEq, Prod.mk.injEq, and_true, true_and]; omega
  simp only at h
  rw [e1, e2] at h
  exact tour_swap_end (tour_swap_start h)

/-! ### The sweep of the columns -/

/-- What the crossings from `SR c` to the end of a sweep occupy (`d = n - 3 - c`): the south row
and the columns `c … n - 4 + d % 2` below the north row, if a crossing south happens; the north
row and the columns `2 + d % 2 … n - 2 - c` above the south row, if a crossing north happens. -/
def CS (m n c d : ℕ) (v : ℕ × ℕ) : Prop :=
  v.1 < m ∧ v.2 < n ∧ ((1 ≤ d ∧ (v.1 + 1 = m ∨ (c ≤ v.2 ∧ v.2 + 4 ≤ n + d % 2 ∧ 1 ≤ v.1))) ∨
    (2 ≤ d ∧ (v.1 = 0 ∨ (2 + d % 2 ≤ v.2 ∧ v.2 + 2 + c ≤ n ∧ v.1 + 2 ≤ m))))

/-- **A sweep of the columns, from `SR c`**: crossings south and north alternate, the column of the
crossing south grows by two, until `SR (n - 3)` or `NR 1`. -/
lemma chainS {r : ℕ} (hm : r + 2 = m) (hr : 1 ≤ r) : ∀ d c, c + 3 + d = n → 1 ≤ c →
    Tour m n ⟨(1, c), 0, (1, c + 1), 1⟩
      (if d % 2 = 0 then ⟨(1, n - 3), 0, (1, n - 2), 1⟩ else ⟨(r, 1), 1, (r, 2), 0⟩)
      (CS m n c d) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro c hd hc
    match d, ih with
    | 0, _ =>
      refine tour_mono (tour_cast (tour_refl m n _) rfl (by simp; omega)) (fun v hv => ?_)
      unfold CS at hv; omega
    | 1, _ =>
      have h := tour_V1 (m := m) (n := n) (r := r) (c := c - 1) hm hr (by omega)
      refine tour_mono (tour_cast h (by simp; omega) (by simp; omega)) (fun v hv => ?_)
      unfold CS at hv; unfold Cv; omega
    | d + 2, ih =>
      have h1 := tour_V1 (m := m) (n := n) (r := r) (c := c - 1) hm hr (by omega)
      have h2 := tour_N (m := m) (n := n) (r := r) (c := c) hm hr (by omega)
      have h3 := ih d (by omega) (c + 2) (by omega) (by omega)
      have e1 : (⟨(1, c - 1 + 1), 0, (1, c - 1 + 2), 1⟩ : St) = ⟨(1, c), 0, (1, c + 1), 1⟩ := by
        simp only [St.mk.injEq, Prod.mk.injEq, and_true, true_and]; omega
      have e2 : (⟨(r, n - 4 - (c - 1)), 1, (r, n - 3 - (c - 1)), 0⟩ : St) =
          ⟨(r, n - 3 - c), 1, (r, n - 2 - c), 0⟩ := by
        simp only [St.mk.injEq, Prod.mk.injEq, and_true, true_and]; omega
      rw [e1, e2] at h1
      have e3 : (if (d + 2) % 2 = 0 then (⟨(1, n - 3), 0, (1, n - 2), 1⟩ : St)
          else ⟨(r, 1), 1, (r, 2), 0⟩) =
          if d % 2 = 0 then ⟨(1, n - 3), 0, (1, n - 2), 1⟩ else ⟨(r, 1), 1, (r, 2), 0⟩ := by
        rw [show (d + 2) % 2 = d % 2 by omega]
      rw [e3]
      refine tour_mono (tour_trans h1 (tour_trans h2 h3)) (fun v hv => ?_)
      obtain ⟨x, y⟩ := v
      unfold CS at hv h3 ⊢
      unfold Cv
      simp only at hv ⊢
      omega

/-! ### The run north along the west wall, and the turn of a grid with four columns -/

lemma st_wr {k : ℕ} (hk : k + 2 < m) (hn : 3 ≤ n) :
    nextS m n ⟨(k + 1, 0), 1, (k + 1, 1), 0⟩ = ⟨(k, 0), 1, (k, 1), 0⟩ :=
  nextS_mk (padj 1 (nb1 (by omega) (by omega)) (nb0 (by omega) (by omega) (by omega)))
    (qadj 3 (nb3 (by omega) (by omega) (by omega)) (nb0 (by omega) (by omega) (by omega)))

lemma iter_wr {r : ℕ} (hr : r + 2 = m) (hn : 3 ≤ n) : ∀ j ≤ r,
    (nextS m n)^[j] ⟨(r, 0), 1, (r, 1), 0⟩ = ⟨(r - j, 0), 1, (r - j, 1), 0⟩ := by
  intro j
  induction j with
  | zero => intro _; rfl
  | succ j ih =>
    intro hj
    rw [Function.iterate_succ_apply', ih (by omega)]
    have e : (⟨(r - j, 0), 1, (r - j, 1), 0⟩ : St) = ⟨(r - (j + 1) + 1, 0), 1, (r - (j + 1) + 1, 1), 0⟩ := by
      simp only [St.mk.injEq, Prod.mk.injEq, and_true, true_and]; omega
    rw [e, st_wr (by omega) hn]

lemma st_s4a (hm : 3 ≤ m) (hn : 4 ≤ n) :
    nextS m n ⟨(0, 0), 1, (0, 1), 0⟩ = ⟨(0, 1), 0, (0, 2), 0⟩ :=
  nextS_mk (padj 1 (nb1 (by omega) (by omega)) (nb1 (by omega) (by omega)))
    (qadj 3 (nb3 (by omega) (by omega) (by omega)) (nb1 (by omega) (by omega)))

lemma st_s4b (hm : 3 ≤ m) (hn : 4 ≤ n) :
    nextS m n ⟨(0, 1), 0, (0, 2), 0⟩ = ⟨(1, 1), 0, (0, 2), 1⟩ :=
  nextS_mk (padj 1 (nb1 (by omega) (by omega)) (nb2 (by omega) (by omega)))
    (qadjs 3 (nb3 (by omega) (by omega) (by omega)))

lemma st_s4c (hm : 3 ≤ m) (hn : 4 ≤ n) :
    nextS m n ⟨(1, 1), 0, (0, 2), 1⟩ = ⟨(1, 1), 1, (0, 1), 1⟩ :=
  nextS_mk pfars (qfar (nb3 (by omega) (by omega) (by omega)))

lemma st_s4d (hm : 3 ≤ m) (hn : 4 ≤ n) :
    nextS m n ⟨(1, 1), 1, (0, 1), 1⟩ = ⟨(0, 1), 1, (0, 2), 1⟩ :=
  nextS_mk (padj 0 (nb0 (by omega) (by omega) (by omega)) (nb0 (by omega) (by omega) (by omega)))
    (qadj 2 (nb2 (by omega) (by omega)) (nb1 (by omega) (by omega)))

lemma st_s4e (hm : 3 ≤ m) (hn : 4 ≤ n) :
    nextS m n ⟨(0, 1), 1, (0, 2), 1⟩ = ⟨(1, 1), 0, (1, 2), 1⟩ :=
  nextS_mk (padj 1 (nb1 (by omega) (by omega)) (nb2 (by omega) (by omega)))
    (qadj 3 (nb3 (by omega) (by omega) (by omega)) (nb2 (by omega) (by omega)))

/-- **The turn of a grid with four columns** (or more): from `NR 0` (on column `0` and `1`) to
`SR 1`: the pair runs north along the west wall, and turns at the top. -/
lemma tour_S4 {r : ℕ} (hm : r + 2 = m) (hr : 1 ≤ r) (hn : 4 ≤ n) :
    Tour m n ⟨(r, 0), 1, (r, 1), 0⟩ ⟨(1, 1), 0, (1, 2), 1⟩
      (fun v => (v.2 ≤ 1 ∧ v.1 ≤ r) ∨ (v.1 ≤ 1 ∧ v.2 = 2)) := by
  have h1 := tour_iter (m := m) (n := n) r ⟨(r, 0), 1, (r, 1), 0⟩
  rw [iter_wr hm (by omega) r le_rfl, Nat.sub_self] at h1
  have h2 := tour_step (st_s4a (m := m) (n := n) (by omega) hn)
  have h3 := tour_step (st_s4b (m := m) (n := n) (by omega) hn)
  have h4 := tour_step (st_s4c (m := m) (n := n) (by omega) hn)
  have h5 := tour_step (st_s4d (m := m) (n := n) (by omega) hn)
  have h6 := tour_step (st_s4e (m := m) (n := n) (by omega) hn)
  refine tour_mono (tour_trans h1 (tour_trans h2 (tour_trans h3 (tour_trans h4 (tour_trans h5
    h6))))) (fun v hv => ?_)
  obtain ⟨x, y⟩ := v
  rcases hv with ⟨hy, hx⟩ | ⟨hx, hy⟩
  · simp only at hy hx
    left
    refine ⟨r - x, by omega, ?_⟩
    rw [iter_wr hm (by omega) (r - x) (by omega)]
    unfold Occ
    rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl
    · left; simp only [Prod.mk.injEq, and_true]; omega
    · right; simp only [Prod.mk.injEq, and_true]; omega
  · simp only at hx hy
    subst hy
    rcases (show x = 0 ∨ x = 1 by omega) with rfl | rfl
    · right; left; right; unfold Occ; simp
    · right; right; right; right; right; right; unfold Occ; simp

/-- What a sweep's phase occupies. -/
def PhC (m n : ℕ) (v : ℕ × ℕ) : Prop :=
  (n = 4 ∧ ((v.2 ≤ 1 ∧ v.1 + 2 ≤ m) ∨ (v.1 ≤ 1 ∧ v.2 = 2))) ∨
    (6 ≤ n ∧ v.1 < m ∧ v.2 < n ∧ Cv m n 2 (m - 1 - v.1, n - 1 - v.2)) ∨
    (6 ≤ n ∧ CS m n 3 (n - 6) v)

/-- **The phase of a sweep of the columns**: from `NR (n - 4)` to `SR (n - 3)` (`n` even) or to
its image by the half turn (`n` odd), for `n ≥ 4`. -/
lemma tour_phase {r : ℕ} (hm : r + 2 = m) (hr : 1 ≤ r) (hn : 4 ≤ n) :
    Tour m n ⟨(r, n - 4), 1, (r, n - 3), 0⟩
      (if n % 2 = 0 then ⟨(1, n - 3), 0, (1, n - 2), 1⟩
        else psiS m n ⟨(1, n - 3), 0, (1, n - 2), 1⟩) (PhC m n) := by
  rcases (show n = 4 ∨ n = 5 ∨ 6 ≤ n by omega) with rfl | rfl | h6
  · refine tour_mono (tour_S4 hm hr le_rfl) (fun v hv => ?_)
    unfold PhC at hv
    rcases hv with ⟨-, hv⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · omega
    · omega
    · omega
  · rw [if_neg (by norm_num), psiS_eq m 5 _ (by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega)]
    refine ⟨0, Or.inr ?_, fun v hv => ?_⟩
    · simp only [Function.iterate_zero, id_eq, swap, St.mk.injEq, Prod.mk.injEq, and_true,
        true_and]; omega
    · unfold PhC at hv; omega
  · have h1 := tour_N (m := m) (n := n) (r := r) (c := 1) hm hr (by omega)
    have h2 := chainS (m := m) (n := n) hm hr (n - 6) 3 (by omega) (by omega)
    have e1 : (⟨(r, n - 3 - 1), 1, (r, n - 2 - 1), 0⟩ : St) = ⟨(r, n - 4), 1, (r, n - 3), 0⟩ := by
      simp only [St.mk.injEq, Prod.mk.injEq, and_true, true_and]; omega
    rw [e1] at h1
    have h3 : Tour m n (if (n - 6) % 2 = 0 then (⟨(1, n - 3), 0, (1, n - 2), 1⟩ : St)
        else ⟨(r, 1), 1, (r, 2), 0⟩)
        (if n % 2 = 0 then ⟨(1, n - 3), 0, (1, n - 2), 1⟩
          else psiS m n ⟨(1, n - 3), 0, (1, n - 2), 1⟩) (fun _ => False) := by
      by_cases hp : n % 2 = 0
      · rw [if_pos (show (n - 6) % 2 = 0 by omega), if_pos hp]; exact tour_of_eq rfl
      · rw [if_neg (show ¬ (n - 6) % 2 = 0 by omega), if_neg hp,
          psiS_eq m n _ (by unfold OnG; simp; omega)]
        refine ⟨0, Or.inr ?_, fun v hv => hv.elim⟩
        simp only [Function.iterate_zero, id_eq, swap, St.mk.injEq, Prod.mk.injEq, and_true,
          true_and]; omega
    refine tour_mono (tour_trans h1 (tour_trans h2 h3)) (fun v hv => ?_)
    unfold PhC at hv
    rcases hv with ⟨h, -⟩ | hv | ⟨-, hv⟩
    · omega
    · exact Or.inl ⟨hv.2.1, hv.2.2.1, hv.2.2.2⟩
    · exact Or.inr (Or.inl hv)

end steps





end MobilityMatters.Theorems.GridPerpetualTwoColourTable

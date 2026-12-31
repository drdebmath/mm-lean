/-
Interface of a port (design file, NOT part of the library; checked with
  lake env lean search/grid-two-colour-fixed-start/interface.lean
from the root of the repository: no error, only "declaration uses sorry" for the statements a
port has to prove; every `#eval` prints `true`).

Report: proof/grid-two-colour-fixed-start.md.  Two robots, two colours, ONE start for every grid:
`SStar = <(0,0), colour 0; (0,1), colour 1>`.
* proved here: `Rw_rot4` (kernel), `Rw_rot`, `world_move`, `wstep_toC`, `stepC_world`,
  `runC_iter`, `iter_fixed`, `solvesC_of_halts`, `start_const`, and, from `s0_halts`,
  `twoColFixed_solves`, `fixed_start_two_colours` and the row terms;
* `sorry`: the one-round statements and the lemmas of Section 4 of the report, with signatures.
The glue is the one of search/grid-two-colour-lower/interface.lean, word for word.
-/
import MobilityMatters.Theorems.GridPerpetualTwoColourTable
import MobilityMatters.Survey.ExplorationLuminous.Models
import MobilityMatters.Survey.ExplorationLuminous.GridTwoChiralityRows

namespace MobilityMatters.Theorems.GridStopTwoColourFixedStart

open MobilityMatters.Formalization
open MobilityMatters.Theorems.GridThreeRobotsTwoColours (Dir rot nbrPos Move allNodes)
open MobilityMatters.Assemble.LuminousGrid (GCell GBot GConfig countG contentG nbhdG GridAlgo
  StartOnGrid)
open MobilityMatters.Assemble.LuminousGridVariants (rots canonR viewR stepC runC AdmissibleC moveG
  SolvesC visitedC)
open MobilityMatters.Theorems.GridPerpetualVTwo22 (sig nbr_sig sig_lt)
open MobilityMatters.Theorems.GridPerpetualTwoColourTable (Cl cl isR wl ol dn ocOf sideRel cornerOf
  mvMap g4 g4_eta mvMap_rot_comp mvMap_rot0 St toC fc contentG_toC fn nbhdG_toC rots_rot
  moveG_mvMap sigS swap OnG Occ moveG_lt)


/-- The table (search/grid-two-colour-fixed-start/v3.py): 26 entries; every other view: stay,
keep the colour. -/
def tab : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, 0, 0, 0 => some (0, 0)
  | 0, 2, 0, 0 => some (0, 2)
  | 0, 2, 0, 1 => some (0, 2)
  | 0, 2, 1, 0 => some (1, 4)
  | 1, 0, 0, 0 => some (0, 1)
  | 1, 0, 1, 0 => some (1, 3)
  | 1, 1, 0, 1 => some (0, 2)
  | 1, 1, 1, 0 => some (1, 1)
  | 1, 2, 0, 0 => some (0, 1)
  | 1, 2, 1, 0 => some (1, 1)
  | 1, 3, 0, 0 => some (0, 0)
  | 1, 3, 0, 1 => some (0, 1)
  | 1, 3, 1, 0 => some (1, 1)
  | 1, 3, 1, 1 => some (1, 2)
  | 1, 4, 0, 1 => some (1, 1)
  | 1, 4, 1, 0 => some (1, 3)
  | 1, 4, 1, 1 => some (0, 2)
  | 2, 0, 0, 0 => some (1, 2)
  | 2, 0, 1, 0 => some (0, 1)
  | 2, 1, 0, 1 => some (0, 0)
  | 2, 1, 1, 0 => some (1, 0)
  | 2, 2, 0, 0 => some (0, 0)
  | 2, 2, 0, 1 => some (1, 1)
  | 2, 2, 1, 0 => some (1, 0)
  | 2, 3, 1, 0 => some (0, 1)
  | 2, 3, 1, 1 => some (1, 1)
  | _, _, _, _ => none

def act (wt rel : ℕ) (own : Fin 2) (oc : ℕ) (an : Dir) : Fin 2 × Move :=
  match tab wt rel own.val oc with
  | none => (own, .stay)
  | some (c, mv) =>
    (if c = 0 then 0 else 1,
      if mv = 0 then .stay
      else if wt = 0 then (if rel < 2 then .stay else .step (an + dn (mv - 1)))
      else if wt = 1 then .step (an + dn mv)
      else .step (an + dn (mv + 1)))

/-- The colour of the other robot on the robot's own node, if it is there (two robots). -/
def twc (own : Fin 2) : GCell → Option (Fin 2)
  | .wall => none
  | .node l => if l = [2, 0] then some 0 else if l = [0, 2] then some 1
      else if l = [1, 1] then some (if own = 0 then 1 else 0) else none

/-- **The rule** on a neighbourhood, in the frame of the view. -/
def Rw (col : Fin 2) (tow : Option (Fin 2)) (g : Dir → Cl) : Fin 2 × Move :=
  match tow with
  | some oc =>
    match wl g, ol g with
    | [w], [] => act 1 1 col oc.val w
    | [a, b], [] =>
      match cornerOf a b with
      | some w => act 2 1 col oc.val w
      | none => (col, .stay)
    | _, _ => (col, .stay)
  | none =>
    match wl g, ol g with
    | [], [] => act 0 0 col 0 0
    | [], [p] => if g p = .oth then (col, .stay) else act 0 2 col (ocOf (g p)) p
    | [w], [] => act 1 0 col 0 w
    | [w], [p] => if g p = .oth then (col, .stay) else act 1 (sideRel p w) col (ocOf (g p)) w
    | [a, b], [] =>
      match cornerOf a b with
      | some w => act 2 0 col 0 w
      | none => (col, .stay)
    | [a, b], [p] =>
      match cornerOf a b with
      | some w =>
        if g p = .oth then (col, .stay) else act 2 (if p = w + 2 then 2 else 3) col (ocOf (g p)) w
      | none => (col, .stay)
    | _, _ => (col, .stay)

lemma Rw_rot4 : ∀ (col : Fin 2) (tow : Option (Fin 2)) (a b c d : Cl) (k : Dir),
    mvMap (rot k) (Rw col tow (fun j => g4 a b c d (rot k j))) = Rw col tow (g4 a b c d) := by
  decide +kernel

def mvR (m n : ℕ) (s : St) (x : ℕ × ℕ) (c : Fin 2) : GBot 2 :=
  moveG m n x (Rw c (twc c (fc s x)) (fun d => cl (fn m n s x d))) id

def nextS (m n : ℕ) (s : St) : St :=
  ⟨(mvR m n s s.p s.a).pos, (mvR m n s s.p s.a).col, (mvR m n s s.q s.b).pos,
    (mvR m n s s.q s.b).col⟩

/-- **The start, the same on every grid.** -/
def SStar : St := ⟨(0, 0), 0, (0, 1), 1⟩

def s0 (_m _n : ℕ) : St := SStar


/-! ## Glue (proved here) -/

lemma Rw_rot (col : Fin 2) (tow : Option (Fin 2)) (g : Dir → Cl) (k : Dir) :
    mvMap (rot k) (Rw col tow (fun j => g (rot k j))) = Rw col tow g := by
  rw [g4_eta g]
  exact Rw_rot4 _ _ _ _ _ _ _

lemma world_move (m n : ℕ) (pos : ℕ × ℕ) (col : Fin 2) (tow : Option (Fin 2)) (N : Dir → GCell)
    (ρ : Dir → Dir) (hρ : ρ ∈ rots) (hreal : ∀ j, N (ρ j) = canonR N j) :
    moveG m n pos (Rw col tow (fun j => cl (canonR N j))) ρ =
      moveG m n pos (Rw col tow (fun d => cl (N d))) id := by
  have : (fun j => cl (canonR N j)) = fun j => cl (N (ρ j)) := by
    funext j; rw [← hreal j]
  rw [this]
  obtain ⟨k, rfl⟩ := rots_rot hρ
  rw [moveG_mvMap, Rw_rot col tow (fun d => cl (N d)) k]

def wstep (m n : ℕ) (c : GConfig 2 2) : GConfig 2 2 := fun i =>
  moveG m n (c i).pos
    (Rw (c i).col (twc (c i).col (contentG c (c i).pos)) (fun d => cl (nbhdG m n c (c i).pos d))) id

lemma wstep_toC (m n : ℕ) (s : St) : wstep m n (toC s) = toC (nextS m n s) := by
  funext i
  fin_cases i
  · show moveG m n s.p (Rw s.a (twc s.a (contentG (toC s) s.p))
        (fun d => cl (nbhdG m n (toC s) s.p d))) id = _
    rw [contentG_toC, nbhdG_toC]
    rfl
  · show moveG m n s.q (Rw s.b (twc s.b (contentG (toC s) s.q))
        (fun d => cl (nbhdG m n (toC s) s.q d))) id = _
    rw [contentG_toC, nbhdG_toC]
    rfl

/-- **The algorithm**: two robots, two colours, a start that does not depend on the grid. -/
def twoColFixed : GridAlgo where
  robots := 2
  colours := 2
  robots_pos := by norm_num
  colours_pos := by norm_num
  rule v := Rw v.own (twc v.own v.self) (fun j => cl (v.nb j))
  start m n := toC (s0 m n)

lemma stepC_world (m n : ℕ) (σ : Fin twoColFixed.robots → Dir → Dir) (c : GConfig 2 2)
    (hσ : ∀ i, σ i ∈ rots ∧ ∀ j, nbhdG m n c (c i).pos (σ i j) = canonR (nbhdG m n c (c i).pos) j) :
    stepC twoColFixed m n σ c = wstep m n c :=
  funext fun i => world_move m n _ _ _ _ _ (hσ i).1 (hσ i).2

theorem runC_iter (m n : ℕ) (σ : ℕ → Fin twoColFixed.robots → Dir → Dir)
    (hσ : AdmissibleC twoColFixed m n σ) :
    ∀ t, runC twoColFixed m n σ t = toC ((nextS m n)^[t] (s0 m n)) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    have hσt := hσ t
    rw [ih] at hσt
    show stepC twoColFixed m n (σ t) (runC twoColFixed m n σ t) = _
    rw [ih, stepC_world m n (σ t) _ hσt, wstep_toC, Function.iterate_succ_apply']

/-- From `s` the run reaches, in `k` rounds, a state that never changes, and every node of `V`
is occupied on the way. -/
def Halts (m n : ℕ) (s : St) (V : ℕ × ℕ → Prop) : Prop :=
  ∃ k, nextS m n ((nextS m n)^[k] s) = (nextS m n)^[k] s ∧
    ∀ v, V v → ∃ i ≤ k, Occ ((nextS m n)^[i] s) v

lemma iter_fixed {m n : ℕ} {u : St} (h : nextS m n u = u) : ∀ j, (nextS m n)^[j] u = u := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, h, ih]

/-- **A halting run that occupies every node solves terminating exploration.** -/
theorem solvesC_of_halts (m n : ℕ) (hon : OnG m n (s0 m n))
    (h : Halts m n (s0 m n) (fun v => v.1 < m ∧ v.2 < n)) : SolvesC twoColFixed m n := by
  obtain ⟨k, hfix, hc⟩ := h
  refine ⟨fun i => ?_, fun σ hσ => ⟨k, fun t ht => ?_, fun u hu => ?_⟩⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hon
    fin_cases i
    · exact ⟨h1, h2⟩
    · exact ⟨h3, h4⟩
  · rw [runC_iter m n σ hσ, runC_iter m n σ hσ, show t = (t - k) + k by omega,
      Function.iterate_add_apply, iter_fixed hfix]
  · obtain ⟨x, y⟩ := u
    have hu' : x < m ∧ y < n := by simpa [allNodes, Finset.mem_product] using hu
    obtain ⟨i, hi, ho⟩ := hc (x, y) hu'
    unfold visitedC
    rw [Finset.mem_biUnion]
    refine ⟨i, Finset.mem_range.mpr (by omega), ?_⟩
    rw [Finset.mem_image]
    rw [runC_iter m n σ hσ]
    rcases ho with e | e
    · exact ⟨⟨0, by decide⟩, Finset.mem_univ _, e⟩
    · exact ⟨⟨1, by decide⟩, Finset.mem_univ _, e⟩

theorem start_const (m n : ℕ) : twoColFixed.start m n = toC SStar := rfl

/-! ## Statements to be proved by a port (signatures only) -/

theorem nextS_sigma {A B : ℕ} {s : St} (h : OnG A B s) :
    nextS B A (sigS A B s) = sigS A B (nextS A B s) := by sorry

theorem nextS_swap (m n : ℕ) (s : St) : nextS m n (swap s) = swap (nextS m n s) := by sorry

def Dn (r x : ℕ) : St := ⟨(r, x), 0, (r, x + 1), 1⟩
def Up (r x : ℕ) : St := ⟨(r, x), 1, (r, x + 1), 0⟩
def Rt (r : ℕ) : St := ⟨(r, 0), 0, (r, 1), 0⟩
def Wk (m j : ℕ) : St := ⟨(m - 1, j), 0, (m - 1, j + 2), 0⟩
def TW (m : ℕ) : St := ⟨(m - 1, 1), 1, (m - 1, 1), 0⟩
def pN (x k : ℕ) : ℕ × Fin 2 := if k ≤ x then (x - k, 1) else (k - x, 0)
def qN (n x k : ℕ) : ℕ × Fin 2 := if x + 1 + k < n then (x + 1 + k, 0) else (2 * n - 3 - x - k, 1)
def wN (n x k : ℕ) : St := ⟨(0, (pN x k).1), (pN x k).2, (0, (qN n x k).1), (qN n x k).2⟩
/-- two rows: the last phase -/
def XK (t : ℕ) : (ℕ × ℕ) × Fin 2 := if t % 2 = 0 then ((1, 0), 1) else ((0, 0), 0)
def YK (n t : ℕ) : (ℕ × ℕ) × Fin 2 := if t + 2 ≤ n then ((0, 1 + t), 0) else ((0, 2 * n - 3 - t), 1)
def KK (n t : ℕ) : St := ⟨(XK t).1, (XK t).2, (YK n t).1, (YK n t).2⟩
def TN : St := ⟨(0, 0), 0, (0, 0), 1⟩

section statements
variable {m n : ℕ}

lemma st_start (hm : 2 ≤ m) (hn : 3 ≤ n) : nextS m n SStar = ⟨(0, 1), 1, (0, 2), 1⟩ := by sorry  -- (S1)
lemma st_down {r x : ℕ} (h1 : 1 ≤ r) (h2 : r + 1 < m) (h3 : 1 ≤ x) (h4 : x + 2 < n) :
    nextS m n (Dn r x) = Dn (r + 1) x := by sorry                                   -- (P1)
lemma st_up {r x : ℕ} (h1 : 1 ≤ r) (h2 : r + 1 < m) (h3 : 1 ≤ x) (h4 : x + 2 < n) :
    nextS m n (Up r x) = Up (r - 1) x := by sorry                                   -- (P2)
lemma st_splitN {x : ℕ} (hm : 2 ≤ m) (h3 : 1 ≤ x) (h4 : x + 3 ≤ n) :
    nextS m n (Up 0 x) = ⟨(0, x - 1), 1, (0, x + 2), 0⟩ := by sorry                 -- (N1)
lemma st_walkN {x k : ℕ} (hm : 2 ≤ m) (h3 : 1 ≤ x) (h4 : x + 3 ≤ n) (hk1 : 1 ≤ k) (hk : k + 3 ≤ n) :
    nextS m n (wN n x k) = wN n x (k + 1) := by sorry                               -- (N2)
lemma st_shiftN {y : ℕ} (hm : 2 ≤ m) (h3 : 1 ≤ y) (h4 : y + 3 ≤ n) :
    nextS m n ⟨(0, y), 0, (0, y + 1), 1⟩ = ⟨(0, y + 1), 1, (0, y + 2), 1⟩ := by sorry -- (N3)
lemma st_leaveN {z : ℕ} (hm : 2 ≤ m) (h3 : 1 ≤ z) (h4 : z + 2 ≤ n) :
    nextS m n ⟨(0, z), 1, (0, z + 1), 1⟩ = Dn 1 z := by sorry                       -- (N4)
lemma st_slide {r : ℕ} (h1 : 1 ≤ r) (h2 : r + 1 < m) (hn : 3 ≤ n) :
    nextS m n (Dn r (n - 2)) = Dn (r + 1) (n - 2) := by sorry                       -- (Q)
lemma st_e1 (hm : 2 ≤ m) (hn : 3 ≤ n) :
    nextS m n (Dn (m - 1) (n - 2)) = ⟨(m - 1, n - 3), 0, (m - 1, n - 1), 1⟩ := by sorry
lemma st_e2 (hm : 2 ≤ m) (hn : 4 ≤ n) :
    nextS m n ⟨(m - 1, n - 3), 0, (m - 1, n - 1), 1⟩ = Wk m (n - 4) := by sorry
lemma st_e2' (hm : 2 ≤ m) : nextS m 3 ⟨(m - 1, 0), 0, (m - 1, 2), 1⟩ = TW m := by sorry
lemma st_e3 {j : ℕ} (hm : 2 ≤ m) (h1 : 1 ≤ j) (h2 : j + 4 ≤ n) :
    nextS m n (Wk m j) = Wk m (j - 1) := by sorry
lemma st_e4 (hm : 2 ≤ m) (hn : 4 ≤ n) : nextS m n (Wk m 0) = TW m := by sorry
lemma st_e5 (hm : 2 ≤ m) (hn : 3 ≤ n) :
    nextS m n (TW m) = ⟨(m - 1, 0), 1, (m - 2, 1), 0⟩ := by sorry
lemma st_e6 (hm : 3 ≤ m) (hn : 3 ≤ n) :
    nextS m n ⟨(m - 1, 0), 1, (m - 2, 1), 0⟩ = Rt (m - 2) := by sorry
lemma st_e7 {r : ℕ} (h1 : 1 ≤ r) (h2 : r + 1 < m) (hn : 3 ≤ n) :
    nextS m n (Rt r) = Rt (r - 1) := by sorry
lemma st_e8 (hm : 3 ≤ m) (hn : 3 ≤ n) : nextS m n (Rt 0) = Rt 0 := by sorry
-- two rows
lemma st_t6 {t : ℕ} (hn : 3 ≤ n) (ht : t + 5 ≤ 2 * n) : nextS 2 n (KK n t) = KK n (t + 1) := by sorry
lemma st_t7 (hn : 3 ≤ n) : nextS 2 n ⟨(1, 0), 1, (0, 1), 1⟩ = TN := by sorry
lemma st_t8 (hn : 3 ≤ n) : nextS 2 n TN = TN := by sorry
-- two columns
lemma st_k0 (hm : 3 ≤ m) : nextS m 2 SStar = swap (sigS 2 m (Dn 1 (m - 2))) := by sorry

/-- Lemma Last. -/
theorem halts_last (hm : 3 ≤ m) (hn : 3 ≤ n) :
    Halts m n (Dn 1 (n - 2)) (fun v => v.1 < m ∧ v.2 < n ∧
      ((1 ≤ v.1 ∧ (v.2 + 2 = n ∨ v.2 + 1 = n)) ∨ v.1 + 1 = m ∨ v.2 = 0 ∨ (v.2 = 1 ∧ v.1 + 1 < m))) := by
  sorry
/-- Lemma Main. -/
theorem halts_main (hm : 3 ≤ m) : ∀ j x, x + 2 + j = n → 1 ≤ x →
    Halts m n (Dn 1 x) (fun v => v.1 < m ∧ v.2 < n ∧
      ((1 ≤ v.1 ∧ x ≤ v.2 ∧ v.2 + 2 ≤ n) ∨ v.1 + 1 = m ∨ (1 ≤ v.1 ∧ (v.2 = 0 ∨ v.2 + 1 = n)) ∨
        (x + 3 ≤ n ∧ v.1 = 0))) := by sorry
/-- Theorem W. -/
theorem halts_wide (hm : 3 ≤ m) (hn : 3 ≤ n) : Halts m n SStar (fun v => v.1 < m ∧ v.2 < n) := by sorry
/-- Lemma Last2. -/
theorem halts_last2 (hn : 3 ≤ n) : Halts 2 n (Dn 1 (n - 2)) (fun v => v.1 < 2 ∧ v.2 < n) := by sorry
/-- Theorem T. -/
theorem halts_two (hn : 3 ≤ n) : Halts 2 n SStar (fun v => v.1 < 2 ∧ v.2 < n) := by sorry
/-- Theorem C. -/
theorem halts_cols (hm : 3 ≤ m) : Halts m 2 SStar (fun v => v.1 < m ∧ v.2 < 2) := by sorry
end statements

/-! ### every stated one-round equation, evaluated on the small sizes, with the Lean `nextS` -/
def rg (a b : ℕ) : List ℕ := (List.range (b + 1 - a)).map (· + a)   -- a, …, b
def chk (m n : ℕ) (s t : St) : Bool := decide (nextS m n s = t)
-- the walls and the walkers of the epilogue: m ≥ 2, n ≥ 3
#eval (rg 2 8).all fun m => (rg 3 10).all fun n =>
  chk m n SStar ⟨(0, 1), 1, (0, 2), 1⟩ &&
  ((rg 1 (n - 2)).all fun z => chk m n ⟨(0, z), 1, (0, z + 1), 1⟩ (Dn 1 z)) &&
  ((rg 1 (n - 3)).all fun x =>
      chk m n (Up 0 x) ⟨(0, x - 1), 1, (0, x + 2), 0⟩ &&
      decide (wN n x 1 = ⟨(0, x - 1), 1, (0, x + 2), 0⟩) &&
      decide (wN n x (n - 2) = ⟨(0, n - 2 - x), 0, (0, n - 1 - x), 1⟩) &&
      ((rg 1 (n - 3)).all fun k => chk m n (wN n x k) (wN n x (k + 1))) &&
      chk m n ⟨(0, x), 0, (0, x + 1), 1⟩ ⟨(0, x + 1), 1, (0, x + 2), 1⟩ &&
      decide ((nextS m n)^[n] (Up 0 x) = Dn 1 (n - 1 - x)) &&
      (decide ((nextS m n)^[n] (Dn (m - 1) x) = Up (m - 2) (n - 3 - x)) ||
       decide ((nextS m n)^[n] (Dn (m - 1) x) = swap (Up (m - 2) (n - 3 - x))))) &&
  chk m n (Dn (m - 1) (n - 2)) ⟨(m - 1, n - 3), 0, (m - 1, n - 1), 1⟩ &&
  (if 4 ≤ n then chk m n ⟨(m - 1, n - 3), 0, (m - 1, n - 1), 1⟩ (Wk m (n - 4)) &&
      ((rg 1 (n - 4)).all fun j => chk m n (Wk m j) (Wk m (j - 1))) && chk m n (Wk m 0) (TW m)
    else chk m 3 ⟨(m - 1, 0), 0, (m - 1, 2), 1⟩ (TW m)) &&
  chk m n (TW m) ⟨(m - 1, 0), 1, (m - 2, 1), 0⟩
-- wide grids: m ≥ 3, n ≥ 3
#eval (rg 3 8).all fun m => (rg 3 10).all fun n =>
  ((rg 1 (m - 2)).all fun r =>
      ((rg 1 (n - 3)).all fun x => chk m n (Dn r x) (Dn (r + 1) x) && chk m n (Up r x) (Up (r - 1) x)) &&
      chk m n (Dn r (n - 2)) (Dn (r + 1) (n - 2)) && chk m n (Rt r) (Rt (r - 1))) &&
  chk m n ⟨(m - 1, 0), 1, (m - 2, 1), 0⟩ (Rt (m - 2)) && chk m n (Rt 0) (Rt 0)
-- two rows and two columns
#eval (rg 3 14).all fun n =>
  decide (KK n 0 = ⟨(1, 0), 1, (0, 1), 0⟩) && decide (KK n (2 * n - 4) = ⟨(1, 0), 1, (0, 1), 1⟩) &&
  ((rg 0 (2 * n - 5)).all fun t => chk 2 n (KK n t) (KK n (t + 1))) &&
  chk 2 n ⟨(1, 0), 1, (0, 1), 1⟩ TN && chk 2 n TN TN &&
  chk n 2 SStar (swap (sigS 2 n (Dn 1 (n - 2)))) && chk n 2 SStar ⟨(0, 1), 1, (1, 1), 0⟩

/-! ### the whole run from the fixed start, with the Lean `nextS`: it stops, every node occupied -/
def goRun (m n : ℕ) : ℕ → St → List (ℕ × ℕ) → Bool
  | 0, _, _ => false
  | f + 1, s, vis =>
    let vis' := s.p :: s.q :: vis
    let t := nextS m n s
    if t = s then (List.range m).all fun r => (List.range n).all fun c => vis'.contains (r, c)
    else goRun m n f t vis'
#eval (rg 2 10).all fun m => (rg 2 10).all fun n =>
  (m = 2 ∧ n = 2) || goRun m n (8 * (m + n) * (m + n) + 100) SStar []
#eval goRun 13 14 5000 SStar [] && goRun 14 13 5000 SStar [] && goRun 17 3 5000 SStar [] &&
  goRun 3 18 5000 SStar [] && goRun 19 2 5000 SStar [] && goRun 2 19 5000 SStar []

theorem s0_on (m n : ℕ) (h : (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)) : OnG m n (s0 m n) := by
  show OnG m n SStar
  unfold OnG SStar
  rcases h with h | h <;> (refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> omega)

theorem s0_halts (m n : ℕ) (h : (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)) :
    Halts m n (s0 m n) (fun v => v.1 < m ∧ v.2 < n) := by
  show Halts m n SStar _
  rcases h with ⟨hm, hn⟩ | ⟨hm, rfl⟩
  · rcases Nat.lt_or_ge m 3 with h2 | h3
    · obtain rfl : m = 2 := by omega
      exact halts_two hn
    · exact halts_wide h3 hn
  · exact halts_cols hm

/-- **Two robots with two colours explore every admitted grid and stop, from one start.** -/
theorem twoColFixed_solves (m n : ℕ) (h : (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)) :
    SolvesC twoColFixed m n :=
  solvesC_of_halts m n (s0_on m n h) (s0_halts m n h)

/-- **The statement of the report**: an algorithm with two robots, two colours and a start that
is the same configuration on every grid solves every admitted grid. -/
theorem fixed_start_two_colours :
    ∃ alg : GridAlgo, alg.robots = 2 ∧ alg.colours = 2 ∧
      (∃ c : GConfig alg.colours alg.robots, ∀ m n, alg.start m n = c) ∧
      ∀ m n, ((2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)) → SolvesC alg m n :=
  ⟨twoColFixed, rfl, rfl, ⟨toC SStar, fun _ _ => rfl⟩, twoColFixed_solves⟩

end MobilityMatters.Theorems.GridStopTwoColourFixedStart


/-! ## The rows -/
namespace MobilityMatters.Survey.ExplorationLuminous.GridStopChiralityFixedStart

open MobilityMatters.Formalization
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Theorems.GridStopTwoColourFixedStart (twoColFixed twoColFixed_solves)

theorem two_colours_stop_chirality :
    Claim model_grid_fsync_stop_chirality (Bound.exact 2) (Bound.atMost (fun _ => 2))
      Bound.finite Bound.finite :=
  ⟨twoColFixed, fun _ => rfl, fun _ => le_refl 2, trivial, trivial,
    ⟨⟨(2, 3), Or.inl ⟨le_rfl, le_rfl⟩⟩, trivial⟩, fun w _ => twoColFixed_solves w.1.1 w.1.2 w.2⟩

theorem not_lb_colours_stop_chirality :
    ¬ Claims.exploration_luminous.obligation_lb_Bramas2023Chirality_grid_fsync_stop_chirality_1
      model_grid_fsync_stop_chirality model_grid_fsync_stop_chirality_assumptions := by
  intro h
  apply h
  exact ⟨twoColFixed, fun _ => rfl, fun _ => le_refl 2, trivial, trivial,
    ⟨⟨(2, 3), Or.inl ⟨le_rfl, le_rfl⟩⟩, trivial, trivial⟩,
    fun w _ _ => twoColFixed_solves w.1.1 w.1.2 w.2⟩

theorem not_optimal_colours_stop_chirality :
    ¬ Claims.exploration_luminous.obligation_optimal_colours_grid_fsync_stop_chirality
      model_grid_fsync_stop_chirality model_grid_fsync_stop_chirality_assumptions :=
  fun h => not_lb_colours_stop_chirality h.2

end MobilityMatters.Survey.ExplorationLuminous.GridStopChiralityFixedStart

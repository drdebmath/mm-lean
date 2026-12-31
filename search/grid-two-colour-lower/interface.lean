/-
Interface of the port (design file, NOT part of the library; checked with
  lake env lean search/grid-two-colour-lower/interface.lean
from the root of the repository: no error, only "declaration uses sorry" for the statements the
port has to prove; the three `#eval` at the end print `true`).

Report: proof/grid-two-colour-chirality-lower.md, Section 5.
* proved here: `Rw_rot4` (kernel), `Rw_rot`, `world_move`, `wstep_toC`, `stepC_world`,
  `runC_iter`, `iter_fixed`, `solvesC_of_halts`, `twoColStop_solves` (from `s0_on`, `s0_halts`)
  and the three row terms;
* `sorry`: the statements of Sections 4.3 to 4.7 of the report, with their final signatures.
-/
import MobilityMatters.Theorems.GridPerpetualTwoColourTable
import MobilityMatters.Survey.ExplorationLuminous.Models
import MobilityMatters.Survey.ExplorationLuminous.GridTwoChiralityRows

namespace MobilityMatters.Theorems.GridStopTwoColourTable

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

/-- The table (search/grid-two-colour-lower/v2.py). -/
def tab : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | 0, 0, 1, 0 => some (1, 0)
  | 0, 2, 0, 0 => some (0, 2)
  | 0, 2, 0, 1 => some (0, 2)
  | 0, 2, 1, 0 => some (1, 4)
  | 0, 2, 1, 1 => some (1, 3)
  | 1, 0, 0, 0 => some (0, 1)
  | 1, 0, 1, 0 => some (1, 3)
  | 1, 1, 0, 0 => some (1, 0)
  | 1, 1, 0, 1 => some (1, 0)
  | 1, 1, 1, 0 => some (1, 1)
  | 1, 1, 1, 1 => some (1, 1)
  | 1, 2, 0, 0 => some (0, 1)
  | 1, 2, 0, 1 => some (0, 3)
  | 1, 2, 1, 0 => some (0, 1)
  | 1, 2, 1, 1 => some (0, 2)
  | 1, 3, 0, 0 => some (0, 0)
  | 1, 3, 0, 1 => some (0, 1)
  | 1, 3, 1, 0 => some (1, 1)
  | 1, 3, 1, 1 => some (1, 2)
  | 1, 4, 0, 0 => some (1, 3)
  | 1, 4, 0, 1 => some (1, 1)
  | 1, 4, 1, 0 => some (1, 3)
  | 1, 4, 1, 1 => some (0, 2)
  | 2, 0, 0, 0 => some (1, 2)
  | 2, 0, 1, 0 => some (0, 1)
  | 2, 1, 0, 0 => some (0, 1)
  | 2, 1, 0, 1 => some (0, 0)
  | 2, 1, 1, 0 => some (0, 2)
  | 2, 1, 1, 1 => some (1, 0)
  | 2, 2, 0, 0 => some (0, 0)
  | 2, 2, 0, 1 => some (1, 1)
  | 2, 2, 1, 0 => some (0, 1)
  | 2, 2, 1, 1 => some (0, 0)
  | 2, 3, 0, 0 => some (0, 1)
  | 2, 3, 0, 1 => some (0, 0)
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

def SA : St := ⟨(1, 0), 0, (1, 1), 1⟩
def SB (m : ℕ) : St := ⟨(1, 0), 1, (m - 2, 1), 1⟩
def SC : St := ⟨(0, 0), 1, (0, 1), 1⟩
def T33 : St := ⟨(0, 0), 0, (0, 0), 1⟩
def wide (m n : ℕ) : St := if n % 2 = 0 then SA else SB m

def s0 (m n : ℕ) : St :=
  if m = 3 ∧ n = 3 then T33
  else if m = 2 then SC
  else if n = 2 then sigS 2 m SC
  else if n = 3 then sigS 3 m (wide 3 m)
  else wide m n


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

/-- **The algorithm**: two robots, two colours. -/
def twoColStop : GridAlgo where
  robots := 2
  colours := 2
  robots_pos := by norm_num
  colours_pos := by norm_num
  rule v := Rw v.own (twc v.own v.self) (fun j => cl (v.nb j))
  start m n := toC (s0 m n)

lemma stepC_world (m n : ℕ) (σ : Fin twoColStop.robots → Dir → Dir) (c : GConfig 2 2)
    (hσ : ∀ i, σ i ∈ rots ∧ ∀ j, nbhdG m n c (c i).pos (σ i j) = canonR (nbhdG m n c (c i).pos) j) :
    stepC twoColStop m n σ c = wstep m n c :=
  funext fun i => world_move m n _ _ _ _ _ (hσ i).1 (hσ i).2

theorem runC_iter (m n : ℕ) (σ : ℕ → Fin twoColStop.robots → Dir → Dir)
    (hσ : AdmissibleC twoColStop m n σ) :
    ∀ t, runC twoColStop m n σ t = toC ((nextS m n)^[t] (s0 m n)) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    have hσt := hσ t
    rw [ih] at hσt
    show stepC twoColStop m n (σ t) (runC twoColStop m n σ t) = _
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
    (h : Halts m n (s0 m n) (fun v => v.1 < m ∧ v.2 < n)) : SolvesC twoColStop m n := by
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

/-! ## Statements to be proved by the port (signatures only) -/

theorem nextS_sigma {A B : ℕ} {s : St} (h : OnG A B s) :
    nextS B A (sigS A B s) = sigS A B (nextS A B s) := by sorry

theorem nextS_swap (m n : ℕ) (s : St) : nextS m n (swap s) = swap (nextS m n s) := by sorry

def Tour (m n : ℕ) (s t : St) (V : ℕ × ℕ → Prop) : Prop :=
  ∃ k, ((nextS m n)^[k] s = t ∨ (nextS m n)^[k] s = swap t) ∧
    ∀ v, V v → ∃ i ≤ k, Occ ((nextS m n)^[i] s) v

theorem halts_of_tour {m n : ℕ} {s t : St} {V W : ℕ × ℕ → Prop} (h1 : Tour m n s t V)
    (h2 : Halts m n t W) : Halts m n s (fun v => V v ∨ W v) := by sorry

theorem halts_mono {m n : ℕ} {s : St} {V W : ℕ × ℕ → Prop} (h : Halts m n s V)
    (hW : ∀ v, W v → V v) : Halts m n s W := by sorry

theorem halts_sigma {A B : ℕ} {s : St} {V : ℕ × ℕ → Prop} (hs : OnG A B s)
    (h : Halts A B s V) : Halts B A (sigS A B s) (fun v => ∃ u, V u ∧ sig A B u = v) := by sorry

/-- the pair going south, the pair going north, the last pair -/
def Dn (r x : ℕ) : St := ⟨(r, x), 0, (r, x + 1), 1⟩
def Up (r x : ℕ) : St := ⟨(r, x), 1, (r, x + 1), 0⟩
def E0 (n r : ℕ) : St := ⟨(r, n - 2), 0, (r, n - 1), 0⟩

section big
variable {m n : ℕ}

lemma st_down {r x : ℕ} (h1 : 1 ≤ r) (h2 : r + 1 < m) (h3 : 1 ≤ x) (h4 : x + 2 < n) :
    nextS m n (Dn r x) = Dn (r + 1) x := by sorry
lemma st_up {r x : ℕ} (h1 : 1 ≤ r) (h2 : r + 1 < m) (h3 : 1 ≤ x) (h4 : x + 2 < n) :
    nextS m n (Up r x) = Up (r - 1) x := by sorry
lemma st_splitN {x : ℕ} (hm : 3 ≤ m) (h3 : 1 ≤ x) (h4 : x + 3 ≤ n) :
    nextS m n (Up 0 x) = ⟨(0, x - 1), 1, (0, x + 2), 0⟩ := by sorry
/-- a robot alone on the north row: colour `1` walks west, colour `0` east; in a corner it
turns back and changes its colour -/
def Ln (n : ℕ) (x : ℕ × Fin 2) : ℕ × Fin 2 :=
  if x.2 = 1 then (if x.1 = 0 then (1, 0) else (x.1 - 1, 1))
  else (if x.1 + 1 = n then (x.1 - 1, 1) else (x.1 + 1, 0))
lemma lone_N {y : ℕ} {s : St} {c : Fin 2} {z : ℕ × ℕ} {cz : Fin 2} (hm : 2 ≤ m) (hn : 3 ≤ n)
    (hy : y < n)
    (hs : (s.p = (0, y) ∧ s.q = z ∧ s.b = cz) ∨ (s.q = (0, y) ∧ s.p = z ∧ s.a = cz))
    (hz : (0, y) ≠ z) (hfar : ∀ d, nbrPos m n (0, y) d ≠ some z)
    (hcorner : (c = 1 → y + 1 < n) ∧ (c = 0 → 1 ≤ y)) :
    mvR m n s (0, y) c = ⟨(0, (Ln n (y, c)).1), (Ln n (y, c)).2⟩ := by sorry
/-- the two walkers on the north row, `k` rounds after the pair `Up 0 x` -/
def pN (x k : ℕ) : ℕ × Fin 2 := if k ≤ x then (x - k, 1) else (k - x, 0)
def qN (n x k : ℕ) : ℕ × Fin 2 := if x + 1 + k < n then (x + 1 + k, 0) else (2 * n - 3 - x - k, 1)
def wN (n x k : ℕ) : St := ⟨(0, (pN x k).1), (pN x k).2, (0, (qN n x k).1), (qN n x k).2⟩
lemma st_walkN {x k : ℕ} (hm : 3 ≤ m) (h3 : 1 ≤ x) (h4 : x + 3 ≤ n) (hk1 : 1 ≤ k) (hk : k + 3 ≤ n) :
    nextS m n (wN n x k) = wN n x (k + 1) := by sorry
lemma st_shiftN {y : ℕ} (hm : 3 ≤ m) (h3 : 1 ≤ y) (h4 : y + 3 ≤ n) :
    nextS m n ⟨(0, y), 0, (0, y + 1), 1⟩ = ⟨(0, y + 1), 1, (0, y + 2), 1⟩ := by sorry
lemma st_leaveN {z : ℕ} (hm : 3 ≤ m) (h3 : 1 ≤ z) (h4 : z + 2 ≤ n) :
    nextS m n ⟨(0, z), 1, (0, z + 1), 1⟩ = Dn 1 z := by sorry
/-- **The north wall**: the pair that arrives on the columns `x, x + 1` leaves on the columns
`n - 1 - x, n - x`, after `n` rounds, and the whole row `0` has been occupied. -/
theorem tour_north {x : ℕ} (hm : 3 ≤ m) (h3 : 1 ≤ x) (h4 : x + 3 ≤ n) :
    Tour m n (Up 0 x) (Dn 1 (n - 1 - x)) (fun v => v.1 = 0 ∧ v.2 < n) := by sorry
/-- **The south wall**, by the half turn. -/
theorem tour_south {x : ℕ} (hm : 3 ≤ m) (h3 : 1 ≤ x) (h4 : x + 3 ≤ n) :
    Tour m n (Dn (m - 1) x) (Up (m - 2) (n - 3 - x)) (fun v => v.1 = m - 1 ∧ v.2 < n) := by sorry
/-- the pair crosses the grid -/
theorem tour_down {x : ℕ} (hm : 3 ≤ m) (h3 : 1 ≤ x) (h4 : x + 2 < n) :
    Tour m n (Dn 1 x) (Dn (m - 1) x) (fun v => 1 ≤ v.1 ∧ v.1 < m ∧ (v.2 = x ∨ v.2 = x + 1)) := by sorry
theorem tour_up {x : ℕ} (hm : 3 ≤ m) (h3 : 1 ≤ x) (h4 : x + 2 < n) :
    Tour m n (Up (m - 2) x) (Up 0 x) (fun v => v.1 + 1 < m ∧ (v.2 = x ∨ v.2 = x + 1)) := by sorry
/-- **The last descent**, along the east wall, and the terminal state. -/
lemma st_last1 (hm : 3 ≤ m) (hn : 4 ≤ n) : nextS m n (Dn 1 (n - 2)) = E0 n 2 := by sorry
lemma st_last2 {r : ℕ} (h1 : 2 ≤ r) (h2 : r + 1 < m) (hn : 4 ≤ n) :
    nextS m n (E0 n r) = E0 n (r + 1) := by sorry
lemma st_final (hm : 3 ≤ m) (hn : 4 ≤ n) : nextS m n (E0 n (m - 1)) = E0 n (m - 1) := by sorry
theorem halts_last (hm : 3 ≤ m) (hn : 4 ≤ n) :
    Halts m n (Dn 1 (n - 2)) (fun v => 1 ≤ v.1 ∧ v.1 < m ∧ (v.2 + 2 = n ∨ v.2 + 1 = n)) := by sorry
/-- **The main statement**: from the pair going north on the columns `x, x + 1`, `x` odd, the
run halts; it occupies the row `0`, the columns `1 … x + 1` in the rows `0 … m - 2`, and the
last two columns. -/
def MainV (m n x : ℕ) (v : ℕ × ℕ) : Prop :=
  v.1 < m ∧ v.2 < n ∧ (v.1 = 0 ∨ (v.1 + 1 < m ∧ 1 ≤ v.2 ∧ v.2 ≤ x + 1) ∨ v.2 + 2 = n ∨ v.2 + 1 = n)
theorem halts_main (hm : 3 ≤ m) : ∀ j x, x = 2 * j + 1 → x + 3 ≤ n →
    Halts m n (Up (m - 2) x) (MainV m n x) := by sorry
/-- the two preludes -/
theorem tour_preA (hm : 3 ≤ m) (hn : 4 ≤ n) :
    Tour m n SA (Up (m - 2) (n - 3))
      (fun v => v.1 < m ∧ v.2 < n ∧ (v.1 = m - 1 ∨ (1 ≤ v.1 ∧ v.2 = 0))) := by sorry
theorem tour_preB (hm : 3 ≤ m) (hn : 5 ≤ n) :
    Tour m n (SB m) (Up (m - 2) (n - 4))
      (fun v => v.1 < m ∧ v.2 < n ∧ (v.1 = m - 1 ∨ (1 ≤ v.1 ∧ v.2 = 0))) := by sorry
theorem halts_wide (hm : 3 ≤ m) (hn : 4 ≤ n) :
    Halts m n (wide m n) (fun v => v.1 < m ∧ v.2 < n) := by sorry

/-! ### the preludes, step by step -/
def WA (r : ℕ) : St := ⟨(r, 0), 0, (r, 1), 1⟩
def HB (m r : ℕ) : St := ⟨(r, 0), 1, (m - 2, 1), 1⟩
lemma st_a1 {r : ℕ} (h1 : 1 ≤ r) (h2 : r + 1 < m) (hn : 4 ≤ n) : nextS m n (WA r) = WA (r + 1) := by sorry
lemma st_a2 (hm : 3 ≤ m) (hn : 4 ≤ n) :
    nextS m n (WA (m - 1)) = ⟨(m - 1, 0), 0, (m - 1, 2), 1⟩ := by sorry
lemma st_a3 (hm : 3 ≤ m) (hn : 4 ≤ n) :
    nextS m n ⟨(m - 1, 0), 0, (m - 1, 2), 1⟩ = ⟨(m - 1, 1), 1, (m - 1, 3), 1⟩ := by sorry
lemma st_a4 {j : ℕ} (hm : 3 ≤ m) (h1 : 1 ≤ j) (h2 : j + 4 ≤ n) :
    nextS m n ⟨(m - 1, j), 1, (m - 1, j + 2), 1⟩ = ⟨(m - 1, j + 1), 1, (m - 1, j + 3), 1⟩ := by sorry
lemma st_a5 (hm : 3 ≤ m) (hn : 4 ≤ n) :
    nextS m n ⟨(m - 1, n - 3), 1, (m - 1, n - 1), 1⟩ = ⟨(m - 1, n - 2), 1, (m - 1, n - 2), 0⟩ := by sorry
lemma st_a6 (hm : 3 ≤ m) (hn : 4 ≤ n) :
    nextS m n ⟨(m - 1, n - 2), 1, (m - 1, n - 2), 0⟩ = ⟨(m - 1, n - 3), 1, (m - 1, n - 2), 1⟩ := by sorry
lemma st_leaveS {z : ℕ} (hm : 3 ≤ m) (h1 : 1 ≤ z) (h2 : z + 3 ≤ n) :
    nextS m n ⟨(m - 1, z), 1, (m - 1, z + 1), 1⟩ = Up (m - 2) z := by sorry
lemma st_b1 {r : ℕ} (h1 : 1 ≤ r) (h2 : r + 2 < m) (hn : 4 ≤ n) :
    nextS m n (HB m r) = HB m (r + 1) := by sorry
lemma st_b2 (hm : 3 ≤ m) (hn : 4 ≤ n) : nextS m n (HB m (m - 2)) = Dn (m - 2) 1 := by sorry
end big

/-! ### two rows, step by step -/
section two
variable {n : ℕ}
/-- the robot of column `0`: on `(0, 0)` with colour `0` at odd rounds, on `(1, 0)` with colour
`1` at even rounds -/
def osc (t : ℕ) : (ℕ × ℕ) × Fin 2 := if t % 2 = 1 then ((0, 0), 0) else ((1, 0), 1)
def K1 (t : ℕ) : St := ⟨(osc t).1, (osc t).2, (1, t), 1⟩
def K2 (n t : ℕ) : St := ⟨(osc t).1, (osc t).2, (1, 2 * n - 2 - t), 0⟩
def J1 (j : ℕ) : St := ⟨(1, 2 + j), 1, (osc (j + 1)).1, (osc (j + 1)).2⟩
def J2 (n i : ℕ) : St := ⟨(1, n - 1 - i), 0, (osc (n - 2 + i)).1, (osc (n - 2 + i)).2⟩
def Tw (c : ℕ) (a : Fin 2) : St := ⟨(0, c), a, (0, c), a⟩
lemma st_c0 (hn : 3 ≤ n) : nextS 2 n SC = K1 1 := by sorry
lemma st_c1 {t : ℕ} (h1 : 1 ≤ t) (h2 : t + 2 ≤ n) : nextS 2 n (K1 t) = K1 (t + 1) := by sorry
lemma st_c2 (hn : 3 ≤ n) : nextS 2 n (K1 (n - 1)) = K2 n n := by sorry
lemma st_c2' {t : ℕ} (h1 : n ≤ t) (h2 : t + 3 ≤ 2 * n) : nextS 2 n (K2 n t) = K2 n (t + 1) := by sorry
lemma st_c3 (hn : 3 ≤ n) : nextS 2 n ⟨(1, 0), 1, (1, 0), 0⟩ = ⟨(1, 1), 0, (1, 0), 0⟩ := by sorry
lemma st_c4 (hn : 3 ≤ n) : nextS 2 n ⟨(1, 1), 0, (1, 0), 0⟩ = J1 0 := by sorry
lemma st_c5 {j : ℕ} (h : j + 4 ≤ n) : nextS 2 n (J1 j) = J1 (j + 1) := by sorry
lemma st_c5t (hn : 3 ≤ n) : nextS 2 n (J1 (n - 3)) = J2 n 1 := by sorry
lemma st_c5' {i : ℕ} (h1 : 1 ≤ i) (h2 : i + 3 ≤ n) : nextS 2 n (J2 n i) = J2 n (i + 1) := by sorry
lemma st_c6 (hn : 3 ≤ n) : nextS 2 n ⟨(1, 1), 0, (1, 0), 1⟩ = ⟨(1, 0), 1, (0, 0), 0⟩ := by sorry
lemma st_c7 (hn : 3 ≤ n) : nextS 2 n ⟨(1, 0), 1, (0, 0), 0⟩ = Tw 0 0 := by sorry
lemma st_c8 (hn : 3 ≤ n) : nextS 2 n (Tw 0 0) = Tw 1 0 := by sorry
lemma st_c9 (hn : 3 ≤ n) : nextS 2 n (Tw 1 0) = Tw 1 1 := by sorry
lemma st_c10 {c : ℕ} (h1 : 1 ≤ c) (h2 : c + 2 ≤ n) : nextS 2 n (Tw c 1) = Tw (c + 1) 1 := by sorry
lemma st_c11 (hn : 3 ≤ n) : nextS 2 n (Tw (n - 1) 1) = Tw (n - 1) 1 := by sorry
end two

/-! ### every stated one-round equation, evaluated on the small sizes -/
def rg (a b : ℕ) : List ℕ := (List.range (b + 1 - a)).map (· + a)   -- a, …, b
def chk (m n : ℕ) (s t : St) : Bool := decide (nextS m n s = t)
#eval (rg 3 9).all fun m => (rg 4 11).all fun n =>
  ((rg 1 (m - 2)).all fun r => (rg 1 (n - 3)).all fun x =>
      chk m n (Dn r x) (Dn (r + 1) x) && chk m n (Up r x) (Up (r - 1) x)) &&
  ((rg 1 (n - 3)).all fun x =>
      chk m n (Up 0 x) ⟨(0, x - 1), 1, (0, x + 2), 0⟩ &&
      decide (wN n x 1 = ⟨(0, x - 1), 1, (0, x + 2), 0⟩) &&
      decide (wN n x (n - 2) = ⟨(0, n - 2 - x), 0, (0, n - 1 - x), 1⟩) &&
      ((rg 1 (n - 3)).all fun k => chk m n (wN n x k) (wN n x (k + 1))) &&
      chk m n ⟨(0, x), 0, (0, x + 1), 1⟩ ⟨(0, x + 1), 1, (0, x + 2), 1⟩ &&
      chk m n ⟨(m - 1, x), 1, (m - 1, x + 1), 1⟩ (Up (m - 2) x) &&
      decide ((nextS m n)^[n] (Up 0 x) = Dn 1 (n - 1 - x)) &&
      (decide ((nextS m n)^[n] (Dn (m - 1) x) = Up (m - 2) (n - 3 - x)) ||
       decide ((nextS m n)^[n] (Dn (m - 1) x) = swap (Up (m - 2) (n - 3 - x))))) &&
  ((rg 1 (n - 2)).all fun z => chk m n ⟨(0, z), 1, (0, z + 1), 1⟩ (Dn 1 z)) &&
  chk m n (Dn 1 (n - 2)) (E0 n 2) &&
  ((rg 2 (m - 2)).all fun r => chk m n (E0 n r) (E0 n (r + 1))) &&
  chk m n (E0 n (m - 1)) (E0 n (m - 1)) &&
  ((rg 1 (m - 2)).all fun r => chk m n (WA r) (WA (r + 1))) &&
  chk m n (WA (m - 1)) ⟨(m - 1, 0), 0, (m - 1, 2), 1⟩ &&
  chk m n ⟨(m - 1, 0), 0, (m - 1, 2), 1⟩ ⟨(m - 1, 1), 1, (m - 1, 3), 1⟩ &&
  ((rg 1 (n - 4)).all fun j =>
      chk m n ⟨(m - 1, j), 1, (m - 1, j + 2), 1⟩ ⟨(m - 1, j + 1), 1, (m - 1, j + 3), 1⟩) &&
  chk m n ⟨(m - 1, n - 3), 1, (m - 1, n - 1), 1⟩ ⟨(m - 1, n - 2), 1, (m - 1, n - 2), 0⟩ &&
  chk m n ⟨(m - 1, n - 2), 1, (m - 1, n - 2), 0⟩ ⟨(m - 1, n - 3), 1, (m - 1, n - 2), 1⟩ &&
  ((rg 1 (m - 3)).all fun r => chk m n (HB m r) (HB m (r + 1))) &&
  chk m n (HB m (m - 2)) (Dn (m - 2) 1)

#eval (rg 3 14).all fun n =>
  chk 2 n SC (K1 1) && ((rg 1 (n - 2)).all fun t => chk 2 n (K1 t) (K1 (t + 1))) &&
  chk 2 n (K1 (n - 1)) (K2 n n) && ((rg n (2 * n - 3)).all fun t => chk 2 n (K2 n t) (K2 n (t + 1))) &&
  decide (K2 n (2 * n - 2) = ⟨(1, 0), 1, (1, 0), 0⟩) &&
  chk 2 n ⟨(1, 0), 1, (1, 0), 0⟩ ⟨(1, 1), 0, (1, 0), 0⟩ && chk 2 n ⟨(1, 1), 0, (1, 0), 0⟩ (J1 0) &&
  ((rg 0 (n - 4)).all fun j => (j + 4 ≤ n) → chk 2 n (J1 j) (J1 (j + 1))) &&
  chk 2 n (J1 (n - 3)) (J2 n 1) && ((rg 1 (n - 3)).all fun i => chk 2 n (J2 n i) (J2 n (i + 1))) &&
  decide (J2 n (n - 2) = ⟨(1, 1), 0, (1, 0), 1⟩) &&
  chk 2 n ⟨(1, 1), 0, (1, 0), 1⟩ ⟨(1, 0), 1, (0, 0), 0⟩ && chk 2 n ⟨(1, 0), 1, (0, 0), 0⟩ (Tw 0 0) &&
  chk 2 n (Tw 0 0) (Tw 1 0) && chk 2 n (Tw 1 0) (Tw 1 1) &&
  ((rg 1 (n - 2)).all fun c => chk 2 n (Tw c 1) (Tw (c + 1) 1)) && chk 2 n (Tw (n - 1) 1) (Tw (n - 1) 1)

#eval decide ((nextS 3 3)^[7] T33 = nextS 3 3 ((nextS 3 3)^[7] T33))

/-- two rows -/
theorem halts_two {n : ℕ} (hn : 3 ≤ n) : Halts 2 n SC (fun v => v.1 < 2 ∧ v.2 < n) := by sorry
theorem halts_33 : Halts 3 3 T33 (fun v => v.1 < 3 ∧ v.2 < 3) := by sorry

theorem s0_on (m n : ℕ) (h : (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)) : OnG m n (s0 m n) := by sorry
theorem s0_halts (m n : ℕ) (h : (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)) :
    Halts m n (s0 m n) (fun v => v.1 < m ∧ v.2 < n) := by sorry

/-- **Two robots with two colours explore every admitted grid and stop.** -/
theorem twoColStop_solves (m n : ℕ) (h : (2 ≤ m ∧ 3 ≤ n) ∨ (3 ≤ m ∧ n = 2)) :
    SolvesC twoColStop m n :=
  solvesC_of_halts m n (s0_on m n h) (s0_halts m n h)

end MobilityMatters.Theorems.GridStopTwoColourTable

/-! ## The rows -/
namespace MobilityMatters.Survey.ExplorationLuminous.GridStopChiralityRefute

open MobilityMatters.Formalization
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Theorems.GridStopTwoColourTable (twoColStop twoColStop_solves)

theorem two_colours_stop_chirality :
    Claim model_grid_fsync_stop_chirality (Bound.exact 2) (Bound.atMost (fun _ => 2))
      Bound.finite Bound.finite :=
  ⟨twoColStop, fun _ => rfl, fun _ => le_refl 2, trivial, trivial,
    ⟨⟨(2, 3), Or.inl ⟨le_rfl, le_rfl⟩⟩, trivial⟩, fun w _ => twoColStop_solves w.1.1 w.1.2 w.2⟩

theorem not_lb_colours_stop_chirality :
    ¬ Claims.exploration_luminous.obligation_lb_Bramas2023Chirality_grid_fsync_stop_chirality_1
      model_grid_fsync_stop_chirality model_grid_fsync_stop_chirality_assumptions := by
  intro h
  apply h
  exact ⟨twoColStop, fun _ => rfl, fun _ => le_refl 2, trivial, trivial,
    ⟨⟨(2, 3), Or.inl ⟨le_rfl, le_rfl⟩⟩, trivial, trivial⟩,
    fun w _ _ => twoColStop_solves w.1.1 w.1.2 w.2⟩

theorem not_optimal_colours_stop_chirality :
    ¬ Claims.exploration_luminous.obligation_optimal_colours_grid_fsync_stop_chirality
      model_grid_fsync_stop_chirality model_grid_fsync_stop_chirality_assumptions :=
  fun h => not_lb_colours_stop_chirality h.2

end MobilityMatters.Survey.ExplorationLuminous.GridStopChiralityRefute

module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.List.GetD
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Tactic.Linarith.Lemmas
public import Mathlib.Tactic.NormNum.Ineq
public import Mathlib.Tactic.Ring.RingNF
public import Mathlib.Tactic.Zify

@[expose] public section

/-!
# Diks et al. (2004), Theorem 3.2, for abstract robots on proper trees

[Diks2004Tree], §3 (pp. 590–593): a robot with `K` states fails to explore with stop some tree of
maximum degree 3 and of size at most `2 ^ (4K) ^ (4K)` (Theorem 3.2; Theorem 3.1 without the
size).  This file states the theorem for an abstract robot on **proper trees** — every node has
one or three neighbours, and the edges are coloured properly with the colours `0, 1, 2` (Diks's
"proper trees" with symmetric port labels) — in the form the generated row
`obligation_lb_Diks2004Tree_trees_stop_0` needs (`Survey/Exploration/DiksLower.lean`): for every
`m`, a tree of size at least `2 ^ 2 ^ m` and at most `2 ^ 2 ^ ((K + m + 2) ^ 16)` on which the
robot, started on a leaf, does not explore and stop.

**The nodes.**  A node of the infinite proper tree is a reduced word over the colours, the last
colour first (`Node`, `Reduced`); the neighbour along the colour `c` is `mv g c`.  A finite proper
tree is a finite set of reduced words containing the empty word and closed under removing the first
letter (so connected), in which every node has one or three neighbours (`ProperTree`).

**The robot.**  On its node the robot sees, along each colour, whether there is no edge, a leaf or
a node of degree three (`ProperTree.look`).  That is what an agent of the generated model reads off
the degree and the arrival ports of its node; it is more than Diks's robot sees (its own degree and
the entry port), and a robot that sees its neighbours is simulated by one that walks to each of them
and back, with a constant factor more states.  From its state and its view the robot stops or picks
a colour (`act`; on a leaf it takes the edge of the leaf whatever the colour); its new state is a
function of its state, its view where it was and the colour it took (`upd`).

**The proof (route differs from Diks).**  We do not formalise Diks's construction (the
`f_a = f_b` search, the centre-plus-three-binary-trees tree and its height-`(K+1)` padding).
Instead: if the robot does not explore and stop the ball of radius `H = 2^m + 2K + 4` around a
leaf, the ball is the witness; otherwise its halting run (`BallRun`) passes the centre
periodically (period `≤ K`, cyclically reduced displacement), and the second tree `primeTree` is
built from blocks of length `B` (`K! ∣ B`), whose sites are kept apart by Fine–Wilf and small
cancellation (`BallRun.site_sep`); the robot stops there before exploring it.  No error was found
in Diks §3; its steps (a)–(e) were not checked one by one in Lean.
-/

namespace MobilityMatters.Survey.Exploration.DiksLower.Abstract

/-- A node of the infinite tree in which every node has degree three and the edges are coloured
properly with `0, 1, 2`: a word over the colours, the last colour first. -/
abbrev Node := List (Fin 3)

/-- A word is **reduced** when no two consecutive colours are equal. -/
def Reduced : Node → Prop
  | a :: b :: t => a ≠ b ∧ Reduced (b :: t)
  | _ => True

/-- The neighbour of `g` along the edge of colour `c`. -/
def mv (g : Node) (c : Fin 3) : Node :=
  match g with
  | c' :: t => if c' = c then t else c :: c' :: t
  | [] => [c]

/-- A **proper tree**: a finite set of reduced words containing the empty word, closed under
removing the first letter, in which every node has one or three neighbours. -/
structure ProperTree where
  /-- the nodes -/
  nodes : Finset Node
  /-- the empty word is a node -/
  root_mem : ([] : Node) ∈ nodes
  /-- the nodes are reduced words -/
  reduced : ∀ g ∈ nodes, Reduced g
  /-- the tree is closed under removing the first letter -/
  tail_mem : ∀ g ∈ nodes, g.tail ∈ nodes
  /-- every node has one or three neighbours -/
  degree_one_or_three : ∀ g ∈ nodes,
    (Finset.univ.filter (fun c : Fin 3 => mv g c ∈ nodes)).card = 1 ∨
      (Finset.univ.filter (fun c : Fin 3 => mv g c ∈ nodes)).card = 3

namespace ProperTree

/-- The number of neighbours of `g` in the tree. -/
def deg (T : ProperTree) (g : Node) : ℕ :=
  (Finset.univ.filter (fun c : Fin 3 => mv g c ∈ T.nodes)).card

/-- `g` is a leaf of the tree. -/
def isLeaf (T : ProperTree) (g : Node) : Bool := decide (T.deg g = 1)

/-- What a robot on `g` sees along the colour `c`: `0` no edge, `1` a leaf, `2` a node of degree
three. -/
def look (T : ProperTree) (g : Node) (c : Fin 3) : Fin 3 :=
  if mv g c ∈ T.nodes then (if T.isLeaf (mv g c) then 1 else 2) else 0

/-- The colour of the edge of a leaf: the first colour along which there is an edge. -/
def leafColour (T : ProperTree) (g : Node) : Fin 3 :=
  if mv g 0 ∈ T.nodes then 0 else if mv g 1 ∈ T.nodes then 1 else 2

end ProperTree

/-- An **abstract robot** with the states `S`: its initial state; from its state and its view it
stops (`none`) or picks a colour (`act`); its new state is a function of its state, its view where
it was and the colour it took (`upd`). -/
structure Robot (S : Type) where
  /-- the initial state -/
  init : S
  /-- stop, or the colour to take -/
  act : S → (Fin 3 → Fin 3) → Option (Fin 3)
  /-- the state after the move -/
  upd : S → (Fin 3 → Fin 3) → Fin 3 → S

namespace Robot

variable {S : Type}

/-- One step of the robot on `T`: `none` when it stops on its node; on a leaf it takes the edge
of the leaf. -/
def step (R : Robot S) (T : ProperTree) (x : Node × S) : Option (Node × S) :=
  match R.act x.2 (T.look x.1) with
  | none => none
  | some c =>
    let d := if T.isLeaf x.1 then T.leafColour x.1 else c
    some (mv x.1 d, R.upd x.2 (T.look x.1) d)

/-- The node and the state of the robot after `t` steps, from the empty word in the initial
state; a robot that has stopped stays. -/
def conf (R : Robot S) (T : ProperTree) : ℕ → Node × S
  | 0 => ([], R.init)
  | t + 1 => (R.step T (conf R T t)).getD (conf R T t)

/-- The robot **explores `T` and stops**: at some step it stops, and every node of `T` has been
visited by then. -/
def ExploresStops (R : Robot S) (T : ProperTree) : Prop :=
  ∃ t, R.step T (R.conf T t) = none ∧ ∀ g ∈ T.nodes, ∃ u ≤ t, (R.conf T u).1 = g

end Robot

/-! ## Helpers, §A. The words of `Γ = Z₂ * Z₂ * Z₂`

The nodes of the infinite proper tree are the elements of the group `Γ` generated by three
involutions (the colours).  A node is a reduced word, the last move first.  `wmul g h` is the
node reached from `g` by the moves of `h` (the product `g · h`), `winv g` is the inverse (the
reverse word), and `wrel P y = P⁻¹ · y` is the position of `y` seen from `P`; left
multiplication is a colour-preserving automorphism of the tree (`wmul_mv`). -/

/-- A reduced word without its first letter is reduced. -/
theorem reduced_tail : ∀ {l : Node}, Reduced l → Reduced l.tail
  | [], _ => trivial
  | [_], _ => trivial
  | _ :: _ :: _, h => h.2

/-- `a :: l` is reduced iff `l` is reduced and does not start with `a`. -/
theorem reduced_cons {a : Fin 3} : ∀ {l : Node}, Reduced (a :: l) ↔ Reduced l ∧ l.head? ≠ some a
  | [] => ⟨fun _ => ⟨trivial, by simp⟩, fun _ => trivial⟩
  | b :: t => by
    show (a ≠ b ∧ Reduced (b :: t)) ↔ Reduced (b :: t) ∧ some b ≠ some a
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h2, fun h => h1 (Option.some.inj h).symm⟩
    · rintro ⟨h2, h1⟩
      exact ⟨fun h => h1 (by rw [h]), h2⟩

/-- Reduced words are the chains of pairwise distinct consecutive letters. -/
theorem reduced_iff_isChain : ∀ l : Node, Reduced l ↔ l.IsChain (· ≠ ·)
  | [] => ⟨fun _ => List.IsChain.nil, fun _ => trivial⟩
  | [a] => ⟨fun _ => List.IsChain.singleton a, fun _ => trivial⟩
  | a :: b :: t => by
    rw [List.isChain_cons_cons, ← reduced_iff_isChain (b :: t)]
    exact Iff.rfl

/-- The reverse of a reduced word is reduced. -/
theorem reduced_reverse {l : Node} (h : Reduced l) : Reduced l.reverse := by
  rw [reduced_iff_isChain] at h ⊢
  exact List.isChain_reverse.mpr (h.imp (fun _ _ hab => hab.symm))

/-- A prefix of a reduced word is reduced. -/
theorem reduced_take {l : Node} (h : Reduced l) (n : ℕ) : Reduced (l.take n) := by
  rw [reduced_iff_isChain] at h ⊢
  exact h.take n

/-- Dropping in two steps. -/
theorem drop_add_eq : ∀ (l : Node) (n k : ℕ), l.drop (n + k) = (l.drop n).drop k
  | l, 0, k => by simp
  | [], n + 1, k => by simp
  | a :: l, n + 1, k => by
    rw [Nat.succ_add]
    exact drop_add_eq l n k

/-- A suffix of a reduced word is reduced. -/
theorem reduced_drop {l : Node} (h : Reduced l) : ∀ n : ℕ, Reduced (l.drop n)
  | 0 => h
  | n + 1 => by
    rw [drop_add_eq, List.drop_one]
    exact reduced_tail (reduced_drop h n)

/-- The neighbour along `c`, as a test on the first letter. -/
theorem mv_eq (g : Node) (c : Fin 3) : mv g c = if g.head? = some c then g.tail else c :: g := by
  cases g with
  | nil => simp [mv]
  | cons c' t => simp [mv]

/-- The neighbour of a reduced word is reduced. -/
theorem reduced_mv {g : Node} (hg : Reduced g) (c : Fin 3) : Reduced (mv g c) := by
  rw [mv_eq]
  split_ifs with h
  · exact reduced_tail hg
  · exact reduced_cons.mpr ⟨hg, h⟩

/-- Moving twice along the same colour comes back. -/
theorem mv_mv {g : Node} (hg : Reduced g) (c : Fin 3) : mv (mv g c) c = g := by
  cases g with
  | nil => simp [mv]
  | cons a t =>
    by_cases hac : a = c
    · subst hac
      have ht : t.head? ≠ some a := (reduced_cons.mp hg).2
      rw [show mv (a :: t) a = t by simp [mv], mv_eq, ite_eq_right ht]
    · simp [mv, hac]

/-- Moving along a colour is injective. -/
theorem mv_inj {g g' : Node} (hg : Reduced g) (hg' : Reduced g') (c : Fin 3)
    (h : mv g c = mv g' c) : g = g' := by
  rw [← mv_mv hg c, h, mv_mv hg' c]

/-- A move changes the length by one. -/
theorem length_mv (g : Node) (c : Fin 3) :
    (mv g c).length + 1 = g.length ∨ (mv g c).length = g.length + 1 := by
  rw [mv_eq]
  split_ifs with h
  · left
    cases g with
    | nil => simp at h
    | cons a t => simp
  · right
    simp

/-- A move does not change the first move (the last letter) of a long enough word. -/
theorem getLast?_mv {g : Node} (hg : g ≠ []) (c : Fin 3) (hm : mv g c ≠ []) :
    (mv g c).getLast? = g.getLast? := by
  rw [mv_eq] at hm ⊢
  split_ifs with h
  · rw [ite_eq_left h] at hm
    cases g with
    | nil => exact absurd rfl hg
    | cons a t =>
      cases t with
      | nil => exact absurd rfl hm
      | cons b u => simp
  · cases g with
    | nil => exact absurd rfl hg
    | cons a t => simp

/-- The product `g · h` in `Γ`: the node reached from `g` by the moves of `h`. -/
def wmul (g h : Node) : Node := h.foldr (fun c x => mv x c) g

/-- The inverse in `Γ`: the reverse word. -/
def winv (g : Node) : Node := g.reverse

/-- The position of `y` seen from `P`: `P⁻¹ · y`. -/
def wrel (P y : Node) : Node := wmul (winv P) y

/-- The empty word acts as a right identity for `wmul`: following no moves from `g` leaves the node `g`. No hypothesis is needed. -/
theorem wmul_nil (g : Node) : wmul g [] = g := rfl

/-- Prepending a colour to the move word: `wmul g (c :: h)` first follows the moves of `h` from `g`, then takes the neighbour along `c`, i.e. it is `mv (wmul g h) c`. No hypothesis is needed. -/
theorem wmul_cons (g h : Node) (c : Fin 3) : wmul g (c :: h) = mv (wmul g h) c := rfl

/-- Products of reduced words are reduced. -/
theorem reduced_wmul {g : Node} (hg : Reduced g) : ∀ h : Node, Reduced (wmul g h)
  | [] => hg
  | c :: h => reduced_mv (reduced_wmul hg h) c

/-- Left multiplication commutes with the moves: it is an automorphism of the tree. -/
theorem wmul_mv {g h : Node} (hg : Reduced g) (hh : Reduced h) (c : Fin 3) :
    wmul g (mv h c) = mv (wmul g h) c := by
  rw [mv_eq h c]
  split_ifs with hc
  · cases h with
    | nil => simp at hc
    | cons a t =>
      obtain rfl : a = c := by simpa using hc
      show wmul g t = mv (mv (wmul g t) a) a
      rw [mv_mv (reduced_wmul hg t)]
  · rfl

/-- The empty word is the identity on the left. -/
theorem wmul_nil_left : ∀ {h : Node}, Reduced h → wmul [] h = h
  | [], _ => rfl
  | c :: t, hh => by
    rw [wmul_cons, wmul_nil_left (show Reduced t from reduced_tail hh), mv_eq,
      ite_eq_right (reduced_cons.mp hh).2]

/-- Associativity. -/
theorem wmul_assoc {g h : Node} (hg : Reduced g) (hh : Reduced h) :
    ∀ k : Node, wmul (wmul g h) k = wmul g (wmul h k)
  | [] => rfl
  | c :: k => by
    rw [wmul_cons, wmul_cons, wmul_assoc hg hh k, wmul_mv hg (reduced_wmul hh k)]

/-- The inverse of a reduced word is reduced: `winv g` is the reverse word `g.reverse`, and reversing preserves the absence of two consecutive equal colours. The hypothesis `hg` is exactly that `g` is reduced. -/
theorem reduced_winv {g : Node} (hg : Reduced g) : Reduced (winv g) := reduced_reverse hg

/-- Inverting twice returns the original word: `winv (winv g) = g`, since `winv` is reversal and reversing twice is the identity. No hypothesis is needed. -/
theorem winv_winv (g : Node) : winv (winv g) = g := List.reverse_reverse g

/-- Inversion preserves length: `(winv g).length = g.length`, since `winv g` is the reverse word of `g`. No hypothesis is needed. -/
theorem length_winv (g : Node) : (winv g).length = g.length := List.length_reverse

/-- `g · g⁻¹ = 1`. -/
theorem wmul_winv : ∀ {g : Node}, Reduced g → wmul g (winv g) = []
  | [], _ => rfl
  | c :: t, hg => by
    have h1 : wmul (c :: t) (winv (c :: t)) = wmul (mv (c :: t) c) (winv t) := by
      simp only [wmul, winv, List.reverse_cons, List.foldr_append, List.foldr_cons,
        List.foldr_nil]
    rw [h1, show mv (c :: t) c = t by simp [mv]]
    exact wmul_winv (reduced_tail hg)

/-- `g⁻¹ · g = 1`. -/
theorem winv_wmul {g : Node} (hg : Reduced g) : wmul (winv g) g = [] := by
  have h := wmul_winv (reduced_winv hg)
  rwa [winv_winv] at h

/-- Cancellation on the left. -/
theorem wmul_cancel {g y : Node} (hg : Reduced g) (hy : Reduced y) :
    wmul (winv g) (wmul g y) = y := by
  rw [← wmul_assoc (reduced_winv hg) hg, winv_wmul hg, wmul_nil_left hy]

/-- Cancellation on the left, the other way. -/
theorem wmul_cancel' {g y : Node} (hg : Reduced g) (hy : Reduced y) :
    wmul g (wmul (winv g) y) = y := by
  rw [← wmul_assoc hg (reduced_winv hg), wmul_winv hg, wmul_nil_left hy]

/-- Left multiplication is injective. -/
theorem wmul_inj {g y y' : Node} (hg : Reduced g) (hy : Reduced y) (hy' : Reduced y')
    (h : wmul g y = wmul g y') : y = y' := by
  rw [← wmul_cancel hg hy, h, wmul_cancel hg hy']

/-- Inverses are unique. -/
theorem winv_unique {x y : Node} (hx : Reduced x) (hy : Reduced y) (h : wmul x y = []) :
    y = winv x := by
  have h1 : wmul (winv x) (wmul x y) = y := wmul_cancel hx hy
  rw [h] at h1
  exact h1.symm

/-- The inverse of a product. -/
theorem winv_wmul_eq {g h : Node} (hg : Reduced g) (hh : Reduced h) :
    winv (wmul g h) = wmul (winv h) (winv g) := by
  refine (winv_unique (reduced_wmul hg h)
    (reduced_wmul (reduced_winv hh) (winv g)) ?_).symm
  rw [wmul_assoc hg hh, ← wmul_assoc hh (reduced_winv hh), wmul_winv hh,
    wmul_nil_left (reduced_winv hg), wmul_winv hg]

/-- A relative position is reduced whenever the reference point is: `hP : Reduced P` gives `Reduced (winv P)`, and `reduced_wmul` then makes `wrel P y = wmul (winv P) y` reduced. No hypothesis on `y` is needed. -/
theorem reduced_wrel {P : Node} (hP : Reduced P) (y : Node) : Reduced (wrel P y) :=
  reduced_wmul (reduced_winv hP) y

/-- `P⁻¹ · (P · z) = z`. -/
theorem wrel_wmul {P z : Node} (hP : Reduced P) (hz : Reduced z) : wrel P (wmul P z) = z :=
  wmul_cancel hP hz

/-- `P · (P⁻¹ · y) = y`. -/
theorem wmul_wrel {P y : Node} (hP : Reduced P) (hy : Reduced y) : wmul P (wrel P y) = y :=
  wmul_cancel' hP hy

/-- Relative positions follow the moves. -/
theorem wrel_mv {P y : Node} (hP : Reduced P) (hy : Reduced y) (c : Fin 3) :
    wrel P (mv y c) = mv (wrel P y) c :=
  wmul_mv (reduced_winv hP) hy c

/-- The position of a node seen from itself is the empty word: `wrel P P = []`. The hypothesis `hP : Reduced P` is what `winv_wmul` needs for the cancellation `P⁻¹ · P = 1`. -/
theorem wrel_self {P : Node} (hP : Reduced P) : wrel P P = [] := winv_wmul hP

/-- Seen from the empty word, every position is itself: `wrel [] y = y`. The hypothesis `hy : Reduced y` is what `wmul_nil_left` needs for the empty word to act as a left identity. -/
theorem wrel_nil_left {y : Node} (hy : Reduced y) : wrel [] y = y := wmul_nil_left hy

/-- The cocycle rule `P⁻¹ y = (P⁻¹ Q)(Q⁻¹ y)`. -/
theorem wrel_trans {P Q y : Node} (hP : Reduced P) (hQ : Reduced Q) (hy : Reduced y) :
    wrel P y = wmul (wrel P Q) (wrel Q y) := by
  unfold wrel
  rw [wmul_assoc (reduced_winv hP) hQ, wmul_cancel' hQ hy]

/-- Relative positions are injective in the point. -/
theorem wrel_inj {P y y' : Node} (hP : Reduced P) (hy : Reduced y) (hy' : Reduced y')
    (h : wrel P y = wrel P y') : y = y' :=
  wmul_inj (reduced_winv hP) hy hy' h

/-- Lengths of products: an upper bound. -/
theorem length_wmul_le (g : Node) : ∀ h : Node, (wmul g h).length ≤ g.length + h.length
  | [] => by simp [wmul]
  | c :: h => by
    have := length_wmul_le g h
    rcases length_mv (wmul g h) c with h1 | h1 <;>
      · rw [wmul_cons]; simp only [List.length_cons]; omega

/-- Lengths of products: a lower bound. -/
theorem le_length_wmul (g : Node) : ∀ h : Node, g.length ≤ (wmul g h).length + h.length
  | [] => by simp [wmul]
  | c :: h => by
    have := le_length_wmul g h
    rcases length_mv (wmul g h) c with h1 | h1 <;>
      · rw [wmul_cons]; simp only [List.length_cons]; omega

/-- A short word does not change the first move of a product. -/
theorem getLast?_wmul_short {X : Node} (hX : Reduced X) : ∀ (z : Node), z.length < X.length →
    (wmul X z).getLast? = X.getLast?
  | [], _ => rfl
  | c :: z, hz => by
    have hz' : z.length < X.length := by simp at hz; omega
    have ih := getLast?_wmul_short hX z hz'
    have hl := le_length_wmul X z
    have hne : wmul X z ≠ [] := by
      intro h; rw [h] at hl; simp at hl; omega
    have hne' : mv (wmul X z) c ≠ [] := by
      intro h
      have h2 := length_mv (wmul X z) c
      rw [h] at h2
      simp only [List.length_nil] at h2
      have hz2 : z.length + 1 < X.length := by simpa using hz
      omega
    rw [wmul_cons, getLast?_mv hne c hne', ih]

/-- The length of the common prefix of two words. -/
def wcpl : Node → Node → ℕ
  | a :: l, b :: l' => if a = b then wcpl l l' + 1 else 0
  | _, _ => 0

/-- The common-prefix length `wcpl A L` never exceeds the length of its second argument `L`, for all `A` and `L`: a common prefix is a prefix of `L`. No hypothesis is needed. -/
theorem wcpl_le_right : ∀ (A L : Node), wcpl A L ≤ L.length
  | [], _ => Nat.zero_le _
  | _ :: _, [] => Nat.zero_le _
  | a :: l, b :: l' => by
    show (if a = b then wcpl l l' + 1 else 0) ≤ l'.length + 1
    have := wcpl_le_right l l'
    split_ifs <;> omega

/-- The common-prefix length `wcpl A L` never exceeds the length of its first argument `A`, for all `A` and `L`: a common prefix is a prefix of `A`. No hypothesis is needed. -/
theorem wcpl_le_left : ∀ (A L : Node), wcpl A L ≤ A.length
  | [], _ => Nat.zero_le _
  | _ :: _, [] => Nat.zero_le _
  | a :: l, b :: l' => by
    show (if a = b then wcpl l l' + 1 else 0) ≤ l.length + 1
    have := wcpl_le_left l l'
    split_ifs <;> omega

/-- The common prefix of any word `A` with the empty word is empty: `wcpl A [] = 0`. No hypothesis is needed. -/
theorem wcpl_nil_right (A : Node) : wcpl A [] = 0 := by cases A <;> rfl

/-- The common-prefix length is symmetric in its arguments: `wcpl A L = wcpl L A` for all `A` and `L`. No hypothesis is needed. -/
theorem wcpl_comm : ∀ (A L : Node), wcpl A L = wcpl L A
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: l, b :: l' => by
    show (if a = b then wcpl l l' + 1 else 0) = if b = a then wcpl l' l + 1 else 0
    rw [wcpl_comm l l']
    by_cases h : a = b
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- The common prefix of a word with a concatenation. -/
theorem wcpl_append_right (M : Node) : ∀ (L A : Node),
    wcpl A (L ++ M) = if wcpl A L < L.length then wcpl A L
      else L.length + wcpl (A.drop L.length) M
  | [], A => by
    rw [wcpl_nil_right]
    simp
  | b :: L, [] => by
    show (0 : ℕ) = if (0 : ℕ) < L.length + 1 then 0 else _
    rw [ite_eq_left (Nat.succ_pos _)]
  | b :: L, a :: A => by
    show (if a = b then wcpl A (L ++ M) + 1 else 0) =
      if (if a = b then wcpl A L + 1 else 0) < L.length + 1 then (if a = b then wcpl A L + 1 else 0)
      else L.length + 1 + wcpl (A.drop L.length) M
    rw [wcpl_append_right M L A]
    have := wcpl_le_right A L
    by_cases hab : a = b
    · simp only [ite_eq_left hab]
      split_ifs <;> omega
    · simp only [ite_eq_right hab]
      rw [ite_eq_left (Nat.succ_pos _)]

/-- Two words with a common beginning. -/
theorem wcpl_append_same (M M' : Node) : ∀ L : Node, wcpl (L ++ M) (L ++ M') = L.length + wcpl M M'
  | [] => by simp
  | a :: L => by
    show (if a = a then wcpl (L ++ M) (L ++ M') + 1 else 0) = L.length + 1 + wcpl M M'
    rw [ite_eq_left rfl, wcpl_append_same M M' L]
    omega

/-- A prefix that is longer than the common prefix does not change it. -/
theorem wcpl_take_append (R : Node) : ∀ (L X : Node) (m : ℕ), wcpl L X < m → m ≤ L.length →
    wcpl (L.take m ++ R) X = wcpl L X
  | [], _, m, h, hm => by
    simp at hm
    subst hm
    exact absurd h (Nat.not_lt_zero _)
  | _ :: _, _, 0, h, _ => absurd h (Nat.not_lt_zero _)
  | a :: L, [], m + 1, _, _ => by
    show wcpl (a :: (L.take m ++ R)) [] = 0
    rfl
  | a :: L, b :: X, m + 1, h, hm => by
    show (if a = b then wcpl (L.take m ++ R) X + 1 else 0) = if a = b then wcpl L X + 1 else 0
    by_cases hab : a = b
    · have h' : wcpl L X < m := by
        have : (if a = b then wcpl L X + 1 else 0) < m + 1 := h
        rw [ite_eq_left hab] at this
        omega
      rw [ite_eq_left hab, ite_eq_left hab, wcpl_take_append R L X m h' (by simp at hm; omega)]
    · rw [ite_eq_right hab, ite_eq_right hab]

/-- **The product formula**: `A · E` cancels the common part of the end of `A` and the beginning
of `E`, and concatenates the rest. -/
theorem wmul_eq {A : Node} (hA : Reduced A) : ∀ {E : Node}, Reduced E →
    wmul A E = E.take (E.length - wcpl A E.reverse) ++ A.drop (wcpl A E.reverse)
  | [], _ => by
    rw [List.reverse_nil, wcpl_nil_right]
    simp [wmul]
  | e :: E', hE => by
    have hE' : Reduced E' := reduced_tail hE
    have hne : E'.head? ≠ some e := (reduced_cons.mp hE).2
    have ih := wmul_eq hA hE'
    have hj : wcpl A E'.reverse ≤ E'.length := by
      have := wcpl_le_right A E'.reverse
      simpa using this
    rw [wmul_cons, ih, List.reverse_cons, wcpl_append_right, List.length_reverse]
    by_cases hlt : wcpl A E'.reverse < E'.length
    · rw [ite_eq_left hlt]
      obtain ⟨n, hn⟩ : ∃ n, E'.length - wcpl A E'.reverse = n + 1 :=
        ⟨E'.length - wcpl A E'.reverse - 1, by omega⟩
      have hhead : (E'.take (E'.length - wcpl A E'.reverse) ++ A.drop (wcpl A E'.reverse)).head?
          = E'.head? := by
        rw [hn]
        cases E' with
        | nil => simp at hlt
        | cons a t => simp
      rw [mv_eq, hhead, ite_eq_right hne,
        show (e :: E').length - wcpl A E'.reverse = n + 1 + 1 by simp; omega,
        List.take_succ_cons, hn, List.cons_append]
    · rw [ite_eq_right hlt]
      have hj' : wcpl A E'.reverse = E'.length := by omega
      rw [hj', Nat.sub_self, List.take_zero, List.nil_append, drop_add_eq]
      generalize A.drop E'.length = D
      cases D with
      | nil =>
        simp [mv, wcpl]
      | cons a D' =>
        by_cases hae : a = e
        · have h1 : wcpl (a :: D') [e] = 1 := by
            show (if a = e then wcpl D' [] + 1 else 0) = 1
            rw [ite_eq_left hae, wcpl_nil_right]
          rw [h1, show mv (a :: D') e = D' by simp [mv, hae]]
          simp
        · have h1 : wcpl (a :: D') [e] = 0 := by
            show (if a = e then wcpl D' [] + 1 else 0) = 0
            rw [ite_eq_right hae]
          rw [h1, show mv (a :: D') e = e :: a :: D' by simp [mv, hae]]
          simp

/-! ### Small list facts -/

/-- Taking the first `l₁.length` entries of `l₁ ++ l₂` recovers `l₁`. No hypothesis is needed. -/
theorem take_append_length (l₁ l₂ : Node) : (l₁ ++ l₂).take l₁.length = l₁ := by
  induction l₁ with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- Dropping the first `l₁.length` entries of `l₁ ++ l₂` leaves `l₂`. No hypothesis is needed. -/
theorem drop_append_length (l₁ l₂ : Node) : (l₁ ++ l₂).drop l₁.length = l₂ := by
  induction l₁ with
  | nil => rfl
  | cons a l ih => simp [ih]

/-- If the second word `M` is nonempty (`hM`), the last entry of `L ++ M` is the last entry of `M`; `L` may be empty. -/
theorem getLast?_append_ne {L M : Node} (hM : M ≠ []) : (L ++ M).getLast? = M.getLast? := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases hL : L ++ M with
    | nil => exact absurd (List.append_eq_nil_iff.mp hL).2 hM
    | cons b t =>
      rw [List.cons_append, hL, List.getLast?_cons_cons, ← hL, ih]

/-- Dropping a proper initial segment (`j < X.length`) does not change the last entry of `X`. -/
theorem getLast?_drop_lt : ∀ (X : Node) (j : ℕ), j < X.length → (X.drop j).getLast? = X.getLast?
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, 0, _ => rfl
  | a :: X, j + 1, h => by
    have h' : j < X.length := by simp at h; omega
    rw [show (a :: X).drop (j + 1) = X.drop j from rfl, getLast?_drop_lt X j h']
    cases X with
    | nil => simp at h'
    | cons b t => rw [List.getLast?_cons_cons]

/-- If the first word `L` is nonempty (`hL`), the head of `L ++ M` is the head of `L`; `M` is arbitrary. -/
theorem head?_append_ne {L M : Node} (hL : L ≠ []) : (L ++ M).head? = L.head? := by
  cases L with
  | nil => exact absurd rfl hL
  | cons a t => rfl

/-- If `A` and `B` have heads `a` and `b` (`ha`, `hb`) with `a ≠ b` (`hab`), their common-prefix length `wcpl A B` is `0`. -/
theorem wcpl_eq_zero_of_head {A B : Node} {a b : Fin 3} (ha : A.head? = some a)
    (hb : B.head? = some b) (hab : a ≠ b) : wcpl A B = 0 := by
  cases A with
  | nil => simp at ha
  | cons a' A =>
    cases B with
    | nil => simp at hb
    | cons b' B =>
      simp only [List.head?_cons, Option.some.injEq] at ha hb
      show (if a' = b' then wcpl A B + 1 else 0) = 0
      exact ite_eq_right (fun h => hab (by rw [← ha, ← hb]; exact h))

/-! ### Periodic words: Fine–Wilf (weak form) -/

/-- A word has period `p`. -/
def Periodic (p : ℕ) (l : Node) : Prop := ∀ i, i + p < l.length → l[i]? = l[i + p]?

/-- Iterating `Periodic p l` (`h`): shifting an index by `k * p` preserves the entry of `l`, provided `i + k * p < l.length`. -/
theorem Periodic.mul {p : ℕ} {l : Node} (h : Periodic p l) :
    ∀ k i, i + k * p < l.length → l[i]? = l[i + k * p]?
  | 0, i, _ => by simp
  | k + 1, i, hi => by
    rw [Nat.succ_mul] at hi ⊢
    have h1 : i + k * p < l.length := by omega
    rw [Periodic.mul h k i h1, h (i + k * p) (by omega), Nat.add_assoc]

/-- **Fine–Wilf, weak form**: two words of the same length with periods `p` and `q` that agree on
their first `p * q` letters are equal. -/
theorem fine_wilf {p q : ℕ} {l l' : Node} (hp : 0 < p) (hq : 0 < q) (hlen : l.length = l'.length)
    (h1 : Periodic p l) (h2 : Periodic q l') (hag : ∀ i < p * q, l[i]? = l'[i]?) : l = l' := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < l.length
  · have key := Nat.mod_add_div i (p * q)
    have hr : i % (p * q) < p * q := Nat.mod_lt _ (Nat.mul_pos hp hq)
    have e1 : l[i]? = l[i % (p * q)]? := by
      have hk : i % (p * q) + (i / (p * q) * q) * p = i := by
        linarith [key, show (i / (p * q) * q) * p = p * q * (i / (p * q)) by ring]
      have := h1.mul (i / (p * q) * q) (i % (p * q)) (by rw [hk]; exact hi)
      rw [hk] at this
      exact this.symm
    have e2 : l'[i]? = l'[i % (p * q)]? := by
      have hk : i % (p * q) + (i / (p * q) * p) * q = i := by
        linarith [key, show (i / (p * q) * p) * q = p * q * (i / (p * q)) by ring]
      have := h2.mul (i / (p * q) * p) (i % (p * q)) (by rw [hk]; omega)
      rw [hk] at this
      exact this.symm
    rw [e1, e2, hag _ hr]
  · have h3 : l.length ≤ i := not_lt.mp hi
    rw [List.getElem?_eq_none h3, List.getElem?_eq_none (hlen ▸ h3)]

/-! ### Powers and cyclically reduced words -/

/-- Powers in `Γ`: `wpow ρ k = ρ ^ k`. -/
def wpow (ρ : Node) : ℕ → Node
  | 0 => []
  | k + 1 => wmul (wpow ρ k) ρ

/-- Every power `wpow ρ k` of a reduced word `ρ` (`hρ`, no two consecutive colours equal) is itself reduced, for all `k`. -/
theorem reduced_wpow {ρ : Node} (hρ : Reduced ρ) : ∀ k, Reduced (wpow ρ k)
  | 0 => trivial
  | k + 1 => reduced_wmul (reduced_wpow hρ k) ρ

/-- A word is **cyclically reduced** when it has two letters at least and its first and last
letters differ: its powers do not cancel. -/
def CycRed (ρ : Node) : Prop := 2 ≤ ρ.length ∧ ρ.head? ≠ ρ.getLast?

/-- The powers of a cyclically reduced word are concatenations. -/
theorem wpow_succ_cyc {ρ : Node} (hρ : Reduced ρ) (hc : CycRed ρ) :
    ∀ k, wpow ρ (k + 1) = ρ ++ wpow ρ k
  | 0 => by
    show wmul [] ρ = ρ ++ []
    rw [wmul_nil_left hρ, List.append_nil]
  | k + 1 => by
    have ih := wpow_succ_cyc hρ hc k
    show wmul (wpow ρ (k + 1)) ρ = ρ ++ wpow ρ (k + 1)
    have hne : ρ ≠ [] := by intro h; rw [h] at hc; simp [CycRed] at hc
    obtain ⟨a, ha⟩ : ∃ a, ρ.head? = some a := by
      cases ρ with
      | nil => exact absurd rfl hne
      | cons a t => exact ⟨a, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, ρ.getLast? = some b := by
      cases h : ρ.getLast? with
      | none => simp at h; exact absurd h hne
      | some b => exact ⟨b, rfl⟩
    have hab : a ≠ b := by intro h; apply hc.2; rw [ha, hb, h]
    have h0 : wcpl (wpow ρ (k + 1)) ρ.reverse = 0 := by
      refine wcpl_eq_zero_of_head (a := a) (b := b) ?_ ?_ hab
      · rw [ih, head?_append_ne hne, ha]
      · rw [List.head?_reverse, hb]
    rw [wmul_eq (reduced_wpow hρ (k + 1)) hρ, h0, Nat.sub_zero, List.take_length, List.drop_zero]

/-- For a reduced, cyclically reduced word `ρ` (`hρ`, `hc`: length at least `2` and head different from last), the `k`-th power has length `k * ρ.length`: no cancellation occurs at the joins. -/
theorem length_wpow_cyc {ρ : Node} (hρ : Reduced ρ) (hc : CycRed ρ) :
    ∀ k, (wpow ρ k).length = k * ρ.length
  | 0 => by simp [wpow]
  | k + 1 => by
    rw [wpow_succ_cyc hρ hc k, List.length_append, length_wpow_cyc hρ hc k, Nat.succ_mul]
    omega

/-- A positive power `wpow ρ (k + 1)` of a reduced, cyclically reduced word `ρ` (`hρ`, `hc`) has the same head as `ρ`. -/
theorem head?_wpow_cyc {ρ : Node} (hρ : Reduced ρ) (hc : CycRed ρ) (k : ℕ) :
    (wpow ρ (k + 1)).head? = ρ.head? := by
  have hne : ρ ≠ [] := by intro h; rw [h] at hc; simp [CycRed] at hc
  rw [wpow_succ_cyc hρ hc k, head?_append_ne hne]

/-- A positive power `wpow ρ (k + 1)` of a reduced, cyclically reduced word `ρ` (`hρ`, `hc`) is nonempty. -/
theorem wpow_ne_nil_cyc {ρ : Node} (hρ : Reduced ρ) (hc : CycRed ρ) (k : ℕ) :
    wpow ρ (k + 1) ≠ [] := by
  intro h
  have h1 := head?_wpow_cyc hρ hc k
  rw [h] at h1
  have h2 := hc.1
  cases ρ with
  | nil => simp at h2
  | cons a t => simp at h1

/-- A positive power `wpow ρ (k + 1)` of a reduced, cyclically reduced word `ρ` (`hρ`, `hc`) has the same last entry as `ρ`. -/
theorem getLast?_wpow_cyc {ρ : Node} (hρ : Reduced ρ) (hc : CycRed ρ) :
    ∀ k, (wpow ρ (k + 1)).getLast? = ρ.getLast?
  | 0 => by rw [wpow_succ_cyc hρ hc 0]; simp [wpow]
  | k + 1 => by
    rw [wpow_succ_cyc hρ hc (k + 1), getLast?_append_ne (wpow_ne_nil_cyc hρ hc k),
      getLast?_wpow_cyc hρ hc k]

/-- The letters of a power of a cyclically reduced word. -/
theorem getElem?_wpow_cyc {ρ : Node} (hρ : Reduced ρ) (hc : CycRed ρ) :
    ∀ k i, (wpow ρ k)[i]? = if i < k * ρ.length then ρ[i % ρ.length]? else none
  | 0, i => by simp [wpow]
  | k + 1, i => by
    have hpos : 0 < ρ.length := by have := hc.1; omega
    rw [wpow_succ_cyc hρ hc k]
    by_cases hi : i < ρ.length
    · have h2 : i < (k + 1) * ρ.length := by rw [Nat.succ_mul]; omega
      rw [List.getElem?_append_left hi, Nat.mod_eq_of_lt hi, ite_eq_left h2]
    · have hi' : ρ.length ≤ i := not_lt.mp hi
      rw [List.getElem?_append_right hi', getElem?_wpow_cyc hρ hc k (i - ρ.length)]
      have hmod : (i - ρ.length) % ρ.length = i % ρ.length := (Nat.mod_eq_sub_mod hi').symm
      by_cases h2 : i < (k + 1) * ρ.length
      · have h3 : i - ρ.length < k * ρ.length := by rw [Nat.succ_mul] at h2; omega
        rw [ite_eq_left h3, ite_eq_left h2, hmod]
      · have h3 : ¬ (i - ρ.length < k * ρ.length) := by rw [Nat.succ_mul] at h2; omega
        rw [ite_eq_right h3, ite_eq_right h2]

/-- A power of a cyclically reduced word is periodic. -/
theorem periodic_wpow_cyc {ρ : Node} (hρ : Reduced ρ) (hc : CycRed ρ) (k : ℕ) :
    Periodic ρ.length (wpow ρ k) := by
  intro i hi
  have hpos : 0 < ρ.length := by have := hc.1; omega
  rw [length_wpow_cyc hρ hc] at hi
  have h1 : i < k * ρ.length := by omega
  rw [getElem?_wpow_cyc hρ hc k i, getElem?_wpow_cyc hρ hc k (i + ρ.length), ite_eq_left h1,
    ite_eq_left hi, Nat.add_mod_right]

/-- The inverse of a cyclically reduced word is cyclically reduced. -/
theorem cycRed_winv {ρ : Node} (hc : CycRed ρ) : CycRed (winv ρ) := by
  refine ⟨by rw [length_winv]; exact hc.1, ?_⟩
  unfold winv
  rw [List.head?_reverse, List.getLast?_reverse]
  exact fun h => hc.2 h.symm

/-- A power of a cyclically reduced word commutes with the word itself: `wpow ρ k ++ ρ = ρ ++ wpow ρ k`. The hypotheses are that `ρ` is reduced (`hρ`) and cyclically reduced (`hc`: length at least `2` and first and last letters differ), so no cancellation occurs at the junction and `wpow ρ (k + 1)` is the concatenation `ρ ++ wpow ρ k`. -/
theorem wpow_comm_cyc {ρ : Node} (hρ : Reduced ρ) (hc : CycRed ρ) :
    ∀ k, wpow ρ k ++ ρ = ρ ++ wpow ρ k
  | 0 => by simp [wpow]
  | k + 1 => by
    rw [wpow_succ_cyc hρ hc k, List.append_assoc, wpow_comm_cyc hρ hc k]

/-- The inverse of a power is the power of the inverse. -/
theorem winv_wpow_cyc {ρ : Node} (hρ : Reduced ρ) (hc : CycRed ρ) :
    ∀ k, winv (wpow ρ k) = wpow (winv ρ) k
  | 0 => rfl
  | k + 1 => by
    rw [wpow_succ_cyc hρ hc k, wpow_succ_cyc (reduced_winv hρ) (cycRed_winv hc) k]
    have ih := winv_wpow_cyc hρ hc k
    unfold winv at ih ⊢
    rw [List.reverse_append, ih]
    exact wpow_comm_cyc (reduced_winv hρ) (cycRed_winv hc) k

/-! ### The cyclic decomposition of a word -/

/-- Every reduced word is `U⁻¹ Rn U` (as lists: `U.reverse ++ Rn ++ U`) with `Rn` cyclically
reduced or of length at most one. -/
theorem cyc_decomp : ∀ (n : ℕ) (ρ : Node), ρ.length ≤ n → Reduced ρ →
    ∃ U Rn : Node, ρ = U.reverse ++ Rn ++ U ∧ (Rn.length ≤ 1 ∨ CycRed Rn) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ρ hn hρ
    by_cases hcase : ρ.length ≤ 1 ∨ ρ.head? ≠ ρ.getLast?
    · refine ⟨[], ρ, by simp, ?_⟩
      rcases hcase with h | h
      · exact Or.inl h
      · by_cases h1 : ρ.length ≤ 1
        · exact Or.inl h1
        · exact Or.inr ⟨by omega, h⟩
    · push Not at hcase
      obtain ⟨hlen, hhl⟩ := hcase
      obtain ⟨a, t, rfl⟩ : ∃ a t, ρ = a :: t := by
        cases ρ with
        | nil => simp at hlen
        | cons a t => exact ⟨a, t, rfl⟩
      have ht : t ≠ [] := by intro h; rw [h] at hlen; simp at hlen
      have hlast : t.getLast ht = a := by
        have h1 : (a :: t).getLast? = t.getLast? := by
          cases t with
          | nil => exact absurd rfl ht
          | cons b u => rw [List.getLast?_cons_cons]
        rw [List.head?_cons, h1, List.getLast?_eq_some_getLast ht] at hhl
        exact (Option.some.inj hhl).symm
      have ht_eq : t = t.dropLast ++ [a] := by
        rw [← hlast]; exact (List.dropLast_append_getLast ht).symm
      have hmid : Reduced t.dropLast := by
        have h1 : Reduced t := reduced_tail hρ
        rw [ht_eq] at h1
        rw [reduced_iff_isChain] at h1 ⊢
        exact (List.isChain_append.mp h1).1
      have hlt : t.dropLast.length ≤ n - 2 := by
        have : t.dropLast.length = t.length - 1 := List.length_dropLast
        simp at hn hlen
        omega
      obtain ⟨U', Rn', hU', hRn'⟩ := ih (n - 2) (by simp at hn hlen; omega) t.dropLast hlt hmid
      refine ⟨U' ++ [a], Rn', ?_, hRn'⟩
      rw [ht_eq, hU']
      simp

/-- Dropping the first piece of a concatenation of three. -/
theorem drop_app3 (a b c : Node) : (a ++ b ++ c).drop a.length = b ++ c := by
  rw [List.append_assoc]
  exact drop_append_length a (b ++ c)

/-- Powers of a word that is conjugate to a cyclically reduced one. -/
theorem wpow_decomp {U Rn : Node} (hred : Reduced (U.reverse ++ Rn ++ U)) (hRn : CycRed Rn) :
    ∀ k, wpow (U.reverse ++ Rn ++ U) (k + 1) = U.reverse ++ wpow Rn (k + 1) ++ U
  | 0 => by
    show wmul [] _ = _
    have hRnr : Reduced Rn := by
      rw [reduced_iff_isChain] at hred ⊢
      exact (List.isChain_append.mp (List.isChain_append.mp hred).1).2.1
    rw [wmul_nil_left hred]
    show _ = U.reverse ++ wmul [] Rn ++ U
    rw [wmul_nil_left hRnr]
  | k + 1 => by
    have hRnr : Reduced Rn := by
      rw [reduced_iff_isChain] at hred ⊢
      exact (List.isChain_append.mp (List.isChain_append.mp hred).1).2.1
    have ih := wpow_decomp hred hRn k
    show wmul (wpow (U.reverse ++ Rn ++ U) (k + 1)) (U.reverse ++ Rn ++ U) = _
    have hne : Rn ≠ [] := by intro h; rw [h] at hRn; simp [CycRed] at hRn
    obtain ⟨a, ha⟩ : ∃ a, Rn.head? = some a := by
      cases Rn with
      | nil => exact absurd rfl hne
      | cons a t => exact ⟨a, rfl⟩
    obtain ⟨b, hb⟩ : ∃ b, Rn.getLast? = some b := by
      cases h : Rn.getLast? with
      | none => simp at h; exact absurd h hne
      | some b => exact ⟨b, rfl⟩
    have hab : a ≠ b := by intro h; apply hRn.2; rw [ha, hb, h]
    have hrev : (U.reverse ++ Rn ++ U).reverse = U.reverse ++ (Rn.reverse ++ U) := by simp
    have hwne : wpow Rn (k + 1) ≠ [] := wpow_ne_nil_cyc hRnr hRn k
    have hcpl : wcpl (wpow (U.reverse ++ Rn ++ U) (k + 1)) (U.reverse ++ Rn ++ U).reverse
        = U.length := by
      rw [ih, hrev, List.append_assoc, wcpl_append_same, List.length_reverse]
      rw [wcpl_eq_zero_of_head (a := a) (b := b) ?_ ?_ hab, Nat.add_zero]
      · rw [head?_append_ne hwne, head?_wpow_cyc hRnr hRn, ha]
      · rw [head?_append_ne (by simpa using hne), List.head?_reverse, hb]
    rw [wmul_eq (reduced_wpow hred (k + 1)) hred, hcpl, ih, wpow_succ_cyc hRnr hRn (k + 1)]
    rw [show (U.reverse ++ Rn ++ U).length - U.length = (U.reverse ++ Rn).length by
        simp only [List.length_append, List.length_reverse]; omega,
      take_append_length, show U.length = U.reverse.length by simp, drop_app3]
    simp

/-- **The powers of a word whose first and last moves agree**: either the word is an involution,
or every power has the same first move. -/
theorem wpow_dichotomy {ρ : Node} (hρ : Reduced ρ) (_hne : ρ ≠ [])
    (hhl : ρ.head? = ρ.getLast?) :
    wpow ρ 2 = [] ∨ ∀ k, (wpow ρ (k + 1)).getLast? = ρ.getLast? := by
  obtain ⟨U, Rn, hU, hRn⟩ := cyc_decomp ρ.length ρ le_rfl hρ
  rcases hRn with hRn | hRn
  · left
    have hinv : winv ρ = ρ := by
      have hRr : Rn.reverse = Rn := by
        rcases Rn with _ | ⟨x, _ | ⟨y, z⟩⟩
        · rfl
        · rfl
        · simp at hRn
      rw [hU]
      unfold winv
      simp [hRr]
    show wmul (wmul [] ρ) ρ = []
    rw [wmul_nil_left hρ]
    calc wmul ρ ρ = wmul ρ (winv ρ) := by rw [hinv]
      _ = [] := wmul_winv hρ
  · right
    intro k
    have hUne : U ≠ [] := by
      intro h
      rw [h] at hU
      simp at hU
      rw [hU] at hhl
      exact hRn.2 hhl
    rw [hU] at hρ ⊢
    rw [wpow_decomp hρ hRn k, getLast?_append_ne hUne, getLast?_append_ne hUne]

/-! ### The small cancellation lemma -/

/-- The product of the words `f 0, …, f (n - 1)`. -/
def wprod (f : ℕ → Node) : ℕ → Node
  | 0 => []
  | n + 1 => wmul (wprod f n) (f n)

/-- The product `wprod f n` of the words `f 0, …, f (n - 1)` is reduced, for every `f` and `n`. No hypothesis on `f` is needed: `wprod` is built by successive `wmul`, and `wmul` of any word with any word is reduced (`reduced_wmul`). -/
theorem reduced_wprod (f : ℕ → Node) : ∀ n, Reduced (wprod f n)
  | 0 => trivial
  | n + 1 => reduced_wmul (reduced_wprod f n) (f n)

/-- **Small cancellation**: a product of words of length `B` in which consecutive words cancel
fewer than `c` letters, with `2c < B`, keeps the beginning of its first word and the end of its
last word, and its length is at least `n (B - 2c)`. -/
theorem wprod_sc (f : ℕ → Node) (B c : ℕ) (hBc : 2 * c < B) (hc : 0 < c) :
    ∀ n, 1 ≤ n → (∀ i < n, Reduced (f i) ∧ (f i).length = B) →
      (∀ i, i + 1 < n → wcpl (f i) (f (i + 1)).reverse < c) →
      (∃ j < c, ∃ R', wprod f n = (f (n - 1)).take (B - j) ++ R') ∧
      n * (B - 2 * c) ≤ (wprod f n).length ∧ (wprod f n).getLast? = (f 0).getLast?
  | 0, h, _, _ => absurd h (by omega)
  | 1, _, hf, _ => by
    have h0 := hf 0 (by omega)
    show (∃ j < c, ∃ R', wmul [] (f 0) = (f 0).take (B - j) ++ R') ∧
      1 * (B - 2 * c) ≤ (wmul [] (f 0)).length ∧ (wmul [] (f 0)).getLast? = (f 0).getLast?
    rw [wmul_nil_left h0.1]
    refine ⟨⟨0, hc, [], ?_⟩, ?_, rfl⟩
    · rw [Nat.sub_zero, ← h0.2, List.take_length, List.append_nil]
    · rw [h0.2]; omega
  | n + 2, _, hf, hj => by
    obtain ⟨⟨j, hjc, R', hR'⟩, hlen, hlast⟩ := wprod_sc f B c hBc hc (n + 1) (by omega)
      (fun i hi => hf i (by omega)) (fun i hi => hj i (by omega))
    have hfn := hf (n + 1) (by omega)
    have hfp := hf n (by omega)
    have hjn : wcpl (f n) (f (n + 1)).reverse < c := hj n (by omega)
    simp only [Nat.add_sub_cancel] at hR'
    have hj' : wcpl (wprod f (n + 1)) (f (n + 1)).reverse = wcpl (f n) (f (n + 1)).reverse := by
      rw [hR']
      exact wcpl_take_append R' (f n) _ (B - j) (by omega) (by rw [hfp.2]; omega)
    have hlen1 : B - j ≤ (wprod f (n + 1)).length := by
      rw [hR', List.length_append, List.length_take, hfp.2]
      omega
    show (∃ j < c, ∃ R', wmul (wprod f (n + 1)) (f (n + 1)) = (f (n + 1)).take (B - j) ++ R') ∧
      (n + 2) * (B - 2 * c) ≤ (wmul (wprod f (n + 1)) (f (n + 1))).length ∧
      (wmul (wprod f (n + 1)) (f (n + 1))).getLast? = (f 0).getLast?
    rw [wmul_eq (reduced_wprod f (n + 1)) hfn.1, hj', hfn.2]
    have hdne : (wprod f (n + 1)).drop (wcpl (f n) (f (n + 1)).reverse) ≠ [] := by
      intro h
      have := congrArg List.length h
      rw [List.length_drop] at this
      simp at this
      omega
    refine ⟨⟨_, hjn, _, rfl⟩, ?_, ?_⟩
    · rw [List.length_append, List.length_take, List.length_drop, hfn.2]
      have : (n + 2) * (B - 2 * c) = (n + 1) * (B - 2 * c) + (B - 2 * c) := by ring
      omega
    · rw [getLast?_append_ne hdne,
        getLast?_drop_lt (wprod f (n + 1)) (wcpl (f n) (f (n + 1)).reverse) (by omega), hlast]

/-! ### Counting words -/

/-- The reduced words of length at most `n`. -/
def wordsUpTo : ℕ → Finset Node
  | 0 => {[]}
  | n + 1 => wordsUpTo n ∪ (wordsUpTo n).biUnion (fun g => Finset.univ.image (mv g))

/-- Membership in `wordsUpTo n` implies the two defining properties: `g` is reduced and `g.length ≤ n`. The set is built from `[]` by one `mv` step at a time, and a move changes length by one (`length_mv`) and preserves reducedness (`reduced_mv`). -/
theorem wordsUpTo_spec : ∀ n (g : Node), g ∈ wordsUpTo n → Reduced g ∧ g.length ≤ n
  | 0, g, h => by
    simp only [wordsUpTo, Finset.mem_singleton] at h
    subst h
    exact ⟨trivial, le_rfl⟩
  | n + 1, g, h => by
    simp only [wordsUpTo, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_univ, true_and] at h
    rcases h with h | ⟨g', hg', c, rfl⟩
    · have := wordsUpTo_spec n g h
      exact ⟨this.1, by omega⟩
    · have := wordsUpTo_spec n g' hg'
      refine ⟨reduced_mv this.1 c, ?_⟩
      rcases length_mv g' c with h1 | h1 <;> omega

/-- The converse of `wordsUpTo_spec`: a reduced word `g` of length at most `n` lies in `wordsUpTo n`. Induction on `n`, stripping the first letter (which stays reduced, `reduced_tail`) and re-adding it by a `mv` step. -/
theorem mem_wordsUpTo : ∀ n (g : Node), Reduced g → g.length ≤ n → g ∈ wordsUpTo n
  | 0, g, _, hl => by
    have : g = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    simp [wordsUpTo]
  | n + 1, g, hg, hl => by
    simp only [wordsUpTo, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_univ, true_and]
    by_cases h : g.length ≤ n
    · exact Or.inl (mem_wordsUpTo n g hg h)
    · right
      obtain ⟨a, t, rfl⟩ : ∃ a t, g = a :: t := by
        cases g with
        | nil => simp at h
        | cons a t => exact ⟨a, t, rfl⟩
      refine ⟨t, mem_wordsUpTo n t (reduced_tail hg) (by simp at hl; omega), a, ?_⟩
      rw [mv_eq, ite_eq_right (reduced_cons.mp hg).2]

/-- `wordsUpTo n` has at most `4 ^ n` elements. Each successor step adds at most three neighbours (`mv g c` for `c : Fin 3`) per existing word, so the card grows by a factor of at most `4` (`(wordsUpTo n).card + 3 * (wordsUpTo n).card`). -/
theorem card_wordsUpTo : ∀ n, (wordsUpTo n).card ≤ 4 ^ n
  | 0 => by simp [wordsUpTo]
  | n + 1 => by
    have ih := card_wordsUpTo n
    have h1 : ((wordsUpTo n).biUnion (fun g => Finset.univ.image (mv g))).card ≤
        3 * (wordsUpTo n).card := by
      refine (Finset.card_biUnion_le).trans ?_
      have : ∀ g ∈ wordsUpTo n, (Finset.univ.image (mv g)).card ≤ 3 := by
        intro g _
        exact (Finset.card_image_le).trans (by simp)
      calc (∑ g ∈ wordsUpTo n, (Finset.univ.image (mv g)).card)
          ≤ ∑ _g ∈ wordsUpTo n, 3 := Finset.sum_le_sum this
        _ = 3 * (wordsUpTo n).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    show (wordsUpTo n ∪ _).card ≤ 4 ^ (n + 1)
    have := Finset.card_union_le (wordsUpTo n)
      ((wordsUpTo n).biUnion (fun g => Finset.univ.image (mv g)))
    rw [pow_succ]
    omega

/-- A colour different from the first letter of `g`, chosen by a bit. -/
def pickC (g : Node) (b : Bool) : Fin 3 :=
  match g with
  | [] => if b then 1 else 0
  | a :: _ => if b then a + 1 else a + 2

/-- The reduced word of length `n` coded by the bits `f 0, …, f (n - 1)`. -/
def buildW (f : ℕ → Bool) : ℕ → Node
  | 0 => []
  | n + 1 => pickC (buildW f n) (f n) :: buildW f n

/-- `pickC g b` is never the first letter of `g`: on `[]` it is `0` or `1`; on `a :: _` it is `a + 1` or `a + 2` (in `Fin 3`), both different from `a`. Hence consing it onto `g` keeps the word reduced. -/
theorem pickC_ne (g : Node) (b : Bool) : g.head? ≠ some (pickC g b) := by
  cases g with
  | nil => simp
  | cons a t =>
    have h : ∀ a : Fin 3, ∀ b : Bool, a ≠ (if b then a + 1 else a + 2) := by decide
    simp only [List.head?_cons, ne_eq, Option.some.injEq]
    exact h a b

/-- `pickC` is injective in its bit argument: `true` and `false` give different colours for every `g` (`0`/`1` on `[]`, `a + 1`/`a + 2` on `a :: _`), so `pickC g b = pickC g b'` forces `b = b'`. -/
theorem pickC_inj (g : Node) {b b' : Bool} (h : pickC g b = pickC g b') : b = b' := by
  cases g with
  | nil =>
    have key : ∀ b b' : Bool, ((if b then 1 else 0 : Fin 3) = if b' then 1 else 0) → b = b' := by
      decide
    exact key b b' h
  | cons a t =>
    have key : ∀ a : Fin 3, ∀ b b' : Bool,
        ((if b then a + 1 else a + 2) = if b' then a + 1 else a + 2) → b = b' := by
      decide
    exact key a b b' h

/-- `buildW f n`, the reduced word of length `n` coded by the bits `f 0, …, f (n - 1)`, is reduced. Each step conses `pickC (buildW f n) (f n)`, which differs from the head of the previous word by `pickC_ne`. -/
theorem reduced_buildW (f : ℕ → Bool) : ∀ n, Reduced (buildW f n)
  | 0 => trivial
  | n + 1 => reduced_cons.mpr ⟨reduced_buildW f n, pickC_ne _ _⟩

/-- `buildW f n` has length exactly `n`: it is built by consing one letter at each of the `n` steps. -/
theorem length_buildW (f : ℕ → Bool) : ∀ n, (buildW f n).length = n
  | 0 => rfl
  | n + 1 => by simp [buildW, length_buildW f n]

/-- `buildW` is injective in its coding: if `buildW f n = buildW f' n`, then `f i = f' i` for every `i < n`. Induction on `n`, peeling off the head letter coded by `f n`/`f' n` and recovering the bit from it by `pickC_inj`. -/
theorem buildW_inj (f f' : ℕ → Bool) : ∀ n, buildW f n = buildW f' n → ∀ i < n, f i = f' i
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | n + 1, h, i, hi => by
    simp only [buildW, List.cons.injEq] at h
    obtain ⟨h1, h2⟩ := h
    by_cases hin : i < n
    · exact buildW_inj f f' n h2 i hin
    · have hi' : i = n := by omega
      subst hi'
      rw [h2] at h1
      exact pickC_inj _ h1

/-- A finite set containing the translates by `P` of all reduced words of length `r` has at least
`2 ^ r` elements. -/
theorem two_pow_le_card {P : Node} (hP : Reduced P) (r : ℕ) (F : Finset Node)
    (hF : ∀ z : Node, Reduced z → z.length = r → wmul P z ∈ F) : 2 ^ r ≤ F.card := by
  classical
  let φ : (Fin r → Bool) → Node := fun g =>
    wmul P (buildW (fun i => if h : i < r then g ⟨i, h⟩ else false) r)
  have hinj : Function.Injective φ := by
    intro g g' h
    have h1 := wmul_inj hP (reduced_buildW _ r) (reduced_buildW _ r) h
    funext i
    have := buildW_inj _ _ r h1 i.1 i.2
    simpa using this
  have hsub : Finset.univ.image φ ⊆ F := by
    intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨g, rfl⟩ := hx
    exact hF _ (reduced_buildW _ r) (length_buildW _ r)
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin] at this
  exact this

/-! ## Helpers, §B. The robot in an environment

An **environment** is a set `E` of nodes, possibly infinite: the nodes of a proper tree.  The
degree, the view, the colour of a leaf, one step and the run of a robot are defined in any
environment (`degE`, `lookE`, `leafColE`, `stepE`, `runE`); on a proper tree they are those of
`ProperTree` and `Robot` (`step_eq_stepE`, `conf_eq_runE`).  A step depends only on the
environment within distance two (`stepE_congr`), and is invariant under left multiplication
(`stepE_trans`). -/

/-- The number of neighbours of `y` in `E`. -/
def degE (E : Node → Prop) [DecidablePred E] (y : Node) : ℕ :=
  (Finset.univ.filter (fun c : Fin 3 => E (mv y c))).card

/-- The view in `E`: no edge, a leaf, or a node of degree three. -/
def lookE (E : Node → Prop) [DecidablePred E] (y : Node) (c : Fin 3) : Fin 3 :=
  if E (mv y c) then (if degE E (mv y c) = 1 then 1 else 2) else 0

/-- The colour of the edge of a leaf in `E`. -/
def leafColE (E : Node → Prop) [DecidablePred E] (y : Node) : Fin 3 :=
  if E (mv y 0) then 0 else if E (mv y 1) then 1 else 2

/-- One step of the robot in `E`. -/
def stepE {S : Type} (R : Robot S) (E : Node → Prop) [DecidablePred E] (x : Node × S) :
    Option (Node × S) :=
  match R.act x.2 (lookE E x.1) with
  | none => none
  | some c =>
    let d := if degE E x.1 = 1 then leafColE E x.1 else c
    some (mv x.1 d, R.upd x.2 (lookE E x.1) d)

/-- The run of the robot in `E` from `x0`; a robot that has stopped stays. -/
def runE {S : Type} (R : Robot S) (E : Node → Prop) [DecidablePred E] (x0 : Node × S) :
    ℕ → Node × S
  | 0 => x0
  | n + 1 => (stepE R E (runE R E x0 n)).getD (runE R E x0 n)

/-- `ProperTree.isLeaf T g` holds exactly when `g` has degree `1` in the environment `(· ∈ T.nodes)`: `isLeaf` is defined as `decide (T.deg g = 1)`, and `degE (· ∈ T.nodes) g` is the same neighbour count as `T.deg g`. -/
theorem isLeaf_iff_degE (T : ProperTree) (g : Node) :
    T.isLeaf g = true ↔ degE (· ∈ T.nodes) g = 1 :=
  ⟨fun h => of_decide_eq_true h, fun h => decide_eq_true h⟩

/-- The view `ProperTree.look` in a tree coincides with the environment view `lookE` for the environment `(· ∈ T.nodes)`: along each colour `c`, both return `0` if `mv g c ∉ T.nodes`, `1` if the neighbour is a leaf (`isLeaf_iff_degE`), and `2` otherwise. -/
theorem look_eq_lookE (T : ProperTree) : T.look = lookE (· ∈ T.nodes) := by
  funext g c
  unfold ProperTree.look lookE
  by_cases h1 : mv g c ∈ T.nodes
  · rw [ite_eq_left h1, ite_eq_left h1]
    by_cases h2 : degE (· ∈ T.nodes) (mv g c) = 1
    · rw [ite_eq_left ((isLeaf_iff_degE T _).mpr h2), ite_eq_left h2]
    · rw [ite_eq_right (fun h => h2 ((isLeaf_iff_degE T _).mp h)), ite_eq_right h2]
  · rw [ite_eq_right h1, ite_eq_right h1]

/-- The tree step `Robot.step` on `T` is the environment step `stepE` for the environment
`(· ∈ T.nodes)`: both act on `lookE (· ∈ T.nodes) x.1` (by `look_eq_lookE`), and the leaf case
is the same, since `T.isLeaf x.1` holds exactly when `degE (· ∈ T.nodes) x.1 = 1` and the
leaf colour is then `leafColE (· ∈ T.nodes) x.1`. No hypotheses on `x` are needed. -/
theorem step_eq_stepE {S : Type} (R : Robot S) (T : ProperTree) (x : Node × S) :
    R.step T x = stepE R (· ∈ T.nodes) x := by
  have hl : T.look x.1 = lookE (· ∈ T.nodes) x.1 := by rw [look_eq_lookE]
  have hd : ∀ c, (if T.isLeaf x.1 then T.leafColour x.1 else c) =
      (if degE (· ∈ T.nodes) x.1 = 1 then leafColE (· ∈ T.nodes) x.1 else c) := by
    intro c
    by_cases h : degE (· ∈ T.nodes) x.1 = 1
    · rw [ite_eq_left ((isLeaf_iff_degE T _).mpr h), ite_eq_left h]
      rfl
    · rw [ite_eq_right (fun h' => h ((isLeaf_iff_degE T _).mp h')), ite_eq_right h]
  simp only [Robot.step, stepE, hl, hd]

/-- The configuration `R.conf T n` after `n` steps on `T` is the environment run `runE` from
the root `([], R.init)` in `(· ∈ T.nodes)`, for every `n`: induction on `n`, using
`step_eq_stepE` at each step, with `runE` keeping a stopped robot in place as `conf` does. -/
theorem conf_eq_runE {S : Type} (R : Robot S) (T : ProperTree) :
    ∀ n, R.conf T n = runE R (· ∈ T.nodes) ([], R.init) n
  | 0 => rfl
  | n + 1 => by
    show (R.step T (R.conf T n)).getD (R.conf T n) =
      (stepE R (· ∈ T.nodes) (runE R (· ∈ T.nodes) ([], R.init) n)).getD
        (runE R (· ∈ T.nodes) ([], R.init) n)
    rw [conf_eq_runE R T n, step_eq_stepE]

/-- A step moves to a neighbour. -/
theorem stepE_some {S : Type} {R : Robot S} {E : Node → Prop} [DecidablePred E] {x y : Node × S}
    (h : stepE R E x = some y) : ∃ d, y.1 = mv x.1 d := by
  unfold stepE at h
  cases hc : R.act x.2 (lookE E x.1) with
  | none => rw [hc] at h; simp at h
  | some c =>
    rw [hc] at h
    simp only [Option.some.injEq] at h
    exact ⟨_, (congrArg Prod.fst h).symm⟩

/-- The positions of a run from a reduced word are reduced. -/
theorem reduced_runE {S : Type} (R : Robot S) (E : Node → Prop) [DecidablePred E]
    {x0 : Node × S} (h0 : Reduced x0.1) : ∀ n, Reduced (runE R E x0 n).1
  | 0 => h0
  | n + 1 => by
    show Reduced ((stepE R E (runE R E x0 n)).getD (runE R E x0 n)).1
    cases h : stepE R E (runE R E x0 n) with
    | none => exact reduced_runE R E h0 n
    | some y =>
      obtain ⟨d, hd⟩ := stepE_some h
      show Reduced y.1
      rw [hd]
      exact reduced_mv (reduced_runE R E h0 n) d

/-! ### Locality -/

/-- Locality of degree: `degE` counts the colours `c` with `mv y c` in the environment, so
`degE E y = degE E' y` when `E` and `E'` agree on all three neighbours `mv y c` of `y`.
Agreement at distance two is not needed. -/
theorem degE_congr {E E' : Node → Prop} [DecidablePred E] [DecidablePred E'] {y : Node}
    (h : ∀ c, E (mv y c) ↔ E' (mv y c)) : degE E y = degE E' y := by
  unfold degE
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact h c

/-- Locality of the view: `lookE E y c` is `0` when `mv y c ∉ E`, `1` when it is a leaf
(degree `1` in `E`), and `2` otherwise. Hence `lookE E y = lookE E' y` when `E` and `E'` agree
on the neighbours `mv y c` (hypothesis `h1`) and on the neighbours of those neighbours
`mv (mv y c) c'` (hypothesis `h2`, which gives the degree agreement via `degE_congr`). -/
theorem lookE_congr {E E' : Node → Prop} [DecidablePred E] [DecidablePred E'] {y : Node}
    (h1 : ∀ c, E (mv y c) ↔ E' (mv y c)) (h2 : ∀ c c', E (mv (mv y c) c') ↔ E' (mv (mv y c) c')) :
    lookE E y = lookE E' y := by
  funext c
  unfold lookE
  rw [degE_congr (h2 c)]
  by_cases h : E (mv y c)
  · rw [ite_eq_left h, ite_eq_left ((h1 c).mp h)]
  · rw [ite_eq_right h, ite_eq_right (fun h' => h ((h1 c).mpr h'))]

/-- Locality of the leaf colour: `leafColE E y` is the first colour `c ∈ {0, 1}` with
`mv y c ∈ E`, and `2` if neither is. So it is unchanged when `E` and `E'` agree on the
neighbours `mv y c` of `y`; agreement at distance two is not needed. -/
theorem leafColE_congr {E E' : Node → Prop} [DecidablePred E] [DecidablePred E'] {y : Node}
    (h : ∀ c, E (mv y c) ↔ E' (mv y c)) : leafColE E y = leafColE E' y := by
  unfold leafColE
  by_cases h0 : E (mv y 0)
  · rw [ite_eq_left h0, ite_eq_left ((h 0).mp h0)]
  · rw [ite_eq_right h0, ite_eq_right (fun h' => h0 ((h 0).mpr h'))]
    by_cases h1 : E (mv y 1)
    · rw [ite_eq_left h1, ite_eq_left ((h 1).mp h1)]
    · rw [ite_eq_right h1, ite_eq_right (fun h' => h1 ((h 1).mpr h'))]

/-- **Locality**: a step depends only on the environment within distance two. -/
theorem stepE_congr {S : Type} (R : Robot S) {E E' : Node → Prop} [DecidablePred E]
    [DecidablePred E'] (y : Node) (s : S)
    (h1 : ∀ c, E (mv y c) ↔ E' (mv y c)) (h2 : ∀ c c', E (mv (mv y c) c') ↔ E' (mv (mv y c) c')) :
    stepE R E (y, s) = stepE R E' (y, s) := by
  simp only [stepE, lookE_congr h1 h2, degE_congr h1, leafColE_congr h1]

/-! ### Translation -/

/-- Translation of degree: in the left-translated environment `fun z => E (wmul u z)`, the
degree of `y` equals the degree of `wmul u y` in `E`. The hypotheses `hu : Reduced u` and
`hy : Reduced y` make `wmul` commute with moving along a colour (`wmul_mv`), so the
neighbour sets correspond. -/
theorem degE_trans (E : Node → Prop) [DecidablePred E] {u y : Node} (hu : Reduced u)
    (hy : Reduced y) : degE (fun z => E (wmul u z)) y = degE E (wmul u y) := by
  unfold degE
  congr 1
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [wmul_mv hu hy]

/-- Translation of the view: the view at `y` in the left-translated environment
`fun z => E (wmul u z)` is the view at `wmul u y` in `E`. Uses `degE_trans` for the leaf test
at each neighbour, with `hu : Reduced u` and `hy : Reduced y` as in `degE_trans`. -/
theorem lookE_trans (E : Node → Prop) [DecidablePred E] {u y : Node} (hu : Reduced u)
    (hy : Reduced y) : lookE (fun z => E (wmul u z)) y = lookE E (wmul u y) := by
  funext c
  unfold lookE
  rw [degE_trans E hu (reduced_mv hy c)]
  simp only [wmul_mv hu hy]

/-- Translation of the leaf colour: the first present neighbour colour at `y` in the
left-translated environment `fun z => E (wmul u z)` is the same as at `wmul u y` in `E`, since
`wmul` commutes with `mv` under the hypotheses `hu : Reduced u` and `hy : Reduced y`. -/
theorem leafColE_trans (E : Node → Prop) [DecidablePred E] {u y : Node} (hu : Reduced u)
    (hy : Reduced y) : leafColE (fun z => E (wmul u z)) y = leafColE E (wmul u y) := by
  unfold leafColE
  simp only [wmul_mv hu hy]

/-- **Translation**: left multiplication carries the steps of the robot. -/
theorem stepE_trans {S : Type} (R : Robot S) (E : Node → Prop) [DecidablePred E] {u y : Node}
    (hu : Reduced u) (hy : Reduced y) (s : S) :
    stepE R E (wmul u y, s) =
      (stepE R (fun z => E (wmul u z)) (y, s)).map (fun p => (wmul u p.1, p.2)) := by
  unfold stepE
  simp only
  rw [lookE_trans E hu hy, degE_trans E hu hy, leafColE_trans E hu hy]
  cases R.act s (lookE E (wmul u y)) with
  | none => rfl
  | some c => simp [wmul_mv hu hy]

/-- Runs in two environments that agree on the reduced words are equal. -/
theorem runE_congr {S : Type} (R : Robot S) {E E' : Node → Prop} [DecidablePred E]
    [DecidablePred E'] (h : ∀ z, Reduced z → (E z ↔ E' z)) {x0 : Node × S}
    (h0 : Reduced x0.1) : ∀ n, runE R E x0 n = runE R E' x0 n
  | 0 => rfl
  | n + 1 => by
    show (stepE R E (runE R E x0 n)).getD (runE R E x0 n) =
      (stepE R E' (runE R E' x0 n)).getD (runE R E' x0 n)
    rw [← runE_congr R h h0 n]
    have hr := reduced_runE R E h0 n
    generalize runE R E x0 n = p at hr ⊢
    obtain ⟨y, s⟩ := p
    rw [stepE_congr R y s (fun c => h _ (reduced_mv hr c))
      (fun c c' => h _ (reduced_mv (reduced_mv hr c) c'))]

/-- **Translation of runs**. -/
theorem runE_trans {S : Type} (R : Robot S) (E : Node → Prop) [DecidablePred E] {u : Node}
    (hu : Reduced u) {y0 : Node} (hy0 : Reduced y0) (s0 : S) :
    ∀ n, runE R E (wmul u y0, s0) n =
      (wmul u (runE R (fun z => E (wmul u z)) (y0, s0) n).1,
        (runE R (fun z => E (wmul u z)) (y0, s0) n).2)
  | 0 => rfl
  | n + 1 => by
    show (stepE R E (runE R E (wmul u y0, s0) n)).getD (runE R E (wmul u y0, s0) n) = _
    rw [runE_trans R E hu hy0 s0 n]
    have hr := reduced_runE R (fun z => E (wmul u z)) (x0 := (y0, s0)) hy0 n
    show _ = (wmul u ((stepE R (fun z => E (wmul u z)) _).getD _).1,
      ((stepE R (fun z => E (wmul u z)) _).getD _).2)
    generalize runE R (fun z => E (wmul u z)) (y0, s0) n = p at hr ⊢
    obtain ⟨y, s⟩ := p
    rw [stepE_trans R E hu hr s]
    cases stepE R (fun z => E (wmul u z)) (y, s) with
    | none => rfl
    | some q => rfl

/-! ### The standard view: a node whose three neighbours have degree three -/

/-- The view of a node whose neighbours all have degree three. -/
def stdV : Fin 3 → Fin 3 := fun _ => 2

/-- A node all of whose neighbours are present and of degree different from `1` has the
standard view `stdV` (every colour maps to `2`): for each `c`, `h c` gives `E (mv y c)` and
`degE E (mv y c) ≠ 1`, so `lookE E y c` takes the `2` branch. -/
theorem lookE_std {E : Node → Prop} [DecidablePred E] {y : Node}
    (h : ∀ c, E (mv y c) ∧ degE E (mv y c) ≠ 1) : lookE E y = stdV := by
  funext c
  unfold lookE stdV
  rw [ite_eq_left (h c).1, ite_eq_right (h c).2]

/-- If all three neighbours `mv y c` of `y` lie in `E`, then every colour survives the filter
defining `degE`, so `y` has degree `3` in `E`. -/
theorem degE_eq_three {E : Node → Prop} [DecidablePred E] {y : Node} (h : ∀ c, E (mv y c)) :
    degE E y = 3 := by
  unfold degE
  rw [Finset.filter_true_of_mem (fun c _ => h c)]
  simp

/-- **The step at a standard view** depends only on the state. -/
theorem stepE_std {S : Type} (R : Robot S) {E : Node → Prop} [DecidablePred E] {y : Node}
    (s : S) (h : lookE E y = stdV) :
    stepE R E (y, s) = (R.act s stdV).map (fun c => (mv y c, R.upd s stdV c)) := by
  have hE : ∀ c, E (mv y c) := by
    intro c
    have := congrFun h c
    unfold lookE stdV at this
    by_contra hc
    rw [ite_eq_right hc] at this
    exact absurd this (by decide)
  have hdeg : degE E y ≠ 1 := by rw [degE_eq_three hE]; decide
  unfold stepE
  simp only
  rw [h]
  cases R.act s stdV with
  | none => rfl
  | some c => simp [hdeg]

/-! ## Helpers, §C. Trees from environments; the ball

A proper tree is given in the coordinates in which the robot starts on `[]`; the constructions are
made in other coordinates (the centre of the ball, or of the first block, is `[]`, and the robot
starts on `ℓ`).  `conf_transfer` and `step_transfer` carry the run from one to the other. -/

/-- **Transfer of runs** between a proper tree and an environment whose translate it is. -/
theorem conf_transfer {S : Type} (R : Robot S) (T : ProperTree) (Ec : Node → Prop)
    [DecidablePred Ec] {ℓ : Node} (hℓ : Reduced ℓ)
    (hT : ∀ z, Reduced z → (z ∈ T.nodes ↔ Ec (wmul ℓ z))) (n : ℕ) :
    R.conf T n = (wrel ℓ (runE R Ec (ℓ, R.init) n).1, (runE R Ec (ℓ, R.init) n).2) := by
  rw [conf_eq_runE, runE_congr R (E := (· ∈ T.nodes)) (E' := fun z => Ec (wmul ℓ z)) hT
    (x0 := ([], R.init)) trivial n]
  have h := runE_trans R Ec hℓ (y0 := []) trivial R.init n
  rw [wmul_nil] at h
  rw [h, wrel_wmul hℓ (reduced_runE R (fun z => Ec (wmul ℓ z)) (x0 := ([], R.init)) trivial n)]

/-- **Transfer of the stop**. -/
theorem step_transfer {S : Type} (R : Robot S) (T : ProperTree) (Ec : Node → Prop)
    [DecidablePred Ec] {ℓ : Node} (hℓ : Reduced ℓ)
    (hT : ∀ z, Reduced z → (z ∈ T.nodes ↔ Ec (wmul ℓ z))) (n : ℕ) :
    R.step T (R.conf T n) = none ↔ stepE R Ec (runE R Ec (ℓ, R.init) n) = none := by
  have hpr : Reduced (runE R Ec (ℓ, R.init) n).1 := reduced_runE R Ec (x0 := (ℓ, R.init)) hℓ n
  rw [conf_transfer R T Ec hℓ hT n, step_eq_stepE]
  generalize runE R Ec (ℓ, R.init) n = p at hpr ⊢
  obtain ⟨y, s⟩ := p
  have hy' : Reduced (wrel ℓ y) := reduced_wrel hℓ y
  rw [stepE_congr R (E := (· ∈ T.nodes)) (E' := fun z => Ec (wmul ℓ z)) (wrel ℓ y) s
    (fun c => hT _ (reduced_mv hy' c)) (fun c c' => hT _ (reduced_mv (reduced_mv hy' c) c'))]
  have h2 := stepE_trans R Ec hℓ hy' s
  rw [wmul_wrel hℓ hpr] at h2
  rw [h2]
  cases stepE R (fun z => Ec (wmul ℓ z)) (wrel ℓ y, s) <;> simp

/-! ### Degrees -/

/-- If exactly one neighbour of `Y` is in `E` — namely `mv Y a`, by the hypothesis
`E (mv Y c) ↔ c = a` — then the filter defining `degE` is the singleton `{a}`, so `Y` has
degree `1` in `E` (it is a leaf). -/
theorem degE_single {E : Node → Prop} [DecidablePred E] {Y : Node} {a : Fin 3}
    (h : ∀ c, E (mv Y c) ↔ c = a) : degE E Y = 1 := by
  unfold degE
  rw [show Finset.univ.filter (fun c => E (mv Y c)) = {a} by ext c; simp [h c]]
  simp

/-- The ball of radius `H` around `[]`. -/
abbrev ballE (H : ℕ) (y : Node) : Prop := y.length ≤ H

/-- Strictly inside the ball of radius `H` around `[]`, every node has degree `3` in
`ballE H`: if `Y.length < H`, each neighbour `mv Y c` has length at most `Y.length + 1 ≤ H`,
hence lies in the ball, so `degE_eq_three` applies. -/
theorem degE_ball_lt {H : ℕ} {Y : Node} (h : Y.length < H) : degE (ballE H) Y = 3 :=
  degE_eq_three (fun c => by
    show (mv Y c).length ≤ H
    rcases length_mv Y c with h1 | h1 <;> omega)

/-- On the outer level of the ball, a reduced node `Y` of length `H` (with `1 ≤ H`) has exactly one neighbour in `ballE H`: the move back along its first colour, since every other neighbour has length `H + 1` and lies outside the ball. Hence `degE (ballE H) Y = 1`. -/
theorem degE_ball_eq {H : ℕ} {Y : Node} (hY : Reduced Y) (h : Y.length = H) (hH : 1 ≤ H) :
    degE (ballE H) Y = 1 := by
  obtain ⟨a, t, rfl⟩ : ∃ a t, Y = a :: t := by
    cases Y with
    | nil => simp at h; omega
    | cons a t => exact ⟨a, t, rfl⟩
  apply degE_single (a := a)
  intro c
  show (mv (a :: t) c).length ≤ H ↔ c = a
  by_cases hac : c = a
  · subst hac
    simp only [List.length_cons] at h
    simp [mv]
    omega
  · rw [show mv (a :: t) c = c :: a :: t by simp [mv, Ne.symm hac]]
    constructor
    · intro hc
      simp at hc h
      omega
    · intro hc
      exact absurd hc hac

/-- A node one step closer to `[]`: its translate is one step closer, or near `ℓ`. -/
theorem wmul_tail_length {ℓ : Node} (hℓ : Reduced ℓ) {a : Fin 3} {t : Node}
    (ht : Reduced (a :: t)) :
    (wmul ℓ t).length + 1 = (wmul ℓ (a :: t)).length ∨ (wmul ℓ t).length ≤ ℓ.length := by
  have ht' : Reduced t := reduced_tail ht
  have hne : t.head? ≠ some a := (reduced_cons.mp ht).2
  have hj : wcpl ℓ t.reverse ≤ t.length := by
    have := wcpl_le_right ℓ t.reverse
    simpa using this
  have hjl : wcpl ℓ t.reverse ≤ ℓ.length := wcpl_le_left ℓ t.reverse
  have heq := wmul_eq hℓ ht'
  by_cases hlt : wcpl ℓ t.reverse < t.length
  · left
    rw [wmul_cons, mv_eq]
    have hhead : (wmul ℓ t).head? = t.head? := by
      rw [heq]
      obtain ⟨n, hn⟩ : ∃ n, t.length - wcpl ℓ t.reverse = n + 1 :=
        ⟨t.length - wcpl ℓ t.reverse - 1, by omega⟩
      rw [hn]
      cases t with
      | nil => simp at hlt
      | cons b u => simp
    rw [hhead, ite_eq_right hne]
    simp
  · right
    have hj' : wcpl ℓ t.reverse = t.length := by omega
    rw [heq, hj', Nat.sub_self, List.take_zero, List.nil_append, List.length_drop]
    omega

/-! ### The ball as a proper tree -/

/-- The nodes of the ball of radius `H` around `ℓ⁻¹`, in the coordinates in which `ℓ` is `[]`. -/
def ballNodes (H : ℕ) (ℓ : Node) : Finset Node :=
  (wordsUpTo (2 * H)).filter (fun z => (wmul ℓ z).length ≤ H)

/-- Membership in `ballNodes H ℓ` is the ball condition in translated coordinates: for reduced `z`, with `ℓ` reduced of length `H`, `z ∈ ballNodes H ℓ` iff `wmul ℓ z` lies in `ballE H`, i.e. has length at most `H`. The forward direction is the defining filter; the reverse uses that `z` then has length at most `2 * H`. -/
theorem mem_ballNodes {H : ℕ} {ℓ : Node} (hℓ : Reduced ℓ) (hlen : ℓ.length = H) {z : Node}
    (hz : Reduced z) : z ∈ ballNodes H ℓ ↔ ballE H (wmul ℓ z) := by
  unfold ballNodes
  rw [Finset.mem_filter]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨mem_wordsUpTo _ z hz ?_, h⟩
    have h1 : wmul (winv ℓ) (wmul ℓ z) = z := wmul_cancel hℓ hz
    have h2 := length_wmul_le (winv ℓ) (wmul ℓ z)
    rw [h1, length_winv] at h2
    show z.length ≤ 2 * H
    have : (wmul ℓ z).length ≤ H := h
    omega

/-- **The ball** of radius `H ≥ 1` around `ℓ⁻¹` (with `ℓ` of length `H`), as a proper tree in
which `[]` (the image of `ℓ`) is a leaf. -/
def ballTree (H : ℕ) (hH : 1 ≤ H) (ℓ : Node) (hℓ : Reduced ℓ) (hlen : ℓ.length = H) :
    ProperTree where
  nodes := ballNodes H ℓ
  root_mem := by
    rw [mem_ballNodes hℓ hlen (z := []) trivial]
    show (wmul ℓ []).length ≤ H
    simp only [wmul_nil, hlen, le_refl]
  reduced := fun g hg => (wordsUpTo_spec _ g (Finset.mem_filter.mp hg).1).1
  tail_mem := by
    intro g hg
    have hgr : Reduced g := (wordsUpTo_spec _ g (Finset.mem_filter.mp hg).1).1
    rw [mem_ballNodes hℓ hlen hgr] at hg
    rw [mem_ballNodes hℓ hlen (reduced_tail hgr)]
    cases g with
    | nil => exact hg
    | cons a t =>
      show (wmul ℓ t).length ≤ H
      have : (wmul ℓ (a :: t)).length ≤ H := hg
      rcases wmul_tail_length hℓ hgr with h | h <;> omega
  degree_one_or_three := by
    intro g hg
    have hgr : Reduced g := (wordsUpTo_spec _ g (Finset.mem_filter.mp hg).1).1
    rw [mem_ballNodes hℓ hlen hgr] at hg
    have hdeg : (Finset.univ.filter (fun c : Fin 3 => mv g c ∈ ballNodes H ℓ)).card =
        degE (ballE H) (wmul ℓ g) := by
      rw [← degE_trans (ballE H) hℓ hgr]
      exact degE_congr (E := (· ∈ ballNodes H ℓ))
        (fun c => mem_ballNodes hℓ hlen (reduced_mv hgr c))
    rw [hdeg]
    have hY : (wmul ℓ g).length ≤ H := hg
    rcases Nat.lt_or_ge (wmul ℓ g).length H with h | h
    · right; exact degE_ball_lt h
    · left; exact degE_ball_eq (reduced_wmul hℓ g) (by omega) hH

/-- Membership in the node set of `ballTree H hH ℓ hℓ hlen` is the same ball condition as for `ballNodes`: for reduced `z`, `z ∈ (ballTree H hH ℓ hℓ hlen).nodes` iff `ballE H (wmul ℓ z)`. -/
theorem mem_ballTree {H : ℕ} {hH : 1 ≤ H} {ℓ : Node} {hℓ : Reduced ℓ} {hlen : ℓ.length = H}
    {z : Node} (hz : Reduced z) :
    z ∈ (ballTree H hH ℓ hℓ hlen).nodes ↔ ballE H (wmul ℓ z) :=
  mem_ballNodes hℓ hlen hz

/-- The root `[]` is a leaf of `ballTree H hH ℓ hℓ hlen` (for `1 ≤ H`, `ℓ` reduced of length `H`): in the translated coordinates its image `wmul ℓ [] = ℓ` lies on the outer level of the ball, so `degE (ballE H) ℓ = 1` by `degE_ball_eq`, and `isLeaf` is that degree test. -/
theorem ballTree_isLeaf {H : ℕ} (hH : 1 ≤ H) (ℓ : Node) (hℓ : Reduced ℓ) (hlen : ℓ.length = H) :
    (ballTree H hH ℓ hℓ hlen).isLeaf [] = true := by
  unfold ProperTree.isLeaf ProperTree.deg
  rw [decide_eq_true_eq]
  have h1 : (Finset.univ.filter (fun c : Fin 3 => mv [] c ∈ (ballTree H hH ℓ hℓ hlen).nodes)).card
      = degE (ballE H) (wmul ℓ []) := by
    rw [← degE_trans (ballE H) hℓ (y := []) trivial]
    exact degE_congr (E := (· ∈ (ballTree H hH ℓ hℓ hlen).nodes))
      (fun c => mem_ballTree (reduced_mv (g := []) trivial c))
  rw [h1, wmul_nil]
  exact degE_ball_eq hℓ hlen hH

/-- Upper bound on the size of the ball tree: filtering `wordsUpTo (2 * H)` can only remove nodes, so `(ballTree H hH ℓ hℓ hlen).nodes.card ≤ 4 ^ (2 * H)`, the count of reduced words of length at most `2 * H`. -/
theorem ballTree_card_le {H : ℕ} (hH : 1 ≤ H) (ℓ : Node) (hℓ : Reduced ℓ) (hlen : ℓ.length = H) :
    (ballTree H hH ℓ hℓ hlen).nodes.card ≤ 4 ^ (2 * H) :=
  (Finset.card_filter_le _ _).trans (card_wordsUpTo _)

/-- Lower bound on the size of the ball tree: the `2 ^ H` reduced words of length at most `H` (applied to `winv ℓ`) all land in `ballNodes H ℓ`, since cancelling `ℓ` against `winv ℓ` returns the word itself, of length at most `H`. Hence `2 ^ H ≤ (ballTree H hH ℓ hℓ hlen).nodes.card`. -/
theorem ballTree_card_ge {H : ℕ} (hH : 1 ≤ H) (ℓ : Node) (hℓ : Reduced ℓ) (hlen : ℓ.length = H) :
    2 ^ H ≤ (ballTree H hH ℓ hℓ hlen).nodes.card := by
  apply two_pow_le_card (reduced_winv hℓ) H
  intro z hz hzl
  rw [mem_ballTree (reduced_wmul (reduced_winv hℓ) z)]
  show (wmul ℓ (wmul (winv ℓ) z)).length ≤ H
  rw [wmul_cancel' hℓ hz]
  omega

/-! ## Helpers, §D. A halting run on the ball

The run of the robot in the ball of radius `H` around `[]` from the leaf `ℓ0` halts at a time `t0`
after visiting every node.  Its **long trips** — between two consecutive visits of the fringe
(`TouchX`: the two outer levels) in different branches — pass through the centre; at the first
visit of the centre the robot is periodic, with a period `p ≤ K`, and its displacement over one
period is a cyclically reduced word whose last move is the branch it comes from and whose first
move is the branch it goes to (`RunHyp.ins_data`). -/

/-- The colour the robot takes at a standard view. -/
def gC {S : Type} (R : Robot S) (s : S) : Fin 3 := (R.act s stdV).getD 0

/-- The state after a step at a standard view. -/
def gG {S : Type} (R : Robot S) (s : S) : S := R.upd s stdV (gC R s)

/-- What the analysis of a run uses: reduced positions, moves to neighbours, the steps at the
standard view before `t0`, and distinct configurations up to `t0`. -/
structure RunHyp {S : Type} (R : Robot S) (X : ℕ → Node × S) (H t0 : ℕ) : Prop where
  red : ∀ n, Reduced (X n).1
  step : ∀ n, (∃ d, (X (n + 1)).1 = mv (X n).1 d) ∨ X (n + 1) = X n
  int : ∀ n < t0, (X n).1.length + 2 ≤ H →
    lookE (ballE H) (X n).1 = stdV ∧ X (n + 1) = (mv (X n).1 (gC R (X n).2), gG R (X n).2)
  dist : ∀ a b, a < b → b ≤ t0 → X a ≠ X b

/-- The robot is on the fringe of the ball (the two outer levels) at time `n`. -/
def TouchX {S : Type} (X : ℕ → Node × S) (H n : ℕ) : Prop := H ≤ (X n).1.length + 1

/-- `a < θ < b` are consecutive visits of the fringe. -/
def AroundX {S : Type} (X : ℕ → Node × S) (H t0 θ a b : ℕ) : Prop :=
  a < θ ∧ θ < b ∧ b ≤ t0 ∧ TouchX X H a ∧ TouchX X H b ∧ ∀ k, a < k → k < b → ¬ TouchX X H k

/-- `θ` is the first visit of the centre in a long trip. -/
def InsX {S : Type} (X : ℕ → Node × S) (H t0 θ : ℕ) : Prop :=
  θ ≤ t0 ∧ (X θ).1 = [] ∧ ∃ a b, AroundX X H t0 θ a b ∧
    (X a).1.getLast? ≠ (X b).1.getLast? ∧ ∀ k, a < k → k < θ → (X k).1 ≠ []

/-- The fringe visits bracketing a given centre visit `θ` are unique: if `AroundX X H t0 θ a b` and `AroundX X H t0 θ a' b'` both hold, then `a = a'` and `b = b'`. A different earlier fringe visit would contradict the no-fringe-visit clause of the other pair, and likewise for the later one. -/
theorem around_unique {S : Type} {X : ℕ → Node × S} {H t0 θ a b a' b' : ℕ}
    (h1 : AroundX X H t0 θ a b) (h2 : AroundX X H t0 θ a' b') : a = a' ∧ b = b' := by
  obtain ⟨ha1, hb1, -, hta, htb, hno⟩ := h1
  obtain ⟨ha2, hb2, -, hta', htb', hno'⟩ := h2
  constructor
  · by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hno a' h (by omega) hta'
    · exact hno' a h (by omega) hta
  · by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hno' b (by omega) h htb
    · exact hno b' (by omega) h htb'

/-- Lipschitz bound for a run satisfying `RunHyp`: each step moves to a neighbour (changing word length by at most one) or stays put, so after `k` steps from time `n` the length of `(X (n + k)).1` differs from that of `(X n).1` by at most `k`, in both directions. -/
theorem RunHyp.lip {S : Type} {R : Robot S} {X : ℕ → Node × S} {H t0 : ℕ}
    (hX : RunHyp R X H t0) (n : ℕ) :
    ∀ k, (X (n + k)).1.length ≤ (X n).1.length + k ∧ (X n).1.length ≤ (X (n + k)).1.length + k
  | 0 => by simp
  | k + 1 => by
    have ih := hX.lip n k
    rw [← Nat.add_assoc]
    rcases hX.step (n + k) with ⟨d, hd⟩ | hd
    · rw [hd]
      rcases length_mv (X (n + k)).1 d with h | h <;> omega
    · rw [hd]
      omega

/-- As long as the run avoids `[]` for the first `k` steps after time `n`, the last colour of the current word is unchanged: a move away from `[]` (or staying put) preserves `getLast?`. Thus, under the hypothesis that `(X (n + i)).1 ≠ []` for all `i ≤ k`, `(X (n + k)).1.getLast? = (X n).1.getLast?`. -/
theorem RunHyp.getLast_const {S : Type} {R : Robot S} {X : ℕ → Node × S} {H t0 : ℕ}
    (hX : RunHyp R X H t0) (n : ℕ) :
    ∀ k, (∀ i ≤ k, (X (n + i)).1 ≠ []) → (X (n + k)).1.getLast? = (X n).1.getLast?
  | 0, _ => rfl
  | k + 1, h => by
    have ih := hX.getLast_const n k (fun i hi => h i (by omega))
    rw [← ih, ← Nat.add_assoc]
    rcases hX.step (n + k) with ⟨d, hd⟩ | hd
    · rw [hd]
      exact getLast?_mv (h k (by omega)) d (by rw [← hd]; exact h (k + 1) le_rfl)
    · rw [hd]

/-- Deep in the ball, the robot's state evolves only by the standard-view transition `gG R`: if `b ≤ t0` and every intermediate position `k` with `a < k < b` is at distance at least two from the boundary (`(X k).1.length + 2 ≤ H`), then for `i` with `a + 1 + i ≤ b`, the state at time `a + 1 + i` is `(gG R)^[i]` applied to the state at time `a + 1`. -/
theorem RunHyp.states {S : Type} {R : Robot S} {X : ℕ → Node × S} {H t0 : ℕ}
    (hX : RunHyp R X H t0) {a b : ℕ} (hb : b ≤ t0)
    (hdeep : ∀ k, a < k → k < b → (X k).1.length + 2 ≤ H) :
    ∀ i, a + 1 + i ≤ b → (X (a + 1 + i)).2 = (gG R)^[i] (X (a + 1)).2
  | 0, _ => rfl
  | i + 1, h => by
    have ih := hX.states hb hdeep i (by omega)
    have h1 := (hX.int (a + 1 + i) (by omega) (hdeep _ (by omega) (by omega))).2
    rw [show a + 1 + (i + 1) = a + 1 + i + 1 by omega, h1]
    show gG R (X (a + 1 + i)).2 = (gG R)^[i + 1] (X (a + 1)).2
    rw [ih, Function.iterate_succ_apply']

/-- Periodicity propagates forward from a repeated iterate: if `i < j` and `f^[i] s = f^[j] s`, then for every `m ≥ i`, `f^[m + (j - i)] s = f^[m] s`. The shift by `j - i` is a period for all iterates from index `i` onward. -/
theorem orbit_periodic_aux {S : Type} (f : S → S) (s : S) (i j : ℕ) (hij : i < j)
    (hf : f^[i] s = f^[j] s) : ∀ m, i ≤ m → f^[m + (j - i)] s = f^[m] s := by
  intro m hm
  rw [show m + (j - i) = (m - i) + j by omega, Function.iterate_add_apply, ← hf,
    ← Function.iterate_add_apply, show m - i + i = m by omega]

/-- **The orbit of a state is eventually periodic**, with preperiod plus period at most `K`. -/
theorem orbit_periodic {S : Type} [Fintype S] (f : S → S) (s : S) :
    ∃ i p, i + p ≤ Fintype.card S ∧ 1 ≤ p ∧ ∀ m, i ≤ m → f^[m + p] s = f^[m] s := by
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun j : Fin (Fintype.card S + 1) => f^[j.1] s) (by simp)
  have hxy' : x.1 ≠ y.1 := fun h => hxy (Fin.ext h)
  have hx := x.2
  have hy := y.2
  rcases Nat.lt_or_gt_of_ne hxy' with h | h
  · exact ⟨x.1, y.1 - x.1, by omega, by omega, orbit_periodic_aux f s x.1 y.1 h hf⟩
  · exact ⟨y.1, x.1 - y.1, by omega, by omega, orbit_periodic_aux f s y.1 x.1 h hf.symm⟩

/-- Powers commute with the generator. -/
theorem wpow_succ_left {ρ : Node} (hρ : Reduced ρ) : ∀ q, wpow ρ (q + 1) = wmul ρ (wpow ρ q)
  | 0 => by
    show wmul [] ρ = wmul ρ []
    rw [wmul_nil_left hρ, wmul_nil]
  | q + 1 => by
    show wmul (wpow ρ (q + 1)) ρ = wmul ρ (wmul (wpow ρ q) ρ)
    rw [wpow_succ_left hρ q, wmul_assoc hρ (reduced_wpow hρ q)]

/-- **The data of a long trip**: at its first visit of the centre the robot is periodic, with a
period `p ≤ K`, and its displacement `ρ` over one period is cyclically reduced, its last move is the
branch of the start of the trip and its first move the branch of its end. -/
theorem RunHyp.ins_data {S : Type} [Fintype S] {R : Robot S} {X : ℕ → Node × S} {H t0 : ℕ}
    (hX : RunHyp R X H t0) (hH : 2 * Fintype.card S + 4 ≤ H) {θ a b : ℕ}
    (har : AroundX X H t0 θ a b) (hθ : (X θ).1 = [])
    (hdiff : (X a).1.getLast? ≠ (X b).1.getLast?)
    (hfirst : ∀ k, a < k → k < θ → (X k).1 ≠ []) :
    ∃ p, 1 ≤ p ∧ p ≤ Fintype.card S ∧ θ + p < b ∧ (X (θ + p)).2 = (X θ).2 ∧
      (∀ t ≤ p, (X (θ + t)).1.length ≤ t) ∧
      (∀ t < p, lookE (ballE H) (X (θ + t)).1 = stdV) ∧
      CycRed (X (θ + p)).1 ∧ (X (θ + p)).1.head? = (X a).1.getLast? ∧
      (X (θ + p)).1.getLast? = (X b).1.getLast? := by
  obtain ⟨hθa, hθb, hbt, hta, htb, hno⟩ := har
  unfold TouchX at hta htb
  have hdeep : ∀ k, a < k → k < b → (X k).1.length + 2 ≤ H := by
    intro k h1 h2
    have := hno k h1 h2
    unfold TouchX at this
    omega
  have hint : ∀ k, a < k → k < b →
      lookE (ballE H) (X k).1 = stdV ∧ X (k + 1) = (mv (X k).1 (gC R (X k).2), gG R (X k).2) :=
    fun k h1 h2 => hX.int k (by omega) (hdeep k h1 h2)
  have hθa' : a + (H - 1) ≤ θ := by
    have := (hX.lip a (θ - a)).2
    rw [show a + (θ - a) = θ by omega, hθ] at this
    simp only [List.length_nil] at this
    omega
  have hθb' : θ + (H - 1) ≤ b := by
    have := (hX.lip θ (b - θ)).1
    rw [show θ + (b - θ) = b by omega, hθ] at this
    simp only [List.length_nil] at this
    omega
  obtain ⟨i, p, hip, hp1, hper⟩ := orbit_periodic (gG R) (X (a + 1)).2
  have hst : ∀ n, a + 1 + i ≤ n → n + p ≤ b → (X (n + p)).2 = (X n).2 := by
    intro n h1 h2
    have e1 := hX.states hbt hdeep (n + p - (a + 1)) (by omega)
    have e2 := hX.states hbt hdeep (n - (a + 1)) (by omega)
    rw [show a + 1 + (n + p - (a + 1)) = n + p by omega] at e1
    rw [show a + 1 + (n - (a + 1)) = n by omega] at e2
    rw [e1, e2, show n + p - (a + 1) = (n - (a + 1)) + p by omega]
    exact hper _ (by omega)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (X (θ + p)).1 := ⟨_, rfl⟩
  have hρr : Reduced ρ := by rw [hρ]; exact hX.red _
  have htr_step : ∀ n, a < n → n + p + 1 ≤ b → a + 1 + i ≤ n →
      ((X (n + p)).1 = wmul ρ (X n).1 ↔ (X (n + 1 + p)).1 = wmul ρ (X (n + 1)).1) := by
    intro n h1 h2 h3
    have hs := hst n h3 (by omega)
    have e1 := (hint n h1 (by omega)).2
    have e2 := (hint (n + p) (by omega) (by omega)).2
    rw [show n + 1 + p = n + p + 1 by omega, e1, e2]
    simp only
    rw [hs, wmul_mv hρr (hX.red n)]
    constructor
    · intro h
      rw [h]
    · intro h
      exact mv_inj (hX.red _) (reduced_wmul hρr _) _ h
  have hfwd : ∀ m, θ + m + p ≤ b → (X (θ + m + p)).1 = wmul ρ (X (θ + m)).1 := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [Nat.add_zero]
      rw [hθ, wmul_nil, hρ]
    | succ m ih =>
      intro h
      have := (htr_step (θ + m) (by omega) (by omega) (by omega)).mp (ih (by omega))
      rwa [show θ + m + 1 + p = θ + (m + 1) + p by omega,
        show θ + m + 1 = θ + (m + 1) by omega] at this
  have hbwd : ∀ m, m ≤ p → (X (θ - m + p)).1 = wmul ρ (X (θ - m)).1 := by
    intro m
    induction m with
    | zero =>
      intro _
      have := hfwd 0 (by omega)
      simpa using this
    | succ m ih =>
      intro h
      have := (htr_step (θ - (m + 1)) (by omega) (by omega) (by omega)).mpr
      rw [show θ - (m + 1) + 1 = θ - m by omega] at this
      exact this (ih (by omega))
  have hiter : ∀ q t, θ + q * p + t ≤ b →
      (X (θ + q * p + t)).1 = wmul (wpow ρ q) (X (θ + t)).1 := by
    intro q
    induction q with
    | zero =>
      intro t _
      simp only [Nat.zero_mul, Nat.add_zero]
      exact (wmul_nil_left (hX.red _)).symm
    | succ q ih =>
      intro t h
      rw [Nat.succ_mul] at h
      have h1 := hfwd (q * p + t) (by omega)
      rw [show θ + (q * p + t) + p = θ + (q + 1) * p + t by rw [Nat.succ_mul]; omega,
        show θ + (q * p + t) = θ + q * p + t by omega, ih t (by omega)] at h1
      rw [h1, ← wmul_assoc hρr (reduced_wpow hρr q), wpow_succ_left hρr]
  have hst2 : (X (θ + 2 * p)).2 = (X θ).2 := by
    rw [show θ + 2 * p = (θ + p) + p by ring, hst (θ + p) (by omega) (by omega),
      hst θ (by omega) (by omega)]
  have hθp : (X (θ - p)).1 = winv ρ := by
    have h1 := hbwd p le_rfl
    rw [show θ - p + p = θ by omega, hθ] at h1
    exact winv_unique hρr (hX.red _) h1.symm
  have hne_src : (X (θ - p)).1 ≠ [] := hfirst (θ - p) (by omega) (by omega)
  have hρne : ρ ≠ [] := by
    intro h
    rw [h] at hθp
    exact hne_src hθp
  have hhead : ρ.head? = (X a).1.getLast? := by
    have h1 := hX.getLast_const a (θ - p - a) (by
      intro j hj
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · subst h0
        rw [Nat.add_zero]
        intro h
        rw [h] at hta
        simp at hta
        omega
      · exact hfirst (a + j) (by omega) (by omega))
    rw [show a + (θ - p - a) = θ - p by omega, hθp] at h1
    rw [← h1]
    unfold winv
    rw [List.getLast?_reverse]
  have hpt : ∀ t, (X (θ + t)).1.length ≤ t := by
    intro t
    have := (hX.lip θ t).1
    rw [hθ] at this
    simpa using this
  have hdecomp : ∃ q t, b = θ + (q + 1) * p + t ∧ t < p := by
    have hdm := Nat.div_add_mod (b - θ) p
    rw [Nat.mul_comm] at hdm
    have hq : 1 ≤ (b - θ) / p := by
      rw [Nat.one_le_div_iff (by omega)]
      omega
    refine ⟨(b - θ) / p - 1, (b - θ) % p, ?_, Nat.mod_lt _ (by omega)⟩
    rw [show (b - θ) / p - 1 + 1 = (b - θ) / p by omega]
    omega
  have hcyc_ne : ρ.head? ≠ ρ.getLast? := by
    intro hhl
    rcases wpow_dichotomy hρr hρne hhl with h2 | hall
    · apply hX.dist θ (θ + 2 * p) (by omega) (by omega)
      have hpos : (X (θ + 2 * p)).1 = (X θ).1 := by
        have := hiter 2 0 (by omega)
        rw [Nat.add_zero, Nat.add_zero, h2, hθ, wmul_nil_left (h := []) trivial] at this
        rw [this, hθ]
      exact Prod.ext hpos.symm hst2.symm
    · obtain ⟨q, t, hqt, ht⟩ := hdecomp
      have hb' := hiter (q + 1) t (by omega)
      rw [← hqt] at hb'
      by_cases hlong : (X (θ + t)).1.length < (wpow ρ (q + 1)).length
      · have := getLast?_wmul_short (reduced_wpow hρr _) _ hlong
        rw [← hb', hall q, ← hhl, hhead] at this
        exact hdiff this.symm
      · push Not at hlong
        have h3 := length_wmul_le (wpow ρ (q + 1)) (X (θ + t)).1
        rw [← hb'] at h3
        have := hpt t
        omega
  have hlen2 : 2 ≤ ρ.length := by
    by_contra hcon
    have hle : ρ.length ≤ 1 := by omega
    apply hcyc_ne
    rcases ρ with _ | ⟨x, _ | ⟨y, tl⟩⟩
    · exact absurd rfl hρne
    · rfl
    · simp at hle
  have hcyc : CycRed ρ := ⟨hlen2, hcyc_ne⟩
  have hlast : ρ.getLast? = (X b).1.getLast? := by
    obtain ⟨q, t, hqt, ht⟩ := hdecomp
    have hb' := hiter (q + 1) t (by omega)
    rw [← hqt] at hb'
    by_cases hlong : (X (θ + t)).1.length < (wpow ρ (q + 1)).length
    · rw [hb', getLast?_wmul_short (reduced_wpow hρr _) _ hlong, getLast?_wpow_cyc hρr hcyc q]
    · exfalso
      push Not at hlong
      have h3 := length_wmul_le (wpow ρ (q + 1)) (X (θ + t)).1
      rw [← hb'] at h3
      have := hpt t
      omega
  refine ⟨p, hp1, by omega, by omega, hst θ (by omega) (by omega), fun t _ => hpt t,
    fun t ht => (hint (θ + t) (by omega) (by omega)).1, ?_, ?_, ?_⟩
  · rw [← hρ]; exact hcyc
  · rw [← hρ]; exact hhead
  · rw [← hρ]; exact hlast

/-- A sequence of branches that changes only at the times `P`. -/
def brSeq (b0 : Option (Fin 3)) (P : ℕ → Prop) [DecidablePred P] (g : ℕ → Option (Fin 3)) :
    ℕ → Option (Fin 3)
  | 0 => b0
  | n + 1 => if P (n + 1) then g (n + 1) else brSeq b0 P g n

/-- `brSeq` is unchanged over an interval with no update: if `P k` fails for every `k` with `m < k ≤ m + d`, then `brSeq b0 P g (m + d) = brSeq b0 P g m`, since each step in the interval takes the `else` branch and keeps the previous value. -/
theorem brSeq_const (b0 : Option (Fin 3)) (P : ℕ → Prop) [DecidablePred P]
    (g : ℕ → Option (Fin 3)) (m : ℕ) :
    ∀ d, (∀ k, m < k → k ≤ m + d → ¬ P k) → brSeq b0 P g (m + d) = brSeq b0 P g m
  | 0, _ => rfl
  | d + 1, h => by
    show (if P (m + d + 1) then g (m + d + 1) else brSeq b0 P g (m + d)) = _
    rw [ite_eq_right (h (m + d + 1) (by omega) (by omega))]
    exact brSeq_const b0 P g m d (fun k h1 h2 => h k h1 (by omega))

/-- If `P n` holds at a positive time `n`, then `brSeq b0 P g n = g n`: the successor step at `n` takes the update branch and uses the value supplied by `g`. The hypothesis `hn : 1 ≤ n` excludes the base case `n = 0`, where `brSeq` is `b0` by definition. -/
theorem brSeq_ins (b0 : Option (Fin 3)) (P : ℕ → Prop) [DecidablePred P]
    (g : ℕ → Option (Fin 3)) {n : ℕ} (hn : 1 ≤ n) (h : P n) : brSeq b0 P g n = g n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  show (if P (k + 1) then g (k + 1) else brSeq b0 P g k) = g (k + 1)
  rw [ite_eq_left h]

/-- If `P (n + 1)` fails, then `brSeq b0 P g (n + 1) = brSeq b0 P g n`: the successor step takes the `else` branch and keeps the previous value, so no update from `g` is used at this step. -/
theorem brSeq_not (b0 : Option (Fin 3)) (P : ℕ → Prop) [DecidablePred P]
    (g : ℕ → Option (Fin 3)) (n : ℕ) (h : ¬ P (n + 1)) :
    brSeq b0 P g (n + 1) = brSeq b0 P g n := by
  show (if P (n + 1) then g (n + 1) else brSeq b0 P g n) = _
  rw [ite_eq_right h]

/-- **What the analysis of a halting run on the ball gives** (used to build the second tree): the
halting time, the long trips (`Ins`, the first visit of the centre in each), their periods, and
the branch of the current block (`brS`, the branch of the last fringe visit, updated at each long
trip). -/
structure BallRun {S : Type} (R : Robot S) (X : ℕ → Node × S) (H K : ℕ) (ℓ0 : Node) where
  t0 : ℕ
  Ins : ℕ → Prop
  per : ℕ → ℕ
  brS : ℕ → Option (Fin 3)
  hX0 : X 0 = (ℓ0, R.init)
  hred : ∀ n, Reduced (X n).1
  hstop : stepE R (ballE H) (X t0) = none
  hmove : ∀ n < t0, stepE R (ballE H) (X n) = some (X (n + 1))
  hbr0 : brS 0 = ℓ0.getLast?
  hbrI : ∀ n, Ins (n + 1) → brS (n + 1) = (X (n + 1 + per (n + 1))).1.getLast?
  hbrN : ∀ n, ¬ Ins (n + 1) → brS (n + 1) = brS n
  hpos : ∀ θ, Ins θ → (X θ).1 = [] ∧ 1 ≤ θ
  hper : ∀ θ, Ins θ → 1 ≤ per θ ∧ per θ ≤ K ∧ θ + per θ ≤ t0
  hst : ∀ θ, Ins θ → (X (θ + per θ)).2 = (X θ).2
  hstd : ∀ θ, Ins θ → ∀ t < per θ, lookE (ballE H) (X (θ + t)).1 = stdV
  hnear : ∀ θ, Ins θ → ∀ t ≤ per θ, (X (θ + t)).1.length ≤ t
  hcyc : ∀ θ, Ins θ → CycRed (X (θ + per θ)).1
  hhead : ∀ θ, Ins θ → (X (θ + per θ)).1.head? = brS (θ - 1)
  hregion : ∀ n ≤ t0, (X n).1.length + 2 ≤ H ∨ (X n).1.getLast? = brS n
  hcard : ∀ F : Finset ℕ, (∀ θ ∈ F, Ins θ) → F.card ≤ K
  hex : ∃ θ, Ins θ

/-- **The analysis of a halting run on the ball.** -/
theorem ballRun_exists {S : Type} [Fintype S] (R : Robot S) (X : ℕ → Node × S) (H t0 : ℕ)
    (ℓ0 : Node) (hX : RunHyp R X H t0) (hX0 : X 0 = (ℓ0, R.init))
    (hstop : stepE R (ballE H) (X t0) = none)
    (hmove : ∀ n < t0, stepE R (ballE H) (X n) = some (X (n + 1)))
    (hvis : ∀ Y, Reduced Y → Y.length ≤ H → ∃ u ≤ t0, (X u).1 = Y)
    (hH : 2 * Fintype.card S + 4 ≤ H) (hlen : ℓ0.length = H)
    (Y1 : Node) (hY1 : Reduced Y1) (hY1l : Y1.length = H) (hY1b : Y1.getLast? ≠ ℓ0.getLast?) :
    Nonempty (BallRun R X H (Fintype.card S) ℓ0) := by
  classical
  let Spec : ℕ → ℕ → Prop := fun θ p => 1 ≤ p ∧ p ≤ Fintype.card S ∧ θ + p ≤ t0 ∧
    (X (θ + p)).2 = (X θ).2 ∧ (∀ t ≤ p, (X (θ + t)).1.length ≤ t) ∧
    (∀ t < p, lookE (ballE H) (X (θ + t)).1 = stdV) ∧ CycRed (X (θ + p)).1 ∧
    ∀ a b, AroundX X H t0 θ a b → (X (θ + p)).1.head? = (X a).1.getLast? ∧
      (X (θ + p)).1.getLast? = (X b).1.getLast?
  have hdata : ∀ θ, InsX X H t0 θ → ∃ p, Spec θ p := by
    rintro θ ⟨_, hθ, a, b, har, hdiff, hfirst⟩
    obtain ⟨p, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hX.ins_data hH har hθ hdiff hfirst
    have hbt : b ≤ t0 := by obtain ⟨-, -, hbt, -⟩ := har; exact hbt
    refine ⟨p, h1, h2, by omega, h4, h5, h6, h7, ?_⟩
    intro a' b' har'
    obtain ⟨rfl, rfl⟩ := around_unique har har'
    exact ⟨h8, h9⟩
  let per : ℕ → ℕ := fun θ => if h : InsX X H t0 θ then Classical.choose (hdata θ h) else 0
  have hperS : ∀ θ (h : InsX X H t0 θ), Spec θ (per θ) := by
    intro θ h
    show Spec θ (if h : InsX X H t0 θ then Classical.choose (hdata θ h) else 0)
    rw [dite_eq_left h]
    exact Classical.choose_spec (hdata θ h)
  let g : ℕ → Option (Fin 3) := fun n => (X (n + per n)).1.getLast?
  let brS : ℕ → Option (Fin 3) := brSeq ℓ0.getLast? (InsX X H t0) g
  have htouch0 : TouchX X H 0 := by
    unfold TouchX
    rw [hX0, hlen]
    omega
  have hne_touch : ∀ k, TouchX X H k → (X k).1 ≠ [] := by
    intro k hk h
    unfold TouchX at hk
    rw [h] at hk
    simp at hk
    omega
  have hreg_touch : ∀ n, n ≤ t0 → TouchX X H n → (X n).1.getLast? = brS n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hn htn
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        rw [hX0]
        rfl
      · have htm : TouchX X H (Nat.findGreatest (fun k => TouchX X H k) (n - 1)) :=
          Nat.findGreatest_spec (P := fun k => TouchX X H k) (Nat.zero_le _) htouch0
        have hmle : Nat.findGreatest (fun k => TouchX X H k) (n - 1) ≤ n - 1 :=
          Nat.findGreatest_le _
        generalize hm : Nat.findGreatest (fun k => TouchX X H k) (n - 1) = m at htm hmle
        have hno : ∀ k, m < k → k < n → ¬ TouchX X H k := by
          intro k h1 h2
          rw [← hm] at h1
          exact Nat.findGreatest_is_greatest h1 (by omega)
        have ihm := ih m (by omega) (by omega) htm
        have hbrmn : (∀ k, m < k → k ≤ n → ¬ InsX X H t0 k) → brS n = brS m := by
          intro hk
          have := brSeq_const ℓ0.getLast? (InsX X H t0) g m (n - m)
            (fun k h1 h2 => hk k h1 (by omega))
          rwa [show m + (n - m) = n by omega] at this
        by_cases hz : ∃ k, m < k ∧ k < n ∧ (X k).1 = []
        · have hθ := Nat.find_spec hz
          have hmin := fun k (hk : k < Nat.find hz) => Nat.find_min hz hk
          generalize hθdef : Nat.find hz = θ at hθ hmin
          obtain ⟨hmθ, hθn, hθ0⟩ := hθ
          have har : AroundX X H t0 θ m n := ⟨hmθ, hθn, hn, htm, htn, hno⟩
          have hfirst : ∀ k, m < k → k < θ → (X k).1 ≠ [] := by
            intro k h1 h2 h3
            exact hmin k h2 ⟨h1, by omega, h3⟩
          by_cases hd : (X m).1.getLast? = (X n).1.getLast?
          · rw [← hd, ihm]
            symm
            apply hbrmn
            rintro k h1 h2 ⟨_, hk0, a', b', har', hdiff', -⟩
            have hkn : k < n := by
              rcases Nat.lt_or_ge k n with h | h
              · exact h
              · exact absurd (by rw [show k = n by omega] at hk0; exact hk0) (hne_touch n htn)
            have har2 : AroundX X H t0 k m n := ⟨h1, hkn, hn, htm, htn, hno⟩
            obtain ⟨rfl, rfl⟩ := around_unique har' har2
            exact hdiff' hd
          · have hins : InsX X H t0 θ := ⟨by omega, hθ0, m, n, har, hd, hfirst⟩
            have hbrθn : brS n = brS θ := by
              have := brSeq_const ℓ0.getLast? (InsX X H t0) g θ (n - θ) (by
                rintro k h1 h2 ⟨_, hk0, a', b', har', -, hfirst'⟩
                have hkn : k < n := by
                  rcases Nat.lt_or_ge k n with h | h
                  · exact h
                  · exact absurd (by rw [show k = n by omega] at hk0; exact hk0)
                      (hne_touch n htn)
                have har2 : AroundX X H t0 k m n := ⟨by omega, hkn, hn, htm, htn, hno⟩
                obtain ⟨rfl, rfl⟩ := around_unique har' har2
                exact hfirst' θ hmθ h1 hθ0)
              rwa [show θ + (n - θ) = n by omega] at this
            rw [hbrθn]
            show _ = brSeq ℓ0.getLast? (InsX X H t0) g θ
            rw [brSeq_ins ℓ0.getLast? (InsX X H t0) g (by omega) hins]
            exact (((hperS θ hins).2.2.2.2.2.2.2 m n har).2).symm
        · push Not at hz
          have hconst := hX.getLast_const m (n - m) (by
            intro i hi
            rcases Nat.eq_zero_or_pos i with h0 | h0
            · subst h0
              exact hne_touch m htm
            · rcases Nat.lt_or_ge (m + i) n with h1 | h1
              · exact hz (m + i) (by omega) h1
              · rw [show m + i = n by omega]
                exact hne_touch n htn)
          rw [show m + (n - m) = n by omega] at hconst
          rw [hconst, ihm]
          symm
          apply hbrmn
          rintro k h1 h2 ⟨_, hk0, -⟩
          rcases Nat.lt_or_ge k n with h | h
          · exact hz k h1 h hk0
          · exact hne_touch n htn (by rw [show n = k by omega]; exact hk0)
  refine ⟨{
    t0 := t0
    Ins := InsX X H t0
    per := per
    brS := brS
    hX0 := hX0
    hred := hX.red
    hstop := hstop
    hmove := hmove
    hbr0 := rfl
    hbrI := fun n h => brSeq_ins ℓ0.getLast? (InsX X H t0) g (by omega) h
    hbrN := fun n h => brSeq_not ℓ0.getLast? (InsX X H t0) g n h
    hpos := ?_
    hper := fun θ h => ⟨(hperS θ h).1, (hperS θ h).2.1, (hperS θ h).2.2.1⟩
    hst := fun θ h => (hperS θ h).2.2.2.1
    hstd := fun θ h => (hperS θ h).2.2.2.2.2.1
    hnear := fun θ h => (hperS θ h).2.2.2.2.1
    hcyc := fun θ h => (hperS θ h).2.2.2.2.2.2.1
    hhead := ?_
    hregion := ?_
    hcard := ?_
    hex := ?_ }⟩
  · rintro θ ⟨_, hθ0, a, b, har, -, -⟩
    obtain ⟨haθ, -⟩ := har
    exact ⟨hθ0, by omega⟩
  · intro θ hins
    have hins' := hins
    obtain ⟨_, hθ0, a, b, har, hdiff, hfirst⟩ := hins'
    have har' := har
    obtain ⟨haθ, hθb, hbt, hta, htb, -⟩ := har'
    rw [((hperS θ hins).2.2.2.2.2.2.2 a b har).1, hreg_touch a (by omega) hta]
    have := brSeq_const ℓ0.getLast? (InsX X H t0) g a (θ - 1 - a) (by
      rintro k h1 h2 ⟨_, hk0, -⟩
      exact hfirst k h1 (by omega) hk0)
    rw [show a + (θ - 1 - a) = θ - 1 by omega] at this
    exact this.symm
  · intro n hn
    by_cases ht : TouchX X H n
    · exact Or.inr (hreg_touch n hn ht)
    · left
      unfold TouchX at ht
      omega
  · intro F hF
    have hle : F.card ≤ (Finset.univ : Finset S).card := by
      refine Finset.card_le_card_of_injOn (fun θ => (X θ).2) (by intro x _; exact Finset.mem_univ _) ?_
      intro θ hθ θ' hθ' heq
      by_contra hne
      have hi := hF θ hθ
      have hi' := hF θ' hθ'
      obtain ⟨hθt, hθ0, -⟩ := hi
      obtain ⟨hθt', hθ0', -⟩ := hi'
      have hX' : X θ = X θ' := Prod.ext (by rw [hθ0, hθ0']) heq
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact hX.dist θ θ' h hθt' hX'
      · exact hX.dist θ' θ h hθt hX'.symm
    simpa using hle
  · obtain ⟨u, hu, hXu⟩ := hvis Y1 hY1 (by omega)
    by_contra hno
    push Not at hno
    have htu : TouchX X H u := by
      unfold TouchX
      rw [hXu, hY1l]
      omega
    have h1 := hreg_touch u hu htu
    have h2 := brSeq_const ℓ0.getLast? (InsX X H t0) g 0 u (fun k _ _ => hno k)
    rw [Nat.zero_add] at h2
    rw [hXu] at h1
    exact hY1b (h1.trans h2)

/-! ## Helpers, §E. Blocks and paths of blocks

The second tree is made of copies of parts of the ball (the **sites**) joined by long straight
corridors (the **blocks**: powers of length `B` of the displacements of the long trips).  Two
blocks that agree on `K²` letters are equal (Fine–Wilf, `DW_fw`); so two sites are joined by a path
of blocks that cancel little (`PJ`), and distinct sites are far apart (`lprod_sc`). -/

/-- `wprod f n` depends only on the first `n` values of `f`: if `f i = g i` for every `i < n`, then `wprod f n = wprod g n`. Values of `f` and `g` at indices `n` or beyond are irrelevant. -/
theorem wprod_congr {f g : ℕ → Node} : ∀ n, (∀ i < n, f i = g i) → wprod f n = wprod g n
  | 0, _ => rfl
  | n + 1, h => by
    show wmul (wprod f n) (f n) = wmul (wprod g n) (g n)
    rw [wprod_congr n (fun i hi => h i (by omega)), h n (by omega)]

/-- The product of a list of words. -/
def lprod (L : List Node) : Node := wprod (fun i => L.getD i []) L.length

/-- The product `lprod L` of any list `L` of nodes is reduced, with no hypothesis on the entries of `L`: `lprod` is `wprod` over the entries of `L`, and such a `wprod` is reduced. -/
theorem reduced_lprod (L : List Node) : Reduced (lprod L) := reduced_wprod _ _

/-- Appending a single node `G` to `L` multiplies the product on the right by `G`: `lprod (L ++ [G]) = wmul (lprod L) G`. No hypothesis on `L` or `G` is needed. -/
theorem lprod_append_single (L : List Node) (G : Node) :
    lprod (L ++ [G]) = wmul (lprod L) G := by
  unfold lprod
  rw [List.length_append, List.length_singleton]
  show wmul (wprod (fun i => (L ++ [G]).getD i []) L.length) ((L ++ [G]).getD L.length []) = _
  rw [wprod_congr (g := fun i => L.getD i []) L.length (fun i hi => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi])]
  simp [List.getD_eq_getElem?_getD]

/-- The product over a concatenated list is the `wmul`-product of the products over the two parts: `lprod (L ++ M) = wmul (lprod L) (lprod M)`. No hypothesis on `L` or `M` is needed. -/
theorem lprod_append (L : List Node) : ∀ M : List Node, lprod (L ++ M) = wmul (lprod L) (lprod M) := by
  intro M
  induction M using List.reverseRecOn with
  | nil => rw [List.append_nil]; rfl
  | append_singleton M G ih =>
    rw [← List.append_assoc, lprod_append_single, lprod_append_single, ih,
      wmul_assoc (reduced_lprod L) (reduced_lprod M)]

/-- If `hG : Reduced G`, then the product of the singleton list is `G` itself: `lprod [G] = G`. The hypothesis is used to cancel the empty word on the left (`wmul [] G = G` needs `G` reduced). -/
theorem lprod_single {G : Node} (hG : Reduced G) : lprod [G] = G := by
  show lprod ([] ++ [G]) = G
  rw [lprod_append_single]
  exact wmul_nil_left hG

/-- If every entry `G ∈ L` is reduced, then the inverse of the product is the product of the inverses in reverse order: `winv (lprod L) = lprod ((L.map winv).reverse)`. The reducedness hypothesis is needed at each step, where `winv` is pushed through a `wmul`. -/
theorem winv_lprod : ∀ (L : List Node), (∀ G ∈ L, Reduced G) →
    winv (lprod L) = lprod ((L.map winv).reverse) := by
  intro L
  induction L using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton L G ih =>
    intro h
    have hG : Reduced G := h G (by simp)
    rw [lprod_append_single, winv_wmul_eq (reduced_lprod L) hG,
      ih (fun G' hG' => h G' (by simp [hG'])), List.map_append, List.reverse_append]
    simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append]
    rw [lprod_append, lprod_single (reduced_winv hG)]

/-- Below the length of the common prefix, two words agree. -/
theorem wcpl_getElem : ∀ (A L : Node) (i : ℕ), i < wcpl A L → A[i]? = L[i]?
  | [], _, i, h => by simp [wcpl] at h
  | _ :: _, [], i, h => by simp [wcpl] at h
  | a :: A, b :: L, i, h => by
    by_cases hab : a = b
    · have h' : i < wcpl A L + 1 := by simpa [wcpl, hab] using h
      cases i with
      | zero => simp [hab]
      | succ i => simpa using wcpl_getElem A L i (by omega)
    · simp [wcpl, hab] at h

/-- A **block**: a power of length `B` of a cyclically reduced word of length at most `K`. -/
def DW (B K : ℕ) (X : Node) : Prop :=
  ∃ σ, Reduced σ ∧ CycRed σ ∧ σ.length ≤ K ∧ X = wpow σ (B / σ.length) ∧ X.length = B

/-- If `h : DW B K X`, then `X` is reduced. By the definition of `DW`, `X` is a power `wpow σ (B / σ.length)` of a reduced word `σ`, and such a power is reduced. -/
theorem DW.red {B K : ℕ} {X : Node} (h : DW B K X) : Reduced X := by
  obtain ⟨σ, hσ, -, -, rfl, -⟩ := h
  exact reduced_wpow hσ _

/-- If `h : DW B K X`, then `X.length = B`. This is the last component of the definition of `DW`: a block has length exactly `B`. -/
theorem DW.len {B K : ℕ} {X : Node} (h : DW B K X) : X.length = B := by
  obtain ⟨σ, -, -, -, -, hl⟩ := h
  exact hl

/-- The inverse of a block is a block with the same parameters: if `h : DW B K X`, then `DW B K (winv X)`. The witness is `winv σ` for the witness `σ` of `h`; its inverse has the same length, so the bound `≤ K` and the length `B` are preserved. -/
theorem DW.inv {B K : ℕ} {X : Node} (h : DW B K X) : DW B K (winv X) := by
  obtain ⟨σ, hσ, hc, hK, rfl, hl⟩ := h
  refine ⟨winv σ, reduced_winv hσ, cycRed_winv hc, by rw [length_winv]; exact hK, ?_, ?_⟩
  · rw [length_winv, winv_wpow_cyc hσ hc]
  · rw [length_winv, hl]

/-- A block arrives along a branch different from the one it leaves along. -/
theorem DW.head_ne {B K : ℕ} {X : Node} (h : DW B K X) (hB : 0 < B) : X.head? ≠ X.getLast? := by
  obtain ⟨σ, hσ, hc, -, rfl, hl⟩ := h
  obtain ⟨k, hk⟩ : ∃ k, B / σ.length = k + 1 := by
    rcases Nat.eq_zero_or_pos (B / σ.length) with h0 | h0
    · rw [h0] at hl
      simp only [wpow, List.length_nil] at hl
      omega
    · exact ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
  rw [hk, head?_wpow_cyc hσ hc, getLast?_wpow_cyc hσ hc]
  exact hc.2

/-- **Fine–Wilf for blocks**: two blocks with a common prefix of length `K²` are equal. -/
theorem DW_fw {B K : ℕ} {X Y : Node} (hX : DW B K X) (hY : DW B K Y) (h : K * K ≤ wcpl X Y) :
    X = Y := by
  obtain ⟨σ, hσ, hc, hK, hXe, hXl⟩ := hX
  obtain ⟨σ', hσ', hc', hK', hYe, hYl⟩ := hY
  have hp : 0 < σ.length := by have := hc.1; omega
  have hq : 0 < σ'.length := by have := hc'.1; omega
  apply fine_wilf hp hq (by rw [hXl, hYl])
  · rw [hXe]; exact periodic_wpow_cyc hσ hc _
  · rw [hYe]; exact periodic_wpow_cyc hσ' hc' _
  · intro i hi
    apply wcpl_getElem
    have : σ.length * σ'.length ≤ K * K := Nat.mul_le_mul hK hK'
    omega

/-- Two consecutive blocks of a path: they cancel fewer than `c` letters, and the second leaves the
site between them along the branch along which the first arrives. -/
def PJ (c : ℕ) (G G' : Node) : Prop := wcpl G G'.reverse < c ∧ G.getLast? = G'.head?

/-- The `PJ` relation is symmetric up to inversion: if `h : PJ c G G'` (so `wcpl G G'.reverse < c` and `G.getLast? = G'.head?`), then `PJ c (winv G') (winv G)`, i.e. `wcpl (winv G') (winv G).reverse < c` and `(winv G').getLast? = (winv G).head?`. The bound is preserved because `wcpl` is symmetric, and the endpoint equality is the same equality reversed. -/
theorem PJ_symm {c : ℕ} {G G' : Node} (h : PJ c G G') : PJ c (winv G') (winv G) := by
  unfold PJ winv at *
  rw [List.reverse_reverse, wcpl_comm, List.head?_reverse, List.getLast?_reverse]
  exact ⟨h.1, h.2.symm⟩

/-- If `h : L.IsChain (PJ c)`, then the list of inverted blocks in reverse order is again a `PJ c`-chain: `((L.map winv).reverse).IsChain (PJ c)`. Each adjacent pair is inverted in the opposite order, which preserves `PJ c` by `PJ_symm`. -/
theorem isChain_PJ_rev {c : ℕ} {L : List Node} (h : L.IsChain (PJ c)) :
    ((L.map winv).reverse).IsChain (PJ c) := by
  rw [List.isChain_reverse, List.isChain_map]
  exact h.imp (fun _ _ hab => PJ_symm hab)

/-- **Small cancellation for paths of blocks**: the product of a path of `n` blocks has length at
least `n (B - 2K²)` and leaves along the first block. -/
theorem lprod_sc {B K : ℕ} (hBc : 2 * (K * K) < B) (hK : 0 < K) {G : Node} {L : List Node}
    (hD : ∀ X ∈ G :: L, DW B K X) (hC : (G :: L).IsChain (PJ (K * K))) :
    (L.length + 1) * (B - 2 * (K * K)) ≤ (lprod (G :: L)).length ∧
      (lprod (G :: L)).getLast? = G.getLast? := by
  have h := wprod_sc (fun i => (G :: L).getD i []) B (K * K) hBc (Nat.mul_pos hK hK)
    (G :: L).length (by simp) (fun i hi => by
      rw [List.getD_eq_getElem _ _ hi]
      have hm := hD _ (List.getElem_mem hi)
      exact ⟨hm.red, hm.len⟩) (fun i hi => by
      rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hi]
      exact (List.isChain_iff_getElem.mp hC i hi).1)
  have h1 := h.2.1
  simp only [List.length_cons] at h1
  exact ⟨h1, h.2.2⟩

/-- A list whose last element is `x` splits as an initial segment followed by that element: from `L.getLast? = some x` it follows that `∃ L0, L = L0 ++ [x]`. The only hypothesis is that `x` is the last element of `L`. -/
theorem eq_append_getLast {α : Type} : ∀ {L : List α} {x : α}, L.getLast? = some x →
    ∃ L0, L = L0 ++ [x]
  | [], _, h => by simp at h
  | [y], x, h => by
    simp at h
    exact ⟨[], by simp [h]⟩
  | y :: z :: L, x, h => by
    obtain ⟨L0, hL0⟩ := eq_append_getLast (L := z :: L) (by simpa [List.getLast?_cons_cons] using h)
    exact ⟨y :: L0, by rw [hL0]; rfl⟩

/-! ## Helpers, §F. The sites

The site of the current block moves by a block at each long trip (`BallRun.site`).  Any two sites
are joined by a path of blocks (`BallRun.Path`), built along the run: a block that undoes the last
block of the path removes it, any other block cancels little with it (Fine–Wilf).  So two sites are
equal with the same branch, or far apart, the second away from the branch of the first
(`BallRun.site_sep`). -/

/-- The displacement over one period of the long trip at `θ`. -/
def BallRun.rho {S : Type} {R : Robot S} {X : ℕ → Node × S} {H K : ℕ} {ℓ0 : Node}
    (br : BallRun R X H K ℓ0) (θ : ℕ) : Node := (X (θ + br.per θ)).1

/-- The block of the long trip at `θ`: the power of length `B` of its displacement. -/
def BallRun.blk {S : Type} {R : Robot S} {X : ℕ → Node × S} {H K : ℕ} {ℓ0 : Node}
    (br : BallRun R X H K ℓ0) (B θ : ℕ) : Node := wpow (br.rho θ) (B / (br.rho θ).length)

open Classical in
/-- The site of the current block at time `n`: the product of the blocks of the long trips so
far. -/
noncomputable def BallRun.site {S : Type} {R : Robot S} {X : ℕ → Node × S} {H K : ℕ} {ℓ0 : Node}
    (br : BallRun R X H K ℓ0) (B : ℕ) : ℕ → Node
  | 0 => []
  | n + 1 => if br.Ins (n + 1) then wmul (BallRun.site br B n) (br.blk B (n + 1))
      else BallRun.site br B n

/-- When `h : br.Ins (n + 1)`, i.e. `n + 1` is the start of a long trip, the site advances by the block of that trip: `br.site B (n + 1) = wmul (br.site B n) (br.blk B (n + 1))`. -/
theorem BallRun.site_ins {S : Type} {R : Robot S} {X : ℕ → Node × S} {H K : ℕ} {ℓ0 : Node}
    (br : BallRun R X H K ℓ0) (B : ℕ) {n : ℕ} (h : br.Ins (n + 1)) :
    br.site B (n + 1) = wmul (br.site B n) (br.blk B (n + 1)) := by
  simp only [BallRun.site, h, ↓reduceIte]

/-- When `h : ¬ br.Ins (n + 1)`, i.e. `n + 1` is not the start of a long trip, the site is unchanged: `br.site B (n + 1) = br.site B n`. -/
theorem BallRun.site_not {S : Type} {R : Robot S} {X : ℕ → Node × S} {H K : ℕ} {ℓ0 : Node}
    (br : BallRun R X H K ℓ0) (B : ℕ) {n : ℕ} (h : ¬ br.Ins (n + 1)) :
    br.site B (n + 1) = br.site B n := by
  simp only [BallRun.site, h, ↓reduceIte]

/-- Every site is a reduced word: for all `n`, `Reduced (br.site B n)`. At each step the site either stays put (`site_not`) or is extended by a block (`site_ins`), and `reduced_wmul` preserves reducedness. -/
theorem BallRun.reduced_site {S : Type} {R : Robot S} {X : ℕ → Node × S} {H K : ℕ} {ℓ0 : Node}
    (br : BallRun R X H K ℓ0) (B : ℕ) : ∀ n, Reduced (br.site B n)
  | 0 => trivial
  | n + 1 => by
    by_cases h : br.Ins (n + 1)
    · rw [br.site_ins B h]; exact reduced_wmul (br.reduced_site B n) _
    · rw [br.site_not B h]; exact br.reduced_site B n

/-- The block of a long trip is a `DW B K` block. The hypotheses `hB : K.factorial ∣ B` and `h : br.Ins θ` give that `br.blk B θ`, the power of length `B` of the displacement `br.rho θ`, is reduced and cyclically reduced with length at most `K`, and the divisibility makes its length exactly `B`. -/
theorem BallRun.blk_DW {S : Type} {R : Robot S} {X : ℕ → Node × S} {H K : ℕ} {ℓ0 : Node}
    (br : BallRun R X H K ℓ0) {B θ : ℕ} (hB : K.factorial ∣ B) (h : br.Ins θ) :
    DW B K (br.blk B θ) := by
  have hσ : Reduced (br.rho θ) := br.hred _
  have hc : CycRed (br.rho θ) := br.hcyc θ h
  have hl : (br.rho θ).length ≤ K := (br.hnear θ h (br.per θ) le_rfl).trans (br.hper θ h).2.1
  have hpos : 0 < (br.rho θ).length := by have := hc.1; omega
  refine ⟨br.rho θ, hσ, hc, hl, rfl, ?_⟩
  unfold BallRun.blk
  rw [length_wpow_cyc hσ hc, Nat.div_mul_cancel ((Nat.dvd_factorial hpos hl).trans hB)]

/-- The ends of the block of a long trip are the branches before and after it: under `hB : K.factorial ∣ B`, `hBp : 0 < B` and `h : br.Ins θ`, `(br.blk B θ).head? = br.brS (θ - 1)` and `(br.blk B θ).getLast? = br.brS θ`. Positivity of `B` ensures the block is a nonempty power of `br.rho θ`. -/
theorem BallRun.blk_ends {S : Type} {R : Robot S} {X : ℕ → Node × S} {H K : ℕ} {ℓ0 : Node}
    (br : BallRun R X H K ℓ0) {B θ : ℕ} (hB : K.factorial ∣ B) (hBp : 0 < B) (h : br.Ins θ) :
    (br.blk B θ).head? = br.brS (θ - 1) ∧ (br.blk B θ).getLast? = br.brS θ := by
  have hσ : Reduced (br.rho θ) := br.hred _
  have hc : CycRed (br.rho θ) := br.hcyc θ h
  have hl : (br.blk B θ).length = B := (br.blk_DW hB h).len
  obtain ⟨k, hk⟩ : ∃ k, B / (br.rho θ).length = k + 1 := by
    rcases Nat.eq_zero_or_pos (B / (br.rho θ).length) with h0 | h0
    · unfold BallRun.blk at hl
      rw [h0] at hl
      simp only [wpow, List.length_nil] at hl
      omega
    · exact ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
  unfold BallRun.blk
  rw [hk, head?_wpow_cyc hσ hc, getLast?_wpow_cyc hσ hc]
  obtain ⟨θ', rfl⟩ : ∃ θ', θ = θ' + 1 := ⟨θ - 1, by have := (br.hpos θ h).2; omega⟩
  exact ⟨br.hhead _ h, (br.hbrI θ' h).symm⟩

/-- **A path of blocks** from the site at time `a` to the site at time `b`: blocks that cancel
little, whose product is the displacement between the two sites, which leave the first site along
its branch and arrive at the second along its branch. -/
def BallRun.Path {S : Type} {R : Robot S} {X : ℕ → Node × S} {H K : ℕ} {ℓ0 : Node}
    (br : BallRun R X H K ℓ0) (B a b : ℕ) (L : List Node) : Prop :=
  (∀ G ∈ L, DW B K G) ∧ L.IsChain (PJ (K * K)) ∧ br.site B b = wmul (br.site B a) (lprod L) ∧
    (L = [] → br.brS a = br.brS b) ∧ (∀ G ∈ L.head?, G.head? = br.brS a) ∧
    (∀ G ∈ L.getLast?, G.getLast? = br.brS b)

/-- A path of blocks reverses: if `h : br.Path B a b L`, then `br.Path B b a ((L.map winv).reverse)`. The inverted blocks, in reverse order, are again `DW B K` blocks forming a `PJ (K * K)`-chain, their product inverts the displacement from `br.site B a` to `br.site B b`, and the head and last branches are exchanged. -/
theorem BallRun.Path.symm {S : Type} {R : Robot S} {X : ℕ → Node × S} {H K : ℕ} {ℓ0 : Node}
    {br : BallRun R X H K ℓ0} {B a b : ℕ} {L : List Node} (h : br.Path B a b L) :
    br.Path B b a ((L.map winv).reverse) := by
  obtain ⟨hD, hC, hs, hn, hh, hl⟩ := h
  have hLr : ∀ G ∈ L, Reduced G := fun G hG => (hD G hG).red
  refine ⟨?_, isChain_PJ_rev hC, ?_, ?_, ?_, ?_⟩
  · intro G hG
    rw [List.mem_reverse, List.mem_map] at hG
    obtain ⟨G0, hG0, rfl⟩ := hG
    exact (hD G0 hG0).inv
  · rw [← winv_lprod L hLr, hs, wmul_assoc (br.reduced_site B a) (reduced_lprod L),
      wmul_winv (reduced_lprod L), wmul_nil]
  · intro h0
    have : L = [] := by simpa using h0
    exact (hn this).symm
  · intro G hG
    rw [List.head?_reverse, List.getLast?_map] at hG
    cases hL : L.getLast? with
    | none => rw [hL] at hG; simp at hG
    | some G0 =>
      rw [hL] at hG
      simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hG
      subst hG
      unfold winv
      rw [List.head?_reverse]
      exact hl G0 (by simp [hL])
  · intro G hG
    rw [List.getLast?_reverse, List.head?_map] at hG
    cases hL : L.head? with
    | none => rw [hL] at hG; simp at hG
    | some G0 =>
      rw [hL] at hG
      simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hG
      subst hG
      unfold winv
      rw [List.getLast?_reverse]
      exact hh G0 (by simp [hL])

/-- A path can be extended by one time step. Under `hB : K.factorial ∣ B` and `hBp : 0 < B`, if `h : br.Path B a n L` then there is a list `L'` with `br.Path B a (n + 1) L'`: if `n + 1` is not a long trip, the same `L` works; if it is, the new block `br.blk B (n + 1)` is appended, unless it inverts the last block of `L`, in which case that block is dropped. -/
theorem BallRun.path_step {S : Type} {R : Robot S} {X : ℕ → Node × S} {H K : ℕ} {ℓ0 : Node}
    (br : BallRun R X H K ℓ0) {B : ℕ} (hB : K.factorial ∣ B) (hBp : 0 < B) {a n : ℕ}
    {L : List Node} (h : br.Path B a n L) : ∃ L', br.Path B a (n + 1) L' := by
  obtain ⟨hD, hC, hs, hn, hh, hl⟩ := h
  by_cases hI : br.Ins (n + 1)
  swap
  · refine ⟨L, hD, hC, ?_, ?_, hh, ?_⟩
    · rw [br.site_not B hI]; exact hs
    · rw [br.hbrN n hI]; exact hn
    · rw [br.hbrN n hI]; exact hl
  have hDW : DW B K (br.blk B (n + 1)) := br.blk_DW hB hI
  obtain ⟨hDh, hDl⟩ := br.blk_ends hB hBp hI
  rw [Nat.add_sub_cancel] at hDh
  have hsite : br.site B (n + 1) = wmul (br.site B n) (br.blk B (n + 1)) := br.site_ins B hI
  generalize br.blk B (n + 1) = D at hDW hDh hDl hsite
  have hDr : Reduced D := hDW.red
  by_cases hlast : L.getLast? = some (winv D)
  · obtain ⟨L0, rfl⟩ := eq_append_getLast hlast
    have hC' := List.isChain_append.mp hC
    refine ⟨L0, fun G hG => hD G (List.mem_append_left _ hG), hC'.1, ?_, ?_, ?_, ?_⟩
    · rw [hsite, hs, lprod_append_single,
        wmul_assoc (br.reduced_site B a) (reduced_wmul (reduced_lprod L0) _),
        wmul_assoc (reduced_lprod L0) (reduced_winv hDr), winv_wmul hDr, wmul_nil]
    · intro h0
      subst h0
      have h1 := hh (winv D) (by simp)
      unfold winv at h1
      rw [List.head?_reverse] at h1
      rw [← h1, hDl]
    · intro G hG
      apply hh
      cases L0 with
      | nil => simp at hG
      | cons y L1 => simpa using hG
    · intro G hG
      rw [← hDl]
      have := (hC'.2.2 G hG (winv D) (by simp)).2
      rw [this]
      unfold winv
      rw [List.head?_reverse]
  · refine ⟨L ++ [D], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro G hG
      rcases List.mem_append.mp hG with hG | hG
      · exact hD G hG
      · rw [List.mem_singleton.mp hG]; exact hDW
    · refine List.isChain_append.mpr ⟨hC, List.isChain_singleton _, fun x hx y hy => ?_⟩
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
      subst hy
      have hxL : x ∈ L := by
        obtain ⟨L0, hL0⟩ := eq_append_getLast hx
        rw [hL0]; simp
      refine ⟨?_, ?_⟩
      · by_contra hge
        push Not at hge
        have := DW_fw (hD x hxL) hDW.inv (by unfold winv; exact hge)
        exact hlast (by rw [← this]; exact hx)
      · rw [hl x hx, hDh]
    · rw [hsite, hs, lprod_append_single, wmul_assoc (br.reduced_site B a) (reduced_lprod L)]
    · intro h0; simp at h0
    · intro G hG
      cases L with
      | nil =>
        simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hG
        subst hG
        rw [hDh, hn rfl]
      | cons y L1 =>
        apply hh
        simpa using hG
    · intro G hG
      simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or, Option.mem_def,
        Option.some.injEq] at hG
      subst hG
      exact hDl

/-- Any two sites with `a ≤ b` are joined by a path of blocks. Under `hB : K.factorial ∣ B` and `hBp : 0 < B`, for all `b a` with `a ≤ b` there is a list `L` with `br.Path B a b L`, built by starting from the empty path at `a = b` and extending one step at a time with `path_step`. -/
theorem BallRun.path_exists {S : Type} {R : Robot S} {X : ℕ → Node × S} {H K : ℕ} {ℓ0 : Node}
    (br : BallRun R X H K ℓ0) {B : ℕ} (hB : K.factorial ∣ B) (hBp : 0 < B) :
    ∀ b a, a ≤ b → ∃ L, br.Path B a b L
  | 0, a, h => by
    obtain rfl : a = 0 := by omega
    exact ⟨[], by simp, List.IsChain.nil, rfl, fun _ => rfl, by simp, by simp⟩
  | b + 1, a, h => by
    rcases Nat.lt_or_ge a (b + 1) with h1 | h1
    · obtain ⟨L, hL⟩ := br.path_exists hB hBp b a (by omega)
      exact br.path_step hB hBp hL
    · obtain rfl : a = b + 1 := by omega
      exact ⟨[], by simp, List.IsChain.nil, rfl, fun _ => rfl, by simp, by simp⟩

/-- **Two sites are equal with the same branch, or far apart**, the second away from the branch of
the first. -/
theorem BallRun.site_sep {S : Type} {R : Robot S} {X : ℕ → Node × S} {H K : ℕ} {ℓ0 : Node}
    (br : BallRun R X H K ℓ0) {B : ℕ} (hB : K.factorial ∣ B) (hBc : 2 * (K * K) < B)
    (hK : 0 < K) (a b : ℕ) :
    (br.site B a = br.site B b ∧ br.brS a = br.brS b) ∨
      ((wrel (br.site B a) (br.site B b)).getLast? ≠ br.brS a ∧
        B - 2 * (K * K) ≤ (wrel (br.site B a) (br.site B b)).length) := by
  have hBp : 0 < B := by omega
  obtain ⟨L, hP⟩ : ∃ L, br.Path B a b L := by
    rcases le_total a b with h | h
    · exact br.path_exists hB hBp b a h
    · obtain ⟨L, hL⟩ := br.path_exists hB hBp a b h
      exact ⟨_, hL.symm⟩
  obtain ⟨hD, hC, hs, hn, hh, hl⟩ := hP
  rcases L with _ | ⟨G, L⟩
  · left
    exact ⟨by rw [hs]; rfl, hn rfl⟩
  · right
    have hrel : wrel (br.site B a) (br.site B b) = lprod (G :: L) := by
      rw [hs, wrel_wmul (br.reduced_site B a) (reduced_lprod _)]
    rw [hrel]
    obtain ⟨h1, h2⟩ := lprod_sc hBc hK hD hC
    refine ⟨?_, ?_⟩
    · rw [h2, ← hh G rfl]
      exact fun e => (hD G (by simp)).head_ne hBp e.symm
    · have : B - 2 * (K * K) ≤ (L.length + 1) * (B - 2 * (K * K)) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega

/-- The nodes kept by the second tree: no site sees them beyond one of its leaves. -/
def GoodS (H t0 : ℕ) (P : ℕ → Node) (α : ℕ → Option (Fin 3)) (y : Node) : Prop :=
  ∀ n ≤ t0, (wrel (P n) y).length ≤ H ∨ (wrel (P n) y).getLast? ≠ α n

/-- **Near a site, the second tree is the ball** on the side of the branch of the site, and full
elsewhere. -/
theorem BallRun.good_iff {S : Type} {R : Robot S} {X : ℕ → Node × S} {H K : ℕ} {ℓ0 : Node}
    (br : BallRun R X H K ℓ0) {B : ℕ} (hB : K.factorial ∣ B) (hBc : 2 * (K * K) < B)
    (hK : 0 < K) (t0 : ℕ) {b : ℕ} (hb : b ≤ t0) {u : Node} (hu : Reduced u)
    (hlen : u.length < B - 2 * (K * K)) :
    GoodS H t0 (br.site B) br.brS (wmul (br.site B b) u) ↔
      (u.length ≤ H ∨ u.getLast? ≠ br.brS b) := by
  have hsb := br.reduced_site B b
  constructor
  · intro h
    have := h b hb
    rwa [wrel_wmul hsb hu] at this
  · intro h n _
    rcases br.site_sep hB hBc hK n b with ⟨he, hbr⟩ | ⟨hne, hl⟩
    · rw [he, wrel_wmul hsb hu, hbr]
      exact h
    · right
      have e : wrel (br.site B n) (wmul (br.site B b) u) =
          wmul (wrel (br.site B n) (br.site B b)) u :=
        (wmul_assoc (reduced_winv (br.reduced_site B n)) hsb u).symm
      rw [e, getLast?_wmul_short (reduced_wrel (br.reduced_site B n) _) u (by omega)]
      exact hne

/-! ## Helpers, §G. The second tree

The second tree, in the coordinates in which the robot starts on `[]`, keeps the nodes within
distance `Rad` of the start that no site sees beyond one of its leaves (`GoodS`).  It is closed
under going towards the start, since a geodesic is made of suffixes of its ends in the
coordinates of any site (`geo_suffix`), and a node next to a removed node is a leaf of a site whose
other neighbours are removed too (`goodS_leaf`). -/

/-- **A geodesic is made of suffixes of its ends**, in the coordinates of any point. -/
theorem geo_suffix {W : Node} (hW : Reduced W) (u v : Node) (huv : Reduced (u ++ v)) :
    wmul W v <:+ W ∨ wmul W v <:+ wmul W (u ++ v) := by
  have hv : Reduced v := by
    have := reduced_drop huv u.length
    rwa [List.drop_left] at this
  have hj : wcpl W v.reverse ≤ v.length := by
    have := wcpl_le_right W v.reverse
    simpa using this
  rcases Nat.lt_or_ge (wcpl W v.reverse) v.length with h | h
  · right
    have e : wcpl W (u ++ v).reverse = wcpl W v.reverse := by
      rw [List.reverse_append, wcpl_append_right, List.length_reverse,
        ite_eq_left h]
    have hL : wmul W (u ++ v) = u ++ wmul W v := by
      rw [wmul_eq hW huv, wmul_eq hW hv, e, List.length_append, List.take_append,
        List.take_of_length_le (l := u) (by omega),
        show u.length + v.length - wcpl W v.reverse - u.length = v.length - wcpl W v.reverse by
          omega, List.append_assoc]
    rw [hL]
    exact List.suffix_append _ _
  · left
    rw [wmul_eq hW hv, show v.length - wcpl W v.reverse = 0 by omega, List.take_zero,
      List.nil_append]
    exact List.drop_suffix _ _

/-- A suffix inherits the bound from its word: if `hs : x' <:+ x` and `h : x.length ≤ H ∨ x.getLast? ≠ α`, then `x'.length ≤ H ∨ x'.getLast? ≠ α`. A suffix is no longer than `x`, and when it is nonempty it has the same last letter as `x`. -/
theorem notEx_suffix {H : ℕ} {α : Option (Fin 3)} {x x' : Node} (hs : x' <:+ x)
    (h : x.length ≤ H ∨ x.getLast? ≠ α) : x'.length ≤ H ∨ x'.getLast? ≠ α := by
  by_cases hx' : x' = []
  · left; rw [hx']; simp
  · obtain ⟨p, rfl⟩ := hs
    rw [List.length_append, getLast?_append_ne hx'] at h
    rcases h with h | h
    · left; omega
    · right; exact h

/-- Dropping the last letter of `z` preserves `GoodS`. The hypotheses are `hP : ∀ n, Reduced (P n)`, `hℓ : Reduced ℓ`, `h0 : GoodS H t0 P α ℓ`, `hz : Reduced z` and `h : GoodS H t0 P α (wmul ℓ z)`; the conclusion is `GoodS H t0 P α (wmul ℓ z.tail)`. In the coordinates of any `P n`, the geodesic to `wmul ℓ z.tail` is a suffix of the geodesic to `ℓ` or to `wmul ℓ z`, so `notEx_suffix` applies. -/
theorem goodS_tail {H t0 : ℕ} {P : ℕ → Node} {α : ℕ → Option (Fin 3)}
    (hP : ∀ n, Reduced (P n)) {ℓ : Node} (hℓ : Reduced ℓ) (h0 : GoodS H t0 P α ℓ) {z : Node}
    (hz : Reduced z) (h : GoodS H t0 P α (wmul ℓ z)) : GoodS H t0 P α (wmul ℓ z.tail) := by
  intro n hn
  have hW := reduced_wrel (hP n) ℓ
  have e : ∀ v, wrel (P n) (wmul ℓ v) = wmul (wrel (P n) ℓ) v := fun v =>
    (wmul_assoc (reduced_winv (hP n)) hℓ v).symm
  have h1 := h0 n hn
  have h2 := h n hn
  rw [e] at h2 ⊢
  cases z with
  | nil => exact h2
  | cons a t =>
    rcases geo_suffix hW [a] t hz with hs | hs
    · exact notEx_suffix hs h1
    · exact notEx_suffix hs h2

/-- **A node next to a removed node is a leaf of a site**: its neighbours away from that site are
removed. -/
theorem goodS_leaf {H t0 : ℕ} {P : ℕ → Node} {α : ℕ → Option (Fin 3)}
    (hP : ∀ n, Reduced (P n)) (hH : 1 ≤ H) {y : Node} (hy : Reduced y)
    (hgood : GoodS H t0 P α y) {c0 : Fin 3} (hbad : ¬ GoodS H t0 P α (mv y c0)) :
    ∃ n ≤ t0, ∀ c, (wrel (P n) y).head? ≠ some c → ¬ GoodS H t0 P α (mv y c) := by
  unfold GoodS at hbad
  push Not at hbad
  obtain ⟨n, hn, hlen, hlast⟩ := hbad
  refine ⟨n, hn, ?_⟩
  have hw := hgood n hn
  rw [wrel_mv (hP n) hy] at hlen hlast
  generalize hwdef : wrel (P n) y = w at hlen hlast hw
  have hmne : mv w c0 ≠ [] := by
    intro h; rw [h] at hlen; simp at hlen
  have hwne : w ≠ [] := by
    intro h; rw [h] at hlen; simp [mv] at hlen; omega
  rw [getLast?_mv hwne c0 hmne] at hlast
  have hwH : w.length = H := by
    rcases hw with hw | hw
    · rcases length_mv w c0 with h | h <;> omega
    · exact absurd hlast hw
  intro c hc h
  have h3 := h n hn
  rw [wrel_mv (hP n) hy, hwdef, mv_eq, ite_eq_right hc] at h3
  have e : (c :: w).getLast? = w.getLast? := getLast?_append_ne (L := [c]) hwne
  rcases h3 with h3 | h3
  · simp at h3; omega
  · exact h3 (by rw [e, hlast])

theorem card_one_or_three {Q : Fin 3 → Prop} [DecidablePred Q] {a : Fin 3} (ha : Q a)
    (h : (∀ c, c ≠ a → Q c) ∨ (∀ c, c ≠ a → ¬ Q c)) :
    (Finset.univ.filter Q).card = 1 ∨ (Finset.univ.filter Q).card = 3 := by
  rcases h with h | h
  · right
    rw [Finset.filter_true_of_mem (fun c _ => by
      by_cases hc : c = a
      · rw [hc]; exact ha
      · exact h c hc), Finset.card_univ, Fintype.card_fin]
  · left
    rw [Finset.card_eq_one]
    refine ⟨a, ?_⟩
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hc
      by_contra hne
      exact h c hne hc
    · rintro rfl
      exact ha

open Classical in
/-- The nodes of the second tree. -/
noncomputable def primeNodes (H t0 Rad : ℕ) (P : ℕ → Node) (α : ℕ → Option (Fin 3)) (ℓ : Node) :
    Finset Node :=
  (wordsUpTo Rad).filter (fun z => GoodS H t0 P α (wmul ℓ z))

theorem mem_primeNodes {H t0 Rad : ℕ} {P : ℕ → Node} {α : ℕ → Option (Fin 3)} {ℓ z : Node}
    (hz : Reduced z) :
    z ∈ primeNodes H t0 Rad P α ℓ ↔ z.length ≤ Rad ∧ GoodS H t0 P α (wmul ℓ z) := by
  classical
  simp only [primeNodes, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(wordsUpTo_spec _ _ h1).2, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨mem_wordsUpTo _ _ hz h1, h2⟩

theorem reduced_of_mem_primeNodes {H t0 Rad : ℕ} {P : ℕ → Node} {α : ℕ → Option (Fin 3)}
    {ℓ g : Node} (hg : g ∈ primeNodes H t0 Rad P α ℓ) : Reduced g := by
  classical
  simp only [primeNodes, Finset.mem_filter] at hg
  exact (wordsUpTo_spec _ g hg.1).1

theorem primeNodes_tail {H t0 Rad : ℕ} {P : ℕ → Node} {α : ℕ → Option (Fin 3)} {ℓ : Node}
    (hP : ∀ n, Reduced (P n)) (hℓ : Reduced ℓ) (h0 : GoodS H t0 P α ℓ) {g : Node}
    (hg : g ∈ primeNodes H t0 Rad P α ℓ) : g.tail ∈ primeNodes H t0 Rad P α ℓ := by
  have hgr := reduced_of_mem_primeNodes hg
  rw [mem_primeNodes hgr] at hg
  rw [mem_primeNodes (reduced_tail hgr)]
  refine ⟨?_, goodS_tail hP hℓ h0 hgr hg.2⟩
  have : g.tail.length ≤ g.length := by cases g <;> simp
  omega

theorem primeNodes_root {H t0 Rad : ℕ} {P : ℕ → Node} {α : ℕ → Option (Fin 3)} {ℓ : Node}
    (hR : 1 ≤ Rad) (hroot : ∃ a, ∀ c, GoodS H t0 P α (mv ℓ c) ↔ c = a) :
    (Finset.univ.filter (fun c : Fin 3 => mv [] c ∈ primeNodes H t0 Rad P α ℓ)).card = 1 := by
  obtain ⟨a, ha⟩ := hroot
  rw [Finset.card_eq_one]
  refine ⟨a, ?_⟩
  ext c
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  rw [mem_primeNodes (reduced_mv (g := []) trivial c)]
  show ((mv [] c).length ≤ Rad ∧ GoodS H t0 P α (mv (wmul ℓ []) c)) ↔ c = a
  rw [wmul_nil, ha c]
  constructor
  · exact fun h => h.2
  · intro h
    exact ⟨by simp [mv]; omega, h⟩

theorem primeNodes_deg {H t0 Rad : ℕ} {P : ℕ → Node} {α : ℕ → Option (Fin 3)} {ℓ : Node}
    (hP : ∀ n, Reduced (P n)) (hℓ : Reduced ℓ) (hH : 1 ≤ H) (hR : 1 ≤ Rad)
    (h0 : GoodS H t0 P α ℓ) (hroot : ∃ a, ∀ c, GoodS H t0 P α (mv ℓ c) ↔ c = a) {g : Node}
    (hg : g ∈ primeNodes H t0 Rad P α ℓ) :
    (Finset.univ.filter (fun c : Fin 3 => mv g c ∈ primeNodes H t0 Rad P α ℓ)).card = 1 ∨
      (Finset.univ.filter (fun c : Fin 3 => mv g c ∈ primeNodes H t0 Rad P α ℓ)).card = 3 := by
  have hgr := reduced_of_mem_primeNodes hg
  cases g with
  | nil => exact Or.inl (primeNodes_root hR hroot)
  | cons b t =>
    have htl := primeNodes_tail hP hℓ h0 hg
    apply card_one_or_three (a := b)
    · have e : mv (b :: t) b = t := by simp [mv]
      rw [e]
      exact htl
    · by_cases hall : ∀ c, c ≠ b → mv (b :: t) c ∈ primeNodes H t0 Rad P α ℓ
      · exact Or.inl hall
      · right
        push Not at hall
        obtain ⟨c0, hc0b, hc0⟩ := hall
        intro c hcb hc
        have hmvc : ∀ c, c ≠ b → mv (b :: t) c = c :: b :: t := fun c h => by
          simp [mv, Ne.symm h]
        rw [mem_primeNodes hgr] at hg
        rw [mem_primeNodes (reduced_mv hgr c), hmvc c hcb] at hc
        rw [mem_primeNodes (reduced_mv hgr c0), hmvc c0 hc0b] at hc0
        have hlen : (c0 :: b :: t).length ≤ Rad := by
          have := hc.1
          simp only [List.length_cons] at this ⊢
          omega
        have hbad : ¬ GoodS H t0 P α (mv (wmul ℓ (b :: t)) c0) := fun h => hc0 ⟨hlen, h⟩
        obtain ⟨n, -, hcut⟩ := goodS_leaf hP hH (reduced_wmul hℓ _) hg.2 hbad
        have htail : GoodS H t0 P α (mv (wmul ℓ (b :: t)) b) := by
          rw [mem_primeNodes (reduced_tail hgr)] at htl
          have e : mv (wmul ℓ (b :: t)) b = wmul ℓ t := by
            rw [← wmul_mv hℓ hgr b]
            congr 1
            simp [mv]
          rw [e]
          exact htl.2
        have hhead : (wrel (P n) (wmul ℓ (b :: t))).head? = some b := by
          by_contra hne
          exact hcut b hne htail
        exact hcut c (by rw [hhead]; exact fun h => hcb (Option.some.inj h).symm) hc.2

/-- **The second tree** as a proper tree, the robot starting on `[]`. -/
noncomputable def primeTree (H t0 Rad : ℕ) (P : ℕ → Node) (α : ℕ → Option (Fin 3)) (ℓ : Node)
    (hP : ∀ n, Reduced (P n)) (hℓ : Reduced ℓ) (hH : 1 ≤ H) (hR : 1 ≤ Rad)
    (h0 : GoodS H t0 P α ℓ) (hroot : ∃ a, ∀ c, GoodS H t0 P α (mv ℓ c) ↔ c = a) :
    ProperTree where
  nodes := primeNodes H t0 Rad P α ℓ
  root_mem := (mem_primeNodes (z := []) trivial).mpr ⟨Nat.zero_le _, h0⟩
  reduced := fun _ hg => reduced_of_mem_primeNodes hg
  tail_mem := fun _ hg => primeNodes_tail hP hℓ h0 hg
  degree_one_or_three := fun _ hg => primeNodes_deg hP hℓ hH hR h0 hroot hg

theorem primeTree_isLeaf {H t0 Rad : ℕ} {P : ℕ → Node} {α : ℕ → Option (Fin 3)} {ℓ : Node}
    (hP : ∀ n, Reduced (P n)) (hℓ : Reduced ℓ) (hH : 1 ≤ H) (hR : 1 ≤ Rad)
    (h0 : GoodS H t0 P α ℓ) (hroot : ∃ a, ∀ c, GoodS H t0 P α (mv ℓ c) ↔ c = a) :
    (primeTree H t0 Rad P α ℓ hP hℓ hH hR h0 hroot).isLeaf [] = true :=
  decide_eq_true (primeNodes_root hR hroot)

/-! ## Helpers, §H. The run in the second tree

The robot runs in the second tree as in the ball, in the frame of the current site
(`BallRun.frame_view`), except at each long trip, where it walks along the block of the trip,
period after period, to the next site, seeing only nodes of degree three (`BallRun.corridor_run`).
So it stops after `τ(t0) ≤ t0 + K·B·K` steps (`BallRun.main_run`, `BallRun.main_stop`), having
visited fewer nodes than the second tree has around the middle of a block (`BallRun.fails`). -/

/-- The parameters of the construction. -/
structure DiksPar (K H B Rad : ℕ) : Prop where
  hK : 0 < K
  hB : K.factorial ∣ B
  hBig : 8 * (K * K) + 4 * K + 2 * H + 16 ≤ B
  hH : 2 * K + 4 ≤ H
  hRad : K * B + 2 * B + 2 * H ≤ Rad

/-- The second tree, in the coordinates of the ball. -/
def EcP (H t0 Rad : ℕ) (P : ℕ → Node) (α : ℕ → Option (Fin 3)) (ℓ y : Node) : Prop :=
  (wrel ℓ y).length ≤ Rad ∧ GoodS H t0 P α y

theorem wpow_add {ρ : Node} (hρ : Reduced ρ) (a : ℕ) :
    ∀ b, wpow ρ (a + b) = wmul (wpow ρ a) (wpow ρ b)
  | 0 => rfl
  | b + 1 => by
    show wmul (wpow ρ (a + b)) ρ = wmul (wpow ρ a) (wmul (wpow ρ b) ρ)
    rw [wpow_add hρ a b, wmul_assoc (reduced_wpow hρ a) (reduced_wpow hρ b)]

theorem BallRun.site_len {S : Type} {R : Robot S} {X : ℕ → Node × S} {H K : ℕ} {ℓ0 : Node}
    (br : BallRun R X H K ℓ0) {B : ℕ} (hB : K.factorial ∣ B) (n : ℕ) :
    (br.site B n).length ≤ K * B := by
  classical
  have key : ∀ n, (br.site B n).length ≤ ((Finset.range (n + 1)).filter br.Ins).card * B := by
    intro n
    induction n with
    | zero =>
      show ([] : Node).length ≤ _
      simp
    | succ n ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases h : br.Ins (n + 1)
      · rw [ite_eq_left h, Finset.card_insert_of_notMem (by simp), br.site_ins B h]
        have := length_wmul_le (br.site B n) (br.blk B (n + 1))
        rw [(br.blk_DW hB h).len] at this
        rw [Nat.succ_mul]
        omega
      · rw [ite_eq_right h, br.site_not B h]
        exact ih
  have hc := br.hcard ((Finset.range (n + 1)).filter br.Ins)
    (fun θ hθ => (Finset.mem_filter.mp hθ).2)
  exact (key n).trans (Nat.mul_le_mul_right B hc)

theorem BallRun.rad_ok {S : Type} {R : Robot S} {X : ℕ → Node × S} {H K : ℕ} {ℓ0 : Node}
    (br : BallRun R X H K ℓ0) {B Rad : ℕ} (hp : DiksPar K H B Rad) (hl0 : ℓ0.length = H)
    (n : ℕ) {u : Node} (hu : u.length ≤ 2 * B + H) :
    (wrel ℓ0 (wmul (br.site B n) u)).length ≤ Rad := by
  have h1 := length_wmul_le (winv ℓ0) (wmul (br.site B n) u)
  have h2 := length_wmul_le (br.site B n) u
  have h3 := br.site_len hp.hB n
  rw [length_winv] at h1
  have := hp.hRad
  unfold wrel
  omega

theorem near_branch {H : ℕ} (hH : 2 ≤ H) {y : Node} (hy : y.length ≤ H) (c : Fin 3) :
    ((mv y c).length ≤ H ∨ (mv y c).getLast? = y.getLast?) ∧
      ∀ c', (mv (mv y c) c').length ≤ H ∨ (mv (mv y c) c').getLast? = y.getLast? := by
  have l1 := length_mv y c
  refine ⟨?_, fun c' => ?_⟩
  · by_cases h : (mv y c).length ≤ H
    · exact Or.inl h
    · right
      apply getLast?_mv
      · intro e
        subst e
        simp only [mv, List.length_singleton] at h
        omega
      · intro e
        rw [e] at h
        simp at h
  · have l2 := length_mv (mv y c) c'
    by_cases h : (mv (mv y c) c').length ≤ H
    · exact Or.inl h
    · right
      have hy0 : y ≠ [] := by
        intro e
        subst e
        have : (mv [] c).length = 1 := by simp [mv]
        omega
      have h1 : mv y c ≠ [] := by
        intro e
        rw [e] at h
        simp only [mv, List.length_singleton] at h
        omega
      have h2 : mv (mv y c) c' ≠ [] := by
        intro e
        rw [e] at h
        simp at h
      rw [getLast?_mv h1 c' h2, getLast?_mv hy0 c h1]

/-- **In the frame of the current site, the robot sees what it sees in the ball.** -/
theorem BallRun.frame_view {S : Type} {R : Robot S} {X : ℕ → Node × S} {H K : ℕ} {ℓ0 : Node}
    (br : BallRun R X H K ℓ0) {B Rad : ℕ} (hp : DiksPar K H B Rad) (hl0 : ℓ0.length = H)
    (hball : ∀ n, (X n).1.length ≤ H) {E : Node → Prop} [DecidablePred E]
    (hE : ∀ y, E y ↔ EcP H br.t0 Rad (br.site B) br.brS ℓ0 y) {n : ℕ} (hn : n ≤ br.t0)
    (s : S) :
    stepE R (fun z => E (wmul (br.site B n) z)) ((X n).1, s) =
      stepE R (ballE H) ((X n).1, s) := by
  have hy := br.hred n
  have hyH := hball n
  have hBig := hp.hBig
  have hHK := hp.hH
  have key : ∀ w, Reduced w → w.length ≤ (X n).1.length + 2 →
      (w.length ≤ H ∨ w.getLast? = (X n).1.getLast?) →
      (E (wmul (br.site B n) w) ↔ ballE H w) := by
    intro w hw hwl hwb
    have hlt : w.length < B - 2 * (K * K) := by omega
    rw [hE]
    unfold EcP
    rw [br.good_iff hp.hB (by omega) hp.hK br.t0 hn hw hlt]
    show _ ↔ w.length ≤ H
    constructor
    · rintro ⟨-, h | h⟩
      · exact h
      · by_contra hc
        rcases br.hregion n hn with h' | h'
        · omega
        · rcases hwb with hwb | hwb
          · exact hc hwb
          · exact h (hwb.trans h')
    · intro h
      exact ⟨br.rad_ok hp hl0 n (by omega), Or.inl h⟩
  apply stepE_congr R (X n).1 s
  · intro c
    apply key _ (reduced_mv hy c)
    · rcases length_mv (X n).1 c with h | h <;> omega
    · exact (near_branch (by omega) hyH c).1
  · intro c c'
    apply key _ (reduced_mv (reduced_mv hy c) c')
    · rcases length_mv (X n).1 c with h | h <;> rcases length_mv (mv (X n).1 c) c' with h' | h' <;>
        omega
    · exact (near_branch (by omega) hyH c).2 c'

theorem BallRun.ins_rho {S : Type} {R : Robot S} {X : ℕ → Node × S} {H K : ℕ} {ℓ0 : Node}
    (br : BallRun R X H K ℓ0) {B : ℕ} (hB : K.factorial ∣ B) {n : ℕ} (hI : br.Ins (n + 1)) :
    Reduced (br.rho (n + 1)) ∧ CycRed (br.rho (n + 1)) ∧ (br.rho (n + 1)).length ≤ K ∧
      B / (br.rho (n + 1)).length * (br.rho (n + 1)).length = B ∧
      (br.rho (n + 1)).head? = br.brS n ∧ (br.rho (n + 1)).getLast? = br.brS (n + 1) := by
  have hc : CycRed (br.rho (n + 1)) := br.hcyc _ hI
  have hl : (br.rho (n + 1)).length ≤ K :=
    (br.hnear _ hI (br.per (n + 1)) le_rfl).trans (br.hper _ hI).2.1
  have hpos : 0 < (br.rho (n + 1)).length := by have := hc.1; omega
  refine ⟨br.hred _, hc, hl, Nat.div_mul_cancel ((Nat.dvd_factorial hpos hl).trans hB), ?_, ?_⟩
  · have := br.hhead _ hI
    rwa [Nat.add_sub_cancel] at this
  · exact (br.hbrI n hI).symm

/-- The first half of a block, seen from the site it leaves, is in the second tree. -/
theorem BallRun.corr_good {S : Type} {R : Robot S} {X : ℕ → Node × S} {H K : ℕ} {ℓ0 : Node}
    (br : BallRun R X H K ℓ0) {B Rad : ℕ} (hp : DiksPar K H B Rad) {n : ℕ}
    (hI : br.Ins (n + 1)) (hn : n ≤ br.t0) {q : ℕ}
    (hq : 2 * q ≤ B / (br.rho (n + 1)).length) {w : Node} (_hw : Reduced w)
    (hwl : w.length ≤ B / 4 + K + 2)
    (hloc : w.length < q * (br.rho (n + 1)).length ∨
      q * (br.rho (n + 1)).length + w.length ≤ H) :
    GoodS H br.t0 (br.site B) br.brS
      (wmul (br.site B n) (wmul (wpow (br.rho (n + 1)) q) w)) := by
  obtain ⟨hρ, hc, -, hM, hh, -⟩ := br.ins_rho hp.hB hI
  generalize br.rho (n + 1) = ρ at hρ hc hM hh hq hloc ⊢
  have hqB : 2 * (q * ρ.length) ≤ B := by
    have := Nat.mul_le_mul_right ρ.length hq
    rw [hM, Nat.mul_assoc] at this
    exact this
  have hlen := length_wpow_cyc hρ hc q
  have hwm := length_wmul_le (wpow ρ q) w
  have hBig := hp.hBig
  rw [br.good_iff hp.hB (by omega) hp.hK br.t0 hn (reduced_wmul (reduced_wpow hρ q) w)
    (by omega)]
  rcases hloc with h | h
  · right
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · subst h0
        simp at h
      · exact ⟨q - 1, by omega⟩
    rw [getLast?_wmul_short (reduced_wpow hρ _) w (by rw [hlen]; exact h),
      getLast?_wpow_cyc hρ hc]
    intro e
    exact hc.2 (hh.trans e.symm)
  · left
    omega

/-- The second half of a block, seen from the site it reaches, is in the second tree. -/
theorem BallRun.corr_good' {S : Type} {R : Robot S} {X : ℕ → Node × S} {H K : ℕ} {ℓ0 : Node}
    (br : BallRun R X H K ℓ0) {B Rad : ℕ} (hp : DiksPar K H B Rad) {n : ℕ}
    (hI : br.Ins (n + 1)) (hn : n + 1 ≤ br.t0) {q : ℕ}
    (hq : 2 * q ≤ B / (br.rho (n + 1)).length) {w : Node} (_hw : Reduced w)
    (hwl : w.length ≤ B / 4 + K + 2)
    (hloc : w.length < q * (br.rho (n + 1)).length ∨
      q * (br.rho (n + 1)).length + w.length ≤ H) :
    GoodS H br.t0 (br.site B) br.brS
      (wmul (br.site B (n + 1)) (wmul (wpow (winv (br.rho (n + 1))) q) w)) := by
  obtain ⟨hρ, hc, -, hM, hh, hl⟩ := br.ins_rho hp.hB hI
  generalize br.rho (n + 1) = ρ at hρ hc hM hh hl hq hloc ⊢
  have hρ' := reduced_winv hρ
  have hc' := cycRed_winv hc
  have hqB : 2 * (q * ρ.length) ≤ B := by
    have := Nat.mul_le_mul_right ρ.length hq
    rw [hM, Nat.mul_assoc] at this
    exact this
  have hlen := length_wpow_cyc hρ' hc' q
  rw [length_winv] at hlen
  have hwm := length_wmul_le (wpow (winv ρ) q) w
  have hBig := hp.hBig
  rw [br.good_iff hp.hB (by omega) hp.hK br.t0 hn (reduced_wmul (reduced_wpow hρ' q) w)
    (by omega)]
  rcases hloc with h | h
  · right
    obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := by
      rcases Nat.eq_zero_or_pos q with h0 | h0
      · subst h0
        simp at h
      · exact ⟨q - 1, by omega⟩
    rw [getLast?_wmul_short (reduced_wpow hρ' _) w (by rw [hlen]; exact h),
      getLast?_wpow_cyc hρ' hc']
    unfold winv
    rw [List.getLast?_reverse]
    intro e
    exact hc.2 (e.trans hl.symm)
  · left
    omega

/-- **Along a block the second tree is full.** -/
theorem BallRun.corridor_full {S : Type} {R : Robot S} {X : ℕ → Node × S} {H K : ℕ}
    {ℓ0 : Node} (br : BallRun R X H K ℓ0) {B Rad : ℕ} (hp : DiksPar K H B Rad)
    (hl0 : ℓ0.length = H) {E : Node → Prop} [DecidablePred E]
    (hE : ∀ y, E y ↔ EcP H br.t0 Rad (br.site B) br.brS ℓ0 y) {n : ℕ} (hI : br.Ins (n + 1))
    (hn1 : n + 1 ≤ br.t0) {q : ℕ} (hq : q ≤ B / (br.rho (n + 1)).length) {w : Node}
    (hw : Reduced w) (hwl : w.length ≤ K + 2) :
    E (wmul (br.site B n) (wmul (wpow (br.rho (n + 1)) q) w)) := by
  obtain ⟨hρ, hc, hlK, hM, -, -⟩ := br.ins_rho hp.hB hI
  have hBig := hp.hBig
  have hHK := hp.hH
  rw [hE]
  refine ⟨br.rad_ok hp hl0 n ?_, ?_⟩
  · have h1 := length_wmul_le (wpow (br.rho (n + 1)) q) w
    have h2 := length_wpow_cyc hρ hc q
    have h3 : q * (br.rho (n + 1)).length ≤ B := by
      have := Nat.mul_le_mul_right (br.rho (n + 1)).length hq
      rwa [hM] at this
    omega
  · rcases Nat.lt_or_ge (B / (br.rho (n + 1)).length) (2 * q) with h2q | h2q
    · obtain ⟨q', hq'⟩ : ∃ q', B / (br.rho (n + 1)).length = q + q' :=
        ⟨B / (br.rho (n + 1)).length - q, by omega⟩
      have hid : wmul (br.site B n) (wmul (wpow (br.rho (n + 1)) q) w) =
          wmul (br.site B (n + 1)) (wmul (wpow (winv (br.rho (n + 1))) q') w) := by
        rw [br.site_ins B hI]
        show _ = wmul (wmul (br.site B n)
          (wpow (br.rho (n + 1)) (B / (br.rho (n + 1)).length))) _
        rw [hq', wpow_add hρ, ← winv_wpow_cyc hρ hc,
          wmul_assoc (br.reduced_site B n) (reduced_wmul (reduced_wpow hρ q) _),
          wmul_assoc (reduced_wpow hρ q) (reduced_wpow hρ q'),
          wmul_cancel' (reduced_wpow hρ q') hw]
      rw [hid]
      apply br.corr_good' hp hI hn1 (by omega) hw (by omega)
      by_cases h : w.length < q' * (br.rho (n + 1)).length
      · exact Or.inl h
      · right
        omega
    · apply br.corr_good hp hI (by omega) h2q hw (by omega)
      by_cases h : w.length < q * (br.rho (n + 1)).length
      · exact Or.inl h
      · right
        omega

/-- One step of a run in a translate of an environment. -/
theorem runE_sim {S : Type} (R : Robot S) (E : Node → Prop) [DecidablePred E] (x0 : Node × S)
    (k : ℕ) {u y : Node} (hu : Reduced u) (hy : Reduced y) {s : S}
    (hk : runE R E x0 k = (wmul u y, s)) {E' : Node → Prop} [DecidablePred E']
    (hstep : stepE R (fun z => E (wmul u z)) (y, s) = stepE R E' (y, s)) {y' : Node} {s' : S}
    (h' : stepE R E' (y, s) = some (y', s')) :
    runE R E x0 (k + 1) = (wmul u y', s') := by
  show (stepE R E (runE R E x0 k)).getD (runE R E x0 k) = _
  rw [hk, stepE_trans R E hu hy s, hstep, h']
  rfl

/-- **Along a block the robot repeats its period**, from one site to the next. -/
theorem BallRun.corridor_run {S : Type} {R : Robot S} {X : ℕ → Node × S} {H K : ℕ}
    {ℓ0 : Node} (br : BallRun R X H K ℓ0) {B Rad : ℕ} (hp : DiksPar K H B Rad)
    (hl0 : ℓ0.length = H) {E : Node → Prop} [DecidablePred E]
    (hE : ∀ y, E y ↔ EcP H br.t0 Rad (br.site B) br.brS ℓ0 y) {n : ℕ} (hI : br.Ins (n + 1))
    (hn1 : n + 1 ≤ br.t0) {x0 : Node × S} {k0 : ℕ}
    (hk0 : runE R E x0 k0 = (br.site B n, (X (n + 1)).2)) :
    ∀ q ≤ B / (br.rho (n + 1)).length, runE R E x0 (k0 + q * br.per (n + 1)) =
      (wmul (br.site B n) (wpow (br.rho (n + 1)) q), (X (n + 1)).2) := by
  obtain ⟨hρ, hc, hlK, hM, -, -⟩ := br.ins_rho hp.hB hI
  have hsn := br.reduced_site B n
  have hX1 : (X (n + 1)).1 = [] := (br.hpos _ hI).1
  obtain ⟨hp1, hpK, hpt⟩ := br.hper _ hI
  intro q
  induction q with
  | zero =>
    intro _
    rw [Nat.zero_mul, Nat.add_zero, hk0]
    rfl
  | succ q ih =>
    intro hq
    have ihq := ih (by omega)
    have hu := reduced_wmul hsn (wpow (br.rho (n + 1)) q)
    have inner : ∀ t ≤ br.per (n + 1), runE R E x0 (k0 + q * br.per (n + 1) + t) =
        (wmul (wmul (br.site B n) (wpow (br.rho (n + 1)) q)) (X (n + 1 + t)).1,
          (X (n + 1 + t)).2) := by
      intro t
      induction t with
      | zero =>
        intro _
        rw [Nat.add_zero, Nat.add_zero, ihq, hX1]
        rfl
      | succ t iht =>
        intro ht
        have hk := iht (by omega)
        have hyl : (X (n + 1 + t)).1.length ≤ t := br.hnear _ hI t (by omega)
        have hEu : ∀ w, Reduced w → w.length ≤ K + 2 →
            E (wmul (wmul (br.site B n) (wpow (br.rho (n + 1)) q)) w) := by
          intro w hw hwl
          rw [wmul_assoc hsn (reduced_wpow hρ q)]
          exact br.corridor_full hp hl0 hE hI hn1 (by omega) hw hwl
        have hy := br.hred (n + 1 + t)
        have hstd1 : lookE (fun z => E (wmul (wmul (br.site B n) (wpow (br.rho (n + 1)) q)) z))
            (X (n + 1 + t)).1 = stdV := by
          apply lookE_std
          intro c
          refine ⟨hEu _ (reduced_mv hy c) ?_, ?_⟩
          · rcases length_mv (X (n + 1 + t)).1 c with h | h <;> omega
          · rw [degE_eq_three (fun c' => hEu _ (reduced_mv (reduced_mv hy c) c') (by
              rcases length_mv (X (n + 1 + t)).1 c with h | h <;>
                rcases length_mv (mv (X (n + 1 + t)).1 c) c' with h' | h' <;> omega))]
            omega
        have hstd2 : lookE (ballE H) (X (n + 1 + t)).1 = stdV := br.hstd _ hI t (by omega)
        have hmv := br.hmove (n + 1 + t) (by omega)
        have := runE_sim R E x0 (k0 + q * br.per (n + 1) + t) hu hy hk (E' := ballE H)
          (by rw [stepE_std R _ hstd1, stepE_std R _ hstd2])
          (y' := (X (n + 1 + t + 1)).1) (s' := (X (n + 1 + t + 1)).2) hmv
        rw [show k0 + q * br.per (n + 1) + (t + 1) = k0 + q * br.per (n + 1) + t + 1 by omega,
          show n + 1 + (t + 1) = n + 1 + t + 1 by omega]
        exact this
    have hfin := inner (br.per (n + 1)) le_rfl
    rw [br.hst _ hI] at hfin
    rw [show k0 + (q + 1) * br.per (n + 1) = k0 + q * br.per (n + 1) + br.per (n + 1) by ring,
      hfin]
    show (wmul (wmul (br.site B n) (wpow (br.rho (n + 1)) q)) (br.rho (n + 1)), _) = _
    rw [wmul_assoc hsn (reduced_wpow hρ q)]
    rfl

open Classical in
/-- The time in the second tree at which the robot is where it is in the ball at time `n`. -/
noncomputable def BallRun.tau {S : Type} {R : Robot S} {X : ℕ → Node × S} {H K : ℕ}
    {ℓ0 : Node} (br : BallRun R X H K ℓ0) (B : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => BallRun.tau br B n + 1 +
      if br.Ins (n + 1) then B / (br.rho (n + 1)).length * br.per (n + 1) else 0

theorem BallRun.tau_ins {S : Type} {R : Robot S} {X : ℕ → Node × S} {H K : ℕ} {ℓ0 : Node}
    (br : BallRun R X H K ℓ0) (B : ℕ) {n : ℕ} (h : br.Ins (n + 1)) :
    br.tau B (n + 1) = br.tau B n + 1 + B / (br.rho (n + 1)).length * br.per (n + 1) := by
  simp only [BallRun.tau, h, ↓reduceIte]

theorem BallRun.tau_not {S : Type} {R : Robot S} {X : ℕ → Node × S} {H K : ℕ} {ℓ0 : Node}
    (br : BallRun R X H K ℓ0) (B : ℕ) {n : ℕ} (h : ¬ br.Ins (n + 1)) :
    br.tau B (n + 1) = br.tau B n + 1 := by
  simp only [BallRun.tau, h, ↓reduceIte, Nat.add_zero]

theorem BallRun.tau_le {S : Type} {R : Robot S} {X : ℕ → Node × S} {H K : ℕ} {ℓ0 : Node}
    (br : BallRun R X H K ℓ0) (B n : ℕ) : br.tau B n ≤ n + K * (B * K) := by
  classical
  have key : ∀ n, br.tau B n ≤ n + ((Finset.range (n + 1)).filter br.Ins).card * (B * K) := by
    intro n
    induction n with
    | zero => simp [BallRun.tau]
    | succ n ih =>
      rw [Finset.range_add_one, Finset.filter_insert]
      by_cases h : br.Ins (n + 1)
      · rw [ite_eq_left h, Finset.card_insert_of_notMem (by simp), br.tau_ins B h]
        have h1 : B / (br.rho (n + 1)).length * br.per (n + 1) ≤ B * K :=
          Nat.mul_le_mul (Nat.div_le_self _ _) (br.hper _ h).2.1
        rw [Nat.succ_mul]
        omega
      · rw [ite_eq_right h, br.tau_not B h]
        omega
  have hc := br.hcard ((Finset.range (n + 1)).filter br.Ins)
    (fun θ hθ => (Finset.mem_filter.mp hθ).2)
  have h1 := key n
  have h2 := Nat.mul_le_mul_right (B * K) hc
  omega

/-- **The run in the second tree follows the run in the ball.** -/
theorem BallRun.main_run {S : Type} {R : Robot S} {X : ℕ → Node × S} {H K : ℕ} {ℓ0 : Node}
    (br : BallRun R X H K ℓ0) {B Rad : ℕ} (hp : DiksPar K H B Rad) (hl0 : ℓ0.length = H)
    (hball : ∀ n, (X n).1.length ≤ H) {E : Node → Prop} [DecidablePred E]
    (hE : ∀ y, E y ↔ EcP H br.t0 Rad (br.site B) br.brS ℓ0 y) :
    ∀ n ≤ br.t0, runE R E (ℓ0, R.init) (br.tau B n) = (wmul (br.site B n) (X n).1, (X n).2) := by
  intro n
  induction n with
  | zero =>
    intro _
    have h0 := br.hX0
    have hl0r : Reduced ℓ0 := by have := br.hred 0; rw [h0] at this; exact this
    show (ℓ0, R.init) = (wmul [] (X 0).1, (X 0).2)
    rw [h0, wmul_nil_left hl0r]
  | succ n ih =>
    intro hn1
    have hk := ih (by omega)
    have hstep1 := runE_sim R E (ℓ0, R.init) (br.tau B n) (br.reduced_site B n) (br.hred n) hk
      (E' := ballE H) (br.frame_view hp hl0 hball hE (by omega) _)
      (y' := (X (n + 1)).1) (s' := (X (n + 1)).2) (br.hmove n (by omega))
    by_cases hI : br.Ins (n + 1)
    · rw [br.tau_ins B hI]
      have hX1 : (X (n + 1)).1 = [] := (br.hpos _ hI).1
      rw [hX1, wmul_nil] at hstep1
      have := br.corridor_run hp hl0 hE hI hn1 hstep1 (B / (br.rho (n + 1)).length) le_rfl
      rw [this, br.site_ins B hI, hX1, wmul_nil]
      rfl
    · rw [br.tau_not B hI, br.site_not B hI]
      exact hstep1

/-- **The robot stops in the second tree.** -/
theorem BallRun.main_stop {S : Type} {R : Robot S} {X : ℕ → Node × S} {H K : ℕ} {ℓ0 : Node}
    (br : BallRun R X H K ℓ0) {B Rad : ℕ} (hp : DiksPar K H B Rad) (hl0 : ℓ0.length = H)
    (hball : ∀ n, (X n).1.length ≤ H) {E : Node → Prop} [DecidablePred E]
    (hE : ∀ y, E y ↔ EcP H br.t0 Rad (br.site B) br.brS ℓ0 y) :
    stepE R E (runE R E (ℓ0, R.init) (br.tau B br.t0)) = none := by
  rw [br.main_run hp hl0 hball hE br.t0 le_rfl, stepE_trans R E (br.reduced_site B _) (br.hred _),
    br.frame_view hp hl0 hball hE le_rfl]
  have := br.hstop
  show Option.map _ (stepE R (ballE H) (X br.t0)) = none
  rw [this]
  rfl

/-- **The robot fails on the second tree**: from a halting run on the ball, a proper tree of size
at least `2 ^ (B / 4)` and at most `4 ^ Rad` that the robot does not explore. -/
theorem BallRun.fails {S : Type} [Fintype S] {R : Robot S} {X : ℕ → Node × S} {H : ℕ}
    {ℓ0 : Node} (br : BallRun R X H (Fintype.card S) ℓ0) {B Rad : ℕ}
    (hp : DiksPar (Fintype.card S) H B Rad) (hl0 : ℓ0.length = H)
    (hball : ∀ n, (X n).1.length ≤ H)
    (hcount : br.t0 + Fintype.card S * (B * Fintype.card S) + 1 < 2 ^ (B / 4)) :
    ∃ T : ProperTree, T.isLeaf [] = true ∧ 2 ^ (B / 4) ≤ T.nodes.card ∧
      T.nodes.card ≤ 4 ^ Rad ∧ ¬ R.ExploresStops T := by
  classical
  have hBig := hp.hBig
  have hHK := hp.hH
  have hRad := hp.hRad
  have hl0r : Reduced ℓ0 := by have := br.hred 0; rw [br.hX0] at this; exact this
  have hBc : 2 * (Fintype.card S * Fintype.card S) < B := by omega
  have hs0 : br.site B 0 = [] := rfl
  have h0 : GoodS H br.t0 (br.site B) br.brS ℓ0 := by
    have := (br.good_iff hp.hB hBc hp.hK br.t0 (Nat.zero_le _) hl0r (by omega)).mpr
      (Or.inl hl0.le)
    rwa [hs0, wmul_nil_left hl0r] at this
  have hroot : ∃ a, ∀ c, GoodS H br.t0 (br.site B) br.brS (mv ℓ0 c) ↔ c = a := by
    obtain ⟨a, t, hat⟩ : ∃ a t, ℓ0 = a :: t := by
      cases h : ℓ0 with
      | nil => rw [h] at hl0; simp at hl0; omega
      | cons a t => exact ⟨a, t, rfl⟩
    refine ⟨a, fun c => ?_⟩
    have hmr := reduced_mv hl0r c
    have hml : (mv ℓ0 c).length ≤ H + 1 := by rcases length_mv ℓ0 c with h | h <;> omega
    have := br.good_iff hp.hB hBc hp.hK br.t0 (Nat.zero_le _) hmr (by omega)
    rw [hs0, wmul_nil_left hmr, br.hbr0] at this
    rw [this]
    have htl : t.length + 1 = H := by rw [hat] at hl0; simpa using hl0
    constructor
    · intro h
      by_contra hca
      have e : mv ℓ0 c = c :: ℓ0 := by rw [hat]; simp [mv, Ne.symm hca]
      rw [e] at h
      rcases h with h | h
      · simp only [List.length_cons] at h
        omega
      · exact h (getLast?_append_ne (L := [c]) (by rw [hat]; simp))
    · intro hca
      left
      rw [hca, hat]
      simp [mv]
      omega
  have hR : 1 ≤ Rad := by omega
  have hH1 : 1 ≤ H := by omega
  set T := primeTree H br.t0 Rad (br.site B) br.brS ℓ0 (br.reduced_site B) hl0r hH1 hR h0 hroot
    with hTdef
  let E : Node → Prop := EcP H br.t0 Rad (br.site B) br.brS ℓ0
  have hE : ∀ y, E y ↔ EcP H br.t0 Rad (br.site B) br.brS ℓ0 y := fun _ => Iff.rfl
  have hT : ∀ z, Reduced z → (z ∈ T.nodes ↔ E (wmul ℓ0 z)) := by
    intro z hz
    show z ∈ primeNodes H br.t0 Rad (br.site B) br.brS ℓ0 ↔ _
    rw [mem_primeNodes hz]
    show _ ↔ (wrel ℓ0 (wmul ℓ0 z)).length ≤ Rad ∧ _
    rw [wrel_wmul hl0r hz]
  have hlow : 2 ^ (B / 4) ≤ T.nodes.card := by
    obtain ⟨θ1, hθ1⟩ := br.hex
    obtain ⟨n1, rfl⟩ : ∃ n1, θ1 = n1 + 1 := ⟨θ1 - 1, by have := (br.hpos _ hθ1).2; omega⟩
    obtain ⟨hρ, hc, hlK, hM, -, -⟩ := br.ins_rho hp.hB hθ1
    have hn1 : n1 + 1 ≤ br.t0 := by have := (br.hper _ hθ1).2.2; omega
    have hq0M : 2 * (B / (br.rho (n1 + 1)).length / 2) ≤ B / (br.rho (n1 + 1)).length := by
      omega
    generalize hq0 : B / (br.rho (n1 + 1)).length / 2 = q0 at hq0M
    have hq0' : B ≤ 2 * (q0 * (br.rho (n1 + 1)).length) + (br.rho (n1 + 1)).length := by
      have h1 : B / (br.rho (n1 + 1)).length ≤ 2 * q0 + 1 := by omega
      have := Nat.mul_le_mul_right (br.rho (n1 + 1)).length h1
      rw [hM] at this
      calc B ≤ (2 * q0 + 1) * (br.rho (n1 + 1)).length := this
        _ = 2 * (q0 * (br.rho (n1 + 1)).length) + (br.rho (n1 + 1)).length := by ring
    have hqB : 2 * (q0 * (br.rho (n1 + 1)).length) ≤ B := by
      have := Nat.mul_le_mul_right (br.rho (n1 + 1)).length hq0M
      rw [hM, Nat.mul_assoc] at this
      exact this
    have hMr : Reduced (wmul (br.site B n1) (wpow (br.rho (n1 + 1)) q0)) :=
      reduced_wmul (br.reduced_site B n1) _
    have hP := reduced_wrel hl0r (wmul (br.site B n1) (wpow (br.rho (n1 + 1)) q0))
    apply two_pow_le_card hP (B / 4) T.nodes
    intro z hz hzl
    rw [hT _ (reduced_wmul hP z), ← wmul_assoc hl0r hP, wmul_wrel hl0r hMr,
      wmul_assoc (br.reduced_site B n1) (reduced_wpow hρ q0), hE]
    refine ⟨br.rad_ok hp hl0 n1 ?_, br.corr_good hp hθ1 (by omega) hq0M hz (by omega) ?_⟩
    · have h1 := length_wmul_le (wpow (br.rho (n1 + 1)) q0) z
      have h2 := length_wpow_cyc hρ hc q0
      omega
    · left
      omega
  have hup : T.nodes.card ≤ 4 ^ Rad := by
    show (primeNodes H br.t0 Rad (br.site B) br.brS ℓ0).card ≤ _
    unfold primeNodes
    exact (Finset.card_filter_le _ _).trans (card_wordsUpTo _)
  refine ⟨T, primeTree_isLeaf (br.reduced_site B) hl0r hH1 hR h0 hroot, hlow, hup, ?_⟩
  rintro ⟨t, -, hall⟩
  have hstopE := br.main_stop hp hl0 hball hE
  have hstopT : R.step T (R.conf T (br.tau B br.t0)) = none :=
    (step_transfer R T E hl0r hT (br.tau B br.t0)).mpr hstopE
  have hconst : ∀ k, R.conf T (br.tau B br.t0 + k) = R.conf T (br.tau B br.t0) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      show (R.step T (R.conf T (br.tau B br.t0 + k))).getD (R.conf T (br.tau B br.t0 + k)) = _
      rw [ih, hstopT]
      rfl
  have hsub : T.nodes ⊆ (Finset.range (br.tau B br.t0 + 1)).image (fun u => (R.conf T u).1) := by
    intro g hg
    obtain ⟨u, -, hu⟩ := hall g hg
    rw [Finset.mem_image]
    rcases Nat.lt_or_ge u (br.tau B br.t0 + 1) with h | h
    · exact ⟨u, Finset.mem_range.mpr h, hu⟩
    · refine ⟨br.tau B br.t0, Finset.mem_range.mpr (by omega), ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, u = br.tau B br.t0 + k := ⟨u - br.tau B br.t0, by omega⟩
      rw [hconst] at hu
      exact hu
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_image_le (s := Finset.range (br.tau B br.t0 + 1))
    (f := fun u => (R.conf T u).1)
  rw [Finset.card_range] at h2
  have h3 := br.tau_le B br.t0
  omega

/-! ## Helpers, §I. The run on the ball; the parameters -/

theorem leafColE_mem {E : Node → Prop} [DecidablePred E] {y : Node} (h : ∃ c, E (mv y c)) :
    E (mv y (leafColE E y)) := by
  unfold leafColE
  by_cases h0 : E (mv y 0)
  · rw [ite_eq_left h0]; exact h0
  · rw [ite_eq_right h0]
    by_cases h1 : E (mv y 1)
    · rw [ite_eq_left h1]; exact h1
    · rw [ite_eq_right h1]
      obtain ⟨c, hc⟩ := h
      fin_cases c
      · exact absurd hc h0
      · exact absurd hc h1
      · exact hc

/-- A step in the ball stays in the ball. -/
theorem stepE_ball {S : Type} (R : Robot S) {H : ℕ} (hH : 1 ≤ H) {x x' : Node × S}
    (hx : Reduced x.1) (hxl : x.1.length ≤ H) (h : stepE R (ballE H) x = some x') :
    x'.1.length ≤ H := by
  unfold stepE at h
  cases hact : R.act x.2 (lookE (ballE H) x.1) with
  | none => rw [hact] at h; simp at h
  | some c =>
    rw [hact] at h
    simp only [Option.some.injEq] at h
    subst h
    show (mv x.1 (if degE (ballE H) x.1 = 1 then leafColE (ballE H) x.1 else c)).length ≤ H
    by_cases hd : degE (ballE H) x.1 = 1
    · rw [ite_eq_left hd]
      apply leafColE_mem (E := ballE H)
      unfold degE at hd
      have : 0 < (Finset.univ.filter (fun c => ballE H (mv x.1 c))).card := by omega
      obtain ⟨c', hc'⟩ := Finset.card_pos.mp this
      exact ⟨c', (Finset.mem_filter.mp hc').2⟩
    · rw [ite_eq_right hd]
      have hlt : x.1.length < H := by
        by_contra hge
        exact hd (degE_ball_eq hx (by omega) hH)
      rcases length_mv x.1 c with h | h <;> omega

/-- The run in the ball stays in the ball. -/
theorem runE_ball {S : Type} (R : Robot S) {H : ℕ} (hH : 1 ≤ H) {x0 : Node × S}
    (hx0 : Reduced x0.1) (hx0l : x0.1.length ≤ H) : ∀ n, (runE R (ballE H) x0 n).1.length ≤ H
  | 0 => hx0l
  | n + 1 => by
    show ((stepE R (ballE H) (runE R (ballE H) x0 n)).getD (runE R (ballE H) x0 n)).1.length ≤ H
    have ih := runE_ball R hH hx0 hx0l n
    have hr := reduced_runE R (ballE H) hx0 n
    cases h : stepE R (ballE H) (runE R (ballE H) x0 n) with
    | none => exact ih
    | some x' => exact stepE_ball R hH hr ih h

/-- **The run on the ball**, when the robot explores the ball and stops: it halts at a time `t0`,
before which its configurations are distinct, after visiting every node. -/
theorem ball_setup {S : Type} [Fintype S] (R : Robot S) {H : ℕ} (hH1 : 1 ≤ H) {ℓ0 : Node}
    (hℓ : Reduced ℓ0) (hlen : ℓ0.length = H)
    (hexp : R.ExploresStops (ballTree H hH1 ℓ0 hℓ hlen)) :
    ∃ t0, RunHyp R (runE R (ballE H) (ℓ0, R.init)) H t0 ∧
      stepE R (ballE H) (runE R (ballE H) (ℓ0, R.init) t0) = none ∧
      (∀ n < t0, stepE R (ballE H) (runE R (ballE H) (ℓ0, R.init) n) =
        some (runE R (ballE H) (ℓ0, R.init) (n + 1))) ∧
      (∀ Y, Reduced Y → Y.length ≤ H → ∃ u ≤ t0, (runE R (ballE H) (ℓ0, R.init) u).1 = Y) := by
  set X := runE R (ballE H) (ℓ0, R.init) with hXdef
  have hred : ∀ n, Reduced (X n).1 := fun n => reduced_runE R (ballE H) (x0 := (ℓ0, R.init)) hℓ n
  have hT : ∀ z, Reduced z → (z ∈ (ballTree H hH1 ℓ0 hℓ hlen).nodes ↔ ballE H (wmul ℓ0 z)) :=
    fun z hz => mem_ballTree hz
  have hnext : ∀ n, X (n + 1) = (stepE R (ballE H) (X n)).getD (X n) := fun n => rfl
  obtain ⟨t, hst, hall⟩ := hexp
  have hex : ∃ t, stepE R (ballE H) (X t) = none :=
    ⟨t, (step_transfer R _ (ballE H) hℓ hT t).mp hst⟩
  classical
  obtain ⟨t0, ht0, hmin⟩ : ∃ t0, stepE R (ballE H) (X t0) = none ∧
      ∀ n < t0, stepE R (ballE H) (X n) ≠ none :=
    ⟨Nat.find hex, Nat.find_spec hex, fun n hn => Nat.find_min hex hn⟩
  have hmove : ∀ n < t0, stepE R (ballE H) (X n) = some (X (n + 1)) := by
    intro n hn
    rw [hnext n]
    cases h : stepE R (ballE H) (X n) with
    | none => exact absurd h (hmin n hn)
    | some y => rfl
  have hstable : ∀ k, X (t0 + k) = X t0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [← Nat.add_assoc, hnext, ih, ht0]; rfl
  have hvis : ∀ Y, Reduced Y → Y.length ≤ H → ∃ u ≤ t0, (X u).1 = Y := by
    intro Y hY hYl
    have hg : wrel ℓ0 Y ∈ (ballTree H hH1 ℓ0 hℓ hlen).nodes := by
      rw [hT _ (reduced_wrel hℓ Y)]
      show (wmul ℓ0 (wrel ℓ0 Y)).length ≤ H
      rw [wmul_wrel hℓ hY]
      exact hYl
    obtain ⟨u, -, hu⟩ := hall _ hg
    rw [conf_transfer R _ (ballE H) hℓ hT u] at hu
    have hXu : (X u).1 = Y := wrel_inj hℓ (hred u) hY hu
    rcases Nat.lt_or_ge u t0 with h | h
    · exact ⟨u, h.le, hXu⟩
    · refine ⟨t0, le_rfl, ?_⟩
      obtain ⟨k, rfl⟩ : ∃ k, u = t0 + k := ⟨u - t0, by omega⟩
      rw [hstable] at hXu
      exact hXu
  refine ⟨t0, ⟨hred, ?_, ?_, ?_⟩, ht0, hmove, hvis⟩
  · intro n
    rw [hnext n]
    cases h : stepE R (ballE H) (X n) with
    | none => right; rfl
    | some y => left; exact stepE_some h
  · intro n hn hdeep
    have hy := hred n
    have hstd : lookE (ballE H) (X n).1 = stdV := by
      apply lookE_std
      intro c
      have hl : (mv (X n).1 c).length < H := by
        rcases length_mv (X n).1 c with h | h <;> omega
      refine ⟨hl.le, ?_⟩
      rw [degE_ball_lt hl]
      omega
    refine ⟨hstd, ?_⟩
    have h1 : stepE R (ballE H) ((X n).1, (X n).2) = some (X (n + 1)) := hmove n hn
    rw [stepE_std R _ hstd] at h1
    cases hact : R.act (X n).2 stdV with
    | none => rw [hact] at h1; simp at h1
    | some c =>
      rw [hact] at h1
      simp only [Option.map_some, Option.some.injEq] at h1
      rw [← h1]
      unfold gG gC
      rw [hact]
      rfl
  · intro a b hab hb heq
    have hshift : ∀ j, X (a + j) = X (b + j) := by
      intro j
      induction j with
      | zero => exact heq
      | succ j ih => rw [← Nat.add_assoc, ← Nat.add_assoc, hnext (a + j), hnext (b + j), ih]
    have h1 := hshift (t0 - b)
    rw [show b + (t0 - b) = t0 by omega] at h1
    exact hmin (a + (t0 - b)) (by omega) (by rw [h1]; exact ht0)

/-- The halting time is at most the number of configurations in the ball. -/
theorem t0_bound {S : Type} [Fintype S] {R : Robot S} {X : ℕ → Node × S} {H t0 : ℕ}
    (hX : RunHyp R X H t0) (hball : ∀ n, (X n).1.length ≤ H) :
    t0 + 1 ≤ 4 ^ H * Fintype.card S := by
  classical
  have h := Finset.card_le_card_of_injOn (s := Finset.range (t0 + 1))
    (t := (wordsUpTo H) ×ˢ (Finset.univ : Finset S)) X
    (fun n _ => Finset.mem_product.mpr ⟨mem_wordsUpTo _ _ (hX.red n) (hball n),
      Finset.mem_univ _⟩)
    (by
      intro a ha b hb hab
      by_contra hne
      have ha' := Finset.mem_range.mp ha
      have hb' := Finset.mem_range.mp hb
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact hX.dist a b h (by omega) hab
      · exact hX.dist b a h (by omega) hab.symm)
  rw [Finset.card_range, Finset.card_product, Finset.card_univ] at h
  exact h.trans (Nat.mul_le_mul_right _ (card_wordsUpTo H))

theorem getLast_buildW (f : ℕ → Bool) :
    ∀ n, (buildW f (n + 1)).getLast? = some (pickC [] (f 0))
  | 0 => rfl
  | n + 1 => by
    show (pickC (buildW f (n + 1)) (f (n + 1)) :: buildW f (n + 1)).getLast? = _
    rw [← getLast_buildW f n]
    have hne : buildW f (n + 1) ≠ [] := by
      intro h
      have := length_buildW f (n + 1)
      rw [h] at this
      simp at this
    exact getLast?_append_ne (L := [_]) hne

theorem two_mul_le_two_pow : ∀ z : ℕ, 2 * z ≤ 2 ^ z
  | 0 => by norm_num
  | 1 => by norm_num
  | z + 2 => by
    have := two_mul_le_two_pow (z + 1)
    rw [pow_succ]
    omega

/-- The count: the steps in the second tree are fewer than its nodes around a block. -/
theorem count_bound (H K y : ℕ) (hy : 2 * H + 4 * K + 8 ≤ y) :
    4 ^ H * K + 4 * (K * K) * y < 2 ^ y := by
  have hK1 : K < 2 ^ K := Nat.lt_two_pow_self
  have hKK : K * K < 2 ^ (2 * K) := by
    rw [two_mul, pow_add]
    exact Nat.mul_lt_mul'' hK1 hK1
  have hB : 4 ^ H * K ≤ 2 ^ (y - 1) := by
    calc 4 ^ H * K ≤ 4 ^ H * 2 ^ K := Nat.mul_le_mul_left _ hK1.le
      _ = 2 ^ (2 * H + K) := by rw [pow_add, pow_mul]; norm_num
      _ ≤ 2 ^ (y - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hA : 4 * (K * K) * y < 2 ^ (y - 1) := by
    have hz := two_mul_le_two_pow (y - 2 * K - 3)
    calc 4 * (K * K) * y < 4 * 2 ^ (2 * K) * y :=
          Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
      _ ≤ 4 * 2 ^ (2 * K) * 2 ^ (y - 2 * K - 3) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 ^ (y - 1) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add, ← pow_add]
          congr 1
          omega
  have : 2 ^ y = 2 ^ (y - 1) + 2 ^ (y - 1) := by
    rw [← two_mul, ← pow_succ']
    congr 1
    omega
  omega

theorem fact_le_two_pow : ∀ n : ℕ, n.factorial ≤ 2 ^ (n * n)
  | 0 => by simp
  | n + 1 => by
    rw [Nat.factorial_succ]
    have ih := fact_le_two_pow n
    have h1 : n + 1 ≤ 2 ^ (n + 1) := (Nat.lt_two_pow_self (n := n + 1)).le
    calc (n + 1) * n.factorial ≤ 2 ^ (n + 1) * 2 ^ (n * n) := Nat.mul_le_mul h1 ih
      _ = 2 ^ (n + 1 + n * n) := (pow_add 2 (n + 1) (n * n)).symm
      _ ≤ 2 ^ ((n + 1) * (n + 1)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)

theorem n16_bound {N : ℕ} (hN3 : 3 ≤ N) : N * N + 3 * N + 8 ≤ N ^ 16 := by
  have h14 : 9 ≤ N ^ 14 := le_trans (by norm_num) (Nat.pow_le_pow_left hN3 14)
  have e : N ^ 16 = N * N * N ^ 14 := by ring
  rw [e]
  nlinarith [Nat.mul_le_mul_left (N * N) h14, Nat.mul_le_mul hN3 hN3, Nat.mul_le_mul_right N hN3]

/-- The size of the second tree. -/
theorem final_upper {K m N H B : ℕ} (hK : 1 ≤ K) (hN : N = K + m + 2) (hH : H = 2 ^ m + 2 * K + 4)
    (hB : B = 4 * K.factorial * (16 * (2 ^ N * 2 ^ N))) :
    2 * (K * B + 2 * B + 2 * H) ≤ 2 ^ (N ^ 16) := by
  have hN3 : 3 ≤ N := by omega
  have hNP : N < 2 ^ N := Nat.lt_two_pow_self
  have hm : 2 ^ m ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hf : K.factorial ≤ 2 ^ (N * N) :=
    (fact_le_two_pow K).trans (Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul (by omega) (by omega)))
  have hBle : B ≤ 2 ^ (N * N + 2 * N + 6) := by
    rw [hB]
    calc 4 * K.factorial * (16 * (2 ^ N * 2 ^ N)) ≤ 4 * 2 ^ (N * N) * (16 * (2 ^ N * 2 ^ N)) := by
          gcongr
      _ = 2 ^ (N * N + 2 * N + 6) := by ring
  have hKP : K + 2 ≤ 2 ^ N := by omega
  have hHle : H ≤ 3 * 2 ^ N := by omega
  calc 2 * (K * B + 2 * B + 2 * H) = 2 * ((K + 2) * B) + 4 * H := by ring
    _ ≤ 2 * (2 ^ N * 2 ^ (N * N + 2 * N + 6)) + 4 * (3 * 2 ^ N) := by gcongr
    _ ≤ 2 ^ (N * N + 3 * N + 8) := by
        have e1 : 2 * (2 ^ N * 2 ^ (N * N + 2 * N + 6)) = 2 ^ (N * N + 3 * N + 7) := by ring
        have e2 : 2 ^ N ≤ 2 ^ (N * N + 3 * N + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have e3 : 2 ^ (N * N + 3 * N + 8) = 2 * 2 ^ (N * N + 3 * N + 7) := by ring
        have e4 : 16 * 2 ^ (N * N + 3 * N + 3) = 2 ^ (N * N + 3 * N + 7) := by ring
        omega
    _ ≤ 2 ^ (N ^ 16) := Nat.pow_le_pow_right (by norm_num) (n16_bound hN3)

/-- **[Diks2004Tree], Theorem 3.2, for abstract robots**: for every robot with `K` states and every
`m` there is a proper tree, of size at least `2 ^ 2 ^ m` and at most `2 ^ 2 ^ ((K + m + 2) ^ 16)`,
whose empty word is a leaf, on which the robot started there does not explore and stop. -/
theorem diks_abstract {S : Type} [Fintype S] [DecidableEq S] (R : Robot S) (m : ℕ) :
    ∃ T : ProperTree, T.isLeaf [] = true ∧ 2 ^ 2 ^ m ≤ T.nodes.card ∧
      T.nodes.card ≤ 2 ^ 2 ^ ((Fintype.card S + m + 2) ^ 16) ∧ ¬ R.ExploresStops T := by
  classical
  have hK : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨R.init⟩
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card S + m + 2 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = 2 ^ m + 2 * Fintype.card S + 4 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 4 * (Fintype.card S).factorial * (16 * (2 ^ N * 2 ^ N)) :=
    ⟨_, rfl⟩
  rw [← hN]
  have hN3 : 3 ≤ N := by omega
  have hKN : Fintype.card S + 2 ≤ N := by omega
  have hNP : N < 2 ^ N := Nat.lt_two_pow_self
  have hP8 : 8 ≤ 2 ^ N := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hN3)
  have hm : 2 ^ m ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hHP : H ≤ 3 * 2 ^ N := by omega
  have hmH : 2 ^ m ≤ H := by omega
  have hHK : 2 * Fintype.card S + 4 ≤ H := by omega
  have hPP : 8 * 2 ^ N ≤ 2 ^ N * 2 ^ N := Nat.mul_le_mul_right _ hP8
  have hf1 : 0 < (Fintype.card S).factorial := Nat.factorial_pos _
  obtain ⟨x, hx⟩ : ∃ x, x = (Fintype.card S).factorial * (16 * (2 ^ N * 2 ^ N)) := ⟨_, rfl⟩
  have hBx : B = 4 * x := by rw [hB, hx, Nat.mul_assoc]
  have hB4 : B / 4 = x := by rw [hBx]; omega
  have hxL : 16 * (2 ^ N * 2 ^ N) ≤ x := by rw [hx]; exact Nat.le_mul_of_pos_left _ hf1
  have hH1 : 1 ≤ H := by omega
  have hN16 := n16_bound hN3
  have hℓ := reduced_buildW (fun _ => true) H
  have hlen := length_buildW (fun _ => true) H
  by_cases hexp : R.ExploresStops (ballTree H hH1 (buildW (fun _ => true) H) hℓ hlen)
  · obtain ⟨t0, hX, hstop, hmove, hvis⟩ := ball_setup R hH1 hℓ hlen hexp
    have hY1b : (buildW (fun _ => false) H).getLast? ≠ (buildW (fun _ => true) H).getLast? := by
      obtain ⟨H', hH'⟩ : ∃ H', H = H' + 1 := ⟨H - 1, by omega⟩
      rw [hH', getLast_buildW, getLast_buildW]
      decide
    obtain ⟨br⟩ := ballRun_exists R _ H t0 (buildW (fun _ => true) H) hX rfl hstop hmove hvis
      (by omega) hlen (buildW (fun _ => false) H) (reduced_buildW _ H) (length_buildW _ H) hY1b
    have hball := runE_ball R hH1 (x0 := (buildW (fun _ => true) H, R.init)) hℓ hlen.le
    have ht : br.t0 = t0 := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have h1 := br.hstop
        rw [hmove _ h] at h1
        exact absurd h1 (by simp)
      · have h1 := br.hmove t0 h
        rw [hstop] at h1
        exact absurd h1 (by simp)
    have htb := t0_bound hX hball
    have hKK : Fintype.card S * Fintype.card S ≤ 2 ^ N * 2 ^ N :=
      Nat.mul_le_mul (by omega) (by omega)
    have hp : DiksPar (Fintype.card S) H B (Fintype.card S * B + 2 * B + 2 * H) :=
      { hK := hK
        hB := by rw [hB]; exact Dvd.dvd.mul_right (Dvd.intro_left 4 rfl) _
        hBig := by omega
        hH := hHK
        hRad := le_rfl }
    have hcK : Fintype.card S * (B * Fintype.card S) =
        4 * (Fintype.card S * Fintype.card S) * x := by rw [hBx]; ring
    have hcb := count_bound H (Fintype.card S) x (by omega)
    obtain ⟨T, hT1, hT2, hT3, hT4⟩ := br.fails hp hlen hball (by rw [ht, hB4]; omega)
    refine ⟨T, hT1, le_trans (Nat.pow_le_pow_right (by norm_num) ?_) hT2, le_trans hT3 ?_, hT4⟩
    · rw [hB4]; omega
    · rw [show (4 : ℕ) ^ (Fintype.card S * B + 2 * B + 2 * H) =
          2 ^ (2 * (Fintype.card S * B + 2 * B + 2 * H)) by rw [pow_mul]; norm_num]
      exact Nat.pow_le_pow_right (by norm_num) (final_upper hK hN hH hB)
  · refine ⟨ballTree H hH1 _ hℓ hlen, ballTree_isLeaf hH1 _ hℓ hlen, ?_, ?_, hexp⟩
    · exact le_trans (Nat.pow_le_pow_right (by norm_num) hmH) (ballTree_card_ge hH1 _ hℓ hlen)
    · refine le_trans (ballTree_card_le hH1 _ hℓ hlen) ?_
      rw [show (4 : ℕ) ^ (2 * H) = 2 ^ (4 * H) by
        rw [show (4 : ℕ) ^ (2 * H) = (2 ^ 2) ^ (2 * H) by norm_num, ← pow_mul]; ring_nf]
      apply Nat.pow_le_pow_right (by norm_num)
      have e : 2 ^ (N + 4) = 16 * 2 ^ N := by ring
      have e2 : 2 ^ (N + 4) ≤ 2 ^ (N ^ 16) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega

end MobilityMatters.Survey.Exploration.DiksLower.Abstract

module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, the endpoint leaves the square, dimension at least 4, the centre leaves the square, the star leaves its cube, the next leaf moves toward the far node (along `a` or `g`)

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #1456
(`path3_bad_endOut_high_cOut_tOut`, `HypercubeUPath3EndOutHighCOutTF.lean`), split by the answer `Q`
of the rule at the view reached by single robots on `y` and `x` activated first (the centre `y`
leaves along `f`, then the leaf `x = flipR y a` leaves along `g`): robot at the leaf `flipR y b`,
frame `1`, occupied `flipR (flipR y a) g`, `flipR y b`, `flipR y f`.  Here the leaf `flipR y b` moves along `a` or `g` (equivalent by the frame `swap a g`, which fixes the view), to distance 2 of the far node `flipR (flipR y a) g`.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, the centre and the star leave, the next leaf moves toward the far node (along `a` or `g`) | `path3_bad_endOut_high_cOut_tOut_qFar` | PROVED (P3 branch) |

The witness has three robots, activated in endpoint, other endpoint, centre order initially.
Outside a three-node path, the adversary keeps any tower separated from the other occupied node.
If the rule has both the distance-two pair move toward a midpoint and the move onto the adjacent
robot when the third robot is three flips away, the adversary instead cycles through a path,
three distinct nodes, and a distance-two pair with a tower. Only the endpoint and centre
outward answers are needed; the theorem retains the hypotheses of its parent branch.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTFQFar

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The word `p` with the coordinate `i` flipped. -/
def flipR {d : ℕ} (p : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun l => xor (p l) (decide (l = i))

/-- A word of dimension `d`: a function assigning a Boolean to each coordinate `Fin d`. This is the local name for the hypercube nodes used throughout the file, with `flipR` flipping one coordinate of a word. -/
abbrev qfWord (d : ℕ) := Fin d → Bool

/-- Flipping the same coordinate i of a word p twice returns p: flipR is an involution in its coordinate. -/
theorem qfFlipTwice {d : ℕ} (p : qfWord d) (i : Fin d) :
    flipR (flipR p i) i = p := by
  funext l
  simp only [flipR]
  cases p l <;> cases decide (l = i) <;> rfl

/-- Flipping coordinate i and then coordinate j of a word p gives the same word as flipping j and then i; the two flips act on (possibly the same) coordinates independently. -/
theorem qfFlipComm {d : ℕ} (p : qfWord d) (i j : Fin d) :
    flipR (flipR p i) j = flipR (flipR p j) i := by
  funext l
  simp only [flipR]
  cases p l <;> cases decide (l = i) <;> cases decide (l = j) <;> rfl

/-- Flipping one coordinate i changes the word: flipR p i differs from p at coordinate i. -/
theorem qfFlipNe {d : ℕ} (p : qfWord d) (i : Fin d) : flipR p i ≠ p := by
  intro h
  have hi := congrFun h i
  cases hb : p i <;> simp [flipR, hb] at hi

/-- If flipping p at coordinate i gives the same word as flipping it at coordinate j, then i = j; distinct coordinates give distinct one-flip neighbours of p. -/
theorem qfFlipInj {d : ℕ} {p : qfWord d} {i j : Fin d} (h : flipR p i = flipR p j) :
    i = j := by
  by_contra hij
  have hi := congrFun h i
  cases hb : p i <;> simp [flipR, hb, hij] at hi

/-- Flipping two distinct coordinates i and j of p does not return to p: a double flip along distinct coordinates is a different word. -/
theorem qfDoubleNe {d : ℕ} (p : qfWord d) {i j : Fin d} (hij : i ≠ j) :
    flipR (flipR p i) j ≠ p := by
  intro h
  have he := congrArg (fun w => flipR w j) h
  rw [qfFlipTwice] at he
  exact hij (qfFlipInj he)

/-- If i ≠ j, then flipping p at i and then at j is different from flipping p at any single coordinate l. -/
theorem qfDoubleNeSingle {d : ℕ} (p : qfWord d) {i j : Fin d} (hij : i ≠ j)
    (l : Fin d) : flipR (flipR p i) j ≠ flipR p l := by
  intro h
  by_cases hli : l = i
  · subst l
    exact qfFlipNe (flipR p i) j h
  · have hi := congrFun h i
    cases hb : p i <;> simp [flipR, hb, hij, Ne.symm hli] at hi

/-- The three-word team placement ![p, q, r], with indices 0, 1 and 2 giving p, q and r. -/
def qfTrip {d : ℕ} (p q r : qfWord d) : Fin 3 → qfWord d := ![p, q, r]

/-- A word w occurs in the triple qfTrip p q r exactly when w equals p, q or r. -/
theorem qfTripOcc {d : ℕ} (p q r w : qfWord d) :
    (∃ i, qfTrip p q r i = w) ↔ p = w ∨ q = w ∨ r = w := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr (Or.inl hi)
    · exact Or.inr (Or.inr hi)
  · rintro (h | h | h)
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩

/-- With no multiplicity detection (.none), the view of a robot at p through frame π is 1 at a frame word z when some team member c i is at the framed node hframe p π z, and 0 otherwise; the count is capped at 1. -/
theorem qfViewBit {d k : ℕ} (c : Fin k → qfWord d) (p : qfWord d)
    (π : Equiv.Perm (Fin d)) (z : qfWord d) :
    hview .none c p π z = if ∃ i, c i = hframe p π z then 1 else 0 := by
  show min (hcount c (hframe p π z)) 1 = _
  unfold hcount
  split_ifs with h
  · obtain ⟨i, hi⟩ := h
    have : 0 < (Finset.univ.filter (fun j => c j = hframe p π z)).card :=
      Finset.card_pos.mpr ⟨i, by simp [hi]⟩
    omega
  · have : Finset.univ.filter (fun j => c j = hframe p π z) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun i _ hi => h ⟨i, hi⟩)
    simp [this]

/-- Two no-multiplicity views agree when, for every frame word z, occupancy by the team is the same under the two frames: some c i lies at hframe p π z if and only if some c' i lies at hframe p' π' z. Only occupancy matters, not the number of robots. -/
theorem qfViewEq {d k l : ℕ} (c : Fin k → qfWord d) (c' : Fin l → qfWord d)
    (p p' : qfWord d) (π π' : Equiv.Perm (Fin d))
    (h : ∀ z, (∃ i, c i = hframe p π z) ↔ (∃ i, c' i = hframe p' π' z)) :
    hview .none c p π = hview .none c' p' π' := by
  funext z
  rw [qfViewBit, qfViewBit]
  by_cases hz : ∃ i, c i = hframe p π z
  · simp only [hz, (h z).mp hz, ite_true]
  · have hz' : ¬ ∃ i, c' i = hframe p' π' z := fun hw => hz ((h z).mpr hw)
    simp only [hz, hz', ite_false]

/-- The frame map hframe p π is injective in the frame word z: distinct frame words name distinct nodes, since π permutes the coordinates. -/
theorem qfFrameInj {d : ℕ} (p : qfWord d) (π : Equiv.Perm (Fin d)) :
    Function.Injective (hframe p π) := by
  intro z w h
  funext i
  have hi := congrFun h (π i)
  simp only [hframe, Equiv.symm_apply_apply] at hi
  revert hi
  cases p (π i) <;> cases z i <;> cases w i <;> simp

/-- Flipping coordinate i in the frame word corresponds, under the frame π, to flipping coordinate π i in the actual node: hframe p π (flipR z i) = flipR (hframe p π z) (π i). -/
theorem qfFrameFlip {d : ℕ} (p z : qfWord d) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    hframe p π (flipR z i) = flipR (hframe p π z) (π i) := by
  funext l
  have he : π.symm l = i ↔ l = π i := by
    constructor
    · intro h
      simpa only [Equiv.apply_symm_apply] using congrArg π h
    · intro h
      simpa only [Equiv.symm_apply_apply] using congrArg π.symm h
  simp only [hframe, flipR, he]
  cases p l <;> cases z (π.symm l) <;> cases decide (l = π i) <;> rfl

/-- An answer `some i` from a robot at `p` through frame `π` moves it to the neighbour obtained by flipping coordinate `π i` of `p`: the frame word `unitW i` is the one-flip of the all-`false` word at `i`, and `qfFrameFlip` transports that flip through `hframe`. -/
theorem qfDestSome {d : ℕ} (p : qfWord d) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    hdest p π (some i) = flipR p (π i) := by
  have hunit : unitW i = flipR (fun _ : Fin d => false) i := by
    funext l
    simp [unitW, flipR]
  change hframe p π (unitW i) = _
  rw [hunit, qfFrameFlip, hframe_zero]

/-- Apply a list of coordinate flips in order: `qfFlips p [] = p`, and `qfFlips p (i :: is)` first flips `p` at `i` and then applies `is` to the result. Each step uses `flipR`, so the order matters only through the intermediate words, not through the final set of flipped coordinates. -/
def qfFlips {d : ℕ} : qfWord d → List (Fin d) → qfWord d
  | p, [] => p
  | p, i :: is => qfFlips (flipR p i) is

/-- Flips commute with the frame map when the flip list is transported by the frame: framing `qfFlips z is` at `p` through `π` is `qfFlips` of the framed word `hframe p π z` along `is.map π`. This is induction on `is`, using `qfFrameFlip` at each step. -/
theorem qfFrameFlips {d : ℕ} (p z : qfWord d) (π : Equiv.Perm (Fin d))
    (is : List (Fin d)) :
    hframe p π (qfFlips z is) = qfFlips (hframe p π z) (is.map π) := by
  induction is generalizing z with
  | nil => rfl
  | cons i is ih =>
    simp only [qfFlips, List.map_cons, ih, qfFrameFlip]

/-- The no-multiplicity-detection view (`.none`) of a robot at `p` when the three-robot team is placed at `p`, `q` and `r` in that order (`qfTrip p q r`), seen through frame `π`. Only occupancy is recorded, so permuting the last two placements does not change it (see `qfObsSwap`). -/
def qfObs {d : ℕ} (p q r : qfWord d) (π : Equiv.Perm (Fin d)) :=
  hview .none (qfTrip p q r) p π

/-- Where a rule `u` sends a robot at `p` in the three-robot placement `qfTrip p q r` seen through frame `π`: the rule reads `qfObs p q r π`, and its answer is realised as a destination by `hdest p π`. Thus `qfMove` packages one activation step of the three-robot adversary. -/
def qfMove {d : ℕ} (u : HRule) (p q r : qfWord d) (π : Equiv.Perm (Fin d)) :=
  hdest p π (u.move d (qfObs p q r π))

/-- The view does not depend on the order of the two non-active placements: `qfObs p q r π = qfObs p r q π`. Both sides record the same occupancy, since `qfTripOcc` gives the same three-way disjunction up to commutativity. -/
theorem qfObsSwap {d : ℕ} (p q r : qfWord d) (π : Equiv.Perm (Fin d)) :
    qfObs p q r π = qfObs p r q π := by
  unfold qfObs
  apply qfViewEq
  intro z
  simp only [qfTripOcc]
  tauto

/-- Consequently the move is also independent of the order of the two non-active placements: `qfMove u p q r π = qfMove u p r q π`. This follows from `qfObsSwap` because `qfMove` applies the same rule `u` to the (equal) views. -/
theorem qfMoveSwap {d : ℕ} (u : HRule) (p q r : qfWord d) (π : Equiv.Perm (Fin d)) :
    qfMove u p q r π = qfMove u p r q π := by
  unfold qfMove
  rw [qfObsSwap p q r π]

/-- Repeating a placement does not change the move: with the team at `p`, `q`, `p`, the view equals that at `p`, `q`, `q`, since occupancy only records which of the words `p` and `q` occur. Hence `qfMove u p q p π = qfMove u p q q π`. -/
theorem qfMoveRepeat {d : ℕ} (u : HRule) (p q : qfWord d) (π : Equiv.Perm (Fin d)) :
    qfMove u p q p π = qfMove u p q q π := by
  have hv : qfObs p q p π = qfObs p q q π := by
    unfold qfObs
    apply qfViewEq
    intro z
    simp only [qfTripOcc]
    tauto
  unfold qfMove
  rw [hv]

/-- The view of a three-node configuration is determined by the flip patterns relative to its active node, not by the absolute words or frames: if the other two nodes are `qfFlips` of `p` along `is.map π` and `js.map π`, the same patterns from `p'` along `π'` give the same view. Occupancy of a flipped word is equivalent to the corresponding flip pattern from the all-`false` word matching the frame word, via `qfFrameFlips` and `qfFrameInj`. -/
theorem qfObsFlips {d : ℕ} (p p' : qfWord d) (π π' : Equiv.Perm (Fin d))
    (is js : List (Fin d)) :
    qfObs p (qfFlips p (is.map π)) (qfFlips p (js.map π)) π =
      qfObs p' (qfFlips p' (is.map π')) (qfFlips p' (js.map π')) π' := by
  unfold qfObs
  apply qfViewEq
  intro z
  have hf (w : qfWord d) (ρ : Equiv.Perm (Fin d)) (ls : List (Fin d)) :
      qfFlips w (ls.map ρ) = hframe w ρ z ↔ qfFlips (fun _ => false) ls = z := by
    have he := qfFrameFlips w (fun _ => false) ρ ls
    rw [hframe_zero] at he
    rw [← he]
    exact ⟨fun h => qfFrameInj w ρ h, congrArg (hframe w ρ)⟩
  have h0 (w : qfWord d) (ρ : Equiv.Perm (Fin d)) :
      w = hframe w ρ z ↔ (fun _ : Fin d => false) = z := hf w ρ []
  simp only [qfTripOcc, h0, hf]

/-- Transfers a rule answer observed in one frame to another frame: if `u` answers `some i` to the view of the configuration whose other nodes are `qfFlips p is` and `qfFlips p js` seen through the identity frame `1`, then in the frame-transported configuration (other nodes `qfFlips p' (is.map π)`, `qfFlips p' (js.map π)`, frame `π`) the move from `p'` is `flipR p' (π i)`. The hypothesis is needed only at the identity frame, because `qfObsFlips` identifies the two views. -/
theorem qfRealize {d : ℕ} (u : HRule) (p p' : qfWord d) (π : Equiv.Perm (Fin d))
    (is js : List (Fin d)) (i : Fin d)
    (h : u.move d (qfObs p (qfFlips p is) (qfFlips p js) 1) = some i) :
    qfMove u p' (qfFlips p' (is.map π)) (qfFlips p' (js.map π)) π = flipR p' (π i) := by
  have hl (ls : List (Fin d)) : ls.map (1 : Equiv.Perm (Fin d)) = ls := by
    change ls.map id = ls
    simp
  unfold qfMove
  rw [qfObsFlips p' p π 1 is js, hl, hl, h, qfDestSome]

/-- Given two distinct source coordinates `a`, `b` and two distinct target coordinates `x`, `y`, there is a coordinate permutation `π` sending `a` to `x` and `b` to `y`. The construction swaps `a` with `x` first, then swaps the image of `b` with `y`; distinctness hypotheses keep the second swap from disturbing `a`. -/
theorem qfPermTwo {d : ℕ} {a b x y : Fin d} (hab : a ≠ b) (hxy : x ≠ y) :
    ∃ π : Equiv.Perm (Fin d), π a = x ∧ π b = y := by
  let ρ := Equiv.swap a x
  have ha : ρ a = x := by simp [ρ]
  have hxb : x ≠ ρ b := fun h => hab (ρ.injective (ha.trans h))
  refine ⟨ρ.trans (Equiv.swap (ρ b) y), ?_, ?_⟩
  · change Equiv.swap (ρ b) y (ρ a) = x
    rw [ha, Equiv.swap_apply_of_ne_of_ne hxb hxy]
  · change Equiv.swap (ρ b) y (ρ b) = y
    simp

/-- The three-coordinate version of `qfPermTwo`: given distinct sources `a`, `b`, `c` and distinct targets `x`, `y`, `z`, there is a coordinate permutation `π` with `π a = x`, `π b = y` and `π c = z`. It first sends `a, b` to `x, y` by `qfPermTwo`, then swaps the image of `c` with `z`, which the distinctness hypotheses keep from disturbing `a` and `b`. -/
theorem qfPermThree {d : ℕ} {a b c x y z : Fin d}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∃ π : Equiv.Perm (Fin d), π a = x ∧ π b = y ∧ π c = z := by
  obtain ⟨ρ, ha, hb⟩ := qfPermTwo hab hxy
  have hxa : x ≠ ρ c := fun h => hac (ρ.injective (ha.trans h))
  have hyb : y ≠ ρ c := fun h => hbc (ρ.injective (hb.trans h))
  refine ⟨ρ.trans (Equiv.swap (ρ c) z), ?_, ?_, ?_⟩
  · change Equiv.swap (ρ c) z (ρ a) = x
    rw [ha, Equiv.swap_apply_of_ne_of_ne hxa hxz]
  · change Equiv.swap (ρ c) z (ρ b) = y
    rw [hb, Equiv.swap_apply_of_ne_of_ne hyb hyz]
  · change Equiv.swap (ρ c) z (ρ c) = z
    simp

/-- `qfEdge p q` says `q` is a one-flip neighbour of `p`: some coordinate `i` flips `p` to `q`. -/
def qfEdge {d : ℕ} (p q : qfWord d) := ∃ i, flipR p i = q

/-- `qfTwo p q` says `q` is at distance two from `p`: flipping two distinct coordinates `i` and `j` of `p` (in that order) gives `q`. -/
def qfTwo {d : ℕ} (p q : qfWord d) := ∃ i j, i ≠ j ∧ flipR (flipR p i) j = q

/-- Adjacency is symmetric: if `q` is obtained from `p` by flipping one coordinate, then `p` is obtained from `q` by flipping the same coordinate, since `flipR` is an involution (`qfFlipTwice`). -/
theorem qfEdgeSymm {d : ℕ} {p q : qfWord d} (h : qfEdge p q) : qfEdge q p := by
  obtain ⟨i, hi⟩ := h
  exact ⟨i, by rw [← hi, qfFlipTwice]⟩

/-- Distance two is symmetric: if `q` is obtained from `p` by flipping two distinct coordinates, then `p` is obtained from `q` by flipping the same coordinates in the reverse order. -/
theorem qfTwoSymm {d : ℕ} {p q : qfWord d} (h : qfTwo p q) : qfTwo q p := by
  obtain ⟨i, j, hij, hq⟩ := h
  exact ⟨j, i, hij.symm, by rw [← hq, qfFlipTwice, qfFlipTwice]⟩

/-- `qfPath p q r` says the three words form a three-node path: one of them is adjacent (via `qfEdge`) to both of the others, and the two others are distinct. The three disjuncts cover the centre being `p`, `q` or `r` respectively. -/
def qfPath {d : ℕ} (p q r : qfWord d) :=
  (qfEdge p q ∧ qfEdge p r ∧ q ≠ r) ∨
  (qfEdge q p ∧ qfEdge q r ∧ p ≠ r) ∨
  (qfEdge r p ∧ qfEdge r q ∧ p ≠ q)

/-- `qfPairAnswer u d` says the rule `u` has a distance-two pair answer in dimension `d`: at some base word `p`, with distinct coordinates `i` and `j`, the view through the identity frame `1` of the placement `p`, `flipR (flipR p i) j`, `flipR (flipR p i) j` makes `u` answer `some i` — i.e. it moves toward the midpoint `flipR p i`. -/
def qfPairAnswer (u : HRule) (d : ℕ) :=
  ∃ (p : qfWord d) (i j : Fin d), i ≠ j ∧
    u.move d (qfObs p (flipR (flipR p i) j) (flipR (flipR p i) j) 1) = some i

/-- `qfNearAnswer u d` says the rule `u` has a near answer in dimension `d`: at some base word `p`, with pairwise distinct coordinates `i`, `j` and `l`, the view through the identity frame `1` of the placement `p`, `flipR (flipR (flipR p i) j) l`, `flipR p i` makes `u` answer `some i` — i.e. it moves onto the adjacent robot at `flipR p i` while the third robot is three flips away. -/
def qfNearAnswer (u : HRule) (d : ℕ) :=
  ∃ (p : qfWord d) (i j l : Fin d), i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
    u.move d (qfObs p (flipR (flipR (flipR p i) j) l) (flipR p i) 1) = some i

/-- Transporting a distance-two pair answer: if `u` has a `qfPairAnswer` in dimension `d` and `i ≠ j`, then for every base word `p` there is a frame `π` sending `p` to the double flip `flipR (flipR p i) j` and `p` itself (a tower) while `u` moves the robot at `p` to the midpoint `flipR p i`, namely `qfMove u p (flipR (flipR p i) j) p π = flipR p i`. -/
theorem qfPairMove {d : ℕ} (u : HRule) (hD : qfPairAnswer u d)
    (p : qfWord d) {i j : Fin d} (hij : i ≠ j) :
    ∃ π, qfMove u p (flipR (flipR p i) j) p π = flipR p i := by
  obtain ⟨v, a, b, hab, h⟩ := hD
  obtain ⟨π, ha, hb⟩ := qfPermTwo hab hij
  refine ⟨π, ?_⟩
  rw [qfMoveRepeat]
  have hv : u.move d (qfObs v (qfFlips v [a, b]) (qfFlips v [a, b]) 1) = some a := h
  simpa only [List.map_cons, List.map_nil, qfFlips, ha, hb] using
    qfRealize u v p π [a, b] [a, b] a hv

/-- Transporting a near answer: if `u` has a `qfNearAnswer` in dimension `d` and `i`, `j`, `l` are pairwise distinct, then for every base word `p` there is a frame `π` for which `u` moves the robot at `p` onto the adjacent robot at `flipR p i` in the placement `p`, `flipR p i`, `flipR (flipR (flipR p i) j) l`, namely `qfMove u p (flipR p i) (flipR (flipR (flipR p i) j) l) π = flipR p i`. -/
theorem qfNearMove {d : ℕ} (u : HRule) (hN : qfNearAnswer u d)
    (p : qfWord d) {i j l : Fin d} (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∃ π, qfMove u p (flipR p i) (flipR (flipR (flipR p i) j) l) π = flipR p i := by
  obtain ⟨v, a, b, c, hab, hac, hbc, h⟩ := hN
  obtain ⟨π, ha, hb, hc⟩ := qfPermThree hab hac hbc hij hil hjl
  refine ⟨π, ?_⟩
  rw [qfMoveSwap u p (flipR p i)]
  have hv : u.move d (qfObs v (qfFlips v [a, b, c]) (qfFlips v [a]) 1) = some a := h
  simpa only [List.map_cons, List.map_nil, qfFlips, ha, hb, hc] using
    qfRealize u v p π [a, b, c] [a] a hv

/-- Transporting an endpoint answer: suppose `u`, viewing the path `![flipR y a, y, flipR y b]` from `flipR y a` through the identity frame `1`, answers `some e`, with `a ≠ b`, `e ≠ a` and `e ≠ b`. Then for every base word `v` and distinct coordinates `i ≠ j` there are a frame `π` and a coordinate `l`, distinct from both `i` and `j`, such that `u` moves the robot at `flipR v i` in the placement `flipR v i`, `flipR v j`, `v` to `flipR (flipR v i) l`, i.e. one flip further from `v`. -/
theorem qfEndMove {d : ℕ} (u : HRule) (y : qfWord d) {a b e : Fin d}
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (v : qfWord d) (i j : Fin d) (hij : i ≠ j) :
    ∃ π l, l ≠ i ∧ l ≠ j ∧
      qfMove u (flipR v i) (flipR v j) v π = flipR (flipR v i) l := by
  obtain ⟨π, ha, hb⟩ := qfPermTwo hab hij
  refine ⟨π, π e, fun h => hea (π.injective (h.trans ha.symm)),
    fun h => heb (π.injective (h.trans hb.symm)), ?_⟩
  rw [qfMoveSwap u (flipR v i) (flipR v j) v π]
  have he : u.move d (qfObs (flipR y a) y (flipR y b) 1) = some e := hE
  have hv : u.move d (qfObs (flipR y a)
      (qfFlips (flipR y a) [a]) (qfFlips (flipR y a) [a, b]) 1) = some e := by
    simpa only [qfFlips, qfFlipTwice] using he
  simpa only [List.map_cons, List.map_nil, qfFlips, ha, hb, qfFlipTwice] using
    qfRealize u (flipR y a) (flipR v i) π [a] [a, b] e hv

/-- On any three-node path, the endpoint and centre answers keep the active robot off the other two nodes: if `u` answers `some e` from `flipR y a` and `some f` from `y` in the view of `![flipR y a, y, flipR y b]` through the identity frame, with `a ≠ b` (`hab`) and each of `e`, `f` different from both `a` and `b` (`hea`, `heb`, `hfa`, `hfb`; `e = f` is allowed), then for every `p q r` with `qfPath p q r` there is a frame `π` with `q ≠ r` and `qfMove u p q r π` equal to neither `q` nor `r`. -/
theorem qfPathMove {d : ℕ} (u : HRule) (y : qfWord d) {a b e f : Fin d}
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b) (hfa : f ≠ a) (hfb : f ≠ b)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (p q r : qfWord d) (hp : qfPath p q r) :
    ∃ π, q ≠ r ∧ qfMove u p q r π ≠ q ∧ qfMove u p q r π ≠ r := by
  rcases hp with h | h | h
  · obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩, hij'⟩ := h
    have hij : i ≠ j := fun he => hij' (congrArg (flipR p) he)
    obtain ⟨π, ha, hb⟩ := qfPermTwo hab hij
    have hv : qfObs y (flipR y a) (flipR y b) 1 =
        hview .none ![flipR y a, y, flipR y b] y 1 := by
      change hview .none (qfTrip y (flipR y a) (flipR y b)) y 1 =
        hview .none (qfTrip (flipR y a) y (flipR y b)) y 1
      apply qfViewEq
      intro z
      simp only [qfTripOcc]
      tauto
    have hc : u.move d (qfObs y (qfFlips y [a]) (qfFlips y [b]) 1) = some f := by
      change u.move d (qfObs y (flipR y a) (flipR y b) 1) = some f
      rw [hv, hC]
    have hm : qfMove u p (flipR p i) (flipR p j) π = flipR p (π f) := by
      simpa only [List.map_cons, List.map_nil, qfFlips, ha, hb] using
        qfRealize u y p π [a] [b] f hc
    refine ⟨π, hij', ?_, ?_⟩
    · rw [hm]
      exact fun he => hfa (π.injective ((qfFlipInj he).trans ha.symm))
    · rw [hm]
      exact fun he => hfb (π.injective ((qfFlipInj he).trans hb.symm))
  · obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩, hij'⟩ := h
    have hij : i ≠ j := fun he => hij' (congrArg (flipR q) he)
    obtain ⟨π, l, hli, _, hm⟩ := qfEndMove u y hab hea heb hE q i j hij
    refine ⟨π, (qfFlipNe q j).symm, ?_, ?_⟩
    · rw [qfMoveSwap u (flipR q i) q (flipR q j) π, hm]
      exact qfDoubleNe q hli.symm
    · rw [qfMoveSwap u (flipR q i) q (flipR q j) π, hm]
      exact qfDoubleNeSingle q hli.symm j
  · obtain ⟨⟨i, rfl⟩, ⟨j, rfl⟩, hij'⟩ := h
    have hij : i ≠ j := fun he => hij' (congrArg (flipR r) he)
    obtain ⟨π, l, hli, _, hm⟩ := qfEndMove u y hab hea heb hE r i j hij
    refine ⟨π, qfFlipNe r j, ?_, ?_⟩
    · rw [hm]
      exact qfDoubleNeSingle r hli.symm j
    · rw [hm]
      exact qfDoubleNe r hli.symm

def qfSep {d : ℕ} (p q : qfWord d) := p ≠ q ∧ ¬ qfEdge p q

theorem qfSepSymm {d : ℕ} {p q : qfWord d} (h : qfSep p q) : qfSep q p :=
  ⟨h.1.symm, fun he => h.2 (qfEdgeSymm he)⟩

/-- The arguments of this invariant are ordered from the next robot to act. -/
def qfGood {d : ℕ} (u : HRule) (p q r : qfWord d) :=
  ((p = q → qfSep p r) ∧ (q = r → qfSep p q) ∧ (p = r → qfSep p q)) ∧
    (qfPairAnswer u d → q = r → ¬ qfTwo p q)

theorem qfGoodDistinct {d : ℕ} (u : HRule) {p q r : qfWord d}
    (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) : qfGood u p q r :=
  ⟨⟨fun h => (hpq h).elim, fun h => (hqr h).elim, fun h => (hpr h).elim⟩,
    fun _ h => (hqr h).elim⟩

theorem qfGoodStay {d : ℕ} (u : HRule) {p q r : qfWord d} (hs : qfGood u p q r)
    (hb : ¬ (qfPairAnswer u d ∧ p = r ∧ qfTwo p q)) : qfGood u q r p := by
  refine ⟨⟨fun h => qfSepSymm (hs.1.2.1 h), ?_, ?_⟩, ?_⟩
  · intro h
    rw [h]
    exact qfSepSymm (hs.1.2.2 h.symm)
  · intro h
    rw [h]
    exact hs.1.1 h.symm
  · intro hD hrp htwo
    exact hb ⟨hD, hrp.symm, by simpa only [hrp] using qfTwoSymm htwo⟩

theorem qfGoodFlip {d : ℕ} (u : HRule) {p q r : qfWord d} {i : Fin d}
    (hs : qfGood u p q r) (hp : ¬ qfPath p q r)
    (hn : ¬ (qfPairAnswer u d ∧ qfNearAnswer u d))
    (hm : u.move d (qfObs p q r 1) = some i) :
    qfGood u q r (flipR p i) := by
  by_cases hqr : q = r
  · subst r
    have ho := hs.1.2.1 rfl
    have hqm : q ≠ flipR p i := fun he => ho.2 ⟨i, he.symm⟩
    have hsep : qfSep q (flipR p i) := by
      refine ⟨hqm, ?_⟩
      intro he
      obtain ⟨j, hj⟩ := qfEdgeSymm he
      have hij : i ≠ j := by
        intro heq
        subst j
        rw [qfFlipTwice] at hj
        exact ho.1 hj
      have hD : qfPairAnswer u d := ⟨p, i, j, hij, by simpa only [hj] using hm⟩
      exact hs.2 hD rfl ⟨i, j, hij, hj⟩
    exact ⟨⟨fun _ => hsep, fun h => (hqm h).elim, fun h => (hqm h).elim⟩,
      fun _ h => (hqm h).elim⟩
  by_cases hqm : q = flipR p i
  · have heq : qfEdge p q := ⟨i, hqm.symm⟩
    have hpr : p ≠ r := fun h => (hs.1.2.2 h).2 heq
    have hsep : qfSep q r :=
      ⟨hqr, fun he => hp (Or.inr (Or.inl ⟨qfEdgeSymm heq, he, hpr⟩))⟩
    rw [← hqm]
    exact ⟨⟨fun h => (hqr h).elim, fun h => (hqr h.symm).elim, fun _ => hsep⟩,
      fun _ h => (hqr h.symm).elim⟩
  by_cases hrm : r = flipR p i
  · have her : qfEdge p r := ⟨i, hrm.symm⟩
    have hpq : p ≠ q := fun h => (hs.1.1 h).2 her
    have hsep : qfSep q r :=
      ⟨hqr, fun he => hp (Or.inr (Or.inr ⟨qfEdgeSymm her, qfEdgeSymm he, hpq⟩))⟩
    rw [← hrm]
    refine ⟨⟨fun h => (hqr h).elim, fun _ => hsep, fun h => (hqr h).elim⟩, ?_⟩
    intro hD _ htwo
    obtain ⟨j, l, hjl, hfar⟩ := qfTwoSymm htwo
    have hfar' : flipR (flipR (flipR p i) j) l = q := by
      simpa only [← hrm] using hfar
    have hij : i ≠ j := by
      intro he
      subst j
      rw [qfFlipTwice] at hfar'
      exact hp (Or.inl ⟨⟨l, hfar'⟩, her, hqr⟩)
    have hil : i ≠ l := by
      intro he
      subst l
      rw [qfFlipComm (flipR p i) j i, qfFlipTwice] at hfar'
      exact hp (Or.inl ⟨⟨j, hfar'⟩, her, hqr⟩)
    have hN : qfNearAnswer u d :=
      ⟨p, i, j, l, hij, hil, hjl, by simpa only [← hrm, hfar] using hm⟩
    exact hn ⟨hD, hN⟩
  exact qfGoodDistinct u hqr hrm hqm

theorem qfGoodStep {d : ℕ} (u : HRule)
    (hout : ∀ p q r : qfWord d, qfPath p q r →
      ∃ π, q ≠ r ∧ qfMove u p q r π ≠ q ∧ qfMove u p q r π ≠ r)
    (hn : ¬ (qfPairAnswer u d ∧ qfNearAnswer u d))
    (p q r : qfWord d) (hs : qfGood u p q r) :
    ∃ π, qfGood u q r (qfMove u p q r π) := by
  classical
  by_cases hp : qfPath p q r
  · obtain ⟨π, hqr, hmq, hmr⟩ := hout p q r hp
    exact ⟨π, qfGoodDistinct u hqr hmr.symm hmq.symm⟩
  by_cases hb : qfPairAnswer u d ∧ p = r ∧ qfTwo p q
  · obtain ⟨hD, rfl, i, j, hij, rfl⟩ := hb
    obtain ⟨π, hm⟩ := qfPairMove u hD p hij
    refine ⟨π, ?_⟩
    rw [hm]
    exact qfGoodDistinct u (qfDoubleNe p hij) (qfFlipNe p i).symm
      (qfDoubleNeSingle p hij i)
  refine ⟨1, ?_⟩
  cases h : u.move d (qfObs p q r 1) with
  | none =>
    simpa only [qfMove, h, hdest] using qfGoodStay u hs hb
  | some i =>
    simpa only [qfMove, h, qfDestSome, Equiv.Perm.one_apply] using qfGoodFlip u hs hp hn h

/-- When both answers occur, the active robot cycles through these three shapes. -/
def qfCycle {d : ℕ} (p q r : qfWord d) :=
  (∃ i j, i ≠ j ∧ p = flipR r i ∧ q = flipR r j) ∨
  (∃ i j l, i ≠ j ∧ i ≠ l ∧ j ≠ l ∧
    q = flipR p i ∧ r = flipR (flipR (flipR p i) j) l) ∨
  (∃ i j, i ≠ j ∧ r = p ∧ q = flipR (flipR p i) j)

theorem qfCycleSeparated {d : ℕ} {p q r : qfWord d} (h : qfCycle p q r) :
    ¬ (p = q ∧ q = r) := by
  intro he
  rcases h with h | h | h
  · obtain ⟨i, j, hij, rfl, rfl⟩ := h
    exact hij (qfFlipInj he.1)
  · obtain ⟨i, _, _, _, _, _, rfl, rfl⟩ := h
    exact qfFlipNe p i he.1.symm
  · obtain ⟨i, j, hij, hr, hq⟩ := h
    subst r
    subst q
    exact qfDoubleNe p hij he.1.symm

theorem qfCycleStep {d : ℕ} (u : HRule)
    (hEnd : ∀ (v : qfWord d) (i j : Fin d), i ≠ j →
      ∃ π l, l ≠ i ∧ l ≠ j ∧
        qfMove u (flipR v i) (flipR v j) v π = flipR (flipR v i) l)
    (hD : qfPairAnswer u d) (hN : qfNearAnswer u d)
    (p q r : qfWord d) (hs : qfCycle p q r) :
    ∃ π, qfCycle q r (qfMove u p q r π) := by
  rcases hs with h | h | h
  · obtain ⟨i, j, hij, rfl, rfl⟩ := h
    obtain ⟨π, l, hli, hlj, hm⟩ := hEnd r i j hij
    refine ⟨π, Or.inr (Or.inl ⟨j, i, l, hij.symm, hlj.symm, hli.symm,
      (qfFlipTwice r j).symm, ?_⟩)⟩
    rw [hm, qfFlipTwice]
  · obtain ⟨i, j, l, hij, hil, hjl, rfl, rfl⟩ := h
    obtain ⟨π, hm⟩ := qfNearMove u hN p hij hil hjl
    exact ⟨π, Or.inr (Or.inr ⟨j, l, hjl, hm, rfl⟩)⟩
  · obtain ⟨i, j, hij, hr, hq⟩ := h
    subst r
    subst q
    obtain ⟨π, hm⟩ := qfPairMove u hD p hij
    refine ⟨π, Or.inl ⟨j, i, hij.symm, ?_, ?_⟩⟩
    · rw [hm]
    · rw [hm, qfFlipTwice]

def qfAct (t : ℕ) : Fin 3 := ⟨t % 3, by omega⟩

def qfSched : MobilityMatters.Schedule.RoundSchedule (Fin 3) := fun t => {qfAct t}

theorem qfSchedOk :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order qfSched := by
  show MobilityMatters.Schedule.IsSequential qfSched ∧ RoundRobin qfSched
  refine ⟨⟨fun t => ⟨qfAct t, rfl⟩, fun i t => ?_⟩, ⟨1, fun t i hi => ?_⟩⟩
  · refine ⟨t * 3 + i.val, by omega, ?_⟩
    show i ∈ ({qfAct (t * 3 + i.val)} : Set (Fin 3))
    rw [Set.mem_singleton_iff]
    apply Fin.ext
    have hil := i.isLt
    change i.val = (t * 3 + i.val) % 3
    omega
  · show ({qfAct t} : Set (Fin 3)) = {(1 : Equiv.Perm (Fin 3)) i}
    have he : qfAct t = i := Fin.ext hi
    rw [he, Equiv.Perm.one_apply]

def qfRel (t : ℕ) (i : Fin 3) : Fin 3 := ⟨(i.val + 2 * (t % 3)) % 3, by omega⟩

theorem qfRelZero (i : Fin 3) : qfRel 0 i = i := by
  apply Fin.ext
  have hi := i.isLt
  change (i.val + 2 * (0 % 3)) % 3 = i.val
  omega

theorem qfRelActive (t : ℕ) : qfRel t (qfAct t) = 0 := by
  apply Fin.ext
  change (t % 3 + 2 * (t % 3)) % 3 = 0
  omega

theorem qfRelActiveNext (t : ℕ) : qfRel (t + 1) (qfAct t) = 2 := by
  apply Fin.ext
  change (t % 3 + 2 * ((t + 1) % 3)) % 3 = 2
  have ht : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases ht with h | h | h <;> omega

theorem qfRelIdle (t : ℕ) (i : Fin 3) (hi : i ≠ qfAct t) :
    (qfRel (t + 1) i = 0 ∧ qfRel t i = 1) ∨
    (qfRel (t + 1) i = 1 ∧ qfRel t i = 2) := by
  have hn : i.val ≠ t % 3 := fun h => hi (Fin.ext h)
  have hil := i.isLt
  have he : (qfRel (t + 1) i).val + 1 = (qfRel t i).val := by
    change (i.val + 2 * ((t + 1) % 3)) % 3 + 1 = (i.val + 2 * (t % 3)) % 3
    have ht : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases ht with h | h | h <;> omega
  have hl := (qfRel t i).isLt
  by_cases hz : (qfRel (t + 1) i).val = 0
  · exact Or.inl ⟨Fin.ext hz, Fin.ext (show (qfRel t i).val = 1 by omega)⟩
  · exact Or.inr ⟨Fin.ext (show (qfRel (t + 1) i).val = 1 by omega),
      Fin.ext (show (qfRel t i).val = 2 by omega)⟩

theorem qfRelOnto (t : ℕ) : Function.Surjective (qfRel t) := by
  intro i
  refine ⟨⟨(i.val + t % 3) % 3, by omega⟩, Fin.ext ?_⟩
  have hi := i.isLt
  change ((i.val + t % 3) % 3 + 2 * (t % 3)) % 3 = i.val
  have ht : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
  rcases ht with h | h | h <;> omega

theorem qfRun {d : ℕ} (u : HRule) (hd : 1 ≤ d) (I : qfWord d → qfWord d → qfWord d → Prop)
    (step : ∀ p q r, I p q r → ∃ π, I q r (qfMove u p q r π))
    (sep : ∀ p q r, I p q r → ¬ (p = q ∧ q = r))
    (p q r : qfWord d) (hstart : I p q r) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, qfTrip p q r⟩ := by
  classical
  let S := {s : qfWord d × qfWord d × qfWord d // I s.1 s.2.1 s.2.2}
  let F (s : S) := Classical.choose (step s.val.1 s.val.2.1 s.val.2.2 s.property)
  let next (s : S) : S :=
    ⟨(s.val.2.1, s.val.2.2, qfMove u s.val.1 s.val.2.1 s.val.2.2 (F s)),
      Classical.choose_spec (step s.val.1 s.val.2.1 s.val.2.2 s.property)⟩
  let s (t : ℕ) : S := Nat.rec ⟨(p, q, r), hstart⟩ (fun _ w => next w) t
  let ordered (t : ℕ) := qfTrip (s t).val.1 (s t).val.2.1 (s t).val.2.2
  let pos (t : ℕ) (i : Fin 3) := ordered t (qfRel t i)
  have hview' (t : ℕ) :
      hview .none (pos t) (pos t (qfAct t)) (F (s t)) =
        qfObs (s t).val.1 (s t).val.2.1 (s t).val.2.2 (F (s t)) := by
    change hview .none (pos t) (ordered t (qfRel t (qfAct t))) (F (s t)) =
      hview .none (ordered t) (ordered t 0) (F (s t))
    rw [qfRelActive]
    apply qfViewEq
    intro z
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨qfRel t i, hi⟩
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := qfRelOnto t i
      exact ⟨j, by change ordered t (qfRel t j) = _; rw [hj]; exact hi⟩
  let X : HExecution Models.axes_hypercube_rr ⟨d, hd, 3, by decide, qfTrip p q r⟩ u :=
    { pos := pos
      active := qfSched
      frame := fun t _ => F (s t)
      start := by
        funext i
        change qfTrip p q r (qfRel 0 i) = qfTrip p q r i
        rw [qfRelZero]
      step_active := by
        intro t i hi
        have he : i = qfAct t := hi
        subst i
        change pos (t + 1) (qfAct t) =
          hdest (pos t (qfAct t)) (F (s t))
            (u.move d (hview .none (pos t) (pos t (qfAct t)) (F (s t))))
        rw [hview']
        change ordered (t + 1) (qfRel (t + 1) (qfAct t)) =
          hdest (ordered t (qfRel t (qfAct t))) (F (s t))
            (u.move d (qfObs (s t).val.1 (s t).val.2.1 (s t).val.2.2 (F (s t))))
        rw [qfRelActiveNext, qfRelActive]
        rfl
      step_idle := by
        intro t i hi
        have hn : i ≠ qfAct t := hi
        change ordered (t + 1) (qfRel (t + 1) i) = ordered t (qfRel t i)
        rcases qfRelIdle t i hn with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · rw [h₁, h₂]
          rfl
        · rw [h₁, h₂]
          rfl
      sched := qfSchedOk }
  intro hsol
  refine (not_gathers_of_forall (pos := pos) ?_) (hsol.2 X)
  intro t hg
  obtain ⟨i, hi⟩ := qfRelOnto t 0
  obtain ⟨j, hj⟩ := qfRelOnto t 1
  obtain ⟨l, hl⟩ := qfRelOnto t 2
  have hij := hg i j
  have hjl := hg j l
  change ordered t (qfRel t i) = ordered t (qfRel t j) at hij
  change ordered t (qfRel t j) = ordered t (qfRel t l) at hjl
  rw [hi, hj] at hij
  rw [hj, hl] at hjl
  exact sep _ _ _ (s t).property ⟨hij, hjl⟩

/-- The star leaves its cube along `g`; then the next leaf moves toward the far node (along `a` or `g`). -/
theorem path3_bad_endOut_high_cOut_tOut_qFar (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (g : Fin d) (hga : g ≠ a) (hgb : g ≠ b) (hgf : g ≠ f) (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some g)
    (j : Fin d) (hj : j = a ∨ j = g) (hQ : u.move d (hview .none ![flipR (flipR y a) g, flipR y b, flipR y f] (flipR y b) 1) = some j) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  -- The branch contract includes rule answers that the three-robot adversary does not need.
  have _ := And.intro hd4 (And.intro hA (And.intro hga (And.intro hgb
    (And.intro hgf (And.intro hT (And.intro hj hQ))))))
  classical
  refine ⟨3, by decide, qfTrip (flipR y a) (flipR y b) y, ?_,
    ⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ?_⟩
  · intro i
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  by_cases h : qfPairAnswer u d ∧ qfNearAnswer u d
  · exact qfRun u hd qfCycle
      (qfCycleStep u (qfEndMove u y hab hea heb hE) h.1 h.2)
      (fun _ _ _ hi => qfCycleSeparated hi)
      (flipR y a) (flipR y b) y (Or.inl ⟨a, b, hab, rfl, rfl⟩)
  · refine qfRun u hd (qfGood u)
      (qfGoodStep u (qfPathMove u y hab hea heb hfa hfb hE hC) h)
      (fun _ _ _ hi he => (hi.1.1 he.1).1 (he.1.trans he.2))
      (flipR y a) (flipR y b) y ?_
    exact qfGoodDistinct u (fun he => hab (qfFlipInj he)) (qfFlipNe y b) (qfFlipNe y a)

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTFQFar

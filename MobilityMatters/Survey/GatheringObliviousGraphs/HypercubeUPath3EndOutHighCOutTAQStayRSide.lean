module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, the endpoint leaves the square, dimension at least 4, the centre leaves the square, the star moves to its centre, Q = stay, R = along `a` or `b`

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #1489
(`path3_bad_endOut_high_cOut_tCentre_qStay`, `HypercubeUPath3EndOutHighCOutTAQStay.lean`), split by
the answer `R` of the rule at the view of the robot at `y` (frame `1`) after three single robots in
the RR order `y, x, z` moved: the centre to `flipR y f`, the leaf `x` to `y`, the endpoint `z` to
`flipR (flipR y a) b`; then the robot at `flipR y f` stayed (`hQ`).  The robot at `y` sees `y`, its
neighbour `flipR y f` and `flipR (flipR y a) b` at distance 2.  Branch: the robot at `y` moves along `a` or `b` toward `flipR (flipR y a) b` (`hR`).

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, the robot at the bent view stays, then the robot at `y` moves along `a` or `b` | `path3_bad_endOut_high_cOut_tCentre_qStay_rSide` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTAQStayRSide

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- A node of the hypercube of dimension `d`, written as a word `Fin d → Bool` of coordinates; `flipR p i` changes coordinate `i` of `p`. -/
abbrev SideWord (d : ℕ) := Fin d → Bool

/-- Flipping coordinates `i` and `j` of the node `p` commutes: `flipR (flipR p i) j = flipR (flipR p j) i`. Proved coordinatewise by case analysis on the three Booleans. -/
private theorem sideFlipComm {d : ℕ} (p : SideWord d) (i j : Fin d) :
    flipR (flipR p i) j = flipR (flipR p j) i := by
  funext l
  change xor (xor (p l) (decide (l = i))) (decide (l = j)) =
    xor (xor (p l) (decide (l = j))) (decide (l = i))
  cases p l <;> cases (decide (l = i)) <;> cases (decide (l = j)) <;> rfl

/-- A flip always moves: for every node `p` and coordinate `i`, `flipR p i ≠ p` (they differ at `i`). -/
private theorem sideFlipNe {d : ℕ} (p : SideWord d) (i : Fin d) : flipR p i ≠ p := by
  intro h
  have hi := congrFun h i
  cases hp : p i <;> simp [flipR, hp] at hi

/-- For a fixed node `p`, the map `i ↦ flipR p i` is injective: flips of different coordinates give different neighbours of `p`. -/
private theorem sideFlipInj {d : ℕ} (p : SideWord d) : Function.Injective (flipR p) := by
  intro i j h
  by_contra hij
  have hi := congrFun h i
  cases hp : p i <;> simp [flipR, hij, hp] at hi

/-- For `i ≠ j`, the node `flipR (flipR p i) j` at distance 2 from `p` is never a neighbour `flipR p k` of `p`, whatever the coordinate `k`. -/
private theorem sideDoubleNe {d : ℕ} (p : SideWord d) {i j : Fin d}
    (hij : i ≠ j) (k : Fin d) : flipR (flipR p i) j ≠ flipR p k := by
  intro h
  by_cases hki : k = i
  · subst k
    have hj := congrFun h j
    cases hp : p j <;> simp [flipR, Ne.symm hij, hp] at hj
  · have hi := congrFun h i
    cases hp : p i <;> simp [flipR, hij, Ne.symm hki, hp] at hi

/-- The destination `hdest p π (some i)` of a robot at `p` that moves along its local port `i` in the frame `π` is `flipR p (π i)`: the flip of the coordinate `π i`. -/
private theorem sideDest {d : ℕ} (p : SideWord d) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    hdest p π (some i) = flipR p (π i) := by
  funext l
  simp [hdest, hframe, unitW, flipR, Equiv.symm_apply_eq]

/-- `sideNear p q` holds when `q` is `p` itself or a neighbour of `p`, i.e. `q = flipR p i` for some coordinate `i`: the nodes a robot at `p` can reach in one move. -/
def sideNear {d : ℕ} (p q : SideWord d) : Prop :=
  p = q ∨ ∃ i, q = flipR p i

/-- `sideClose p q` holds when `q` is within distance 2 of `p`: `sideNear p q`, or `q = flipR (flipR p i) j` for some coordinates `i` and `j`. -/
def sideClose {d : ℕ} (p q : SideWord d) : Prop :=
  sideNear p q ∨ ∃ i j, q = flipR (flipR p i) j

/-- `sideNear` is symmetric: from `sideNear p q` follows `sideNear q p` (a flip undone by flipping the same coordinate, `flipR_flipR`). -/
private theorem sideNearSymm {d : ℕ} {p q : SideWord d} (h : sideNear p q) :
    sideNear q p := by
  rcases h with h | ⟨i, h⟩
  · exact Or.inl h.symm
  · exact Or.inr ⟨i, by rw [h, flipR_flipR]⟩

/-- `sideClose` is symmetric: from `sideClose p q` follows `sideClose q p`, using `sideNearSymm` and undoing the two flips in reverse order. -/
private theorem sideCloseSymm {d : ℕ} {p q : SideWord d} (h : sideClose p q) :
    sideClose q p := by
  rcases h with h | ⟨i, j, h⟩
  · exact Or.inl (sideNearSymm h)
  · exact Or.inr ⟨j, i, by rw [h, flipR_flipR, flipR_flipR]⟩

/-- If `q` is not `sideNear p`, no move `m` (stay or a port) of a robot at `p` in the frame `π` ends at `q`: `hdest p π m ≠ q`. Uses `sideDest` for the `some i` case. -/
private theorem sideDestAway {d : ℕ} {p q : SideWord d} (π : Equiv.Perm (Fin d))
    (m : Option (Fin d)) (h : ¬ sideNear p q) : hdest p π m ≠ q := by
  cases m with
  | none => exact fun he => h (Or.inl he)
  | some i =>
    rw [sideDest]
    exact fun he => h (Or.inr ⟨π i, he.symm⟩)

/-- For a view without multiplicity detection (`.none`), the view of the robots `c` from `p` in the frame `π` at the node `z` is `1` if some robot `c r` equals `hframe p π z` and `0` otherwise: the count `hcount` is capped at 1. -/
private theorem sideViewNone {d k : ℕ} (c : Fin k → SideWord d) (p : SideWord d)
    (π : Equiv.Perm (Fin d)) (z : SideWord d) :
    hview .none c p π z = if ∃ r, c r = hframe p π z then 1 else 0 := by
  show min (hcount c (hframe p π z)) 1 = _
  unfold hcount
  split_ifs with h
  · obtain ⟨r, hr⟩ := h
    have : 0 < (Finset.univ.filter (fun j => c j = hframe p π z)).card :=
      Finset.card_pos.mpr ⟨r, by simp [hr]⟩
    omega
  · have : Finset.univ.filter (fun j => c j = hframe p π z) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun r _ hr => h ⟨r, hr⟩)
    simp [this]

/-- For three robots at `p`, `q` and `r`, the multiplicity-free (`.none`) view from `o` in frame `π` at local word `z` is `1` exactly when `p`, `q` or `r` equals `hframe o π z`, and `0` otherwise; this is `sideViewNone` applied to `![p, q, r]`. -/
private theorem sideViewThree {d : ℕ} (p q r o : SideWord d)
    (π : Equiv.Perm (Fin d)) (z : SideWord d) :
    hview .none ![p, q, r] o π z =
      if p = hframe o π z ∨ q = hframe o π z ∨ r = hframe o π z then 1 else 0 := by
  rw [sideViewNone]
  apply if_congr _ rfl rfl
  constructor
  · rintro ⟨j, hj⟩
    fin_cases j
    · exact Or.inl (by simpa using hj)
    · exact Or.inr (Or.inl (by simpa using hj))
    · exact Or.inr (Or.inr (by simpa using hj))
  · rintro (h | h | h)
    · exact ⟨0, by simpa using h⟩
    · exact ⟨1, by simpa using h⟩
    · exact ⟨2, by simpa using h⟩

/-- Swapping the first two robots in the three-robot configuration does not change the view: the `.none` view of `![p, q, r]` from `o` in frame `π` equals that of `![q, p, r]`, since `sideViewThree` depends only on the disjunction over the three positions. -/
private theorem sideViewSwapFirst {d : ℕ} (p q r o : SideWord d)
    (π : Equiv.Perm (Fin d)) :
    hview .none ![p, q, r] o π = hview .none ![q, p, r] o π := by
  funext z
  rw [sideViewThree, sideViewThree]
  exact if_congr (by tauto) rfl rfl

/-- Swapping the last two robots in the three-robot configuration does not change the view: the `.none` view of `![p, q, r]` from `o` in frame `π` equals that of `![p, r, q]`, since `sideViewThree` depends only on the disjunction over the three positions. -/
private theorem sideViewSwapLast {d : ℕ} (p q r o : SideWord d)
    (π : Equiv.Perm (Fin d)) :
    hview .none ![p, q, r] o π = hview .none ![p, r, q] o π := by
  funext z
  rw [sideViewThree, sideViewThree]
  exact if_congr (by tauto) rfl rfl

/-- The `.none` view of the doubled pair `![p, q, p]` from `p` in the identity frame `1` equals the view of `![q, p, p]` from `q` in frame `1`: `hframe` with frame `1` is symmetric in its two word arguments, and a word equal to its own `hframe`-image forces every local word to be an `hframe`-image from either centre. -/
private theorem sidePairView {d : ℕ} (p q : SideWord d) :
    hview .none ![p, q, p] p 1 = hview .none ![q, p, p] q 1 := by
  funext z
  rw [sideViewThree, sideViewThree]
  apply if_congr _ rfl rfl
  have cross (x y : SideWord d) (h : x = hframe y 1 z) : y = hframe x 1 z := by
    funext i
    have hi := congrFun h i
    change x i = xor (y i) (z i) at hi
    change y i = xor (x i) (z i)
    rw [hi]
    cases y i <;> cases z i <;> rfl
  have self (x y : SideWord d) (h : x = hframe x 1 z) : y = hframe y 1 z := by
    funext i
    have hi := congrFun h i
    change x i = xor (x i) (z i) at hi
    change y i = xor (y i) (z i)
    cases hz : z i
    · cases hy : y i <;> rfl
    · cases hx : x i <;> simp [hx, hz] at hi
  constructor
  · rintro (h | h | h)
    · exact Or.inl (self p q h)
    · exact Or.inr (Or.inl (cross q p h))
    · exact Or.inl (self p q h)
  · rintro (h | h | h)
    · exact Or.inl (self q p h)
    · exact Or.inr (Or.inl (cross p q h))
    · exact Or.inr (Or.inl (cross p q h))

/-- The transport of a word `w` from the origin `o` to the origin `p`, permuting coordinates by `π`: coordinate `l` of `sideMap p o π w` is `xor (p l) (xor (o (π.symm l)) (w (π.symm l)))`. It sends `o` to `p` (`sideMapSelf`), frames to frames (`sideMapFrame`) and flips to flips (`sideMapFlip`). -/
def sideMap {d : ℕ} (p o : SideWord d) (π : Equiv.Perm (Fin d))
    (w : SideWord d) : SideWord d :=
  fun l => xor (p l) (xor (o (π.symm l)) (w (π.symm l)))

/-- Transporting the origin `o` itself by `sideMap p o π` gives the new origin `p`: the two occurrences of `o (π.symm l)` cancel coordinatewise. -/
private theorem sideMapSelf {d : ℕ} (p o : SideWord d) (π : Equiv.Perm (Fin d)) :
    sideMap p o π o = p := by
  funext l
  change xor (p l) (xor (o (π.symm l)) (o (π.symm l))) = p l
  cases p l <;> cases o (π.symm l) <;> rfl

/-- Transport commutes with framing: `sideMap p o π (hframe o 1 z) = hframe p π z`, so the local word `z` seen from `o` in frame `1` corresponds to the same local word seen from `p` in frame `π` after transport. -/
private theorem sideMapFrame {d : ℕ} (p o : SideWord d) (π : Equiv.Perm (Fin d))
    (z : SideWord d) : sideMap p o π (hframe o 1 z) = hframe p π z := by
  funext l
  change xor (p l) (xor (o (π.symm l)) (xor (o (π.symm l)) (z (π.symm l)))) =
    xor (p l) (z (π.symm l))
  cases p l <;> cases o (π.symm l) <;> cases z (π.symm l) <;> rfl

/-- Transport sends a flip to a flip, relabelling the coordinate by `π`: `sideMap p o π (flipR w i) = flipR (sideMap p o π w) (π i)`. -/
private theorem sideMapFlip {d : ℕ} (p o : SideWord d) (π : Equiv.Perm (Fin d))
    (w : SideWord d) (i : Fin d) :
    sideMap p o π (flipR w i) = flipR (sideMap p o π w) (π i) := by
  funext l
  simp only [sideMap, flipR, Equiv.symm_apply_eq]
  by_cases hl : l = π i <;> cases hp : p l <;> cases ho : o (π.symm l) <;>
    cases hw : w (π.symm l) <;> simp [hl, hp, ho, hw]

/-- For fixed `p`, `o` and `π`, `sideMap p o π` is injective as a function on `SideWord d`: distinct words `v` and `w` are distinguished at the coordinate `π i` where they differ. -/
private theorem sideMapInj {d : ℕ} (p o : SideWord d) (π : Equiv.Perm (Fin d)) :
    Function.Injective (sideMap p o π) := by
  intro v w h
  funext i
  have hi := congrFun h (π i)
  simp only [sideMap, Equiv.symm_apply_apply] at hi
  cases hp : p (π i) <;> cases ho : o i <;> cases hv : v i <;>
    cases hw : w i <;> simp [hp, ho, hv, hw] at hi ⊢

/-- Transport preserves views. If `hq` and `hr` say `sideMap p o π` sends `v` to `q` and `w` to `r` (it sends `o` to `p` by `sideMapSelf`), then the `.none` view of `![p, q, r]` from `p` in frame `π` equals the view of `![o, v, w]` from `o` in frame `1`, via `sideMapFrame` and injectivity (`sideMapInj`). -/
private theorem sideTransport {d : ℕ} (p q r o v w : SideWord d)
    (π : Equiv.Perm (Fin d)) (hq : sideMap p o π v = q) (hr : sideMap p o π w = r) :
    hview .none ![p, q, r] p π = hview .none ![o, v, w] o 1 := by
  funext z
  rw [sideViewThree, sideViewThree]
  apply if_congr _ rfl rfl
  have hz := sideMapFrame p o π z
  have he (x x₀ : SideWord d) (hx : sideMap p o π x₀ = x) :
      (x = hframe p π z) ↔ x₀ = hframe o 1 z :=
    ⟨fun h => sideMapInj p o π (hx.trans (h.trans hz.symm)),
     fun h => hx.symm.trans ((congrArg (sideMap p o π) h).trans hz)⟩
  exact or_congr (he _ _ (sideMapSelf p o π)) (or_congr (he _ _ hq) (he _ _ hr))

/-- Given `π` and coordinates `a` and `i`, there is a permutation `σ` with `σ a = i` that agrees with `π` at every `j` with `π j ≠ π a` and `π j ≠ i`; it is `π` followed by swapping `π a` and `i`. -/
private theorem sidePermExtend {d : ℕ} (π : Equiv.Perm (Fin d)) (a i : Fin d) :
    ∃ σ : Equiv.Perm (Fin d), σ a = i ∧
      ∀ j, π j ≠ π a → π j ≠ i → σ j = π j := by
  refine ⟨π.trans (Equiv.swap (π a) i), ?_, ?_⟩
  · change Equiv.swap (π a) i (π a) = i
    simp
  · intro j hj hi
    exact Equiv.swap_apply_of_ne_of_ne hj hi

/-- The recorded answers of a rule `u` on the three-node configuration at `y` with neighbour coordinates `a` and `b`: `a ≠ b`, `e ≠ a`, `e ≠ b`, `f ≠ a` and `f ≠ b`, together with the moves `endpoint` (the robot at `flipR y a` moves along port `e`), `centre` (the robot at `y` moves along port `f`) and `bent` (the robot at `flipR y f` stays, in the bent configuration with second neighbour `flipR (flipR y a) b`). -/
structure SideAnswers {d : ℕ} (u : HRule) (y : SideWord d)
    (a b e f : Fin d) : Prop where
  ab : a ≠ b
  ea : e ≠ a
  eb : e ≠ b
  fa : f ≠ a
  fb : f ≠ b
  endpoint : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e
  centre : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f
  bent : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1) = none

def sideAdvance (u : HRule) {d : ℕ} (p q r : SideWord d)
    (π : Equiv.Perm (Fin d)) : SideWord d :=
  hdest p π (u.move d (hview .none ![p, q, r] p π))

private theorem sideAdvanceSwap (u : HRule) {d : ℕ} (p q r : SideWord d)
    (π : Equiv.Perm (Fin d)) : sideAdvance u p q r π = sideAdvance u p r q π := by
  unfold sideAdvance
  rw [sideViewSwapLast]

private theorem sideAdvanceAway (u : HRule) {d : ℕ} (p q r s : SideWord d)
    (π : Equiv.Perm (Fin d)) (h : ¬ sideNear p s) : sideAdvance u p q r π ≠ s :=
  sideDestAway π (u.move d (hview .none ![p, q, r] p π)) h

private theorem sideAvoidCentre {d : ℕ} {u : HRule} {y : SideWord d} {a b e f : Fin d}
    (h : SideAnswers u y a b e f) (p : SideWord d) {i j : Fin d} (hij : i ≠ j) :
    ∃ π, sideAdvance u p (flipR p i) (flipR p j) π ≠ flipR p i ∧
      sideAdvance u p (flipR p i) (flipR p j) π ≠ flipR p j := by
  obtain ⟨π, hi, hj⟩ := exists_perm_two h.ab hij
  have hv := sideTransport p (flipR p i) (flipR p j) y (flipR y a) (flipR y b) π
    (by rw [sideMapFlip, sideMapSelf, hi]) (by rw [sideMapFlip, sideMapSelf, hj])
  refine ⟨π, ?_⟩
  rw [sideAdvance, hv, sideViewSwapFirst, h.centre, sideDest, ← hi, ← hj]
  exact ⟨fun he => h.fa (π.injective (sideFlipInj p he)),
    fun he => h.fb (π.injective (sideFlipInj p he))⟩

private theorem sideAvoidEndpoint {d : ℕ} {u : HRule} {y : SideWord d} {a b e f : Fin d}
    (h : SideAnswers u y a b e f) (p : SideWord d) {i j : Fin d} (hij : i ≠ j) :
    ∃ π, sideAdvance u p (flipR p i) (flipR (flipR p i) j) π ≠ flipR p i ∧
      sideAdvance u p (flipR p i) (flipR (flipR p i) j) π ≠ flipR (flipR p i) j := by
  obtain ⟨π, hi, hj⟩ := exists_perm_two h.ab hij
  let o := flipR y a
  have ho : flipR o a = y := flipR_flipR y a
  have hq : sideMap p o π y = flipR p i := calc
    sideMap p o π y = sideMap p o π (flipR o a) := congrArg (sideMap p o π) ho.symm
    _ = flipR p i := by rw [sideMapFlip, sideMapSelf, hi]
  have hr : sideMap p o π (flipR y b) = flipR (flipR p i) j := by
    rw [sideMapFlip, hq, hj]
  have hv := sideTransport p _ _ o y (flipR y b) π hq hr
  refine ⟨π, ?_⟩
  change hview .none ![p, flipR p i, flipR (flipR p i) j] p π =
    hview .none ![flipR y a, y, flipR y b] (flipR y a) 1 at hv
  rw [sideAdvance, hv, h.endpoint, sideDest]
  exact ⟨fun he => h.ea (π.injective ((sideFlipInj p he).trans hi.symm)),
    Ne.symm (sideDoubleNe p hij (π e))⟩

private theorem sideAvoidBent {d : ℕ} {u : HRule} {y : SideWord d} {a b e f : Fin d}
    (h : SideAnswers u y a b e f) (p : SideWord d) {i j k : Fin d}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hq' : p ≠ flipR p i) (hr' : p ≠ flipR (flipR (flipR p i) j) k) :
    ∃ π, sideAdvance u p (flipR p i) (flipR (flipR (flipR p i) j) k) π ≠ flipR p i ∧
      sideAdvance u p (flipR p i) (flipR (flipR (flipR p i) j) k) π ≠
        flipR (flipR (flipR p i) j) k := by
  obtain ⟨π, hi, hj, hk⟩ := exists_perm_three h.fa h.fb h.ab hij hik hjk
  let o := flipR y f
  have ho : flipR o f = y := flipR_flipR y f
  have hq : sideMap p o π y = flipR p i := calc
    sideMap p o π y = sideMap p o π (flipR o f) := congrArg (sideMap p o π) ho.symm
    _ = flipR p i := by rw [sideMapFlip, sideMapSelf, hi]
  have hr : sideMap p o π (flipR (flipR y a) b) = flipR (flipR (flipR p i) j) k := by
    simp only [sideMapFlip, hq, hj, hk]
  have hv := sideTransport p _ _ o y (flipR (flipR y a) b) π hq hr
  change hview .none ![p, flipR p i, flipR (flipR (flipR p i) j) k] p π =
    hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1 at hv
  refine ⟨π, ?_⟩
  rw [sideAdvance, hv, h.bent]
  exact ⟨hq', hr'⟩

private theorem sideAvoidClose {d : ℕ} {u : HRule} {y : SideWord d} {a b e f : Fin d}
    (h : SideAnswers u y a b e f) (p q r : SideWord d)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hc : sideClose q r) (hq : ∃ i, q = flipR p i) :
    ∃ π, sideAdvance u p q r π ≠ q ∧ sideAdvance u p q r π ≠ r := by
  obtain ⟨i, hi⟩ := hq
  subst q
  rcases hc with hn | ⟨j, k, hr⟩
  · rcases hn with he | ⟨j, hr⟩
    · exact (hqr he).elim
    · have hij : i ≠ j := by
        intro he
        subst j
        exact hpr (hr.trans (flipR_flipR p i)).symm
      rw [hr]
      exact sideAvoidEndpoint h p hij
  · have hjk : j ≠ k := by
      intro he
      subst k
      exact hqr (hr.trans (flipR_flipR (flipR p i) j)).symm
    by_cases hij : i = j
    · subst j
      rw [flipR_flipR] at hr
      rw [hr]
      exact sideAvoidCentre h p hjk
    · by_cases hik : i = k
      · subst k
        have he : flipR (flipR (flipR p i) j) i = flipR p j := calc
          _ = flipR (flipR (flipR p i) i) j := sideFlipComm (flipR p i) j i
          _ = _ := by rw [flipR_flipR]
        rw [hr, he]
        exact sideAvoidCentre h p hij
      · rw [hr] at hpr ⊢
        exact sideAvoidBent h p hij hik hjk hpq hpr

/-- Positions in activation order, with the first robot about to move. At a pair
at distance two, the singleton can go first if the pair view prescribes staying. -/
def sideGood (u : HRule) {d : ℕ} (p q r : SideWord d) : Prop :=
  (p ≠ q ∧ p ≠ r ∧ q ≠ r) ∨
  (q = r ∧ ¬ sideNear p q ∧
    (sideClose p q → u.move d (hview .none ![p, q, r] p 1) = none)) ∨
  (p = q ∧ ¬ sideNear p r) ∨
  (p = r ∧ ¬ sideNear p q)

private theorem sideStep {d : ℕ} {u : HRule} {y : SideWord d} {a b e f : Fin d}
    (h : SideAnswers u y a b e f) (p q r : SideWord d) (hs : sideGood u p q r) :
    ∃ π, sideGood u q r (sideAdvance u p q r π) := by
  rcases hs with ⟨hpq, hpr, hqr⟩ | ⟨he, hn, hc⟩ | ⟨he, hn⟩ | ⟨he, hn⟩
  · by_cases hc : sideClose q r
    · suffices ∃ π, sideAdvance u p q r π ≠ q ∧ sideAdvance u p q r π ≠ r by
        obtain ⟨π, hq, hr⟩ := this
        exact ⟨π, Or.inl ⟨hqr, Ne.symm hq, Ne.symm hr⟩⟩
      by_cases hq : ∃ i, q = flipR p i
      · exact sideAvoidClose h p q r hpq hpr hqr hc hq
      · by_cases hr : ∃ i, r = flipR p i
        · obtain ⟨π, h₁, h₂⟩ := sideAvoidClose h p r q hpr hpq (Ne.symm hqr)
            (sideCloseSymm hc) hr
          exact ⟨π, by rw [sideAdvanceSwap u p q r π]; exact ⟨h₂, h₁⟩⟩
        · refine ⟨1, sideAdvanceAway u p q r q 1 ?_, sideAdvanceAway u p q r r 1 ?_⟩
          · rintro (he | he)
            · exact hpq he
            · exact hq he
          · rintro (he | he)
            · exact hpr he
            · exact hr he
    · refine ⟨1, ?_⟩
      by_cases hq : sideAdvance u p q r 1 = q
      · rw [hq]
        exact Or.inr (Or.inr (Or.inr ⟨rfl, fun hn => hc (Or.inl hn)⟩))
      · by_cases hr : sideAdvance u p q r 1 = r
        · rw [hr]
          exact Or.inr (Or.inl ⟨rfl, fun hn => hc (Or.inl hn), fun hh => (hc hh).elim⟩)
        · exact Or.inl ⟨hqr, Ne.symm hq, Ne.symm hr⟩
  · subst r
    refine ⟨1, ?_⟩
    unfold sideAdvance
    cases hm : u.move d (hview .none ![p, q, q] p 1) with
    | none =>
      change sideGood u q q p
      exact Or.inr (Or.inr (Or.inl ⟨rfl, fun hh => hn (sideNearSymm hh)⟩))
    | some i =>
      rw [sideDest]
      change sideGood u q q (flipR p i)
      refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))
      intro hh
      have hclose : sideClose p q := by
        rcases sideNearSymm hh with he | ⟨j, hj⟩
        · exact Or.inl (Or.inr ⟨i, he.symm⟩)
        · exact Or.inr ⟨i, j, hj⟩
      have hcontr : (some i : Option (Fin d)) = none := hm.symm.trans (hc hclose)
      cases hcontr
  · subst q
    refine ⟨1, ?_⟩
    unfold sideAdvance
    cases hm : u.move d (hview .none ![p, p, r] p 1) with
    | none =>
      change sideGood u p r p
      exact Or.inr (Or.inr (Or.inr ⟨rfl, hn⟩))
    | some i =>
      have hself : hdest p 1 (some i) ≠ p := by
        rw [sideDest]
        exact sideFlipNe p _
      exact Or.inl ⟨fun hh => hn (Or.inl hh), Ne.symm hself,
        Ne.symm (sideDestAway 1 (some i) hn)⟩
  · subst r
    refine ⟨1, ?_⟩
    unfold sideAdvance
    cases hm : u.move d (hview .none ![p, q, p] p 1) with
    | none =>
      change sideGood u q p p
      refine Or.inr (Or.inl ⟨rfl, fun hh => hn (sideNearSymm hh), fun _ => ?_⟩)
      exact (congrArg (u.move d) (sidePairView p q).symm).trans hm
    | some i =>
      have hself : hdest p 1 (some i) ≠ p := by
        rw [sideDest]
        exact sideFlipNe p _
      exact Or.inl ⟨fun hh => hn (Or.inl hh.symm), Ne.symm (sideDestAway 1 (some i) hn),
        Ne.symm hself⟩

def sideAct (t : ℕ) : Fin 3 := ⟨t % 3, by omega⟩

def sideSchedule (t : ℕ) : Set (Fin 3) := {sideAct t}

open MobilityMatters.Schedule in
private theorem sideScheduleOk :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order sideSchedule := by
  show IsSequential sideSchedule ∧ RoundRobin sideSchedule
  refine ⟨⟨fun t => ⟨sideAct t, rfl⟩, fun a t => ?_⟩, ⟨1, fun t j hj => ?_⟩⟩
  · refine ⟨t * 3 + a.val, by omega, ?_⟩
    change a = sideAct (t * 3 + a.val)
    apply Fin.ext
    have ha := a.isLt
    change a.val = (t * 3 + a.val) % 3
    omega
  · change ({sideAct t} : Set (Fin 3)) = {(1 : Equiv.Perm (Fin 3)) j}
    have h : sideAct t = j := by
      apply Fin.ext
      simp [sideAct, hj]
    rw [h]
    rfl

private theorem sideActPeriod (t : ℕ) : sideAct (t + 3) = sideAct t := by
  apply Fin.ext
  change (t + 3) % 3 = t % 3
  omega

private theorem sideActNext (t : ℕ) : sideAct (t + 1) ≠ sideAct t := by
  intro h
  have hv : (t + 1) % 3 = t % 3 := congrArg Fin.val h
  omega

private theorem sideActLast (t : ℕ) : sideAct (t + 2) ≠ sideAct t := by
  intro h
  have hv : (t + 2) % 3 = t % 3 := congrArg Fin.val h
  omega

private theorem sideActAll (t : ℕ) (j : Fin 3) :
    j = sideAct t ∨ j = sideAct (t + 1) ∨ j = sideAct (t + 2) := by
  have hj := j.isLt
  have h : j.val = t % 3 ∨ j.val = (t + 1) % 3 ∨ j.val = (t + 2) % 3 := by omega
  rcases h with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

private theorem sideRun (u : HRule) {d : ℕ} (hd : 1 ≤ d) (p₀ q₀ r₀ : SideWord d)
    (hstart : sideGood u p₀ q₀ r₀)
    (hstep : ∀ p q r : SideWord d, sideGood u p q r →
      ∃ π : Equiv.Perm (Fin d), sideGood u q r (sideAdvance u p q r π)) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, ![p₀, q₀, r₀]⟩ := by
  classical
  let frame (p q r : SideWord d) : Equiv.Perm (Fin d) :=
    if h : sideGood u p q r then Classical.choose (hstep p q r h) else 1
  have hframeStep (p q r : SideWord d) (h : sideGood u p q r) :
      sideGood u q r (sideAdvance u p q r (frame p q r)) := by
    dsimp only [frame]
    rw [dif_pos h]
    exact Classical.choose_spec (hstep p q r h)
  let frameAt (c : Fin 3 → SideWord d) (t : ℕ) :=
    frame (c (sideAct t)) (c (sideAct (t + 1))) (c (sideAct (t + 2)))
  let pos (t : ℕ) : Fin 3 → SideWord d :=
    Nat.rec (motive := fun _ => Fin 3 → SideWord d) ![p₀, q₀, r₀] (fun n c =>
      Function.update c (sideAct n)
        (hdest (c (sideAct n)) (frameAt c n)
          (u.move d (hview .none c (c (sideAct n)) (frameAt c n))))) t
  have hpos (t : ℕ) : pos (t + 1) = Function.update (pos t) (sideAct t)
      (hdest (pos t (sideAct t)) (frameAt (pos t) t)
        (u.move d (hview .none (pos t) (pos t (sideAct t)) (frameAt (pos t) t)))) := rfl
  have hv (t : ℕ) :
      hview .none (pos t) (pos t (sideAct t)) (frameAt (pos t) t) =
      hview .none ![pos t (sideAct t), pos t (sideAct (t + 1)), pos t (sideAct (t + 2))]
        (pos t (sideAct t)) (frameAt (pos t) t) := by
    funext z
    rw [sideViewNone, sideViewThree]
    apply if_congr _ rfl rfl
    constructor
    · rintro ⟨j, hj⟩
      rcases sideActAll t j with rfl | rfl | rfl
      · exact Or.inl hj
      · exact Or.inr (Or.inl hj)
      · exact Or.inr (Or.inr hj)
    · rintro (h | h | h)
      · exact ⟨sideAct t, h⟩
      · exact ⟨sideAct (t + 1), h⟩
      · exact ⟨sideAct (t + 2), h⟩
  have hinv (t : ℕ) : sideGood u (pos t (sideAct t)) (pos t (sideAct (t + 1)))
      (pos t (sideAct (t + 2))) := by
    induction t with
    | zero => exact hstart
    | succ t ih =>
      change sideGood u (pos (t + 1) (sideAct (t + 1))) (pos (t + 1) (sideAct (t + 2)))
        (pos (t + 1) (sideAct (t + 3)))
      rw [hpos t, sideActPeriod t, Function.update_of_ne (sideActNext t),
        Function.update_of_ne (sideActLast t), Function.update_self, hv t]
      exact hframeStep _ _ _ ih
  let ex : HExecution Models.axes_hypercube_rr ⟨d, hd, 3, by decide, ![p₀, q₀, r₀]⟩ u :=
    { pos := pos
      active := sideSchedule
      frame := fun t _ => frameAt (pos t) t
      start := rfl
      sched := sideScheduleOk
      step_active := by
        intro t j hj
        change j = sideAct t at hj
        subst j
        change pos (t + 1) (sideAct t) =
          hdest (pos t (sideAct t)) (frameAt (pos t) t)
            (u.move d (hview .none (pos t) (pos t (sideAct t)) (frameAt (pos t) t)))
        rw [hpos t, Function.update_self]
      step_idle := by
        intro t j hj
        change j ≠ sideAct t at hj
        rw [hpos t, Function.update_of_ne hj] }
  have hnever (t : ℕ) : ¬ Gathered (pos t) := by
    intro hg
    have he (i j : Fin 3) : pos t i = pos t j := by
      unfold Gathered at hg
      first
      | exact hg i j
      | exact (hg i).trans (hg j).symm
      | exact (hg i).symm.trans (hg j)
      | obtain ⟨x, hx⟩ := hg
        first
        | exact (hx i).trans (hx j).symm
        | exact (hx i).symm.trans (hx j)
    rcases hinv t with h | h | h | h
    · exact h.1 (he _ _)
    · exact h.2.1 (Or.inl (he _ _))
    · exact h.2 (Or.inl (he _ _))
    · exact h.2 (Or.inl (he _ _))
  intro hsol
  exact (not_gathers_of_forall hnever) (hsol.2 ex)

/-- At the view `R` the robot moves along `a` or `b`, onto a neighbour of `flipR (flipR y a) b`. -/
theorem path3_bad_endOut_high_cOut_tCentre_qStay_rSide (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some a)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1) = none)
    (g : Fin d) (hg : g = a ∨ g = b)
    (hR : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] y 1) = some g) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  refine ⟨3, by decide, ![y, flipR y a, flipR y b], ?_, ⟨1, by simp⟩, ⟨0, by simp⟩,
    ⟨2, by simp⟩, ?_⟩
  · intro j
    fin_cases j <;> simp
  · have ha : SideAnswers u y a b e f := ⟨hab, hea, heb, hfa, hfb, hE, hC, hQ⟩
    apply sideRun u hd y (flipR y a) (flipR y b)
    · exact Or.inl ⟨Ne.symm (sideFlipNe y a), Ne.symm (sideFlipNe y b),
        fun he => hab (sideFlipInj y he)⟩
    · exact sideStep ha

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTAQStayRSide

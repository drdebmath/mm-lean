module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, the endpoint leaves the square, dimension at least 4, the centre leaves the square, the star moves to its centre, Q = stay, R = stay

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #1489
(`path3_bad_endOut_high_cOut_tCentre_qStay`, `HypercubeUPath3EndOutHighCOutTAQStay.lean`), split by
the answer `R` of the rule at the view of the robot at `y` (frame `1`) after three single robots in
the RR order `y, x, z` moved: the centre to `flipR y f`, the leaf `x` to `y`, the endpoint `z` to
`flipR (flipR y a) b`; then the robot at `flipR y f` stayed (`hQ`).  The robot at `y` sees `y`, its
neighbour `flipR y f` and `flipR (flipR y a) b` at distance 2.  Branch: the robot at `y` stays (`hR`).

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, the robot at the bent view stays, then the robot at `y` stays | `path3_bad_endOut_high_cOut_tCentre_qStay_rStay` | PROVED (CONDITIONAL on the stated rule answers) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTAQStayRStay

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- A word on the hypercube of dimension `d`: a Boolean at each coordinate `i : Fin d`. Used throughout this file as the node type, instead of writing `Fin d → Bool` at each occurrence. -/
abbrev RWord (d : ℕ) := Fin d → Bool

/-- Flipping `p` at coordinate `i` and then at coordinate `j` gives the same word as flipping at `j` and then at `i`. No hypothesis on `i` and `j` is needed: the two flips act on distinct coordinates, or on the same coordinate twice. -/
private theorem rFlipComm {d : ℕ} (p : RWord d) (i j : Fin d) :
    flipR (flipR p i) j = flipR (flipR p j) i := by
  funext l
  cases hp : p l <;> by_cases hi : l = i <;> by_cases hj : l = j <;>
    simp [flipR, hp, hi, hj]

/-- Flipping `p` at coordinate `i` changes `p`: `flipR p i ≠ p`. This holds for every `i : Fin d`, since the coordinate `i` itself changes value. -/
private theorem rFlipNe {d : ℕ} (p : RWord d) (i : Fin d) : flipR p i ≠ p := by
  intro h
  have hi := congrFun h i
  cases hp : p i <;> simp [flipR, hp] at hi

/-- From `flipR p i = flipR p j` (for fixed `p`), conclude `i = j`: the coordinate flipped determines the result, so two flips of the same word that agree must have flipped the same coordinate. The hypothesis `h` is the only input. -/
private theorem rFlipIndex {d : ℕ} {p : RWord d} {i j : Fin d}
    (h : flipR p i = flipR p j) : i = j := by
  by_contra hij
  have hi := congrFun h i
  cases hp : p i <;> simp [flipR, hp, hij] at hi

/-- `rEdge p q` means `q` is adjacent to `p` on the hypercube: there is a coordinate `i : Fin d` with `q = flipR p i`, i.e. `q` differs from `p` in exactly the coordinate `i`. -/
def rEdge {d : ℕ} (p q : RWord d) : Prop := ∃ i, q = flipR p i

/-- `rNear p q` means `q` is at distance at most two from `p`: either `q` is adjacent to `p` (`rEdge p q`), or `q` is obtained from `p` by flipping two coordinates, `q = flipR (flipR p i) j` for some `i j : Fin d` (the indices need not be distinct). -/
def rNear {d : ℕ} (p q : RWord d) : Prop :=
  rEdge p q ∨ ∃ i j, q = flipR (flipR p i) j

/-- Adjacency is symmetric: if `h : rEdge p q`, then `rEdge q p`. Flipping `p` at `i` to get `q`, flipping `q` at the same `i` returns to `p`. -/
private theorem rEdgeSymm {d : ℕ} {p q : RWord d} (h : rEdge p q) : rEdge q p := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨i, (flipR_flipR p i).symm⟩

/-- Adjacent words are distinct: if `h : rEdge p q`, then `p ≠ q`. This follows from `rFlipNe`: a single flip never fixes a word. -/
private theorem rEdgeNe {d : ℕ} {p q : RWord d} (h : rEdge p q) : p ≠ q := by
  obtain ⟨i, rfl⟩ := h
  exact (rFlipNe p i).symm

/-- The destination of a robot at `p` under frame `π` that answers `some i` is `flipR p (π i)`: the answer `i` is read in the frame, so the coordinate flipped in the cube is `π i`, and the destination is `hdest p π (some i)`. -/
private theorem rDestSome {d : ℕ} (p : RWord d) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    hdest p π (some i) = flipR p (π i) := by
  funext l
  simp [hdest, hframe, unitW, flipR, Equiv.symm_apply_eq]

/-- With multiplicity `.none`, the view of a robot at `p` under frame `π` at the frame word `z` is `1` if some robot `c j` sits at the node `hframe p π z` seen through the frame, and `0` otherwise. The hypothesis is only the choice of `c`, `p`, `π` and `z`; no robot is assumed present. -/
private theorem rViewNone {d k : ℕ} (c : Fin k → RWord d) (p : RWord d)
    (π : Equiv.Perm (Fin d)) (z : RWord d) :
    hview .none c p π z = if ∃ j, c j = hframe p π z then 1 else 0 := by
  classical
  show min (hcount c (hframe p π z)) 1 = _
  unfold hcount
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    have hp : 0 < (Finset.univ.filter (fun i => c i = hframe p π z)).card :=
      Finset.card_pos.mpr ⟨j, by simp [hj]⟩
    omega
  · have he : Finset.univ.filter (fun i => c i = hframe p π z) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun j _ hj => h ⟨j, hj⟩)
    simp [he]

/-- For the three-robot configuration `![p, q, r]`, some index `j : Fin 3` has entry `x` if and only if `x` is one of the three words: `p = x ∨ q = x ∨ r = x`. -/
private theorem rVectorOcc {d : ℕ} (p q r x : RWord d) :
    (∃ j : Fin 3, (![p, q, r] : Fin 3 → RWord d) j = x) ↔
      p = x ∨ q = x ∨ r = x := by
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

/-- The frame map `hframe p π` is injective in the frame word: distinct frame words `x` and `y` are seen at distinct nodes. The hypotheses are only the robot's word `p` and the coordinate permutation `π`. -/
private theorem rFrameInj {d : ℕ} (p : RWord d) (π : Equiv.Perm (Fin d)) :
    Function.Injective (hframe p π) := by
  intro x y h
  funext i
  have hi := congrFun h (π i)
  simp only [hframe, Equiv.symm_apply_apply] at hi
  cases hp : p (π i) <;> cases hx : x i <;> cases hy : y i <;> simp_all

/-- Transports a word `x` from the identity frame at origin `y` to the frame `π` at origin `q`: first form `hframe y 1 x`, the frame word of `x` relative to `y` in the identity frame, then read that frame word at `q` under `π` via `hframe q π`. No hypothesis on `y`, `q`, `π` or `x` is needed. -/
def rTransport {d : ℕ} (y q : RWord d) (π : Equiv.Perm (Fin d)) (x : RWord d) :
    RWord d := hframe q π (hframe y 1 x)

/-- The transport `rTransport y q π` is injective in `x`: distinct words have distinct transports. The only inputs are the origins `y` and `q` and the permutation `π`; injectivity follows by composing the injectivity of `hframe q π` with that of `hframe y 1`. -/
private theorem rTransportInj {d : ℕ} (y q : RWord d) (π : Equiv.Perm (Fin d)) :
    Function.Injective (rTransport y q π) :=
  (rFrameInj q π).comp (rFrameInj y 1)

/-- Transporting the origin itself sends `y` to `q`: `rTransport y q π y = q`, for every `y`, `q` and `π`. The identity-frame word of `y` relative to itself cancels, leaving the frame at `q`. -/
private theorem rTransportOrigin {d : ℕ} (y q : RWord d) (π : Equiv.Perm (Fin d)) :
    rTransport y q π y = q := by
  funext l
  change xor (q l) (xor (y (π.symm l)) (y (π.symm l))) = q l
  cases q l <;> cases y (π.symm l) <;> rfl

/-- Transport commutes with a single flip, up to `π`: transporting `flipR p i` gives `flipR (rTransport y q π p) (π i)`. Thus a flip at coordinate `i` in the source frame becomes a flip at coordinate `π i` after transport by `π`; no hypothesis on `y`, `q`, `p`, `π` or `i` is needed. -/
private theorem rTransportFlip {d : ℕ} (y q p : RWord d)
    (π : Equiv.Perm (Fin d)) (i : Fin d) :
    rTransport y q π (flipR p i) = flipR (rTransport y q π p) (π i) := by
  funext l
  change xor (q l) (xor (y (π.symm l))
      (xor (p (π.symm l)) (decide (π.symm l = i)))) =
    xor (xor (q l) (xor (y (π.symm l)) (p (π.symm l)))) (decide (l = π i))
  simp only [Equiv.symm_apply_eq]
  cases q l <;> cases y (π.symm l) <;> cases p (π.symm l) <;>
    cases decide (l = π i) <;> rfl

/-- Transporting commutes with taking a frame view: `hframe (rTransport y q π p) π z = rTransport y q π (hframe p 1 z)`. The frame word `z` seen at the transported word under `π` is the transport of the identity-frame view `hframe p 1 z` at `p`; no hypothesis on `y`, `q`, `p`, `π` or `z` is needed. -/
private theorem rTransportFrame {d : ℕ} (y q p : RWord d)
    (π : Equiv.Perm (Fin d)) (z : RWord d) :
    hframe (rTransport y q π p) π z = rTransport y q π (hframe p 1 z) := by
  funext l
  change xor (xor (q l) (xor (y (π.symm l)) (p (π.symm l)))) (z (π.symm l)) =
    xor (q l) (xor (y (π.symm l)) (xor (p (π.symm l)) (z (π.symm l))))
  cases q l <;> cases y (π.symm l) <;> cases p (π.symm l) <;>
    cases z (π.symm l) <;> rfl

/-- A multiplicity-`.none` view is preserved by transport: the view of the transported configuration `![rTransport y q π x₀, rTransport y q π x₁, rTransport y q π x₂]` at the transported observer `rTransport y q π p` under `π` equals the view of `![x₀, x₁, x₂]` at `p` under the identity frame `1`. No hypothesis on `y`, `q`, `x₀`, `x₁`, `x₂`, `p` or `π` is needed. -/
private theorem rTransportView {d : ℕ} (y q x₀ x₁ x₂ p : RWord d)
    (π : Equiv.Perm (Fin d)) :
    hview .none ![rTransport y q π x₀, rTransport y q π x₁, rTransport y q π x₂]
      (rTransport y q π p) π = hview .none ![x₀, x₁, x₂] p 1 := by
  funext z
  simp only [rViewNone, rTransportFrame, rVectorOcc, (rTransportInj y q π).eq_iff]

/-- Swapping the first two entries of the configuration does not change a multiplicity-`.none` view: `hview .none ![p, q, r] v π = hview .none ![q, p, r] v π` for every `p`, `q`, `r`, observer `v` and frame `π`. The view records only which frame words are occupied, not the order of the entries. -/
private theorem rSwapFirstView {d : ℕ} (p q r v : RWord d) (π : Equiv.Perm (Fin d)) :
    hview .none ![p, q, r] v π = hview .none ![q, p, r] v π := by
  funext z
  simp only [rViewNone, rVectorOcc, or_left_comm]

/-- Swapping the last two entries of the configuration does not change a multiplicity-`.none` view: `hview .none ![p, q, r] v π = hview .none ![p, r, q] v π` for every `p`, `q`, `r`, observer `v` and frame `π`. -/
private theorem rSwapLastView {d : ℕ} (p q r v : RWord d) (π : Equiv.Perm (Fin d)) :
    hview .none ![p, q, r] v π = hview .none ![p, r, q] v π := by
  funext z
  simp only [rViewNone, rVectorOcc, or_comm]

/-- The view at `q` of the configuration `![q, p, q]` under the identity frame equals the view at `p` of `![p, q, q]`. In both views the observer sees itself (frame word all `false`) and the other word, so the two views agree although the observer and the repeated entry are interchanged. -/
private theorem rPairView {d : ℕ} (p q : RWord d) :
    hview .none ![q, p, q] q 1 = hview .none ![p, q, q] p 1 := by
  funext z
  have hself (v : RWord d) : v = hframe v 1 z ↔ ∀ i, z i = false := by
    constructor
    · intro h i
      have hi := congrFun h i
      change v i = xor (v i) (z i) at hi
      cases hv : v i <;> cases hz : z i <;> simp [hv, hz] at hi ⊢
    · intro h
      funext i
      change v i = xor (v i) (z i)
      rw [h i]
      cases v i <;> rfl
  have hcross : p = hframe q 1 z ↔ q = hframe p 1 z := by
    constructor
    · intro h
      funext i
      have hi := congrFun h i
      change p i = xor (q i) (z i) at hi
      change q i = xor (p i) (z i)
      cases hp : p i <;> cases hq : q i <;> cases hz : z i <;> simp [hp, hq, hz] at hi ⊢
    · intro h
      funext i
      have hi := congrFun h i
      change q i = xor (p i) (z i) at hi
      change p i = xor (q i) (z i)
      cases hp : p i <;> cases hq : q i <;> cases hz : z i <;> simp [hp, hq, hz] at hi ⊢
  simp only [rViewNone, rVectorOcc, hself, hcross, or_comm, or_left_comm, or_self]

/-- The destination of the robot at `p` under rule `u`, in the configuration `![p, q, r]` and frame `π`: apply `u.move d` to the multiplicity-`.none` view of that configuration at `p` under `π`, then convert the answer with `hdest p π`. An answer of `.none` leaves the robot at `p`; an answer `some i` moves it to `flipR p (π i)`. No hypothesis on `u`, `p`, `q`, `r` or `π` is needed. -/
def rMove {d : ℕ} (u : HRule) (p q r : RWord d) (π : Equiv.Perm (Fin d)) :
    RWord d := hdest p π (u.move d (hview .none ![p, q, r] p π))

/-- A single step `rMove u p q r π` either stays at `p` (when the rule answers `.none`) or moves to a neighbour of `p` (when it answers `some i`, the destination `flipR p (π i)` satisfies `rEdge p (rMove u p q r π)`). No hypothesis on `u`, `p`, `q`, `r` or `π` is needed. -/
private theorem rMoveStep {d : ℕ} (u : HRule) (p q r : RWord d) (π : Equiv.Perm (Fin d)) :
    rMove u p q r π = p ∨ rEdge p (rMove u p q r π) := by
  unfold rMove
  cases u.move d (hview .none ![p, q, r] p π) with
  | none => exact Or.inl rfl
  | some i => exact Or.inr ⟨π i, rDestSome p π i⟩

/-- The move of the robot at `p` does not depend on the order of the other two robots: `rMove u p q r π = rMove u p r q π` for every rule `u` and frame `π`. This follows from `rSwapLastView`: swapping `q` and `r` leaves the view at `p` unchanged. -/
private theorem rMoveSwap {d : ℕ} (u : HRule) (p q r : RWord d) (π : Equiv.Perm (Fin d)) :
    rMove u p q r π = rMove u p r q π := by
  unfold rMove
  rw [rSwapLastView p q r p π]

/-- The three move properties of a rule `u` that the rest of this file transports from one configuration to all others, each witnessed by some frame `π`. `centre`: for every word `p` and distinct coordinates `i ≠ j`, the robot at `p` in the configuration `![p, flipR p i, flipR p j]` moves, under some frame, to a word different from both neighbours `flipR p i` and `flipR p j`. `endpoint`: for every word `q` and distinct `i ≠ j`, the robot at `flipR q i` in the configuration `![flipR q i, q, flipR q j]` moves, under some frame, to a word different from `q`. `bent`: for every word `q` and distinct `i, j, l` (`i ≠ j`, `i ≠ l`, `j ≠ l`), the robot at `flipR q i` in the configuration `![flipR q i, q, flipR (flipR q j) l]` stays at `flipR q i` under some frame. No hypothesis on `u` is needed to state the properties; the hypotheses are the distinctness conditions in each field. -/
structure RChoices {d : ℕ} (u : HRule) : Prop where
  centre : ∀ (p : RWord d) (i j : Fin d), i ≠ j →
    ∃ π, rMove u p (flipR p i) (flipR p j) π ≠ flipR p i ∧
      rMove u p (flipR p i) (flipR p j) π ≠ flipR p j
  endpoint : ∀ (q : RWord d) (i j : Fin d), i ≠ j →
    ∃ π, rMove u (flipR q i) q (flipR q j) π ≠ q
  bent : ∀ (q : RWord d) (i j l : Fin d), i ≠ j → i ≠ l → j ≠ l →
    ∃ π, rMove u (flipR q i) q (flipR (flipR q j) l) π = flipR q i

/-- From the rule `u`'s answers at the single configuration `![flipR y a, y, flipR y b]` under the identity frame `1`, conclude `RChoices (d := d) u`. The hypotheses `hab : a ≠ b`, `hea : e ≠ a`, `hfa : f ≠ a` and `hfb : f ≠ b` keep the three coordinates distinct as needed. The answer `hE` says the robot at `flipR y a` answers `some e`, `hC` says the robot at `y` answers `some f`, and `hQ` says the robot at `flipR y f` in the configuration `![flipR y f, y, flipR (flipR y a) b]` answers `none`. The proof transports these three answers to every `p` and `q` by coordinate permutations. -/
private theorem rChoicesOfRule {d : ℕ} (u : HRule) (y : RWord d) (a b e f : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (hfa : f ≠ a) (hfb : f ≠ b)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1) = none) :
    RChoices (d := d) u := by
  constructor
  · intro p i j hij
    obtain ⟨π, ha, hb⟩ := exists_perm_two hab hij
    have hv := rTransportView y p (flipR y a) y (flipR y b) y π
    simp only [rTransportFlip, rTransportOrigin, ha, hb] at hv
    have hm : rMove u p (flipR p i) (flipR p j) π = flipR p (π f) := by
      unfold rMove
      rw [rSwapFirstView p (flipR p i) (flipR p j) p π, hv, hC, rDestSome]
    refine ⟨π, ?_, ?_⟩
    · rw [hm]
      exact fun h => hfa (π.injective ((rFlipIndex h).trans ha.symm))
    · rw [hm]
      exact fun h => hfb (π.injective ((rFlipIndex h).trans hb.symm))
  · intro q i j hij
    obtain ⟨π, ha, hb⟩ := exists_perm_two hab hij
    have hv := rTransportView y q (flipR y a) y (flipR y b) (flipR y a) π
    simp only [rTransportFlip, rTransportOrigin, ha, hb] at hv
    refine ⟨π, ?_⟩
    unfold rMove
    rw [hv, hE, rDestSome]
    intro h
    have he : flipR q (π e) = flipR q i := by
      calc
        flipR q (π e) = flipR (flipR (flipR q i) i) (π e) := by rw [flipR_flipR]
        _ = flipR (flipR (flipR q i) (π e)) i := rFlipComm (flipR q i) i (π e)
        _ = flipR q i := congrArg (fun z => flipR z i) h
    exact hea (π.injective ((rFlipIndex he).trans ha.symm))
  · intro q i j l hij hil hjl
    obtain ⟨π, hf, ha, hb⟩ := exists_perm_three hfa hfb hab hij hil hjl
    have hv := rTransportView y q (flipR y f) y (flipR (flipR y a) b) (flipR y f) π
    simp only [rTransportFlip, rTransportOrigin, hf, ha, hb] at hv
    refine ⟨π, ?_⟩
    unfold rMove
    rw [hv, hQ]
    rfl

/-- If `p ≠ r` and `r` is not adjacent to `p` (`¬ rEdge p r`), then for every frame `π` the robot at `p` does not move to `r`: `rMove u p q r π ≠ r`. The middle word `q` plays no role in the hypotheses. This follows from `rMoveStep`: the move either stays at `p`, which differs from `r` by `hpr`, or goes to a neighbour of `p`, which `r` is not by `hr`. -/
private theorem rMoveAway {d : ℕ} (u : HRule) {p q r : RWord d}
    (hpr : p ≠ r) (hr : ¬ rEdge p r) (π : Equiv.Perm (Fin d)) :
    rMove u p q r π ≠ r := by
  intro h
  rcases rMoveStep u p q r π with hs | hs
  · exact hpr (hs.symm.trans h)
  · exact hr (h ▸ hs)

/-- Given `hc : RChoices (d := d) u`, a word `q` adjacent to `p` (`hq : rEdge p q`), a word `r` not adjacent to `p` (`hr : ¬ rEdge p r`), and `hpr : p ≠ r` and `hqr : q ≠ r`, there is a frame `π` with two properties: whenever `rNear q r` holds, the robot at `p` does not move to `q` (`rMove u p q r π ≠ q`), and unconditionally it does not move to `r` (`rMove u p q r π ≠ r`). The second property is `rMoveAway`; the first uses `hc.endpoint` when `q` and `r` are adjacent and `hc.bent` when `r` is two flips from `q`. -/
private theorem rOneNeighbour {d : ℕ} {u : HRule} (hc : RChoices (d := d) u)
    {p q r : RWord d} (hq : rEdge p q) (hr : ¬ rEdge p r) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∃ π, (rNear q r → rMove u p q r π ≠ q) ∧ rMove u p q r π ≠ r := by
  classical
  obtain ⟨π, hπ⟩ : ∃ π, rNear q r → rMove u p q r π ≠ q := by
    by_cases hn : rNear q r
    · obtain ⟨i, rfl⟩ := rEdgeSymm hq
      rcases hn with ⟨j, rfl⟩ | ⟨j, l, rfl⟩
      · have hij : i ≠ j := fun h => hpr (by rw [h])
        obtain ⟨π, h⟩ := hc.endpoint q i j hij
        exact ⟨π, fun _ => h⟩
      · have hij : i ≠ j := by
          intro h
          subst j
          exact hr ⟨l, rfl⟩
        have hil : i ≠ l := by
          intro h
          subst l
          exact hr ⟨j, rFlipComm q j i⟩
        have hjl : j ≠ l := by
          intro h
          subst l
          exact hqr (flipR_flipR q j).symm
        obtain ⟨π, h⟩ := hc.bent q i j l hij hil hjl
        exact ⟨π, fun _ he => rFlipNe q i (h.symm.trans he)⟩
    · exact ⟨1, fun h => (hn h).elim⟩
  exact ⟨π, hπ, rMoveAway u hpr hr π⟩

/-- Given `hc : RChoices (d := d) u` and pairwise distinct words `hpq : p ≠ q`, `hpr : p ≠ r` and `hqr : q ≠ r`, there is a frame `π` such that the robot at `p` avoids both other words when they are near: `rNear q r → rMove u p q r π ≠ q` and `rNear r q → rMove u p q r π ≠ r`. The case split is on adjacency of `p` to `q` and to `r`: both adjacent uses `hc.centre`, exactly one adjacent uses `rOneNeighbour`, and neither uses `rMoveAway` under the identity frame. -/
theorem rFindFrame {d : ℕ} {u : HRule} (hc : RChoices (d := d) u)
    {p q r : RWord d} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∃ π, (rNear q r → rMove u p q r π ≠ q) ∧
      (rNear r q → rMove u p q r π ≠ r) := by
  classical
  by_cases hq : rEdge p q
  · by_cases hr : rEdge p r
    · obtain ⟨i, rfl⟩ := hq
      obtain ⟨j, rfl⟩ := hr
      have hij : i ≠ j := fun h => hqr (by rw [h])
      obtain ⟨π, hi, hj⟩ := hc.centre p i j hij
      exact ⟨π, fun _ => hi, fun _ => hj⟩
    · obtain ⟨π, h₁, h₂⟩ := rOneNeighbour hc hq hr hpr hqr
      exact ⟨π, h₁, fun _ => h₂⟩
  · by_cases hr : rEdge p r
    · obtain ⟨π, h₁, h₂⟩ := rOneNeighbour hc hr hq hpq hqr.symm
      refine ⟨π, ?_, ?_⟩
      · rw [rMoveSwap u p q r π]
        exact fun _ => h₂
      · rw [rMoveSwap u p q r π]
        exact h₁
    · exact ⟨1, fun _ h => rMoveAway u hpq hq 1 (by rwa [rMoveSwap u p r q 1]),
        fun _ => rMoveAway u hpr hr 1⟩

/-- The specification a frame `π` must satisfy for the configuration `![p, q, r]` under rule `u`. If any two of `p, q, r` are equal (`p = q ∨ p = r ∨ q = r`), then `π` must be the identity `1`. If the three words are pairwise distinct (`p ≠ q`, `p ≠ r`, `q ≠ r`), then the robot at `p` avoids `q` whenever `rNear q r` and avoids `r` whenever `rNear r q`. This is exactly the conjunction of the two conditions that `rFindFrame` produces in the distinct case, with the identity-frame requirement added for repeated words. -/
def rFrameSpec {d : ℕ} (u : HRule) (p q r : RWord d) (π : Equiv.Perm (Fin d)) :
    Prop :=
  (p = q ∨ p = r ∨ q = r → π = 1) ∧
    (p ≠ q → p ≠ r → q ≠ r →
      (rNear q r → rMove u p q r π ≠ q) ∧ (rNear r q → rMove u p q r π ≠ r))

/-- The adversary's choice of frame for the configuration `![p, q, r]` under rule `u`, given `hc : RChoices (d := d) u`. If any two of `p, q, r` are equal, the frame is the identity `1`; otherwise it is a frame chosen from `rFindFrame` (via `Classical.choose`) satisfying the two near-avoidance conditions. The definition is noncomputable because the distinct case uses classical choice. `rAdversarySpec` shows the result satisfies `rFrameSpec u p q r`. -/
noncomputable def rAdversary {d : ℕ} {u : HRule} (hc : RChoices (d := d) u)
    (p q r : RWord d) : Equiv.Perm (Fin d) := by
  classical
  exact if h : p = q ∨ p = r ∨ q = r then 1 else
    Classical.choose (rFindFrame hc (fun e => h (Or.inl e))
      (fun e => h (Or.inr (Or.inl e))) (fun e => h (Or.inr (Or.inr e))))

/-- For every rule `u`, every `hc : RChoices (d := d) u` and every triple `p q r` of words — no distinctness hypothesis is needed — the frame chosen by `rAdversary hc p q r` satisfies `rFrameSpec u p q r (rAdversary hc p q r)`: it is the identity when two words coincide, and otherwise it is the frame supplied by `rFindFrame`. -/
private theorem rAdversarySpec {d : ℕ} {u : HRule} (hc : RChoices (d := d) u)
    (p q r : RWord d) : rFrameSpec u p q r (rAdversary hc p q r) := by
  classical
  unfold rAdversary
  split
  next h =>
    refine ⟨fun _ => rfl, fun hpq hpr hqr => ?_⟩
    rcases h with h | h | h
    · exact (hpq h).elim
    · exact (hpr h).elim
    · exact (hqr h).elim
  next h =>
    refine ⟨fun he => (h he).elim, fun _ _ _ => ?_⟩
    exact Classical.choose_spec (rFindFrame hc (fun e => h (Or.inl e))
      (fun e => h (Or.inr (Or.inl e))) (fun e => h (Or.inr (Or.inr e))))

/-- At least two nodes are occupied. If two robots share a node, the other occupied
node is nonadjacent. -/
structure RSafe {d : ℕ} (p q r : RWord d) : Prop where
  distinct : p = q → q = r → False
  pq : p = q → ¬ rEdge p r
  pr : p = r → ¬ rEdge p q
  qr : q = r → ¬ rEdge q p

/-- An ordered triple of words on the hypercube of dimension `d`, `RWord d × RWord d × RWord d`. In this file a triple represents the three robots' current positions, in round-robin order: the first component is the robot that moves next. `rTrace` steps such a triple, and `RSafe` states a safety invariant for one. -/
abbrev RTriple (d : ℕ) := RWord d × RWord d × RWord d

/-- A frame-choosing function for the three-robot trace: given the current triple `p q r` of words, it returns the coordinate permutation `Equiv.Perm (Fin d)` used as the frame for the robot at `p`'s move. The adversary's choice `rAdversary hc` is one such function, and `rTraceSafe` assumes `F : RFrames d` satisfies `rFrameSpec` at every triple. -/
abbrev RFrames (d : ℕ) := RWord d → RWord d → RWord d → Equiv.Perm (Fin d)

/-- The round-robin trace of three robots under rule `u` and frame function `F : RFrames d`, starting from the triple `init : RTriple d`. At time `0` it is `init`. At each successor step, with `s` the triple at the previous time, the first robot moves from `s.1` via `rMove u s.1 s.2.1 s.2.2 (F s.1 s.2.1 s.2.2)`, and the triple rotates to `(s.2.1, s.2.2, <moved first robot>)`, so the next robot becomes first. Thus each step moves exactly one robot, cyclically in the order first, second, third. -/
def rTrace {d : ℕ} (u : HRule) (F : RFrames d) (init : RTriple d) :
    ℕ → RTriple d
  | 0 => init
  | t + 1 =>
    let s := rTrace u F init t
    (s.2.1, s.2.2, rMove u s.1 s.2.1 s.2.2 (F s.1 s.2.1 s.2.2))

/-- If the last robot joined or stayed at `q`, the singleton at `p` must stay
whenever `p` and `q` are within two flips. -/
private theorem rSingletonStays {d : ℕ} (u : HRule) (F : RFrames d)
    (hF : ∀ p q r, rFrameSpec u p q r (F p q r)) {v p q : RWord d}
    (hpq : p ≠ q) (hn : rNear q p) (hs : RSafe v p q)
    (hmove : rMove u v p q (F v p q) = q) :
    rMove u p q q (F p q q) = p := by
  classical
  by_cases hvq : v = q
  · subst v
    have h₀ := (hF q p q).1 (Or.inr (Or.inl rfl))
    have h₁ := (hF p q q).1 (Or.inr (Or.inr rfl))
    have hm : u.move d (hview .none ![q, p, q] q 1) = none := by
      cases h : u.move d (hview .none ![q, p, q] q 1) with
      | none => rfl
      | some i =>
        rw [h₀, rMove, h, rDestSome] at hmove
        exact (rFlipNe q _ hmove).elim
    rw [h₁, rMove, ← rPairView p q, hm]
    rfl
  · by_cases hvp : v = p
    · subst v
      rcases rMoveStep u p p q (F p p q) with h | h
      · exact (hpq (h.symm.trans hmove)).elim
      · rw [hmove] at h
        exact (hs.pq rfl h).elim
    · exact (((hF v p q).2 hvp hvq hpq).2 hn hmove).elim

/-- Safety is preserved along the trace. Given `u`, a frame function `F : RFrames d` satisfying `hF : ∀ p q r, rFrameSpec u p q r (F p q r)` at every triple, an initial triple `init` with `hinit : RSafe init.1 init.2.1 init.2.2`, and `hinitQR : init.2.1 ≠ init.2.2` (the second and third robots start at different nodes), every time `t` satisfies `RSafe (rTrace u F init t).1 (rTrace u F init t).2.1 (rTrace u F init t).2.2`. The proof is by strong induction on `t`, using `hF` to keep the moving robot away from a near neighbour. -/
private theorem rTraceSafe {d : ℕ} (u : HRule) (F : RFrames d)
    (hF : ∀ p q r, rFrameSpec u p q r (F p q r)) (init : RTriple d)
    (hinit : RSafe init.1 init.2.1 init.2.2) (hinitQR : init.2.1 ≠ init.2.2) :
    ∀ t, RSafe (rTrace u F init t).1 (rTrace u F init t).2.1 (rTrace u F init t).2.2 := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    cases t with
    | zero => exact hinit
    | succ t =>
      let p := (rTrace u F init t).1
      let q := (rTrace u F init t).2.1
      let r := (rTrace u F init t).2.2
      let w := rMove u p q r (F p q r)
      have hs : RSafe p q r := ih t (by omega)
      have hw : w = p ∨ rEdge p w := rMoveStep u p q r (F p q r)
      have hq : w = q → ¬ rEdge q r := by
        intro he ha
        by_cases hpq : p = q
        · apply hs.pq hpq
          simpa only [hpq] using ha
        by_cases hpr : p = r
        · apply hs.pr hpr
          simpa only [hpr] using rEdgeSymm ha
        exact ((hF p q r).2 hpq hpr (rEdgeNe ha)).1 (Or.inl ha) he
      have hr : w = r → ¬ rEdge r q := by
        intro he ha
        by_cases hpq : p = q
        · apply hs.pq hpq
          simpa only [hpq] using rEdgeSymm ha
        by_cases hpr : p = r
        · apply hs.pr hpr
          simpa only [hpr] using ha
        exact ((hF p q r).2 hpq hpr (rEdgeNe ha).symm).2 (Or.inl ha) he
      change RSafe q r w
      refine ⟨?_, ?_, fun h => hq h.symm, fun h => hr h.symm⟩
      · intro hqr hrw
        have hwq : w = q := hrw.symm.trans hqr.symm
        rcases hw with he | he
        · exact hs.distinct (he.symm.trans hwq) hqr
        · rw [hwq] at he
          exact hs.qr hqr (rEdgeSymm he)
      · intro hqr ha
        have hpq : p ≠ q := fun h => hs.distinct h hqr
        rcases hw with he | he
        · rw [he] at ha
          exact hs.qr hqr ha
        have hn : rNear q p := by
          obtain ⟨i, hi⟩ := ha
          obtain ⟨j, hj⟩ := rEdgeSymm he
          exact Or.inr ⟨i, j, hi ▸ hj⟩
        cases t with
        | zero => exact hinitQR hqr
        | succ n =>
          let v := (rTrace u F init n).1
          have hlast : RSafe v p q := ih n (by omega)
          have hlastMove : rMove u v p q (F v p q) = q := hqr.symm
          have he : w = p := by
            change rMove u p q r (F p q r) = p
            rw [← hqr]
            exact rSingletonStays u F hF hpq hn hlast hlastMove
          rw [he] at ha
          exact hs.qr hqr ha

def rActive (t : ℕ) : Fin 3 := ⟨t % 3, by omega⟩

private theorem rActivePeriod (t : ℕ) : rActive (t + 3) = rActive t := by
  apply Fin.ext
  change (t + 3) % 3 = t % 3
  omega

private theorem rActiveDifferent (t : ℕ) :
    rActive t ≠ rActive (t + 1) ∧ rActive t ≠ rActive (t + 2) ∧
      rActive (t + 1) ≠ rActive (t + 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
    have e := congrArg Fin.val h <;> simp only [rActive] at e <;> omega

private theorem rActiveCover (t : ℕ) (j : Fin 3) :
    j = rActive t ∨ j = rActive (t + 1) ∨ j = rActive (t + 2) := by
  by_contra h
  push Not at h
  have h₀ : j.val ≠ t % 3 := fun e => h.1 (Fin.ext e)
  have h₁ : j.val ≠ (t + 1) % 3 := fun e => h.2.1 (Fin.ext e)
  have h₂ : j.val ≠ (t + 2) % 3 := fun e => h.2.2 (Fin.ext e)
  have hj := j.isLt
  omega

def rPosition {d : ℕ} (s : ℕ → RTriple d) (t : ℕ) (j : Fin 3) : RWord d :=
  if j = rActive t then (s t).1
  else if j = rActive (t + 1) then (s t).2.1
  else (s t).2.2

private theorem rPositionFirst {d : ℕ} (s : ℕ → RTriple d) (t : ℕ) :
    rPosition s t (rActive t) = (s t).1 := by
  simp [rPosition]

private theorem rPositionSecond {d : ℕ} (s : ℕ → RTriple d) (t : ℕ) :
    rPosition s t (rActive (t + 1)) = (s t).2.1 := by
  simp [rPosition, (rActiveDifferent t).1.symm]

private theorem rPositionThird {d : ℕ} (s : ℕ → RTriple d) (t : ℕ) :
    rPosition s t (rActive (t + 2)) = (s t).2.2 := by
  simp [rPosition, (rActiveDifferent t).2.1.symm, (rActiveDifferent t).2.2.symm]

private theorem rPositionOcc {d : ℕ} (s : ℕ → RTriple d) (t : ℕ) (x : RWord d) :
    (∃ j, rPosition s t j = x) ↔ (s t).1 = x ∨ (s t).2.1 = x ∨ (s t).2.2 = x := by
  constructor
  · rintro ⟨j, hj⟩
    rcases rActiveCover t j with h | h | h
    · exact Or.inl (by simpa only [h, rPositionFirst] using hj)
    · exact Or.inr (Or.inl (by simpa only [h, rPositionSecond] using hj))
    · exact Or.inr (Or.inr (by simpa only [h, rPositionThird] using hj))
  · rintro (h | h | h)
    · exact ⟨rActive t, (rPositionFirst s t).trans h⟩
    · exact ⟨rActive (t + 1), (rPositionSecond s t).trans h⟩
    · exact ⟨rActive (t + 2), (rPositionThird s t).trans h⟩

private theorem rPositionView {d : ℕ} (s : ℕ → RTriple d) (t : ℕ) (p : RWord d)
    (π : Equiv.Perm (Fin d)) :
    hview .none (rPosition s t) p π = hview .none ![(s t).1, (s t).2.1, (s t).2.2] p π := by
  funext z
  simp only [rViewNone, rPositionOcc, rVectorOcc]

theorem rSchedule :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order
      (fun t => ({rActive t} : Set (Fin 3))) := by
  refine ⟨⟨fun t => ⟨rActive t, rfl⟩, fun a t => ?_⟩, ⟨1, fun t j hj => ?_⟩⟩
  · refine ⟨t * 3 + a.val, by omega, ?_⟩
    show a = rActive (t * 3 + a.val)
    apply Fin.ext
    change a.val = (t * 3 + a.val) % 3
    have ha := a.isLt
    omega
  · have he : rActive t = j := Fin.ext hj
    change ({rActive t} : Set (Fin 3)) = {j}
    rw [he]

def rExecution {d : ℕ} (hd : 1 ≤ d) (u : HRule) (F : RFrames d) (init : RTriple d) :
    HExecution Models.axes_hypercube_rr
      ⟨d, hd, 3, by decide, rPosition (rTrace u F init) 0⟩ u where
  pos := rPosition (rTrace u F init)
  active := fun t => {rActive t}
  frame := fun t _ =>
    let s := rTrace u F init t
    F s.1 s.2.1 s.2.2
  start := rfl
  step_active t j hj := by
    have he : j = rActive t := hj
    subst j
    let s := rTrace u F init
    let π := F (s t).1 (s t).2.1 (s t).2.2
    change rPosition s (t + 1) (rActive t) =
      hdest (rPosition s t (rActive t)) π
        (u.move d (hview .none (rPosition s t) (rPosition s t (rActive t)) π))
    have hleft : rPosition s (t + 1) (rActive t) = (s (t + 1)).2.2 := by
      rw [← rActivePeriod t]
      exact rPositionThird s (t + 1)
    rw [hleft, rPositionFirst, rPositionView]
    rfl
  step_idle t j hj := by
    have hne : j ≠ rActive t := hj
    let s := rTrace u F init
    change rPosition s (t + 1) j = rPosition s t j
    rcases rActiveCover t j with h | h | h
    · exact (hne h).elim
    · rw [h, rPositionFirst, rPositionSecond]
      rfl
    · rw [h]
      have hnext : rPosition s (t + 1) (rActive (t + 2)) = (s (t + 1)).2.1 :=
        rPositionSecond s (t + 1)
      rw [hnext, rPositionThird]
      rfl
  sched := rSchedule

/-- At the view `R` the robot stays. -/
theorem path3_bad_endOut_high_cOut_tCentre_qStay_rStay (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some a)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1) = none)
    (hR : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] y 1) = none) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  -- The invariant applies from the initial path using only the centre, endpoint and Q answers.
  -- The branch's fixed contract also records the dimension bound and the other rule answers.
  have _ := hd4
  have _ := heb
  have _ := hA
  have _ := hT
  have _ := hR
  let hc := rChoicesOfRule u y a b e f hab hea hfa hfb hE hC hQ
  let F : RFrames d := rAdversary hc
  let init : RTriple d := (y, flipR y a, flipR y b)
  let s := rTrace u F init
  have hqr : flipR y a ≠ flipR y b := fun h => hab (rFlipIndex h)
  have hinit : RSafe init.1 init.2.1 init.2.2 :=
    ⟨fun _ h => hqr h, fun h => (rFlipNe y a h.symm).elim,
      fun h => (rFlipNe y b h.symm).elim, fun h => (hqr h).elim⟩
  have hs : ∀ t, RSafe (s t).1 (s t).2.1 (s t).2.2 :=
    rTraceSafe u F (rAdversarySpec hc) init hinit hqr
  refine ⟨3, by decide, rPosition s 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rcases (rPositionOcc s 0 _).mp ⟨j, rfl⟩ with h | h | h
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h.symm)
  · exact ⟨rActive 1, rPositionSecond s 0⟩
  · exact ⟨rActive 0, rPositionFirst s 0⟩
  · exact ⟨rActive 2, rPositionThird s 0⟩
  · intro hu
    let E := rExecution hd u F init
    refine not_gathers_of_forall (pos := E.pos) (fun t hg => ?_) (hu.2 E)
    have h₀ : rPosition s t (rActive t) = rPosition s t (rActive (t + 1)) := hg _ _
    have h₁ : rPosition s t (rActive (t + 1)) = rPosition s t (rActive (t + 2)) := hg _ _
    rw [rPositionFirst, rPositionSecond] at h₀
    rw [rPositionSecond, rPositionThird] at h₁
    exact (hs t).distinct h₀ h₁

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTAQStayRStay

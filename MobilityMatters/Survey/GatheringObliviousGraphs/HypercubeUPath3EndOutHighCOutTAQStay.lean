module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, the endpoint leaves the square, dimension at least 4, the centre leaves the square, the star moves to its centre, Q = stay

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #1454
(`path3_bad_endOut_high_cOut_tCentre`, `HypercubeUPath3EndOutHighCOutTA.lean`), split by the
answer `Q` of the rule at the view reached by three single robots in the order `y, x, z`: the
centre leaves along `f` (`hC`), the leaf `x` moves to the centre `y` (`hT`), the endpoint `z`
leaves along `a` (`hE`); then the robot at `flipR y f` (frame `1`) sees `flipR y f`, its
neighbour `y` and `flipR (flipR y a) b` at distance 3.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, the robot at the bent view stays | `path3_bad_endOut_high_cOut_tCentre_qStay` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTAQStay

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- A word of dimension `d`: a function from the coordinate index type `Fin d` to `Bool`, used here as a vertex of the `d`-dimensional hypercube. -/
abbrev QWord (d : ℕ) := Fin d → Bool

/-- Flipping coordinate `i` and then coordinate `j` in the word `p` gives the same result as flipping `j` and then `i`; no hypothesis on `i` and `j` is needed. -/
private theorem qFlipComm {d : ℕ} (p : QWord d) (i j : Fin d) :
    flipR (flipR p i) j = flipR (flipR p j) i := by
  funext l
  change xor (xor (p l) (decide (l = i))) (decide (l = j)) =
    xor (xor (p l) (decide (l = j))) (decide (l = i))
  cases p l <;> cases (decide (l = i)) <;> cases (decide (l = j)) <;> rfl

/-- Flipping coordinate `i` in the word `p` changes `p`: `flipR p i` is never equal to `p` itself. -/
private theorem qFlipNe {d : ℕ} (p : QWord d) (i : Fin d) : flipR p i ≠ p := by
  intro h
  have hi := congrFun h i
  cases hp : p i <;> simp [flipR, hp] at hi

/-- If flipping `p` at `i` and flipping `p` at `j` give the same word, i.e. the hypothesis `h : flipR p i = flipR p j`, then the coordinates must agree, `i = j`. -/
private theorem qFlipIndex {d : ℕ} {p : QWord d} {i j : Fin d}
    (h : flipR p i = flipR p j) : i = j := by
  by_contra hij
  have hi := congrFun h i
  cases hp : p i <;> simp [flipR, hp, hij] at hi

/-- `qEdge p q` says that `q` is obtained from `p` by flipping a single coordinate: there exists an index `i : Fin d` with `q = flipR p i`. -/
def qEdge {d : ℕ} (p q : QWord d) : Prop :=
  ∃ i, q = flipR p i

/-- `qNear p q` says that `q` is obtained from `p` by one flip, i.e. `qEdge p q`, or by two successive flips: there exist indices `i j : Fin d` with `q = flipR (flipR p i) j`. -/
def qNear {d : ℕ} (p q : QWord d) : Prop :=
  qEdge p q ∨ ∃ i j, q = flipR (flipR p i) j

/-- Adjacency along one flip is symmetric: from the hypothesis `h : qEdge p q` it follows that `qEdge q p`. -/
private theorem qEdgeSymm {d : ℕ} {p q : QWord d} (h : qEdge p q) : qEdge q p := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨i, (flipR_flipR p i).symm⟩

/-- A word adjacent to `p` is different from `p`: from the hypothesis `h : qEdge p q` it follows that `p ≠ q`. -/
private theorem qEdgeNe {d : ℕ} {p q : QWord d} (h : qEdge p q) : p ≠ q := by
  obtain ⟨i, rfl⟩ := h
  exact (qFlipNe p i).symm

/-- A move answering `some i` in the frame `π`, starting from `p`, has destination `flipR p (π i)`: the local direction `i` is transported to the global coordinate `π i`. -/
private theorem qDestSome {d : ℕ} (p : QWord d) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    hdest p π (some i) = flipR p (π i) := by
  funext l
  simp [hdest, hframe, unitW, flipR, Equiv.symm_apply_eq]

/-- With no distinguished robot (`.none`), the view of the occupancy `c` from `p` under the frame `π` at the offset `z` is `1` exactly when some `j` has `c j = hframe p π z`, and `0` otherwise. -/
private theorem qViewNone {d k : ℕ} (c : Fin k → QWord d) (p : QWord d)
    (π : Equiv.Perm (Fin d)) (z : QWord d) :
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

/-- Membership in the three-entry vector `![p, q, r]` is the disjunction of the three equalities: there exists `j : Fin 3` with `![p, q, r] j = x` if and only if `p = x ∨ q = x ∨ r = x`. -/
private theorem qVectorOcc {d : ℕ} (p q r x : QWord d) :
    (∃ j : Fin 3, (![p, q, r] : Fin 3 → QWord d) j = x) ↔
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

/-- The frame map `hframe p π` is injective: distinct offsets `x` and `y` are sent to distinct words, so `hframe p π x = hframe p π y` implies `x = y`. -/
private theorem qFrameInj {d : ℕ} (p : QWord d) (π : Equiv.Perm (Fin d)) :
    Function.Injective (hframe p π) := by
  intro x y h
  funext i
  have hi := congrFun h (π i)
  simp only [hframe, Equiv.symm_apply_apply] at hi
  cases hp : p (π i) <;> cases hx : x i <;> cases hy : y i <;> simp_all

/-- Transports a word `x` from the frame with origin `y` and identity permutation `1` to the frame with origin `q` and permutation `π`: `qTransport y q π x` is `hframe q π (hframe y 1 x)`. In particular, the origin `y` is sent to `q`, and a flip at a coordinate is sent to the flip at the corresponding coordinate `π i` (see `qTransportOrigin` and `qTransportFlip`). -/
def qTransport {d : ℕ} (y q : QWord d) (π : Equiv.Perm (Fin d)) (x : QWord d) :
    QWord d := hframe q π (hframe y 1 x)

/-- The transport `qTransport y q π` is injective: it is the composition of the injective frame maps `hframe y 1` and `hframe q π`, so `qTransport y q π x = qTransport y q π x'` implies `x = x'`. No hypothesis on `y`, `q` or `π` is needed. -/
private theorem qTransportInj {d : ℕ} (y q : QWord d) (π : Equiv.Perm (Fin d)) :
    Function.Injective (qTransport y q π) :=
  (qFrameInj q π).comp (qFrameInj y 1)

/-- The origin is fixed by transport in the sense that `qTransport y q π y = q` for every `y`, `q` and `π`: the word `y`, viewed relative to the origin `y` under the identity frame, becomes the word `q` in the frame with origin `q`. -/
private theorem qTransportOrigin {d : ℕ} (y q : QWord d) (π : Equiv.Perm (Fin d)) :
    qTransport y q π y = q := by
  funext l
  change xor (q l) (xor (y (π.symm l)) (y (π.symm l))) = q l
  cases q l <;> cases y (π.symm l) <;> rfl

/-- Transport commutes with flipping, up to the permutation: `qTransport y q π (flipR p i) = flipR (qTransport y q π p) (π i)`. Flipping the word `p` at the local coordinate `i` before transport is the same as transporting `p` first and then flipping at the global coordinate `π i`. -/
private theorem qTransportFlip {d : ℕ} (y q p : QWord d)
    (π : Equiv.Perm (Fin d)) (i : Fin d) :
    qTransport y q π (flipR p i) = flipR (qTransport y q π p) (π i) := by
  funext l
  change xor (q l) (xor (y (π.symm l))
      (xor (p (π.symm l)) (decide (π.symm l = i)))) =
    xor (xor (q l) (xor (y (π.symm l)) (p (π.symm l)))) (decide (l = π i))
  simp only [Equiv.symm_apply_eq]
  cases q l <;> cases y (π.symm l) <;> cases p (π.symm l) <;>
    cases (decide (l = π i)) <;> rfl

/-- Transport commutes with taking a frame offset: `hframe (qTransport y q π p) π z = qTransport y q π (hframe p 1 z)`. The offset `z` is interpreted in the identity frame at `p` on the left of the transport, and in the frame `π` at the transported word `qTransport y q π p` on the right. -/
private theorem qTransportFrame {d : ℕ} (y q p : QWord d)
    (π : Equiv.Perm (Fin d)) (z : QWord d) :
    hframe (qTransport y q π p) π z = qTransport y q π (hframe p 1 z) := by
  funext l
  change xor (xor (q l) (xor (y (π.symm l)) (p (π.symm l)))) (z (π.symm l)) =
    xor (q l) (xor (y (π.symm l)) (xor (p (π.symm l)) (z (π.symm l))))
  cases q l <;> cases y (π.symm l) <;> cases p (π.symm l) <;>
    cases z (π.symm l) <;> rfl

/-- Transporting the whole occupancy preserves the view: the view with no distinguished robot (`.none`) of the transported triple `![qTransport y q π x₀, qTransport y q π x₁, qTransport y q π x₂]` from the transported word `qTransport y q π p` under `π` equals the view of the original triple `![x₀, x₁, x₂]` from `p` under the identity frame `1`. No hypothesis on `x₀`, `x₁`, `x₂`, `p`, `y`, `q` or `π` is needed. -/
private theorem qTransportView {d : ℕ} (y q x₀ x₁ x₂ p : QWord d)
    (π : Equiv.Perm (Fin d)) :
    hview .none ![qTransport y q π x₀, qTransport y q π x₁, qTransport y q π x₂]
      (qTransport y q π p) π = hview .none ![x₀, x₁, x₂] p 1 := by
  funext z
  simp only [qViewNone, qTransportFrame, qVectorOcc, (qTransportInj y q π).eq_iff]

/-- Swapping the first two entries of the occupancy does not change the view with no distinguished robot (`.none`): `hview .none ![p, q, r] v π = hview .none ![q, p, r] v π` for every `p`, `q`, `r`, `v` and `π`, since the view records only whether some entry lies at the framed offset. -/
private theorem qSwapFirstView {d : ℕ} (p q r v : QWord d) (π : Equiv.Perm (Fin d)) :
    hview .none ![p, q, r] v π = hview .none ![q, p, r] v π := by
  funext z
  simp only [qViewNone, qVectorOcc, or_left_comm]

/-- Swapping the last two entries of the occupancy does not change the view with no distinguished robot (`.none`): `hview .none ![p, q, r] v π = hview .none ![p, r, q] v π` for every `p`, `q`, `r`, `v` and `π`, since the view records only whether some entry lies at the framed offset. -/
private theorem qSwapLastView {d : ℕ} (p q r v : QWord d) (π : Equiv.Perm (Fin d)) :
    hview .none ![p, q, r] v π = hview .none ![p, r, q] v π := by
  funext z
  simp only [qViewNone, qVectorOcc, or_comm]

/-- The two-entry view is symmetric in the two words: `hview .none ![q, p, q] q 1 = hview .none ![p, q, q] p 1`. The view from `q` sees `q` itself and `p` at an offset `z` exactly when the view from `p` sees `p` itself and `q` at the same offset `z`, under the identity frame `1`. -/
private theorem qPairView {d : ℕ} (p q : QWord d) :
    hview .none ![q, p, q] q 1 = hview .none ![p, q, q] p 1 := by
  funext z
  have hself (v : QWord d) : v = hframe v 1 z ↔ ∀ i, z i = false := by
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
  simp only [qViewNone, qVectorOcc]
  apply if_congr _ rfl rfl
  simp only [hself, hcross]
  tauto

/-- The destination of the robot at `p` under the rule `u` in dimension `d`, when it sees the occupancy `![p, q, r]` from `p` under the frame `π`: the answer `u.move d (hview .none ![p, q, r] p π)` is interpreted as a destination by `hdest p π`. A `none` answer leaves the robot at `p`, and a `some i` answer moves it to `flipR p (π i)` (see `qMoveStep`). -/
def qMove {d : ℕ} (u : HRule) (p q r : QWord d) (π : Equiv.Perm (Fin d)) :
    QWord d := hdest p π (u.move d (hview .none ![p, q, r] p π))

/-- A move is either staying or a single flip: `qMove u p q r π = p ∨ qEdge p (qMove u p q r π)`. The first case is the `none` answer of `u.move`, and the second is the `some i` answer, whose destination `flipR p (π i)` is adjacent to `p` by definition of `qEdge`. No hypothesis on `u`, `p`, `q`, `r` or `π` is needed. -/
private theorem qMoveStep {d : ℕ} (u : HRule) (p q r : QWord d) (π : Equiv.Perm (Fin d)) :
    qMove u p q r π = p ∨ qEdge p (qMove u p q r π) := by
  unfold qMove
  cases u.move d (hview .none ![p, q, r] p π) with
  | none => exact Or.inl rfl
  | some i => exact Or.inr ⟨π i, qDestSome p π i⟩

/-- Swapping the second and third entries of the occupancy does not change the move: `qMove u p q r π = qMove u p r q π`. This follows from `qSwapLastView`, which says the view from `p` under `π` is unchanged by that swap, so the rule `u` answers the same and `hdest p π` gives the same destination. -/
private theorem qMoveSwap {d : ℕ} (u : HRule) (p q r : QWord d) (π : Equiv.Perm (Fin d)) :
    qMove u p q r π = qMove u p r q π := by
  unfold qMove
  rw [qSwapLastView p q r p π]

/-- The three frame-avoidance properties of the rule `u` in dimension `d`, each witnessed by some frame `π` for the occupancy described.
`centre` says that, for every `p` and distinct coordinates `i ≠ j`, some `π` makes the robot at `p`, seeing `flipR p i` and `flipR p j`, move to a word different from both `flipR p i` and `flipR p j`.
`endpoint` says that, for every `q` and distinct coordinates `i ≠ j`, some `π` makes the robot at `flipR q i`, seeing `q` and `flipR q j`, move to a word different from `q`.
`bent` says that, for every `q` and pairwise distinct coordinates `i`, `j` and `l`, some `π` makes the robot at `flipR q i`, seeing `q` and `flipR (flipR q j) l`, stay at `flipR q i`. -/
structure QChoices {d : ℕ} (u : HRule) : Prop where
  centre : ∀ (p : QWord d) (i j : Fin d), i ≠ j →
    ∃ π, qMove u p (flipR p i) (flipR p j) π ≠ flipR p i ∧
      qMove u p (flipR p i) (flipR p j) π ≠ flipR p j
  endpoint : ∀ (q : QWord d) (i j : Fin d), i ≠ j →
    ∃ π, qMove u (flipR q i) q (flipR q j) π ≠ q
  bent : ∀ (q : QWord d) (i j l : Fin d), i ≠ j → i ≠ l → j ≠ l →
    ∃ π, qMove u (flipR q i) q (flipR (flipR q j) l) π = flipR q i

/-- From the three answers of `u` at the identity frame `1` around `y`, the rule `u` has all three properties in `QChoices`.
The hypotheses are `a ≠ b`, `e ≠ a`, `f ≠ a` and `f ≠ b`; `hE` is the answer `some e` of `u` at `flipR y a` for the occupancy `![flipR y a, y, flipR y b]`; `hC` is the answer `some f` of `u` at `y` for the same occupancy; and `hQ` is the answer `none` of `u` at `flipR y f` for the occupancy `![flipR y f, y, flipR (flipR y a) b]`. -/
private theorem qChoicesOfRule {d : ℕ} (u : HRule) (y : QWord d) (a b e f : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (hfa : f ≠ a) (hfb : f ≠ b)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1) = none) :
    QChoices (d := d) u := by
  constructor
  · intro p i j hij
    obtain ⟨π, ha, hb⟩ := exists_perm_two hab hij
    have hv := qTransportView y p (flipR y a) y (flipR y b) y π
    simp only [qTransportFlip, qTransportOrigin, ha, hb] at hv
    have hm : qMove u p (flipR p i) (flipR p j) π = flipR p (π f) := by
      unfold qMove
      rw [qSwapFirstView p (flipR p i) (flipR p j) p π, hv, hC, qDestSome]
    refine ⟨π, ?_, ?_⟩
    · rw [hm]
      exact fun h => hfa (π.injective ((qFlipIndex h).trans ha.symm))
    · rw [hm]
      exact fun h => hfb (π.injective ((qFlipIndex h).trans hb.symm))
  · intro q i j hij
    obtain ⟨π, ha, hb⟩ := exists_perm_two hab hij
    have hv := qTransportView y q (flipR y a) y (flipR y b) (flipR y a) π
    simp only [qTransportFlip, qTransportOrigin, ha, hb] at hv
    refine ⟨π, ?_⟩
    unfold qMove
    rw [hv, hE, qDestSome]
    intro h
    have he : flipR q (π e) = flipR q i := by
      calc
        flipR q (π e) = flipR (flipR (flipR q i) i) (π e) := by rw [flipR_flipR]
        _ = flipR (flipR (flipR q i) (π e)) i := qFlipComm (flipR q i) i (π e)
        _ = flipR q i := congrArg (fun z => flipR z i) h
    exact hea (π.injective ((qFlipIndex he).trans ha.symm))
  · intro q i j l hij hil hjl
    obtain ⟨π, hf, ha, hb⟩ := exists_perm_three hfa hfb hab hij hil hjl
    have hv := qTransportView y q (flipR y f) y (flipR (flipR y a) b) (flipR y f) π
    simp only [qTransportFlip, qTransportOrigin, hf, ha, hb] at hv
    refine ⟨π, ?_⟩
    unfold qMove
    rw [hv, hQ]
    rfl

/-- If `r` is different from `p` and is not adjacent to `p` (`¬ qEdge p r`), then for every frame `π` the robot at `p` does not move to `r` in the occupancy `![p, q, r]`: by `qMoveStep` its destination is either `p` itself or a neighbour of `p`, and neither case is `r`. -/
private theorem qMoveAway {d : ℕ} (u : HRule) {p q r : QWord d}
    (hpr : p ≠ r) (hr : ¬ qEdge p r) (π : Equiv.Perm (Fin d)) :
    qMove u p q r π ≠ r := by
  intro h
  rcases qMoveStep u p q r π with hs | hs
  · exact hpr (hs.symm.trans h)
  · exact hr (h ▸ hs)

/-- With `q` adjacent to `p` (`qEdge p q`), `r` not adjacent to `p` (`¬ qEdge p r`), and `p ≠ r` and `q ≠ r`, some frame `π` makes the robot at `p` in the occupancy `![p, q, r]` avoid `r` unconditionally, and avoid `q` whenever `q` is within distance two of `r` (`qNear q r`). The avoidance of `r` is `qMoveAway`; the conditional avoidance of `q` uses `hc.endpoint` or `hc.bent` according as `qNear q r` holds by one or by two flips. -/
private theorem qOneNeighbour {d : ℕ} {u : HRule} (hc : QChoices (d := d) u)
    {p q r : QWord d} (hq : qEdge p q) (hr : ¬ qEdge p r) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∃ π, (qNear q r → qMove u p q r π ≠ q) ∧ qMove u p q r π ≠ r := by
  classical
  obtain ⟨π, hπ⟩ : ∃ π, qNear q r → qMove u p q r π ≠ q := by
    by_cases hn : qNear q r
    · obtain ⟨i, rfl⟩ := qEdgeSymm hq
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
          exact hr ⟨j, qFlipComm q j i⟩
        have hjl : j ≠ l := by
          intro h
          subst l
          exact hqr (flipR_flipR q j).symm
        obtain ⟨π, h⟩ := hc.bent q i j l hij hil hjl
        exact ⟨π, fun _ he => qFlipNe q i (h.symm.trans he)⟩
    · exact ⟨1, fun h => (hn h).elim⟩
  exact ⟨π, hπ, qMoveAway u hpr hr π⟩

/-- For pairwise distinct `p`, `q` and `r` (`p ≠ q`, `p ≠ r` and `q ≠ r`), some frame `π` makes the robot at `p` in the occupancy `![p, q, r]` avoid each of the other two positions when that position is within distance two of the third: `qNear q r → qMove u p q r π ≠ q` and `qNear r q → qMove u p q r π ≠ r`. The case split is on which of `q` and `r` are adjacent to `p`, using `hc.centre` when both are and `qOneNeighbour` when exactly one is. -/
theorem qFindFrame {d : ℕ} {u : HRule} (hc : QChoices (d := d) u)
    {p q r : QWord d} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∃ π, (qNear q r → qMove u p q r π ≠ q) ∧
      (qNear r q → qMove u p q r π ≠ r) := by
  classical
  by_cases hq : qEdge p q
  · by_cases hr : qEdge p r
    · obtain ⟨i, rfl⟩ := hq
      obtain ⟨j, rfl⟩ := hr
      have hij : i ≠ j := fun h => hqr (by rw [h])
      obtain ⟨π, hi, hj⟩ := hc.centre p i j hij
      exact ⟨π, fun _ => hi, fun _ => hj⟩
    · obtain ⟨π, h₁, h₂⟩ := qOneNeighbour hc hq hr hpr hqr
      exact ⟨π, h₁, fun _ => h₂⟩
  · by_cases hr : qEdge p r
    · obtain ⟨π, h₁, h₂⟩ := qOneNeighbour hc hr hq hpq hqr.symm
      refine ⟨π, ?_, ?_⟩
      · rw [qMoveSwap u p q r π]
        exact fun _ => h₂
      · rw [qMoveSwap u p q r π]
        exact h₁
    · exact ⟨1, fun _ h => qMoveAway u hpq hq 1 (by rwa [qMoveSwap u p r q 1]),
        fun _ => qMoveAway u hpr hr 1⟩

/-- The specification for a frame `π` at the occupancy `![p, q, r]` under the rule `u`: if any two of `p`, `q` and `r` coincide (`p = q ∨ p = r ∨ q = r`) then `π = 1`; if they are pairwise distinct, then the robot at `p` avoids `q` whenever `qNear q r` and avoids `r` whenever `qNear r q`. -/
def qFrameSpec {d : ℕ} (u : HRule) (p q r : QWord d) (π : Equiv.Perm (Fin d)) :
    Prop :=
  (p = q ∨ p = r ∨ q = r → π = 1) ∧
    (p ≠ q → p ≠ r → q ≠ r →
      (qNear q r → qMove u p q r π ≠ q) ∧ (qNear r q → qMove u p q r π ≠ r))

/-- The adversary's frame at the occupancy `![p, q, r]`: `1` when any two of `p`, `q` and `r` coincide, and otherwise a frame chosen from `qFindFrame hc` for the pairwise distinct triple. -/
noncomputable def qAdversary {d : ℕ} {u : HRule} (hc : QChoices (d := d) u)
    (p q r : QWord d) : Equiv.Perm (Fin d) := by
  classical
  exact if h : p = q ∨ p = r ∨ q = r then 1 else
    Classical.choose (qFindFrame hc (fun e => h (Or.inl e))
      (fun e => h (Or.inr (Or.inl e))) (fun e => h (Or.inr (Or.inr e))))

/-- The frame `qAdversary hc p q r` satisfies `qFrameSpec u p q r`: it is `1` when any two of `p`, `q` and `r` coincide, and otherwise it is the frame supplied by `qFindFrame`. -/
private theorem qAdversarySpec {d : ℕ} {u : HRule} (hc : QChoices (d := d) u)
    (p q r : QWord d) : qFrameSpec u p q r (qAdversary hc p q r) := by
  classical
  unfold qAdversary
  split
  next h =>
    refine ⟨fun _ => rfl, fun hpq hpr hqr => ?_⟩
    rcases h with h | h | h
    · exact (hpq h).elim
    · exact (hpr h).elim
    · exact (hqr h).elim
  next h =>
    refine ⟨fun he => (h he).elim, fun _ _ _ => ?_⟩
    exact Classical.choose_spec (qFindFrame hc (fun e => h (Or.inl e))
      (fun e => h (Or.inr (Or.inl e))) (fun e => h (Or.inr (Or.inr e))))

/-- At least two nodes are occupied. A tower and a singleton occupy nonadjacent nodes. -/
structure QSafe {d : ℕ} (p q r : QWord d) : Prop where
  distinct : p = q → q = r → False
  pq : p = q → ¬ qEdge p r
  pr : p = r → ¬ qEdge p q
  qr : q = r → ¬ qEdge q p

/-- A triple of vertices of the `d`-dimensional hypercube, written as a nested product of three `QWord d` values; the components are accessed as `.1`, `.2.1` and `.2.2`. -/
abbrev QTriple (d : ℕ) := QWord d × QWord d × QWord d

/-- A choice of frame for every occupancy triple: given the three words `p`, `q` and `r`, `QFrames d` returns the permutation `Equiv.Perm (Fin d)` used when the robot at `p` sees `q` and `r`. -/
abbrev QFrames (d : ℕ) := QWord d → QWord d → QWord d → Equiv.Perm (Fin d)

/-- The trace of the rule `u` under the frame choice `F`, starting from the triple `init`: at time `0` it is `init`, and at time `t + 1` the first two components are the second and third components of the trace at `t`, while the third component is the move of the first robot at time `t` in its occupancy, `qMove u s.1 s.2.1 s.2.2 (F s.1 s.2.1 s.2.2)` for `s` the trace at `t`. -/
def qTrace {d : ℕ} (u : HRule) (F : QFrames d) (init : QTriple d) :
    ℕ → QTriple d
  | 0 => init
  | t + 1 =>
    let s := qTrace u F init t
    (s.2.1, s.2.2, qMove u s.1 s.2.1 s.2.2 (F s.1 s.2.1 s.2.2))

/-- If every frame `F p q r` satisfies `qFrameSpec u p q r`, and `p ≠ q`, `q` is within distance two of `p` (`qNear q p`), the triple `(v, p, q)` is `QSafe`, and the robot at `v` in the occupancy `![v, p, q]` moves to `q` (`qMove u v p q (F v p q) = q`), then the robot at `p` in the occupancy `![p, q, q]` stays at `p`: `qMove u p q q (F p q q) = p`. -/
private theorem qSingletonStays {d : ℕ} (u : HRule) (F : QFrames d)
    (hF : ∀ p q r, qFrameSpec u p q r (F p q r)) {v p q : QWord d}
    (hpq : p ≠ q) (hn : qNear q p) (hs : QSafe v p q)
    (hmove : qMove u v p q (F v p q) = q) :
    qMove u p q q (F p q q) = p := by
  classical
  by_cases hvq : v = q
  · subst v
    have h₀ := (hF q p q).1 (Or.inr (Or.inl rfl))
    have h₁ := (hF p q q).1 (Or.inr (Or.inr rfl))
    have hm : u.move d (hview .none ![q, p, q] q 1) = none := by
      cases h : u.move d (hview .none ![q, p, q] q 1) with
      | none => rfl
      | some i =>
        rw [h₀, qMove, h, qDestSome] at hmove
        exact (qFlipNe q _ hmove).elim
    rw [h₁, qMove, ← qPairView p q, hm]
    rfl
  · by_cases hvp : v = p
    · subst v
      rcases qMoveStep u p p q (F p p q) with h | h
      · exact (hpq (h.symm.trans hmove)).elim
      · rw [hmove] at h
        exact (hs.pq rfl h).elim
    · exact (((hF v p q).2 hvp hvq hpq).2 hn hmove).elim

private theorem qTraceSafe {d : ℕ} (u : HRule) (F : QFrames d)
    (hF : ∀ p q r, qFrameSpec u p q r (F p q r)) (init : QTriple d)
    (hinit : QSafe init.1 init.2.1 init.2.2) (hinitQR : init.2.1 ≠ init.2.2) :
    ∀ t, QSafe (qTrace u F init t).1 (qTrace u F init t).2.1 (qTrace u F init t).2.2 := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    cases t with
    | zero => exact hinit
    | succ t =>
      let p := (qTrace u F init t).1
      let q := (qTrace u F init t).2.1
      let r := (qTrace u F init t).2.2
      let w := qMove u p q r (F p q r)
      have hs : QSafe p q r := ih t (by omega)
      have hw : w = p ∨ qEdge p w := qMoveStep u p q r (F p q r)
      have hq : w = q → ¬ qEdge q r := by
        intro he ha
        by_cases hpq : p = q
        · apply hs.pq hpq
          simpa only [hpq] using ha
        by_cases hpr : p = r
        · apply hs.pr hpr
          simpa only [hpr] using qEdgeSymm ha
        exact ((hF p q r).2 hpq hpr (qEdgeNe ha)).1 (Or.inl ha) he
      have hr : w = r → ¬ qEdge r q := by
        intro he ha
        by_cases hpq : p = q
        · apply hs.pq hpq
          simpa only [hpq] using qEdgeSymm ha
        by_cases hpr : p = r
        · apply hs.pr hpr
          simpa only [hpr] using ha
        exact ((hF p q r).2 hpq hpr (qEdgeNe ha).symm).2 (Or.inl ha) he
      change QSafe q r w
      refine ⟨?_, ?_, fun h => hq h.symm, fun h => hr h.symm⟩
      · intro hqr hrw
        have hwq : w = q := hrw.symm.trans hqr.symm
        rcases hw with he | he
        · exact hs.distinct (he.symm.trans hwq) hqr
        · rw [hwq] at he
          exact hs.qr hqr (qEdgeSymm he)
      · intro hqr ha
        have hpq : p ≠ q := fun h => hs.distinct h hqr
        rcases hw with he | he
        · rw [he] at ha
          exact hs.qr hqr ha
        have hn : qNear q p := by
          obtain ⟨i, hi⟩ := ha
          obtain ⟨j, hj⟩ := qEdgeSymm he
          exact Or.inr ⟨i, j, hi ▸ hj⟩
        cases t with
        | zero => exact hinitQR hqr
        | succ n =>
          let v := (qTrace u F init n).1
          have hlast : QSafe v p q := ih n (by omega)
          have hlastMove : qMove u v p q (F v p q) = q := hqr.symm
          have he : w = p := by
            change qMove u p q r (F p q r) = p
            rw [← hqr]
            exact qSingletonStays u F hF hpq hn hlast hlastMove
          rw [he] at ha
          exact hs.qr hqr ha

def qActive (t : ℕ) : Fin 3 := ⟨t % 3, by omega⟩

private theorem qActivePeriod (t : ℕ) : qActive (t + 3) = qActive t := by
  apply Fin.ext
  change (t + 3) % 3 = t % 3
  omega

private theorem qActiveDifferent (t : ℕ) :
    qActive t ≠ qActive (t + 1) ∧ qActive t ≠ qActive (t + 2) ∧
      qActive (t + 1) ≠ qActive (t + 2) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
    have e := congrArg Fin.val h <;> simp only [qActive] at e <;> omega

private theorem qActiveCover (t : ℕ) (j : Fin 3) :
    j = qActive t ∨ j = qActive (t + 1) ∨ j = qActive (t + 2) := by
  have hj := j.isLt
  have h : j.val = t % 3 ∨ j.val = (t + 1) % 3 ∨ j.val = (t + 2) % 3 := by omega
  rcases h with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

def qPosition {d : ℕ} (s : ℕ → QTriple d) (t : ℕ) (j : Fin 3) : QWord d :=
  if j = qActive t then (s t).1
  else if j = qActive (t + 1) then (s t).2.1
  else (s t).2.2

private theorem qPositionFirst {d : ℕ} (s : ℕ → QTriple d) (t : ℕ) :
    qPosition s t (qActive t) = (s t).1 := by
  simp [qPosition]

private theorem qPositionSecond {d : ℕ} (s : ℕ → QTriple d) (t : ℕ) :
    qPosition s t (qActive (t + 1)) = (s t).2.1 := by
  simp [qPosition, (qActiveDifferent t).1.symm]

private theorem qPositionThird {d : ℕ} (s : ℕ → QTriple d) (t : ℕ) :
    qPosition s t (qActive (t + 2)) = (s t).2.2 := by
  simp [qPosition, (qActiveDifferent t).2.1.symm, (qActiveDifferent t).2.2.symm]

private theorem qPositionOcc {d : ℕ} (s : ℕ → QTriple d) (t : ℕ) (x : QWord d) :
    (∃ j, qPosition s t j = x) ↔ (s t).1 = x ∨ (s t).2.1 = x ∨ (s t).2.2 = x := by
  constructor
  · rintro ⟨j, hj⟩
    rcases qActiveCover t j with h | h | h
    · exact Or.inl (by simpa only [h, qPositionFirst] using hj)
    · exact Or.inr (Or.inl (by simpa only [h, qPositionSecond] using hj))
    · exact Or.inr (Or.inr (by simpa only [h, qPositionThird] using hj))
  · rintro (h | h | h)
    · exact ⟨qActive t, (qPositionFirst s t).trans h⟩
    · exact ⟨qActive (t + 1), (qPositionSecond s t).trans h⟩
    · exact ⟨qActive (t + 2), (qPositionThird s t).trans h⟩

private theorem qPositionView {d : ℕ} (s : ℕ → QTriple d) (t : ℕ) (p : QWord d)
    (π : Equiv.Perm (Fin d)) :
    hview .none (qPosition s t) p π = hview .none ![(s t).1, (s t).2.1, (s t).2.2] p π := by
  funext z
  simp only [qViewNone, qPositionOcc, qVectorOcc]

theorem qSchedule :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order
      (fun t => ({qActive t} : Set (Fin 3))) := by
  refine ⟨⟨fun t => ⟨qActive t, rfl⟩, fun a t => ?_⟩, ⟨1, fun t j hj => ?_⟩⟩
  · refine ⟨t * 3 + a.val, by omega, ?_⟩
    show a = qActive (t * 3 + a.val)
    apply Fin.ext
    change a.val = (t * 3 + a.val) % 3
    have ha := a.isLt
    omega
  · have he : qActive t = j := Fin.ext hj
    change ({qActive t} : Set (Fin 3)) = {j}
    rw [he]

def qExecution {d : ℕ} (hd : 1 ≤ d) (u : HRule) (F : QFrames d) (init : QTriple d) :
    HExecution Models.axes_hypercube_rr
      ⟨d, hd, 3, by decide, qPosition (qTrace u F init) 0⟩ u where
  pos := qPosition (qTrace u F init)
  active := fun t => {qActive t}
  frame := fun t _ =>
    let s := qTrace u F init t
    F s.1 s.2.1 s.2.2
  start := rfl
  step_active t j hj := by
    have he : j = qActive t := hj
    subst j
    let s := qTrace u F init
    let π := F (s t).1 (s t).2.1 (s t).2.2
    change qPosition s (t + 1) (qActive t) =
      hdest (qPosition s t (qActive t)) π
        (u.move d (hview .none (qPosition s t) (qPosition s t (qActive t)) π))
    have hleft : qPosition s (t + 1) (qActive t) = (s (t + 1)).2.2 := by
      rw [← qActivePeriod t]
      exact qPositionThird s (t + 1)
    rw [hleft, qPositionFirst, qPositionView]
    rfl
  step_idle t j hj := by
    have hne : j ≠ qActive t := hj
    let s := qTrace u F init
    change qPosition s (t + 1) j = qPosition s t j
    rcases qActiveCover t j with h | h | h
    · exact (hne h).elim
    · rw [h, qPositionFirst, qPositionSecond]
      rfl
    · rw [h]
      have hnext : qPosition s (t + 1) (qActive (t + 2)) = (s (t + 1)).2.1 :=
        qPositionSecond s (t + 1)
      rw [hnext, qPositionThird]
      rfl
  sched := qSchedule

/-- At the view `Q` the robot stays. -/
theorem path3_bad_endOut_high_cOut_tCentre_qStay (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some a)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1) = none) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  let choices := qChoicesOfRule u y a b e f hab hea hfa hfb hE hC hQ
  let F : QFrames d := qAdversary choices
  let init : QTriple d := (y, flipR y a, flipR y b)
  let s := qTrace u F init
  have hqr : flipR y a ≠ flipR y b := fun h => hab (qFlipIndex h)
  have hinit : QSafe init.1 init.2.1 init.2.2 :=
    ⟨fun _ h => hqr h, fun h => (qFlipNe y a h.symm).elim,
      fun h => (qFlipNe y b h.symm).elim, fun h => (hqr h).elim⟩
  have hs : ∀ t, QSafe (s t).1 (s t).2.1 (s t).2.2 :=
    qTraceSafe u F (qAdversarySpec choices) init hinit hqr
  refine ⟨3, by decide, qPosition s 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    rcases (qPositionOcc s 0 _).mp ⟨j, rfl⟩ with h | h | h
    · exact Or.inr (Or.inl h.symm)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr h.symm)
  · exact ⟨qActive 1, qPositionSecond s 0⟩
  · exact ⟨qActive 0, qPositionFirst s 0⟩
  · exact ⟨qActive 2, qPositionThird s 0⟩
  · intro hu
    let run := qExecution hd u F init
    refine not_gathers_of_forall (pos := run.pos) (fun t hg => ?_) (hu.2 run)
    have h₀ : qPosition s t (qActive t) = qPosition s t (qActive (t + 1)) := hg _ _
    have h₁ : qPosition s t (qActive (t + 1)) = qPosition s t (qActive (t + 2)) := hg _ _
    rw [qPositionFirst, qPositionSecond] at h₀
    rw [qPositionSecond, qPositionThird] at h₁
    exact (hs t).distinct h₀ h₁

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTAQStay

module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, the endpoint leaves the square, dimension at least 4, the centre leaves the square, the star moves to its centre, Q = stay, R = toward the neighbour `flipR y f`

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #1489
(`path3_bad_endOut_high_cOut_tCentre_qStay`, `HypercubeUPath3EndOutHighCOutTAQStay.lean`), split by
the answer `R` of the rule at the view of the robot at `y` (frame `1`) after three single robots in
the RR order `y, x, z` moved: the centre to `flipR y f`, the leaf `x` to `y`, the endpoint `z` to
`flipR (flipR y a) b`; then the robot at `flipR y f` stayed (`hQ`).  The robot at `y` sees `y`, its
neighbour `flipR y f` and `flipR (flipR y a) b` at distance 2.  Branch: the robot at `y` moves onto its neighbour `flipR y f` (`hR`).

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, the robot at the bent view stays, then the robot at `y` moves onto `flipR y f` | `path3_bad_endOut_high_cOut_tCentre_qStay_rNbr` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTAQStayRNbr

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- A word of dimension `d`: a function from the coordinates `Fin d` to `Bool`. -/
abbrev rnbrWord (d : ℕ) := Fin d → Bool

/-- Flipping `p` at `i` and then at `j` gives the same word as flipping `p` at `j` and then at `i`; the order of two coordinate flips does not matter. -/
private theorem rnbrFlipComm {d : ℕ} (p : rnbrWord d) (i j : Fin d) :
    flipR (flipR p i) j = flipR (flipR p j) i := by
  funext l
  change xor (xor (p l) (decide (l = i))) (decide (l = j)) =
    xor (xor (p l) (decide (l = j))) (decide (l = i))
  cases p l <;> cases (decide (l = i)) <;> cases (decide (l = j)) <;> rfl

/-- Flipping `p` at coordinate `i` changes the word: `flipR p i` differs from `p` at `i`, so `flipR p i ≠ p`. -/
private theorem rnbrFlipNe {d : ℕ} (p : rnbrWord d) (i : Fin d) : flipR p i ≠ p := by
  intro h
  have hi := congrFun h i
  rw [flipR_self] at hi
  cases hp : p i <;> simp [hp] at hi

/-- Flipping `p` at a coordinate is injective in the coordinate: if `flipR p i = flipR p j`, then `i = j`. -/
private theorem rnbrFlipInj {d : ℕ} (p : rnbrWord d) : Function.Injective (flipR p) := by
  intro i j h
  by_contra hij
  have hi := congrFun h i
  rw [flipR_self, flipR_of_ne p hij] at hi
  cases hp : p i <;> simp [hp] at hi

/-- `rnbrNear p q` says `q` is one flip from `p`: there is a coordinate `i` with `q = flipR p i`. -/
def rnbrNear {d : ℕ} (p q : rnbrWord d) : Prop :=
  ∃ i, q = flipR p i

/-- `rnbrTwo p q` says `q` is two flips from `p`: there are coordinates `i ≠ j` with `q = flipR (flipR p i) j`. -/
def rnbrTwo {d : ℕ} (p q : rnbrWord d) : Prop :=
  ∃ i j, i ≠ j ∧ q = flipR (flipR p i) j

/-- From `h : rnbrNear p q`, `rnbrNear q p` holds: flipping the same coordinate again returns to the starting word. -/
private theorem rnbrNearSymm {d : ℕ} {p q : rnbrWord d} (h : rnbrNear p q) :
    rnbrNear q p := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨i, (flipR_flipR p i).symm⟩

/-- From `h : rnbrTwo p q`, `rnbrTwo q p` holds: the two distinct flips witnessing `h` can be taken in the opposite order. -/
private theorem rnbrTwoSymm {d : ℕ} {p q : rnbrWord d} (h : rnbrTwo p q) :
    rnbrTwo q p := by
  obtain ⟨i, j, hij, rfl⟩ := h
  refine ⟨j, i, hij.symm, ?_⟩
  rw [flipR_flipR, flipR_flipR]

/-- If `hpq : rnbrNear p q`, `hqr : rnbrNear q r`, and `p ≠ r`, then `rnbrTwo p r`: the two flips compose, and they are distinct because `p ≠ r` rules out flipping the same coordinate twice. -/
private theorem rnbrTwoOfNear {d : ℕ} {p q r : rnbrWord d}
    (hpq : rnbrNear p q) (hqr : rnbrNear q r) (hpr : p ≠ r) : rnbrTwo p r := by
  obtain ⟨i, rfl⟩ := hpq
  obtain ⟨j, rfl⟩ := hqr
  refine ⟨i, j, ?_, rfl⟩
  intro hij
  subst j
  exact hpr (flipR_flipR p i).symm

/-- Transports the word `w` from the base word `o` to the base word `p` along the permutation `π`: at coordinate `i` it takes `p i` and xors it with the difference between `w` and `o` at the pulled-back coordinate `π.symm i`. -/
def rnbrTransport {d : ℕ} (o p : rnbrWord d) (π : Equiv.Perm (Fin d))
    (w : rnbrWord d) : rnbrWord d :=
  fun i => xor (p i) (xor (o (π.symm i)) (w (π.symm i)))

/-- Transporting the base word `o` itself to `p` along any `π` gives `p`: the difference between `o` and `o` vanishes at every pulled-back coordinate. -/
private theorem rnbrTransportSelf {d : ℕ} (o p : rnbrWord d) (π : Equiv.Perm (Fin d)) :
    rnbrTransport o p π o = p := by
  funext i
  change xor (p i) (xor (o (π.symm i)) (o (π.symm i))) = p i
  cases p i <;> cases o (π.symm i) <;> rfl

/-- Transporting a flipped word flips the transport: `rnbrTransport o p π (flipR w j)` equals `flipR (rnbrTransport o p π w) (π j)`, so the flip at `j` in the source word becomes a flip at `π j` in the transported word. -/
private theorem rnbrTransportFlip {d : ℕ} (o p : rnbrWord d) (π : Equiv.Perm (Fin d))
    (w : rnbrWord d) (j : Fin d) :
    rnbrTransport o p π (flipR w j) = flipR (rnbrTransport o p π w) (π j) := by
  funext i
  change xor (p i) (xor (o (π.symm i)) (xor (w (π.symm i)) (decide (π.symm i = j)))) =
    xor (xor (p i) (xor (o (π.symm i)) (w (π.symm i)))) (decide (i = π j))
  have h : decide (π.symm i = j) = decide (i = π j) := by
    simp only [Equiv.symm_apply_eq]
  rw [h]
  cases p i <;> cases o (π.symm i) <;> cases w (π.symm i) <;>
    cases (decide (i = π j)) <;> rfl

/-- Transporting the frame `hframe o 1 z` from the base word `o` to the base word `p` along the permutation `π` gives `hframe p π z`: the frame is carried along with the change of base word and coordinate permutation. -/
private theorem rnbrTransportFrame {d : ℕ} (o p : rnbrWord d) (π : Equiv.Perm (Fin d))
    (z : rnbrWord d) : rnbrTransport o p π (hframe o 1 z) = hframe p π z := by
  funext i
  change xor (p i) (xor (o (π.symm i)) (xor (o (π.symm i)) (z (π.symm i)))) =
    xor (p i) (z (π.symm i))
  cases p i <;> cases o (π.symm i) <;> cases z (π.symm i) <;> rfl

/-- Xor with a fixed Boolean `a` is cancellative: `xor a b = xor a c` holds exactly when `b = c`. -/
private theorem rnbrXorCancel (a b c : Bool) : xor a b = xor a c ↔ b = c := by
  cases a <;> cases b <;> cases c <;> decide

/-- Transporting words from the base word `o` to the base word `p` along the permutation `π` is injective: if `rnbrTransport o p π v = rnbrTransport o p π w`, then `v = w`. -/
private theorem rnbrTransportInj {d : ℕ} (o p : rnbrWord d) (π : Equiv.Perm (Fin d)) :
    Function.Injective (rnbrTransport o p π) := by
  intro v w h
  funext i
  have hi := congrFun h (π i)
  simpa only [rnbrTransport, Equiv.symm_apply_apply, rnbrXorCancel] using hi

/-- The view `hview .none s p π` at the word `z` is `1` when some index `r` has `s r = hframe p π z`, and `0` otherwise: it records only whether the frame word `hframe p π z` is occupied, not how many robots occupy it. -/
private theorem rnbrViewNone {d k : ℕ} (s : Fin k → rnbrWord d) (p : rnbrWord d)
    (π : Equiv.Perm (Fin d)) (z : rnbrWord d) :
    hview .none s p π z = if ∃ r, s r = hframe p π z then 1 else 0 := by
  show min (hcount s (hframe p π z)) 1 = _
  unfold hcount
  split_ifs with h
  · obtain ⟨r, hr⟩ := h
    have : 0 < (Finset.univ.filter (fun j => s j = hframe p π z)).card :=
      Finset.card_pos.mpr ⟨r, by simp [hr]⟩
    omega
  · have he : Finset.univ.filter (fun j => s j = hframe p π z) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun r _ hr => h ⟨r, hr⟩)
    simp [he]

/-- A word `w` occurs among the three entries of `![x, y, z]` (indexed by `Fin 3`) exactly when `w = x`, `w = y`, or `w = z`. -/
private theorem rnbrOccThree {α : Type*} (x y z w : α) :
    (∃ i : Fin 3, (![x, y, z] : Fin 3 → α) i = w) ↔ w = x ∨ w = y ∨ w = z := by
  constructor
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl hi.symm
    · exact Or.inr (Or.inl hi.symm)
    · exact Or.inr (Or.inr hi.symm)
  · rintro (h | h | h)
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩

/-- If `hs` says that the words occurring in `s` are exactly the transports of `x`, `y` and `z` from the base word `o` to the base word `p` along `π`, then the view of `s` at `p` in frame `π` equals the view of `![x, y, z]` at `o` in the identity frame `1`. -/
private theorem rnbrViewTriple {d : ℕ} (s : Fin 3 → rnbrWord d) (p o : rnbrWord d)
    (π : Equiv.Perm (Fin d)) (x y z : rnbrWord d)
    (hs : ∀ w, (∃ i, s i = w) ↔
      w = rnbrTransport o p π x ∨ w = rnbrTransport o p π y ∨ w = rnbrTransport o p π z) :
    hview .none s p π = hview .none ![x, y, z] o 1 := by
  funext v
  rw [rnbrViewNone, rnbrViewNone]
  apply if_congr ?_ rfl rfl
  rw [← rnbrTransportFrame o p π v, hs, rnbrOccThree]
  simp only [(rnbrTransportInj o p π).eq_iff]

/-- The view of `![q, p, p]` at `q` in the identity frame equals the view of `![p, q, p]` at `p` in the identity frame: swapping which of the two distinct words is the viewing robot, with the other word doubled, does not change the view. -/
private theorem rnbrPairView {d : ℕ} (p q : rnbrWord d) :
    hview .none ![q, p, p] q 1 = hview .none ![p, q, p] p 1 := by
  have hq : rnbrTransport p q 1 q = p := by
    funext i
    change xor (q i) (xor (p i) (q i)) = p i
    cases p i <;> cases q i <;> rfl
  apply rnbrViewTriple
  intro w
  simp only [rnbrOccThree, rnbrTransportSelf, hq]
  tauto

/-- When the rule answers `some j`, the destination from `p` in frame `π` is `flipR p (π j)`: the word obtained by flipping `p` at the coordinate `π j`. -/
private theorem rnbrDestSome {d : ℕ} (p : rnbrWord d) (π : Equiv.Perm (Fin d)) (j : Fin d) :
    hdest p π (some j) = flipR p (π j) := by
  funext i
  simp [hdest, hframe, unitW, flipR, Equiv.symm_apply_eq]

/-- `rnbrMove u s p π` is where the rule `u` sends a robot at `p` in configuration `s` and frame `π`: it applies `u.move` to the view `hview .none s p π` and then maps the answer through `hdest p π`. -/
def rnbrMove {d : ℕ} (u : HRule) (s : Fin 3 → rnbrWord d) (p : rnbrWord d)
    (π : Equiv.Perm (Fin d)) : rnbrWord d :=
  hdest p π (u.move d (hview .none s p π))

/-- A move under `rnbrMove` either stays at `p` or goes to a neighbour: the result is `p` or it satisfies `rnbrNear p (rnbrMove u s p π)`, i.e. it is one flip from `p`. -/
private theorem rnbrMoveCases {d : ℕ} (u : HRule) (s : Fin 3 → rnbrWord d)
    (p : rnbrWord d) (π : Equiv.Perm (Fin d)) :
    rnbrMove u s p π = p ∨ rnbrNear p (rnbrMove u s p π) := by
  unfold rnbrMove
  cases (u.move d (hview .none s p π)) with
  | none => exact Or.inl rfl
  | some j => exact Or.inr ⟨π j, rnbrDestSome p π j⟩

/-- `rnbrMove u s p π` equals `p` exactly when the rule answers `none` on the view `hview .none s p π`: staying is the same as a `none` answer, since a `some j` answer always moves to a flipped word, which differs from `p`. -/
private theorem rnbrMoveStay {d : ℕ} (u : HRule) (s : Fin 3 → rnbrWord d)
    (p : rnbrWord d) (π : Equiv.Perm (Fin d)) :
    rnbrMove u s p π = p ↔ u.move d (hview .none s p π) = none := by
  unfold rnbrMove
  cases (u.move d (hview .none s p π)) with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some j =>
    rw [rnbrDestSome]
    exact ⟨fun h => (rnbrFlipNe p _ h).elim, fun h => by cases h⟩

/-- If `q` differs from `p` (`hne : p ≠ q`) and `q` is not a neighbour of `p` (`hn : ¬ rnbrNear p q`), then `rnbrMove u s p π` is different from `q`: a move from `p` stays at `p` or goes to a neighbour, so it cannot land on `q`. -/
private theorem rnbrMoveNe {d : ℕ} (u : HRule) (s : Fin 3 → rnbrWord d)
    {p q : rnbrWord d} (π : Equiv.Perm (Fin d)) (hne : p ≠ q) (hn : ¬ rnbrNear p q) :
    rnbrMove u s p π ≠ q := by
  intro h
  rcases rnbrMoveCases u s p π with he | he
  · exact hne (he.symm.trans h)
  · rw [h] at he
    exact hn he

/-- If a merge could leave a pair at distance one or two, a frame can prevent the merge. -/
private theorem rnbrProtect {d : ℕ} (u : HRule) (y : rnbrWord d) (a b e f : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (hfa : f ≠ a) (hfb : f ≠ b)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1) = none)
    (s : Fin 3 → rnbrWord d) (p q r : rnbrWord d)
    (hs : ∀ w, (∃ l, s l = w) ↔ w = p ∨ w = q ∨ w = r)
    (hpq : rnbrNear q p) (hqr : rnbrNear q r ∨ rnbrTwo q r) (hpr : p ≠ r) :
    ∃ π, rnbrMove u s p π ≠ q ∧ rnbrMove u s p π ≠ r := by
  obtain ⟨i, hp⟩ := hpq
  have hqi : q = flipR p i := by rw [hp, flipR_flipR]
  have centre (j : Fin d) (hij : i ≠ j) (hr : r = flipR p j) :
      ∃ π, rnbrMove u s p π ≠ q ∧ rnbrMove u s p π ≠ r := by
    obtain ⟨π, hai, hbj⟩ := exists_perm_two hab hij
    have hv : hview .none s p π = hview .none ![flipR y a, y, flipR y b] y 1 := by
      apply rnbrViewTriple
      intro w
      rw [hs]
      simp only [rnbrTransportFlip, rnbrTransportSelf, hai, hbj, ← hqi, ← hr]
      tauto
    refine ⟨π, ?_⟩
    rw [rnbrMove, hv, hC, rnbrDestSome, hqi, hr]
    exact ⟨fun h => hfa (π.injective ((rnbrFlipInj p h).trans hai.symm)),
      fun h => hfb (π.injective ((rnbrFlipInj p h).trans hbj.symm))⟩
  rcases hqr with ⟨j, hr⟩ | ⟨j, k, hjk, hr⟩
  · have hij : i ≠ j := by
      intro h
      subst j
      exact hpr (hp.trans hr.symm)
    obtain ⟨π, hai, hbj⟩ := exists_perm_two hab hij
    have hy : rnbrTransport (flipR y a) p π y = q := by
      calc
        rnbrTransport (flipR y a) p π y =
            rnbrTransport (flipR y a) p π (flipR (flipR y a) a) :=
          congrArg (rnbrTransport (flipR y a) p π) (flipR_flipR y a).symm
        _ = flipR p i := by rw [rnbrTransportFlip, rnbrTransportSelf, hai]
        _ = q := hqi.symm
    have hv : hview .none s p π = hview .none ![flipR y a, y, flipR y b] (flipR y a) 1 := by
      apply rnbrViewTriple
      intro w
      rw [hs]
      simp only [rnbrTransportFlip, rnbrTransportSelf, hy, hbj, ← hr]
    have hei : π e ≠ i := fun h => hea (π.injective (h.trans hai.symm))
    refine ⟨π, ?_⟩
    rw [rnbrMove, hv, hE, rnbrDestSome]
    constructor
    · intro h
      exact hei (rnbrFlipInj p (h.trans hqi))
    · intro h
      have hi := congrFun h i
      rw [flipR_of_ne p hei.symm, hp, flipR_self, hr, flipR_of_ne q hij] at hi
      cases hbit : q i <;> simp [hbit] at hi
  · by_cases hij : i = j
    · subst j
      exact centre k hjk (by rw [hp, hr])
    · by_cases hik : i = k
      · subst k
        apply centre j hjk.symm
        calc
          r = flipR (flipR q j) i := hr
          _ = flipR (flipR q i) j := rnbrFlipComm q j i
          _ = flipR p j := by rw [hp]
      · obtain ⟨π, hfi, haj, hbk⟩ := exists_perm_three hfa hfb hab hij hik hjk
        have hy : rnbrTransport (flipR y f) p π y = q := by
          calc
            rnbrTransport (flipR y f) p π y =
                rnbrTransport (flipR y f) p π (flipR (flipR y f) f) :=
              congrArg (rnbrTransport (flipR y f) p π) (flipR_flipR y f).symm
            _ = flipR p i := by rw [rnbrTransportFlip, rnbrTransportSelf, hfi]
            _ = q := hqi.symm
        have hv : hview .none s p π =
            hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1 := by
          apply rnbrViewTriple
          intro w
          rw [hs]
          simp only [rnbrTransportFlip, rnbrTransportSelf, hy, haj, hbk, ← hr]
        refine ⟨π, ?_⟩
        rw [rnbrMove, hv, hQ]
        exact ⟨fun h => rnbrFlipNe q i (hp.symm.trans h), hpr⟩

/-- Positions are listed from the next activation. A singleton at distance two may act
only when it stays in the identity frame. -/
def rnbrGood {d : ℕ} (u : HRule) (p q r : rnbrWord d) : Prop :=
  (p ≠ q ∧ p ≠ r ∧ q ≠ r) ∨
  (p = q ∧ p ≠ r ∧ ¬ rnbrNear p r) ∨
  (p = r ∧ p ≠ q ∧ ¬ rnbrNear p q) ∨
  (q = r ∧ p ≠ q ∧ ¬ rnbrNear p q ∧
    (rnbrTwo p q → u.move d (hview .none ![p, q, r] p 1) = none))

private theorem rnbrGoodDistinct {d : ℕ} {u : HRule} {p q r : rnbrWord d}
    (h : rnbrGood u p q r) : ¬ (p = q ∧ p = r) := by
  rintro ⟨hpq, hpr⟩
  rcases h with h | h | h | h
  · exact h.1 hpq
  · exact h.2.1 hpr
  · exact h.2.1 hpq
  · exact h.2.1 hpq

private theorem rnbrAdvance {d : ℕ} (u : HRule) (y : rnbrWord d) (a b e f : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (hfa : f ≠ a) (hfb : f ≠ b)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1) = none)
    (p q r : rnbrWord d) (hgood : rnbrGood u p q r) :
    ∃ π, rnbrGood u q r (rnbrMove u ![p, q, r] p π) := by
  classical
  rcases hgood with h | h | h | h
  · obtain ⟨hpq, hpr, hqr⟩ := h
    by_cases hdanger :
        (rnbrNear q p ∧ (rnbrNear q r ∨ rnbrTwo q r)) ∨
        (rnbrNear r p ∧ (rnbrNear r q ∨ rnbrTwo r q))
    · rcases hdanger with ⟨hq, hqr'⟩ | ⟨hr, hrq⟩
      · obtain ⟨π, hq', hr'⟩ :=
          rnbrProtect u y a b e f hab hea hfa hfb hE hC hQ ![p, q, r] p q r
            (rnbrOccThree p q r) hq hqr' hpr
        exact ⟨π, Or.inl ⟨hqr, (Ne.symm hq'), (Ne.symm hr')⟩⟩
      · have hs (w : rnbrWord d) :
            (∃ l, (![p, q, r] : Fin 3 → rnbrWord d) l = w) ↔ w = p ∨ w = r ∨ w = q := by
          rw [rnbrOccThree]
          tauto
        obtain ⟨π, hr', hq'⟩ :=
          rnbrProtect u y a b e f hab hea hfa hfb hE hC hQ ![p, q, r] p r q
            hs hr hrq hpq
        exact ⟨π, Or.inl ⟨hqr, (Ne.symm hq'), (Ne.symm hr')⟩⟩
    · refine ⟨1, ?_⟩
      let v := rnbrMove u ![p, q, r] p 1
      change rnbrGood u q r v
      have hreverse {w : rnbrWord d} (hpw : p ≠ w) (hv : v = w) : rnbrNear w p := by
        rcases rnbrMoveCases u ![p, q, r] p 1 with hs | hm
        · exact (hpw (hs.symm.trans hv)).elim
        · change rnbrNear p v at hm
          rw [hv] at hm
          exact rnbrNearSymm hm
      by_cases hvq : v = q
      · have hn : ¬ rnbrNear q r :=
          fun h => hdanger (Or.inl ⟨hreverse hpq hvq, Or.inl h⟩)
        exact Or.inr (Or.inr (Or.inl ⟨hvq.symm, hqr, hn⟩))
      · by_cases hvr : v = r
        · have hn : ¬ rnbrNear q r :=
            fun h => hdanger (Or.inr ⟨hreverse hpr hvr, Or.inl (rnbrNearSymm h)⟩)
          have ht : ¬ rnbrTwo q r :=
            fun h => hdanger (Or.inr ⟨hreverse hpr hvr, Or.inr (rnbrTwoSymm h)⟩)
          exact Or.inr (Or.inr (Or.inr ⟨hvr.symm, hqr, hn, fun h => (ht h).elim⟩))
        · exact Or.inl ⟨hqr, Ne.symm hvq, Ne.symm hvr⟩
  · obtain ⟨hpq, hpr, hn⟩ := h
    subst q
    refine ⟨1, ?_⟩
    let v := rnbrMove u ![p, p, r] p 1
    change rnbrGood u p r v
    by_cases hv : v = p
    · exact Or.inr (Or.inr (Or.inl ⟨hv.symm, hpr, hn⟩))
    · exact Or.inl ⟨hpr, Ne.symm hv, (rnbrMoveNe u ![p, p, r] 1 hpr hn).symm⟩
  · obtain ⟨hpr, hpq, hn⟩ := h
    subst r
    refine ⟨1, ?_⟩
    let v := rnbrMove u ![p, q, p] p 1
    change rnbrGood u q p v
    by_cases hv : v = p
    · have hstay := (rnbrMoveStay u ![p, q, p] p 1).mp hv
      refine Or.inr (Or.inr (Or.inr ⟨hv.symm, hpq.symm, fun h => hn (rnbrNearSymm h), ?_⟩))
      intro _
      rw [hv, rnbrPairView p q, hstay]
    · exact Or.inl ⟨hpq.symm, (rnbrMoveNe u ![p, q, p] 1 hpq hn).symm, Ne.symm hv⟩
  · obtain ⟨hqr, hpq, hn, hstay⟩ := h
    subst r
    refine ⟨1, ?_⟩
    let v := rnbrMove u ![p, q, q] p 1
    change rnbrGood u q q v
    have hvq : v ≠ q := rnbrMoveNe u ![p, q, q] 1 hpq hn
    have hn' : ¬ rnbrNear q v := by
      intro hqv
      rcases rnbrMoveCases u ![p, q, q] p 1 with hs | hm
      · change v = p at hs
        rw [hs] at hqv
        exact hn (rnbrNearSymm hqv)
      · have ht := rnbrTwoOfNear hm (rnbrNearSymm hqv) hpq
        have hs : v = p := (rnbrMoveStay u ![p, q, q] p 1).mpr (hstay ht)
        rw [hs] at hqv
        exact hn (rnbrNearSymm hqv)
    exact Or.inr (Or.inl ⟨rfl, (Ne.symm hvq), hn'⟩)

noncomputable def rnbrPick {d : ℕ} (u : HRule) (p q r : rnbrWord d) :
    Equiv.Perm (Fin d) := by
  classical
  exact if h : ∃ π, rnbrGood u q r (rnbrMove u ![p, q, r] p π)
    then Classical.choose h else 1

private theorem rnbrPickOk {d : ℕ} (u : HRule) (p q r : rnbrWord d)
    (h : ∃ π, rnbrGood u q r (rnbrMove u ![p, q, r] p π)) :
    rnbrGood u q r (rnbrMove u ![p, q, r] p (rnbrPick u p q r)) := by
  unfold rnbrPick
  rw [dite_eq_left h]
  exact Classical.choose_spec h

def rnbrActor (t : ℕ) : Fin 3 := ⟨t % 3, by omega⟩

private theorem rnbrActorPeriod (t : ℕ) : rnbrActor (t + 3) = rnbrActor t := by
  apply Fin.ext
  change (t + 3) % 3 = t % 3
  omega

private theorem rnbrActorNeOne (t : ℕ) : rnbrActor (t + 1) ≠ rnbrActor t := by
  intro h
  have hv := congrArg Fin.val h
  change (t + 1) % 3 = t % 3 at hv
  omega

private theorem rnbrActorNeTwo (t : ℕ) : rnbrActor (t + 2) ≠ rnbrActor t := by
  intro h
  have hv := congrArg Fin.val h
  change (t + 2) % 3 = t % 3 at hv
  omega

private theorem rnbrActorsCover (t : ℕ) (j : Fin 3) :
    j = rnbrActor t ∨ j = rnbrActor (t + 1) ∨ j = rnbrActor (t + 2) := by
  by_cases h₀ : j.val = t % 3
  · exact Or.inl (Fin.ext h₀)
  by_cases h₁ : j.val = (t + 1) % 3
  · exact Or.inr (Or.inl (Fin.ext h₁))
  refine Or.inr (Or.inr (Fin.ext ?_))
  change j.val = (t + 2) % 3
  have hj := j.isLt
  omega

private theorem rnbrCycleView {d : ℕ} (t : ℕ) (s : Fin 3 → rnbrWord d)
    (p : rnbrWord d) (π : Equiv.Perm (Fin d)) :
    hview .none ![s (rnbrActor t), s (rnbrActor (t + 1)), s (rnbrActor (t + 2))] p π =
      hview .none s p π := by
  funext z
  rw [rnbrViewNone, rnbrViewNone]
  apply if_congr ?_ rfl rfl
  rw [rnbrOccThree]
  constructor
  · rintro (h | h | h)
    · exact ⟨rnbrActor t, h.symm⟩
    · exact ⟨rnbrActor (t + 1), h.symm⟩
    · exact ⟨rnbrActor (t + 2), h.symm⟩
  · rintro ⟨j, hj⟩
    rcases rnbrActorsCover t j with h | h | h
    · exact Or.inl (hj.symm.trans (congrArg s h))
    · exact Or.inr (Or.inl (hj.symm.trans (congrArg s h)))
    · exact Or.inr (Or.inr (hj.symm.trans (congrArg s h)))

def rnbrSchedule (t : ℕ) : Set (Fin 3) := {rnbrActor t}

private theorem rnbrScheduleOk :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order rnbrSchedule := by
  show _ ∧ RoundRobin rnbrSchedule
  refine ⟨⟨fun t => ⟨rnbrActor t, rfl⟩, ?_⟩, ⟨1, ?_⟩⟩
  · intro a t
    refine ⟨t * 3 + a.val, by omega, ?_⟩
    show a ∈ ({rnbrActor (t * 3 + a.val)} : Set (Fin 3))
    rw [Set.mem_singleton_iff]
    apply Fin.ext
    change a.val = (t * 3 + a.val) % 3
    have ha := a.isLt
    omega
  · intro t j hj
    have he : rnbrActor t = j := Fin.ext hj
    change ({rnbrActor t} : Set (Fin 3)) = {j}
    rw [he]

noncomputable def rnbrPositions {d : ℕ} (u : HRule) (s : Fin 3 → rnbrWord d) :
    ℕ → Fin 3 → rnbrWord d
  | 0 => s
  | t + 1 =>
    let c := rnbrPositions u s t
    let p := c (rnbrActor t)
    let q := c (rnbrActor (t + 1))
    let r := c (rnbrActor (t + 2))
    Function.update c (rnbrActor t) (rnbrMove u c p (rnbrPick u p q r))

/-- At the view `R` the robot moves onto its occupied neighbour `flipR y f`. -/
theorem path3_bad_endOut_high_cOut_tCentre_qStay_rNbr (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some a)
    (hQ : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] (flipR y f) 1) = none)
    (hR : u.move d (hview .none ![flipR y f, y, flipR (flipR y a) b] y 1) = some f) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  -- The invariant applies under the endpoint, centre, and bent-view answers.
  clear hd4 heb hA hT hR
  let hk : 1 ≤ (3 : ℕ) := by decide
  let st : Fin 3 → rnbrWord d := ![y, flipR y a, flipR y b]
  refine ⟨3, hk, st, ?_, ⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩, ?_⟩
  · intro j
    fin_cases j
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
  let pos := rnbrPositions u st
  let frame : ℕ → Fin 3 → Equiv.Perm (Fin d) := fun t _ =>
    rnbrPick u (pos t (rnbrActor t)) (pos t (rnbrActor (t + 1))) (pos t (rnbrActor (t + 2)))
  have hstep (t : ℕ) : pos (t + 1) = Function.update (pos t) (rnbrActor t)
      (rnbrMove u (pos t) (pos t (rnbrActor t)) (frame t (rnbrActor t))) := rfl
  have hinv (t : ℕ) :
      rnbrGood u (pos t (rnbrActor t)) (pos t (rnbrActor (t + 1))) (pos t (rnbrActor (t + 2))) := by
    induction t with
    | zero =>
      change rnbrGood u y (flipR y a) (flipR y b)
      exact Or.inl ⟨(rnbrFlipNe y a).symm, (rnbrFlipNe y b).symm,
        fun h => hab (rnbrFlipInj y h)⟩
    | succ t ih =>
      let p := pos t (rnbrActor t)
      let q := pos t (rnbrActor (t + 1))
      let r := pos t (rnbrActor (t + 2))
      have hs := rnbrPickOk u p q r
        (rnbrAdvance u y a b e f hab hea hfa hfb hE hC hQ p q r ih)
      have hv : hview .none ![p, q, r] p (rnbrPick u p q r) =
          hview .none (pos t) p (rnbrPick u p q r) :=
        rnbrCycleView t (pos t) p (rnbrPick u p q r)
      have hm : rnbrMove u ![p, q, r] p (rnbrPick u p q r) =
          rnbrMove u (pos t) p (frame t (rnbrActor t)) := by
        unfold rnbrMove
        rw [hv]
      rw [hm] at hs
      change rnbrGood u (pos (t + 1) (rnbrActor (t + 1)))
        (pos (t + 1) (rnbrActor (t + 2))) (pos (t + 1) (rnbrActor (t + 3)))
      rw [rnbrActorPeriod t, hstep t, Function.update_of_ne (rnbrActorNeOne t),
        Function.update_of_ne (rnbrActorNeTwo t), Function.update_self]
      exact hs
  let run : HExecution Models.axes_hypercube_rr ⟨d, hd, 3, hk, st⟩ u :=
    { pos := pos
      active := rnbrSchedule
      frame := frame
      start := rfl
      sched := rnbrScheduleOk
      step_active := by
        intro t j hj
        have he : j = rnbrActor t := hj
        subst j
        rw [hstep t, Function.update_self]
        rfl
      step_idle := by
        intro t j hj
        have he : j ≠ rnbrActor t := hj
        rw [hstep t]
        exact Function.update_of_ne he _ _ }
  intro hsol
  refine not_gathers_of_forall (pos := pos) (fun t hg => ?_) (hsol.2 run)
  exact rnbrGoodDistinct (hinv t) ⟨hg _ _, hg _ _⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTAQStayRNbr


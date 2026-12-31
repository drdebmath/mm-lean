module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.SuccModEq
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers12

@[expose] public section

/-!
# The 5-ring with one hole, endpoints stay and inner nodes move inward

| Source | Lean | Status |
|---|---|---|
| Navarra2025Oblivious, Corollary III.1 (pp. 5–6) | `fiveFour_esmiPairTowardIsoStay` | PROVED (CONDITIONAL: the move hypotheses of this case) |

Case where pair robots can move toward each other and the isolated robot stays (piece of hub
task #1396), under no multiplicity detection, the sequential scheduler and round robin, for every
team of at least five robots and arbitrary multiplicities at the endpoints.

**The adversary.**  With the hole `y`, the start occupies `y + 1, …, y + 4`, with one robot `a`
at `y + 2` and one robot `b` at `y + 3`; let `d` be a robot at `y + 4`.  The fixed cyclic order
starts `a, b, d` (`perm3`), the other robots follow in any order.  In round 0, `a` takes the frame
with the hole at `-2` and steps to `y + 3` (`h1`).  From then on the occupied nodes are exactly
`y + 1, y + 3, y + 4`: a robot at `y + 1` sees the symmetric view `V` and stays (`hiso`); a pair
robot takes the frame of `P` or of its reflection `Q`, whichever `htoward` makes move, and steps
onto the other pair node (`move_flip`).  The pair nodes stay occupied (`Ph`): before `a` acts,
`a` and `d` share a pair node and `b` holds the other; before `b` acts, `a` and `b` share one and
`d` holds the other; before `d` acts, `b` and `d` share one and `a` holds the other; the other
robots never leave a pair node empty since `a, d` and `b` sit on opposite pair nodes while they act.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The pair node on side `s`: `y + 3` when `s`, `y + 4` otherwise. -/
def pnode (y : ZMod 5) (s : Bool) : ZMod 5 := if s then y + 3 else y + 4

/-- Where a robot goes: pair robots flip, the others stay. -/
def pflip (y x : ZMod 5) : ZMod 5 :=
  if x = y + 3 then y + 4 else if x = y + 4 then y + 3 else x

/-- The occupancy `{y + 1, y + 3, y + 4}`. -/
def occ3 (y x : ZMod 5) : Bool :=
  decide (x = y + 1) || decide (x = y + 3) || decide (x = y + 4)

/-- For every hole `y` and offset `z`, the indicator of `occ3 y (y + 1 + sign true * z)` is `1` exactly when `z = 0 ∨ z = 2 ∨ z = 3`, and `0` otherwise. Thus the view from the isolated node `y + 1` in orientation `true` sees the occupied nodes `y + 1`, `y + 3` and `y + 4` at those offsets. -/
private theorem fV : ∀ y z : ZMod 5, (if occ3 y (y + 1 + sign true * z) = true then 1 else 0) =
    (if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0 : ℕ) := by decide
/-- For every hole `y` and offset `z`, the indicator of `occ3 y (y + 3 + sign true * z)` is `1` exactly when `z = 0 ∨ z = 1 ∨ z = 3`, and `0` otherwise. Thus the view from the pair node `y + 3` in orientation `true` sees the occupied nodes `y + 3`, `y + 4` and `y + 1` at those offsets. -/
private theorem fP3 : ∀ y z : ZMod 5, (if occ3 y (y + 3 + sign true * z) = true then 1 else 0) =
    (if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0 : ℕ) := by decide
/-- For every hole `y` and offset `z`, the indicator of `occ3 y (y + 3 + sign false * z)` is `1` exactly when `z = 0 ∨ z = 2 ∨ z = 4`, and `0` otherwise. Thus the view from the pair node `y + 3` in orientation `false` sees the occupied nodes `y + 3`, `y + 1` and `y + 4` at those offsets. -/
private theorem fQ3 : ∀ y z : ZMod 5, (if occ3 y (y + 3 + sign false * z) = true then 1 else 0) =
    (if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0 : ℕ) := by decide
/-- For every hole `y` and offset `z`, the indicator of `occ3 y (y + 4 + sign false * z)` is `1` exactly when `z = 0 ∨ z = 1 ∨ z = 3`, and `0` otherwise. Thus the view from the pair node `y + 4` in orientation `false` sees the occupied nodes `y + 4`, `y + 3` and `y + 1` at those offsets. -/
private theorem fP4 : ∀ y z : ZMod 5, (if occ3 y (y + 4 + sign false * z) = true then 1 else 0) =
    (if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0 : ℕ) := by decide
/-- For every hole `y` and offset `z`, the indicator of `occ3 y (y + 4 + sign true * z)` is `1` exactly when `z = 0 ∨ z = 2 ∨ z = 4`, and `0` otherwise. Thus the view from the pair node `y + 4` in orientation `true` sees the occupied nodes `y + 4`, `y + 1` and `y + 3` at those offsets. -/
private theorem fQ4 : ∀ y z : ZMod 5, (if occ3 y (y + 4 + sign true * z) = true then 1 else 0) =
    (if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0 : ℕ) := by decide
/-- For every hole `y` and offset `z`, the indicator of `decide (y + 2 + sign true * z ≠ y)` is `0` exactly when `z = -2`, and `1` otherwise. Thus the view from the initial node `y + 2` in orientation `true` has the hole `y` only at offset `-2`. -/
private theorem fI : ∀ y z : ZMod 5, (if decide (y + 2 + sign true * z ≠ y) = true then 1 else 0) =
    (if z = -2 then 0 else 1 : ℕ) := by decide

/-- For every hole `y`, moving from `y + 1` with `sign true` and `Move.stay.delta` stays at `y + 1`, which is `pflip y (y + 1)`: the isolated node does not move. -/
private theorem gV : ∀ y : ZMod 5,
    y + 1 + sign true * (Move.stay.delta : ZMod 5) = pflip y (y + 1) := by decide
/-- For every hole `y`, moving from `y + 3` with `sign true` and `Move.fwd.delta` reaches `y + 4`, which is `pflip y (y + 3)`: the pair robot at `y + 3` flips to the other pair node. -/
private theorem gP3 : ∀ y : ZMod 5,
    y + 3 + sign true * (Move.fwd.delta : ZMod 5) = pflip y (y + 3) := by decide
/-- For every hole `y`, moving from `y + 3` with `sign false` and `Move.bwd.delta` reaches `y + 4`, which is `pflip y (y + 3)`: in the reflected orientation the pair robot at `y + 3` likewise flips to the other pair node. -/
private theorem gQ3 : ∀ y : ZMod 5,
    y + 3 + sign false * (Move.bwd.delta : ZMod 5) = pflip y (y + 3) := by decide
/-- For every hole `y`, moving from `y + 4` with `sign false` and `Move.fwd.delta` reaches `y + 3`, which is `pflip y (y + 4)`: the pair robot at `y + 4` flips to the other pair node. -/
private theorem gP4 : ∀ y : ZMod 5,
    y + 4 + sign false * (Move.fwd.delta : ZMod 5) = pflip y (y + 4) := by decide
/-- For every hole `y`, moving from `y + 4` with `sign true` and `Move.bwd.delta` reaches `y + 3`, which is `pflip y (y + 4)`: in the reflected orientation the pair robot at `y + 4` likewise flips to the other pair node. -/
private theorem gQ4 : ∀ y : ZMod 5,
    y + 4 + sign true * (Move.bwd.delta : ZMod 5) = pflip y (y + 4) := by decide
/-- For every hole `y`, moving from `y + 2` with `sign true` and `Move.fwd.delta` reaches `y + 3`: the initial move from `y + 2` joins the pair at `y + 3`. -/
private theorem gI : ∀ y : ZMod 5, y + 2 + sign true * (Move.fwd.delta : ZMod 5) = y + 3 := by
  decide

/-- Flipping the pair node on side `s` gives the pair node on the opposite side `!s`: `pflip` exchanges `y + 3` and `y + 4`. -/
private theorem flipN : ∀ (y : ZMod 5) (s : Bool), pflip y (pnode y s) = pnode y (!s) := by decide
/-- If `x` is one of the occupied nodes `y + 1`, `y + 3` or `y + 4`, then `pflip y x` is again one of them: the isolated node `y + 1` is fixed and the two pair nodes are exchanged. -/
private theorem flip_in : ∀ y x : ZMod 5, (x = y + 1 ∨ x = y + 3 ∨ x = y + 4) →
    (pflip y x = y + 1 ∨ pflip y x = y + 3 ∨ pflip y x = y + 4) := by decide
/-- `pflip` fixes the isolated node `y + 1`, which is neither pair node. -/
private theorem flip1 : ∀ y : ZMod 5, pflip y (y + 1) = y + 1 := by decide
/-- In `ZMod 5`, a node `x` different from the hole `y` and from `y + 2` must be one of `y + 1`, `y + 3` or `y + 4`. -/
private theorem in3 : ∀ y x : ZMod 5, x ≠ y → x ≠ y + 2 → (x = y + 1 ∨ x = y + 3 ∨ x = y + 4) := by
  decide
/-- `pnode y true` is the pair node `y + 3`, by definition. -/
private theorem pn_t : ∀ y : ZMod 5, pnode y true = y + 3 := by decide
/-- `pnode y false` is the pair node `y + 4`, by definition. -/
private theorem pn_f : ∀ y : ZMod 5, pnode y false = y + 4 := by decide
/-- `y + 1` is different from the hole `y`. -/
private theorem n1 : ∀ y : ZMod 5, y + 1 ≠ y := by decide
/-- `y + 2` is different from the hole `y`. -/
private theorem n2 : ∀ y : ZMod 5, y + 2 ≠ y := by decide
/-- `y + 3` is different from the hole `y`. -/
private theorem n3 : ∀ y : ZMod 5, y + 3 ≠ y := by decide
/-- `y + 4` is different from the hole `y`. -/
private theorem n4 : ∀ y : ZMod 5, y + 4 ≠ y := by decide
/-- `y + 1` is different from `y + 2`. -/
private theorem d12 : ∀ y : ZMod 5, y + 1 ≠ y + 2 := by decide
/-- `y + 1` is different from `y + 3`. -/
private theorem d13 : ∀ y : ZMod 5, y + 1 ≠ y + 3 := by decide
private theorem d23 : ∀ y : ZMod 5, y + 2 ≠ y + 3 := by decide
private theorem d24 : ∀ y : ZMod 5, y + 2 ≠ y + 4 := by decide
private theorem d34 : ∀ y : ZMod 5, y + 3 ≠ y + 4 := by decide

/-! ### Views and moves -/

private theorem dest_of {alg : RingProgram} {c : Fin alg.robots → ZMod 5} {j : Fin alg.robots}
    {o : Bool} {f : ZMod 5 → ℕ} {mv : Move} (hv : view .none c (c j) o = f)
    (hm : alg.move 5 f = mv) : dest .none alg c o j = c j + sign o * mv.delta := by
  simp only [dest, hv, hm]

/-- In a configuration occupying exactly `y + 1, y + 3, y + 4`, every robot has a frame in which
it goes to `pflip y` of its node. -/
private theorem move_flip (alg : RingProgram)
    (htoward : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd ∨
      alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hiso : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay)
    (y : ZMod 5) (c : Fin alg.robots → ZMod 5)
    (hin : ∀ i, c i = y + 1 ∨ c i = y + 3 ∨ c i = y + 4)
    (h1 : ∃ i, c i = y + 1) (h3 : ∃ i, c i = y + 3) (h4 : ∃ i, c i = y + 4)
    (j : Fin alg.robots) : ∃ o, dest .none alg c o j = pflip y (c j) := by
  have hR : ∀ x, (∃ i, c i = x) ↔ occ3 y x = true := by
    intro x
    constructor
    · rintro ⟨i, rfl⟩
      rcases hin i with h | h | h <;> simp [occ3, h]
    · intro hx
      simp only [occ3, Bool.or_eq_true, decide_eq_true_eq] at hx
      rcases hx with (rfl | rfl) | rfl
      · exact h1
      · exact h3
      · exact h4
  have fin : ∀ (x0 : ZMod 5) (o : Bool) (f : ZMod 5 → ℕ) (mv : Move), c j = x0 →
      (∀ z, (if occ3 y (x0 + sign o * z) = true then 1 else 0) = f z) → alg.move 5 f = mv →
      x0 + sign o * mv.delta = pflip y x0 → ∃ o, dest .none alg c o j = pflip y (c j) := by
    intro x0 o f mv hx hf hm hd
    refine ⟨o, ?_⟩
    have hv : view .none c (c j) o = f := by
      rw [view_eq_ite_of_bool c (occ3 y) hR (c j) o, hx]
      exact funext hf
    rw [dest_of hv hm, hx, hd]
  rcases hin j with h | h | h
  · exact fin _ true _ _ h (fV y) hiso (gV y)
  · rcases htoward with hP | hQ
    · exact fin _ true _ _ h (fP3 y) hP (gP3 y)
    · exact fin _ false _ _ h (fQ3 y) hQ (gQ3 y)
  · rcases htoward with hP | hQ
    · exact fin _ false _ _ h (fP4 y) hP (gP4 y)
    · exact fin _ true _ _ h (fQ4 y) hQ (gQ4 y)

/-! ### The invariant -/

/-- Every robot is at `y + 1`, `y + 3` or `y + 4`. -/
def Inside {k : ℕ} (y : ZMod 5) (c : Fin k → ZMod 5) : Prop :=
  ∀ i, c i = y + 1 ∨ c i = y + 3 ∨ c i = y + 4

/-- The places of `a`, `b`, `d` before the activation at position `p` of the cyclic order. -/
def Ph {k : ℕ} (y : ZMod 5) (a b d : Fin k) (p : ℕ) (c : Fin k → ZMod 5) : Prop :=
  ∃ s : Bool, if p = 1 then c a = pnode y s ∧ c b = pnode y s ∧ c d = pnode y (!s)
    else if p = 2 then c b = pnode y s ∧ c d = pnode y s ∧ c a = pnode y (!s)
    else c a = pnode y s ∧ c d = pnode y s ∧ c b = pnode y (!s)

/-- The invariant at time `t`: the start, or the three-node configuration. -/
def Inv {k : ℕ} (y : ZMod 5) (st : Fin k → ZMod 5) (e1 a b d : Fin k) (t : ℕ)
    (c : Fin k → ZMod 5) : Prop :=
  (t = 0 ∧ c = st) ∨ (Inside y c ∧ c e1 = y + 1 ∧ Ph y a b d (t % k) c)

private theorem ph_occ {k : ℕ} {y : ZMod 5} {a b d : Fin k} {p : ℕ} {c : Fin k → ZMod 5}
    (h : Ph y a b d p c) : (∃ i, c i = y + 3) ∧ (∃ i, c i = y + 4) := by
  obtain ⟨s, hs⟩ := h
  have key : ∃ i i', c i = pnode y s ∧ c i' = pnode y (!s) := by
    split_ifs at hs
    · exact ⟨a, d, hs.1, hs.2.2⟩
    · exact ⟨b, a, hs.1, hs.2.2⟩
    · exact ⟨a, b, hs.1, hs.2.2⟩
  obtain ⟨i, i', hi, hi'⟩ := key
  cases s
  · rw [pn_f] at hi
    rw [Bool.not_false, pn_t] at hi'
    exact ⟨⟨i', hi'⟩, ⟨i, hi⟩⟩
  · rw [pn_t] at hi
    rw [Bool.not_true, pn_f] at hi'
    exact ⟨⟨i, hi⟩, ⟨i', hi'⟩⟩

private theorem ph_step {k : ℕ} (hk : 4 ≤ k) (y : ZMod 5) (π : Equiv.Perm (Fin k)) (a b d : Fin k)
    (ha : π ⟨0, by omega⟩ = a) (hb : π ⟨1, by omega⟩ = b) (hd : π ⟨2, by omega⟩ = d)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (p : ℕ) (hp : p < k) (c : Fin k → ZMod 5) (h : Ph y a b d p c) :
    Ph y a b d (if p + 1 < k then p + 1 else 0)
      (Function.update c (π ⟨p, hp⟩) (pflip y (c (π ⟨p, hp⟩)))) := by
  obtain ⟨s, hs⟩ := h
  by_cases h0 : p = 0
  · have hj : π ⟨p, hp⟩ = a := by subst h0; exact ha
    rw [ite_eq_right (by omega : ¬ p = 1), ite_eq_right (by omega : ¬ p = 2)] at hs
    refine ⟨!s, ?_⟩
    rw [ite_eq_left (by omega : p + 1 < k), ite_eq_left (by omega : p + 1 = 1), hj]
    exact ⟨by rw [Function.update_self, hs.1, flipN],
      by rw [Function.update_of_ne hab.symm, hs.2.2],
      by rw [Function.update_of_ne had.symm, hs.2.1, Bool.not_not]⟩
  by_cases h1 : p = 1
  · have hj : π ⟨p, hp⟩ = b := by subst h1; exact hb
    rw [ite_eq_left h1] at hs
    refine ⟨!s, ?_⟩
    rw [ite_eq_left (by omega : p + 1 < k), ite_eq_right (by omega : ¬ p + 1 = 1),
      ite_eq_left (by omega : p + 1 = 2), hj]
    exact ⟨by rw [Function.update_self, hs.2.1, flipN],
      by rw [Function.update_of_ne hbd.symm, hs.2.2],
      by rw [Function.update_of_ne hab, hs.1, Bool.not_not]⟩
  by_cases h2 : p = 2
  · have hj : π ⟨p, hp⟩ = d := by subst h2; exact hd
    rw [ite_eq_right h1, ite_eq_left h2] at hs
    refine ⟨!s, ?_⟩
    rw [ite_eq_left (by omega : p + 1 < k), ite_eq_right (by omega : ¬ p + 1 = 1),
      ite_eq_right (by omega : ¬ p + 1 = 2), hj]
    exact ⟨by rw [Function.update_of_ne had, hs.2.2],
      by rw [Function.update_self, hs.2.1, flipN],
      by rw [Function.update_of_ne hbd, hs.1, Bool.not_not]⟩
  · rw [ite_eq_right h1, ite_eq_right h2] at hs
    have hne : ∀ (q : ℕ) (hq : q < k) (x : Fin k), π ⟨q, hq⟩ = x → q ≠ p →
        π ⟨p, hp⟩ ≠ x := by
      intro q hq x hx hqp e
      have h' := congrArg Fin.val (π.injective (e.trans hx.symm))
      change p = q at h'
      exact hqp h'.symm
    have hja := hne 0 (by omega) a ha (by omega)
    have hjb := hne 1 (by omega) b hb (by omega)
    have hjd := hne 2 (by omega) d hd (by omega)
    have q1 : ¬ (if p + 1 < k then p + 1 else 0) = 1 := by split_ifs <;> first | omega | exact not_false
    have q2 : ¬ (if p + 1 < k then p + 1 else 0) = 2 := by split_ifs <;> first | omega | exact not_false
    refine ⟨s, ?_⟩
    rw [ite_eq_right q1, ite_eq_right q2]
    exact ⟨by rw [Function.update_of_ne hja.symm, hs.1],
      by rw [Function.update_of_ne hjd.symm, hs.2.1],
      by rw [Function.update_of_ne hjb.symm, hs.2.2]⟩

private theorem inv_not_gathered {k : ℕ} {y : ZMod 5} {st : Fin k → ZMod 5} {e1 a b d : Fin k}
    {t : ℕ} {c : Fin k → ZMod 5} (hng : ¬ Gathered st) (h : Inv y st e1 a b d t c) :
    ¬ Gathered c := by
  rcases h with ⟨_, rfl⟩ | ⟨_, hce, hph⟩
  · exact hng
  · intro hg
    obtain ⟨i, hi⟩ := (ph_occ hph).1
    have := hg e1 i
    rw [hce, hi] at this
    exact d13 y this

/-! ### The cyclic order -/

private theorem perm3 {k : ℕ} (z0 z1 z2 a b d : Fin k) (h01 : z0 ≠ z1) (h02 : z0 ≠ z2)
    (h12 : z1 ≠ z2) (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) :
    ∃ π : Equiv.Perm (Fin k), π z0 = a ∧ π z1 = b ∧ π z2 = d := by
  obtain ⟨b', hb'def⟩ : ∃ b', b' = Equiv.swap z0 a b := ⟨_, rfl⟩
  have hb' : b' ≠ z0 := by
    intro e
    apply hab
    have h := congrArg (Equiv.swap z0 a) e
    rw [hb'def, Equiv.swap_apply_self, Equiv.swap_apply_left] at h
    exact h.symm
  obtain ⟨π1, p0, p1⟩ : ∃ π1 : Equiv.Perm (Fin k), π1 z0 = a ∧ π1 z1 = b :=
    ⟨Equiv.swap z0 a * Equiv.swap z1 b',
      by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h01 hb'.symm,
        Equiv.swap_apply_left],
      by rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, hb'def, Equiv.swap_apply_self]⟩
  have hd0 : π1.symm d ≠ z0 := by
    intro e
    apply had
    rw [← p0, ← e, Equiv.apply_symm_apply]
  have hd1 : π1.symm d ≠ z1 := by
    intro e
    apply hbd
    rw [← p1, ← e, Equiv.apply_symm_apply]
  refine ⟨π1 * Equiv.swap z2 (π1.symm d), ?_, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h02 hd0.symm, p0]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h12 hd1.symm, p1]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.apply_symm_apply]

private theorem succ_mod_eq {k : ℕ} (hk : 0 < k) (t : ℕ) :
    (t + 1) % k = if t % k + 1 < k then t % k + 1 else 0 := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.succ_mod_eq_ite hk t

theorem fiveFour_esmiPairTowardIsoStay (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hk : 5 ≤ alg.robots) (hng : ¬ Gathered (w.start alg.robots))
    (y : ZMod w.n) (hy : ∀ j, w.start alg.robots j ≠ y)
    (hcov : ∀ x, x ≠ y → ∃ j, w.start alg.robots j = x)
    (h0 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move w.n (fun z => if z = -2 then 0 else 1) = .fwd)
    (hinner : ∀ i j, (w.start alg.robots i = y + 2 ∨ w.start alg.robots i = y - 2) →
      w.start alg.robots i = w.start alg.robots j → i = j)
    (htoward : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd))
    (hiso : (alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  rcases w with ⟨n, hn, st⟩
  change n = 5 at h5
  subst n
  have hk0 : 0 < alg.robots := by omega
  have hinner' : ∀ i j, (st alg.robots i = y + 2 ∨ st alg.robots i = y - 2) →
      st alg.robots i = st alg.robots j → i = j := hinner
  have hy' : ∀ j, st alg.robots j ≠ y := hy
  have hcov' : ∀ x, x ≠ y → ∃ j, st alg.robots j = x := hcov
  have hng' : ¬ Gathered (st alg.robots) := hng
  obtain ⟨a, ha⟩ := hcov' (y + 2) (n2 y)
  obtain ⟨b, hb⟩ := hcov' (y + 3) (n3 y)
  obtain ⟨d, hd⟩ := hcov' (y + 4) (n4 y)
  obtain ⟨e1, he1⟩ := hcov' (y + 1) (n1 y)
  have hab : a ≠ b := by rintro rfl; exact d23 y (ha.symm.trans hb)
  have had : a ≠ d := by rintro rfl; exact d24 y (ha.symm.trans hd)
  have hbd : b ≠ d := by rintro rfl; exact d34 y (hb.symm.trans hd)
  have hea : e1 ≠ a := by rintro rfl; exact d12 y (he1.symm.trans ha)
  -- the fixed cyclic order: `a`, `b`, `d` first
  obtain ⟨π, hpa, hpb, hpd⟩ := perm3 (k := alg.robots) ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨2, by omega⟩
    a b d (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) hab had hbd
  let idx : ℕ → Fin alg.robots := fun t => π ⟨t % alg.robots, Nat.mod_lt t hk0⟩
  have hidx0 : idx 0 = a := by
    have : (⟨0 % alg.robots, Nat.mod_lt 0 hk0⟩ : Fin alg.robots) = ⟨0, by omega⟩ :=
      Fin.ext (Nat.zero_mod _)
    simp only [idx, this]
    exact hpa
  have step : ∀ t (c : Fin alg.robots → ZMod 5), Inv y (st alg.robots) e1 a b d t c →
      ∃ o, Inv y (st alg.robots) e1 a b d (t + 1)
        (Function.update c (idx t) (dest .none alg c o (idx t))) := by
    intro t c hc
    rcases hc with ⟨rfl, rfl⟩ | ⟨hin, hce, hph⟩
    · -- the first activation: the robot at `y + 2` moves to `y + 3`
      refine ⟨true, Or.inr ?_⟩
      have hR0 : ∀ x, (∃ i, st alg.robots i = x) ↔ (fun x => decide (x ≠ y)) x = true := by
        intro x
        constructor
        · rintro ⟨i, rfl⟩
          exact decide_eq_true (hy' i)
        · intro hx
          exact hcov' x (of_decide_eq_true hx)
      have hv : view .none (st alg.robots) (st alg.robots a) true =
          (fun z => if z = -2 then 0 else 1) := by
        rw [view_eq_ite_of_bool _ _ hR0, ha]
        exact funext (fI y)
      have hdest : dest .none alg (st alg.robots) true (idx 0) = y + 3 := by
        rw [hidx0, dest_of hv h1, ha, gI]
      rw [hdest, hidx0]
      refine ⟨?_, ?_, ?_⟩
      · intro i
        by_cases hia : i = a
        · rw [hia, Function.update_self]
          exact Or.inr (Or.inl rfl)
        · rw [Function.update_of_ne hia]
          exact in3 y _ (hy' i) (fun e => hia (hinner' i a (Or.inl e) (e.trans ha.symm)))
      · rw [Function.update_of_ne hea, he1]
      · rw [show (0 + 1) % alg.robots = 1 from Nat.mod_eq_of_lt (by omega)]
        refine ⟨true, ?_⟩
        rw [ite_eq_left rfl]
        exact ⟨by rw [Function.update_self, pn_t],
          by rw [Function.update_of_ne hab.symm, hb, pn_t],
          by rw [Function.update_of_ne had.symm, hd, Bool.not_true, pn_f]⟩
    · obtain ⟨o, hmv⟩ := move_flip alg htoward hiso y c hin ⟨e1, hce⟩ (ph_occ hph).1
        (ph_occ hph).2 (idx t)
      refine ⟨o, Or.inr ?_⟩
      rw [hmv]
      refine ⟨?_, ?_, ?_⟩
      · intro i
        by_cases hi : i = idx t
        · rw [hi, Function.update_self]
          exact flip_in y _ (hin _)
        · rw [Function.update_of_ne hi]
          exact hin i
      · by_cases he : e1 = idx t
        · rw [he, Function.update_self, ← he, hce, flip1]
        · rw [Function.update_of_ne he, hce]
      · rw [succ_mod_eq hk0 t]
        exact ph_step (by omega) y π a b d hpa hpb hpd hab had hbd (t % alg.robots)
          (Nat.mod_lt t hk0) c hph
  let orient : ℕ → (Fin alg.robots → ZMod 5) → Bool := fun t c =>
    if h : Inv y (st alg.robots) e1 a b d t c then Classical.choose (step t c h) else true
  let pos : ℕ → Fin alg.robots → ZMod 5 :=
    Nat.rec (st alg.robots) (fun t c =>
      Function.update c (idx t) (dest .none alg c (orient t c) (idx t)))
  have hpos (t : ℕ) : pos (t + 1) = Function.update (pos t) (idx t)
      (dest .none alg (pos t) (orient t (pos t)) (idx t)) := rfl
  have hinv : ∀ t, Inv y (st alg.robots) e1 a b d t (pos t) := by
    intro t
    induction t with
    | zero => exact Or.inl ⟨rfl, rfl⟩
    | succ t ih =>
      rw [hpos]
      have e : orient t (pos t) = Classical.choose (step t (pos t) ih) := dite_eq_left ih
      rw [e]
      exact Classical.choose_spec (step t (pos t) ih)
  let active : MobilityMatters.Schedule.RoundSchedule (Fin alg.robots) := fun t => {idx t}
  have hact (t : ℕ) (j : Fin alg.robots) : j ∈ active t ↔ j = idx t :=
    Set.mem_singleton_iff
  have hrr : RoundRobin active := by
    refine ⟨π, fun t j ht => ?_⟩
    have : (⟨t % alg.robots, Nat.mod_lt t hk0⟩ : Fin alg.robots) = j := Fin.ext ht
    show ({π ⟨t % alg.robots, Nat.mod_lt t hk0⟩} : Set (Fin alg.robots)) = {π j}
    rw [this]
  have hfair : active.Fair := by
    intro x t
    refine ⟨alg.robots * t + (π.symm x).val, ?_, ?_⟩
    · have : t ≤ alg.robots * t := Nat.le_mul_of_pos_left t hk0
      omega
    · rw [hact]
      have he : (alg.robots * t + (π.symm x).val) % alg.robots = (π.symm x).val := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (π.symm x).isLt]
      show x = π ⟨(alg.robots * t + (π.symm x).val) % alg.robots, _⟩
      have hf : (⟨(alg.robots * t + (π.symm x).val) % alg.robots, Nat.mod_lt _ hk0⟩ :
          Fin alg.robots) = π.symm x := Fin.ext he
      rw [hf, Equiv.apply_symm_apply]
  refine ⟨{
    pos := pos
    active := active
    orient := fun t _ => orient t (pos t)
    start := rfl
    step_active := ?_
    step_idle := ?_
    sched := by
      rw [hs, ho]
      exact ⟨⟨fun t => ⟨idx t, rfl⟩, hfair⟩, hrr⟩ }, ?_⟩
  · intro t j hj
    have hj' := (hact t j).1 hj
    subst j
    rw [hpos, Function.update_self, hm]
  · intro t j hj
    rw [hpos, Function.update_of_ne (fun e => hj ((hact t j).2 e))]
  · exact not_gathers_of_forall (fun t => inv_not_gathered hng' (hinv t))

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

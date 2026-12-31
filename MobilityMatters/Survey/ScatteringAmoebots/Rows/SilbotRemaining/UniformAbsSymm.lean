module

public import MobilityMatters.Survey.ScatteringAmoebots.Rows.SilbotRemaining.UniformAbsCheck
public import Mathlib.Tactic.Abel

@[expose] public section

/-!
# The uniform SILBOT candidate: symmetry reduction of the abstract graph (hub #3156 piece)

| Source | Lean | Status |
| --- | --- | --- |
| #3156 split, brief (a) | `graphOK_of_normal` | PROVED |

`GraphOK` is invariant under translations of the heads, under the lattice isometries (with
the frames composed accordingly), under adding 2 to one particle's frame rotation, and under
exchanging particles 1 and 2; so it suffices to know it for the normalised frames
(`o 0 = ⟨0, false⟩`, `(o 1, o 2) ∈ frameCases`) and `h0 0 = 0`.
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining.UniformAbs
open MobilityMatters.Assemble.Matter MobilityMatters.Matter

/-- The even directions of `ZMod 6`: `symmEven s` holds exactly when `s = 0`, `s = 2` or `s = 4`. These are the shifts by which a frame rotation may be changed without changing the response of the uniform candidate. -/
def symmEven (s : ZMod 6) : Prop := s = 0 ∨ s = 2 ∨ s = 4

/-- Negation preserves evenness: for every `s : ZMod 6`, if `symmEven s` then `symmEven (-s)`. Thus the inverse of a symmetry change, whose shifts are negated, still has even shifts. -/
theorem symmEven_neg : ∀ s, symmEven s → symmEven (-s) := by
  unfold symmEven
  decide

/-- Shifting the input direction by `2` shifts the response by `2`: for every `d : ZMod 6`, `SilbotUniformGeometry.response (d + 2) = SilbotUniformGeometry.response d + 2`. This is the response equivariance behind the even-shift symmetry. -/
private theorem symmResponse_two :
    ∀ d : ZMod 6, SilbotUniformGeometry.response (d + 2) =
      SilbotUniformGeometry.response d + 2 := by decide

/-- The view determined by the head-indicator `b : ZMod 6 -> Bool`: in direction `d` the neighbouring cell is `.contracted` when `b d` is true and `.empty` otherwise, and the remaining components of the `Silbot.View` are the constant values `fun _ _ => .hidden`, `fun _ => false` and `fun _ _ => false`. -/
def symmView (b : ZMod 6 → Bool) : Silbot.View :=
  ⟨fun d => if b d then .contracted else .empty,
    fun _ _ => .hidden, fun _ => false, fun _ _ => false⟩

/-- Reading `symmView b` in direction `d` recovers the indicator: `SilbotUniformGeometry.isHead ((symmView b).near d) = b d`, for every `b : ZMod 6 -> Bool` and `d : ZMod 6`. -/
private theorem symmView_head (b : ZMod 6 → Bool) (d : ZMod 6) :
    SilbotUniformGeometry.isHead ((symmView b).near d) = b d := by
  cases h : b d <;> simp [symmView, h, SilbotUniformGeometry.isHead]

/-- Shift an action by `s : ZMod 6`: `.stay` is unchanged, and `.expand d` becomes `.expand (d + s)`. This is how a program action transforms when the view is rotated by `s`. -/
def symmAction (s : ZMod 6) : Silbot.Action → Silbot.Action
  | .stay => .stay
  | .expand d => .expand (d + s)

/-- Encode an action as an `Option (ZMod 6)`: `.stay` codes to `none` and `.expand d` codes to `some d`. The code distinguishes staying from expanding and records the expansion direction. -/
def symmActionCode : Silbot.Action → Option (ZMod 6)
  | .stay => none
  | .expand d => some d

/-- The encoding `symmActionCode` is injective: two actions with the same code are equal. Hence equality of programs may be checked through their action codes. -/
private theorem symmActionCode_injective : Function.Injective symmActionCode := by
  intro a b h
  cases a <;> cases b <;> simp_all [symmActionCode]

/-- Read a six-bit head indicator as a function of direction: `symmBits b0 b1 b2 b3 b4 b5 d` returns `b0`, `b1`, `b2`, `b3`, `b4` or `b5` according as `d` is `0`, `1`, `2`, `3` or `4`, and `b5` for the remaining direction. -/
def symmBits (b0 b1 b2 b3 b4 b5 : Bool) (d : ZMod 6) : Bool :=
  if d = 0 then b0 else if d = 1 then b1 else if d = 2 then b2 else
    if d = 3 then b3 else if d = 4 then b4 else b5

/-- For a shift `s` with `s = 2` or `s = 4`, the program on the view whose head indicator is `symmBits b0 b1 b2 b3 b4 b5` shifted by `s` has the same action code as `symmAction s` applied to the program on the unshifted view. The hypothesis restricts `s` to the nonzero even shifts; the case `s = 0` is handled separately in `symmProgram_shift`. -/
private theorem symmBits_shift :
    ∀ (b0 b1 b2 b3 b4 b5 : Bool) (s : ZMod 6), s = 2 ∨ s = 4 →
      symmActionCode (SilbotUniformGeometry.program
        (symmView (fun d => symmBits b0 b1 b2 b3 b4 b5 (d - s)))) =
      symmActionCode (symmAction s
        (SilbotUniformGeometry.program (symmView (symmBits b0 b1 b2 b3 b4 b5)))) := by
  intro b0 b1
  cases b0 <;> cases b1 <;> decide

/-- If `hs : symmEven s`, then shifting the head indicator `b` by `s`, i.e. using `fun d => b (d - s)`, shifts the program's action by `s`: `SilbotUniformGeometry.program (symmView (fun d => b (d - s))) = symmAction s (SilbotUniformGeometry.program (symmView b))`. -/
private theorem symmProgram_shift (b : ZMod 6 → Bool) (s : ZMod 6) (hs : symmEven s) :
    SilbotUniformGeometry.program (symmView (fun d => b (d - s))) =
      symmAction s (SilbotUniformGeometry.program (symmView b)) := by
  rcases hs with rfl | hs
  · have he : (fun d : ZMod 6 => b (d - 0)) = b := by simp
    rw [he]
    cases SilbotUniformGeometry.program (symmView b) <;> simp [symmAction]
  · have hb : symmBits (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) = b := by
      funext d
      have hd : ∀ d : ZMod 6, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by
        decide
      rcases hd d with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [← hb]
    exact symmActionCode_injective (symmBits_shift (b 0) (b 1) (b 2) (b 3) (b 4) (b 5) s hs)

/-- A symmetry change from the frame assignment `o` to the frame assignment `o'`, for three particles. It consists of a node equivalence `point`, a particle equivalence `particle`, and a shift `shift i : ZMod 6` for each particle `i`, with `even_shift` requiring every `shift i` to be even. The field `adj` says `point` preserves lattice adjacency, and `port` says that stepping from `x` in the direction `(o i).toGlobal d` and then applying `point` gives the same node as applying `point` first and stepping in the direction `(o' (particle i)).toGlobal (d + shift i)`. -/
structure SymmChange (o o' : Fin 3 → LocalOrientation) where
  point : Node ≃ Node
  particle : Fin 3 ≃ Fin 3
  shift : Fin 3 → ZMod 6
  even_shift : ∀ i, symmEven (shift i)
  adj : ∀ x y, lattice.Adj (point x) (point y) ↔ lattice.Adj x y
  port : ∀ i x d, point (x + dirVec ((o i).toGlobal d)) =
    point x + dirVec ((o' (particle i)).toGlobal (d + shift i))

/-- The inverse symmetry change of `c : SymmChange o o'`, as a `SymmChange o' o`. It swaps `point` and `particle` with their inverses and negates each shift, taking the shift of the preimage particle `c.particle.symm i` for particle `i`; the negated shifts remain even, and adjacency and port preservation follow from those of `c`. -/
def symmInverse {o o' : Fin 3 → LocalOrientation} (c : SymmChange o o') :
    SymmChange o' o where
  point := c.point.symm
  particle := c.particle.symm
  shift := fun i => -c.shift (c.particle.symm i)
  even_shift := fun i => symmEven_neg _ (c.even_shift (c.particle.symm i))
  adj := by
    intro x y
    simpa only [Equiv.apply_symm_apply] using (c.adj (c.point.symm x) (c.point.symm y)).symm
  port := by
    intro i x d
    apply c.point.injective
    have hp := c.port (c.particle.symm i) (c.point.symm x)
      (d + -c.shift (c.particle.symm i))
    simpa [add_assoc] using hp.symm

/-- Transport a head assignment `h : Fin 3 -> Node` by a particle equivalence `p` and a node equivalence `e`: particle `i` gets the head `e (h (p.symm i))`, i.e. the `e`-image of the head of the particle that `p` sends to `i`. -/
def symmHeads (p : Fin 3 ≃ Fin 3) (e : Node ≃ Node) (h : Fin 3 → Node) :
    Fin 3 → Node :=
  fun i => e (h (p.symm i))

/-- Transport an abstract state `a : AState (Fin 3)` by a particle equivalence `p` and a node equivalence `e`: its heads become `symmHeads p e a.head`, and the target of particle `i` becomes the `e`-image of the target of particle `p.symm i` (with `none` preserved by `Option.map`). -/
def symmState (p : Fin 3 ≃ Fin 3) (e : Node ≃ Node) (a : AState (Fin 3)) :
    AState (Fin 3) :=
  ⟨symmHeads p e a.head, fun i => (a.target (p.symm i)).map e⟩

/-- Applying `symmHeads` with the inverse equivalences `p.symm` and `e.symm` to `symmHeads p e h` recovers the original head assignment `h`. -/
private theorem symmHeads_back (p : Fin 3 ≃ Fin 3) (e : Node ≃ Node) (h : Fin 3 → Node) :
    symmHeads p.symm e.symm (symmHeads p e h) = h := by
  funext i
  change e.symm (e (h (p.symm (p i)))) = h i
  simp only [Equiv.symm_apply_apply]

/-- Applying `symmState` with the inverse equivalences `p.symm` and `e.symm` to `symmState p e a` recovers the original abstract state `a`, for both its heads and its targets. -/
private theorem symmState_back (p : Fin 3 ≃ Fin 3) (e : Node ≃ Node) (a : AState (Fin 3)) :
    symmState p.symm e.symm (symmState p e a) = a := by
  apply astate_eq (symmHeads_back p e a.head)
  funext i
  change ((a.target (p.symm (p i))).map e).map e.symm = a.target i
  rw [Equiv.symm_apply_apply]
  cases a.target i <;> simp

/-- Transporting an abstract state `a` by the identity particle and node equivalences leaves it unchanged: `symmState (Equiv.refl _) (Equiv.refl _) a = a`. -/
private theorem symmState_refl (a : AState (Fin 3)) :
    symmState (Equiv.refl _) (Equiv.refl _) a = a := by
  refine astate_eq (a := symmState (Equiv.refl _) (Equiv.refl _) a) (b := a) ?_ ?_
  · rfl
  · funext i
    change (a.target i).map id = a.target i
    cases a.target i <;> rfl

/-- Occupancy in a direction is preserved by a symmetry change `c : SymmChange o o'`: some head lies at the transformed position of particle `c.particle i` plus `dirVec ((o' (c.particle i)).toGlobal (d + c.shift i))` in `symmHeads c.particle c.point h` if and only if some head lies at `h i + dirVec ((o i).toGlobal d)` in `h`. The hypothesis is none beyond the fields of `c`; the shift `c.shift i` and the `port` field account for the change of orientation. -/
private theorem symmOccupied {o o' : Fin 3 → LocalOrientation} (c : SymmChange o o')
    (h : Fin 3 → Node) (i : Fin 3) (d : ZMod 6) :
    (∃ j, symmHeads c.particle c.point h j =
      symmHeads c.particle c.point h (c.particle i) +
        dirVec ((o' (c.particle i)).toGlobal (d + c.shift i))) ↔
    ∃ j, h j = h i + dirVec ((o i).toGlobal d) := by
  simp only [symmHeads, Equiv.symm_apply_apply, ← c.port i (h i) d]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨c.particle.symm j, c.point.injective hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨c.particle j, by simpa only [Equiv.symm_apply_apply] using congrArg c.point hj⟩

/-- When the shift of particle `i` vanishes (`hz : c.shift i = 0`), the view of particle `c.particle i` in the transformed heads `symmHeads c.particle c.point h` under the frame assignment `o'` is exactly the view of particle `i` in `h` under `o`: `aview (o' (c.particle i)) (symmHeads c.particle c.point h) (c.particle i) = aview (o i) h i`. -/
private theorem symmView_eq {o o' : Fin 3 → LocalOrientation} (c : SymmChange o o')
    (h : Fin 3 → Node) (i : Fin 3) (hz : c.shift i = 0) :
    aview (o' (c.particle i)) (symmHeads c.particle c.point h) (c.particle i) =
      aview (o i) h i := by
  unfold aview
  congr 1
  funext d
  have hp := symmOccupied c h i d
  rw [hz, add_zero] at hp
  by_cases hd : ∃ j, h j = h i + dirVec ((o i).toGlobal d)
  · simp only [if_pos hd, if_pos (hp.2 hd)]
  · simp only [if_neg hd, if_neg (mt hp.1 hd)]

/-- Two booleans `a` and `b` are equal whenever they agree on being `true`: if `(a = true) ↔ (b = true)` then `a = b`. -/
private theorem symmBool_eq {a b : Bool} (h : (a = true) ↔ (b = true)) : a = b := by
  cases a <;> cases b <;> simp_all

/-- The program decision is equivariant under a symmetry change `c : SymmChange o o'`: the action computed from the view of particle `c.particle i` in the transformed heads `symmHeads c.particle c.point h` under `o'` equals `symmAction (c.shift i)` applied to the action computed from the view of particle `i` in `h` under `o`. The evenness of `c.shift i` (from `c.even_shift`) is what makes the shifted decision agree with the program on the shifted view. -/
private theorem symmDecision {o o' : Fin 3 → LocalOrientation} (c : SymmChange o o')
    (h : Fin 3 → Node) (i : Fin 3) :
    SilbotUniformGeometry.program
      (aview (o' (c.particle i)) (symmHeads c.particle c.point h) (c.particle i)) =
      symmAction (c.shift i) (SilbotUniformGeometry.program (aview (o i) h i)) := by
  let b : ZMod 6 → Bool := fun d => SilbotUniformGeometry.isHead ((aview (o i) h i).near d)
  have hb : SilbotUniformGeometry.program (aview (o i) h i) =
      SilbotUniformGeometry.program (symmView b) := by
    apply program_congr
    intro d
    exact (symmView_head b d).symm
  have hbits (d : ZMod 6) :
      SilbotUniformGeometry.isHead ((aview (o' (c.particle i))
        (symmHeads c.particle c.point h) (c.particle i)).near (d + c.shift i)) = b d := by
    apply symmBool_eq
    simpa only [b, isHead_aview] using symmOccupied c h i d
  have hv : SilbotUniformGeometry.program
      (aview (o' (c.particle i)) (symmHeads c.particle c.point h) (c.particle i)) =
      SilbotUniformGeometry.program (symmView (fun d => b (d - c.shift i))) := by
    apply program_congr
    intro d
    rw [symmView_head]
    simpa only [sub_add_cancel] using hbits (d - c.shift i)
  rw [hv, hb]
  exact symmProgram_shift b _ (c.even_shift i)

/-- Updating a function `a : Fin 3 -> α` at index `i` to `x` and then reindexing by `p.symm` and applying `f : α -> β` is the same as reindexing and applying `f` first and updating the result at index `p i` to `f x`. No hypothesis is needed beyond the types and indices. -/
private theorem symmUpdate {α β : Type} (p : Fin 3 ≃ Fin 3) (f : α → β)
    (a : Fin 3 → α) (i : Fin 3) (x : α) :
    (fun j => f ((Function.update a i x) (p.symm j))) =
      Function.update (fun j => f (a (p.symm j))) (p i) (f x) := by
  funext j
  by_cases hj : j = p i
  · subst j
    simp
  · have hji : p.symm j ≠ i := by
      intro he
      exact hj ((p.apply_symm_apply j).symm.trans (congrArg p he))
    simp [Function.update_of_ne, hj, hji]

/-- Transporting commutes with reserving a target: `symmState p e` applied to the state whose target at `i` is set to `some x` (heads unchanged) gives the state obtained from `symmState p e a` by setting its target at `p i` to `some (e x)`, with the same transformed heads. -/
private theorem symmReserveState (p : Fin 3 ≃ Fin 3) (e : Node ≃ Node)
    (a : AState (Fin 3)) (i : Fin 3) (x : Node) :
    symmState p e ⟨a.head, Function.update a.target i (some x)⟩ =
      ⟨(symmState p e a).head, Function.update (symmState p e a).target (p i) (some (e x))⟩ :=
  astate_eq rfl (symmUpdate p (Option.map e) a.target i (some x))

/-- Transporting a commit state commutes with `symmState`: applying `symmState p e` to the state obtained from `a` by moving the head of particle `i` to `x` and clearing its target to `none` gives the state obtained from `symmState p e a` by moving the head of particle `p i` to `e x` and clearing its target to `none`. No hypothesis is needed beyond `p`, `e`, `a`, `i` and `x`; both components are reindexed by `symmUpdate`. -/
private theorem symmCommitState (p : Fin 3 ≃ Fin 3) (e : Node ≃ Node)
    (a : AState (Fin 3)) (i : Fin 3) (x : Node) :
    symmState p e ⟨Function.update a.head i x, Function.update a.target i none⟩ =
      ⟨Function.update (symmState p e a).head (p i) (e x),
        Function.update (symmState p e a).target (p i) none⟩ :=
  astate_eq (symmUpdate p e a.head i x) (symmUpdate p (Option.map e) a.target i none)

/-- A single abstract step is preserved by a symmetry change `c : SymmChange o o'`: if `h : AStep o a b`, then `AStep o' (symmState c.particle c.point a) (symmState c.particle c.point b)`. For a `reserve`, the transported decision is the decision shifted by `c.shift i` (`symmDecision`) and the target is moved by `c.port`; for a `commit`, the heads and targets are transported by `symmCommitState`. -/
private theorem symmStep {o o' : Fin 3 → LocalOrientation} (c : SymmChange o o')
    {a b : AState (Fin 3)} (h : AStep o a b) :
    AStep o' (symmState c.particle c.point a) (symmState c.particle c.point b) := by
  cases h with
  | reserve i d hf hd =>
    have hf' : (symmState c.particle c.point a).target (c.particle i) = none := by
      simp [symmState, hf]
    have hd' : SilbotUniformGeometry.program
        (aview (o' (c.particle i)) (symmState c.particle c.point a).head (c.particle i)) =
        .expand (d + c.shift i) := by
      change SilbotUniformGeometry.program
        (aview (o' (c.particle i)) (symmHeads c.particle c.point a.head) (c.particle i)) =
        .expand (d + c.shift i)
      calc
        _ = symmAction (c.shift i) (SilbotUniformGeometry.program (aview (o i) a.head i)) :=
          symmDecision c a.head i
        _ = symmAction (c.shift i) (.expand d) := congrArg (symmAction (c.shift i)) hd
        _ = _ := rfl
    have hh : (symmState c.particle c.point a).head (c.particle i) = c.point (a.head i) := by
      simp [symmState, symmHeads]
    rw [symmReserveState, c.port, ← hh]
    exact AStep.reserve _ _ _ hf' hd'
  | commit i x hx =>
    rw [symmCommitState]
    exact AStep.commit _ _ _ (by simp [symmState, hx])

/-- The step relation is invariant under a symmetry change `c : SymmChange o o'`: for states `a b : AState (Fin 3)`, `AStep o a b` holds if and only if `AStep o' (symmState c.particle c.point a) (symmState c.particle c.point b)` holds. The forward direction is `symmStep`; the backward direction applies `symmStep` to `symmInverse c` and cancels the transport with `symmState_back`. -/
private theorem symmStep_iff {o o' : Fin 3 → LocalOrientation} (c : SymmChange o o')
    (a b : AState (Fin 3)) :
    AStep o a b ↔ AStep o' (symmState c.particle c.point a) (symmState c.particle c.point b) := by
  refine ⟨symmStep c, fun h => ?_⟩
  have hb := symmStep (symmInverse c) h
  change AStep o
    (symmState c.particle.symm c.point.symm (symmState c.particle c.point a))
    (symmState c.particle.symm c.point.symm (symmState c.particle c.point b)) at hb
  simpa only [symmState_back] using hb

/-- A node equivalence detects a `some` target after mapping: for `a : Option Node`, `x : Node` and `e : Node ≃ Node`, if `a.map e = some (e x)` then `a = some x`. The case `a = none` is impossible, and for `a = some y` injectivity of `e` gives `y = x` from `e y = e x`. -/
private theorem symmMap_eq (e : Node ≃ Node) {a : Option Node} {x : Node}
    (h : a.map e = some (e x)) : a = some x := by
  cases a with
  | none => cases h
  | some y =>
    have hy : e y = e x := Option.some.inj h
    rw [e.injective hy]

/-- Goodness is preserved by a symmetry change `c : SymmChange o o'`: if `h : Good a`, then `Good (symmState c.particle c.point a)`. Distinctness of heads follows from injectivity of `c.particle` and `c.point`; a target of the transported state comes from a target of `a` by surjectivity of `c.point`, and its adjacency, non-head and unique-reservation properties are transported with `c.adj`, injectivity and `symmMap_eq`. -/
private theorem symmGood {o o' : Fin 3 → LocalOrientation} (c : SymmChange o o')
    {a : AState (Fin 3)} (h : Good a) : Good (symmState c.particle c.point a) := by
  refine ⟨?_, ?_⟩
  · intro i j hij he
    exact h.1 (c.particle.symm i) (c.particle.symm j)
      (fun he' => hij (c.particle.symm.injective he')) (c.point.injective he)
  · intro i x hx
    obtain ⟨y, rfl⟩ := c.point.surjective x
    change (a.target (c.particle.symm i)).map c.point = some (c.point y) at hx
    obtain ⟨ha, hh, ht⟩ := h.2 (c.particle.symm i) y (symmMap_eq c.point hx)
    refine ⟨(c.adj _ _).2 ha, fun j he => hh (c.particle.symm j) (c.point.injective he), ?_⟩
    intro j hji he
    exact ht (c.particle.symm j) (fun he' => hji (c.particle.symm.injective he'))
      (symmMap_eq c.point he)

/-- Settledness is preserved by a symmetry change `c : SymmChange o o'`: if `h : Settled a`, then `Settled (symmState c.particle c.point a)`. Every transported target is `none` because `Option.map` preserves `none`; non-adjacency of transported heads pulls back to non-adjacency in `a` through the forward direction of `c.adj`. -/
private theorem symmSettled {o o' : Fin 3 → LocalOrientation} (c : SymmChange o o')
    {a : AState (Fin 3)} (h : Settled a) : Settled (symmState c.particle c.point a) := by
  refine ⟨fun i => ?_, fun i j ha => ?_⟩
  · exact congrArg (Option.map c.point) (h.1 (c.particle.symm i))
  · exact h.2 (c.particle.symm i) (c.particle.symm j) ((c.adj _ _).1 ha)

/-- Goodness is invariant under a symmetry change `c : SymmChange o o'`: for `a : AState (Fin 3)`, `Good a` holds if and only if `Good (symmState c.particle c.point a)` holds. The forward direction is `symmGood`; the backward direction applies `symmGood` to `symmInverse c` and cancels the transport with `symmState_back`. -/
private theorem symmGood_iff {o o' : Fin 3 → LocalOrientation} (c : SymmChange o o')
    (a : AState (Fin 3)) : Good a ↔ Good (symmState c.particle c.point a) := by
  refine ⟨symmGood c, fun h => ?_⟩
  have ha := symmGood (symmInverse c) h
  change Good (symmState c.particle.symm c.point.symm (symmState c.particle c.point a)) at ha
  simpa only [symmState_back] using ha

/-- Settledness is invariant under a symmetry change `c : SymmChange o o'`: for `a : AState (Fin 3)`, `Settled a` holds if and only if `Settled (symmState c.particle c.point a)` holds. The forward direction is `symmSettled`; the backward direction applies `symmSettled` to `symmInverse c` and cancels the transport with `symmState_back`. -/
private theorem symmSettled_iff {o o' : Fin 3 → LocalOrientation} (c : SymmChange o o')
    (a : AState (Fin 3)) : Settled a ↔ Settled (symmState c.particle c.point a) := by
  refine ⟨symmSettled c, fun h => ?_⟩
  have ha := symmSettled (symmInverse c) h
  change Settled (symmState c.particle.symm c.point.symm (symmState c.particle c.point a)) at ha
  simpa only [symmState_back] using ha

/-- The start condition is preserved by a symmetry change `c : SymmChange o o'`: if `hs : Start h`, then `Start (symmHeads c.particle c.point h)`. Distinctness of heads pulls back through injectivity of `c.particle` and `c.point`; the distance-two condition for an adjacent pair is pulled back through the forward direction of `c.adj` and its witness `x` (or intermediate `z`) is pushed forward through `c.point`. -/
private theorem symmStart {o o' : Fin 3 → LocalOrientation} (c : SymmChange o o')
    {h : Fin 3 → Node} (hs : Start h) : Start (symmHeads c.particle c.point h) := by
  have hne {a b : Fin 3} (hab : a ≠ b) : c.particle.symm a ≠ c.particle.symm b :=
    fun he => hab (c.particle.symm.injective he)
  refine ⟨?_, ?_⟩
  · intro i j hij he
    exact hs.1 (c.particle.symm i) (c.particle.symm j) (hne hij) (c.point.injective he)
  · intro i j k hij hki hkj ha
    obtain ⟨x, hx, hd⟩ := hs.2 (c.particle.symm i) (c.particle.symm j) (c.particle.symm k)
      (hne hij) (hne hki) (hne hkj) ((c.adj _ _).1 ha)
    refine ⟨c.point x, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
      rcases hx with hx | hx
      · exact Or.inl (congrArg c.point hx)
      · exact Or.inr (congrArg c.point hx)
    · rcases hd with hd | ⟨z, h1, h2⟩
      · exact Or.inl ((c.adj _ _).2 hd)
      · exact Or.inr ⟨c.point z, (c.adj _ _).2 h1, (c.adj _ _).2 h2⟩

/-- Interactingness is preserved by a symmetry change `c : SymmChange o o'`: if `hi : Interacting h`, witnessed by distinct particles `i` and `j` with `lattice.Adj (h i) (h j)`, then `Interacting (symmHeads c.particle c.point h)`, witnessed by `c.particle i` and `c.particle j`: distinctness follows from injectivity of `c.particle`, and adjacency is pushed forward through the backward direction of `c.adj`. -/
private theorem symmInteracting {o o' : Fin 3 → LocalOrientation} (c : SymmChange o o')
    {h : Fin 3 → Node} (hi : Interacting h) : Interacting (symmHeads c.particle c.point h) := by
  obtain ⟨i, j, hn, ha⟩ := hi
  refine ⟨c.particle i, c.particle j, fun he => hn (c.particle.injective he), ?_⟩
  simpa only [symmHeads, Equiv.symm_apply_apply] using (c.adj _ _).2 ha

/-- The start condition is invariant under a symmetry change `c : SymmChange o o'`: for `h : Fin 3 → Node`, `Start h` holds if and only if `Start (symmHeads c.particle c.point h)` holds. The forward direction is `symmStart`; the backward direction applies `symmStart` to `symmInverse c` and cancels the transport with `symmHeads_back`. -/
private theorem symmStart_iff {o o' : Fin 3 → LocalOrientation} (c : SymmChange o o')
    (h : Fin 3 → Node) : Start h ↔ Start (symmHeads c.particle c.point h) := by
  refine ⟨symmStart c, fun hh => ?_⟩
  have hs := symmStart (symmInverse c) hh
  change Start (symmHeads c.particle.symm c.point.symm (symmHeads c.particle c.point h)) at hs
  simpa only [symmHeads_back] using hs

/-- Interactingness is invariant under a symmetry change `c : SymmChange o o'`: for `h : Fin 3 → Node`, `Interacting h` holds if and only if `Interacting (symmHeads c.particle c.point h)` holds. The forward direction is `symmInteracting`; the backward direction applies `symmInteracting` to `symmInverse c` and cancels the transport with `symmHeads_back`. -/
private theorem symmInteracting_iff {o o' : Fin 3 → LocalOrientation} (c : SymmChange o o')
    (h : Fin 3 → Node) : Interacting h ↔ Interacting (symmHeads c.particle c.point h) := by
  refine ⟨symmInteracting c, fun hh => ?_⟩
  have hi := symmInteracting (symmInverse c) hh
  change Interacting (symmHeads c.particle.symm c.point.symm (symmHeads c.particle c.point h)) at hi
  simpa only [symmHeads_back] using hi

/-- Pull `GraphOK` back along a symmetry change `c : SymmChange o o'`: if `hg : GraphOK o' (symmHeads c.particle c.point h)`, then `GraphOK o h`. Reachability from the initial state is transported by `symmStep`, goodness and settledness transfer through `symmGood_iff` and `symmSettled_iff`, and the rank for `o` is the rank for `o'` composed with `symmState c.particle c.point`. -/
private theorem symmGraph_pull {o o' : Fin 3 → LocalOrientation} (c : SymmChange o o')
    (h : Fin 3 → Node) (hg : GraphOK o' (symmHeads c.particle c.point h)) : GraphOK o h := by
  have reach {a : AState (Fin 3)}
      (hr : Relation.ReflTransGen (AStep o) ⟨h, fun _ => none⟩ a) :
      Relation.ReflTransGen (AStep o') ⟨symmHeads c.particle c.point h, fun _ => none⟩
        (symmState c.particle c.point a) := by
    induction hr with
    | refl => exact .refl
    | tail _ hbc ih => exact ih.tail (symmStep c hbc)
  obtain ⟨good, ⟨rank, decrease⟩, settled⟩ := hg
  refine ⟨?_, ⟨fun a => rank (symmState c.particle c.point a), ?_⟩, ?_⟩
  · intro a ha
    exact (symmGood_iff c a).2 (good _ (reach ha))
  · intro a b ha hab
    exact decrease _ _ (reach ha) ((symmStep_iff c a b).1 hab)
  · intro a ha hsink
    apply (symmSettled_iff c a).2
    apply settled _ (reach ha)
    intro b hb
    have hb' := symmStep (symmInverse c) hb
    change AStep o
      (symmState c.particle.symm c.point.symm (symmState c.particle c.point a))
      (symmState c.particle.symm c.point.symm b) at hb'
    rw [symmState_back] at hb'
    exact hsink _ hb'

/-- `GraphOK` is invariant under a symmetry change `c : SymmChange o o'`: for `h : Fin 3 -> Node`, `GraphOK o h` holds if and only if `GraphOK o' (symmHeads c.particle c.point h)` holds. The forward direction pulls back along `symmInverse c`; the backward direction is `symmGraph_pull c h`. -/
private theorem symmGraph_iff {o o' : Fin 3 → LocalOrientation} (c : SymmChange o o')
    (h : Fin 3 → Node) : GraphOK o h ↔ GraphOK o' (symmHeads c.particle c.point h) := by
  refine ⟨fun hg => ?_, symmGraph_pull c h⟩
  apply symmGraph_pull (symmInverse c) (symmHeads c.particle c.point h)
  change GraphOK o (symmHeads c.particle.symm c.point.symm (symmHeads c.particle c.point h))
  simpa only [symmHeads_back] using hg

/-- Transfer a `GraphOK` hypothesis from the symmetric image to the original frames: if `hg` gives `GraphOK o' (symmHeads c.particle c.point h)` whenever the transported heads are `Start` and `Interacting`, then `Start h` and `Interacting h` imply `GraphOK o h`. The start and interacting hypotheses are moved to the image by `symmStart_iff` and `symmInteracting_iff`, and the conclusion is pulled back by `symmGraph_iff`. -/
private theorem symmPull {o o' : Fin 3 → LocalOrientation} (c : SymmChange o o')
    (h : Fin 3 → Node) (hg : Start (symmHeads c.particle c.point h) →
      Interacting (symmHeads c.particle c.point h) → GraphOK o' (symmHeads c.particle c.point h)) :
    Start h → Interacting h → GraphOK o h := by
  intro hs hi
  exact (symmGraph_iff c h).2 (hg ((symmStart_iff c h).1 hs) ((symmInteracting_iff c h).1 hi))

/-- Adjacency is preserved by a node equivalence `e : Node ≃ Node` that sends a step by `d` to a step by `f d`, provided `f : ZMod 6 -> ZMod 6` is surjective. Under `he : ∀ x d, e (x + dirVec d) = e x + dirVec (f d)` and `hf : Function.Surjective f`, for all `x y : Node`, `lattice.Adj (e x) (e y)` holds if and only if `lattice.Adj x y` holds; surjectivity is used to invert the direction in the forward direction. -/
theorem symmAdj_of_dirs (e : Node ≃ Node) (f : ZMod 6 → ZMod 6)
    (hf : Function.Surjective f) (he : ∀ x d, e (x + dirVec d) = e x + dirVec (f d))
    (x y : Node) : lattice.Adj (e x) (e y) ↔ lattice.Adj x y := by
  change (∃ d : ZMod 6, e y = e x + dirVec d) ↔ (∃ d : ZMod 6, y = x + dirVec d)
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨k, rfl⟩ := hf d
    exact ⟨k, e.injective (hd.trans (he x k).symm)⟩
  · rintro ⟨d, rfl⟩
    exact ⟨f d, he x d⟩

/-- The translation of `Node` by `v : Node` as a node equivalence: `symmTranslate v` sends `x` to `x + v`, with inverse sending `x` to `x - v`. -/
def symmTranslate (v : Node) : Node ≃ Node where
  toFun x := x + v
  invFun x := x - v
  left_inv x := by simp
  right_inv x := by simp

/-- Translation commutes with a lattice step: for `v x : Node` and `d : ZMod 6`, `symmTranslate v (x + dirVec d) = symmTranslate v x + dirVec d`. -/
theorem symmTranslate_dir (v x : Node) (d : ZMod 6) :
    symmTranslate v (x + dirVec d) = symmTranslate v x + dirVec d := by
  change (x + dirVec d) + v = (x + v) + dirVec d
  abel

/-- The symmetry change for a translation: `symmTranslation o v : SymmChange o o` has point `symmTranslate v`, the identity particle equivalence, and zero shift for every particle, so the frames are unchanged. Its adjacency property comes from `symmAdj_of_dirs` with the identity direction map, and its port property from `symmTranslate_dir`. -/
def symmTranslation (o : Fin 3 → LocalOrientation) (v : Node) : SymmChange o o where
  point := symmTranslate v
  particle := Equiv.refl _
  shift := fun _ => 0
  even_shift := fun _ => Or.inl rfl
  adj := symmAdj_of_dirs (symmTranslate v) id (fun d => ⟨d, rfl⟩) (symmTranslate_dir v)
  port := by
    intro i x d
    change _ = symmTranslate v x + dirVec ((o i).toGlobal (d + 0))
    simpa only [add_zero] using symmTranslate_dir v x ((o i).toGlobal d)

/-- The one-step lattice rotation as a node equivalence: `symmTurn` sends `(x.1, x.2)` to `(-x.2, x.1 + x.2)`, with inverse sending `x` to `(x.1 + x.2, -x.1)`. It is the rotation that shifts a step direction by `1`, as shown by `symmTurn_dir`. -/
def symmTurn : Node ≃ Node where
  toFun x := (-x.2, x.1 + x.2)
  invFun x := (x.1 + x.2, -x.1)
  left_inv x := by apply Prod.ext <;> dsimp <;> omega
  right_inv x := by apply Prod.ext <;> dsimp <;> omega

/-- The one-step rotation `symmTurn` sends a step by `d` to a step by `d + 1`: for `x : Node` and `d : ZMod 6`, `symmTurn (x + dirVec d) = symmTurn x + dirVec (d + 1)`. -/
private theorem symmTurn_dir (x : Node) (d : ZMod 6) :
    symmTurn (x + dirVec d) = symmTurn x + dirVec (d + 1) := by
  have hd : ∀ d : ZMod 6, symmTurn (dirVec d) = dirVec (d + 1) := by decide
  rw [← hd d]
  apply Prod.ext
  · change -(x.2 + (dirVec d).2) = -x.2 + -(dirVec d).2
    omega
  · change x.1 + (dirVec d).1 + (x.2 + (dirVec d).2) =
      x.1 + x.2 + ((dirVec d).1 + (dirVec d).2)
    omega

/-- The `n`-fold iteration of the one-step rotation `symmTurn` as a node equivalence: `symmRotate 0` is the identity, and `symmRotate (n + 1)` is `symmRotate n` composed with `symmTurn`. -/
def symmRotate : ℕ → Node ≃ Node
  | 0 => Equiv.refl _
  | n + 1 => (symmRotate n).trans symmTurn

/-- The `n`-fold rotation `symmRotate n` sends a step by `d` to a step by `d + (n : ZMod 6)`: for `n : ℕ`, `x : Node` and `d : ZMod 6`, `symmRotate n (x + dirVec d) = symmRotate n x + dirVec (d + (n : ZMod 6))`. -/
theorem symmRotate_dir (n : ℕ) (x : Node) (d : ZMod 6) :
    symmRotate n (x + dirVec d) = symmRotate n x + dirVec (d + (n : ZMod 6)) := by
  induction n with
  | zero => simp [symmRotate]
  | succ n ih =>
    change symmTurn (symmRotate n (x + dirVec d)) =
      symmTurn (symmRotate n x) + dirVec (d + ((n + 1 : ℕ) : ZMod 6))
    rw [ih, symmTurn_dir] <;> simp only [Nat.cast_add, Nat.cast_one, add_assoc]

/-- Rotate a local orientation by `n : ℕ` steps: `symmTurnFrame n o` keeps `o.flip` and replaces `o.rot` by `o.rot + (n : ZMod 6)`. Its global direction is shifted by the same amount, as shown by `symmTurnFrame_port`. -/
def symmTurnFrame (n : ℕ) (o : LocalOrientation) : LocalOrientation :=
  ⟨o.rot + (n : ZMod 6), o.flip⟩

/-- Rotating a local orientation by `n : ℕ` shifts its global direction by `(n : ZMod 6)`: for every `o : LocalOrientation` and `d : ZMod 6`, `(symmTurnFrame n o).toGlobal d = o.toGlobal d + (n : ZMod 6)`. This is the `port` property used by `symmRotation`. -/
private theorem symmTurnFrame_port (n : ℕ) (o : LocalOrientation) (d : ZMod 6) :
    (symmTurnFrame n o).toGlobal d = o.toGlobal d + (n : ZMod 6) := by
  rcases o with ⟨r, f⟩
  cases f <;> simp [symmTurnFrame, LocalOrientation.toGlobal] <;> abel

/-- The symmetry change rotating every frame by `n : ℕ` steps: `symmRotation n o : SymmChange o (fun i => symmTurnFrame n (o i))`. Its point equivalence is the `n`-fold rotation `symmRotate n`, its particle equivalence is the identity, and its shift is `0` for every particle, so no direction shift is needed beyond the change of frames. Adjacency follows from `symmRotate_dir` and the `port` property from `symmTurnFrame_port` together with `symmRotate_dir`. -/
def symmRotation (n : ℕ) (o : Fin 3 → LocalOrientation) :
    SymmChange o (fun i => symmTurnFrame n (o i)) where
  point := symmRotate n
  particle := Equiv.refl _
  shift := fun _ => 0
  even_shift := fun _ => Or.inl rfl
  adj := symmAdj_of_dirs (symmRotate n) (fun d => d + (n : ZMod 6))
    (fun d => ⟨d - (n : ZMod 6), sub_add_cancel _ _⟩) (symmRotate_dir n)
  port := by
    intro i x d
    change _ = symmRotate n x + dirVec ((symmTurnFrame n (o i)).toGlobal (d + 0))
    simpa only [add_zero, symmTurnFrame_port] using symmRotate_dir n x ((o i).toGlobal d)

/-- The mirror reflection of the lattice as a node equivalence: `symmMirror` sends `(x.1, x.2)` to `(x.1 + x.2, -x.2)`, and the map is its own inverse, so the same formula serves as `invFun`. It sends a step by direction `d` to a step by `-d`, as shown by `symmMirror_dir`. -/
def symmMirror : Node ≃ Node where
  toFun x := (x.1 + x.2, -x.2)
  invFun x := (x.1 + x.2, -x.2)
  left_inv x := by apply Prod.ext <;> dsimp <;> omega
  right_inv x := by apply Prod.ext <;> dsimp <;> omega

/-- The mirror `symmMirror` reverses directions: for every `x : Node` and `d : ZMod 6`, `symmMirror (x + dirVec d) = symmMirror x + dirVec (-d)`. -/
theorem symmMirror_dir (x : Node) (d : ZMod 6) :
    symmMirror (x + dirVec d) = symmMirror x + dirVec (-d) := by
  have hd : ∀ d : ZMod 6, symmMirror (dirVec d) = dirVec (-d) := by decide
  rw [← hd d]
  apply Prod.ext
  · change x.1 + (dirVec d).1 + (x.2 + (dirVec d).2) =
      x.1 + x.2 + ((dirVec d).1 + (dirVec d).2)
    omega
  · change -(x.2 + (dirVec d).2) = -x.2 + -(dirVec d).2
    omega

/-- The local orientation mirrored by `symmMirror`: `symmMirrorFrame o` negates the rotation, `⟨-o.rot, !o.flip⟩`, and toggles the flip flag. Its global direction is the negation of `o`'s, as shown by `symmMirrorFrame_port`. -/
def symmMirrorFrame (o : LocalOrientation) : LocalOrientation :=
  ⟨-o.rot, !o.flip⟩

/-- Mirroring a local orientation negates its global directions: for every `o : LocalOrientation` and `d : ZMod 6`, `(symmMirrorFrame o).toGlobal d = -o.toGlobal d`. This is the `port` property used by `symmReflection`. -/
private theorem symmMirrorFrame_port (o : LocalOrientation) (d : ZMod 6) :
    (symmMirrorFrame o).toGlobal d = -o.toGlobal d := by
  rcases o with ⟨r, f⟩
  cases f <;> simp [symmMirrorFrame, LocalOrientation.toGlobal] <;> abel

/-- The symmetry change reflecting every frame by `symmMirrorFrame`: `symmReflection o : SymmChange o (fun i => symmMirrorFrame (o i))`. Its point equivalence is `symmMirror`, its particle equivalence is the identity, and its shift is `0` for every particle. Adjacency follows from `symmMirror_dir` and the `port` property from `symmMirrorFrame_port` together with `symmMirror_dir`. -/
def symmReflection (o : Fin 3 → LocalOrientation) :
    SymmChange o (fun i => symmMirrorFrame (o i)) where
  point := symmMirror
  particle := Equiv.refl _
  shift := fun _ => 0
  even_shift := fun _ => Or.inl rfl
  adj := symmAdj_of_dirs symmMirror (fun d => -d) (fun d => ⟨-d, neg_neg d⟩) symmMirror_dir
  port := by
    intro i x d
    change _ = symmMirror x + dirVec ((symmMirrorFrame (o i)).toGlobal (d + 0))
    simpa only [add_zero, symmMirrorFrame_port] using symmMirror_dir x ((o i).toGlobal d)

/-- The direction shift that reframes a local orientation `o` to rotation `r` while keeping its flip flag: `symmFrameShift o r` is `o.rot - r` when `o.flip` is `false`, and `-(o.rot - r)` when `o.flip` is `true`. It is chosen so that the reframed orientation `⟨r, o.flip⟩` sends direction `d + symmFrameShift o r` to the same global direction as `o` sends `d`, as shown by `symmFrameShift_port`. -/
def symmFrameShift (o : LocalOrientation) (r : ZMod 6) : ZMod 6 :=
  if o.flip then -(o.rot - r) else o.rot - r

/-- Reframing preserves global directions: for every `o : LocalOrientation` and `r d : ZMod 6`, the orientation `⟨r, o.flip⟩` sends direction `d + symmFrameShift o r` to the same global direction as `o` sends `d`. This is the `port` property used by `symmReframe`. -/
private theorem symmFrameShift_port (o : LocalOrientation) (r d : ZMod 6) :
    (⟨r, o.flip⟩ : LocalOrientation).toGlobal (d + symmFrameShift o r) = o.toGlobal d := by
  rcases o with ⟨rot, f⟩
  cases f <;> simp [symmFrameShift, LocalOrientation.toGlobal] <;> abel

/-- The symmetry change reframing each particle's orientation to rotation `r i`, keeping its flip flag: `symmReframe o r he : SymmChange o (fun i => ⟨r i, (o i).flip⟩)`. The hypothesis `he` requires every change `(o i).rot - r i` to be even (`symmEven`); the shift for particle `i` is `symmFrameShift (o i) (r i)`, which is even because it is that difference, negated when the flip flag is set. Point and particle equivalences are the identity, adjacency is reflexive, and the `port` property is `symmFrameShift_port`. -/
def symmReframe (o : Fin 3 → LocalOrientation) (r : Fin 3 → ZMod 6)
    (he : ∀ i, symmEven ((o i).rot - r i)) :
    SymmChange o (fun i => ⟨r i, (o i).flip⟩) where
  point := Equiv.refl _
  particle := Equiv.refl _
  shift := fun i => symmFrameShift (o i) (r i)
  even_shift := by
    intro i
    cases hf : (o i).flip with
    | false => simpa [symmFrameShift, hf] using he i
    | true => simpa [symmFrameShift, hf] using symmEven_neg _ (he i)
  adj := fun _ _ => Iff.rfl
  port := by
    intro i x d
    change x + dirVec ((o i).toGlobal d) =
      x + dirVec ((⟨r i, (o i).flip⟩ : LocalOrientation).toGlobal (d + symmFrameShift (o i) (r i)))
    rw [symmFrameShift_port]

/-- Adding `2` to one particle's frame rotation does not change the step relation: for `o : Fin 3 → LocalOrientation` and `i : Fin 3`, `AStep o` equals `AStep` for the frame assignment that adds `2` to `(o i).rot` (keeping `(o i).flip`) and leaves every other particle's orientation unchanged. This is the `symmReframe` case with `r j = (o j).rot + 2` for `j = i` and `r j = (o j).rot` otherwise, using that `(o j).rot - ((o j).rot + 2)` is even. -/
private theorem symmStep_add_two (o : Fin 3 → LocalOrientation) (i : Fin 3) :
    AStep o = AStep (fun j => ⟨if j = i then (o j).rot + 2 else (o j).rot, (o j).flip⟩) := by
  let r : Fin 3 → ZMod 6 := fun j => if j = i then (o j).rot + 2 else (o j).rot
  have he : ∀ j, symmEven ((o j).rot - r j) := by
    intro j
    by_cases hj : j = i
    · have ht : ∀ t : ZMod 6, symmEven (t - (t + 2)) := by
        unfold symmEven
        decide
      simpa only [r, if_pos hj] using ht (o j).rot
    · simp [r, hj, symmEven]
  funext a b
  apply propext
  have hh := symmStep_iff (symmReframe o r he) a b
  change AStep o a b ↔ AStep (fun j => ⟨r j, (o j).flip⟩)
    (symmState (Equiv.refl _) (Equiv.refl _) a) (symmState (Equiv.refl _) (Equiv.refl _) b) at hh
  simpa only [symmState_refl] using hh

/-- The particle equivalence exchanging particles `1` and `2` and fixing particle `0`: `symmSwap = Equiv.swap 1 2`. It is used by `symmExchange` to swap the orientations of particles `1` and `2`. -/
def symmSwap : Fin 3 ≃ Fin 3 := Equiv.swap 1 2

private theorem symmSwap_zero : symmSwap.symm 0 = 0 := by decide
private theorem symmSwap_one : symmSwap.symm 1 = 2 := by decide
private theorem symmSwap_two : symmSwap.symm 2 = 1 := by decide

def symmExchange (o : Fin 3 → LocalOrientation) :
    SymmChange o (fun i => o (symmSwap.symm i)) where
  point := Equiv.refl _
  particle := symmSwap
  shift := fun _ => 0
  even_shift := fun _ => Or.inl rfl
  adj := fun _ _ => Iff.rfl
  port := by
    intro i x d
    change x + dirVec ((o i).toGlobal d) =
      x + dirVec ((o (symmSwap.symm (symmSwap i))).toGlobal (d + 0))
    rw [Equiv.symm_apply_apply, add_zero]

def symmShortRot (r : ZMod 6) : ZMod 6 :=
  if r = 0 ∨ r = 2 ∨ r = 4 then 0 else 1

private theorem symmShortRot_cases : ∀ r, symmShortRot r = 0 ∨ symmShortRot r = 1 := by decide

private theorem symmShortRot_diff : ∀ r, symmEven (r - symmShortRot r) := by
  unfold symmEven
  decide

private theorem symmFrame_eq {a b : LocalOrientation} (hr : a.rot = b.rot)
    (hf : a.flip = b.flip) : a = b := by
  cases a
  cases b
  cases hr
  cases hf
  rfl

private theorem symmFrame_order (a b : LocalOrientation)
    (ha : a.rot = 0 ∨ a.rot = 1) (hb : b.rot = 0 ∨ b.rot = 1) :
    (a, b) ∈ frameCases ∨ (b, a) ∈ frameCases := by
  rcases a with ⟨ra, fa⟩
  rcases b with ⟨rb, fb⟩
  change ra = 0 ∨ ra = 1 at ha
  change rb = 0 ∨ rb = 1 at hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    cases fa <;> cases fb <;> simp [frameCases]

theorem graphOK_of_normal
    (hcase : ∀ (o : Fin 3 → LocalOrientation) (h0 : Fin 3 → Node), o 0 = ⟨0, false⟩ →
      (o 1, o 2) ∈ frameCases → h0 0 = 0 → Start h0 → Interacting h0 → GraphOK o h0)
    (o : Fin 3 → LocalOrientation) (h0 : Fin 3 → Node) (hs : Start h0)
    (hi : Interacting h0) : GraphOK o h0 := by
  have hordered (u : Fin 3 → LocalOrientation) (h : Fin 3 → Node)
      (hu0 : u 0 = ⟨0, false⟩) (hp : (u 1, u 2) ∈ frameCases) :
      Start h → Interacting h → GraphOK u h := by
    refine symmPull (symmTranslation u (-h 0)) h ?_
    refine hcase u _ hu0 hp ?_
    change h 0 + -h 0 = 0
    exact add_neg_cancel _
  have hshort (u : Fin 3 → LocalOrientation) (h : Fin 3 → Node)
      (hu0 : u 0 = ⟨0, false⟩) (hu1 : (u 1).rot = 0 ∨ (u 1).rot = 1)
      (hu2 : (u 2).rot = 0 ∨ (u 2).rot = 1) : Start h → Interacting h → GraphOK u h := by
    rcases symmFrame_order (u 1) (u 2) hu1 hu2 with hp | hp
    · exact hordered u h hu0 hp
    · refine symmPull (symmExchange u) h ?_
      refine hordered (fun i => u (symmSwap.symm i)) _ ?_ ?_
      · simpa only [symmSwap_zero] using hu0
      · simpa only [symmSwap_one, symmSwap_two] using hp
  have hbase (u : Fin 3 → LocalOrientation) (h : Fin 3 → Node)
      (hu0 : u 0 = ⟨0, false⟩) : Start h → Interacting h → GraphOK u h := by
    let r : Fin 3 → ZMod 6 := fun i => symmShortRot (u i).rot
    refine symmPull (symmReframe u r (fun i => symmShortRot_diff (u i).rot)) h ?_
    refine hshort (fun i => ⟨r i, (u i).flip⟩) _ ?_ ?_ ?_
    · change (⟨symmShortRot (u 0).rot, (u 0).flip⟩ : LocalOrientation) = ⟨0, false⟩
      simp [hu0, symmShortRot]
    · exact symmShortRot_cases (u 1).rot
    · exact symmShortRot_cases (u 2).rot
  have hrotated (u : Fin 3 → LocalOrientation) (h : Fin 3 → Node)
      (hu0 : (u 0).rot = 0) : Start h → Interacting h → GraphOK u h := by
    cases hf : (u 0).flip with
    | false => exact hbase u h (symmFrame_eq hu0 hf)
    | true =>
      refine symmPull (symmReflection u) h ?_
      have hu : u 0 = ⟨0, true⟩ := symmFrame_eq hu0 hf
      have hm : symmMirrorFrame (u 0) = ⟨0, false⟩ := by
        simp [hu, symmMirrorFrame]
      exact hbase (fun i => symmMirrorFrame (u i)) _ hm
  let n := (-(o 0).rot).val
  have hc : ∀ d : ZMod 6, (d.val : ZMod 6) = d := by decide
  have hn : (n : ZMod 6) = -(o 0).rot := hc (-(o 0).rot)
  refine symmPull (symmRotation n o) h0 ?_ hs hi
  refine hrotated (fun i => symmTurnFrame n (o i)) _ ?_
  change (o 0).rot + (n : ZMod 6) = 0
  rw [hn, add_neg_cancel]

end MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining.UniformAbs

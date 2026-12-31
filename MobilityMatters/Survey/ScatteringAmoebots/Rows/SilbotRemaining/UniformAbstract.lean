module

public import MobilityMatters.Survey.ScatteringAmoebots.Models.Silbot
public import MobilityMatters.Survey.ScatteringAmoebots.Rows.SilbotRemaining.UniformGeometry

@[expose] public section

/-!
# The uniform SILBOT candidate: the reservation abstraction (hub #3150 piece)

| Source | Lean | Status |
| --- | --- | --- |
| #3150 route, brief (b) | `program_look`, `abs_step` | PROVED |

`program_look`: with sensing `⟨false, false⟩` the candidate reads only whether a port holds a
head, and `Silbot.cell` reads a head (`contracted` or `expanded`) exactly at the occupied nodes,
so the candidate decides the same on the engine's view and on `aview`. `abs_step`: every engine
event either keeps the reservation abstraction of a good state or performs one abstract
`reserve` or `commit` step.
-/

namespace MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining.UniformAbs
open MobilityMatters.Assemble.Matter MobilityMatters.Matter

/-- The **reservation abstraction** of a state: the head of every particle and the node it
has reserved (the tail of an expanded particle, or the target of a pending expansion of a
contracted particle), if any. -/
structure AState (ι : Type) where
  head : ι → Node
  target : ι → Option Node

/-- The view of a particle with frame `o` at the heads `h`: a head on a port reads
`contracted`, every other port reads `empty`. -/
def aview {ι : Type} [Fintype ι] (o : LocalOrientation) (h : ι → Node) (i : ι) : Silbot.View :=
  ⟨fun d => if ∃ j, h j = h i + dirVec (o.toGlobal d) then .contracted else .empty,
    fun _ _ => .hidden, fun _ => false, fun _ _ => false⟩

/-- One abstract step: an unreserved particle **reserves** the node its decision at the
current heads points to, or a reserved particle **commits** (its head moves to its target). -/
inductive AStep {ι : Type} [Fintype ι] [DecidableEq ι] (o : ι → LocalOrientation) :
    AState ι → AState ι → Prop
  | reserve (a : AState ι) (i : ι) (d : ZMod 6) (hfree : a.target i = none)
      (hdec : SilbotUniformGeometry.program (aview (o i) a.head i) = .expand d) :
      AStep o a ⟨a.head, Function.update a.target i (some (a.head i + dirVec ((o i).toGlobal d)))⟩
  | commit (a : AState ι) (i : ι) (x : Node) (hx : a.target i = some x) :
      AStep o a ⟨Function.update a.head i x, Function.update a.target i none⟩

/-- The abstraction of an engine state. -/
def absOf {ι : Type} (s : Silbot.State ι) : AState ι :=
  ⟨fun i => (s.shape i).head, fun i =>
    match (s.shape i).tail, s.pending i with
    | some w, _ => some w
    | none, some (.toward w) => some w
    | none, _ => none⟩

/-- A **good** abstract state: distinct heads; every target is adjacent to its particle's
head, is no head, and is reserved by no other particle. -/
def Good {ι : Type} (a : AState ι) : Prop :=
  (∀ i j, i ≠ j → a.head i ≠ a.head j) ∧
  ∀ i x, a.target i = some x → lattice.Adj (a.head i) x ∧ (∀ j, a.head j ≠ x) ∧
    ∀ j, j ≠ i → a.target j ≠ some x

/-- A **settled** abstract state: no reservation and pairwise non-adjacent heads. -/
def Settled {ι : Type} (a : AState ι) : Prop :=
  (∀ i, a.target i = none) ∧ ∀ i j, ¬ lattice.Adj (a.head i) (a.head j)

/-- The candidate depends only on which ports read a head. -/
theorem program_congr {v w : Silbot.View}
    (h : ∀ d, SilbotUniformGeometry.isHead (v.near d) = SilbotUniformGeometry.isHead (w.near d)) :
    SilbotUniformGeometry.program v = SilbotUniformGeometry.program w := by
  have hf : (fun d : ℕ => SilbotUniformGeometry.isHead (v.near (d : ZMod 6))) =
      (fun d : ℕ => SilbotUniformGeometry.isHead (w.near (d : ZMod 6))) :=
    funext fun d => h _
  unfold SilbotUniformGeometry.program
  rw [hf]

/-- Plain sensing reads a head exactly at an occupied node. -/
theorem isHead_cell {ι : Type} (c : ι → Silbot.Shape) (x : Node) :
    SilbotUniformGeometry.isHead (Silbot.cell ⟨false, false⟩ c x) = true ↔
      Silbot.occupiedAt c x := by
  unfold Silbot.cell
  by_cases h1 : ∃ i, (c i).head = x ∧ (c i).contracted
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    obtain ⟨i, hi, -⟩ := h1
    exact ⟨fun _ => ⟨i, hi⟩, fun _ => rfl⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    by_cases h2 : Silbot.occupiedAt c x
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
      exact ⟨fun _ => h2, fun _ => rfl⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      exact ⟨fun h => by simp [SilbotUniformGeometry.isHead] at h, fun h => absurd h h2⟩

/-- `aview` reads a head exactly at a head. -/
theorem isHead_aview {ι : Type} [Fintype ι] (o : LocalOrientation) (h : ι → Node) (i : ι)
    (d : ZMod 6) :
    SilbotUniformGeometry.isHead ((aview o h i).near d) = true ↔
      ∃ j, h j = h i + dirVec (o.toGlobal d) := by
  show SilbotUniformGeometry.isHead
      (if ∃ j, h j = h i + dirVec (o.toGlobal d) then .contracted else .empty) = true ↔ _
  by_cases hx : ∃ j, h j = h i + dirVec (o.toGlobal d)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hx)]
    exact ⟨fun _ => hx, fun _ => rfl⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hx)]
    exact ⟨fun h => by simp [SilbotUniformGeometry.isHead] at h, fun h => absurd h hx⟩

/-- With plain sensing `⟨false, false⟩`, the candidate decides the same on the engine view `Silbot.look` of particle `i` with frame `o` as on the abstract view `aview` built from the heads of `c`. -/
theorem program_look {ι : Type} [Fintype ι] (c : ι → Silbot.Shape) (i : ι)
    (o : LocalOrientation) :
    SilbotUniformGeometry.program (Silbot.look ⟨false, false⟩ c i o) =
      SilbotUniformGeometry.program (aview o (fun j => (c j).head) i) := by
  apply program_congr
  intro d
  rw [Bool.eq_iff_iff, isHead_aview]
  exact isHead_cell c _

/-- Equality of abstract states, field by field. -/
theorem astate_eq {ι : Type} {a b : AState ι} (h1 : a.head = b.head)
    (h2 : a.target = b.target) : a = b := by
  cases a; cases b; cases h1; cases h2; rfl

/-- An abstract step into an equal state. -/
theorem astep_of_eq {ι : Type} [Fintype ι] [DecidableEq ι] {o : ι → LocalOrientation}
    {a b c : AState ι} (h : b = c) (hs : AStep o a c) : AStep o a b := h ▸ hs

/-- If the abstraction of `s` is `Good`, then any engine event `e` either leaves `absOf s` unchanged or turns it into the result of one abstract `AStep` (a `reserve` or a `commit`) under the frames `o`. -/
theorem abs_step {ι : Type} [Fintype ι] [DecidableEq ι] (s : Silbot.State ι)
    (o : ι → LocalOrientation) (e : Silbot.Event ι) (hg : Good (absOf s)) :
    absOf (s.step SilbotUniformGeometry.program ⟨false, false⟩ o e) = absOf s ∨
      AStep o (absOf s) (absOf (s.step SilbotUniformGeometry.program ⟨false, false⟩ o e)) := by
  obtain ⟨hdist, htgt⟩ := hg
  cases e with
  | idle => exact Or.inl rfl
  | look i =>
    by_cases hp : s.pending i = none
    · have hs : s.step SilbotUniformGeometry.program ⟨false, false⟩ o (.look i) =
          {s with pending := Function.update s.pending i (some (Silbot.resolve (s.shape i) (o i)
            (SilbotUniformGeometry.program (Silbot.look ⟨false, false⟩ s.shape i (o i)))))} := by
        simp [Silbot.State.step, hp]
      rw [hs]
      cases ht : (s.shape i).tail with
      | some w =>
        left
        refine astate_eq rfl ?_
        funext j
        rcases eq_or_ne j i with rfl | hj
        · simp [absOf, ht]
        · simp [absOf, hj]
      | none =>
        cases hact : SilbotUniformGeometry.program (Silbot.look ⟨false, false⟩ s.shape i (o i)) with
        | stay =>
          left
          refine astate_eq rfl ?_
          funext j
          rcases eq_or_ne j i with rfl | hj
          · simp [absOf, ht, hp, Silbot.resolve]
          · simp [absOf, hj]
        | expand d =>
          right
          have hdec : SilbotUniformGeometry.program (aview (o i) (absOf s).head i) = .expand d :=
            (program_look s.shape i (o i)).symm.trans hact
          have hfree : (absOf s).target i = none := by simp [absOf, ht, hp]
          refine astep_of_eq ?_ (AStep.reserve _ i d hfree hdec)
          refine astate_eq rfl ?_
          funext j
          rcases eq_or_ne j i with rfl | hj
          · simp [absOf, ht, Silbot.resolve, Amp.neighbour]
          · simp [absOf, hj]
    · left
      have hs : s.step SilbotUniformGeometry.program ⟨false, false⟩ o (.look i) = s := by
        simp [Silbot.State.step, hp]
      rw [hs]
  | move i =>
    cases hp : s.pending i with
    | none =>
      left
      have hs : s.step SilbotUniformGeometry.program ⟨false, false⟩ o (.move i) = s := by
        simp [Silbot.State.step, hp]
      rw [hs]
    | some a =>
      have hs : s.step SilbotUniformGeometry.program ⟨false, false⟩ o (.move i) =
          ⟨Function.update s.shape i (Silbot.moveShape s.shape i a),
            Function.update s.pending i none⟩ := by
        simp [Silbot.State.step, hp]
      rw [hs]
      cases ht : (s.shape i).tail with
      | some w =>
        have hx : (absOf s).target i = some w := by simp [absOf, ht]
        have hno : ¬ Silbot.occupiedAt s.shape w := by
          rintro ⟨j, hj⟩
          exact (htgt i w hx).2.1 j hj
        have hm := Silbot.contract_forced s.shape i w a ht hno
        right
        refine astep_of_eq ?_ (AStep.commit _ i w hx)
        apply astate_eq
        · funext j
          rcases eq_or_ne j i with rfl | hj
          · simp [absOf, hm]
          · simp [absOf, hj]
        · funext j
          rcases eq_or_ne j i with rfl | hj
          · simp [absOf, hm]
          · simp [absOf, hj]
      | none =>
        cases a with
        | stay =>
          have hm : Silbot.moveShape s.shape i .stay = s.shape i := by
            simp [Silbot.moveShape, ht]
          left
          apply astate_eq
          · funext j
            rcases eq_or_ne j i with rfl | hj
            · simp [absOf, hm]
            · simp [absOf, hj]
          · funext j
            rcases eq_or_ne j i with rfl | hj
            · simp [absOf, hm, ht, hp]
            · simp [absOf, hj]
        | toward w =>
          have hx : (absOf s).target i = some w := by simp [absOf, ht, hp]
          obtain ⟨hadj, hnoh, -⟩ := htgt i w hx
          have hfree : ¬ Silbot.edgeOccupied s.shape (s.shape i).head w := by
            rintro ⟨k, hk | hk⟩
            · by_cases hki : k = i
              · subst hki
                simp [ht] at hk
              · exact hdist k i hki hk.1
            · exact hnoh k hk.1
          have hm := Silbot.expand_on_free_edge s.shape i w ht hadj hfree
          left
          apply astate_eq
          · funext j
            rcases eq_or_ne j i with rfl | hj
            · simp [absOf, hm]
            · simp [absOf, hj]
          · funext j
            rcases eq_or_ne j i with rfl | hj
            · simp [absOf, hm, ht, hp]
            · simp [absOf, hj]

end MobilityMatters.Survey.ScatteringAmoebots.RowsSilbotRemaining.UniformAbs

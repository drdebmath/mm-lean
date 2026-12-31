module

public import MobilityMatters.Papers.Ooshita2022Ring

@[expose] public section

/-!
# The line carried to the ring (lemmas for `Datta2013Block`)

A configuration on the line `ℤ` placed on the ring of `n` nodes (`castU`); a round on the ring
is the round on the line carried to the ring, as long as no two robots are more than `n - 2`
apart on the line (`stepS_castU`).

These lemmas are copied (verbatim up to the namespace) from
`Survey/ExplorationLuminous/RingStopOneColour.lean` and
`Theorems/RingCrashTerminating.lean` (`cast_eq_iff`), so that the proof of the row
`obligation_Datta2013Local_ring_oblivious_fsync_stop_0` with the source's block start
(`Datta2013Block.lean`) does not import another row's proof file (rule "small closures",
13 Nov 2026).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Datta2013BlockCast

open MobilityMatters.Papers.Ooshita2022Ring

universe u

theorem ifT {α : Sort*} {p : Prop} [Decidable p] {x y : α} (h : p) :
    (if p then x else y) = x := by simp [h]
theorem ifF {α : Sort*} {p : Prop} [Decidable p] {x y : α} (h : ¬ p) :
    (if p then x else y) = y := by simp [h]

lemma cast_eq_iff {n : ℕ} {a b : ℤ} (h : (a - b).natAbs < n) : ((a : ZMod n) = b) ↔ a = b := by
  constructor
  · intro e
    have h0 : ((a - b : ℤ) : ZMod n) = 0 := by push_cast; rw [e, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have := Int.eq_zero_of_abs_lt_dvd h0 (by rw [Int.abs_eq_natAbs]; exact_mod_cast h)
    omega
  · rintro rfl; rfl

section Cast

variable {Col : Type u} {A : Algo Col} {k n : ℕ}

/-- A configuration on the line, placed on the ring of `n` nodes from the node `u`. -/
def castU (n : ℕ) (u : ZMod n) (c : Config ℤ Col k) : Config (ZMod n) Col k :=
  fun i => (u + ((c i).1 : ZMod n), (c i).2)

/-- No two robots are more than `S` apart on the line. -/
def SpanLe (S : ℕ) (c : Config ℤ Col k) : Prop := ∀ i j, ((c i).1 - (c j).1).natAbs ≤ S

lemma occ_castU {S : ℕ} (hS : S + 2 ≤ n) {c : Config ℤ Col k} (hc : SpanLe S c) (u : ZMod n)
    {i : Fin k} {y : ℤ} (hy : (y - (c i).1).natAbs ≤ 1) :
    occ (castU n u c) (u + (y : ZMod n)) = occ c y := by
  unfold occ
  apply Finset.sum_congr rfl
  intro j _
  have hj : ((c j).1 - y).natAbs < n := by have := hc j i; omega
  have : u + ((c j).1 : ZMod n) = u + (y : ZMod n) ↔ (c j).1 = y := by
    rw [add_right_inj]; exact cast_eq_iff hj
  simp only [castU, this]

lemma leftNode_castU (u : ZMod n) (x : ℤ) (o : Orient) :
    leftNode (u + (x : ZMod n)) o = u + ((leftNode x o : ℤ) : ZMod n) := by
  cases o <;> simp only [leftNode] <;> push_cast <;> ring

lemma rightNode_castU (u : ZMod n) (x : ℤ) (o : Orient) :
    rightNode (u + (x : ZMod n)) o = u + ((rightNode x o : ℤ) : ZMod n) := by
  cases o <;> simp only [rightNode] <;> push_cast <;> ring

lemma target_castU (u : ZMod n) (x : ℤ) (o : Orient) (s : ℤ) (mv : Move) :
    target (u + (x : ZMod n)) o s mv = u + ((target x o s mv : ℤ) : ZMod n) := by
  cases mv
  · rfl
  · exact leftNode_castU u x o
  · exact rightNode_castU u x o
  · simp only [target]; split_ifs <;> push_cast <;> ring

lemma view_castU {S : ℕ} (hS : S + 2 ≤ n) {c : Config ℤ Col k} (hc : SpanLe S c) (u : ZMod n)
    (i : Fin k) (o : Orient) : view (castU n u c) i o = view c i o := by
  have hl : occ (castU n u c) (leftNode ((castU n u c i).1) o) = occ c (leftNode (c i).1 o) := by
    rw [show (castU n u c i).1 = u + ((c i).1 : ZMod n) from rfl, leftNode_castU]
    exact occ_castU hS hc u (i := i) (by cases o <;> simp [leftNode])
  have hr : occ (castU n u c) (rightNode ((castU n u c i).1) o) =
      occ c (rightNode (c i).1 o) := by
    rw [show (castU n u c i).1 = u + ((c i).1 : ZMod n) from rfl, rightNode_castU]
    exact occ_castU hS hc u (i := i) (by cases o <;> simp [rightNode])
  have hm : occ (castU n u c) ((castU n u c i).1) = occ c (c i).1 :=
    occ_castU hS hc u (i := i) (by simp)
  simp only [view, hl, hr, hm]
  rfl

lemma act_castU {S : ℕ} (hS : S + 2 ≤ n) {c : Config ℤ Col k} (hc : SpanLe S c) (u : ZMod n)
    (i : Fin k) : act A (castU n u c) i = act A c i := by
  unfold act; rw [view_castU hS hc, view_castU hS hc]

lemma noEnabled_castU {S : ℕ} (hS : S + 2 ≤ n) {c : Config ℤ Col k} (hc : SpanLe S c)
    (u : ZMod n) : NoEnabled A (castU n u c) ↔ NoEnabled A c := by
  unfold NoEnabled; simp only [act_castU hS hc]

/-- **Locality**: a round on the ring is the round on the line, carried to the ring. -/
lemma stepS_castU {S : ℕ} (hS : S + 2 ≤ n) {c : Config ℤ Col k} (hc : SpanLe S c) (u : ZMod n)
    (a : Fin k → Bool) (s : Fin k → ℤ) :
    stepS A (castU n u c) a s = castU n u (stepS A c a s) := by
  funext i
  simp only [stepS, castU]
  split_ifs
  · unfold newPos
    rw [act_castU hS hc]
    rcases act A c i with _ | ⟨⟨col, mv⟩, o⟩
    · rfl
    · simp only [castU]; rw [target_castU]
  · rfl

lemma stepS_noEnabled {G : Type} [CommRing G] [DecidableEq G] {c : Config G Col k}
    (h : NoEnabled A c) (a : Fin k → Bool) (s : Fin k → ℤ) : stepS A c a s = c := by
  funext i; simp only [stepS]; split_ifs
  · exact newPos_none (h i) _
  · rfl

end Cast

end MobilityMatters.Survey.ExplorationLuminous.Datta2013BlockCast

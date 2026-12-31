module

public import MobilityMatters.Survey.ExplorationLuminous.GeneratedRing

@[expose] public section

/-!
# Three robots with one colour cannot explore every ring and terminate (FSYNC, `φ = 1`)

The lower half of the survey's colour optimality of the variant "Rings, FSYNC, terminating,
`φ = 1`" ("two, for three robots"), over the generated model `model_ring_fsync_stop` (the
paper's model of [Ooshita2022Ring] on every ring `C_n`, `n ≥ 3`; `Assemble/LuminousRing.lean`):
**no algorithm with three robots and at most one colour explores every ring and terminates**,
whatever the start it designates on each ring (towers allowed).

Neither [Ooshita2022Ring] nor the library proved this.  The survey cites [Datta2013Local]
(Theorem 3.2: three or four oblivious robots, `n > 7`), but that theorem is for protocols that
must work from *every towerless* start, and its proof rests on Theorem 2.1 of the same paper,
whose proof has a gap (`Papers/Datta2013Local.lean`).  The argument below is new and covers a
designated start, which may depend on `n` and may contain towers.

## The argument

With one colour a robot sees only how many robots stand on its node and on its two neighbours.
The scheduler of every execution below activates all robots (FSYNC) and sends every robot whose
rule says `← ∨ →` in the same direction, `+1` in even rounds and `-1` in odd rounds
(`alt`, `arun`).  On the line `ℤ`:

* **A far robot pins everything** (`far_line`).  If some robot is at distance at least four
  from the two others, no robot ever moves more than two nodes away from where it is: a lone
  robot, a tower of two and a pair on neighbouring nodes have symmetric views (a lone robot and
  a tower) or mirror views (the two robots of a pair, `WellDefined`), so they stay, swap, move
  together back and forth, or (a pair) split once into two lone robots, which then move
  together back and forth.
* **A near pattern** (`near_fail`, the argument of Theorem 8 of [Ooshita2022Ring]).  Follow the
  line run while its span is at most `20` and some robot is enabled.  If this lasts for ever,
  the ring execution never terminates.  If it stops at time `T` because no robot is enabled,
  the robots have visited at most the nodes within `B + T` of the origin.  If it stops because
  the span exceeds `20`, an extreme robot is at distance at least eleven from the two others,
  and the far robot pins everything from then on.

A ring configuration is either near (every robot within ten of robot `0`: one of finitely many
patterns, up to the position of robot `0`) or has a robot at ring distance at least six from
the two others, which is cut open into a line configuration with a far robot.  On a ring of
`n` nodes, with `n` larger than every bound of the finitely many near patterns, some FSYNC
execution from the start is not a terminating exploration (`three_one_colour_not_terminate`).

The ring execution is the line run carried to the ring (`castU`), as long as no two robots are
`n - 1` apart on the line (`SpanLe`, `stepS_castU`).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.RingStopOneColour

open MobilityMatters.Papers.Ooshita2022Ring
open MobilityMatters.Theorems.RingCrashTerminating (cast_eq_iff)
open MobilityMatters.Formalization
open MobilityMatters.Assemble.LuminousRing
open MobilityMatters.Survey.ExplorationLuminous.Models
open MobilityMatters.Survey.ExplorationLuminous.GeneratedRing

universe u

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

theorem ifT {α : Sort*} {p : Prop} [Decidable p] {x y : α} (h : p) :
    (if p then x else y) = x := by simp [h]
theorem ifF {α : Sort*} {p : Prop} [Decidable p] {x y : α} (h : ¬ p) :
    (if p then x else y) = y := by simp [h]

/-! ## The line, carried to the ring -/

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

/-- If every visited node of the ring is `u + z` with `z` in a set of fewer than `n`
integers, some node is never visited. -/
lemma exists_unvisitedZ (u : ZMod n) (Z : Finset ℤ) (hZ : Z.card < n) (q : ℕ → Fin k → ℤ)
    (h : ∀ t i, q t i ∈ Z) : ∃ x : ZMod n, ∀ t i, u + (q t i : ZMod n) ≠ x := by
  have : NeZero n := ⟨by omega⟩
  let S : Finset (ZMod n) := Z.image fun z : ℤ => u + (z : ZMod n)
  have hS : S.card < n := lt_of_le_of_lt Finset.card_image_le hZ
  obtain ⟨x, hx⟩ : ∃ x, x ∉ S := by
    by_contra hc
    push Not at hc
    have := Finset.card_le_card (fun x _ => hc x : (Finset.univ : Finset (ZMod n)) ⊆ S)
    rw [Finset.card_univ, ZMod.card] at this
    omega
  exact ⟨x, fun t i he => hx (he ▸ Finset.mem_image_of_mem _ (h t i))⟩

end Cast

/-! ## The alternating scheduler -/

section Run

variable {Col : Type u} {A : Algo Col} {k : ℕ}

/-- The direction of round `t`: `σ` in even rounds, `-σ` in odd rounds. -/
def alt (σ : ℤ) (t : ℕ) : ℤ := if t % 2 = 0 then σ else -σ

lemma alt_range {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (t : ℕ) : alt σ t = 1 ∨ alt σ t = -1 := by
  unfold alt; split_ifs <;> rcases hσ with rfl | rfl <;> simp

lemma alt_sign {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) (t : ℕ) : alt σ t = 1 ∨ alt σ t = -1 :=
  alt_range hσ t

lemma alt_add (σ : ℤ) (T t : ℕ) : alt σ (T + t) = alt (alt σ T) t := by
  unfold alt
  rcases Nat.mod_two_eq_zero_or_one T with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one t with h2 | h2 <;>
    simp [h1, h2, Nat.add_mod]

/-- The FSYNC run on the line in which every robot is sent to `alt σ t` in round `t`. -/
def arun (A : Algo Col) (σ : ℤ) (c : Config ℤ Col k) : ℕ → Config ℤ Col k
  | 0 => c
  | t + 1 => stepS A (arun A σ c t) (fun _ => true) (fun _ => alt σ t)

lemma arun_succ (σ : ℤ) (c : Config ℤ Col k) (t : ℕ) :
    arun A σ c (t + 1) = stepS A (arun A σ c t) (fun _ => true) (fun _ => alt σ t) := rfl

lemma arun_add (σ : ℤ) (c : Config ℤ Col k) (T t : ℕ) :
    arun A σ c (T + t) = arun A (alt σ T) (arun A σ c T) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [← add_assoc, arun_succ, ih, arun_succ, alt_add]

/-- A run that goes back and forth between two configurations. -/
lemma arun_two_cycle {σ : ℤ} {c c' : Config ℤ Col k}
    (h1 : stepS A c (fun _ => true) (fun _ => σ) = c')
    (h2 : stepS A c' (fun _ => true) (fun _ => -σ) = c) :
    ∀ t, arun A σ c t = if t % 2 = 0 then c else c' := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [arun_succ, ih]
    unfold alt
    rcases Nat.mod_two_eq_zero_or_one t with h | h
    · have : (t + 1) % 2 = 1 := by omega
      simp only [h, this, ite_true, h1]; simp
    · have : (t + 1) % 2 = 0 := by omega
      simp only [h, this, ite_true]; simp [h2]

lemma stepS_noEnabled {G : Type} [CommRing G] [DecidableEq G] {c : Config G Col k}
    (h : NoEnabled A c) (a : Fin k → Bool) (s : Fin k → ℤ) : stepS A c a s = c := by
  funext i; simp only [stepS]; split_ifs
  · exact newPos_none (h i) _
  · rfl

lemma arun_noEnabled {σ : ℤ} {c : Config ℤ Col k} (h : NoEnabled A c) :
    ∀ t, arun A σ c t = c := by
  intro t; induction t with
  | zero => rfl
  | succ t ih => rw [arun_succ, ih, stepS_noEnabled h]

/-- In one round, a robot moves by at most one node. -/
lemma arun_step_le (σ : ℤ) (c : Config ℤ Col k) (t : ℕ) (i : Fin k) :
    ((arun A σ c (t + 1) i).1 - (arun A σ c t i).1).natAbs ≤ 1 := by
  rw [arun_succ]
  simp only [stepS, ite_true]
  rcases newPos_mem (A := A) (arun A σ c t) i (s := alt σ t) with h | h | h <;> rw [h] <;> omega

lemma arun_le (σ : ℤ) (c : Config ℤ Col k) (t : ℕ) (i : Fin k) :
    ((arun A σ c t i).1 - (c i).1).natAbs ≤ t := by
  induction t with
  | zero => simp [arun]
  | succ t ih => have := arun_step_le (A := A) σ c t i; omega

/-- **The ring execution** that follows the line run, while no two robots are `n - 1` apart. -/
def ringExec {n : ℕ} (A : Algo Col) (hk : 0 < k) (u : ZMod n) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (c : Config ℤ Col k) {S : ℕ} (hS : S + 2 ≤ n) (hspan : ∀ t, SpanLe S (arun A σ c t)) :
    Execution A (castU n u c) where
  conf t := castU n u (arun A σ c t)
  active _ _ := true
  dir t _ := alt σ t
  start := rfl
  step t := (stepS_castU hS (hspan t) u _ _).symm
  dir_range t _ := alt_range hσ t
  nonempty _ := ⟨⟨0, hk⟩, rfl⟩
  fair _ t := ⟨t, le_rfl, rfl⟩

lemma ringExec_fsync {n : ℕ} (hk : 0 < k) (u : ZMod n) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (c : Config ℤ Col k) {S : ℕ} (hS : S + 2 ≤ n) (hspan : ∀ t, SpanLe S (arun A σ c t)) :
    (ringExec A hk u hσ c hS hspan).IsFSYNC := fun _ _ => rfl

/-! ### Renaming the robots -/

lemma occ_perm {G : Type} [CommRing G] [DecidableEq G] (c : Config G Col k)
    (π : Equiv.Perm (Fin k)) (x : G) : occ (fun i => c (π i)) x = occ c x := by
  unfold occ
  exact Equiv.sum_comp π (fun j => if (c j).1 = x then ({(c j).2} : Multiset Col) else 0)

lemma stepS_perm {G : Type} [CommRing G] [DecidableEq G] (c : Config G Col k)
    (π : Equiv.Perm (Fin k)) (s : ℤ) :
    stepS A (fun i => c (π i)) (fun _ => true) (fun _ => s) =
      fun i => stepS A c (fun _ => true) (fun _ => s) (π i) := by
  funext i
  simp only [stepS, ite_true]
  have hv : ∀ o, view (fun i => c (π i)) i o = view c (π i) o := by
    intro o; simp only [view, occ_perm]
  unfold newPos act
  rw [hv, hv]

lemma arun_perm (σ : ℤ) (c : Config ℤ Col k) (π : Equiv.Perm (Fin k)) (t : ℕ) :
    arun A σ (fun i => c (π i)) t = fun i => arun A σ c t (π i) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [arun_succ, ih, stepS_perm, arun_succ]

end Run

/-! ## One colour: a far robot pins everything -/

section Far

variable {A : Algo (Fin 1)}

/-- Three robots on the line with one colour, at `a`, `b` and `d`. -/
def mk3 (a b d : ℤ) : Config ℤ (Fin 1) 3 := ![(a, 0), (b, 0), (d, 0)]

lemma mk3_0 (a b d : ℤ) : mk3 a b d 0 = (a, 0) := rfl
lemma mk3_1 (a b d : ℤ) : mk3 a b d 1 = (b, 0) := rfl
lemma mk3_2 (a b d : ℤ) : mk3 a b d 2 = (d, 0) := rfl

lemma eq_mk3 (c : Config ℤ (Fin 1) 3) : c = mk3 (c 0).1 (c 1).1 (c 2).1 := by
  funext i
  fin_cases i <;> exact Prod.ext rfl (Subsingleton.elim _ _)

lemma occ_mk3 (a b d y : ℤ) : occ (mk3 a b d) y =
    (if a = y then {0} else 0) + (if b = y then {0} else 0) + (if d = y then {0} else 0) := by
  unfold occ; rw [Fin.sum_univ_three]; rfl

/-- The rule a robot follows, from its forward view. -/
def actV (A : Algo (Fin 1)) (v : View (Fin 1)) : Option ((Fin 1 × Move) × Orient) :=
  match A v with
  | some a => some (a, .fwd)
  | none => (A v.rev).map fun a => (a, .bwd)

lemma act_eq_actV {G : Type} [CommRing G] [DecidableEq G] {k : ℕ} (c : Config G (Fin 1) k)
    (i : Fin k) : act A c i = actV A (view c i .fwd) := by
  unfold act actV
  rw [view_bwd]
  cases A (view c i Orient.fwd) <;> rfl

/-- The displacement of a robot with forward view `v`, sent to `s`. -/
def dd (A : Algo (Fin 1)) (v : View (Fin 1)) (s : ℤ) : ℤ :=
  match actV A v with
  | none => 0
  | some ((_, mv), o) => target (0 : ℤ) o s mv

lemma target_line (x : ℤ) (o : Orient) (s : ℤ) (mv : Move) :
    target x o s mv = x + target 0 o s mv := by
  cases mv <;> cases o <;> simp only [target, leftNode, rightNode] <;> (try split_ifs) <;> ring

lemma newPos_line {k : ℕ} (c : Config ℤ (Fin 1) k) (i : Fin k) (s : ℤ) :
    newPos A c i s = ((c i).1 + dd A (view c i .fwd) s, 0) := by
  refine Prod.ext ?_ (Subsingleton.elim _ _)
  unfold newPos dd
  rw [act_eq_actV]
  rcases actV A (view c i .fwd) with _ | ⟨⟨col, mv⟩, o⟩
  · simp
  · exact target_line _ _ _ _

lemma step_mk3 (a b d s : ℤ) :
    stepS A (mk3 a b d) (fun _ => true) (fun _ => s) =
      mk3 (a + dd A (view (mk3 a b d) 0 .fwd) s) (b + dd A (view (mk3 a b d) 1 .fwd) s)
        (d + dd A (view (mk3 a b d) 2 .fwd) s) := by
  funext i
  simp only [stepS, ite_true, newPos_line]
  fin_cases i <;> rfl

/-- The view of a lone robot. -/
def V0 : View (Fin 1) := ⟨0, {0}, 0, 0⟩
/-- The view of a robot of a tower of two. -/
def VT : View (Fin 1) := ⟨0, {0} + {0}, 0, 0⟩
/-- The forward view of the robot of a pair whose partner is on its right. -/
def V1 : View (Fin 1) := ⟨0, {0}, {0}, 0⟩

/-- A robot with a symmetric view stays, or moves where it is sent. -/
lemma dd_symm (hA : WellDefined A) {v : View (Fin 1)} (hv : v.left = v.right) :
    ∃ e : ℤ, (e = 0 ∨ e = 1) ∧ ∀ s, (s = 1 ∨ s = -1) → dd A v s = e * s := by
  have hrev : v.rev = v := by
    cases v with
    | mk l o r c => simp only at hv; subst hv; rfl
  unfold dd actV
  cases h : A v with
  | none =>
    refine ⟨0, Or.inl rfl, fun s _ => ?_⟩
    simp [hrev, h]
  | some a =>
    obtain ⟨col, mv⟩ := a
    rcases hA.respectsSymmetry v hv col mv h with rfl | rfl
    · exact ⟨0, Or.inl rfl, fun s _ => by simp [target]⟩
    · refine ⟨1, Or.inr rfl, fun s hs => ?_⟩
      rcases hs with rfl | rfl <;> simp [target]

/-- The two robots of a pair stay, split, swap, or move together. -/
lemma dd_pair (hA : WellDefined A) :
    (∀ s, dd A V1 s = 0 ∧ dd A V1.rev s = 0) ∨ (∀ s, dd A V1 s = -1 ∧ dd A V1.rev s = 1) ∨
      (∀ s, dd A V1 s = 1 ∧ dd A V1.rev s = -1) ∨
      (∀ s, (s = 1 ∨ s = -1) → dd A V1 s = s ∧ dd A V1.rev s = s) := by
  have hw := hA V1
  have hw' : A V1.rev.rev = (A V1.rev).map mirrorAct := hA V1.rev
  rw [View.rev_rev] at hw'
  unfold dd actV
  cases h : A V1 with
  | none =>
    rw [h] at hw
    left; intro s; simp [hw, h]
  | some a =>
    obtain ⟨col, mv⟩ := a
    rw [h] at hw
    simp only [Option.map_some, mirrorAct] at hw
    cases mv
    · left; intro s; simp [hw, target, Move.mirror]
    · right; left; intro s; simp [hw, target, Move.mirror, leftNode, rightNode]
    · right; right; left; intro s; simp [hw, target, Move.mirror, leftNode, rightNode]
    · right; right; right; intro s hs
      rcases hs with rfl | rfl <;> simp [hw, target, Move.mirror]

/-! ### The three cases -/

/-- **Three lone robots** move together, back and forth. -/
lemma iso_run (hA : WellDefined A) {a b d : ℤ} (hab : 2 ≤ (b - a).natAbs)
    (had : 2 ≤ (d - a).natAbs) (hbd : 2 ≤ (d - b).natAbs) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    ∀ t i, ((arun A σ (mk3 a b d) t i).1 - (mk3 a b d i).1).natAbs ≤ 1 := by
  obtain ⟨e, he, hdd⟩ := dd_symm hA (v := V0) rfl
  have hv : ∀ x y z : ℤ, 2 ≤ (y - x).natAbs → 2 ≤ (z - x).natAbs → 2 ≤ (z - y).natAbs →
      ∀ i, view (mk3 x y z) i .fwd = V0 := by
    intro x y z h1 h2 h3 i
    fin_cases i <;>
      simp (disch := omega) only [view, mk3_0, mk3_1, mk3_2, occ_mk3, leftNode, rightNode,
        ifT, ifF, add_zero, zero_add, ite_true, ite_false, V0, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk]
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
  have h1 : stepS A (mk3 a b d) (fun _ => true) (fun _ => σ) =
      mk3 (a + e * σ) (b + e * σ) (d + e * σ) := by
    rw [step_mk3, hv a b d hab had hbd 0, hv a b d hab had hbd 1, hv a b d hab had hbd 2,
      hdd σ hσ]
  have h2 : stepS A (mk3 (a + e * σ) (b + e * σ) (d + e * σ)) (fun _ => true) (fun _ => -σ) =
      mk3 a b d := by
    have h1' : 2 ≤ ((b + e * σ) - (a + e * σ)).natAbs := by rwa [add_sub_add_right_eq_sub]
    have h2' : 2 ≤ ((d + e * σ) - (a + e * σ)).natAbs := by rwa [add_sub_add_right_eq_sub]
    have h3' : 2 ≤ ((d + e * σ) - (b + e * σ)).natAbs := by rwa [add_sub_add_right_eq_sub]
    rw [step_mk3, hv _ _ _ h1' h2' h3' 0, hv _ _ _ h1' h2' h3' 1, hv _ _ _ h1' h2' h3' 2,
      hdd (-σ) hσ']
    congr 1 <;> ring
  intro t i
  rw [arun_two_cycle h1 h2 t]
  have hb : (e * σ).natAbs ≤ 1 := by
    rcases he with rfl | rfl <;> rcases hσ with rfl | rfl <;> simp
  split_ifs
  · simp
  · fin_cases i <;> simp only [mk3_0, mk3_1, mk3_2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      omega

/-- **A tower of two and a far robot**: each moves back and forth, or stays. -/
lemma tower_run (hA : WellDefined A) {a d : ℤ} (had : 4 ≤ (d - a).natAbs) {σ : ℤ}
    (hσ : σ = 1 ∨ σ = -1) :
    ∀ t i, ((arun A σ (mk3 a a d) t i).1 - (mk3 a a d i).1).natAbs ≤ 1 := by
  obtain ⟨e, he, hdd⟩ := dd_symm hA (v := V0) rfl
  obtain ⟨f, hf, hddT⟩ := dd_symm hA (v := VT) rfl
  have hv : ∀ x z : ℤ, 2 ≤ (z - x).natAbs →
      view (mk3 x x z) 0 .fwd = VT ∧ view (mk3 x x z) 1 .fwd = VT ∧
        view (mk3 x x z) 2 .fwd = V0 := by
    intro x z h
    refine ⟨?_, ?_, ?_⟩ <;>
      simp (disch := omega) only [view, mk3_0, mk3_1, mk3_2, occ_mk3, leftNode, rightNode,
        ifT, ifF, add_zero, zero_add, ite_true, ite_false, V0, VT]
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
  have hb : ∀ g : ℤ, (g = 0 ∨ g = 1) → (g * σ).natAbs ≤ 1 := by
    intro g hg; rcases hg with rfl | rfl <;> rcases hσ with rfl | rfl <;> simp
  have hbe := hb e he
  have hbf := hb f hf
  have h1 : stepS A (mk3 a a d) (fun _ => true) (fun _ => σ) =
      mk3 (a + f * σ) (a + f * σ) (d + e * σ) := by
    obtain ⟨v0, v1, v2⟩ := hv a d (by omega)
    rw [step_mk3, v0, v1, v2, hdd σ hσ, hddT σ hσ]
  have h2 : stepS A (mk3 (a + f * σ) (a + f * σ) (d + e * σ)) (fun _ => true) (fun _ => -σ) =
      mk3 a a d := by
    obtain ⟨v0, v1, v2⟩ := hv (a + f * σ) (d + e * σ) (by omega)
    rw [step_mk3, v0, v1, v2, hdd (-σ) hσ', hddT (-σ) hσ']
    congr 1 <;> ring
  intro t i
  rw [arun_two_cycle h1 h2 t]
  split_ifs
  · simp
  · fin_cases i <;> simp only [mk3_0, mk3_1, mk3_2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      omega

/-- **A pair and a far robot**: the pair stays, swaps, moves back and forth, or splits once into
two lone robots. -/
lemma pair_run (hA : WellDefined A) {a d : ℤ} (had : 4 ≤ (d - a).natAbs)
    (had' : 4 ≤ (d - (a + 1)).natAbs) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    ∀ t i, ((arun A σ (mk3 a (a + 1) d) t i).1 - (mk3 a (a + 1) d i).1).natAbs ≤ 2 := by
  obtain ⟨e, he, hdd⟩ := dd_symm hA (v := V0) rfl
  have hv : ∀ x z : ℤ, 2 ≤ (z - x).natAbs → 2 ≤ (z - (x + 1)).natAbs →
      view (mk3 x (x + 1) z) 0 .fwd = V1 ∧ view (mk3 x (x + 1) z) 1 .fwd = V1.rev ∧
        view (mk3 x (x + 1) z) 2 .fwd = V0 := by
    intro x z h h'
    refine ⟨?_, ?_, ?_⟩ <;>
      simp (disch := omega) only [view, mk3_0, mk3_1, mk3_2, occ_mk3, leftNode, rightNode,
        ifT, ifF, add_zero, zero_add, ite_true, ite_false, V0, V1, View.rev]
  have hvs : ∀ x z : ℤ, 2 ≤ (z - x).natAbs → 2 ≤ (z - (x + 1)).natAbs →
      view (mk3 (x + 1) x z) 0 .fwd = V1.rev ∧ view (mk3 (x + 1) x z) 1 .fwd = V1 ∧
        view (mk3 (x + 1) x z) 2 .fwd = V0 := by
    intro x z h h'
    refine ⟨?_, ?_, ?_⟩ <;>
      simp (disch := omega) only [view, mk3_0, mk3_1, mk3_2, occ_mk3, leftNode, rightNode,
        ifT, ifF, add_zero, zero_add, ite_true, ite_false, V0, V1, View.rev]
  have hσ' : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
  have hbe : (e * σ).natAbs ≤ 1 := by
    rcases he with rfl | rfl <;> rcases hσ with rfl | rfl <;> simp
  have hσa : σ.natAbs = 1 := by rcases hσ with rfl | rfl <;> simp
  obtain ⟨v0, v1, v2⟩ := hv a d (by omega) (by omega)
  have bound2 : ∀ (c' : Config ℤ (Fin 1) 3),
      (∀ i, ((c' i).1 - (mk3 a (a + 1) d i).1).natAbs ≤ 2) →
      ∀ t, (stepS A (mk3 a (a + 1) d) (fun _ => true) (fun _ => σ) = c') →
        (stepS A c' (fun _ => true) (fun _ => -σ) = mk3 a (a + 1) d) →
        ∀ i, ((arun A σ (mk3 a (a + 1) d) t i).1 - (mk3 a (a + 1) d i).1).natAbs ≤ 2 := by
    intro c' hc' t h1 h2 i
    rw [arun_two_cycle h1 h2 t]
    split_ifs
    · simp
    · exact hc' i
  rcases dd_pair hA with hp | hp | hp | hp
  · -- the pair stays
    have h1 : stepS A (mk3 a (a + 1) d) (fun _ => true) (fun _ => σ) =
        mk3 a (a + 1) (d + e * σ) := by
      rw [step_mk3, v0, v1, v2, hdd σ hσ, (hp σ).1, (hp σ).2]; simp
    have h2 : stepS A (mk3 a (a + 1) (d + e * σ)) (fun _ => true) (fun _ => -σ) =
        mk3 a (a + 1) d := by
      obtain ⟨w0, w1, w2⟩ := hv a (d + e * σ) (by omega) (by omega)
      rw [step_mk3, w0, w1, w2, hdd (-σ) hσ', (hp (-σ)).1, (hp (-σ)).2]
      congr 1 <;> ring
    intro t i
    refine bound2 _ (fun i => ?_) t h1 h2 i
    fin_cases i <;> simp only [mk3_0, mk3_1, mk3_2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      omega
  · -- the pair splits into two lone robots
    have h1 : stepS A (mk3 a (a + 1) d) (fun _ => true) (fun _ => σ) =
        mk3 (a - 1) (a + 2) (d + e * σ) := by
      rw [step_mk3, v0, v1, v2, hdd σ hσ, (hp σ).1, (hp σ).2]
      congr 1 <;> ring
    intro t i
    rcases t with _ | t
    · simp [arun]
    · rw [show t + 1 = 1 + t by ring, arun_add, show arun A σ (mk3 a (a + 1) d) 1 =
        mk3 (a - 1) (a + 2) (d + e * σ) from h1]
      have halt : alt σ 1 = -σ := by simp [alt]
      rw [halt]
      have hi := iso_run hA (a := a - 1) (b := a + 2) (d := d + e * σ) (by omega) (by omega)
        (by omega) hσ' t i
      fin_cases i <;>
        simp only [mk3_0, mk3_1, mk3_2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hi ⊢ <;>
        omega
  · -- the pair swaps
    have h1 : stepS A (mk3 a (a + 1) d) (fun _ => true) (fun _ => σ) =
        mk3 (a + 1) a (d + e * σ) := by
      rw [step_mk3, v0, v1, v2, hdd σ hσ, (hp σ).1, (hp σ).2]
      congr 1; ring
    have h2 : stepS A (mk3 (a + 1) a (d + e * σ)) (fun _ => true) (fun _ => -σ) =
        mk3 a (a + 1) d := by
      obtain ⟨w0, w1, w2⟩ := hvs a (d + e * σ) (by omega) (by omega)
      rw [step_mk3, w0, w1, w2, hdd (-σ) hσ', (hp (-σ)).1, (hp (-σ)).2]
      congr 1 <;> ring
    intro t i
    refine bound2 _ (fun i => ?_) t h1 h2 i
    fin_cases i <;> simp only [mk3_0, mk3_1, mk3_2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      omega
  · -- the pair moves back and forth
    have h1 : stepS A (mk3 a (a + 1) d) (fun _ => true) (fun _ => σ) =
        mk3 (a + σ) (a + σ + 1) (d + e * σ) := by
      rw [step_mk3, v0, v1, v2, hdd σ hσ, (hp σ hσ).1, (hp σ hσ).2]
      congr 1; ring
    have h2 : stepS A (mk3 (a + σ) (a + σ + 1) (d + e * σ)) (fun _ => true) (fun _ => -σ) =
        mk3 a (a + 1) d := by
      obtain ⟨w0, w1, w2⟩ := hv (a + σ) (d + e * σ) (by omega) (by omega)
      rw [step_mk3, w0, w1, w2, hdd (-σ) hσ', (hp (-σ) hσ').1, (hp (-σ) hσ').2]
      congr 1 <;> ring
    intro t i
    refine bound2 _ (fun i => ?_) t h1 h2 i
    fin_cases i <;> simp only [mk3_0, mk3_1, mk3_2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      omega

/-- **A far robot pins everything**, with the far robot `2` and robots `0`, `1` at `a`, `b`,
`b ≠ a - 1` (the case `b = a - 1` is the same after renaming the robots). -/
lemma far_mk3 (hA : WellDefined A) {a b d : ℤ} (had : 4 ≤ (d - a).natAbs)
    (hbd : 4 ≤ (d - b).natAbs) (hb : b ≠ a - 1) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    ∀ t i, ((arun A σ (mk3 a b d) t i).1 - (mk3 a b d i).1).natAbs ≤ 2 := by
  by_cases h2 : 2 ≤ (b - a).natAbs
  · intro t i
    have := iso_run hA (a := a) (b := b) (d := d) h2 (by omega) (by omega) hσ t i
    omega
  · rcases (by omega : b = a ∨ b = a + 1) with h | h
    · rw [h]
      intro t i
      have := tower_run hA (a := a) (d := d) had hσ t i
      omega
    · rw [h]
      exact pair_run hA (a := a) (d := d) had (by rw [← h]; exact hbd) hσ

/-- **A far robot pins everything**: if some robot is at distance at least four from the two
others, then in the alternating run no robot ever moves more than two nodes away. -/
theorem far_line (hA : WellDefined A) (c : Config ℤ (Fin 1) 3) (r : Fin 3)
    (hr : ∀ j, j ≠ r → 4 ≤ ((c j).1 - (c r).1).natAbs) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1) :
    ∀ t i, ((arun A σ c t i).1 - (c i).1).natAbs ≤ 2 := by
  -- rename the robots: the far robot is `2`, and robot `1` is not on the left of robot `0`
  obtain ⟨π, hπ2, hπ⟩ : ∃ π : Equiv.Perm (Fin 3), π 2 = r ∧
      (c (π 1)).1 ≠ (c (π 0)).1 - 1 := by
    obtain ⟨π₀, h02⟩ : ∃ π₀ : Equiv.Perm (Fin 3), π₀ 2 = r :=
      ⟨Equiv.swap r 2, Equiv.swap_apply_right r 2⟩
    by_cases h : (c (π₀ 1)).1 = (c (π₀ 0)).1 - 1
    · have s2 : (Equiv.swap (0 : Fin 3) 1) 2 = 2 := by decide
      have s0 : (Equiv.swap (0 : Fin 3) 1) 0 = 1 := by decide
      have s1 : (Equiv.swap (0 : Fin 3) 1) 1 = 0 := by decide
      refine ⟨π₀ * Equiv.swap 0 1, ?_, ?_⟩
      · rw [Equiv.Perm.mul_apply, s2]; exact h02
      · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, s0, s1]
        omega
    · exact ⟨π₀, h02, h⟩
  have hne : ∀ j : Fin 3, j ≠ 2 → π j ≠ r := by
    intro j hj he; exact hj (π.injective (he.trans hπ2.symm))
  let c' : Config ℤ (Fin 1) 3 := fun i => c (π i)
  have hc' : c' = mk3 (c (π 0)).1 (c (π 1)).1 (c r).1 := by
    rw [eq_mk3 c']; simp only [c', hπ2]
  have hf := far_mk3 (A := A) hA (a := (c (π 0)).1) (b := (c (π 1)).1) (d := (c r).1)
    (by have := hr (π 0) (hne 0 (by decide)); omega)
    (by have := hr (π 1) (hne 1 (by decide)); omega) hπ hσ
  intro t i
  have := hf t (π.symm i)
  rw [← hc', arun_perm] at this
  simpa [c'] using this

end Far

/-! ## A near pattern -/

section Near

variable {A : Algo (Fin 1)}

/-- If the span exceeds `20` (and is at most `22`), an extreme robot is at distance at least
four from the two others. -/
lemma far_of_span (c : Config ℤ (Fin 1) 3) (h : ¬ SpanLe 20 c) :
    ∃ r, ∀ j, j ≠ r → 4 ≤ ((c j).1 - (c r).1).natAbs := by
  unfold SpanLe at h
  push Not at h
  obtain ⟨i, j, hij⟩ := h
  by_contra hcon
  push Not at hcon
  obtain ⟨j0, h0, k0⟩ := hcon 0
  obtain ⟨j1, h1, k1⟩ := hcon 1
  obtain ⟨j2, h2, k2⟩ := hcon 2
  fin_cases i <;> fin_cases j <;> fin_cases j0 <;> fin_cases j1 <;> fin_cases j2 <;>
    simp_all <;> omega

/-- **A near pattern fails on every large ring** (the argument of Theorem 8 of
[Ooshita2022Ring], with three robots and one colour). -/
theorem near_fail (hA : WellDefined A) (P : Config ℤ (Fin 1) 3) (hP : SpanLe 20 P)
    (hP0 : ∀ i, (P i).1.natAbs ≤ 10) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ u : ZMod n,
      ∃ e : Execution A (castU n u P), e.IsFSYNC ∧ ¬ ExploresTerminating e := by
  let L := arun A 1 P
  have h1 : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have hbound : ∀ t i, (L t i).1.natAbs ≤ 10 + t := by
    intro t i; have := arun_le (A := A) 1 P t i; have := hP0 i
    show (arun A 1 P t i).1.natAbs ≤ 10 + t
    omega
  by_cases hall : ∀ t, SpanLe 20 (L t) ∧ ¬ NoEnabled A (L t)
  · -- the run stays near and never terminates
    refine ⟨22, fun n hn u => ?_⟩
    refine ⟨ringExec A (by norm_num) u h1 P (S := 20) (by omega) (fun t => (hall t).1),
      ringExec_fsync _ _ _ _ _ _, ?_⟩
    rintro ⟨-, t₀, ht₀⟩
    exact (hall t₀).2 ((noEnabled_castU (by omega) (hall t₀).1 u).mp (ht₀ t₀ le_rfl))
  · push Not at hall
    classical
    let T := Nat.find hall
    have hT : SpanLe 20 (L T) → NoEnabled A (L T) := Nat.find_spec hall
    have hbefore : ∀ t < T, SpanLe 20 (L t) ∧ ¬ NoEnabled A (L t) := fun t ht => by
      have := Nat.find_min hall ht
      simp only [not_imp] at this
      exact this
    by_cases hs : SpanLe 20 (L T)
    · -- the robots terminate at `T`, near the origin
      have hne := hT hs
      have hafter : ∀ t, T ≤ t → L t = L T := by
        intro t ht
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
        show arun A 1 P (T + m) = _
        rw [arun_add, arun_noEnabled hne]
      have hspan : ∀ t, SpanLe 20 (L t) := by
        intro t
        rcases Nat.lt_or_ge t T with h | h
        · exact (hbefore t h).1
        · rw [hafter t h]; exact hs
      have hpos : ∀ t i, (L t i).1.natAbs ≤ 10 + T := by
        intro t i
        rcases Nat.lt_or_ge t T with h | h
        · have := hbound t i; omega
        · rw [hafter t h]; exact hbound T i
      refine ⟨2 * (10 + T) + 22, fun n hn u => ?_⟩
      let e := ringExec A (by norm_num) u h1 P (S := 20) (by omega) hspan
      refine ⟨e, ringExec_fsync _ _ _ _ _ _, ?_⟩
      obtain ⟨x, hx⟩ := exists_unvisitedZ u (Finset.Icc (-(10 + T : ℤ)) (10 + T)) (by
        simp only [Int.card_Icc]; omega) (fun t i => (L t i).1)
        (fun t i => Finset.mem_Icc.mpr (by have := hpos t i; omega))
      exact not_terminating_of_unvisited (x := x) (fun t i => hx t i)
    · -- the span exceeds `20` at `T`: a far robot pins everything from then on
      have hT0 : T ≠ 0 := by intro h; exact hs (h ▸ hP)
      obtain ⟨T', hT'⟩ : ∃ T', T = T' + 1 := ⟨T - 1, by omega⟩
      have hsp' : SpanLe 22 (L T) := by
        intro i j
        have h0 := (hbefore T' (by omega)).1 i j
        have hi := arun_step_le (A := A) 1 P T' i
        have hj := arun_step_le (A := A) 1 P T' j
        show ((arun A 1 P T i).1 - (arun A 1 P T j).1).natAbs ≤ 22
        rw [hT']
        change ((arun A 1 P T' i).1 - (arun A 1 P T' j).1).natAbs ≤ 20 at h0
        omega
      obtain ⟨r, hr⟩ := far_of_span (L T) hs
      have hσT : alt 1 T = 1 ∨ alt 1 T = -1 := alt_range h1 T
      have hpin := far_line hA (L T) r hr hσT
      have hafter : ∀ t, T ≤ t → ∀ i, ((L t i).1 - (L T i).1).natAbs ≤ 2 := by
        intro t ht i
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
        show ((arun A 1 P (T + m) i).1 - _).natAbs ≤ 2
        rw [arun_add]
        exact hpin m i
      have hspan : ∀ t, SpanLe 26 (L t) := by
        intro t i j
        rcases Nat.lt_or_ge t T with h | h
        · have := (hbefore t h).1 i j; omega
        · have := hafter t h i; have := hafter t h j; have := hsp' i j; omega
      have hpos : ∀ t i, (L t i).1.natAbs ≤ 12 + T := by
        intro t i
        rcases Nat.lt_or_ge t T with h | h
        · have := hbound t i; omega
        · have := hafter t h i; have := hbound T i; omega
      refine ⟨2 * (12 + T) + 28, fun n hn u => ?_⟩
      let e := ringExec A (by norm_num) u h1 P (S := 26) (by omega) hspan
      refine ⟨e, ringExec_fsync _ _ _ _ _ _, ?_⟩
      obtain ⟨x, hx⟩ := exists_unvisitedZ u (Finset.Icc (-(12 + T : ℤ)) (12 + T)) (by
        simp only [Int.card_Icc]; omega) (fun t i => (L t i).1)
        (fun t i => Finset.mem_Icc.mpr (by have := hpos t i; omega))
      exact not_terminating_of_unvisited (x := x) (fun t i => hx t i)

end Near

/-! ## Every start, on one large ring -/

section Main

variable {A : Algo (Fin 1)}

/-- The near pattern with offsets `a - 10`, `b - 10`, `d - 10`. -/
def pat (p : Fin 21 × Fin 21 × Fin 21) : Config ℤ (Fin 1) 3 :=
  mk3 ((p.1 : ℤ) - 10) ((p.2.1 : ℤ) - 10) ((p.2.2 : ℤ) - 10)

lemma pat_span (p : Fin 21 × Fin 21 × Fin 21) : SpanLe 20 (pat p) := by
  intro i j
  have := p.1.isLt; have := p.2.1.isLt; have := p.2.2.isLt
  fin_cases i <;> fin_cases j <;> simp [pat, mk3] <;> omega

lemma pat_small (p : Fin 21 × Fin 21 × Fin 21) (i : Fin 3) : ((pat p) i).1.natAbs ≤ 10 := by
  have := p.1.isLt; have := p.2.1.isLt; have := p.2.2.isLt
  fin_cases i <;> simp [pat, mk3] <;> omega

/-- **A start with a far robot** on a ring of `n ≥ 16` nodes: some FSYNC execution misses a
node. -/
theorem far_start (hA : WellDefined A) {n : ℕ} (hn : 16 ≤ n) (c : Config (ZMod n) (Fin 1) 3)
    (r : Fin 3) (hr : ∀ j, j ≠ r → ∀ z : ℤ, z.natAbs ≤ 5 → (c j).1 ≠ (c r).1 + (z : ZMod n)) :
    ∃ e : Execution A c, e.IsFSYNC ∧ ¬ ExploresTerminating e := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨u, hu⟩ : ∃ u, u = (c r).1 := ⟨_, rfl⟩
  -- the line configuration: robot `j` at `val (c j - u)`
  let Q : Config ℤ (Fin 1) 3 := fun j => ((((c j).1 - u).val : ℤ), (c j).2)
  have hQj : ∀ j, (Q j).1 = (((c j).1 - u).val : ℤ) := fun _ => rfl
  have hQ : castU n u Q = c := by
    funext j
    refine Prod.ext ?_ rfl
    simp only [castU, Q, Int.cast_natCast, ZMod.natCast_zmod_val]
    ring
  have hval : ∀ j, j ≠ r → 6 ≤ ((c j).1 - u).val ∧ ((c j).1 - u).val + 6 ≤ n := by
    intro j hj
    have hlt := ZMod.val_lt ((c j).1 - u)
    have hcast : (c j).1 = (c r).1 + ((((c j).1 - u).val : ℤ) : ZMod n) := by
      rw [← hu]; simp only [Int.cast_natCast, ZMod.natCast_zmod_val]; ring
    constructor
    · by_contra hlo
      exact hr j hj (((c j).1 - u).val : ℤ) (by omega) hcast
    · by_contra hhi
      refine hr j hj ((((c j).1 - u).val : ℤ) - n) (by omega) ?_
      have : (((((c j).1 - u).val : ℤ) - n : ℤ) : ZMod n) = (c j).1 - u := by
        push_cast; simp [ZMod.natCast_self]
      rw [this, ← hu]; ring
  have hQr : (Q r).1 = 0 := by rw [hQj, hu]; simp
  have hfar : ∀ j, j ≠ r → 4 ≤ ((Q j).1 - (Q r).1).natAbs := by
    intro j hj; rw [hQr, hQj]; have := hval j hj; omega
  have hσ : (1 : ℤ) = 1 ∨ (1 : ℤ) = -1 := Or.inl rfl
  have hpin := far_line hA Q r hfar hσ
  have hspan : ∀ t, SpanLe (n - 2) (arun A 1 Q t) := by
    intro t i j
    have hi := hpin t i
    have hj := hpin t j
    by_cases hir : i = r
    · subst hir
      by_cases hjr : j = i
      · subst hjr; simp
      · have := hval j hjr; rw [hQr] at hi; rw [hQj] at hj; omega
    · by_cases hjr : j = r
      · subst hjr; have := hval i hir; rw [hQr] at hj; rw [hQj] at hi; omega
      · have := hval i hir; have := hval j hjr; rw [hQj] at hi hj; omega
  let e := ringExec A (by norm_num) u hσ Q (S := n - 2) (by omega) hspan
  rw [← hQ]
  refine ⟨e, ringExec_fsync _ _ _ _ _ _, ?_⟩
  let Z : Finset ℤ := (Finset.univ : Finset (Fin 3)).biUnion fun j =>
    Finset.Icc ((Q j).1 - 2) ((Q j).1 + 2)
  have hZ : Z.card < n := by
    calc Z.card ≤ ∑ j : Fin 3, (Finset.Icc ((Q j).1 - 2) ((Q j).1 + 2)).card :=
          Finset.card_biUnion_le
      _ = 15 := by simp only [Fin.sum_univ_three, Int.card_Icc]; omega
      _ < n := by omega
  obtain ⟨x, hx⟩ := exists_unvisitedZ u Z hZ (fun t i => (arun A 1 Q t i).1)
    (fun t i => Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _,
      Finset.mem_Icc.mpr (by have := hpin t i; omega)⟩)
  exact not_terminating_of_unvisited (x := x) (fun t i => hx t i)

lemma third_robot : ∀ a b c : Fin 3, b ≠ 0 → a ≠ 0 → a ≠ b → c ≠ a → c = 0 ∨ c = b := by
  decide

/-- **Three robots with one colour do not explore every ring and terminate** (FSYNC,
`φ = 1`): for every well-defined rule table and every choice of starts, some ring of
sixteen nodes or more has an FSYNC execution that is not a terminating exploration. -/
theorem three_one_colour_not_terminate (hA : WellDefined A)
    (start : ∀ n, Config (ZMod n) (Fin 1) 3) :
    ∃ n, 16 ≤ n ∧ ¬ SolvesFSYNC A (start n) ExploresTerminating := by
  classical
  have hN := fun p => near_fail hA (pat p) (pat_span p) (pat_small p)
  choose N hN using hN
  refine ⟨max 16 (Finset.univ.sup N), le_max_left _ _, ?_⟩
  set n := max 16 (Finset.univ.sup N) with hn
  have hn16 : 16 ≤ n := le_max_left _ _
  intro Hs
  by_cases hfar : ∃ r : Fin 3, ∀ j, j ≠ r → ∀ z : ℤ, z.natAbs ≤ 5 →
      (start n j).1 ≠ (start n r).1 + (z : ZMod n)
  · obtain ⟨r, hr⟩ := hfar
    obtain ⟨e, he, hne⟩ := far_start hA hn16 (start n) r hr
    exact hne (Hs e he)
  · push Not at hfar
    -- every robot is within ten of robot `0`
    have hnear : ∀ j, ∃ z : ℤ, z.natAbs ≤ 10 ∧ (start n j).1 = (start n 0).1 + (z : ZMod n) := by
      obtain ⟨j0, hj0, z0, hz0, e0⟩ := hfar 0
      intro j
      by_cases h0 : j = 0
      · exact ⟨0, by simp, by subst h0; simp⟩
      by_cases h1 : j = j0
      · exact ⟨z0, by omega, by subst h1; exact e0⟩
      obtain ⟨jj, hjj, zz, hzz, ee⟩ := hfar j
      rcases third_robot j j0 jj hj0 h0 h1 hjj with h | h
      · rw [h] at ee
        exact ⟨-zz, by omega, by push_cast; linear_combination -ee⟩
      · rw [h, e0] at ee
        exact ⟨z0 - zz, by omega, by push_cast; linear_combination -ee⟩
    choose z hz hze using hnear
    let p : Fin 21 × Fin 21 × Fin 21 :=
      (⟨(z 0 + 10).toNat, by have := hz 0; omega⟩,
        ⟨(z 1 + 10).toNat, by have := hz 1; omega⟩,
        ⟨(z 2 + 10).toNat, by have := hz 2; omega⟩)
    have hp : ∀ j, ((pat p) j).1 = z j := by
      have := hz 0; have := hz 1; have := hz 2
      intro j; fin_cases j <;> simp [pat, mk3, p] <;> omega
    have hst : start n = castU n (start n 0).1 (pat p) := by
      funext j
      refine Prod.ext ?_ (Subsingleton.elim _ _)
      rw [hze j]
      simp only [castU]
      rw [hp j]
    have hle : N p ≤ n := le_trans (Finset.le_sup (Finset.mem_univ p)) (le_max_right _ _)
    obtain ⟨e, he, hne⟩ := hN p n hle (start n 0).1
    rw [hst] at Hs
    exact hne (Hs e he)

end Main

/-! ## The algorithms of the paper's model -/

/-- **No algorithm of the paper's model with three robots and at most one colour explores every
ring and terminates** (FSYNC): with one colour the robots are oblivious. -/
theorem three_robots_one_colour_not_term (alg : RingAlgo) (hk : alg.robots = 3)
    (hc : alg.colours ≤ 1) : ∃ n, 3 ≤ n ∧ ¬ SolvesTerm alg n := by
  obtain ⟨c, k, hk0, A, hA, st⟩ := alg
  simp only at hk hc
  subst hk
  rcases (by omega : c = 0 ∨ c = 1) with rfl | rfl
  · exact (st 3 0).2.elim0
  · obtain ⟨n, hn, hnot⟩ := three_one_colour_not_terminate hA st
    exact ⟨n, by omega, hnot⟩

#print axioms far_line
#print axioms near_fail
#print axioms three_one_colour_not_terminate
#print axioms three_robots_one_colour_not_term

end MobilityMatters.Survey.ExplorationLuminous.RingStopOneColour

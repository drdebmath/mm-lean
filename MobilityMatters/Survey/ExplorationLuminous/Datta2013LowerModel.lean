module

public import Mathlib.Tactic
public import Mathlib.Data.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import MobilityMatters.Papers.Ooshita2022Ring

@[expose] public section

/-!
# An occupancy model of one-colour, `φ = 1`, FSYNC robots on a ring (lemma file)

Three parts: the occupancy model (this namespace), the bridge to the paper model
(`Datta2013LowerBridge`) and the checker of failure certificates (`Datta2013LowerCheck`).

Lemma file of the lower bound [Datta2013Local] Theorem 3.2 on the variant
`ring-oblivious-fsync-stop` (`Datta2013Lower.lean`).  Robots of one colour with visibility `1`
see only the numbers of robots `l`, `o`, `r` on the left neighbour, the own node and the right
neighbour.  Their configuration is therefore an **occupancy** `o : G → ℕ` (the number of robots
on every node of the ring `G`), and a rule table is a function of `(l, o, r)`:

* `Act`: no rule (`N`), a rule that stays (`S`), left (`L`), right (`R`), either (`E`);
* `Tab.WD`: the table is well defined (no chirality): `T r o l = (T l o r).mirror`;
* `next T o d`: one fully synchronous round, the scheduler sending all the robots of a node whose
  rule is `E` in the direction `d x`;
* `Terminal T o`: no robot is enabled.

The file proves the facts the lower bound needs about this model:

* `next_terminal`: a terminal configuration is a fixed point;
* `next_sum`: a round keeps the number of robots;
* `RingSym.next_occ`: a round commutes with the rotations and the reflection of the ring
  (the latter by well-definedness);
* `FailsFrom`: an infinite run that never terminates or never occupies some node, with
  `failsFrom_sym` (the symmetries), `neverTerm_loop` (**the replay principle**: a run that comes
  back to a rotated or reflected copy of an earlier non-terminal configuration can be repeated for
  ever; the FSYNC form of [Datta2013Local] Theorem 2.1, here proved) and `failsFrom_term` (a run
  that stops with a node never occupied).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Datta2013LowerModel

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-- The action of a rule: none, stay, left, right, either. -/
inductive Act where
  | N | S | L | R | E
  deriving DecidableEq, Repr

/-- The action read in the other orientation. -/
def Act.mirror : Act → Act
  | .L => .R
  | .R => .L
  | a => a

@[simp] lemma Act.mirror_mirror (a : Act) : a.mirror.mirror = a := by cases a <;> rfl

lemma Act.mirror_eq_N {a : Act} : a.mirror = .N ↔ a = .N := by cases a <;> simp [Act.mirror]

/-- A rule table on the numbers of robots `(l, o, r)`. -/
abbrev Tab := ℕ → ℕ → ℕ → Act

/-- A table is well defined: a robot cannot tell its two orientations apart. -/
def Tab.WD (T : Tab) : Prop := ∀ l o r, T r o l = (T l o r).mirror

lemma Tab.WD.flip {T : Tab} (hT : T.WD) (l o r : ℕ) : T l o r = (T r o l).mirror := by
  rw [hT l o r, Act.mirror_mirror]

/-- The displacement of a robot: stay, `+1`, `-1`. -/
inductive Mv where
  | stay | plus | minus
  deriving DecidableEq, Repr

/-- The displacement read in the other orientation. -/
def Mv.neg : Mv → Mv
  | .stay => .stay
  | .plus => .minus
  | .minus => .plus

/-- The displacement of an action, `b` being the scheduler's choice for `E`. -/
def disp (a : Act) (b : Bool) : Mv :=
  match a with
  | .N => .stay
  | .S => .stay
  | .L => .minus
  | .R => .plus
  | .E => if b then .plus else .minus

lemma disp_mirror (a : Act) (b : Bool) : disp a.mirror (!b) = (disp a b).neg := by
  cases a <;> cases b <;> rfl

variable {G : Type} [CommRing G] [DecidableEq G]

/-- An occupancy: the number of robots on every node. -/
abbrev Occ (G : Type) := G → ℕ

/-- The scheduler's choice for the nodes whose rule is `E`. -/
abbrev Dir (G : Type) := G → Bool

/-- The action of the robots on node `x`. -/
def aAt (T : Tab) (o : Occ G) (x : G) : Act := T (o (x - 1)) (o x) (o (x + 1))

/-- The displacement of the robots on node `x`. -/
def mvAt (T : Tab) (o : Occ G) (d : Dir G) (x : G) : Mv := disp (aAt T o x) (d x)

/-- **One fully synchronous round.** -/
def next (T : Tab) (o : Occ G) (d : Dir G) : Occ G := fun y =>
  (if mvAt T o d (y - 1) = .plus then o (y - 1) else 0) +
    (if mvAt T o d y = .stay then o y else 0) +
    (if mvAt T o d (y + 1) = .minus then o (y + 1) else 0)

/-- No robot is enabled. -/
def Terminal (T : Tab) (o : Occ G) : Prop := ∀ x, 0 < o x → aAt T o x = .N

/-- The round depends on the table only at the occupied nodes. -/
lemma next_congr {T T' : Tab} {o : Occ G} (d : Dir G)
    (h : ∀ x, 0 < o x → aAt T o x = aAt T' o x) : next T o d = next T' o d := by
  funext y
  have key : ∀ z : G, ∀ m : Mv, (if mvAt T o d z = m then o z else 0) =
      (if mvAt T' o d z = m then o z else 0) := by
    intro z m
    rcases Nat.eq_zero_or_pos (o z) with h0 | hp
    · simp [h0]
    · rw [mvAt, mvAt, h z hp]
  simp only [next, key]

/-- **A terminal configuration is a fixed point.** -/
lemma next_terminal {T : Tab} {o : Occ G} (h : Terminal T o) (d : Dir G) : next T o d = o := by
  funext y
  have hst : ∀ z, 0 < o z → mvAt T o d z = .stay := by
    intro z hz; simp [mvAt, h z hz, disp]
  have t1 : (if mvAt T o d (y - 1) = .plus then o (y - 1) else 0) = 0 := by
    rcases Nat.eq_zero_or_pos (o (y - 1)) with h0 | hp
    · simp [h0]
    · simp [hst _ hp]
  have t3 : (if mvAt T o d (y + 1) = .minus then o (y + 1) else 0) = 0 := by
    rcases Nat.eq_zero_or_pos (o (y + 1)) with h0 | hp
    · simp [h0]
    · simp [hst _ hp]
  have t2 : (if mvAt T o d y = .stay then o y else 0) = o y := by
    rcases Nat.eq_zero_or_pos (o y) with h0 | hp
    · simp [h0]
    · simp [hst _ hp]
  simp only [next, t1, t2, t3, zero_add, add_zero]

/-- **A round keeps the number of robots.** -/
lemma next_sum [Fintype G] (T : Tab) (o : Occ G) (d : Dir G) :
    ∑ y, next T o d y = ∑ y, o y := by
  have s1 : ∑ y : G, (if mvAt T o d (y - 1) = .plus then o (y - 1) else 0) =
      ∑ x : G, (if mvAt T o d x = .plus then o x else 0) :=
    Fintype.sum_equiv (Equiv.subRight 1) _ _ (fun _ => rfl)
  have s3 : ∑ y : G, (if mvAt T o d (y + 1) = .minus then o (y + 1) else 0) =
      ∑ x : G, (if mvAt T o d x = .minus then o x else 0) :=
    Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun _ => rfl)
  simp only [next, Finset.sum_add_distrib, s1, s3]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rcases h : mvAt T o d x <;> simp

/-! ## The symmetries of the ring -/

/-- A symmetry of the ring: `x ↦ x + a`, or `x ↦ a - x` when `f`. -/
structure RingSym (G : Type) where
  a : G
  f : Bool

/-- The inverse image of a node. -/
def RingSym.inv (g : RingSym G) (y : G) : G := if g.f then g.a - y else y - g.a

/-- The image of a node. -/
def RingSym.fwd (g : RingSym G) (x : G) : G := if g.f then g.a - x else x + g.a

lemma RingSym.inv_fwd (g : RingSym G) (x : G) : g.inv (g.fwd x) = x := by
  unfold RingSym.inv RingSym.fwd; cases g.f <;> simp

/-- The image of an occupancy. -/
def RingSym.occ (g : RingSym G) (o : Occ G) : Occ G := fun y => o (g.inv y)

/-- The image of the scheduler's choices. -/
def RingSym.dir (g : RingSym G) (d : Dir G) : Dir G := fun y => xor (d (g.inv y)) g.f

lemma RingSym.inv_sub (g : RingSym G) (y : G) :
    g.inv (y - 1) = if g.f then g.inv y + 1 else g.inv y - 1 := by
  unfold RingSym.inv; cases g.f <;> simp <;> ring

lemma RingSym.inv_add (g : RingSym G) (y : G) :
    g.inv (y + 1) = if g.f then g.inv y - 1 else g.inv y + 1 := by
  unfold RingSym.inv; cases g.f <;> simp <;> ring

lemma RingSym.aAt_occ {T : Tab} (hT : T.WD) (g : RingSym G) (o : Occ G) (y : G) :
    aAt T (g.occ o) y = if g.f then (aAt T o (g.inv y)).mirror else aAt T o (g.inv y) := by
  unfold aAt RingSym.occ
  rw [g.inv_sub, g.inv_add]
  cases g.f
  · simp
  · simp only [ite_true, Bool.false_eq_true]
    rw [hT.flip]

lemma RingSym.mvAt_occ {T : Tab} (hT : T.WD) (g : RingSym G) (o : Occ G) (d : Dir G) (y : G) :
    mvAt T (g.occ o) (g.dir d) y =
      if g.f then (mvAt T o d (g.inv y)).neg else mvAt T o d (g.inv y) := by
  unfold mvAt
  rw [g.aAt_occ hT]
  unfold RingSym.dir
  cases g.f
  · simp
  · simp only [ite_true, Bool.xor_true]
    exact disp_mirror _ _

@[simp] lemma Mv.neg_eq_plus (m : Mv) : m.neg = .plus ↔ m = .minus := by cases m <;> simp [Mv.neg]
@[simp] lemma Mv.neg_eq_minus (m : Mv) : m.neg = .minus ↔ m = .plus := by
  cases m <;> simp [Mv.neg]
@[simp] lemma Mv.neg_eq_stay (m : Mv) : m.neg = .stay ↔ m = .stay := by cases m <;> simp [Mv.neg]

/-- **A round commutes with the symmetries of the ring** (well-definedness for the
reflection). -/
lemma RingSym.next_occ {T : Tab} (hT : T.WD) (g : RingSym G) (o : Occ G) (d : Dir G) :
    next T (g.occ o) (g.dir d) = g.occ (next T o d) := by
  funext y
  simp only [next, RingSym.mvAt_occ hT]
  unfold RingSym.occ
  rw [g.inv_sub, g.inv_add]
  cases g.f
  · simp [next]
  · simp only [ite_true, Mv.neg_eq_plus, Mv.neg_eq_minus, Mv.neg_eq_stay, next]
    ring

lemma RingSym.terminal_occ {T : Tab} (hT : T.WD) (g : RingSym G) {o : Occ G}
    (h : Terminal T (g.occ o)) : Terminal T o := by
  intro x hx
  have hx' : 0 < g.occ o (g.fwd x) := by simpa [RingSym.occ, g.inv_fwd] using hx
  have := h _ hx'
  rw [g.aAt_occ hT, g.inv_fwd] at this
  split_ifs at this
  · exact Act.mirror_eq_N.1 this
  · exact this

lemma RingSym.iter_next {T : Tab} (hT : T.WD) (g : RingSym G) (r : ℕ) (o : Occ G) (d : Dir G) :
    next T (g.occ^[r] o) (g.dir^[r] d) = g.occ^[r] (next T o d) := by
  induction r generalizing o d with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      g.next_occ hT, ih]

lemma RingSym.iter_terminal {T : Tab} (hT : T.WD) (g : RingSym G) (r : ℕ) {o : Occ G}
    (h : Terminal T (g.occ^[r] o)) : Terminal T o := by
  induction r generalizing o with
  | zero => exact h
  | succ r ih =>
    rw [Function.iterate_succ_apply] at h
    exact g.terminal_occ hT (ih h)

/-! ## Runs that fail -/

/-- **A failing run from `o₀`**: an infinite run of the model that never terminates or never
occupies some node. -/
def FailsFrom (T : Tab) (o₀ : Occ G) : Prop :=
  ∃ p : ℕ → Occ G, p 0 = o₀ ∧ (∀ t, ∃ d, p (t + 1) = next T (p t) d) ∧
    ((∀ t, ¬ Terminal T (p t)) ∨ ∃ x, ∀ t, p t x = 0)

/-- The image of a failing run is a failing run. -/
lemma failsFrom_sym {T : Tab} (hT : T.WD) (g : RingSym G) {o : Occ G} (h : FailsFrom T o) :
    FailsFrom T (g.occ o) := by
  obtain ⟨p, h0, hs, hf⟩ := h
  refine ⟨fun t => g.occ (p t), by simp [h0], fun t => ?_, ?_⟩
  · obtain ⟨d, hd⟩ := hs t
    exact ⟨g.dir d, by dsimp only; rw [g.next_occ hT, hd]⟩
  · rcases hf with hn | ⟨x, hx⟩
    · exact Or.inl fun t ht => hn t (g.terminal_occ hT ht)
    · exact Or.inr ⟨g.fwd x, fun t => by simp [RingSym.occ, g.inv_fwd, hx t]⟩

/-- The run along a list of choices: `walk T o ds t` after `t` rounds (constant after the
list). -/
def walk (T : Tab) : Occ G → List (Dir G) → ℕ → Occ G
  | o, _, 0 => o
  | o, [], _ + 1 => o
  | o, d :: ds, t + 1 => walk T (next T o d) ds t

lemma walk_succ (T : Tab) (o : Occ G) (ds : List (Dir G)) (t : ℕ) (ht : t < ds.length) :
    walk T o ds (t + 1) = next T (walk T o ds t) (ds[t]) := by
  induction ds generalizing o t with
  | nil => simp at ht
  | cons d ds ih =>
    cases t with
    | zero => simp [walk]
    | succ t =>
      simp only [walk, List.getElem_cons_succ]
      exact ih _ t (by simpa using ht)

lemma walk_ge (T : Tab) (o : Occ G) (ds : List (Dir G)) (t : ℕ) (ht : ds.length ≤ t) :
    walk T o ds t = walk T o ds ds.length := by
  induction ds generalizing o t with
  | nil => cases t <;> rfl
  | cons d ds ih =>
    cases t with
    | zero => simp at ht
    | succ t =>
      simp only [walk, List.length_cons]
      exact ih _ t (by simpa using ht)

/-- Every configuration of the run before its last round is non-terminal. -/
def AllNT (T : Tab) (o : Occ G) (ds : List (Dir G)) : Prop :=
  ∀ t < ds.length, ¬ Terminal T (walk T o ds t)

/-- An infinite run that never terminates. -/
def NeverTerm (T : Tab) (o₀ : Occ G) : Prop :=
  ∃ p : ℕ → Occ G, p 0 = o₀ ∧ (∀ t, ∃ d, p (t + 1) = next T (p t) d) ∧ ∀ t, ¬ Terminal T (p t)

lemma NeverTerm.failsFrom {T : Tab} {o : Occ G} (h : NeverTerm T o) : FailsFrom T o := by
  obtain ⟨p, h0, hs, hn⟩ := h
  exact ⟨p, h0, hs, Or.inl hn⟩

/-- **The replay principle.**  A run along `loop` from `q` through non-terminal configurations
that ends in the image of `q` by a symmetry `g` repeats for ever (each time moved by `g`): it
never terminates. -/
lemma neverTerm_loop {T : Tab} (hT : T.WD) (g : RingSym G) {q : Occ G} {loop : List (Dir G)}
    (hne : loop ≠ []) (hnt : AllNT T q loop) (hback : walk T q loop loop.length = g.occ q) :
    NeverTerm T q := by
  set L := loop.length with hL
  have hLpos : 0 < L := List.length_pos_of_ne_nil hne
  let st : ℕ → ℕ × ℕ := fun t => Nat.rec (0, 0)
    (fun _ s => if s.2 + 1 < L then (s.1, s.2 + 1) else (s.1 + 1, 0)) t
  have st0 : st 0 = (0, 0) := rfl
  have stS : ∀ t, st (t + 1) =
      if (st t).2 + 1 < L then ((st t).1, (st t).2 + 1) else ((st t).1 + 1, 0) := fun _ => rfl
  have hlt : ∀ t, (st t).2 < L := by
    intro t
    induction t with
    | zero => simp [st0, hLpos]
    | succ t _ =>
      rw [stS]; split_ifs with h
      · exact h
      · exact hLpos
  refine ⟨fun t => g.occ^[(st t).1] (walk T q loop (st t).2), by simp [st0, walk], ?_, ?_⟩
  · intro t
    have ht := hlt t
    refine ⟨g.dir^[(st t).1] (loop[(st t).2]'ht), ?_⟩
    dsimp only
    rw [g.iter_next hT, ← walk_succ T q loop _ ht, stS]
    split_ifs with h
    · rfl
    · have : (st t).2 + 1 = L := by omega
      simp only [this, Function.iterate_succ_apply', walk]
      rw [hback, ← Function.iterate_succ_apply' g.occ, Function.iterate_succ_apply]
  · intro t ht
    exact hnt _ (hlt t) (g.iter_terminal hT _ ht)

/-- A never-terminating run from the end of a prefix of non-terminal configurations gives one
from its start. -/
lemma neverTerm_prefix {T : Tab} {o : Occ G} {pre : List (Dir G)} (hnt : AllNT T o pre)
    (h : NeverTerm T (walk T o pre pre.length)) : NeverTerm T o := by
  obtain ⟨p, h0, hs, hp⟩ := h
  set m := pre.length
  refine ⟨fun t => if t ≤ m then walk T o pre t else p (t - m), by simp [walk], ?_, ?_⟩
  · intro t
    by_cases ht : t < m
    · refine ⟨pre[t], ?_⟩
      simp only [show t + 1 ≤ m from ht, show t ≤ m from ht.le, ite_true]
      exact walk_succ T o pre t ht
    · by_cases htm : t = m
      · subst htm
        obtain ⟨d, hd⟩ := hs 0
        refine ⟨d, ?_⟩
        dsimp only
        simp only [show ¬ (m + 1 ≤ m) by omega, le_refl, ite_true,
          ite_false, show m + 1 - m = 0 + 1 by omega]
        rw [hd, h0]
      · obtain ⟨d, hd⟩ := hs (t - m)
        refine ⟨d, ?_⟩
        simp only [show ¬ (t + 1 ≤ m) by omega, show ¬ (t ≤ m) by omega, ite_false,
          show t + 1 - m = t - m + 1 by omega]
        exact hd
  · intro t
    by_cases ht : t < m
    · simp only [show t ≤ m from ht.le, ite_true]
      exact hnt t ht
    · by_cases htm : t = m
      · subst htm
        simp only [le_refl, ite_true]
        rw [← h0]; exact hp 0
      · simp only [show ¬ (t ≤ m) by omega, ite_false]
        exact hp _

/-- **A run that stops with a node never occupied** fails. -/
lemma failsFrom_term {T : Tab} {o : Occ G} {ds : List (Dir G)} (x : G)
    (hterm : Terminal T (walk T o ds ds.length)) (hx : ∀ t ≤ ds.length, walk T o ds t x = 0) :
    FailsFrom T o := by
  refine ⟨fun t => walk T o ds t, by simp [walk], fun t => ?_, Or.inr ⟨x, fun t => ?_⟩⟩
  · by_cases ht : t < ds.length
    · exact ⟨ds[t], walk_succ T o ds t ht⟩
    · refine ⟨fun _ => false, ?_⟩
      dsimp only
      rw [walk_ge T o ds (t + 1) (by omega), walk_ge T o ds t (by omega),
        next_terminal hterm]
  · by_cases ht : t ≤ ds.length
    · exact hx t ht
    · dsimp only; rw [walk_ge T o ds t (by omega)]; exact hx _ le_rfl

end MobilityMatters.Survey.ExplorationLuminous.Datta2013LowerModel

/-!
# From the occupancy model to the paper model (lemma file)

Lemma file of the lower bound [Datta2013Local] Theorem 3.2 on `ring-oblivious-fsync-stop`.
A one-colour algorithm of the paper model of [Ooshita2022Ring] (`Papers/Ooshita2022Ring.lean`)
is read as a rule table on the numbers of robots `(l, o, r)` (`tabOf`); its fully synchronous
round, with the scheduler sending all the robots of a node the same way, moves the occupancy
exactly as `next` (`occN_stepS`); a configuration with no enabled robot has a terminal
occupancy (`terminal_of_noEnabled`).  Hence a failing run of the occupancy model from the
occupancy of the start gives an FSYNC execution of the paper model that does not explore the
ring and terminate (`not_solves_of_failsFrom`).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Datta2013LowerBridge

open MobilityMatters.Papers.Ooshita2022Ring
open MobilityMatters.Survey.ExplorationLuminous.Datta2013LowerModel

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

variable {G : Type} [CommRing G] [DecidableEq G] {k : ℕ}

/-- The occupancy of a configuration. -/
def occN (c : Config G (Fin 1) k) : Occ G := fun x => Multiset.card (occ c x)

/-- The action of a rule of the paper model. -/
def decode : Option (Fin 1 × Move) → Act
  | none => .N
  | some (_, .stay) => .S
  | some (_, .left) => .L
  | some (_, .right) => .R
  | some (_, .either) => .E

lemma decode_map (x : Option (Fin 1 × Move)) : decode (x.map mirrorAct) = (decode x).mirror := by
  rcases x with _ | ⟨c, _ | _ | _ | _⟩ <;> rfl

/-- **The rule table of a one-colour algorithm**, on the numbers of robots. -/
def tabOf (A : Algo (Fin 1)) : Tab := fun l o r =>
  decode (A ⟨Multiset.replicate l 0, Multiset.replicate o 0, Multiset.replicate r 0, 0⟩)

lemma tabOf_wd {A : Algo (Fin 1)} (hA : WellDefined A) : (tabOf A).WD := by
  intro l o r
  have := hA ⟨Multiset.replicate l 0, Multiset.replicate o 0, Multiset.replicate r 0, 0⟩
  simp only [View.rev] at this
  simp only [tabOf, this, decode_map]

lemma occ_rep (c : Config G (Fin 1) k) (x : G) :
    occ c x = Multiset.replicate (occN c x) 0 :=
  Multiset.eq_replicate.2 ⟨rfl, fun b _ => Subsingleton.elim b 0⟩

lemma view_fwd (c : Config G (Fin 1) k) (i : Fin k) :
    view c i .fwd = ⟨Multiset.replicate (occN c ((c i).1 - 1)) 0,
      Multiset.replicate (occN c (c i).1) 0, Multiset.replicate (occN c ((c i).1 + 1)) 0, 0⟩ := by
  simp only [view, leftNode, rightNode, occ_rep]
  congr 1
  exact Subsingleton.elim _ _

lemma decode_view (A : Algo (Fin 1)) (c : Config G (Fin 1) k) (i : Fin k) :
    decode (A (view c i .fwd)) = aAt (tabOf A) (occN c) (c i).1 := by
  rw [view_fwd]; rfl

lemma act_eq {A : Algo (Fin 1)} (hA : WellDefined A) (c : Config G (Fin 1) k) (i : Fin k) :
    act A c i = (A (view c i .fwd)).map (fun a => (a, Orient.fwd)) := by
  unfold act
  cases h : A (view c i .fwd) with
  | some a => rfl
  | none =>
    simp only [Option.map_none]
    rw [view_bwd, hA, h]
    rfl

/-- A displacement as an element of the ring. -/
def Mv.toG : Mv → G
  | .stay => 0
  | .plus => 1
  | .minus => -1

/-- The scheduler's choice: the direction of the node of the robot. -/
def schedDir (c : Config G (Fin 1) k) (d : Dir G) : Fin k → ℤ :=
  fun i => if d (c i).1 then 1 else -1

lemma newPos_eq {A : Algo (Fin 1)} (hA : WellDefined A) (c : Config G (Fin 1) k) (i : Fin k)
    (d : Dir G) :
    (newPos A c i (schedDir c d i)).1 =
      (c i).1 + Mv.toG (mvAt (tabOf A) (occN c) d (c i).1) := by
  unfold mvAt
  rw [← decode_view]
  unfold newPos
  rw [act_eq hA]
  cases h : A (view c i .fwd) with
  | none => simp [decode, disp, Mv.toG]
  | some a =>
    obtain ⟨col, mv⟩ := a
    cases mv with
    | stay => simp [target, decode, disp, Mv.toG]
    | left => simp [target, leftNode, decode, disp, Mv.toG, sub_eq_add_neg]
    | right => simp [target, rightNode, decode, disp, Mv.toG]
    | either =>
      simp only [Option.map_some, target, decode, disp, schedDir]
      by_cases hd : d (c i).1 = true
      · simp [hd, Mv.toG]
      · simp [hd, Mv.toG, sub_eq_add_neg]

lemma card_occ (c : Config G (Fin 1) k) (x : G) :
    occN c x = ∑ i, if (c i).1 = x then 1 else 0 := by
  unfold occN occ
  rw [Multiset.card_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs <;> simp

lemma indicator_split (m : Mv) (x y : G) :
    (if x + Mv.toG m = y then 1 else 0 : ℕ) =
      (if x = y - 1 ∧ m = .plus then 1 else 0) + (if x = y ∧ m = .stay then 1 else 0) +
        (if x = y + 1 ∧ m = .minus then 1 else 0) := by
  cases m with
  | stay => simp [Mv.toG]
  | plus =>
    simp only [Mv.toG, and_true, reduceCtorEq, and_false, ite_false, add_zero]
    congr 1
    exact propext ⟨fun h => by rw [← h]; ring, fun h => by rw [h]; ring⟩
  | minus =>
    simp only [Mv.toG, and_true, reduceCtorEq, and_false, ite_false, zero_add]
    congr 1
    exact propext ⟨fun h => by rw [← h]; ring, fun h => by rw [h]; ring⟩

/-- **A round of the paper model moves the occupancy as the occupancy model.** -/
lemma occN_stepS {A : Algo (Fin 1)} (hA : WellDefined A) (c : Config G (Fin 1) k) (d : Dir G) :
    occN (stepS A c (fun _ => true) (schedDir c d)) = next (tabOf A) (occN c) d := by
  funext y
  set mv := mvAt (tabOf A) (occN c) d
  have hpos : ∀ i, (stepS A c (fun _ => true) (schedDir c d) i).1 = (c i).1 + Mv.toG (mv (c i).1) :=
    fun i => by simp only [stepS, ite_true]; exact newPos_eq hA c i d
  rw [card_occ]
  simp only [hpos, indicator_split, Finset.sum_add_distrib]
  simp only [next, card_occ]
  have e1 : ∀ z m, (∑ i : Fin k, if (c i).1 = z ∧ mv (c i).1 = m then 1 else 0) =
      if mv z = m then ∑ i : Fin k, (if (c i).1 = z then 1 else 0) else 0 := by
    intro z m
    split_ifs with hm
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases hi : (c i).1 = z
      · simp [hi, hm]
      · simp [hi]
    · refine Finset.sum_eq_zero (fun i _ => ?_)
      by_cases hi : (c i).1 = z
      · simp [hi, hm]
      · simp [hi]
  rw [e1, e1, e1]

lemma pos_of_mem (c : Config G (Fin 1) k) (i : Fin k) : 0 < occN c (c i).1 := by
  rw [card_occ]
  exact Finset.sum_pos' (fun _ _ => Nat.zero_le _) ⟨i, Finset.mem_univ _, by simp⟩

lemma exists_of_pos {c : Config G (Fin 1) k} {x : G} (h : 0 < occN c x) : ∃ i, (c i).1 = x := by
  rw [card_occ] at h
  by_contra hne
  have : ∀ i, (c i).1 ≠ x := fun i hi => hne ⟨i, hi⟩
  simp [this] at h

/-- **No robot enabled: the occupancy is terminal.** -/
lemma terminal_of_noEnabled {A : Algo (Fin 1)} (hA : WellDefined A) {c : Config G (Fin 1) k}
    (h : NoEnabled A c) : Terminal (tabOf A) (occN c) := by
  intro x hx
  obtain ⟨i, rfl⟩ := exists_of_pos hx
  have hi := h i
  rw [act_eq hA] at hi
  rw [← decode_view]
  cases h' : A (view c i .fwd) with
  | none => rfl
  | some a => rw [h'] at hi; simp at hi

/-- The FSYNC run of the paper model driven by per-node choices. -/
def runConf (A : Algo (Fin 1)) (c₀ : Config G (Fin 1) k) (dd : ℕ → Dir G) :
    ℕ → Config G (Fin 1) k
  | 0 => c₀
  | t + 1 => stepS A (runConf A c₀ dd t) (fun _ => true) (schedDir (runConf A c₀ dd t) (dd t))

/-- The run as an execution of the paper model. -/
def runExecution (A : Algo (Fin 1)) (c₀ : Config G (Fin 1) k) (dd : ℕ → Dir G) (hk : 0 < k) :
    Execution A c₀ where
  conf := runConf A c₀ dd
  active _ _ := true
  dir t := schedDir (runConf A c₀ dd t) (dd t)
  start := rfl
  step _ := rfl
  dir_range t i := by unfold schedDir; split_ifs <;> simp
  nonempty _ := ⟨⟨0, hk⟩, rfl⟩
  fair _ t := ⟨t, le_rfl, rfl⟩

/-- **A failing run of the occupancy model from the occupancy of the start refutes the
algorithm**: some FSYNC execution of the paper model does not explore the ring and
terminate. -/
theorem not_solves_of_failsFrom {A : Algo (Fin 1)} (hA : WellDefined A)
    {c₀ : Config G (Fin 1) k} (hk : 0 < k) (h : FailsFrom (tabOf A) (occN c₀)) :
    ¬ SolvesFSYNC A c₀ ExploresTerminating := by
  obtain ⟨p, h0, hs, hf⟩ := h
  choose dd hdd using hs
  let e := runExecution A c₀ dd hk
  have hocc : ∀ t, occN (e.conf t) = p t := by
    intro t
    induction t with
    | zero => exact h0.symm
    | succ t ih =>
      change occN (stepS A (runConf A c₀ dd t) (fun _ => true)
        (schedDir (runConf A c₀ dd t) (dd t))) = _
      rw [occN_stepS hA, hdd t]
      change next (tabOf A) (occN (e.conf t)) (dd t) = _
      rw [ih]
  intro hsol
  have he := hsol e (fun _ _ => rfl)
  rcases hf with hn | ⟨x, hx⟩
  · obtain ⟨t₀, ht₀⟩ := he.2
    exact hn t₀ (by rw [← hocc]; exact terminal_of_noEnabled hA (ht₀ t₀ le_rfl))
  · obtain ⟨t, i, hi⟩ := he.1 x
    have := pos_of_mem (e.conf t) i
    rw [hi, hocc, hx] at this
    exact absurd this (lt_irrefl 0)

end MobilityMatters.Survey.ExplorationLuminous.Datta2013LowerBridge


/-!
# A checker of failure certificates on the ring of eight nodes (lemma file)

Lemma file of the lower bound [Datta2013Local] Theorem 3.2 on `ring-oblivious-fsync-stop`.
A configuration of the occupancy model (`Datta2013LowerModel.lean`) on `ZMod 8` is coded by a
natural number, four bits per node (`oc c x`, `occOf`); a round of the model is computed on the
codes (`stepN`), the rule table being known only on a list of entries (`PTab`, `look`).

A **certificate** (`Cert`) is a decision tree over the entries of the rule table: a node fixes
the action of one view `(l, o, r)` (one subtree per possible action); a leaf is a failing run
with the entries fixed so far:

* `cyc pre loop a f`: the run along `pre` reaches `q`, the run along `loop` returns from `q` to
  the image of `q` by the symmetry `(a, f)`, and no configuration before a round is terminal
  (the replay principle, `neverTerm_loop`);
* `term ds x`: the run along `ds` reaches a terminal configuration and node `x` is never
  occupied (`failsFrom_term`).

`check` decides a certificate; `check_sound`: if it accepts, every well-defined table that agrees
with the entries fixed so far has a failing run from the start.  The certificates themselves are
checked by `decide +kernel` in `Datta2013LowerData.lean`.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.Datta2013LowerCheck

open MobilityMatters.Survey.ExplorationLuminous.Datta2013LowerModel

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

/-! ## Codes of configurations -/

/-- The number of robots on node `x` (`x < 8`) of the configuration coded by `c`. -/
def oc (c x : ℕ) : ℕ := c / 16 ^ x % 16

/-- The left neighbour of a node of the ring of eight nodes. -/
def lft (x : ℕ) : ℕ := (x + 7) % 8

/-- The right neighbour. -/
def rgt (x : ℕ) : ℕ := (x + 1) % 8

/-- The code of the values of `f` on `0, …, 7`. -/
def enc (f : ℕ → ℕ) : ℕ :=
  f 0 + 16 * (f 1 + 16 * (f 2 + 16 * (f 3 + 16 * (f 4 + 16 * (f 5 + 16 * (f 6 + 16 * f 7))))))

lemma oc_enc (f : ℕ → ℕ) (hf : ∀ i < 8, f i < 16) (i : ℕ) (hi : i < 8) : oc (enc f) i = f i := by
  have h0 := hf 0 (by norm_num); have h1 := hf 1 (by norm_num); have h2 := hf 2 (by norm_num)
  have h3 := hf 3 (by norm_num); have h4 := hf 4 (by norm_num); have h5 := hf 5 (by norm_num)
  have h6 := hf 6 (by norm_num); have h7 := hf 7 (by norm_num)
  unfold oc enc
  interval_cases i <;> norm_num <;> omega

/-- The configuration coded by `c`, on `ZMod 8`. -/
def occOf (c : ℕ) : Occ (ZMod 8) := fun x => oc c x.val

/-- The choices coded by the mask `m`: the robots of node `x` go to `x + 1` when bit `x` is
set. -/
def dirOf (m : ℕ) : Dir (ZMod 8) := fun x => m.testBit x.val

lemma val_nbrs : ∀ x : ZMod 8, (x - 1).val = lft x.val ∧ (x + 1).val = rgt x.val := by
  decide

lemma val_lt (x : ZMod 8) : x.val < 8 := ZMod.val_lt x

/-! ## Rounds on codes -/

/-- A partial rule table: a list of entries `((l, o, r), action)`. -/
abbrev PTab := List ((ℕ × ℕ × ℕ) × Act)

/-- The entry of a view in the list. -/
def look1 : PTab → ℕ → ℕ → ℕ → Option Act
  | [], _, _, _ => none
  | ((l', o', r'), a) :: P, l, o, r =>
    if (l' == l && o' == o && r' == r) = true then some a else look1 P l o r

/-- The action of a view, read in the orientation in which it is listed. -/
def look (P : PTab) (l o r : ℕ) : Option Act :=
  if l ≤ r then look1 P l o r else (look1 P r o l).map Act.mirror

/-- The table of the listed entries (`N` elsewhere). -/
def Tk (P : PTab) : Tab := fun l o r => (look P l o r).getD .N

/-- The action of node `x` of the configuration coded by `c`. -/
def aN (T : Tab) (c x : ℕ) : Act := T (oc c (lft x)) (oc c x) (oc c (rgt x))

/-- The displacement of node `x`. -/
def mvN (T : Tab) (c m x : ℕ) : Mv := disp (aN T c x) (m.testBit x)

/-- The number of robots on node `y` after the round. -/
def nvN (T : Tab) (c m y : ℕ) : ℕ :=
  (if mvN T c m (lft y) = .plus then oc c (lft y) else 0) +
    (if mvN T c m y = .stay then oc c y else 0) +
    (if mvN T c m (rgt y) = .minus then oc c (rgt y) else 0)

/-- **One round on codes.** -/
def stepN (T : Tab) (c m : ℕ) : ℕ := enc (nvN T c m)

/-- The nodes of the ring. -/
def pts8 : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7]

/-- Every occupied node has a listed view. -/
def viewsOk (P : PTab) (c : ℕ) : Bool :=
  pts8.all fun x => oc c x == 0 || (look P (oc c (lft x)) (oc c x) (oc c (rgt x))).isSome

/-- A listed action other than `N`. -/
def isActive : Option Act → Bool
  | some .N => false
  | some _ => true
  | Option.none => false

/-- Some occupied node has a listed action other than `N`. -/
def nonTerm (P : PTab) (c : ℕ) : Bool :=
  pts8.any fun x => oc c x != 0 && isActive (look P (oc c (lft x)) (oc c x) (oc c (rgt x)))

/-- Every occupied node has the listed action `N`. -/
def isTerm (P : PTab) (c : ℕ) : Bool :=
  pts8.all fun x => oc c x == 0 || look P (oc c (lft x)) (oc c x) (oc c (rgt x)) == some .N

/-- Evaluate a code before going on (the kernel would otherwise recompute it). -/
def force {α : Type} (a : ℕ) (k : ℕ → α) : α :=
  match a with
  | 0 => k 0
  | n + 1 => k (n + 1)

lemma force_eq {α : Type} (a : ℕ) (k : ℕ → α) : force a k = k a := by
  cases a <;> rfl

/-- The run along a list of masks through non-terminal configurations with listed views. -/
def runNT (P : PTab) : ℕ → List ℕ → Option ℕ
  | c, [] => some c
  | c, m :: ms =>
    if (viewsOk P c && nonTerm P c) = true then force (stepN (Tk P) c m) (fun c' => runNT P c' ms)
    else none

/-- The run along a list of masks ends in a terminal configuration, node `x` never occupied. -/
def runTerm (P : PTab) (x : ℕ) : ℕ → List ℕ → Bool
  | c, [] => viewsOk P c && isTerm P c && oc c x == 0
  | c, m :: ms => viewsOk P c && oc c x == 0 && force (stepN (Tk P) c m) (fun c' => runTerm P x c' ms)

/-- The inverse image of node `y` by the symmetry `(a, f)`. -/
def ginvN (a : ℕ) (f : Bool) (y : ℕ) : ℕ := if f then (a + 8 - y) % 8 else (y + 8 - a) % 8

/-- The image of a configuration by the symmetry `(a, f)`. -/
def symN (a : ℕ) (f : Bool) (c : ℕ) : ℕ := enc fun y => oc c (ginvN a f y)

/-- A **certificate**: a decision tree over the rule entries with failing runs at the leaves. -/
inductive Cert where
  | node (l o r : ℕ) (cN cS cL cR cE : Cert)
  | cyc (pre loop : List ℕ) (a : ℕ) (f : Bool)
  | term (ds : List ℕ) (x : ℕ)
  | none

/-- **The checker.** -/
def check (P : PTab) (c₀ : ℕ) : Cert → Bool
  | .node l o r cN cS cL cR cE =>
    check (((l, o, r), .N) :: P) c₀ cN && check (((l, o, r), .S) :: P) c₀ cS &&
      (l == r || (check (((l, o, r), .L) :: P) c₀ cL && check (((l, o, r), .R) :: P) c₀ cR)) &&
      check (((l, o, r), .E) :: P) c₀ cE
  | .cyc pre loop a f =>
    decide (a < 8) && !loop.isEmpty &&
      match runNT P c₀ pre with
      | Option.none => false
      | some q =>
        match runNT P q loop with
        | Option.none => false
        | some q' => q' == symN a f q
  | .term ds x => decide (x < 8) && runTerm P x c₀ ds
  | .none => false

/-! ## Soundness -/

/-- The table agrees with the listed entries. -/
def Agree (T : Tab) (P : PTab) : Prop := ∀ e ∈ P, T e.1.1 e.1.2.1 e.1.2.2 = e.2

lemma look1_mem {P : PTab} {l o r : ℕ} {a : Act} (h : look1 P l o r = some a) :
    ((l, o, r), a) ∈ P := by
  induction P with
  | nil => simp [look1] at h
  | cons e P ih =>
    obtain ⟨⟨l', o', r'⟩, b⟩ := e
    simp only [look1] at h
    split_ifs at h with hc
    · simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
      cases h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

lemma look_sound {T : Tab} (hT : T.WD) {P : PTab} (hP : Agree T P) {l o r : ℕ} {a : Act}
    (h : look P l o r = some a) : T l o r = a := by
  unfold look at h
  split_ifs at h
  · exact hP _ (look1_mem h)
  · obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [hT.flip, hP _ (look1_mem hb)]

lemma aAt_occOf (T : Tab) (c : ℕ) (x : ZMod 8) : aAt T (occOf c) x = aN T c x.val := by
  unfold aAt aN occOf
  rw [(val_nbrs x).1, (val_nbrs x).2]

lemma next_occOf (T : Tab) (c m : ℕ) (y : ZMod 8) :
    next T (occOf c) (dirOf m) y = nvN T c m y.val := by
  unfold next nvN mvAt mvN dirOf
  simp only [aAt_occOf, occOf, (val_nbrs y).1, (val_nbrs y).2]

/-- The configuration has at most four robots. -/
def Inv (c : ℕ) : Prop := ∑ x, occOf c x ≤ 4

lemma natCast_val8 (i : ℕ) (hi : i < 8) : ((i : ZMod 8)).val = i := by
  rw [ZMod.val_natCast]; exact Nat.mod_eq_of_lt hi

lemma stepN_sound (T : Tab) {c : ℕ} (hc : Inv c) (m : ℕ) :
    occOf (stepN T c m) = next T (occOf c) (dirOf m) ∧ Inv (stepN T c m) := by
  have hbound : ∀ y, next T (occOf c) (dirOf m) y ≤ 4 := fun y =>
    le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ y))
      ((next_sum T (occOf c) (dirOf m)).le.trans hc)
  have hf : ∀ i < 8, nvN T c m i < 16 := by
    intro i hi
    have := hbound (i : ZMod 8)
    rw [next_occOf, natCast_val8 i hi] at this
    omega
  have heq : occOf (stepN T c m) = next T (occOf c) (dirOf m) := by
    funext y
    rw [next_occOf]
    exact oc_enc _ hf _ (val_lt y)
  refine ⟨heq, ?_⟩
  unfold Inv
  rw [heq, next_sum]
  exact hc

lemma viewsOk_sound {T : Tab} (hT : T.WD) {P : PTab} (hP : Agree T P) {c : ℕ}
    (h : viewsOk P c = true) (d : Dir (ZMod 8)) : next T (occOf c) d = next (Tk P) (occOf c) d := by
  refine next_congr d (fun x hx => ?_)
  rw [aAt_occOf, aAt_occOf]
  have hm : x.val ∈ pts8 := by
    have := val_lt x
    simp only [pts8, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have := List.all_eq_true.1 h _ hm
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  rcases this with h0 | hs
  · exact absurd h0 (Nat.pos_iff_ne_zero.1 hx)
  · obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 hs
    unfold aN Tk
    rw [ha, Option.getD_some, look_sound hT hP ha]

lemma mem_pts8 {x : ℕ} (hx : x ∈ pts8) : x < 8 := by
  simp only [pts8, List.mem_cons, List.not_mem_nil, or_false] at hx
  omega

lemma nonTerm_sound {T : Tab} (hT : T.WD) {P : PTab} (hP : Agree T P) {c : ℕ}
    (h : nonTerm P c = true) : ¬ Terminal T (occOf c) := by
  intro hterm
  obtain ⟨x, hx, hc⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hc
  obtain ⟨h0, hne⟩ := hc
  have hx8 := mem_pts8 hx
  have hpos : 0 < occOf c (x : ZMod 8) := by
    unfold occOf; rw [natCast_val8 x hx8]; omega
  have := hterm _ hpos
  rw [aAt_occOf, natCast_val8 x hx8] at this
  unfold aN at this
  cases hl : look P (oc c (lft x)) (oc c x) (oc c (rgt x)) with
  | none => rw [hl] at hne; exact absurd hne (by decide)
  | some a =>
    rw [look_sound hT hP hl] at this
    rw [hl, this] at hne
    exact absurd hne (by decide)

lemma isTerm_sound {T : Tab} (hT : T.WD) {P : PTab} (hP : Agree T P) {c : ℕ}
    (h : isTerm P c = true) : Terminal T (occOf c) := by
  intro x hx
  have hm : x.val ∈ pts8 := by
    have := val_lt x
    simp only [pts8, List.mem_cons, List.not_mem_nil, or_false]
    omega
  have := List.all_eq_true.1 h _ hm
  simp only [Bool.or_eq_true, beq_iff_eq] at this
  rcases this with h0 | hs
  · exact absurd h0 (Nat.pos_iff_ne_zero.1 hx)
  · rw [aAt_occOf]
    exact look_sound hT hP hs

lemma runNT_sound {T : Tab} (hT : T.WD) {P : PTab} (hP : Agree T P) :
    ∀ (ms : List ℕ) (c c' : ℕ), Inv c → runNT P c ms = some c' →
      occOf c' = walk T (occOf c) (ms.map dirOf) ms.length ∧
        AllNT T (occOf c) (ms.map dirOf) ∧ Inv c' := by
  intro ms
  induction ms with
  | nil =>
    intro c c' hc h
    simp only [runNT, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun t ht => absurd ht (by simp), hc⟩
  | cons m ms ih =>
    intro c c' hc h
    simp only [runNT] at h
    split_ifs at h with hok
    simp only [Bool.and_eq_true] at hok
    rw [force_eq] at h
    obtain ⟨hs, hinv⟩ := stepN_sound (Tk P) hc m
    obtain ⟨h1, h2, h3⟩ := ih _ _ hinv h
    have hnx : next T (occOf c) (dirOf m) = occOf (stepN (Tk P) c m) := by
      rw [hs, viewsOk_sound hT hP hok.1]
    refine ⟨?_, ?_, h3⟩
    · simp only [List.map_cons, List.length_cons, walk, hnx]
      exact h1
    · intro t ht
      cases t with
      | zero => exact nonTerm_sound hT hP hok.2
      | succ t =>
        simp only [List.map_cons, walk, hnx]
        exact h2 t (by simpa using ht)

lemma runTerm_sound {T : Tab} (hT : T.WD) {P : PTab} (hP : Agree T P) {x : ℕ} (hx : x < 8) :
    ∀ (ds : List ℕ) (c : ℕ), Inv c → runTerm P x c ds = true →
      Terminal T (walk T (occOf c) (ds.map dirOf) ds.length) ∧
        ∀ t ≤ ds.length, walk T (occOf c) (ds.map dirOf) t (x : ZMod 8) = 0 := by
  have hval : (x : ZMod 8).val = x := natCast_val8 x hx
  intro ds
  induction ds with
  | nil =>
    intro c hc h
    simp only [runTerm, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨_, ht⟩, h0⟩ := h
    refine ⟨isTerm_sound hT hP ht, fun t htl => ?_⟩
    have : t = 0 := by simpa using htl
    subst this
    simp only [walk, occOf, hval, h0]
  | cons m ds ih =>
    intro c hc h
    simp only [runTerm, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hok, h0⟩, hrest⟩ := h
    rw [force_eq] at hrest
    obtain ⟨hs, hinv⟩ := stepN_sound (Tk P) hc m
    obtain ⟨h1, h2⟩ := ih _ hinv hrest
    have hnx : next T (occOf c) (dirOf m) = occOf (stepN (Tk P) c m) := by
      rw [hs, viewsOk_sound hT hP hok]
    refine ⟨?_, fun t ht => ?_⟩
    · simp only [List.map_cons, List.length_cons, walk, hnx]
      exact h1
    · cases t with
      | zero => simp only [walk, occOf, hval, h0]
      | succ t =>
        simp only [List.map_cons, walk, hnx]
        exact h2 t (by simpa using ht)

lemma symN_sound (a : ℕ) (ha : a < 8) (f : Bool) (c : ℕ) :
    occOf (symN a f c) = (RingSym.mk ((a : ℕ) : ZMod 8) f).occ (occOf c) := by
  have key : ∀ a' : Fin 8, ∀ f' : Bool, ∀ y : ZMod 8, ginvN a' f' y.val =
      (if f' then (((a' : ℕ) : ZMod 8)) - y else y - ((a' : ℕ) : ZMod 8)).val := by
    decide
  funext y
  unfold symN occOf
  rw [oc_enc (fun y => oc c (ginvN a f y)) (fun i _ => Nat.mod_lt _ (by norm_num)) _ (val_lt y)]
  have := key ⟨a, ha⟩ f y
  simp only at this
  rw [this]
  rfl

/-- **The checker is sound.** -/
theorem check_sound {T : Tab} (hT : T.WD) :
    ∀ (cert : Cert) (P : PTab) (c₀ : ℕ), Agree T P → Inv c₀ → check P c₀ cert = true →
      FailsFrom T (occOf c₀) := by
  intro cert
  induction cert with
  | node l o r cN cS cL cR cE ihN ihS ihL ihR ihE =>
    intro P c₀ hP hc h
    simp only [check, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨hN, hS⟩, hLR⟩, hE⟩ := h
    have hcons : ∀ a, T l o r = a → Agree T (((l, o, r), a) :: P) := by
      intro a ha e he
      rcases List.mem_cons.1 he with rfl | he
      · exact ha
      · exact hP e he
    cases hv : T l o r with
    | N => exact ihN _ _ (hcons _ hv) hc hN
    | S => exact ihS _ _ (hcons _ hv) hc hS
    | E => exact ihE _ _ (hcons _ hv) hc hE
    | L =>
      rcases hLR with hlr | ⟨hL, _⟩
      · subst hlr
        have := hT l o l
        rw [hv] at this
        exact absurd this (by decide)
      · exact ihL _ _ (hcons _ hv) hc hL
    | R =>
      rcases hLR with hlr | ⟨_, hR⟩
      · subst hlr
        have := hT l o l
        rw [hv] at this
        exact absurd this (by decide)
      · exact ihR _ _ (hcons _ hv) hc hR
  | cyc pre loop a f =>
    intro P c₀ hP hc h
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.isEmpty_eq_false_iff] at h
    obtain ⟨⟨ha, hne⟩, hrun⟩ := h
    cases hq : runNT P c₀ pre with
    | none => simp [hq] at hrun
    | some q =>
      cases hq' : runNT P q loop with
      | none => simp [hq, hq'] at hrun
      | some q' =>
        have hqq : q' = symN a f q := by simpa [hq, hq'] using hrun
        obtain ⟨h1, h2, h3⟩ := runNT_sound hT hP pre c₀ q hc hq
        obtain ⟨h1', h2', _⟩ := runNT_sound hT hP loop q q' h3 hq'
        have hloop : NeverTerm T (occOf q) := by
          refine neverTerm_loop hT (RingSym.mk ((a : ℕ) : ZMod 8) f) (loop := loop.map dirOf)
            (by simpa using hne) h2' ?_
          rw [List.length_map, ← h1', hqq, symN_sound a ha]
        refine NeverTerm.failsFrom (neverTerm_prefix (pre := pre.map dirOf) h2 ?_)
        rw [List.length_map, ← h1]
        exact hloop
  | term ds x =>
    intro P c₀ hP hc h
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hx, hrun⟩ := h
    obtain ⟨h1, h2⟩ := runTerm_sound hT hP hx ds c₀ hc hrun
    exact failsFrom_term (ds := ds.map dirOf) (x : ZMod 8) (by simpa using h1)
      (fun t ht => h2 t (by simpa using ht))
  | none =>
    intro P c₀ _ _ h
    simp [check] at h

end MobilityMatters.Survey.ExplorationLuminous.Datta2013LowerCheck

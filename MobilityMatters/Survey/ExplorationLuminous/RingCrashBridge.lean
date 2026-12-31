module

public import MobilityMatters.Theorems.RingCrash
public import MobilityMatters.Survey.ExplorationLuminous.RingCrashAlg1

@[expose] public section

/-!
# From `Theorems/RingCrash.lean` to the paper's model with crashes (12 Nov 2026)

`Theorems/RingCrash.lean` (`proof/crash-colours.md`) proves that `f + 2` oblivious robots (one
colour) cannot explore a ring of `n ≥ 10 (f + 2)` nodes perpetually when `f` of them may crash.
Its model is its own: the algorithm `A o l r` reads the numbers of robots on its node and on the
neighbours it calls first and second, and may depend on `n`; the adversary crashes robots at
time 0 and orients every correct robot in every round.

This file carries the impossibility to the paper's model with crashes
(`Assemble/LuminousRingCrash.lean`, `CrashExec`): every well-defined rule table with **one**
colour (`Subsingleton Col`) gives a `RingCrash` algorithm (`toCrashAlgo`), and every round of a
`RingCrash` execution is a round of `CrashExec` with the scheduler's choice `s = d`
(`newPos_fst`; well-definedness turns the backward view into the mirrored forward one).  The
crashed robots crash at time 0, before *Compute* (`late = false`).  The node that the
`RingCrash` adversary never visits is visited by no robot at all, crashed or not.

**Result** (`crash_three_robots_need_two_colours`): in the model of `ring-fsync-perpetual-crash`
(`f = 1`), every algorithm of three robots that explores every ring uses at least two colours.
With row `_0` (three robots, five colours, `RingCrashAlg1`), the colour complexity of the open
question `open_ring_fsync_perpetual_crash_exploration_luminous_0` (exactly three robots) is
between 2 and 5 (`crash_open_bounds`).  The question itself stays open: by the rule of AGENTS.md
it counts only with an explicit value.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.RingCrashBridge

open MobilityMatters.Papers.Ooshita2022Ring
open MobilityMatters.Assemble.LuminousRing MobilityMatters.Assemble.LuminousRingCrash
open MobilityMatters.Theorems.RingOblivious (Act Algo)

/-! ## A. A one-colour rule table as a `RingCrash` algorithm -/

section translate

variable {Col : Type} [Subsingleton Col] (c0 : Col)

/-- The view of a robot with `o` robots on its node, `l` on its left and `r` on its right. -/
def vOf (o l r : ℕ) : View Col :=
  ⟨Multiset.replicate l c0, Multiset.replicate o c0, Multiset.replicate r c0, c0⟩

omit [Subsingleton Col] in
theorem vOf_rev (o l r : ℕ) : (vOf c0 o l r).rev = vOf c0 o r l := rfl

/-- The decision of the paper's rule, in the terms of `RingCrash` (the first neighbour is the
right one of the view). -/
def toAct : Option (Col × Move) → Act
  | some (_, .right) => .fst
  | some (_, .left) => .snd
  | some (_, .either) => .fst
  | _ => .stay

/-- **The `RingCrash` algorithm of a one-colour rule table**: on the view "`o` here, `l` on my
first neighbour, `r` on my second", do what the rule does on the view with `r` on the left and
`l` on the right. -/
def toCrashAlgo (A : MobilityMatters.Papers.Ooshita2022Ring.Algo Col) : Algo :=
  fun o l r => toAct (A (vOf c0 o r l))

variable {n k : ℕ}

theorem occ_eq (c : Config (ZMod n) Col k) (p : ZMod n) :
    occ c p = Multiset.replicate
      ((Finset.univ.filter fun i => (c i).1 = p).card) c0 := by
  have hcard : Multiset.card (occ c p) = (Finset.univ.filter fun i => (c i).1 = p).card := by
    unfold occ
    rw [Multiset.card_sum, Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> simp
  rw [← hcard]
  exact Multiset.eq_replicate_card.2 fun b _ => Subsingleton.elim b c0

/-- The positions of a configuration. -/
def posOf (c : Config (ZMod n) Col k) : Fin k → ZMod n := fun i => (c i).1

omit [Subsingleton Col] in
theorem cnt_eq {f : ℕ} (c : Config (ZMod n) Col (f + 2)) (p : ZMod n) :
    MobilityMatters.Theorems.RingCrash.cnt (posOf c) p =
      (Finset.univ.filter fun i => (c i).1 = p).card := rfl

theorem view_fwd {f : ℕ} (c : Config (ZMod n) Col (f + 2)) (i : Fin (f + 2)) :
    view c i .fwd = vOf c0
      (MobilityMatters.Theorems.RingCrash.cnt (posOf c) (c i).1)
      (MobilityMatters.Theorems.RingCrash.cnt (posOf c) ((c i).1 - 1))
      (MobilityMatters.Theorems.RingCrash.cnt (posOf c) ((c i).1 + 1)) := by
  simp only [view, leftNode, rightNode, vOf, cnt_eq, ← occ_eq]
  rw [Subsingleton.elim (c i).2 c0]

/-- **One round of a correct robot is the same in both models**, with the scheduler's choice
`s = d` for the movement `← ∨ →`. -/
theorem newPos_fst {f : ℕ} (A : MobilityMatters.Papers.Ooshita2022Ring.Algo Col)
    (hA : WellDefined A) (c : Config (ZMod n) Col (f + 2)) (i : Fin (f + 2)) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (hn : 3 ≤ n) :
    (newPos A c i s).1 =
      MobilityMatters.Theorems.RingCrash.target (toCrashAlgo c0 A) (posOf c) i (s : ZMod n) := by
  have hrev : view c i .bwd = (view c i .fwd).rev := rfl
  set x := (c i).1 with hx
  set o := MobilityMatters.Theorems.RingCrash.cnt (posOf c) x
  set L := MobilityMatters.Theorems.RingCrash.cnt (posOf c) (x - 1)
  set R := MobilityMatters.Theorems.RingCrash.cnt (posOf c) (x + 1)
  have hv : view c i .fwd = vOf c0 o L R := view_fwd c0 c i
  have hpos : posOf c i = x := rfl
  have hne : ((-1 : ℤ) : ZMod n) ≠ ((1 : ℤ) : ZMod n) := by
    intro h
    have := (ZMod.intCast_eq_intCast_iff_dvd_sub (-1) 1 n).1 h
    have h2 : ((n : ℤ)) ∣ 2 := by simpa using this
    have := Int.le_of_dvd (by norm_num) h2
    omega
  unfold MobilityMatters.Theorems.RingCrash.target toCrashAlgo
  rw [hpos]
  rcases hs with rfl | rfl
  · -- `d = 1`: the first neighbour is the right one
    have h1 : x + ((1 : ℤ) : ZMod n) = x + 1 := by simp
    have h2 : x - ((1 : ℤ) : ZMod n) = x - 1 := by simp
    rw [h1, h2]
    unfold newPos act
    rw [hv]
    rcases hA0 : A (vOf c0 o L R) with _ | ⟨col, m⟩
    · have : A (vOf c0 o L R).rev = none := by rw [hA, hA0]; rfl
      simp only [hrev, hv, this, Option.map_none, toAct]
      rfl
    · cases m <;> simp [toAct, target, leftNode, rightNode] <;> rfl
  · -- `d = -1`: the first neighbour is the left one, the view is the reversed one
    have h1 : x + ((-1 : ℤ) : ZMod n) = x - 1 := by push_cast; ring
    have h2 : x - ((-1 : ℤ) : ZMod n) = x + 1 := by push_cast; ring
    rw [h1, h2]
    have hr : A (vOf c0 o R L) = (A (vOf c0 o L R)).map mirrorAct := by
      rw [← vOf_rev, hA]
    rw [hr]
    unfold newPos act
    rw [hv]
    rcases hA0 : A (vOf c0 o L R) with _ | ⟨col, m⟩
    · have : A (vOf c0 o L R).rev = none := by rw [hA, hA0]; rfl
      simp only [hrev, hv, this, Option.map_none, toAct]
      rfl
    · cases m <;> simp [toAct, target, leftNode, rightNode, mirrorAct, Move.mirror] <;> rfl

end translate

/-! ## B. A `RingCrash` execution is a `CrashExec` -/

section exec

variable {Col : Type} [Subsingleton Col] (c0 : Col) {n f : ℕ}

/-- **Every `RingCrash` execution of the translated algorithm is an execution of the paper's
model with crashes** (the crashed robots crash at time 0, before *Compute*), whose robots stand
where the robots of the `RingCrash` execution stand. -/
theorem crashExec_of (hn : 3 ≤ n) (A : MobilityMatters.Papers.Ooshita2022Ring.Algo Col)
    (hA : WellDefined A) (c₀ : Config (ZMod n) Col (f + 2)) {C : Finset (Fin (f + 2))}
    (hC : C.card ≤ f)
    (e : MobilityMatters.Theorems.RingCrash.Execution (toCrashAlgo c0 A) C (posOf c₀)) :
    ∃ e' : CrashExec (G := ZMod n) A c₀ f, ∀ t i, (e'.conf t i).1 = e.conf t i := by
  classical
  let conf : ℕ → Config (ZMod n) Col (f + 2) := fun t i => (e.conf t i, c0)
  have hconf : ∀ t, posOf (conf t) = e.conf t := fun t => rfl
  let dir : ℕ → Fin (f + 2) → ℤ := fun t i =>
    if e.conf (t + 1) i =
      MobilityMatters.Theorems.RingCrash.target (toCrashAlgo c0 A) (e.conf t) i 1 then 1 else -1
  have hdir_def : ∀ t i, dir t i = if e.conf (t + 1) i =
      MobilityMatters.Theorems.RingCrash.target (toCrashAlgo c0 A) (e.conf t) i 1 then 1 else -1 :=
    fun _ _ => rfl
  have hdir_range : ∀ t i, dir t i = 1 ∨ dir t i = -1 := fun t i => by
    rw [hdir_def]; split_ifs <;> simp
  refine ⟨{
      conf := conf
      dir := dir
      crashed := C
      crashAt := fun _ => 0
      late := fun _ => false
      start := ?_
      budget := hC
      dir_range := ?_
      step := ?_ }, fun t i => rfl⟩
  · funext i
    show (e.conf 0 i, c0) = c₀ i
    rw [e.start]
    exact Prod.ext rfl (Subsingleton.elim _ _)
  · exact hdir_range
  · intro t i
    obtain ⟨hcr, hlive⟩ := e.step t i
    by_cases hi : i ∈ C
    · have hstay : conf (t + 1) i = conf t i := by
        show (e.conf (t + 1) i, c0) = (e.conf t i, c0)
        rw [hcr hi]
      by_cases ht : 0 < t
      · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hi, ht⟩)]; exact hstay
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => ht h.2)),
          ite_eq_left_of_eq_true _ _ (eq_true ⟨hi, by omega⟩)]
        simpa using hstay
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hi h.1)),
        ite_eq_right_of_eq_false _ _ (eq_false (fun h => hi h.1))]
      obtain ⟨d, hd, he⟩ := hlive hi
      refine Prod.ext ?_ (Subsingleton.elim _ _)
      rw [newPos_fst c0 A hA (conf t) i (dir t i) (hdir_range t i) hn, hconf]
      show e.conf (t + 1) i = _
      by_cases h1 : e.conf (t + 1) i =
          MobilityMatters.Theorems.RingCrash.target (toCrashAlgo c0 A) (e.conf t) i 1
      · have : dir t i = 1 := by simp [hdir_def, h1]
        rw [this, h1]; simp
      · have : dir t i = -1 := by simp [hdir_def, h1]
        rw [this]
        rcases hd with rfl | rfl
        · exact absurd he h1
        · rw [he]; simp

include c0 in
/-- **`f + 2` robots with one colour do not explore a ring of `10 (f + 2)` nodes or more
perpetually** in the paper's model with up to `f` crashes. -/
theorem one_colour_not_live (hn : 10 * (f + 2) ≤ n)
    (A : MobilityMatters.Papers.Ooshita2022Ring.Algo Col) (hA : WellDefined A)
    (c₀ : Config (ZMod n) Col (f + 2)) :
    ∃ e : CrashExec (G := ZMod n) A c₀ f, ¬ ExploresPerpetuallyLive e := by
  obtain ⟨C, hC, e, x, hx⟩ :=
    MobilityMatters.Theorems.RingCrash.exists_execution_missing_node f hn (toCrashAlgo c0 A)
      (posOf c₀)
  obtain ⟨e', he'⟩ := crashExec_of c0 (by omega) A hA c₀ hC e
  refine ⟨e', fun h => ?_⟩
  obtain ⟨t, -, i, -, hi⟩ := h x 0
  exact hx t i (by rw [← he' t i]; exact hi)

end exec

/-! ## C. The model of `ring-fsync-perpetual-crash` -/

/-- The ring of thirty nodes, `10 (f + 2)` for `f = 1`. -/
def ring30 : {n : ℕ // 3 ≤ n} := ⟨30, by norm_num⟩

/-- **Three robots with one colour do not explore the ring of thirty nodes perpetually when one
robot may crash.** -/
theorem one_colour_fails (alg : RingAlgo) (h3 : alg.robots = 3) (h1 : alg.colours = 1) :
    ¬ SolvesPerpCrash 1 alg 30 := by
  obtain ⟨colours, robots, hpos, rule, well, start⟩ := alg
  simp only at h3 h1
  subst h3 h1
  intro hs
  obtain ⟨e, he⟩ := one_colour_not_live (f := 1) (Col := Fin 1) 0 (by norm_num) rule well
    (start 30)
  exact he (hs e)

/-- **Every algorithm of three robots that explores every ring perpetually with one crash uses
at least two colours** (`Theorems/RingCrash.lean`, carried to the paper's model). -/
theorem crash_three_robots_need_two_colours (alg : RingAlgo) (h3 : alg.robots = 3)
    (hs : SolvesPerpCrash 1 alg 30) : 2 ≤ alg.colours := by
  by_contra hlt
  interval_cases hc : alg.colours
  · -- no colour at all: a start cannot colour the robots
    have := (alg.start 3 ⟨0, by rw [h3]; norm_num⟩).2
    rw [hc] at this
    exact this.elim0
  · exact one_colour_fails alg h3 hc hs

open MobilityMatters.Formalization

/-- **The bounds `2 ≤ c ≤ 5` on the open question of `ring-fsync-perpetual-crash`** (exactly
three robots, `f = 1`): the upper half of `ColourComplexityIsT M 5 (Bound.exact 3)` (row `_0`'s
algorithm, three robots and five colours) and the lower half of
`ColourComplexityIsT M 2 (Bound.exact 3)`.  The question asks for the exact value; it stays
open. -/
theorem crash_open_bounds :
    ClaimT Models.model_ring_fsync_perpetual_crash (Bound.exact 3) (Bound.atMost (fun _ => 5))
        .finite .finite ∧
      ∀ (alg : Models.model_ring_fsync_perpetual_crash.Algo) (C : ℕ),
        (∃ w, Covers Models.model_ring_fsync_perpetual_crash (Bound.exact 3) C alg w) →
        (∀ w, Covers Models.model_ring_fsync_perpetual_crash (Bound.exact 3) C alg w →
          Models.model_ring_fsync_perpetual_crash.Solves alg w) →
        ∃ w, Covers Models.model_ring_fsync_perpetual_crash (Bound.exact 3) C alg w ∧
          2 ≤ Models.model_ring_fsync_perpetual_crash.coloursAt alg w := by
  refine ⟨⟨RingCrashAlg1.alg, 0, ?_⟩, ?_⟩
  · exact ⟨⟨RingCrashAlg1.ring6, trivial, rfl⟩, fun _ _ => le_rfl, trivial, trivial,
      fun w _ => RingCrashAlg1.alg_solves w.2⟩
  · intro alg C ⟨w, hw⟩ hsol
    refine ⟨ring30, ⟨trivial, hw.2⟩, ?_⟩
    exact crash_three_robots_need_two_colours alg hw.2 (hsol ring30 ⟨trivial, hw.2⟩)

end MobilityMatters.Survey.ExplorationLuminous.RingCrashBridge
#print axioms MobilityMatters.Survey.ExplorationLuminous.RingCrashBridge.crash_open_bounds
#print axioms MobilityMatters.Survey.ExplorationLuminous.RingCrashBridge.one_colour_not_live

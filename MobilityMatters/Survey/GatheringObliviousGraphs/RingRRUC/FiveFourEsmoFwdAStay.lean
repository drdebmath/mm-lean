module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# The 5-ring with one hole, endpoints stay, inner robots step out: I' fwd, pair robots step away, isolated robot stays

Navarra2025Oblivious, Corollary III.1 (pp. 5–6) → `fiveFour_esmoFwdAStay` → PROVED (CONDITIONAL: the move
hypotheses of this case).
Proof piece of hub task #1397 (`fiveFour_endStayMiddleOut`, the 5-ring with one hole, endpoint view
`hole at -1` stays, inner view `hole at -2` steps back to its nearer endpoint), under no multiplicity
detection and round robin.  The other-orientation inner view moves to the nearer endpoint; the pair views step away from the partner and the isolated view stays.

**The adversary** is order-free (any round-robin order works, here `rrSchedule`).  Its invariant set:
relative to some empty node `y`, the occupied nodes are `y ± 1` and at least one of `y ± 2` (four
occupied nodes with hole `y`, or three occupied nodes with the non-adjacent holes `y`, `y ± 2`).  An
endpoint robot of the four-node configuration takes the frame with the hole behind it and stays; an
inner robot steps to its nearer endpoint; a robot of the pair steps away from its partner (into the hole
between the pair and the isolated robot); the isolated robot stays.  Each of these keeps the invariant,
whatever the multiplicities (`fwdAStay_abstract`, a finite check by `decide` over the occupancy pattern,
the robot's offset, the frame and whether another robot shares its node).  Three occupied nodes are
never gathered.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The occupancy pattern relative to the hole `y`: `y ± 1` always, `y + 2` if `b2`, `y - 2` if `bm`. -/
def fasPat (b2 bm : Bool) (a : ZMod 5) : Bool :=
  decide (a = 1) || decide (a = -1) || (decide (a = 2) && b2) || (decide (a = -2) && bm)

/-- The occupancy after the robot at offset `a0` moves to offset `d`; `m`: another robot stays at `a0`. -/
def fasNew (b2 bm m : Bool) (a0 d a : ZMod 5) : Bool :=
  decide (a = d) || (!decide (a = a0) && fasPat b2 bm a) || (decide (a = a0) && m)

/-- An occupancy (relative to some origin) is in the invariant set. -/
abbrev fasInv (R : ZMod 5 → Bool) : Prop :=
  ∃ y : ZMod 5, ∃ b2 bm : Bool, (b2 || bm) = true ∧ ∀ a, R (y + a) = fasPat b2 bm a

/-- Moving the robot at offset `a0` to `d` keeps the invariant, whether or not its node empties. -/
abbrev fasGood (b2 bm : Bool) (a0 d : ZMod 5) : Prop :=
  ∀ m : Bool, fasInv (fasNew b2 bm m a0 d)

/-- The view of the robot at offset `a0` with orientation `o`, as an occupancy pattern. -/
def fasView (b2 bm : Bool) (a0 : ZMod 5) (o : Bool) (z : ZMod 5) : ℕ :=
  if fasPat b2 bm (a0 + sign o * z) then 1 else 0

/-- **The finite check**: every robot of an invariant configuration has a frame whose view is one of
the six fixed views, and the forced move keeps the invariant. -/
private theorem fwdAStay_abstract : ∀ b2 bm : Bool, (b2 || bm) = true → ∀ a0 : ZMod 5,
    fasPat b2 bm a0 = true → ∃ o : Bool,
      ((∀ z, fasView b2 bm a0 o z = if z = -1 then 0 else 1) ∧ fasGood b2 bm a0 (a0 + sign o * 0)) ∨
      ((∀ z, fasView b2 bm a0 o z = if z = -2 then 0 else 1) ∧
        fasGood b2 bm a0 (a0 + sign o * (-1))) ∨
      ((∀ z, fasView b2 bm a0 o z = if z = 2 then 0 else 1) ∧ fasGood b2 bm a0 (a0 + sign o * 1)) ∨
      ((∀ z, fasView b2 bm a0 o z = if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) ∧
        fasGood b2 bm a0 (a0 + sign o * (-1))) ∨
      ((∀ z, fasView b2 bm a0 o z = if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) ∧
        fasGood b2 bm a0 (a0 + sign o * 1)) ∨
      ((∀ z, fasView b2 bm a0 o z = if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ∧
        fasGood b2 bm a0 (a0 + sign o * 0)) := by
  decide

/-- The invariant on a configuration: relative to some empty node `y`, the occupancy is a pattern. -/
def fasInvC {k : ℕ} (c : Fin k → ZMod 5) : Prop :=
  ∃ y : ZMod 5, ∃ b2 bm : Bool, (b2 || bm) = true ∧
    ∀ a, (∃ i, c i = y + a) ↔ fasPat b2 bm a = true

/-- The view of a robot at `y + a0`, seen with orientation `o`, in the no-multiplicity-detection
case (`.none`), is the abstract pattern `fasView` computed from the same occupancy hypothesis
`hR`. That is, `hR` says that, relative to the origin `y`, a node `y + a` is occupied exactly when
`fasPat b2 bm a = true`; hence the capped count at each offset seen by the robot is `1` precisely
when `fasPat b2 bm (a0 + sign o * z) = true`, and `0` otherwise. -/
private theorem fas_view {k : ℕ} (c : Fin k → ZMod 5) (y : ZMod 5) (b2 bm : Bool)
    (hR : ∀ a, (∃ i, c i = y + a) ↔ fasPat b2 bm a = true) (a0 : ZMod 5) (o : Bool) :
    view .none c (y + a0) o = fasView b2 bm a0 o := by
  funext z
  have h := hR (a0 + sign o * z)
  rw [← add_assoc] at h
  simp only [view, cap, fasView]
  by_cases hz : fasPat b2 bm (a0 + sign o * z) = true
  · obtain ⟨i, hi⟩ := h.2 hz
    have hpos : 0 < count c (y + a0 + sign o * z) :=
      Finset.card_pos.mpr ⟨i, by simp [hi]⟩
    simp only [hz, ↓reduceIte]
    omega
  · have hzero : count c (y + a0 + sign o * z) = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      exact hz (h.1 ⟨i, (Finset.mem_filter.mp hi).2⟩)
    simp only [hz, hzero, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- Moving robot `j`, currently at `y + a0` by `hp`, to `y + d` changes the occupancy exactly as
`fasNew` predicts. The multiplicity flag is `decide (∃ i, i ≠ j ∧ c i = c j)`: whether another
robot also occupies `j`'s old node, so that node stays occupied when `j` leaves it. For an offset
`x` relative to `y`, the updated configuration occupies `y + x` iff `fasNew b2 bm` (with that flag)
at `a0`, `d` and `x` is `true`; the unchanged offsets are governed by `hR`. -/
private theorem fas_new {k : ℕ} (c : Fin k → ZMod 5) (y : ZMod 5) (b2 bm : Bool)
    (hR : ∀ a, (∃ i, c i = y + a) ↔ fasPat b2 bm a = true) (j : Fin k) (a0 d : ZMod 5)
    (hp : c j = y + a0) (x : ZMod 5) :
    (∃ i, Function.update c j (y + d) i = y + x) ↔
      fasNew b2 bm (decide (∃ i, i ≠ j ∧ c i = c j)) a0 d x = true := by
  have hupd : (∃ i, Function.update c j (y + d) i = y + x) ↔
      y + d = y + x ∨ ∃ i, i ≠ j ∧ c i = y + x := by
    constructor
    · rintro ⟨i, hi⟩
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self] at hi
        exact Or.inl hi
      · rw [Function.update_of_ne hij] at hi
        exact Or.inr ⟨i, hij, hi⟩
    · rintro (h | ⟨i, hij, hi⟩)
      · exact ⟨j, by rw [Function.update_self, h]⟩
      · exact ⟨i, by rw [Function.update_of_ne hij, hi]⟩
  rw [hupd]
  have hdx : y + d = y + x ↔ x = d := ⟨fun h => (add_left_cancel h).symm, fun h => by rw [h]⟩
  rw [hdx]
  by_cases hxa : x = a0
  · subst hxa
    rw [← hp]
    by_cases hxd : x = d <;> simp [fasNew, hxd]
  · have hother : (∃ i, i ≠ j ∧ c i = y + x) ↔ ∃ i, c i = y + x := by
      constructor
      · rintro ⟨i, _, hi⟩
        exact ⟨i, hi⟩
      · rintro ⟨i, hi⟩
        refine ⟨i, fun e => hxa ?_, hi⟩
        subst e
        exact add_left_cancel (hi.symm.trans hp)
    rw [hother, hR]
    by_cases hxd : x = d <;> simp [fasNew, hxd, hxa]

/-- One forced step preserves the invariant `fasInvC`. The hypothesis `hR` describes the current
occupancy relative to `y`, `hp` places robot `j` at `y + a0`, and
`hG : fasGood b2 bm a0 (a0 + sign o * δ)` says that moving that offset by `sign o * δ` keeps the
abstract invariant `fasInv` for every multiplicity flag. Applying `hG` to whether another robot
shares `j`'s node and rewriting with `fas_new` gives a new origin and pattern flags witnessing
`fasInvC` for `c` with `j` moved to `c j + sign o * δ`. -/
private theorem fas_finish {k : ℕ} (c : Fin k → ZMod 5) (y : ZMod 5) (b2 bm : Bool)
    (hR : ∀ a, (∃ i, c i = y + a) ↔ fasPat b2 bm a = true) (j : Fin k) (a0 : ZMod 5)
    (hp : c j = y + a0) (o : Bool) (δ : ZMod 5) (hG : fasGood b2 bm a0 (a0 + sign o * δ)) :
    fasInvC (Function.update c j (c j + sign o * δ)) := by
  obtain ⟨y', b2', bm', hb', hR'⟩ := hG (decide (∃ i, i ≠ j ∧ c i = c j))
  refine ⟨y + y', b2', bm', hb', fun a => ?_⟩
  have hd : c j + sign o * δ = y + (a0 + sign o * δ) := by rw [hp, add_assoc]
  rw [hd, add_assoc, fas_new c y b2 bm hR j a0 _ hp, hR']

/-- A single round-robin step preserves `fasInvC`, for any orientation chosen by the finite case
analysis. The six hypotheses `h0`, `h1`, `h2`, `hA1`, `hA2` and `hV` fix what `alg` does on ring
size `5` for the six views that `fwdAStay_abstract` can produce: the hole at `-1` stays, the hole
at `-2` moves `.bwd`, the hole at `2` moves `.fwd`, the two pair views move `.bwd` and `.fwd`
respectively, and the isolated view stays. Given `hc : fasInvC c`, the robot `j`'s offset
`c j - y` is occupied, so `fwdAStay_abstract` supplies an orientation `o` whose view is one of the
six and whose forced move keeps the abstract invariant; `fas_finish` then lifts that to
`fasInvC` for the configuration updated by `dest .none alg c o j`. -/
private theorem fas_step (alg : RingProgram)
    (h0 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move 5 (fun z => if z = -2 then 0 else 1) = .bwd)
    (h2 : alg.move 5 (fun z => if z = 2 then 0 else 1) = .fwd)
    (hA1 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd)
    (hA2 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hV : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay)
    (c : Fin alg.robots → ZMod 5) (j : Fin alg.robots) (hc : fasInvC c) :
    ∃ o, fasInvC (Function.update c j (dest .none alg c o j)) := by
  obtain ⟨y, b2, bm, hb, hR⟩ := hc
  have hp : c j = y + (c j - y) := by abel
  have ha0 : fasPat b2 bm (c j - y) = true := (hR _).1 ⟨j, hp⟩
  obtain ⟨o, hcase⟩ := fwdAStay_abstract b2 bm hb (c j - y) ha0
  refine ⟨o, ?_⟩
  have hview : view .none c (c j) o = fasView b2 bm (c j - y) o := by
    have := fas_view c y b2 bm hR (c j - y) o
    rwa [← hp] at this
  have fin (f : ZMod 5 → ℕ) (mv : Move) (δ : ZMod 5) (hf : ∀ z, fasView b2 bm (c j - y) o z = f z)
      (hmv : alg.move 5 f = mv) (hδ : (mv.delta : ZMod 5) = δ)
      (hG : fasGood b2 bm (c j - y) (c j - y + sign o * δ)) :
      fasInvC (Function.update c j (dest .none alg c o j)) := by
    have hd : dest .none alg c o j = c j + sign o * δ := by
      have hfv : view .none c (c j) o = f := hview.trans (funext hf)
      simp only [dest, hfv, hmv, hδ]
    rw [hd]
    exact fas_finish c y b2 bm hR j _ hp o δ hG
  rcases hcase with ⟨hf, hG⟩ | ⟨hf, hG⟩ | ⟨hf, hG⟩ | ⟨hf, hG⟩ | ⟨hf, hG⟩ | ⟨hf, hG⟩
  · exact fin _ _ _ hf h0 rfl hG
  · exact fin _ _ _ hf h1 rfl hG
  · exact fin _ _ _ hf h2 rfl hG
  · exact fin _ _ _ hf hA1 rfl hG
  · exact fin _ _ _ hf hA2 rfl hG
  · exact fin _ _ _ hf hV rfl hG

/-- A configuration satisfying the invariant `fasInvC` is never gathered. Indeed, `hR` applied at
offsets `1` and `-1` yields robots at `y + 1` and `y - 1`, since `fasPat b2 bm` is `true` at both
offsets for every choice of `b2` and `bm`; those two nodes are distinct, so the positions cannot
all be equal. -/
private theorem fas_not_gathered {k : ℕ} (c : Fin k → ZMod 5) (hc : fasInvC c) : ¬ Gathered c := by
  intro hg
  obtain ⟨y, b2, bm, _, hR⟩ := hc
  obtain ⟨i, hi⟩ := (hR 1).2 (by cases b2 <;> cases bm <;> decide)
  obtain ⟨l, hl⟩ := (hR (-1)).2 (by cases b2 <;> cases bm <;> decide)
  have h := hg i l
  rw [hi, hl] at h
  exact absurd (add_left_cancel h) (by decide)

/-- The other-orientation inner view moves to the nearer endpoint; the pair views step away from the partner and the isolated view stays. -/
theorem fiveFour_esmoFwdAStay (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hk : 5 ≤ alg.robots) (hng : ¬ Gathered (w.start alg.robots))
    (hc : ∃ y : ZMod w.n, (∀ j, w.start alg.robots j ≠ y) ∧ ∀ x, x ≠ y → ∃ j, w.start alg.robots j = x)
    (h0 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move w.n (fun z => if z = -2 then 0 else 1) = .bwd)
    (h2 : alg.move w.n (fun z => if z = 2 then 0 else 1) = .fwd)
    (hA1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd)
    (hA2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hV : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  rcases w with ⟨n, hn, s⟩
  change n = 5 at h5
  subst n
  obtain ⟨y, hy, hcov⟩ := hc
  have hstart : fasInvC (s alg.robots) := by
    refine ⟨y, true, true, rfl, fun a => ?_⟩
    have hpat : fasPat true true a = true ↔ a ≠ 0 := by
      revert a
      decide
    rw [hpat]
    constructor
    · rintro ⟨i, hi⟩ ha
      subst ha
      exact hy i (by rw [add_zero] at hi; exact hi)
    · intro ha
      exact hcov _ (fun h => ha (add_left_cancel (h.trans (add_zero y).symm)))
  have hk0 : 0 < alg.robots := by omega
  let active := rrSchedule alg.robots hk0
  let index : ℕ → Fin alg.robots := fun t => ⟨t % alg.robots, Nat.mod_lt t hk0⟩
  let orient (c : Fin alg.robots → ZMod 5) (j : Fin alg.robots) : Bool :=
    if h : fasInvC c then Classical.choose (fas_step alg h0 h1 h2 hA1 hA2 hV c j h) else true
  let pos : ℕ → Fin alg.robots → ZMod 5 :=
    Nat.rec (s alg.robots) (fun t c =>
      Function.update c (index t) (dest .none alg c (orient c (index t)) (index t)))
  have hpos (t : ℕ) : pos (t + 1) = Function.update (pos t) (index t)
      (dest .none alg (pos t) (orient (pos t) (index t)) (index t)) := rfl
  have hinv : ∀ t, fasInvC (pos t) := by
    intro t
    induction t with
    | zero => exact hstart
    | succ t ih =>
      rw [hpos]
      simp only [orient, dite_eq_left ih]
      exact Classical.choose_spec (fas_step alg h0 h1 h2 hA1 hA2 hV (pos t) (index t) ih)
  have hact (t : ℕ) (j : Fin alg.robots) : j ∈ active t ↔ j = index t :=
    Set.mem_singleton_iff
  have hrr : RoundRobin active := by
    refine ⟨Equiv.refl _, fun t j ht => ?_⟩
    change ({index t} : Set (Fin alg.robots)) = {j}
    rw [show index t = j from Fin.ext ht]
  refine ⟨{
    pos := pos
    active := active
    orient := fun t => orient (pos t)
    start := rfl
    step_active := ?_
    step_idle := ?_
    sched := by
      rw [hs, ho]
      exact ⟨⟨fun t => ⟨index t, rfl⟩, rrSchedule_fair _ hk0⟩, hrr⟩ }, ?_⟩
  · intro t j hj
    have hj' := (hact t j).1 hj
    subst j
    rw [hpos, Function.update_self, hm]
  · intro t j hj
    rw [hpos, Function.update_of_ne (fun e => hj ((hact t j).2 e))]
  · exact not_gathers_of_forall (fun t => fas_not_gathered _ (hinv t))

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

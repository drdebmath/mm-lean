module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# The 5-ring with one hole, endpoints stay and inner nodes move inward

| Source | Lean | Status |
|---|---|---|
| Navarra2025Oblivious, Corollary III.1 (pp. 5–6) | `fiveFour_esmiPairStayIsoStay` | PROVED (CONDITIONAL: the move hypotheses of this case) |

Case where pair and isolated robots can stay (piece of hub task #1396), under no multiplicity
detection and round robin.

**The adversary** is order-free (any round-robin order works, here `rrSchedule`).  Its invariant:
relative to some empty node `y`, the occupied nodes are `y ± 1` and a nonempty subset of `y ± 2`.
With four occupied nodes an endpoint robot takes the frame with the hole behind it and stays
(`h0`), and an inner robot takes the frame with the hole at `-2` and steps to the other inner node
(`h1`).  With three occupied nodes (a pair and an isolated robot) a pair robot takes the frame of
the pair view that stays (`P` or its reflection `Q`, `hstay`) and the isolated robot stays
(`hiso`).  Each move keeps the invariant whatever the multiplicities (`psi_abstract`, a finite
check by `decide`).  Configurations of the invariant are never gathered.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The occupancy pattern relative to the hole `y`: `y ± 1` always, `y + 2` if `b2`, `y - 2` if `bm`. -/
def psiPat (b2 bm : Bool) (a : ZMod 5) : Bool :=
  decide (a = 1) || decide (a = -1) || (decide (a = 2) && b2) || (decide (a = -2) && bm)

/-- The occupancy after the robot at offset `a0` moves to offset `d`; `m`: another robot stays at `a0`. -/
def psiNew (b2 bm m : Bool) (a0 d a : ZMod 5) : Bool :=
  decide (a = d) || (!decide (a = a0) && psiPat b2 bm a) || (decide (a = a0) && m)

/-- An occupancy (relative to some origin) is in the invariant set. -/
abbrev psiInv (R : ZMod 5 → Bool) : Prop :=
  ∃ y : ZMod 5, ∃ b2 bm : Bool, (b2 || bm) = true ∧ ∀ a, R (y + a) = psiPat b2 bm a

/-- Moving the robot at offset `a0` to `d` keeps the invariant, whether or not its node empties. -/
abbrev psiGood (b2 bm : Bool) (a0 d : ZMod 5) : Prop :=
  ∀ m : Bool, psiInv (psiNew b2 bm m a0 d)

/-- The view of the robot at offset `a0` with orientation `o`, as an occupancy pattern. -/
def psiView (b2 bm : Bool) (a0 : ZMod 5) (o : Bool) (z : ZMod 5) : ℕ :=
  if psiPat b2 bm (a0 + sign o * z) then 1 else 0

/-- **The finite check**: every robot of an invariant configuration has a frame whose view is one of
the fixed views (the pair view `P` when `q = false`, its reflection `Q` when `q = true`), and the
forced move keeps the invariant. -/
private theorem psi_abstract : ∀ q b2 bm : Bool, (b2 || bm) = true → ∀ a0 : ZMod 5,
    psiPat b2 bm a0 = true → ∃ o : Bool,
      ((∀ z, psiView b2 bm a0 o z = if z = -1 then 0 else 1) ∧ psiGood b2 bm a0 (a0 + sign o * 0)) ∨
      ((∀ z, psiView b2 bm a0 o z = if z = -2 then 0 else 1) ∧
        psiGood b2 bm a0 (a0 + sign o * 1)) ∨
      (q = false ∧ (∀ z, psiView b2 bm a0 o z = if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) ∧
        psiGood b2 bm a0 (a0 + sign o * 0)) ∨
      (q = true ∧ (∀ z, psiView b2 bm a0 o z = if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) ∧
        psiGood b2 bm a0 (a0 + sign o * 0)) ∨
      ((∀ z, psiView b2 bm a0 o z = if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ∧
        psiGood b2 bm a0 (a0 + sign o * 0)) := by
  intro q
  cases q <;> decide

/-- The invariant on a configuration: relative to some empty node `y`, the occupancy is a pattern. -/
def psiInvC {k : ℕ} (c : Fin k → ZMod 5) : Prop :=
  ∃ y : ZMod 5, ∃ b2 bm : Bool, (b2 || bm) = true ∧
    ∀ a, (∃ i, c i = y + a) ↔ psiPat b2 bm a = true

/-- The view of robot `j` at `y + a0` in orientation `o` under no multiplicity detection is the pattern view `psiView b2 bm a0 o` when occupancy relative to `y` is characterised by `hR`. Thus a capped count at `y + a0 + sign o * z` is `1` exactly when `psiPat b2 bm (a0 + sign o * z)` is `true`. -/
private theorem psi_view {k : ℕ} (c : Fin k → ZMod 5) (y : ZMod 5) (b2 bm : Bool)
    (hR : ∀ a, (∃ i, c i = y + a) ↔ psiPat b2 bm a = true) (a0 : ZMod 5) (o : Bool) :
    view .none c (y + a0) o = psiView b2 bm a0 o := by
  funext z
  have h := hR (a0 + sign o * z)
  rw [← add_assoc] at h
  simp only [view, cap, psiView]
  by_cases hz : psiPat b2 bm (a0 + sign o * z) = true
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

/-- Moving robot `j` from `y + a0` (given by `hp`) to `y + d` gives occupancy described by `psiNew b2 bm m a0 d`, where `m` records, via `decide (∃ i, i ≠ j ∧ c i = c j)`, whether another robot also occupies `c j` before the move, under the occupancy characterisation `hR`. The equivalence is for the target offset `x`. -/
private theorem psi_new {k : ℕ} (c : Fin k → ZMod 5) (y : ZMod 5) (b2 bm : Bool)
    (hR : ∀ a, (∃ i, c i = y + a) ↔ psiPat b2 bm a = true) (j : Fin k) (a0 d : ZMod 5)
    (hp : c j = y + a0) (x : ZMod 5) :
    (∃ i, Function.update c j (y + d) i = y + x) ↔
      psiNew b2 bm (decide (∃ i, i ≠ j ∧ c i = c j)) a0 d x = true := by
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
    by_cases hxd : x = d <;> simp [psiNew, hxd]
  · have hother : (∃ i, i ≠ j ∧ c i = y + x) ↔ ∃ i, c i = y + x := by
      constructor
      · rintro ⟨i, _, hi⟩
        exact ⟨i, hi⟩
      · rintro ⟨i, hi⟩
        refine ⟨i, fun e => hxa ?_, hi⟩
        subst e
        exact add_left_cancel (hi.symm.trans hp)
    rw [hother, hR]
    by_cases hxd : x = d <;> simp [psiNew, hxd, hxa]

/-- If `hG` says moving from offset `a0` to `a0 + sign o * δ` is `psiGood` (keeps `psiInv` for every multiplicity flag), then moving robot `j`, at `y + a0` by `hp`, by `sign o * δ` from `c j` preserves the configuration invariant `psiInvC`, under the occupancy characterisation `hR`. -/
private theorem psi_finish {k : ℕ} (c : Fin k → ZMod 5) (y : ZMod 5) (b2 bm : Bool)
    (hR : ∀ a, (∃ i, c i = y + a) ↔ psiPat b2 bm a = true) (j : Fin k) (a0 : ZMod 5)
    (hp : c j = y + a0) (o : Bool) (δ : ZMod 5) (hG : psiGood b2 bm a0 (a0 + sign o * δ)) :
    psiInvC (Function.update c j (c j + sign o * δ)) := by
  obtain ⟨y', b2', bm', hb', hR'⟩ := hG (decide (∃ i, i ≠ j ∧ c i = c j))
  refine ⟨y + y', b2', bm', hb', fun a => ?_⟩
  have hd : c j + sign o * δ = y + (a0 + sign o * δ) := by rw [hp, add_assoc]
  rw [hd, add_assoc, psi_new c y b2 bm hR j a0 _ hp, hR']

/-- One round-robin step preserves `psiInvC`. Given the move hypotheses `h0` (stay on the `-1` view), `h1` (forward on the `-2` view), `hP`/`hQ` (stay on the pair views `P`/`Q`, selected by `q`), and `hV` (stay on the isolated view), and `hc : psiInvC c`, some orientation `o` makes the destination `dest .none alg c o j` keep `psiInvC` after `Function.update c j`. -/
private theorem psi_step (alg : RingProgram) (q : Bool)
    (h0 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move 5 (fun z => if z = -2 then 0 else 1) = .fwd)
    (hP : q = false → alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay)
    (hQ : q = true → alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay)
    (hV : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay)
    (c : Fin alg.robots → ZMod 5) (j : Fin alg.robots) (hc : psiInvC c) :
    ∃ o, psiInvC (Function.update c j (dest .none alg c o j)) := by
  obtain ⟨y, b2, bm, hb, hR⟩ := hc
  have hp : c j = y + (c j - y) := by abel
  have ha0 : psiPat b2 bm (c j - y) = true := (hR _).1 ⟨j, hp⟩
  obtain ⟨o, hcase⟩ := psi_abstract q b2 bm hb (c j - y) ha0
  refine ⟨o, ?_⟩
  have hview : view .none c (c j) o = psiView b2 bm (c j - y) o := by
    have := psi_view c y b2 bm hR (c j - y) o
    rwa [← hp] at this
  have fin (f : ZMod 5 → ℕ) (mv : Move) (δ : ZMod 5) (hf : ∀ z, psiView b2 bm (c j - y) o z = f z)
      (hmv : alg.move 5 f = mv) (hδ : (mv.delta : ZMod 5) = δ)
      (hG : psiGood b2 bm (c j - y) (c j - y + sign o * δ)) :
      psiInvC (Function.update c j (dest .none alg c o j)) := by
    have hd : dest .none alg c o j = c j + sign o * δ := by
      have hfv : view .none c (c j) o = f := hview.trans (funext hf)
      simp only [dest, hfv, hmv, hδ]
    rw [hd]
    exact psi_finish c y b2 bm hR j _ hp o δ hG
  rcases hcase with ⟨hf, hG⟩ | ⟨hf, hG⟩ | ⟨hq, hf, hG⟩ | ⟨hq, hf, hG⟩ | ⟨hf, hG⟩
  · exact fin _ _ _ hf h0 rfl hG
  · exact fin _ _ _ hf h1 rfl hG
  · exact fin _ _ _ hf (hP hq) rfl hG
  · exact fin _ _ _ hf (hQ hq) rfl hG
  · exact fin _ _ _ hf hV rfl hG

/-- A configuration satisfying `psiInvC` is not gathered: relative to its hole `y`, both offsets `1` and `-1` are occupied, so robots occupy two distinct nodes `y + 1` and `y + -1`. -/
private theorem psi_not_gathered {k : ℕ} (c : Fin k → ZMod 5) (hc : psiInvC c) : ¬ Gathered c := by
  intro hg
  obtain ⟨y, b2, bm, _, hR⟩ := hc
  obtain ⟨i, hi⟩ := (hR 1).2 (by cases b2 <;> cases bm <;> decide)
  obtain ⟨l, hl⟩ := (hR (-1)).2 (by cases b2 <;> cases bm <;> decide)
  have h := hg i l
  rw [hi, hl] at h
  exact absurd (add_left_cancel h) (by decide)

/-- On a 5-node ring with at least five robots, no multiplicity detection, sequential round-robin scheduling, an initially empty node `y` (`hy`) and every other node initially occupied (`hcov`), the move hypotheses `h0`, `h1`, `hstay` and `hiso` yield an execution of `alg` on `w` whose positions `e.pos` never gather. The proof preserves `psiInvC` step by step under `rrSchedule`, so `psi_not_gathered` applies at every time. -/
theorem fiveFour_esmiPairStayIsoStay (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hk : 5 ≤ alg.robots) (hng : ¬ Gathered (w.start alg.robots))
    (y : ZMod w.n) (hy : ∀ j, w.start alg.robots j ≠ y)
    (hcov : ∀ x, x ≠ y → ∃ j, w.start alg.robots j = x)
    (h0 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move w.n (fun z => if z = -2 then 0 else 1) = .fwd)
    (hstay : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hiso : (alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  rcases w with ⟨n, hn, s⟩
  change n = 5 at h5
  subst n
  obtain ⟨q, hP, hQ⟩ : ∃ q : Bool,
      (q = false → alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay) ∧
      (q = true → alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay) := by
    rcases hstay with h | h
    · exact ⟨false, fun _ => h, fun e => absurd e (by decide)⟩
    · exact ⟨true, fun e => absurd e (by decide), fun _ => h⟩
  have hstart : psiInvC (s alg.robots) := by
    refine ⟨y, true, true, rfl, fun a => ?_⟩
    have hpat : psiPat true true a = true ↔ a ≠ 0 := by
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
    if h : psiInvC c then Classical.choose (psi_step alg q h0 h1 hP hQ hiso c j h) else true
  let pos : ℕ → Fin alg.robots → ZMod 5 :=
    Nat.rec (s alg.robots) (fun t c =>
      Function.update c (index t) (dest .none alg c (orient c (index t)) (index t)))
  have hpos (t : ℕ) : pos (t + 1) = Function.update (pos t) (index t)
      (dest .none alg (pos t) (orient (pos t) (index t)) (index t)) := rfl
  have hinv : ∀ t, psiInvC (pos t) := by
    intro t
    induction t with
    | zero => exact hstart
    | succ t ih =>
      rw [hpos]
      simp only [orient, dite_eq_left ih]
      exact Classical.choose_spec (psi_step alg q h0 h1 hP hQ hiso (pos t) (index t) ih)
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
  · exact not_gathers_of_forall (fun t => psi_not_gathered _ (hinv t))

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

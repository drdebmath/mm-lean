module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 stays, the pair robots step away: case InnerNear

Piece of hub task 1401 (`RingRRUC.fiveTower_awayStay`, [Navarra2025Oblivious] Theorem III.3, p.5).
Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two robots on `0`, at
least one on `1` and on `3`; no multiplicity detection, sequential round robin (ONE cyclic order
for the whole run, chosen by the adversary; orientation free per activation).  Start views:
`V1 = {0,1,3}` (`bwd`), `V2 = {0,2,4}` (`fwd`): a pair robot steps away from its partner;
`V3 = {0,2,3}` stays (the robot on `3`, and any robot later seeing `V3`, does not move).
Case: an end robot can stay; an inner robot must move and can only move near (to the end on its side).
WARNING: the sibling from-start theorems cannot be chained after a prefix, because the
round-robin order is fixed from round 0: build the adversary directly (closed-form positions plus
an invariant, as in `RingRRUC/FullTower.lean`, `RingRRUC/FiveTowerToggle.lean`), or prove a
continuation lemma here.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The ten occupied sets of the invariant on the 5-ring: `i < 5` is the three-node shape
`{i, i+1, i+3}`, `i ≥ 5` is the four-node set with hole `i - 5`. -/
def ainMem (i : Fin 10) (x : ZMod 5) : Bool :=
  if i.val < 5 then
    decide (x = (i.val : ZMod 5) ∨ x = (i.val : ZMod 5) + 1 ∨ x = (i.val : ZMod 5) + 3)
  else decide (x ≠ ((i.val - 5 : ℕ) : ZMod 5))

/-- The views whose move the case fixes: `V3, V1, V2, F2p, F2m, F1p, F1m`. -/
def ainView : Fin 7 → ZMod 5 → ℕ :=
  ![fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0,
    fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0,
    fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0,
    fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0,
    fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0,
    fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0,
    fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0]

/-- The moves of those views. -/
def ainMove : Fin 7 → Move := ![.stay, .bwd, .fwd, .bwd, .fwd, .stay, .stay]

/-- The views usable when the end view that stays is `F1p` (`b = true`) or `F1m` (`b = false`). -/
def ainAllowed (b : Bool) (m : Fin 7) : Bool :=
  decide (m.val < 5) || (decide (m.val = 5) && b) || (decide (m.val = 6) && !b)

/-- **The finite table**: in every configuration of the invariant, every robot has an orientation
whose view is a fixed view; after its move the occupied set (whether or not its node empties) is
again one of the ten sets. -/
theorem ain_table : ∀ b : Bool, ∀ i : Fin 10, ∀ p : ZMod 5, ainMem i p = true →
    ∃ o : Bool, ∃ m : Fin 7, ainAllowed b m = true ∧
      (∀ z, (if ainMem i (p + sign o * z) = true then 1 else 0 : ℕ) = ainView m z) ∧
      (∃ i' : Fin 10, ∀ x, ainMem i' x = (decide (x = p + sign o * (ainMove m).delta) || ainMem i x)) ∧
      (∃ i' : Fin 10, ∀ x, ainMem i' x =
        (decide (x = p + sign o * (ainMove m).delta) || (ainMem i x && !decide (x = p)))) := by
  decide

/-- Each of the ten occupied sets of the invariant contains two distinct nodes of the 5-ring (checked by `decide`). -/
theorem ain_two : ∀ i : Fin 10, ∃ x y : ZMod 5, x ≠ y ∧ ainMem i x = true ∧ ainMem i y = true := by
  decide

/-- The invariant: the occupied set is one of the ten sets. -/
def ainGood {k : ℕ} (c : Fin k → ZMod 5) : Prop :=
  ∃ i : Fin 10, ∀ x, ainMem i x = true ↔ ∃ j, c j = x

/-- If the occupied set of a configuration `c` is one of the ten invariant sets (`ainGood c`), the robots are not gathered: two distinct occupied nodes carry robots, so `Gathered c` fails. -/
theorem ain_notGathered {k : ℕ} (c : Fin k → ZMod 5) (h : ainGood c) : ¬ Gathered c := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨x, y, hxy, hx, hy⟩ := ain_two i
  obtain ⟨l1, h1⟩ := (hi x).1 hx
  obtain ⟨l2, h2⟩ := (hi y).1 hy
  intro hg
  exact hxy (h1.symm.trans ((hg l1 l2).trans h2))

/-- Occupancy after one robot moves: a node `x` is occupied in `Function.update c j d` exactly when `x = d` or some other robot `l ≠ j` stands on `x` in `c`. -/
theorem ain_upd {k : ℕ} (c : Fin k → ZMod 5) (j : Fin k) (d x : ZMod 5) :
    (∃ l, Function.update c j d l = x) ↔ (x = d ∨ ∃ l, l ≠ j ∧ c l = x) := by
  constructor
  · rintro ⟨l, hl⟩
    by_cases hlj : l = j
    · subst hlj
      left
      simp at hl
      exact hl.symm
    · right
      exact ⟨l, hlj, by rwa [Function.update_of_ne hlj] at hl⟩
  · rintro (rfl | ⟨l, hlj, hl⟩)
    · exact ⟨j, by simp⟩
    · exact ⟨l, by rwa [Function.update_of_ne hlj]⟩

/-- **One step**: from a configuration of the invariant, the activated robot has an orientation
after which the configuration is again in the invariant. -/
theorem ain_step (alg : RingProgram) (b : Bool)
    (hK : ∀ m : Fin 7, ainAllowed b m = true → alg.move 5 (ainView m) = ainMove m)
    (c : Fin alg.robots → ZMod 5) (j : Fin alg.robots) :
    ∃ o, ainGood c → ainGood (Function.update c j (dest .none alg c o j)) := by
  classical
  by_cases hc : ainGood c
  swap
  · exact ⟨true, fun h => absurd h hc⟩
  obtain ⟨i, hi⟩ := hc
  have hp : ainMem i (c j) = true := (hi _).2 ⟨j, rfl⟩
  obtain ⟨o, m, hal, hv, ⟨i1, h1⟩, ⟨i2, h2⟩⟩ := ain_table b i (c j) hp
  refine ⟨o, fun _ => ?_⟩
  have hd : dest .none alg c o j = c j + sign o * (ainMove m).delta := by
    have hv' : view .none c (c j) o = ainView m := by
      rw [tower5_view_indicator c (fun x => ainMem i x = true) hi]
      funext z
      exact hv z
    simp only [dest]
    rw [hv', hK m hal]
  rw [hd]
  by_cases hex : ∃ l, l ≠ j ∧ c l = c j
  · refine ⟨i1, fun x => ?_⟩
    rw [h1 x, ain_upd]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (hx | hx)
      · exact Or.inl hx
      · obtain ⟨l, hl⟩ := (hi x).1 hx
        by_cases hlj : l = j
        · subst hlj
          obtain ⟨l', hl'j, hl'⟩ := hex
          exact Or.inr ⟨l', hl'j, hl'.trans hl⟩
        · exact Or.inr ⟨l, hlj, hl⟩
    · rintro (hx | ⟨l, _, hl⟩)
      · exact Or.inl hx
      · exact Or.inr ((hi x).2 ⟨l, hl⟩)
  · refine ⟨i2, fun x => ?_⟩
    rw [h2 x, ain_upd]
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq]
    constructor
    · rintro (hx | ⟨hx, hxp⟩)
      · exact Or.inl hx
      · obtain ⟨l, hl⟩ := (hi x).1 hx
        have hlj : l ≠ j := by
          rintro rfl
          exact hxp hl.symm
        exact Or.inr ⟨l, hlj, hl⟩
    · rintro (hx | ⟨l, hlj, hl⟩)
      · exact Or.inl hx
      · refine Or.inr ⟨(hi x).2 ⟨l, hl⟩, ?_⟩
        rintro rfl
        exact hex ⟨l, hlj, hl⟩

/-- The positions of the adversary's execution: round robin in the order `0, 1, …, k-1`, the
orientation of each activation chosen by `och`. -/
def ainPos (alg : RingProgram) (hk : 0 < alg.robots) (s : Fin alg.robots → ZMod 5)
    (och : (Fin alg.robots → ZMod 5) → Fin alg.robots → Bool) : ℕ → Fin alg.robots → ZMod 5
  | 0 => s
  | t + 1 => Function.update (ainPos alg hk s och t) ⟨t % alg.robots, Nat.mod_lt t hk⟩
      (dest .none alg (ainPos alg hk s och t)
        (och (ainPos alg hk s och t) ⟨t % alg.robots, Nat.mod_lt t hk⟩)
        ⟨t % alg.robots, Nat.mod_lt t hk⟩)

/-- Round robin in the order `π`. -/
def ainSched (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) : Schedule.RoundSchedule (Fin k) :=
  fun t => {π ⟨t % k, Nat.mod_lt t hk⟩}

/-- For axes with a sequential scheduler and round-robin order, the schedule `ainSched k hk π` (one robot per round, cyclic in the order `π`) is allowed: it is fair and activates exactly one robot per round, in one fixed cyclic order. -/
theorem ainSched_allows (axes : GatherAxes) (hs : axes.scheduler = .sequential)
    (ho : axes.order = .roundRobin) (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    axes.scheduler.allows axes.order (ainSched k hk π) := by
  rw [hs, ho]
  refine ⟨⟨fun t => ⟨_, rfl⟩, ?_⟩, π, fun t j htj => ?_⟩
  · intro a t
    obtain ⟨t', ht', hmem⟩ := rrSchedule_fair k hk (π.symm a) t
    refine ⟨t', ht', ?_⟩
    simp only [rrSchedule, Set.mem_singleton_iff] at hmem
    simp only [ainSched, Set.mem_singleton_iff]
    rw [← hmem]
    simp
  · have hj : (⟨t % k, Nat.mod_lt t hk⟩ : Fin k) = j := Fin.ext htj
    simp only [ainSched, hj]

/-- **The adversary**: from a start in the invariant, round robin keeps the invariant forever.

Why it works (case InnerNear, any team `k ≥ 4`, any round-robin order): the occupied set stays a
three-node shape `{a, a+1, a+3}` or a four-node set.  In the shape the robots on `a+3` see `V3`
and stay, a robot on `a` / `a+1` steps away to the empty `a+4` / `a+2` (four nodes if its node keeps
a robot, the shape rotated otherwise).  With four nodes an end robot is given the orientation in
which it stays and an inner robot moves near (onto an end): four nodes again, or the shape when it
leaves its node.  No other view (two, five, or three consecutive nodes) is ever reached, and at
least three nodes stay occupied, so the robots never gather.  Status of
`fiveTower_awayStay_innerNear`: PROVED (source: [Navarra2025Oblivious] Theorem III.3, p.5, this
case of the hub 1401 split). -/
theorem ain_core (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (tl : 3 ≤ 5) (st : (k : ℕ) → Fin k → ZMod 5) (b : Bool)
    (hK : ∀ m : Fin 7, ainAllowed b m = true → alg.move 5 (ainView m) = ainMove m)
    (h0 : ainGood (st alg.robots)) (hk : 0 < alg.robots) :
    ∃ e : Execution axes ⟨5, tl, st⟩ alg, ¬ Gathers e.pos := by
  classical
  have hstep := ain_step alg b hK
  choose och hoch using hstep
  have hinv : ∀ t, ainGood (ainPos alg hk (st alg.robots) och t) := by
    intro t
    induction t with
    | zero => exact h0
    | succ t ih => exact hoch _ _ ih
  refine ⟨⟨ainPos alg hk (st alg.robots) och, ainSched alg.robots hk (Equiv.refl _),
    fun t j => och (ainPos alg hk (st alg.robots) och t) j, rfl, ?_, ?_,
    ainSched_allows axes hs ho _ hk _⟩,
    not_gathers_of_forall (fun t => ain_notGathered _ (hinv t))⟩
  · intro t j hj
    simp only [ainSched, Set.mem_singleton_iff, Equiv.refl_apply] at hj
    subst hj
    rw [hm]
    simp only [ainPos, Function.update_self]
  · intro t j hj
    simp only [ainSched, Set.mem_singleton_iff, Equiv.refl_apply] at hj
    simp only [ainPos, Function.update_of_ne hj]

/-- **The 5-ring tower start, the robot on 3 stays, the pair robots step away: InnerNear** ([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTower_awayStay_innerNear
    (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hEs : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)
    (hI1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd) (hI2 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .fwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  obtain ⟨hall, ⟨r, _, _, hr, _⟩, ⟨b1, hb1⟩, ⟨c3, hc3⟩⟩ := hn
  have hk : 0 < alg.robots := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  obtain ⟨n, tl, st⟩ := w
  dsimp only at h5 hall hr hb1 hc3 h3 h1 h2 hEs hI1 hI2
  subst h5
  have h0 : ainGood (st alg.robots) := by
    refine ⟨0, fun x => ?_⟩
    have e : ∀ x : ZMod 5, ainMem 0 x = true ↔ (x = 0 ∨ x = 1 ∨ x = 3) := by decide
    rw [e]
    constructor
    · rintro (rfl | rfl | rfl)
      exacts [⟨r, hr⟩, ⟨b1, hb1⟩, ⟨c3, hc3⟩]
    · rintro ⟨j, rfl⟩
      exact hall j
  rcases hEs with hE | hE
  · refine ain_core axes hm hs ho alg tl st true (fun m hm' => ?_) h0 hk
    revert hm'
    fin_cases m <;> intro hm' <;>
      first | exact h3 | exact h1 | exact h2 | exact hI1 | exact hI2 | exact hE |
        exact absurd hm' (by decide)
  · refine ain_core axes hm hs ho alg tl st false (fun m hm' => ?_) h0 hk
    revert hm'
    fin_cases m <;> intro hm' <;>
      first | exact h3 | exact h1 | exact h2 | exact hI1 | exact hI2 | exact hE |
        exact absurd hm' (by decide)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

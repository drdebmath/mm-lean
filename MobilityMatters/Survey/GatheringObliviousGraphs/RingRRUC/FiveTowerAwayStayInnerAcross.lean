module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 stays, the pair robots step away: case InnerAcross

Piece of hub task 1401 (`RingRRUC.fiveTower_awayStay`, [Navarra2025Oblivious] Theorem III.3, p.5).
Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two robots on `0`, at
least one on `1` and on `3`; no multiplicity detection, sequential round robin (ONE cyclic order
for the whole run, chosen by the adversary; orientation free per activation).  Start views:
`V1 = {0,1,3}` (`bwd`), `V2 = {0,2,4}` (`fwd`): a pair robot steps away from its partner;
`V3 = {0,2,3}` stays (the robot on `3`, and any robot later seeing `V3`, does not move).
Case: an end robot can stay; an inner robot must move and can move across (to the other inner node).
WARNING: the sibling from-start theorems cannot be chained after a prefix, because the
round-robin order is fixed from round 0: build the adversary directly (closed-form positions plus
an invariant, as in `RingRRUC/FullTower.lean`, `RingRRUC/FiveTowerToggle.lean`), or prove a
continuation lemma here.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-! Proof (hub 1457, 26 Nov 2026), status table:

| source | Lean | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, p.5, case InnerAcross | `fiveTower_awayStay_innerAcross` | PROVED |

The adversary keeps the set of occupied nodes of the shape `{a, a+1, a+3}` (`aiaSet true a`) or
"every node but the hole `a`" (`aiaSet false a`), under any round-robin order: a lone robot (view
`V3`) stays, a pair robot steps away (`V1`/`V2`), an end robot of four nodes takes the orientation
of the staying end view (`hEs`), an inner robot the orientation that moves it across (`hX`).  Every
such step gives one of the two shapes again (`aia_good_*`, a finite check on the 5-ring), so three
or four nodes stay occupied forever.  The hypotheses `hI1`, `hI2` are not needed. -/

/-- The occupied sets the adversary keeps: `b = true`, the three nodes `{a, a+1, a+3}`;
`b = false`, every node but the hole `a`. -/
def aiaSet {n : ℕ} (b : Bool) (a x : ZMod n) : Bool :=
  cond b (decide (x = a ∨ x = a + 1 ∨ x = a + 3)) (decide (x ≠ a))

/-- The view of a robot on `p` (orientation `o`) when the occupied set is `aiaSet b a`. -/
abbrev aiaV {n : ℕ} (b : Bool) (a p : ZMod n) (o : Bool) : ZMod n → ℕ :=
  fun z => if aiaSet b a (p + sign o * z) = true then 1 else 0

/-- After the robot on `p` makes the move `m` (orientation `o`; `ob`: another robot is on `p`),
the occupied set is again one of the kept shapes. -/
abbrev aiaRes {n : ℕ} (b : Bool) (a p : ZMod n) (ob o : Bool) (m : Move) : Prop :=
  ∃ b' : Bool, ∃ a' : ZMod n, ∀ x : ZMod n,
    (x = p + sign o * m.delta ∨ (aiaSet b a x = true ∧ (x ≠ p ∨ ob = true))) ↔
      aiaSet b' a' x = true

/-- The finite fact: every robot of a kept shape has an orientation whose view is one of the
known views and whose move keeps the shape (`E`: a staying end view, `I`: an inner view moving
across with `M`). -/
abbrev aiaGood (E I : ZMod 5 → ℕ) (M : Move) : Prop :=
  ∀ b : Bool, ∀ a p : ZMod 5, aiaSet b a p = true → ∀ ob : Bool, ∃ o : Bool,
    ((∀ z, aiaV b a p o z = if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ∧ aiaRes b a p ob o .stay) ∨
    ((∀ z, aiaV b a p o z = if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) ∧ aiaRes b a p ob o .bwd) ∨
    ((∀ z, aiaV b a p o z = if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) ∧ aiaRes b a p ob o .fwd) ∨
    ((∀ z, aiaV b a p o z = E z) ∧ aiaRes b a p ob o .stay) ∨
    ((∀ z, aiaV b a p o z = I z) ∧ aiaRes b a p ob o M)

set_option synthInstance.maxSize 4096 in
/-- The `aiaGood` instance with end view `E` indicating offsets `0, 1, 2, 3` and inner view `I` indicating offsets `0, 1, 2, 4`, with inner move `.fwd`. For every kept shape `aiaSet b a` and occupied position `p` on the 5-ring, and every `ob`, some orientation `o` gives one of the views and a move keeping a kept shape, as in `aiaGood`. Proved by finite check. -/
theorem aia_good_pp : aiaGood (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0)
    (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) .fwd := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
/-- The `aiaGood` instance with end view `E` indicating offsets `0, 1, 2, 3` and inner view `I` indicating offsets `0, 1, 3, 4`, with inner move `.bwd`. For every kept shape `aiaSet b a` and occupied position `p` on the 5-ring, and every `ob`, some orientation `o` gives one of the views and a move keeping a kept shape, as in `aiaGood`. Proved by finite check. -/
theorem aia_good_pm : aiaGood (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0)
    (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) .bwd := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
/-- The `aiaGood` instance with end view `E` indicating offsets `0, 2, 3, 4` and inner view `I` indicating offsets `0, 1, 2, 4`, with inner move `.fwd`. For every kept shape `aiaSet b a` and occupied position `p` on the 5-ring, and every `ob`, some orientation `o` gives one of the views and a move keeping a kept shape, as in `aiaGood`. Proved by finite check. -/
theorem aia_good_mp : aiaGood (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0)
    (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) .fwd := by
  decide +kernel

set_option synthInstance.maxSize 4096 in
/-- The `aiaGood` instance with end view `E` indicating offsets `0, 2, 3, 4` and inner view `I` indicating offsets `0, 1, 3, 4`, with inner move `.bwd`. For every kept shape `aiaSet b a` and occupied position `p` on the 5-ring, and every `ob`, some orientation `o` gives one of the views and a move keeping a kept shape, as in `aiaGood`. Proved by finite check. -/
theorem aia_good_mm : aiaGood (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0)
    (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) .bwd := by
  decide +kernel

/-- Every kept shape has two distinct occupied nodes. -/
theorem aia_two : ∀ n, n = 5 → ∀ (b : Bool) (a : ZMod n),
    ∃ x y : ZMod n, x ≠ y ∧ aiaSet b a x = true ∧ aiaSet b a y = true := by
  rintro n rfl
  decide +kernel

/-- The step on the 5-ring for the rule of the case. -/
theorem aia_fin (n : ℕ) (hn : n = 5) (mv : (ZMod n → ℕ) → Move)
    (h3 : mv (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay)
    (h1 : mv (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd)
    (h2 : mv (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hEs : mv (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay ∨
      mv (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)
    (hX : mv (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd ∨
      mv (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (b : Bool) (a p : ZMod n) (hp : aiaSet b a p = true) (ob : Bool) :
    ∃ o, aiaRes b a p ob o (mv (aiaV b a p o)) := by
  subst hn
  have key : ∀ (E I : ZMod 5 → ℕ) (M : Move), mv E = .stay → mv I = M → aiaGood E I M →
      ∃ o, aiaRes b a p ob o (mv (aiaV b a p o)) := by
    intro E I M hE hI hG
    obtain ⟨o, h⟩ := hG b a p hp ob
    refine ⟨o, ?_⟩
    rcases h with ⟨hv, hr⟩ | ⟨hv, hr⟩ | ⟨hv, hr⟩ | ⟨hv, hr⟩ | ⟨hv, hr⟩
    · rw [show aiaV b a p o = (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) from funext hv,
        h3]
      exact hr
    · rw [show aiaV b a p o = (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) from funext hv,
        h1]
      exact hr
    · rw [show aiaV b a p o = (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) from funext hv,
        h2]
      exact hr
    · rw [show aiaV b a p o = E from funext hv, hE]; exact hr
    · rw [show aiaV b a p o = I from funext hv, hI]; exact hr
  rcases hEs with hE | hE <;> rcases hX with hI | hI
  · exact key _ _ _ hE hI aia_good_pp
  · exact key _ _ _ hE hI aia_good_pm
  · exact key _ _ _ hE hI aia_good_mp
  · exact key _ _ _ hE hI aia_good_mm

/-- The invariant of the adversary: the occupied set is a kept shape. -/
abbrev aiaInv {n k : ℕ} (c : Fin k → ZMod n) : Prop :=
  ∃ (b : Bool) (a : ZMod n), ∀ x, aiaSet b a x = true ↔ ∃ j, c j = x

/-- Without multiplicity detection the view is the indicator of the occupied set. -/
theorem aia_view {n k : ℕ} (c : Fin k → ZMod n) (b : Bool) (a : ZMod n)
    (hc : ∀ x, aiaSet b a x = true ↔ ∃ j, c j = x) (p : ZMod n) (o : Bool) :
    view .none c p o = aiaV b a p o := by
  funext z
  show cap .none (count c (p + sign o * z)) =
    if aiaSet b a (p + sign o * z) = true then 1 else 0
  split
  next h =>
    obtain ⟨j, hj⟩ := (hc _).1 h
    have hpos : 0 < count c (p + sign o * z) := Finset.card_pos.mpr ⟨j, by simp [hj]⟩
    exact Nat.min_eq_right hpos
  next h =>
    have h0 : count c (p + sign o * z) = 0 := by
      simp only [count, Finset.card_eq_zero, Finset.filter_eq_empty_iff, Finset.mem_univ,
        true_implies]
      intro j hj
      exact h ((hc _).2 ⟨j, hj⟩)
    exact (congrArg (cap .none) h0).trans rfl

/-- The occupied set after robot `j` moves to `d`. -/
theorem aia_occ {n k : ℕ} (c : Fin k → ZMod n) (b : Bool) (a : ZMod n)
    (hc : ∀ x, aiaSet b a x = true ↔ ∃ j, c j = x) (j : Fin k) (d x : ZMod n) :
    (∃ i, Function.update c j d i = x) ↔
      (x = d ∨ (aiaSet b a x = true ∧ (x ≠ c j ∨ decide (∃ i, i ≠ j ∧ c i = c j) = true))) := by
  constructor
  · rintro ⟨i, hi⟩
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self] at hi
      exact Or.inl hi.symm
    · rw [Function.update_of_ne hij] at hi
      refine Or.inr ⟨(hc x).2 ⟨i, hi⟩, ?_⟩
      by_cases hx : x = c j
      · exact Or.inr (decide_eq_true ⟨i, hij, hi.trans hx⟩)
      · exact Or.inl hx
  · rintro (rfl | ⟨hx, hx'⟩)
    · exact ⟨j, Function.update_self _ _ _⟩
    · obtain ⟨i, hi⟩ := (hc x).1 hx
      by_cases hij : i = j
      · subst hij
        rcases hx' with hne | hob
        · exact absurd hi.symm hne
        · obtain ⟨i', hi'j, hi'⟩ := of_decide_eq_true hob
          exact ⟨i', by rw [Function.update_of_ne hi'j, hi', hi]⟩
      · exact ⟨i, by rw [Function.update_of_ne hij, hi]⟩

/-- The orientation the adversary gives robot `j` in `c`: one that keeps the invariant. -/
noncomputable def aiaOr (alg : RingProgram) {n : ℕ} (c : Fin alg.robots → ZMod n)
    (j : Fin alg.robots) : Bool :=
  Classical.epsilon (fun o => aiaInv (Function.update c j (dest .none alg c o j)))

/-- If some orientation `o` makes `aiaInv` hold after moving robot `j` by `dest .none alg c o j` in configuration `c`, then the orientation chosen by `aiaOr alg c j` does so too: `aiaOr` is defined by `Classical.epsilon` on exactly this existence statement. -/
theorem aiaOr_spec (alg : RingProgram) {n : ℕ} (c : Fin alg.robots → ZMod n)
    (j : Fin alg.robots) (h : ∃ o, aiaInv (Function.update c j (dest .none alg c o j))) :
    aiaInv (Function.update c j (dest .none alg c (aiaOr alg c j) j)) :=
  Classical.epsilon_spec h

/-- **The step**: whichever robot is activated, the adversary's orientation keeps the invariant. -/
theorem aia_step (alg : RingProgram) {n : ℕ} (hn : n = 5)
    (h3 : alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay)
    (h1 : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd)
    (h2 : alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hEs : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay ∨
      alg.move n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)
    (hX : alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd ∨
      alg.move n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (c : Fin alg.robots → ZMod n) (hc : aiaInv c) (r : Fin alg.robots) :
    aiaInv (Function.update c r (dest .none alg c (aiaOr alg c r) r)) := by
  obtain ⟨b, a, hba⟩ := hc
  apply aiaOr_spec
  have hp : aiaSet b a (c r) = true := (hba (c r)).2 ⟨r, rfl⟩
  obtain ⟨o, b', a', hres⟩ := aia_fin n hn (alg.move n) h3 h1 h2 hEs hX b a (c r) hp
    (decide (∃ i, i ≠ r ∧ c i = c r))
  refine ⟨o, b', a', fun x => ?_⟩
  have hd : dest .none alg c o r = c r + sign o * (alg.move n (aiaV b a (c r) o)).delta := by
    unfold dest
    rw [aia_view c b a hba]
  rw [aia_occ c b a hba r (dest .none alg c o r) x, hd]
  exact (hres x).symm

/-- A kept shape is not gathered. -/
theorem aia_ng {n k : ℕ} (hn : n = 5) (c : Fin k → ZMod n) (h : aiaInv c) : ¬ Gathered c := by
  obtain ⟨b, a, hba⟩ := h
  obtain ⟨x, y, hxy, hx, hy⟩ := aia_two n hn b a
  obtain ⟨i, hi⟩ := (hba x).1 hx
  obtain ⟨j, hj⟩ := (hba y).1 hy
  intro hg
  exact hxy (by rw [← hi, ← hj]; exact hg i j)

/-- The positions of the adversary's run: robot `t mod k` is activated in round `t`. -/
noncomputable def aiaPos (alg : RingProgram) (w : RingInstance) (hk : 0 < alg.robots) :
    ℕ → Fin alg.robots → ZMod w.n
  | 0 => w.start alg.robots
  | t + 1 => Function.update (aiaPos alg w hk t) ⟨t % alg.robots, Nat.mod_lt t hk⟩
      (dest .none alg (aiaPos alg w hk t)
        (aiaOr alg (aiaPos alg w hk t) ⟨t % alg.robots, Nat.mod_lt t hk⟩)
        ⟨t % alg.robots, Nat.mod_lt t hk⟩)

/-- Round robin in the order `0, 1, …, k - 1` is admitted. -/
theorem aia_allows (axes : GatherAxes) (hs : axes.scheduler = .sequential)
    (ho : axes.order = .roundRobin) (k : ℕ) (hk : 0 < k) :
    axes.scheduler.allows axes.order (rrSchedule k hk) := by
  rw [hs, ho]
  refine ⟨⟨fun t => ⟨_, rfl⟩, rrSchedule_fair k hk⟩, Equiv.refl _, fun t j htj => ?_⟩
  have hj : (⟨t % k, Nat.mod_lt t hk⟩ : Fin k) = j := Fin.ext htj
  simp only [rrSchedule, hj, Equiv.refl_apply]

/-- **The 5-ring tower start, the robot on 3 stays, the pair robots step away: InnerAcross** ([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTower_awayStay_innerAcross
    (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hEs : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)
    (hI1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) ≠ .stay) (hI2 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .stay)
    (hX : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  obtain ⟨hall, ⟨r, _i0, _hri, hr, _hi0⟩, ⟨b1, hb1⟩, ⟨c3, hc3⟩⟩ := hn
  have hk : 0 < alg.robots := Nat.lt_of_le_of_lt (Nat.zero_le _) r.isLt
  have hstart : ∀ x, aiaSet true (0 : ZMod w.n) x = true ↔ ∃ j, w.start alg.robots j = x := by
    intro x
    rw [show aiaSet true (0 : ZMod w.n) x = decide (x = 0 ∨ x = 0 + 1 ∨ x = 0 + 3) from rfl,
      decide_eq_true_iff, zero_add, zero_add]
    constructor
    · rintro (rfl | rfl | rfl)
      exacts [⟨r, hr⟩, ⟨b1, hb1⟩, ⟨c3, hc3⟩]
    · rintro ⟨j, rfl⟩
      exact hall j
  have hinv : ∀ t, aiaInv (aiaPos alg w hk t) := by
    intro t
    induction t with
    | zero => exact ⟨true, 0, hstart⟩
    | succ t ih =>
      exact aia_step alg h5 h3 h1 h2 hEs hX (aiaPos alg w hk t) ih
        ⟨t % alg.robots, Nat.mod_lt t hk⟩
  refine ⟨⟨aiaPos alg w hk, rrSchedule alg.robots hk, fun t j => aiaOr alg (aiaPos alg w hk t) j,
    rfl, ?_, ?_, aia_allows axes hs ho _ hk⟩, ?_⟩
  · intro t j hj
    simp only [rrSchedule, Set.mem_singleton_iff] at hj
    subst hj
    rw [hm]
    show Function.update _ _ _ _ = _
    rw [Function.update_self]
  · intro t j hj
    simp only [rrSchedule, Set.mem_singleton_iff] at hj
    show Function.update _ _ _ j = _
    rw [Function.update_of_ne hj]
  · apply not_gathers_of_forall
    intro t
    exact aia_ng h5 _ (hinv t)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

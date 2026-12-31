module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# The 5-ring with one hole, endpoints stay, inner robots step out: I' fwd, a pair robot can stay

Navarra2025Oblivious, Corollary III.1 (pp. 5–6) → `fiveFour_esmoFwdS` → PROVED (CONDITIONAL: the move
hypotheses of this case).
Proof piece of hub task #1397 (`fiveFour_endStayMiddleOut`, the 5-ring with one hole, endpoint view
`hole at -1` stays, inner view `hole at -2` steps back to its nearer endpoint), under no multiplicity
detection and round robin.  The other-orientation inner view moves to the nearer endpoint, and on the split three-node configuration some pair view stays.

**The adversary** is order-free (any round-robin order works, here `rrSchedule`).  Its invariant set:
relative to some empty node `y`, either the occupied nodes are the four nodes other than `y`
(any multiplicities), or they are `y + 1`, `y + 3`, `y + 4` (the split configuration: the pair
`y + 3, y + 4` and the isolated node `y + 1`) and at least two robots stand on the isolated node.
An endpoint robot of the four-node configuration takes the frame with the hole behind it and stays;
an inner robot takes the frame with the hole at `-2` and steps to its nearer endpoint (so when its
node empties, that endpoint becomes the isolated node of a split configuration and holds at least two
robots); a pair robot takes the orientation whose pair view stays (hypothesis `hS`; each pair robot
sees both pair views, one per orientation); the isolated robot sees the same view in both
orientations and does what the rule says: if it moves, another robot remains on its node and the
four-node configuration results.  Each of these keeps the invariant, whatever the multiplicities
(`fwdS_abstract`, a finite check by `decide` over the occupancy pattern, the robot's offset, the frame,
whether another robot shares its node, which pair view stays and the isolated view's move).  The
hypothesis `h2` (the inner view `hole at +2`, here also a step to the nearer endpoint) is not used:
the adversary always gives an inner robot the frame of `h1`.  Three or four occupied nodes are never
gathered.

| Source | Lean | Status |
| --- | --- | --- |
| Navarra2025Oblivious Cor. III.1 (pp. 5–6), this case | `fiveFour_esmoFwdS` | PROVED (CONDITIONAL: the move hypotheses of this case) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The occupancy pattern relative to the hole `y`: all nodes but `0` (`b = false`), or the split
configuration `1, 3, 4` (`b = true`). -/
def fsPat (b : Bool) (a : ZMod 5) : Bool :=
  if b then decide (a = 1) || decide (a = 3) || decide (a = 4) else !decide (a = 0)

/-- The occupancy after the robot at offset `a0` moves to offset `d`; `m`: another robot stays at `a0`. -/
def fsNew (b m : Bool) (a0 d a : ZMod 5) : Bool :=
  decide (a = d) || (!decide (a = a0) && fsPat b a) || (decide (a = a0) && m)

/-- Offsets known to hold at least two robots after the move (a lower bound). -/
def fsMu (b : Bool) (a0 d a : ZMod 5) : Bool :=
  (decide (a = d) && !decide (a = a0) && fsPat b a) ||
    (b && decide (a = 1) && (!decide (a = a0) || decide (d = a0)))

/-- An occupancy with known towers (relative to some origin) is in the invariant set. -/
abbrev fsInv (R Mu : ZMod 5 → Bool) : Prop :=
  ∃ y : ZMod 5, ∃ b : Bool, (∀ a, R (y + a) = fsPat b a) ∧ (b = true → Mu (y + 1) = true)

/-- Moving the robot at offset `a0` to `d` keeps the invariant, whether or not its node empties. -/
abbrev fsGood (b : Bool) (a0 d : ZMod 5) : Prop :=
  ∀ m : Bool, (b = true → a0 = 1 → m = true) → fsInv (fsNew b m a0 d) (fsMu b a0 d)

/-- The view of the robot at offset `a0` with orientation `o`, as an occupancy pattern. -/
def fsView (b : Bool) (a0 : ZMod 5) (o : Bool) (z : ZMod 5) : ℕ :=
  if fsPat b (a0 + sign o * z) then 1 else 0

set_option synthInstance.maxSize 1024 in
/-- **The finite check**: every robot of an invariant configuration has a frame whose view is one of
the fixed views of this case, and the move keeps the invariant. -/
private theorem fwdS_abstract : ∀ sP : Bool, ∀ δv : ZMod 5, (δv = 0 ∨ δv = 1 ∨ δv = -1) →
    ∀ b : Bool, ∀ a0 : ZMod 5, fsPat b a0 = true → ∃ o : Bool,
      ((∀ z : ZMod 5, fsView b a0 o z = if z = -1 then 0 else 1) ∧ fsGood b a0 (a0 + sign o * 0)) ∨
      ((∀ z : ZMod 5, fsView b a0 o z = if z = -2 then 0 else 1) ∧
        fsGood b a0 (a0 + sign o * (-1))) ∨
      (sP = true ∧ (∀ z : ZMod 5, fsView b a0 o z = if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) ∧
        fsGood b a0 (a0 + sign o * 0)) ∨
      (sP = false ∧ (∀ z : ZMod 5, fsView b a0 o z = if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) ∧
        fsGood b a0 (a0 + sign o * 0)) ∨
      ((∀ z : ZMod 5, fsView b a0 o z = if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ∧
        fsGood b a0 (a0 + sign o * δv)) := by
  decide

/-- The invariant on a configuration. -/
def fsInvC {k : ℕ} (c : Fin k → ZMod 5) : Prop :=
  ∃ y : ZMod 5, ∃ b : Bool, (∀ a, (∃ i, c i = y + a) ↔ fsPat b a = true) ∧
    (b = true → ∃ i l, i ≠ l ∧ c i = y + 1 ∧ c l = y + 1)

/-- The view seen by a robot at offset `a0` from the hole `y`, in orientation `o`, under no multiplicity detection. Given `hR`, occupancy relative to `y` is exactly `fsPat b`, so `view .none c (y + a0) o` equals the pattern `fsView b a0 o`: each coordinate is `1` exactly when the corresponding offset is occupied. -/
private theorem fs_view {k : ℕ} (c : Fin k → ZMod 5) (y : ZMod 5) (b : Bool)
    (hR : ∀ a, (∃ i, c i = y + a) ↔ fsPat b a = true) (a0 : ZMod 5) (o : Bool) :
    view .none c (y + a0) o = fsView b a0 o := by
  funext z
  have h := hR (a0 + sign o * z)
  rw [← add_assoc] at h
  simp only [view, cap, fsView]
  by_cases hz : fsPat b (a0 + sign o * z) = true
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

/-- Occupancy after robot `j` moves from offset `a0` to offset `d`. The hypothesis `hp` places `j` at `y + a0`, and `hR` describes occupancy relative to `y` before the move. The second argument of `fsNew` records whether another robot, distinct from `j`, shares `c j`; the conclusion says `y + x` is occupied by `Function.update c j (y + d)` exactly when `fsNew b` says so for offset `x`. -/
private theorem fs_new {k : ℕ} (c : Fin k → ZMod 5) (y : ZMod 5) (b : Bool)
    (hR : ∀ a, (∃ i, c i = y + a) ↔ fsPat b a = true) (j : Fin k) (a0 d : ZMod 5)
    (hp : c j = y + a0) (x : ZMod 5) :
    (∃ i, Function.update c j (y + d) i = y + x) ↔
      fsNew b (decide (∃ i, i ≠ j ∧ c i = c j)) a0 d x = true := by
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
    by_cases hxd : x = d <;> simp [fsNew, hxd]
  · have hother : (∃ i, i ≠ j ∧ c i = y + x) ↔ ∃ i, c i = y + x := by
      constructor
      · rintro ⟨i, _, hi⟩
        exact ⟨i, hi⟩
      · rintro ⟨i, hi⟩
        refine ⟨i, fun e => hxa ?_, hi⟩
        subst e
        exact add_left_cancel (hi.symm.trans hp)
    rw [hother, hR]
    by_cases hxd : x = d <;> simp [fsNew, hxd, hxa]

/-- A tower survives the move described by `fs_mu`. Given `hR`, the split-case hypothesis `hM` (when `b = true`, two distinct robots stand at `y + 1`), `hp : c j = y + a0`, and `hx : fsMu b a0 d x = true`, two distinct robots stand at `y + x` after `j` is moved to `y + d` by `Function.update c j (y + d)`. -/
private theorem fs_mu {k : ℕ} (c : Fin k → ZMod 5) (y : ZMod 5) (b : Bool)
    (hR : ∀ a, (∃ i, c i = y + a) ↔ fsPat b a = true)
    (hM : b = true → ∃ i l, i ≠ l ∧ c i = y + 1 ∧ c l = y + 1) (j : Fin k) (a0 d : ZMod 5)
    (hp : c j = y + a0) (x : ZMod 5) (hx : fsMu b a0 d x = true) :
    ∃ i l, i ≠ l ∧ Function.update c j (y + d) i = y + x ∧
      Function.update c j (y + d) l = y + x := by
  simp only [fsMu, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not] at hx
  rcases hx with ⟨⟨hxd, hxa⟩, hpat⟩ | ⟨⟨hb, hx1⟩, hor⟩
  · obtain ⟨i, hi⟩ := (hR x).2 hpat
    have hij : i ≠ j := fun e => hxa (add_left_cancel ((hi.symm.trans (congrArg c e)).trans hp))
    exact ⟨i, j, hij, by rw [Function.update_of_ne hij, hi],
      by rw [Function.update_self, hxd]⟩
  · subst hx1
    obtain ⟨i, l, hil, hi, hl⟩ := hM hb
    rcases hor with hxa | hda
    · have hne : ∀ m, c m = y + 1 → m ≠ j := fun m hm e =>
        hxa (add_left_cancel ((hm.symm.trans (congrArg c e)).trans hp))
      exact ⟨i, l, hil, by rw [Function.update_of_ne (hne i hi), hi],
        by rw [Function.update_of_ne (hne l hl), hl]⟩
    · have hc : Function.update c j (y + d) = c := by
        rw [hda, ← hp]
        exact Function.update_eq_self j c
      rw [hc]
      exact ⟨i, l, hil, hi, hl⟩

/-- One move preserves the invariant. Given `hR` and the split-case hypothesis `hM`, robot `j` at offset `a0` (`hp`), and `hG : fsGood b a0 (a0 + sign o * δ)` for orientation `o` and step `δ`, the configuration obtained by moving `j` from `c j` by `sign o * δ` still satisfies `fsInvC`. -/
private theorem fs_finish {k : ℕ} (c : Fin k → ZMod 5) (y : ZMod 5) (b : Bool)
    (hR : ∀ a, (∃ i, c i = y + a) ↔ fsPat b a = true)
    (hM : b = true → ∃ i l, i ≠ l ∧ c i = y + 1 ∧ c l = y + 1) (j : Fin k) (a0 : ZMod 5)
    (hp : c j = y + a0) (o : Bool) (δ : ZMod 5) (hG : fsGood b a0 (a0 + sign o * δ)) :
    fsInvC (Function.update c j (c j + sign o * δ)) := by
  classical
  have hm : b = true → a0 = 1 → decide (∃ i, i ≠ j ∧ c i = c j) = true := by
    intro hb ha
    obtain ⟨i, l, hil, hi, hl⟩ := hM hb
    rw [decide_eq_true_eq]
    by_cases hij : i = j
    · subst hij
      exact ⟨l, fun e => hil e.symm, by rw [hl, hi]⟩
    · exact ⟨i, hij, by rw [hi, hp, ha]⟩
  obtain ⟨y', b', hR', hM'⟩ := hG _ hm
  have hd : c j + sign o * δ = y + (a0 + sign o * δ) := by rw [hp, add_assoc]
  refine ⟨y + y', b', fun a => ?_, fun hb' => ?_⟩
  · rw [hd, add_assoc, fs_new c y b hR j a0 _ hp, hR']
  · rw [hd, add_assoc]
    exact fs_mu c y b hR hM j a0 _ hp _ (hM' hb')

/-- Every move has displacement `0`, `1`, or `-1` as an element of `ZMod 5`: staying, moving forward, or moving backward. -/
private theorem fs_delta (mv : Move) : (mv.delta : ZMod 5) = 0 ∨ (mv.delta : ZMod 5) = 1 ∨
    (mv.delta : ZMod 5) = -1 := by
  cases mv <;> decide

/-- Some orientation preserves the invariant for the next move. Given `h0` (the view with the hole at `-1` stays), `h1` (the view with the hole at `-2` moves backward), and the pair-view hypotheses `hP1` and `hP2` selected by `sP`, and `hc : fsInvC c`, there is an orientation `o` such that moving robot `j` according to `alg` under no multiplicity detection, to `dest .none alg c o j`, yields a configuration still satisfying `fsInvC`. -/
private theorem fs_step (alg : RingProgram) (sP : Bool)
    (h0 : alg.move 5 (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move 5 (fun z => if z = -2 then 0 else 1) = .bwd)
    (hP1 : sP = true → alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay)
    (hP2 : sP = false → alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay)
    (c : Fin alg.robots → ZMod 5) (j : Fin alg.robots) (hc : fsInvC c) :
    ∃ o, fsInvC (Function.update c j (dest .none alg c o j)) := by
  obtain ⟨y, b, hR, hM⟩ := hc
  have hp : c j = y + (c j - y) := by abel
  have ha0 : fsPat b (c j - y) = true := (hR _).1 ⟨j, hp⟩
  obtain ⟨o, hcase⟩ := fwdS_abstract sP
    ((alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0)).delta)
    (fs_delta _) b (c j - y) ha0
  refine ⟨o, ?_⟩
  have hview : view .none c (c j) o = fsView b (c j - y) o := by
    have := fs_view c y b hR (c j - y) o
    rwa [← hp] at this
  have fin (f : ZMod 5 → ℕ) (mv : Move) (δ : ZMod 5) (hf : ∀ z, fsView b (c j - y) o z = f z)
      (hmv : alg.move 5 f = mv) (hδ : (mv.delta : ZMod 5) = δ)
      (hG : fsGood b (c j - y) (c j - y + sign o * δ)) :
      fsInvC (Function.update c j (dest .none alg c o j)) := by
    have hd : dest .none alg c o j = c j + sign o * δ := by
      have hfv : view .none c (c j) o = f := hview.trans (funext hf)
      simp only [dest, hfv, hmv, hδ]
    rw [hd]
    exact fs_finish c y b hR hM j _ hp o δ hG
  rcases hcase with ⟨hf, hG⟩ | ⟨hf, hG⟩ | ⟨hs, hf, hG⟩ | ⟨hs, hf, hG⟩ | ⟨hf, hG⟩
  · exact fin _ _ _ hf h0 rfl hG
  · exact fin _ _ _ hf h1 rfl hG
  · exact fin _ _ _ hf (hP1 hs) rfl hG
  · exact fin _ _ _ hf (hP2 hs) rfl hG
  · exact fin _ _ _ hf rfl rfl hG

/-- An invariant configuration is never gathered. Given `hc : fsInvC c`, offsets `1` and `-1` from the hole `y` are both occupied in either case for `b`, so two robots stand at distinct nodes and `Gathered c` fails. -/
private theorem fs_not_gathered {k : ℕ} (c : Fin k → ZMod 5) (hc : fsInvC c) : ¬ Gathered c := by
  intro hg
  obtain ⟨y, b, hR, _⟩ := hc
  obtain ⟨i, hi⟩ := (hR 1).2 (by cases b <;> decide)
  obtain ⟨l, hl⟩ := (hR (-1)).2 (by cases b <;> decide)
  have h := hg i l
  rw [hi, hl] at h
  exact absurd (add_left_cancel h) (by decide)

/-- The other-orientation inner view moves to the nearer endpoint, and on the split three-node configuration some pair view stays. -/
theorem fiveFour_esmoFwdS (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hk : 5 ≤ alg.robots) (hng : ¬ Gathered (w.start alg.robots))
    (hc : ∃ y : ZMod w.n, (∀ j, w.start alg.robots j ≠ y) ∧ ∀ x, x ≠ y → ∃ j, w.start alg.robots j = x)
    (h0 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .stay)
    (h1 : alg.move w.n (fun z => if z = -2 then 0 else 1) = .bwd)
    (h2 : alg.move w.n (fun z => if z = 2 then 0 else 1) = .fwd)
    (hS : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  rcases w with ⟨n, hn, s⟩
  change n = 5 at h5
  subst n
  obtain ⟨y, hy, hcov⟩ := hc
  obtain ⟨sP, hP1, hP2⟩ : ∃ sP : Bool,
      (sP = true → alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay) ∧
      (sP = false → alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay) := by
    rcases hS with h | h
    · exact ⟨true, fun _ => h, fun e => absurd e (by decide)⟩
    · exact ⟨false, fun e => absurd e (by decide), fun _ => h⟩
  have hstart : fsInvC (s alg.robots) := by
    refine ⟨y, false, fun a => ?_, fun e => absurd e (by decide)⟩
    have hpat : fsPat false a = true ↔ a ≠ 0 := by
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
    if h : fsInvC c then Classical.choose (fs_step alg sP h0 h1 hP1 hP2 c j h) else true
  let pos : ℕ → Fin alg.robots → ZMod 5 :=
    Nat.rec (s alg.robots) (fun t c =>
      Function.update c (index t) (dest .none alg c (orient c (index t)) (index t)))
  have hpos (t : ℕ) : pos (t + 1) = Function.update (pos t) (index t)
      (dest .none alg (pos t) (orient (pos t) (index t)) (index t)) := rfl
  have hinv : ∀ t, fsInvC (pos t) := by
    intro t
    induction t with
    | zero => exact hstart
    | succ t ih =>
      rw [hpos]
      simp only [orient, dite_eq_left ih]
      exact Classical.choose_spec (fs_step alg sP h0 h1 hP1 hP2 (pos t) (index t) ih)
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
  · exact not_gathers_of_forall (fun t => fs_not_gathered _ (hinv t))

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

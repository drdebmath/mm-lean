module

public import MobilityMatters.Survey.MutualVisibility.MobilityAsync.HopNoCollision

@[expose] public section

/-!
# The seven-colour program with hop rule T: all hops end within `4 k + 16` epochs

Hub task 6986.  It proves `HopDetectStmtT` of `RepairedHop.lean` (design, task 6971), for every
mantissa.  Source of the row: [Pramanick2026Mutual], publisher PDF, pp. 470-486; Theorem 1, p. 486
("in O(N) epochs"); an epoch is that of p. 474 (every robot completes a full cycle).  **The program is
our own, not the printed algorithm of [Pramanick2026Mutual].**  No survey row is booked.

**The argument.**  Every epoch contains, for every robot, a Look and the Compute from it
(`epoch_table`), faulty robots included: they do not move, but they compute and change colour.
* *Hop 0* (`two_epochs`).  A robot that shows OFF has not moved (`home`).  After one epoch every robot
  that showed `move 0` shows `done 0`.  If no OFF robot starts its hop meanwhile, the OFF robots are then
  the only ones that can block.  The OFF robot farthest from the origin is not strictly between two
  others, so in the next epoch it starts hop 0.  So two epochs remove at least one OFF robot.
* *The rest* (`epoch_up`).  Once nobody shows OFF, a robot of least progress sees nobody with less, so
  it does not wait.  Each epoch raises the least progress by one, from 1 to 6.
Together `2 k + 5` epochs are enough (`all_done`); the `4 k + 16` of the design was a guess and is not
tight.  Neither the direction nor the length of a hop plays a role.  That no two robots meet
(`HopNoCollision.lean`) is used once: a view always shows another robot.

**Tested before the proof** (exact positions, `search.py`; evidence only, the proof does not use it): 203
slow ASYNC runs of 2 to 12 robots, on lines, crosses and grids, with old Looks and faulty robots that
stop inside a hop.  All ended; the largest number of epochs was 12, with 12 robots.

| source | Lean name | status |
|---|---|---|
| own, the setting of one run | `DetectRun` | DEFINED |
| own, progress never decreases | `rank_mono` | PROVED (hypothesis: `DetectRun`) |
| own, an OFF robot stands at its start | `home` | PROVED (hypothesis: `DetectRun`) |
| own, in two epochs one more robot starts hop 0, if any shows OFF | `two_epochs` | PROVED (hypothesis: `DetectRun`) |
| own, all robots show `done 2` after `2 k + 5` epochs | `all_done` | PROVED (hypothesis: `DetectRun`) |
| own, Detect; every mantissa | `hopDetect_stmtT` : `HopDetectStmtT` | PROVED (no hypothesis; `MarginStmt` is not used) |
| p. 486 Theorem 1, the survey row | none | NOT STATED here |

`DetectRun` collects the premises of `HopDetectStmtT` that are used: `AgreesT`, two or more robots,
a start with distinct points.  The exclusions of the model, fairness and the bound on the number of
faulty robots are not used.
-/

namespace MobilityMatters.Survey.MutualVisibility.MobilityAsync.HopDetect

open MobilityMatters.Formalization MobilityMatters.Assemble MobilityMatters.Assemble.Plane
open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Schedule
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedLayer
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedProgram
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.RepairedHop
open MobilityMatters.Survey.MutualVisibility.MobilityAsync.HopNoCollision

noncomputable section

open Classical

/-! ## The colours that the rule allows -/

/-- An output of the rule never has less progress; a robot that stays OFF stays where it is. -/
theorem table_rank {μ : Mantissa} {p y : P} {c c' : HopColour} {O : HView}
    (T : TableT μ p c O (c', y)) : c.rank ≤ c'.rank ∧ (c'.rank = 0 → y = p) := by
  cases c with
  | off =>
    refine ⟨Nat.zero_le _, fun h0 => ?_⟩
    by_cases hb : HopBlocked p O
    · exact congrArg Prod.snd (T.1 hb)
    · have h1 : c' = .move 0 := (T.2 hb).1
      rw [h1] at h0; simp [HopColour.rank] at h0
  | move h =>
    have h1 : c' = .done h := congrArg Prod.fst (show (c', y) = (.done h, p) from T)
    subst h1; simp [HopColour.rank]
  | done h =>
    dsimp only [TableT] at T
    split at T
    · by_cases hb : SeesEarlier (.done h) O
      · have h1 : c' = .done h := congrArg Prod.fst (T.1 hb)
        subst h1; simp [HopColour.rank]
      · have h1 := (T.2 hb).1
        subst h1; simp [HopColour.rank]
    · have h1 : c' = .done h := congrArg Prod.fst T
      subst h1; simp [HopColour.rank]

/-- A robot that does not have to wait and has not ended its last hop makes progress. -/
theorem table_up {μ : Mantissa} {p y : P} {c c' : HopColour} {O : HView}
    (T : TableT μ p c O (c', y)) (h6 : c.rank < 6) (hb : c.rank = 0 → ¬ HopBlocked p O)
    (hs : 2 ≤ c.rank → ¬ SeesEarlier c O) : c.rank < c'.rank := by
  cases c with
  | off =>
    have h1 : c' = .move 0 := (T.2 (hb rfl)).1
    subst h1; simp [HopColour.rank]
  | move h =>
    have h1 : c' = .done h := congrArg Prod.fst (show (c', y) = (.done h, p) from T)
    subst h1; simp [HopColour.rank]
  | done h =>
    have h2 : (h : ℕ) + 1 < 3 := by simp only [HopColour.rank] at h6; omega
    dsimp only [TableT] at T
    rw [dite_eq_left h2] at T
    have h1 := (T.2 (hs (by simp [HopColour.rank]))).1
    subst h1; simp [HopColour.rank]; omega

theorem eq_done {c : HopColour} (h : 6 ≤ c.rank) : c = .done 2 := by
  cases c with
  | off => simp [HopColour.rank] at h
  | move i => simp only [HopColour.rank] at h; omega
  | done i =>
    simp only [HopColour.rank] at h
    congr 1; ext; simp; omega

/-! ## The setting -/

variable {k : ℕ} {μ : Mantissa} {alg : PlaneAlgo axes_mobility_async k} {ι : HopColour ≃ Fin alg.c}
  {r : PlaneMobilityRun axes_mobility_async alg}

/-- The **setting**: a run, from distinct points, of two or more robots with a program that agrees with
the rule. -/
structure DetectRun (μ : Mantissa) (ι : HopColour ≃ Fin alg.c)
    (r : PlaneMobilityRun axes_mobility_async alg) : Prop where
  agrees : AgreesT μ alg ι
  two : 2 ≤ k
  start : ∃ w : PlaneInstance k, Function.Injective w.start ∧
    r.c₀ = PlaneInstance.initialConf axes_mobility_async alg rfl w

/-- Robot `i` stands at its start and has no other target. -/
def Home (r : PlaneMobilityRun axes_mobility_async alg) (t : ℕ) (i : Fin k) : Prop :=
  (toState r t).pos i = (toState r 0).pos i ∧
    ∀ y, (toState r t).ph i = .moving y → y = (toState r 0).pos i

/-- A stored snapshot shows its owner as it is, and another robot at another point. -/
theorem DetectRun.looked (h : DetectRun μ ι r) {t : ℕ} {i : Fin k} {cf : Fin k → P × Fin alg.c}
    (hp : (toState r t).ph i = .looked cf) :
    cf i = (toState r t).snap i ∧ ∃ j, (cf i).1 ≠ (cf j).1 := by
  obtain ⟨w, hw, h0⟩ := h.start
  obtain ⟨e, hn⟩ := (hInv_run h.agrees hw r h0 t i).look cf hp
  have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 h.two
  obtain ⟨j, hj⟩ := exists_ne i
  refine ⟨e, j, dist_pos.1 ?_⟩
  have h1 := (Near.pair hj (hn i) (hn j)).1
  have h2 : 0 < dist (w.start i) (w.start j) := dist_pos.2 fun e => hj (hw e).symm
  linarith

/-- **One event, for one robot**: it keeps its colour, a stored snapshot, and its home; or it computes
by the rule. -/
theorem DetectRun.event (h : DetectRun μ ι r) (t : ℕ) (i : Fin k) :
    (hopColourAt ι r (t + 1) i = hopColourAt ι r t i ∧
      (∀ cf, (toState r t).ph i = .looked cf → (toState r (t + 1)).ph i = .looked cf) ∧
      (Home r t i → Home r (t + 1) i)) ∨
    ∃ cf y, (toState r t).ph i = .looked cf ∧ (toState r (t + 1)).ph i = .moving y ∧
      (toState r (t + 1)).pos i = (toState r t).pos i ∧
      TableT μ ((toState r t).pos i) (hopColourAt ι r t i) (recol ι (viewOf cf i))
        (hopColourAt ι r (t + 1) i, y) := by
  have col : (toState r (t + 1)).col i = (toState r t).col i →
      hopColourAt ι r (t + 1) i = hopColourAt ι r t i := fun e => congrArg ι.symm e
  cases hopStep_of_run h.agrees r t with
  | rest e => exact .inl ⟨col (by rw [e]), by rw [e]; exact fun _ h => h, by
      unfold Home; rw [e]; exact id⟩
  | look j hj hp hc hh =>
    refine .inl ⟨col (by rw [hc]), fun cf hcf => ?_, fun H => ?_⟩
    · have : i ≠ j := by rintro rfl; rw [hj] at hcf; cases hcf
      rw [hh, Function.update_of_ne this]; exact hcf
    · refine ⟨by rw [hp]; exact H.1, fun y hy => ?_⟩
      by_cases hij : i = j
      · subst hij; rw [hh, Function.update_self] at hy; cases hy
      · rw [hh, Function.update_of_ne hij] at hy; exact H.2 y hy
  | compute j cf c' y hj hp hc hh hT =>
    by_cases hij : i = j
    · subst hij
      obtain ⟨e, hne⟩ := h.looked hj
      have T := hT hne
      refine .inr ⟨cf, y, hj, by rw [hh, Function.update_self], by rw [hp], ?_⟩
      rw [e] at T
      have e2 : hopColourAt ι r (t + 1) i = ι.symm c' := by
        change ι.symm ((toState r (t + 1)).col i) = _
        rw [hc, Function.update_self]
      rw [e2]; exact T
    · refine .inl ⟨col (by rw [hc, Function.update_of_ne hij]), fun cf hcf => ?_, fun H => ?_⟩
      · rw [hh, Function.update_of_ne hij]; exact hcf
      · refine ⟨by rw [hp]; exact H.1, fun y hy => ?_⟩
        rw [hh, Function.update_of_ne hij] at hy; exact H.2 y hy
  | advance j y q hj hq hp hc hh =>
    refine .inl ⟨col (by rw [hc]), fun cf hcf => by rw [hh]; exact hcf, fun H => ?_⟩
    refine ⟨?_, fun y hy => H.2 y (by rw [hh] at hy; exact hy)⟩
    by_cases hij : i = j
    · subst hij
      rw [H.2 y hj, H.1, segment_same] at hq
      rw [hp, Function.update_self]; exact hq
    · rw [hp, Function.update_of_ne hij]; exact H.1
  | arrive j y q hj hq hp hc hh =>
    refine .inl ⟨col (by rw [hc]), fun cf hcf => ?_, fun H => ?_⟩
    · have : i ≠ j := by rintro rfl; rw [hj] at hcf; cases hcf
      rw [hh, Function.update_of_ne this]; exact hcf
    · by_cases hij : i = j
      · subst hij
        refine ⟨?_, fun y hy => ?_⟩
        · rw [hp, Function.update_self]
          rcases hq with rfl | ⟨rfl, -⟩
          · exact H.2 _ hj
          · exact H.1
        · rw [hh, Function.update_self] at hy; cases hy
      · refine ⟨by rw [hp, Function.update_of_ne hij]; exact H.1, fun y hy => ?_⟩
        rw [hh, Function.update_of_ne hij] at hy; exact H.2 y hy

/-- **Progress never decreases.** -/
theorem DetectRun.rank_mono (h : DetectRun μ ι r) (i : Fin k) {t t' : ℕ} (ht : t ≤ t') :
    (hopColourAt ι r t i).rank ≤ (hopColourAt ι r t' i).rank := by
  induction ht with
  | refl => exact le_rfl
  | @step m _ ih =>
    refine ih.trans ?_
    rcases h.event m i with ⟨e, -⟩ | ⟨cf, y, -, -, -, T⟩
    · rw [e]
    · exact (table_rank T).1

/-- **An OFF robot stands at its start.** -/
theorem DetectRun.home (h : DetectRun μ ι r) (i : Fin k) :
    ∀ t, (hopColourAt ι r t i).rank = 0 → Home r t i
  | 0, _ => ⟨rfl, fun y hy => by cases hy⟩
  | t + 1, h0 => by
    have h1 := h.rank_mono i (Nat.le_add_right t 1)
    have H := h.home i t (by omega)
    rcases h.event t i with ⟨-, -, e⟩ | ⟨cf, y, -, h2, h3, T⟩
    · exact e H
    · refine ⟨h3.trans H.1, fun z hz => ?_⟩
      rw [h2] at hz
      cases hz
      exact ((table_rank T).2 h0).trans H.1

/-! ## Epochs -/

/-- **In an epoch every robot computes by the rule from a Look taken in the epoch.** -/
theorem DetectRun.epoch_table (h : DetectRun μ ι r) {u v : ℕ}
    (hE : PlaneMobilityRun.EpochOn r Set.univ u v) (i : Fin k) :
    ∃ a c y, u ≤ a ∧ a ≤ c ∧ c < v ∧
      TableT μ ((toState r a).pos i) (hopColourAt ι r a i)
        (recol ι (viewOf (toState r a).snap i)) (hopColourAt ι r (c + 1) i, y) := by
  rcases hE.2 i trivial with ⟨t, -, hh, -⟩ | ⟨a, b, h1, h2, h3, ⟨h4, h5⟩, -, y, h6⟩
  · exact absurd hh (by decide)
  have hl : (toState r (a + 1)).ph i = .looked (toState r a).snap := by
    change toPhase alg ((r.state (a + 1)).phase i) = _
    have : r.state (a + 1) = ⟨(r.state a).conf, Function.update (r.state a).phase i
        (.looked (r.adv a) (r.state a).seen)⟩ := by
      change (r.state a).mrun _ _ r.data (r.adv a) a (r.ev a) = _
      rw [h4]; simp only [EState.mrun, EState.run, h5]
    rw [this]
    simp only [Function.update_self]
    rfl
  have hm : (toState r b).ph i = .moving y := congrArg (toPhase alg) h6
  have hab : a ≠ b := by
    rintro rfl
    have : (toState r a).ph i = .idle := congrArg (toPhase alg) h5
    rw [this] at hm; cases hm
  have key : ∀ m, a + 1 ≤ m → m ≤ b → (toState r m).ph i = .looked (toState r a).snap ∨
      ∃ c y, a ≤ c ∧ c < b ∧ TableT μ ((toState r a).pos i) (hopColourAt ι r a i)
        (recol ι (viewOf (toState r a).snap i)) (hopColourAt ι r (c + 1) i, y) := by
    intro m hm
    induction hm with
    | refl => exact fun _ => .inl hl
    | @step m hm ih =>
      intro hmb
      have hm' : a + 1 ≤ m := hm
      rcases ih (by omega) with e | e
      · rcases h.event m i with ⟨-, e2, -⟩ | ⟨cf, z, e1, -, -, T⟩
        · exact .inl (e2 _ e)
        · rw [e] at e1
          cases e1
          have e3 := (h.looked e).1
          have p1 : (toState r a).pos i = (toState r m).pos i := congrArg Prod.fst e3
          have p2 : hopColourAt ι r a i = hopColourAt ι r m i :=
            congrArg (fun x => ι.symm x.2) e3
          rw [p1, p2]
          exact .inr ⟨m, z, by omega, by omega, T⟩
      · exact .inr e
  rcases key b (by omega) le_rfl with e | ⟨c, z, e1, e2, T⟩
  · rw [hm] at e; cases e
  · exact ⟨a, c, z, h1, e1, by omega, T⟩

/-- A robot of a view is a robot of the team, with its position and colour. -/
theorem mem_recol_view {a : ℕ} {i : Fin k} {x : P × HopColour}
    (hx : x ∈ recol ι (viewOf (toState r a).snap i)) :
    ∃ j, x = ((toState r a).pos j, hopColourAt ι r a j) := by
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨j, -, rfl⟩ := LayerRun.mem_view_iff hz
  exact ⟨j, rfl⟩

/-- **An epoch raises the least progress**, once nobody shows OFF. -/
theorem DetectRun.epoch_up (h : DetectRun μ ι r) {u v n : ℕ}
    (hE : PlaneMobilityRun.EpochOn r Set.univ u v) (h1 : 1 ≤ n) (h6 : n < 6)
    (hn : ∀ i, n ≤ (hopColourAt ι r u i).rank) (i : Fin k) :
    n + 1 ≤ (hopColourAt ι r v i).rank := by
  obtain ⟨a, c, y, hua, hac, hcv, T⟩ := h.epoch_table hE i
  have m1 := h.rank_mono i (show c + 1 ≤ v from hcv)
  have m2 := h.rank_mono i (show a ≤ c + 1 by omega)
  have low : ∀ j, n ≤ (hopColourAt ι r a j).rank := fun j => (hn j).trans (h.rank_mono j hua)
  by_cases hc : n + 1 ≤ (hopColourAt ι r a i).rank
  · omega
  · have := low i
    have := table_up T (by omega) (fun h0 => by omega) fun _ ⟨x, hx, hlt⟩ => by
      obtain ⟨j, rfl⟩ := mem_recol_view hx
      have := low j
      dsimp only at hlt
      omega
    omega

/-- After an epoch a robot that showed `move 0` has ended hop 0. -/
theorem DetectRun.epoch_move (h : DetectRun μ ι r) {u v : ℕ}
    (hE : PlaneMobilityRun.EpochOn r Set.univ u v) {i : Fin k}
    (hi : 1 ≤ (hopColourAt ι r u i).rank) : 2 ≤ (hopColourAt ι r v i).rank := by
  obtain ⟨a, c, y, hua, hac, hcv, T⟩ := h.epoch_table hE i
  have m1 := h.rank_mono i (show c + 1 ≤ v from hcv)
  have m2 := h.rank_mono i (show a ≤ c + 1 by omega)
  have m3 := h.rank_mono i hua
  by_cases hc : 2 ≤ (hopColourAt ι r a i).rank
  · omega
  · have := table_up T (by omega) (fun h0 => by omega) (fun h2 => absurd h2 hc)
    omega

/-- The OFF robots. -/
def offs (ι : HopColour ≃ Fin alg.c) (r : PlaneMobilityRun axes_mobility_async alg) (t : ℕ) :
    Finset (Fin k) := Finset.univ.filter fun i => (hopColourAt ι r t i).rank = 0

theorem mem_offs {t : ℕ} {i : Fin k} : i ∈ offs ι r t ↔ (hopColourAt ι r t i).rank = 0 := by
  simp [offs]

/-- **Progress of hop 0**: in two epochs one more robot starts hop 0, if any shows OFF. -/
theorem DetectRun.two_epochs (h : DetectRun μ ι r) {u v w : ℕ}
    (h1 : PlaneMobilityRun.EpochOn r Set.univ u v) (h2 : PlaneMobilityRun.EpochOn r Set.univ v w) :
    (offs ι r w).card ≤ (offs ι r u).card - 1 := by
  by_contra hcon
  push Not at hcon
  have huw : u ≤ w := h1.1.trans h2.1
  have hsub : offs ι r w ⊆ offs ι r u := fun i hi => mem_offs.2 (by
    have := h.rank_mono i huw
    have := mem_offs.1 hi
    omega)
  have heq : offs ι r w = offs ι r u := Finset.eq_of_subset_of_card_le hsub (by omega)
  obtain ⟨x, hx, hmax⟩ := (offs ι r w).exists_max_image (fun i => ‖(toState r 0).pos i‖)
    (Finset.card_pos.1 (by omega))
  obtain ⟨a, c, y, hva, hac, hcw, T⟩ := h.epoch_table h2 x
  -- during the second epoch only robots that stay OFF can block
  have key : ∀ j, (hopColourAt ι r a j).rank < 2 → j ∈ offs ι r w ∧
      (toState r a).pos j = (toState r 0).pos j := by
    intro j hj
    have hm := h.rank_mono j hva
    have hju : (hopColourAt ι r u j).rank = 0 := by
      by_contra h0
      have := h.epoch_move h1 (i := j) (by omega)
      omega
    have hjw : j ∈ offs ι r w := by rw [heq]; exact mem_offs.2 hju
    have h3 := h.rank_mono j (show a ≤ w by omega)
    have h4 := mem_offs.1 hjw
    exact ⟨hjw, (h.home j a (by omega)).1⟩
  have hxw := mem_offs.1 hx
  have m1 := h.rank_mono x (show c + 1 ≤ w from hcw)
  have m2 := h.rank_mono x (show a ≤ w by omega)
  have := table_up T (by omega) (fun _ => ?_) (fun h2 => by omega)
  · omega
  rintro ⟨p, hp, q, hq, hpq, hp2, hq2, hb⟩
  obtain ⟨j, rfl⟩ := mem_recol_view hp
  obtain ⟨l, rfl⟩ := mem_recol_view hq
  obtain ⟨j1, j2⟩ := key j hp2
  obtain ⟨l1, l2⟩ := key l hq2
  dsimp only at hpq hb
  rw [j2, l2] at hpq hb
  rw [(key x (by omega)).2] at hb
  exact lt_irrefl _ (LayerRun.norm_lt_of_between hpq hb (hmax j j1) (hmax l l1))

/-- Once nobody shows OFF, `6 - n` epochs are enough, `n` the least progress. -/
theorem DetectRun.last_hops (h : DetectRun μ ι r) : ∀ m n u v, 1 ≤ n → 6 ≤ n + m →
    (∀ i, n ≤ (hopColourAt ι r u i).rank) → PlaneMobilityRun.EpochsOn r Set.univ m u v →
      ∀ i, 6 ≤ (hopColourAt ι r v i).rank := by
  intro m
  induction m with
  | zero => exact fun n u v _ h6 hn hE i => (h6.trans (hn i)).trans (h.rank_mono i hE)
  | succ m ih =>
    rintro n u v h1 h6 hn ⟨w, hw, hE⟩
    by_cases hn6 : n < 6
    · exact ih (n + 1) w v (by omega) (by omega) (h.epoch_up hw h1 hn6 hn) hE
    · exact ih n w v h1 (by omega) (fun i => (hn i).trans (h.rank_mono i hw.1)) hE

/-- With at most `m` OFF robots, `2 m + 5` epochs are enough, and so is every larger number. -/
theorem DetectRun.all_hops (h : DetectRun μ ι r) {N : ℕ} (hN : 5 ≤ N) : ∀ m u v,
    (offs ι r u).card ≤ m → PlaneMobilityRun.EpochsOn r Set.univ (N + 2 * m) u v →
      ∀ i, 6 ≤ (hopColourAt ι r v i).rank := by
  intro m
  induction m with
  | zero =>
    intro u v hm hE
    refine h.last_hops N 1 u v le_rfl (by omega) (fun i => ?_) hE
    by_contra h0
    have : i ∈ offs ι r u := mem_offs.2 (by omega)
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hm)] at this
    simp at this
  | succ m ih =>
    rintro u v hm ⟨w₁, h1, w₂, h2, h3⟩
    have := h.two_epochs h1 h2
    exact ih w₂ v (by omega) h3

/-- **All robots, faulty ones included, have ended their last hop after `2 k + 5` epochs**, and after
`N + 2 k` epochs for every `N ≥ 5`. -/
theorem DetectRun.all_done (h : DetectRun μ ι r) {N : ℕ} (hN : 5 ≤ N) {T : ℕ}
    (hE : PlaneMobilityRun.EpochsOn r Set.univ (N + 2 * k) 0 T) {t : ℕ} (ht : T ≤ t) (i : Fin k) :
    hopColourAt ι r t i = .done 2 :=
  eq_done ((h.all_hops hN k 0 T ((Finset.card_le_univ _).trans (by simp)) hE i).trans
    (h.rank_mono i ht))

/-- **Detect** for hop rule T, for every mantissa: progress never decreases, and after `4 k + 16`
epochs every robot has ended its last hop. -/
theorem hopDetect_stmtT : HopDetectStmtT := by
  intro μ k alg ι hk hA w hw r hr
  have h : DetectRun μ ι r := ⟨hA, hk, w, hw, hr.1⟩
  refine ⟨fun t t' i ht => h.rank_mono i ht, fun T hT t ht i => ?_⟩
  have e : 4 * k + 16 = (2 * k + 16) + 2 * k := by ring
  rw [e] at hT
  exact h.all_done (by omega) hT ht i

end

end MobilityMatters.Survey.MutualVisibility.MobilityAsync.HopDetect

module

public import MobilityMatters.Survey.PatternFormation.OneAxisAPF.Bridge

@[expose] public section

/-!
# One-axis pattern formation: a batch certificate forms the pattern

Hub task 1714 (split, debasish).  One-axis analogue of `ChiralityRule.batch_solves`
(`ChiralityBatch.lean`) and `AsyncDisorientedRule.batch_solves` (`AsyncDisorientedBatch.lean`),
the methodology of [Cicerone2020Methodology] Thm 1 read with fixed straight-line targets, for the
global abstraction `EventAbs` of the one-axis model (ASYNC, non-rigid `δ = 1`, the frame's East
bit chosen at every *Look*).

A certificate gives a class `Good` of configurations on which the rule's target does not depend
on the East bit (`agree`), a measure, and
* `final`: a good configuration in which the rule moves nobody is similar to `F`;
* `keep`: while the batch of moves of a good configuration `c` is unfinished, every robot that
  looks (with either bit) computes the same target as in `c`;
* `next`: the configuration in which every robot reached its target is good, of smaller measure;
* `start`: every configuration of distinct points is good, or it is a **symmetry break**: one
  robot `m` moves (towards a target that may depend on its bit), every other robot stays for
  both bits, the configuration with `m` on its target is good, and as soon as `m` has left its
  position along its segment (target not yet reached) the configuration is good, `m` keeps its
  target and the others stay ([Flocchini2008Arbitrary] §5.2.1, GetUnbalanced and
  SameVerticalAxis: a robot moves to its local right).
-/

namespace MobilityMatters.Survey.PatternFormation.OneAxisAPF

open Classical MobilityMatters.Plane

/-- The target of robot `i` in the configuration `c`, for the East bit `b`. -/
noncomputable def tgt {n : ℕ} (R : OneAxisRule) (F : Multiset P) (c : Fin n → P) (i : Fin n)
    (b : Bool) : P :=
  R.globalDest F (Finset.univ.image c) (c i) b

/-- `c'` is an unfinished intermediate configuration of the batch from `c` (targets read with
the bit `true`): every robot stands on the segment from its position in `c` to its target, and
some robot has not reached it. -/
def BatchInter {n : ℕ} (R : OneAxisRule) (F : Multiset P) (c c' : Fin n → P) : Prop :=
  (∀ i, c' i ∈ segment ℝ (c i) (tgt R F c i true)) ∧ ∃ i, c' i ≠ tgt R F c i true

/-- A one-axis batch certificate for the rule `R`, the pattern `F` and `n` robots. -/
structure Cert (R : OneAxisRule) (F : Multiset P) (n : ℕ) where
  Good : (Fin n → P) → Prop
  measure : (Fin n → P) → ℕ
  agree : ∀ c, Good c → ∀ i, tgt R F c i false = tgt R F c i true
  final : ∀ c, Good c → (∀ i, tgt R F c i true = c i) → Specs.SimilarTo c F
  keep : ∀ c, Good c → ∀ c', BatchInter R F c c' → ∀ i b, tgt R F c' i b = tgt R F c i true
  next : ∀ c, Good c → (∃ i, tgt R F c i true ≠ c i) →
    Good (fun i => tgt R F c i true) ∧ measure (fun i => tgt R F c i true) < measure c
  start : ∀ c : Fin n → P, Function.Injective c → Good c ∨
    ∃ m, (∀ i, i ≠ m → ∀ b, tgt R F c i b = c i) ∧ ∀ b, tgt R F c m b ≠ c m ∧
      Good (Function.update c m (tgt R F c m b)) ∧
      ∀ q ∈ segment ℝ (c m) (tgt R F c m b), q ≠ c m → q ≠ tgt R F c m b →
        Good (Function.update c m q) ∧
        tgt R F (Function.update c m q) m true = tgt R F c m b ∧
        ∀ i, i ≠ m → tgt R F (Function.update c m q) i true = c i

/-! ## Proof: the batch invariant on the global abstraction

| Source | Lean name | Status |
| --- | --- | --- |
| [Cicerone2020Methodology] Thm 1 read with fixed targets; [Flocchini2008Arbitrary] §5.2 run argument | `formsAt_of_cert` | PROVED (for any rule with a `Cert`; every fair `EventAbs` run from distinct idle starts) |
| one event keeps the batch invariant | `cinv_step` | PROVED (helper) |
| a finished batch starts the next one | `cinv_rebase` | PROVED (helper) |
| every batch ends (fairness, non-rigid progress `≥ min(1, remaining)`) | `cert_batch_ends` | PROVED (helper) |
| measure induction; a fixed good configuration stays (both East bits, `agree`) | `cert_goal`, `cfix_step` | PROVED (helper) |
| symmetry break: until `m` leaves, the start; then a good configuration with the invariant | `cpre_step` | PROVED (helper) |

The invariant `CInv` of the batch from `c` (as `BatchInvAt` of `ChiralityBatch.lean`, on the
global state of `EventAbs`): each robot, the target of its held snapshot (for the bit of its
*Look*) and its pending move lie, in this order, between its place in `c` and its target in `c`.
-/

open MobilityMatters.Survey.Gathering MobilityMatters.Assemble.PlaneEvents in
/-- One robot across one event of the global abstraction: unchanged, progressing along its
move, arriving, looking, or computing. -/
theorem cert_gstep_cases {n : ℕ} (out : EventAbs.Snap n Unit → Fin n → Bool → Unit × P)
    (g : EventAbs.GS n Unit) (tr : Fin n → ℝ) (bit : Fin n → Bool) (e : Ev n P) (j : Fin n) :
    ((EventAbs.gstep out g tr bit e).pos j = g.pos j ∧
        (EventAbs.gstep out g tr bit e).ph j = g.ph j) ∨
    (∃ y, g.ph j = .moving y ∧ (EventAbs.gstep out g tr bit e).ph j = .moving y ∧
        (EventAbs.gstep out g tr bit e).pos j ∈ segment ℝ (g.pos j) y) ∨
    (∃ y, g.ph j = .moving y ∧ (EventAbs.gstep out g tr bit e).ph j = .idle ∧
        (EventAbs.gstep out g tr bit e).pos j = y) ∨
    (g.ph j = .idle ∧
        (EventAbs.gstep out g tr bit e).ph j = .looked (tr j) (bit j) (EventAbs.cur g) ∧
        (EventAbs.gstep out g tr bit e).pos j = g.pos j) ∨
    (∃ τ b cf, g.ph j = .looked τ b cf ∧
        (EventAbs.gstep out g tr bit e).ph j = .moving (stopPoint (cf j).1 (out cf j b).2 τ 1) ∧
        (EventAbs.gstep out g tr bit e).pos j = g.pos j) := by
  cases e with
  | idle => exact Or.inl ⟨rfl, rfl⟩
  | look i =>
    by_cases hij : i = j
    · subst hij
      cases hp : g.ph i with
      | idle => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, by simp [EventAbs.gstep, hp],
          by simp [EventAbs.gstep, hp]⟩)))
      | looked τ b cf => exact Or.inl ⟨by simp [EventAbs.gstep, hp], by simp [EventAbs.gstep, hp]⟩
      | moving y => exact Or.inl ⟨by simp [EventAbs.gstep, hp], by simp [EventAbs.gstep, hp]⟩
    · left
      cases hp : g.ph i <;> simp [EventAbs.gstep, hp, Function.update_of_ne (Ne.symm hij)]
  | compute i =>
    by_cases hij : i = j
    · subst hij
      cases hp : g.ph i with
      | idle => exact Or.inl ⟨by simp [EventAbs.gstep, hp], by simp [EventAbs.gstep, hp]⟩
      | looked τ b cf => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨τ, b, cf, rfl,
          by simp [EventAbs.gstep, hp], by simp [EventAbs.gstep, hp]⟩)))
      | moving y => exact Or.inl ⟨by simp [EventAbs.gstep, hp], by simp [EventAbs.gstep, hp]⟩
    · left
      cases hp : g.ph i <;> simp [EventAbs.gstep, hp, Function.update_of_ne (Ne.symm hij)]
  | progress i q =>
    by_cases hij : i = j
    · subst hij
      cases hp : g.ph i with
      | idle => exact Or.inl ⟨by simp [EventAbs.gstep, hp], by simp [EventAbs.gstep, hp]⟩
      | looked τ b cf => exact Or.inl ⟨by simp [EventAbs.gstep, hp], by simp [EventAbs.gstep, hp]⟩
      | moving y =>
        by_cases hq : q ∈ segment ℝ (g.pos i) y
        · exact Or.inr (Or.inl ⟨y, rfl, by simp [EventAbs.gstep, hp, hq],
            by simp [EventAbs.gstep, hp, hq]⟩)
        · exact Or.inl ⟨by simp [EventAbs.gstep, hp, hq], by simp [EventAbs.gstep, hp, hq]⟩
    · left
      cases hp : g.ph i with
      | idle => simp [EventAbs.gstep, hp]
      | looked τ b cf => simp [EventAbs.gstep, hp]
      | moving y =>
        by_cases hq : q ∈ segment ℝ (g.pos i) y
        · simp [EventAbs.gstep, hp, hq, Function.update_of_ne (Ne.symm hij)]
        · simp [EventAbs.gstep, hp, hq]
  | arrive i =>
    by_cases hij : i = j
    · subst hij
      cases hp : g.ph i with
      | idle => exact Or.inl ⟨by simp [EventAbs.gstep, hp], by simp [EventAbs.gstep, hp]⟩
      | looked τ b cf => exact Or.inl ⟨by simp [EventAbs.gstep, hp], by simp [EventAbs.gstep, hp]⟩
      | moving y => exact Or.inr (Or.inr (Or.inl ⟨y, rfl, by simp [EventAbs.gstep, hp],
          by simp [EventAbs.gstep, hp]⟩))
    · left
      cases hp : g.ph i <;> simp [EventAbs.gstep, hp, Function.update_of_ne (Ne.symm hij)]

open MobilityMatters.Survey.Gathering in
/-- The **per-robot invariant of the batch from `c`** in the global state `s`: robot `j` stands
between its position in `c` and its target; a held snapshot was taken where it stands and leads
to a point between its position and its target in `c`; a pending move goes to such a point. -/
def CInv {n : ℕ} (R : OneAxisRule) (F : Multiset P) (c : Fin n → P) (s : EventAbs.GS n Unit)
    (j : Fin n) : Prop :=
  Wbtw ℝ (c j) (s.pos j) (tgt R F c j true) ∧
  (∀ τ b cf, s.ph j = .looked τ b cf → (cf j).1 = s.pos j ∧
      Wbtw ℝ (c j) (s.pos j) (R.out F cf j b).2 ∧
      Wbtw ℝ (c j) (R.out F cf j b).2 (tgt R F c j true)) ∧
  (∀ y, s.ph j = .moving y → Wbtw ℝ (c j) (s.pos j) y ∧ Wbtw ℝ (c j) y (tgt R F c j true))

open MobilityMatters.Survey.Gathering MobilityMatters.Assemble.PlaneEvents in
/-- **One event keeps the invariant of an unfinished batch**, and no robot moves away from its
target. -/
theorem cinv_step {n : ℕ} (R : OneAxisRule) (F : Multiset P) (c : Fin n → P)
    (hkeep : ∀ c', BatchInter R F c c' → ∀ i b, tgt R F c' i b = tgt R F c i true)
    (s : EventAbs.GS n Unit) (tr : Fin n → ℝ) (bit : Fin n → Bool) (e : Ev n P)
    (hI : ∀ j, CInv R F c s j) (hun : ∃ i, s.pos i ≠ tgt R F c i true) (j : Fin n) :
    CInv R F c (EventAbs.gstep (R.out F) s tr bit e) j ∧
      dist ((EventAbs.gstep (R.out F) s tr bit e).pos j) (tgt R F c j true) ≤
        dist (s.pos j) (tgt R F c j true) := by
  have hcase := cert_gstep_cases (R.out F) s tr bit e j
  generalize EventAbs.gstep (R.out F) s tr bit e = s' at hcase ⊢
  obtain ⟨ha, hb, hc⟩ := hI j
  rcases hcase with ⟨h1, h2⟩ | ⟨y, h1, h2, h3⟩ | ⟨y, h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨τ, b, cf, h1, h2, h3⟩
  · unfold CInv; rw [h1, h2]; exact ⟨⟨ha, hb, hc⟩, le_rfl⟩
  · obtain ⟨hc1, hc2⟩ := hc y h1
    have hw := mem_segment_iff_wbtw.1 h3
    have hpqg := (hc2.trans_left_right hc1).trans_left hw
    have hcqy := hc1.trans_right hw
    unfold CInv; rw [h2]
    refine ⟨⟨hc2.trans_left hcqy, fun τ b cf h => (by cases h), fun y' h => ?_⟩, ?_⟩
    · cases h; exact ⟨hcqy, hc2⟩
    · have := hpqg.dist_add_dist
      linarith [dist_nonneg (x := s.pos j) (y := s'.pos j)]
  · obtain ⟨hc1, hc2⟩ := hc y h1
    unfold CInv; rw [h2, h3]
    refine ⟨⟨hc2, fun τ b cf h => (by cases h), fun y' h => by cases h⟩, ?_⟩
    have := (hc2.trans_left_right hc1).dist_add_dist
    linarith [dist_nonneg (x := s.pos j) (y := y)]
  · have hx : ∀ b, tgt R F s.pos j b = tgt R F c j true :=
      hkeep s.pos ⟨fun i => mem_segment_iff_wbtw.2 (hI i).1, hun⟩ j
    unfold CInv; rw [h2, h3]
    refine ⟨⟨ha, fun τ b cf h => ?_, fun y' h => by cases h⟩, le_rfl⟩
    cases h
    refine ⟨rfl, ?_, ?_⟩
    · show Wbtw ℝ (c j) (s.pos j) (tgt R F s.pos j (bit j))
      rw [hx]; exact ha
    · show Wbtw ℝ (c j) (tgt R F s.pos j (bit j)) (tgt R F c j true)
      rw [hx]; exact wbtw_self_right ℝ _ _
  · obtain ⟨hcf1, hb1, hb2⟩ := hb τ b cf h1
    unfold CInv; rw [h2, h3]
    refine ⟨⟨ha, fun τ' b' cf' h => (by cases h), fun y' h => ?_⟩, le_rfl⟩
    cases h
    have hw : Wbtw ℝ (s.pos j) (stopPoint (cf j).1 (R.out F cf j b).2 τ 1)
        (R.out F cf j b).2 := by
      rw [← hcf1]; exact mem_segment_iff_wbtw.1 (stopPoint_mem_segment _ _ _ _)
    exact ⟨hb1.trans_right_left hw, hb2.trans_left (hb1.trans_right hw)⟩

open MobilityMatters.Survey.Gathering in
/-- **When every robot has reached its target, the invariant holds for the next batch**: a stale
snapshot or pending move of the finished batch leads to the robot's own position. -/
theorem cinv_rebase {n : ℕ} (R : OneAxisRule) (F : Multiset P) (c : Fin n → P)
    (s : EventAbs.GS n Unit) (hI : ∀ j, CInv R F c s j)
    (hdone : ∀ j, s.pos j = tgt R F c j true) (j : Fin n) :
    CInv R F (fun i => tgt R F c i true) s j := by
  obtain ⟨-, hb, hc⟩ := hI j
  refine ⟨?_, ?_, ?_⟩
  · show Wbtw ℝ (tgt R F c j true) (s.pos j) _
    rw [hdone j]; exact wbtw_self_left ℝ _ _
  · intro τ b cf hph
    obtain ⟨h0, h1, h2⟩ := hb τ b cf hph
    rw [hdone j] at h1
    have hx := (wbtw_swap_right_iff ℝ (c j)).1 ⟨h1, h2⟩
    show _ ∧ Wbtw ℝ (tgt R F c j true) _ _ ∧ Wbtw ℝ (tgt R F c j true) _ _
    rw [hdone j, ← hx]
    exact ⟨h0.trans (hdone j), wbtw_self_left ℝ _ _, wbtw_self_left ℝ _ _⟩
  · intro y hph
    obtain ⟨h1, h2⟩ := hc y hph
    rw [hdone j] at h1
    have hx := (wbtw_swap_right_iff ℝ (c j)).1 ⟨h1, h2⟩
    show Wbtw ℝ (tgt R F c j true) _ _ ∧ Wbtw ℝ (tgt R F c j true) _ _
    rw [hdone j, ← hx]
    exact ⟨wbtw_self_left ℝ _ _, wbtw_self_left ℝ _ _⟩

open MobilityMatters.Survey.Gathering in
/-- **A pending move is completed**: a robot moving to `y` stands at `y` at some later time. -/
theorem cert_arrives {n : ℕ} {out : EventAbs.Snap n Unit → Fin n → Bool → Unit × P}
    {g : ℕ → EventAbs.GS n Unit} {tr : ℕ → Fin n → ℝ} {bit : ℕ → Fin n → Bool}
    {ev : ℕ → Assemble.PlaneEvents.Ev n P} (hR : EventAbs.IsRun out g tr bit ev) (j : Fin n)
    (a : ℕ) (y : P) (h : (g a).ph j = .moving y) : ∃ t ≥ a, (g (t + 1)).pos j = y := by
  have key : ∀ m, (g (a + m)).ph j = .moving y ∨ ∃ t ≥ a, (g (t + 1)).pos j = y := by
    intro m
    induction m with
    | zero => exact Or.inl h
    | succ m ih =>
      rcases ih with ih | ih
      · have hs : g (a + (m + 1)) = EventAbs.gstep out (g (a + m)) (tr (a + m)) (bit (a + m))
            (ev (a + m)) := hR.step (a + m)
        rcases cert_gstep_cases out (g (a + m)) (tr (a + m)) (bit (a + m)) (ev (a + m)) j with
          ⟨-, h2⟩ | ⟨y', h1, h2, -⟩ | ⟨y', h1, -, h3⟩ | ⟨h1, -⟩ | ⟨τ, b, cf, h1, -⟩
        · left; rw [hs, h2, ih]
        · left; rw [ih] at h1; cases h1; rw [hs, h2]
        · right; rw [ih] at h1; cases h1
          exact ⟨a + m, by omega, by rw [hR.step]; exact h3⟩
        · rw [ih] at h1; cases h1
        · rw [ih] at h1; cases h1
      · exact Or.inr ih
  obtain ⟨t, ht, hev, y', hy'⟩ := hR.fair j a
  rcases key (t - a) with h' | h'
  · rw [show a + (t - a) = t by omega] at h'
    refine ⟨t, ht, ?_⟩
    rw [hR.step, hev]
    simp [EventAbs.gstep, h']
  · exact h'

open MobilityMatters.Survey.Gathering in
/-- **Every batch ends**: from an invariant time of the batch from `c`, some later time has every
robot at its target, with the invariant still holding. -/
theorem cert_batch_ends {n : ℕ} {R : OneAxisRule} {F : Multiset P}
    {g : ℕ → EventAbs.GS n Unit} {tr : ℕ → Fin n → ℝ} {bit : ℕ → Fin n → Bool}
    {ev : ℕ → Assemble.PlaneEvents.Ev n P} (hR : EventAbs.IsRun (R.out F) g tr bit ev)
    (c : Fin n → P)
    (hkeep : ∀ c', BatchInter R F c c' → ∀ i b, tgt R F c' i b = tgt R F c i true)
    (t0 : ℕ) (hI : ∀ j, CInv R F c (g t0) j) :
    ∃ T ≥ t0, (∀ j, (g T).pos j = tgt R F c j true) ∧ ∀ j, CInv R F c (g T) j := by
  by_contra hne
  push Not at hne
  have hall : ∀ m, (∀ j, CInv R F c (g (t0 + m)) j) ∧
      ∃ i, (g (t0 + m)).pos i ≠ tgt R F c i true := by
    intro m
    induction m with
    | zero =>
      refine ⟨hI, ?_⟩
      by_contra h
      push Not at h
      obtain ⟨i, hi⟩ := hne t0 le_rfl h
      exact hi (hI i)
    | succ m ih =>
      have hI' : ∀ j, CInv R F c (g (t0 + m + 1)) j := fun j => by
        rw [hR.step]; exact (cinv_step R F c hkeep _ _ _ _ ih.1 ih.2 j).1
      refine ⟨hI', ?_⟩
      by_contra h
      push Not at h
      obtain ⟨i, hi⟩ := hne (t0 + m + 1) (by omega) h
      exact hi (hI' i)
  have hinv : ∀ t ≥ t0, (∀ j, CInv R F c (g t) j) ∧ ∃ i, (g t).pos i ≠ tgt R F c i true := by
    intro t ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact hall m
  have hmono : ∀ j, ∀ a, t0 ≤ a → ∀ m, dist ((g (a + m)).pos j) (tgt R F c j true) ≤
      dist ((g a).pos j) (tgt R F c j true) := by
    intro j a ha m
    induction m with
    | zero => exact le_rfl
    | succ m ih =>
      have h := hinv (a + m) (by omega)
      have h2 := (cinv_step R F c hkeep _ (tr (a + m)) (bit (a + m)) (ev (a + m)) h.1 h.2 j).2
      rw [← hR.step] at h2
      exact h2.trans ih
  have hmono' : ∀ j a b, t0 ≤ a → a ≤ b → dist ((g b).pos j) (tgt R F c j true) ≤
      dist ((g a).pos j) (tgt R F c j true) := by
    intro j a b ha hab
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hab
    exact hmono j a ha m
  obtain ⟨j, hj⟩ : ∃ j, ∀ t ≥ t0, (g t).pos j ≠ tgt R F c j true := by
    by_contra h
    push Not at h
    choose tj htj using h
    obtain ⟨i, hi⟩ := (hinv (t0 + Finset.univ.sup tj) (by omega)).2
    apply hi
    have hle : tj i ≤ t0 + Finset.univ.sup tj :=
      le_trans (Finset.le_sup (Finset.mem_univ i)) (by omega)
    have := hmono' i (tj i) _ (htj i).1 hle
    rw [(htj i).2, dist_self] at this
    exact dist_le_zero.1 this
  have hstep : ∀ T ≥ t0, ∃ T' ≥ t0, dist ((g T').pos j) (tgt R F c j true) ≤
      dist ((g T).pos j) (tgt R F c j true) - 1 := by
    intro T hT
    obtain ⟨l, k, hl, hlk, hph, hev⟩ := EventAbs.activity hR j T
    have hk1 := EventAbs.target_after hR hph hev
    have hlI := hinv l (by omega)
    have hx : tgt R F (g l).pos j (bit l j) = tgt R F c j true :=
      hkeep (g l).pos ⟨fun i => mem_segment_iff_wbtw.2 (hlI.1 i).1, hlI.2⟩ j _
    have hkI := hinv k (by omega)
    have hpk : (g l).pos j = (g k).pos j := ((hkI.1 j).2.1 _ _ _ hph).1
    obtain ⟨y, hy⟩ : ∃ y, y = stopPoint ((g k).pos j) (tgt R F c j true) (tr l j) 1 := ⟨_, rfl⟩
    have hk1' : (g (k + 1)).ph j = .moving y := by
      rw [hk1, hy]
      show EventAbs.GPh.moving
        (stopPoint ((g l).pos j) (tgt R F (g l).pos j (bit l j)) (tr l j) 1) = _
      rw [hx, hpk]
    obtain ⟨t, ht, hpos⟩ := cert_arrives hR j (k + 1) y hk1'
    refine ⟨t + 1, by omega, ?_⟩
    rw [hpos]
    rcases stopPoint_reaches_or_far ((g k).pos j) (tgt R F c j true) (tr l j) 1 with h | h
    · exact absurd (hpos.trans (hy.trans h)) (hj (t + 1) (by omega))
    · rw [← hy] at h
      have hw : Wbtw ℝ ((g k).pos j) y (tgt R F c j true) := by
        rw [hy]; exact mem_segment_iff_wbtw.1 (stopPoint_mem_segment _ _ _ _)
      have := hw.dist_add_dist
      have := hmono' j T k hT (by omega)
      linarith
  have hiter : ∀ m : ℕ, ∃ T ≥ t0, dist ((g T).pos j) (tgt R F c j true) ≤
      dist ((g t0).pos j) (tgt R F c j true) - m := by
    intro m
    induction m with
    | zero => exact ⟨t0, le_rfl, by simp⟩
    | succ m ih =>
      obtain ⟨T, hT, hd⟩ := ih
      obtain ⟨T', hT', hd'⟩ := hstep T hT
      exact ⟨T', hT', by push_cast; linarith⟩
  obtain ⟨T, -, hd⟩ := hiter (⌊dist ((g t0).pos j) (tgt R F c j true)⌋₊ + 1)
  have := Nat.lt_floor_add_one (dist ((g t0).pos j) (tgt R F c j true))
  push_cast at hd
  linarith [dist_nonneg (x := (g T).pos j) (y := tgt R F c j true)]

open MobilityMatters.Survey.Gathering in
/-- A **fixed** global state for `c`: every robot stands at its place in `c`, and every held
snapshot and pending move leads there. -/
def CFix {n : ℕ} (R : OneAxisRule) (F : Multiset P) (c : Fin n → P) (s : EventAbs.GS n Unit) :
    Prop :=
  ∀ j, s.pos j = c j ∧ (∀ τ b cf, s.ph j = .looked τ b cf → (cf j).1 = c j ∧
      (R.out F cf j b).2 = c j) ∧ ∀ y, s.ph j = .moving y → y = c j

open MobilityMatters.Survey.Gathering MobilityMatters.Assemble.PlaneEvents in
/-- A configuration on which the rule moves nobody, for both bits, stays fixed. -/
theorem cfix_step {n : ℕ} (R : OneAxisRule) (F : Multiset P) (c : Fin n → P)
    (hagree : ∀ j b, tgt R F c j b = c j) (s : EventAbs.GS n Unit) (tr : Fin n → ℝ)
    (bit : Fin n → Bool) (e : Ev n P) (hF : CFix R F c s) :
    CFix R F c (EventAbs.gstep (R.out F) s tr bit e) := by
  have hpos : s.pos = c := funext fun i => (hF i).1
  intro j
  have hcase := cert_gstep_cases (R.out F) s tr bit e j
  generalize EventAbs.gstep (R.out F) s tr bit e = s' at hcase ⊢
  obtain ⟨ha, hb, hc⟩ := hF j
  rcases hcase with ⟨h1, h2⟩ | ⟨y, h1, h2, h3⟩ | ⟨y, h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨τ, b, cf, h1, h2, h3⟩
  · rw [h1, h2]; exact ⟨ha, hb, hc⟩
  · have hy := hc y h1
    rw [ha, hy, segment_same] at h3
    rw [h2]
    exact ⟨h3, fun _ _ _ h => (by cases h), fun y' h => by cases h; exact hy⟩
  · rw [h2, h3]
    exact ⟨hc y h1, fun _ _ _ h => (by cases h), fun y' h => by cases h⟩
  · rw [h2, h3]
    refine ⟨ha, fun τ b cf h => ?_, fun y h => by cases h⟩
    cases h
    refine ⟨ha, ?_⟩
    show tgt R F s.pos j (bit j) = c j
    rw [hpos]; exact hagree j (bit j)
  · obtain ⟨hcf, ho⟩ := hb τ b cf h1
    rw [h2, h3]
    refine ⟨ha, fun _ _ _ h => (by cases h), fun y h => ?_⟩
    cases h
    rw [hcf, ho]
    have := stopPoint_mem_segment (c j) (c j) τ 1
    rw [segment_same] at this
    exact this

open MobilityMatters.Survey.Gathering in
/-- **The batches of a certificate end in the pattern**: from an invariant time of the batch from
a good configuration, the positions become constant on a configuration similar to `F`. -/
theorem cert_goal {n : ℕ} {R : OneAxisRule} {F : Multiset P} (cert : Cert R F n)
    {g : ℕ → EventAbs.GS n Unit} {tr : ℕ → Fin n → ℝ} {bit : ℕ → Fin n → Bool}
    {ev : ℕ → Assemble.PlaneEvents.Ev n P} (hR : EventAbs.IsRun (R.out F) g tr bit ev) :
    ∀ m, ∀ c t, cert.measure c = m → cert.Good c → (∀ j, CInv R F c (g t) j) →
      ∃ T, (∀ i, ∀ t ≥ T, (g t).pos i = (g T).pos i) ∧ Specs.SimilarTo (g T).pos F := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro c t hm hG hI
  by_cases hfix : ∀ j, tgt R F c j true = c j
  · have hagree : ∀ j b, tgt R F c j b = c j := by
      intro j b
      cases b
      · rw [cert.agree c hG j]; exact hfix j
      · exact hfix j
    have hF0 : CFix R F c (g t) := by
      intro j
      obtain ⟨ha, hb, hc⟩ := hI j
      rw [hfix j] at ha
      have hp := (wbtw_self_iff ℝ).1 ha
      refine ⟨hp, fun τ b cf h => ?_, fun y h => ?_⟩
      · obtain ⟨h0, -, h2⟩ := hb τ b cf h
        rw [hfix j] at h2
        exact ⟨h0.trans hp, (wbtw_self_iff ℝ).1 h2⟩
      · obtain ⟨-, h2⟩ := hc y h
        rw [hfix j] at h2
        exact (wbtw_self_iff ℝ).1 h2
    have hS : ∀ u, CFix R F c (g (t + u)) := by
      intro u
      induction u with
      | zero => exact hF0
      | succ u ihu =>
        rw [show t + (u + 1) = t + u + 1 by omega, hR.step]
        exact cfix_step R F c hagree _ _ _ _ ihu
    refine ⟨t, fun i t' ht' => ?_, ?_⟩
    · obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le ht'
      rw [(hS u i).1, (hF0 i).1]
    · have : (g t).pos = c := funext fun i => (hF0 i).1
      rw [this]; exact cert.final c hG hfix
  · push Not at hfix
    obtain ⟨hG', hlt⟩ := cert.next c hG hfix
    obtain ⟨T, -, hdone, hIT⟩ := cert_batch_ends hR c (cert.keep c hG) t hI
    exact ih _ (hm ▸ hlt) _ T rfl hG' (cinv_rebase R F c (g T) hIT hdone)

open MobilityMatters.Survey.Gathering in
/-- The global state **before the symmetry-breaking robot `m` leaves its place** in the start
`c`: positions are `c`, every snapshot is `c`, the other robots' moves lead to their own places,
and `m`'s move goes towards one of its targets, away from `c m`. -/
def CPre {n : ℕ} (R : OneAxisRule) (F : Multiset P) (c : Fin n → P) (m : Fin n)
    (s : EventAbs.GS n Unit) : Prop :=
  s.pos = c ∧ (∀ j τ b cf, s.ph j = .looked τ b cf → (fun l => (cf l).1) = c) ∧
  (∀ j y, j ≠ m → s.ph j = .moving y → y = c j) ∧
  (∀ y, s.ph m = .moving y → ∃ b, Wbtw ℝ (c m) y (tgt R F c m b) ∧ y ≠ c m)

open MobilityMatters.Survey.Gathering MobilityMatters.Assemble.PlaneEvents in
/-- **One event of the symmetry break**: either `m` has not left its place, or the configuration
is a good one, from which the batch invariant holds. -/
theorem cpre_step {n : ℕ} (R : OneAxisRule) (F : Multiset P) (cert : Cert R F n)
    (c : Fin n → P) (m : Fin n) (hoth : ∀ i, i ≠ m → ∀ b, tgt R F c i b = c i)
    (hm : ∀ b, tgt R F c m b ≠ c m ∧ cert.Good (Function.update c m (tgt R F c m b)) ∧
      ∀ q ∈ segment ℝ (c m) (tgt R F c m b), q ≠ c m → q ≠ tgt R F c m b →
        cert.Good (Function.update c m q) ∧
        tgt R F (Function.update c m q) m true = tgt R F c m b ∧
        ∀ i, i ≠ m → tgt R F (Function.update c m q) i true = c i)
    (s : EventAbs.GS n Unit) (tr : Fin n → ℝ) (bit : Fin n → Bool) (e : Ev n P)
    (hP : CPre R F c m s) :
    CPre R F c m (EventAbs.gstep (R.out F) s tr bit e) ∨
      ∃ c1, cert.Good c1 ∧ ∀ j, CInv R F c1 (EventAbs.gstep (R.out F) s tr bit e) j := by
  obtain ⟨hpos, hlk, hmv, hmm⟩ := hP
  have hout : ∀ j τ b cf, s.ph j = .looked τ b cf →
      (cf j).1 = c j ∧ (R.out F cf j b).2 = tgt R F c j b := by
    intro j τ b cf h
    have hc := hlk j τ b cf h
    refine ⟨congrFun hc j, ?_⟩
    show tgt R F (fun l => (cf l).1) j b = _
    rw [hc]
  have hcase := fun j => cert_gstep_cases (R.out F) s tr bit e j
  generalize EventAbs.gstep (R.out F) s tr bit e = s' at hcase ⊢
  have hlk' : ∀ j τ b cf, s'.ph j = .looked τ b cf → (fun l => (cf l).1) = c := by
    intro j τ b cf h
    rcases hcase j with ⟨-, h2⟩ | ⟨y, -, h2, -⟩ | ⟨y, -, h2, -⟩ | ⟨-, h2, -⟩ |
        ⟨τ', b', cf', -, h2, -⟩
    · rw [h2] at h; exact hlk j τ b cf h
    · rw [h2] at h; cases h
    · rw [h2] at h; cases h
    · rw [h2] at h; cases h; exact hpos
    · rw [h2] at h; cases h
  have hoth' : ∀ j, j ≠ m → s'.pos j = c j ∧ ∀ y, s'.ph j = .moving y → y = c j := by
    intro j hj
    rcases hcase j with ⟨h1, h2⟩ | ⟨y, h1, h2, h3⟩ | ⟨y, h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
        ⟨τ, b, cf, h1, h2, h3⟩
    · rw [h1, h2]; exact ⟨congrFun hpos j, fun y h => hmv j y hj h⟩
    · have hy := hmv j y hj h1
      rw [congrFun hpos j, hy, segment_same] at h3
      rw [h2]
      exact ⟨Set.mem_singleton_iff.1 h3, fun y' h => by cases h; exact hy⟩
    · rw [h2, h3]; exact ⟨hmv j y hj h1, fun y' h => by cases h⟩
    · rw [h2, h3]; exact ⟨congrFun hpos j, fun y' h => by cases h⟩
    · obtain ⟨hc1, hc2⟩ := hout j τ b cf h1
      rw [h2, h3]
      refine ⟨congrFun hpos j, fun y' h => ?_⟩
      cases h
      rw [hc1, hc2, hoth j hj b]
      have := stopPoint_mem_segment (c j) (c j) τ 1
      rw [segment_same] at this
      exact this
  have hm' : (s'.pos m = c m ∧ ∀ y, s'.ph m = .moving y →
        ∃ b, Wbtw ℝ (c m) y (tgt R F c m b) ∧ y ≠ c m) ∨
      (s'.pos m ≠ c m ∧ ∃ b, Wbtw ℝ (c m) (s'.pos m) (tgt R F c m b) ∧
        (∀ τ b' cf, s'.ph m ≠ .looked τ b' cf) ∧
        ∀ y, s'.ph m = .moving y → Wbtw ℝ (c m) (s'.pos m) y ∧ Wbtw ℝ (c m) y (tgt R F c m b)) := by
    rcases hcase m with ⟨h1, h2⟩ | ⟨y, h1, h2, h3⟩ | ⟨y, h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
        ⟨τ, b, cf, h1, h2, h3⟩
    · left; rw [h1, h2]; exact ⟨congrFun hpos m, hmm⟩
    · obtain ⟨b, hw, hne⟩ := hmm y h1
      rw [congrFun hpos m] at h3
      have hq := mem_segment_iff_wbtw.1 h3
      by_cases hqm : s'.pos m = c m
      · left; rw [h2]; exact ⟨hqm, fun y' h => by cases h; exact ⟨b, hw, hne⟩⟩
      · right; rw [h2]
        exact ⟨hqm, b, hw.trans_left hq, fun τ b' cf h => (by cases h),
          fun y' h => by cases h; exact ⟨hq, hw⟩⟩
    · obtain ⟨b, hw, hne⟩ := hmm y h1
      right; rw [h2, h3]
      exact ⟨hne, b, hw, fun τ b' cf h => (by cases h), fun y' h => by cases h⟩
    · left; rw [h2, h3]; exact ⟨congrFun hpos m, fun y h => by cases h⟩
    · obtain ⟨hc1, hc2⟩ := hout m τ b cf h1
      left; rw [h2, h3]
      refine ⟨congrFun hpos m, fun y h => ?_⟩
      cases h
      rw [hc1, hc2]
      refine ⟨b, mem_segment_iff_wbtw.1 (stopPoint_mem_segment _ _ _ _), fun heq => ?_⟩
      rcases stopPoint_reaches_or_far (c m) (tgt R F c m b) τ 1 with h | h
      · exact (hm b).1 (h.symm.trans heq)
      · rw [heq, dist_self] at h; linarith
  rcases hm' with ⟨hq, hmv'⟩ | ⟨hqm, b, hwq, hnl, hmv'⟩
  · left
    refine ⟨funext fun j => ?_, hlk', fun j y hj h => (hoth' j hj).2 y h, hmv'⟩
    by_cases hj : j = m
    · subst hj; exact hq
    · exact (hoth' j hj).1
  · right
    have hGood : cert.Good (Function.update c m (s'.pos m)) ∧ ∀ y, s'.ph m = .moving y →
        Wbtw ℝ (s'.pos m) y (tgt R F (Function.update c m (s'.pos m)) m true) := by
      by_cases hqT : s'.pos m = tgt R F c m b
      · refine ⟨by rw [hqT]; exact (hm b).2.1, fun y h => ?_⟩
        obtain ⟨h1, h2⟩ := hmv' y h
        rw [hqT] at h1
        have hx := (wbtw_swap_right_iff ℝ (c m)).1 ⟨h1, h2⟩
        rw [hqT, ← hx]; exact wbtw_self_left ℝ _ _
      · obtain ⟨hG, htm, -⟩ := (hm b).2.2 (s'.pos m) (mem_segment_iff_wbtw.2 hwq) hqm hqT
        refine ⟨hG, fun y h => ?_⟩
        obtain ⟨h1, h2⟩ := hmv' y h
        rw [htm]; exact h2.trans_left_right h1
    refine ⟨_, hGood.1, fun j => ?_⟩
    by_cases hj : j = m
    · subst hj
      refine ⟨?_, fun τ b' cf h => absurd h (hnl τ b' cf), fun y h => ⟨?_, by rw [Function.update_self]; exact hGood.2 y h⟩⟩
      · rw [Function.update_self]; exact wbtw_self_left ℝ _ _
      · rw [Function.update_self]; exact wbtw_self_left ℝ _ _
    · have hcj : Function.update c m (s'.pos m) j = c j := Function.update_of_ne hj _ _
      obtain ⟨hpj, hmj⟩ := hoth' j hj
      refine ⟨?_, fun τ b' cf h => ?_, fun y h => ?_⟩
      · rw [hcj, hpj]; exact wbtw_self_left ℝ _ _
      · have hc := hlk' j τ b' cf h
        have ho : (R.out F cf j b').2 = c j := by
          show tgt R F (fun l => (cf l).1) j b' = c j
          rw [hc]; exact hoth j hj b'
        refine ⟨(congrFun hc j).trans hpj.symm, ?_, ?_⟩
        · rw [hcj, hpj, ho]; exact wbtw_self_left ℝ _ _
        · rw [hcj, ho]; exact wbtw_self_left ℝ _ _
      · have := hmj y h
        rw [hcj, hpj, this]; exact ⟨wbtw_self_left ℝ _ _, wbtw_self_left ℝ _ _⟩

/-- **A certificate forms the pattern**: every fair `EventAbs` run from distinct idle starts
stops on a configuration similar to `F`. -/
theorem formsAt_of_cert (R : OneAxisRule) (F : Multiset P)
    (h : ∀ n, F.card = n → Nonempty (Cert R F n)) : R.FormsAt F := by
  intro n start hcard hinj g tr bit ev hR h0
  obtain ⟨cert⟩ := h n hcard
  have hpos0 : (g 0).pos = start := by rw [h0]
  have hph0 : ∀ j, (g 0).ph j = .idle := by intro j; rw [h0]
  rcases cert.start start hinj with hG | ⟨m, hoth, hm⟩
  · exact cert_goal cert hR _ start 0 rfl hG fun j =>
      ⟨by rw [hpos0]; exact wbtw_self_left ℝ _ _,
        fun τ b cf h => (by rw [hph0] at h; cases h), fun y h => by rw [hph0] at h; cases h⟩
  · have hP0 : CPre R F start m (g 0) := ⟨hpos0, fun j τ b cf h => (by rw [hph0] at h; cases h),
      fun j y _ h => (by rw [hph0] at h; cases h), fun y h => by rw [hph0] at h; cases h⟩
    by_cases hall : ∀ t, CPre R F start m (g t)
    · exfalso
      obtain ⟨l, k, -, -, hph, hev⟩ := Gathering.EventAbs.activity hR m 0
      have hk1 := Gathering.EventAbs.target_after hR hph hev
      obtain ⟨b, -, hne⟩ := (hall (k + 1)).2.2.2 _ hk1
      obtain ⟨t, -, hpos⟩ := cert_arrives hR m (k + 1) _ hk1
      exact hne (hpos.symm.trans (congrFun (hall (t + 1)).1 m))
    · push Not at hall
      obtain ⟨t1, ht1, hmin⟩ : ∃ t1, ¬ CPre R F start m (g t1) ∧
          ∀ t < t1, CPre R F start m (g t) :=
        ⟨Nat.find hall, Nat.find_spec hall, fun t ht => not_not.1 (Nat.find_min hall ht)⟩
      cases t1 with
      | zero => exact absurd hP0 ht1
      | succ t0 =>
        rw [hR.step] at ht1
        rcases cpre_step R F cert start m hoth hm (g t0) (tr t0) (bit t0) (ev t0)
            (hmin t0 (Nat.lt_succ_self t0)) with hP' | ⟨c1, hG1, hI1⟩
        · exact absurd hP' ht1
        · have hI1' : ∀ j, CInv R F c1 (g (t0 + 1)) j := by rw [hR.step]; exact hI1
          exact cert_goal cert hR _ c1 (t0 + 1) rfl hG1 hI1'

end MobilityMatters.Survey.PatternFormation.OneAxisAPF

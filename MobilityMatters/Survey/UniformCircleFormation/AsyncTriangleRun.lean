module

public import MobilityMatters.Survey.UniformCircleFormation.Shared.CexStoppointSelf
public import MobilityMatters.Survey.UniformCircleFormation.AsyncTriangleGeom

@[expose] public section

/-!
# Uniform circle formation in ASYNC, three robots: every event run

Source: [Flocchini2017Uniform] (arXiv version), Theorem 5.4.1 and its proof, p. 72.

Over the actual event runs of the generated axes (`axes_async`: oblivious, unlimited transparent
views as sets, arbitrary similarity frames at every *Look*, non-rigid moves with `δ = 1`, no
colours), every local rule that realizes the algorithm (`TriSpec`) keeps three distinct robots
distinct after every finite prefix and, when the run is fair, forms an equilateral triangle and
keeps it for ever.

**Proof.** Label the start by `exists_triGood_perm` (robots `i`, `j` at `A`, `B`, `k` at a good
point). The invariant `Inv` (`GI`, `GK`) says that `i`, `j` stay at `A`, `B` with every snapshot
showing them there and `k` at a good point, so their *Move* ends where they stand
(`triDest_stay_left`, `triDest_stay_right`), and that `k` moves inside the segment from its last
*Look* position `p` to a destination `D ∈ triDest A B p`, with the potential of `p` at most `M`
(`step_cases`, `inv_step`); distinct positions follow from `triGood_ne`. Every arrival of `k`
lowers the bound by `1` or makes it `0` (`inv_arrive`, `stopPoint_reaches_or_far`), so a fair
run reaches bound `0` (`live`), where the triangle is equilateral and nothing moves any more
(`inv_frozen`, `regular_of_inv`).

| Source | Lean statement | Status |
| --- | --- | --- |
| Thm 5.4.1, p. 72, over the event runs | `solvesTeam_of_triSpec` | PROVED |
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncTriangleRun

open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly
open MobilityMatters.Survey.UniformCircleFormation.AsyncTriangleSpec
open MobilityMatters.Survey.UniformCircleFormation.AsyncTriangleGeom

/-- The algorithm of the team of three. -/
abbrev Alg (target : View .none → P) : Assemble.Plane.PlaneAlgo Models.axes_async 3 :=
  localAlgo 3 target

/-- Its system. -/
noncomputable abbrev Sys (target : View .none → P) := Assemble.Plane.PlaneAlgo.system Models.axes_async (Alg target)

/-- The states of its event runs. -/
abbrev St (target : View .none → P) :=
  Assemble.PlaneEvents.EState (Sys target) (Assemble.Plane.planeState Models.axes_async.memory)

/-- The phases. -/
abbrev Ph (target : View .none → P) := Assemble.PlaneEvents.Phase (Sys target)

/-- The position of a robot in a state. -/
def posS {target : View .none → P} (s : St target) (n : Fin 3) : P := (s.conf n).1.1

/-- One event. -/
noncomputable def nxt {target : View .none → P} (s : St target) (adv : PlaneAdv 3)
    (e : Assemble.PlaneEvents.Ev 3 P) : St target :=
  s.run (Assemble.Plane.PlaneAlgo.algorithm Models.axes_async (Alg target))
    (Assemble.PlaneEvents.planePaths Models.axes_async (Alg target)) adv e

/-- The end of the *Move* computed from a snapshot. -/
noncomputable def mv (target : View .none → P) (a : PlaneAdv 3)
    (cf : Fin 3 → (Sys target).Pos × (Sys target).Light) (m : Fin 3)
    (st : Assemble.Plane.planeState Models.axes_async.memory) : P :=
  (Sys target).move a cf m ((Assemble.Plane.PlaneAlgo.algorithm Models.axes_async (Alg target)).compute
    st ((Sys target).look a cf m)).2.2

/-- The next state of an event run `r` for `localAlgo 3 target` is obtained from its current state `r.state t` by applying the single event `r.ev t` under the adversary `r.adv t`, as defined by `nxt`. -/
theorem state_succ {target : View .none → P}
    (r : Assemble.Plane.PlaneEventRun Models.axes_async (localAlgo 3 target)) (t : ℕ) :
    r.state (t + 1) = nxt (r.state t) (r.adv t) (r.ev t) := rfl

/-- The *Move* end `mv target a cf m st` computed from the snapshot `cf` for robot `m` under adversary `a` is the `stopPoint`, with travel `a.travel m` and step `1`, from `m`'s snapshot position `(cf m).1` towards the global position of `target` applied to `m`'s local view in the frame `a.frames m`. -/
theorem mv_eq (target : View .none → P) (a : PlaneAdv 3)
    (cf : Fin 3 → (Sys target).Pos × (Sys target).Light) (m : Fin 3)
    (st : Assemble.Plane.planeState Models.axes_async.memory) :
    mv target a cf m st = stopPoint (cf m).1 ((a.frames m).toGlobal (target
      ⟨(a.frames m).toLocal (cf m).1,
        (visiblePositions .unlimited (a.frames m) (fun n => (cf n).1) m).toFinset⟩)) (a.travel m) 1 :=
  rfl

/-- For a frame `F` and positions `c`, if every robot is `m`, `n1` or `n2` and `n1 ≠ m` and `n2 ≠ m`, then the unlimited view of robot `m` contains exactly the local positions of `m`, `n1` and `n2` in the frame `F`. -/
theorem seen_eq (F : Frame) (c : Fin 3 → P) {m n1 n2 : Fin 3}
    (hall : ∀ a, a = m ∨ a = n1 ∨ a = n2) (h1 : n1 ≠ m) (h2 : n2 ≠ m) :
    (visiblePositions .unlimited F c m).toFinset =
      {F.toLocal (c m), F.toLocal (c n1), F.toLocal (c n2)} := by
  ext x
  simp only [visiblePositions, visibleRobots, Multiset.mem_toFinset, Multiset.mem_cons,
    Multiset.mem_map, Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, Visibility.Sees, SeesUnlimited, and_true]
  constructor
  · rintro (h | ⟨a, ha, rfl⟩)
    · exact Or.inl h
    · rcases hall a with rfl | rfl | rfl
      · exact absurd rfl ha
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · rintro (h | rfl | rfl)
    · exact Or.inl h
    · exact Or.inr ⟨n1, h1, rfl⟩
    · exact Or.inr ⟨n2, h2, rfl⟩

/-- If `h : TriSpec target`, then, when `m`, `n1` and `n2` exhaust the three robots, `n1 ≠ m` and `n2 ≠ m`, and the three positions `c n1`, `c n2` and `c m` are pairwise distinct, the global position of `target` applied to `m`'s local view in frame `F` lies in `triDest (c n1) (c n2) (c m)`. -/
theorem dest_spec {target : View .none → P} (h : TriSpec target) (F : Frame) (c : Fin 3 → P)
    (m n1 n2 : Fin 3) (hall : ∀ a, a = m ∨ a = n1 ∨ a = n2) (h1 : n1 ≠ m) (h2 : n2 ≠ m)
    (hAB : c n1 ≠ c n2) (hAC : c n1 ≠ c m) (hBC : c n2 ≠ c m) :
    F.toGlobal (target ⟨F.toLocal (c m), (visiblePositions .unlimited F c m).toFinset⟩) ∈
      triDest (c n1) (c n2) (c m) := by
  rw [seen_eq F c hall h1 h2]
  exact h F _ _ _ hAB hAC hBC

/-- If `h : TriSpec target` and the snapshot positions of `n1`, `n2` and `m` are pairwise distinct (with `m`, `n1` and `n2` exhausting the three robots and `n1 ≠ m`, `n2 ≠ m`), then some destination `D ∈ triDest (cf n1).1 (cf n2).1 (cf m).1` is such that `mv target a cf m st` is the `stopPoint` from `(cf m).1` towards `D`, with travel `a.travel m` and step `1`. -/
theorem mv_spec {target : View .none → P} (h : TriSpec target) (a : PlaneAdv 3)
    (cf : Fin 3 → (Sys target).Pos × (Sys target).Light) (m n1 n2 : Fin 3)
    (hall : ∀ a, a = m ∨ a = n1 ∨ a = n2) (h1 : n1 ≠ m) (h2 : n2 ≠ m)
    (st : Assemble.Plane.planeState Models.axes_async.memory)
    (hAB : (cf n1).1 ≠ (cf n2).1) (hAC : (cf n1).1 ≠ (cf m).1) (hBC : (cf n2).1 ≠ (cf m).1) :
    ∃ D ∈ triDest (cf n1).1 (cf n2).1 (cf m).1,
      mv target a cf m st = stopPoint (cf m).1 D (a.travel m) 1 :=
  ⟨_, dest_spec h (a.frames m) (fun n => (cf n).1) m n1 n2 hall h1 h2 hAB hAC hBC,
    mv_eq target a cf m st⟩

/-- Moving from a point `p` towards the same point `p`, for any travel `τ` and step `δ`, stops at `p` itself. -/
theorem stopPoint_self (p : P) (τ δ : ℝ) : stopPoint p p τ δ = p := by
  exact MobilityMatters.Survey.UniformCircleFormation.Shared.stopPoint_self_shared p τ δ

/-- The event `e` changed robot `n` by one step of its cycle. -/
def Tr {target : View .none → P} (s : St target) (adv : PlaneAdv 3) (n : Fin 3) (x : P)
    (ph : Ph target) : Prop :=
  (s.phase n = .idle ∧ x = posS s n ∧ ph = .looked adv s.seen) ∨
  (∃ a cf, s.phase n = .looked a cf ∧ x = posS s n ∧ ph = .moving (mv target a cf n (s.conf n).2)) ∨
  (∃ y, s.phase n = .moving y ∧ x ∈ segment ℝ (posS s n) y ∧ ph = .moving y) ∨
  (∃ y, s.phase n = .moving y ∧ x = y ∧ ph = .idle)

/-- One event `e` under adversary `adv` either leaves robot `n`'s position `posS` and phase unchanged from state `s`, or moves `n` by exactly one step of its cycle, as recorded by `Tr s adv n` for the new position and phase. -/
theorem step_cases {target : View .none → P} (s : St target) (adv : PlaneAdv 3)
    (e : Assemble.PlaneEvents.Ev 3 P) (n : Fin 3) :
    (posS (nxt s adv e) n = posS s n ∧ (nxt s adv e).phase n = s.phase n) ∨
      Tr s adv n (posS (nxt s adv e) n) ((nxt s adv e).phase n) := by
  have same : nxt s adv e = s →
      (posS (nxt s adv e) n = posS s n ∧ (nxt s adv e).phase n = s.phase n) ∨
        Tr s adv n (posS (nxt s adv e) n) ((nxt s adv e).phase n) := fun h =>
    Or.inl ⟨by rw [h], by rw [h]⟩
  cases e with
  | idle => exact same rfl
  | look m =>
    cases hph : s.phase m with
    | idle =>
      by_cases hnm : n = m
      · subst hnm
        right; left
        refine ⟨hph, ?_, ?_⟩
        · simp only [posS, nxt, Assemble.PlaneEvents.EState.run, hph]; rfl
        · simp [nxt, Assemble.PlaneEvents.EState.run, hph]
      · left
        refine ⟨?_, ?_⟩
        · simp only [posS, nxt, Assemble.PlaneEvents.EState.run, hph]; rfl
        · simp [nxt, Assemble.PlaneEvents.EState.run, hph, Function.update_of_ne hnm]
    | looked a cf => exact same (by simp only [nxt, Assemble.PlaneEvents.EState.run, hph])
    | moving y => exact same (by simp only [nxt, Assemble.PlaneEvents.EState.run, hph])
  | compute m =>
    cases hph : s.phase m with
    | idle => exact same (by simp only [nxt, Assemble.PlaneEvents.EState.run, hph])
    | moving y => exact same (by simp only [nxt, Assemble.PlaneEvents.EState.run, hph])
    | looked a cf =>
      by_cases hnm : n = m
      · subst hnm
        right; right; left
        refine ⟨a, cf, hph, ?_, ?_⟩
        · simp only [posS, nxt, Assemble.PlaneEvents.EState.run, hph]
          erw [Function.update_self]
        · simp [nxt, Assemble.PlaneEvents.EState.run, hph, mv]
      · left
        refine ⟨?_, ?_⟩
        · simp only [posS, nxt, Assemble.PlaneEvents.EState.run, hph]
          erw [Function.update_of_ne hnm]
        · simp [nxt, Assemble.PlaneEvents.EState.run, hph, Function.update_of_ne hnm]
  | progress m q =>
    cases hph : s.phase m with
    | idle => exact same (by simp only [nxt, Assemble.PlaneEvents.EState.run, hph])
    | looked a cf => exact same (by simp only [nxt, Assemble.PlaneEvents.EState.run, hph])
    | moving y =>
      by_cases hon : q ∈ segment ℝ (posS s m) y
      · have hon' : (Assemble.PlaneEvents.planePaths Models.axes_async (Alg target)).on
            (s.conf m).1.1 y q := hon
        by_cases hnm : n = m
        · subst hnm
          right; right; right; left
          refine ⟨y, hph, ?_, ?_⟩
          · simp only [posS, nxt, Assemble.PlaneEvents.EState.run, hph, hon', ite_true]
            erw [Function.update_self]
            exact hon
          · simp [nxt, Assemble.PlaneEvents.EState.run, hph, hon']
        · left
          refine ⟨?_, ?_⟩
          · simp only [posS, nxt, Assemble.PlaneEvents.EState.run, hph, hon', ite_true]
            erw [Function.update_of_ne hnm]
          · simp [nxt, Assemble.PlaneEvents.EState.run, hph, hon']
      · have hon' : ¬ (Assemble.PlaneEvents.planePaths Models.axes_async (Alg target)).on
            (s.conf m).1.1 y q := hon
        exact same (by simp only [nxt, Assemble.PlaneEvents.EState.run, hph, hon', ite_false])
  | arrive m =>
    cases hph : s.phase m with
    | idle => exact same (by simp only [nxt, Assemble.PlaneEvents.EState.run, hph])
    | looked a cf => exact same (by simp only [nxt, Assemble.PlaneEvents.EState.run, hph])
    | moving y =>
      by_cases hnm : n = m
      · subst hnm
        right; right; right; right
        refine ⟨y, hph, ?_, ?_⟩
        · simp only [posS, nxt, Assemble.PlaneEvents.EState.run, hph]
          erw [Function.update_self]
        · simp [nxt, Assemble.PlaneEvents.EState.run, hph]
      · left
        refine ⟨?_, ?_⟩
        · simp only [posS, nxt, Assemble.PlaneEvents.EState.run, hph]
          erw [Function.update_of_ne hnm]
        · simp [nxt, Assemble.PlaneEvents.EState.run, hph, Function.update_of_ne hnm]

/-- If robot `m` is in phase `.moving y` in state `s`, then the `.arrive m` event under `adv` puts `m` at `y` in phase `.idle`, and leaves every other robot `n ≠ m` with the same position and phase as in `s`. -/
theorem run_arrive {target : View .none → P} (s : St target) (adv : PlaneAdv 3) (m : Fin 3)
    (y : P) (hph : s.phase m = .moving y) :
    posS (nxt s adv (.arrive m)) m = y ∧ (nxt s adv (.arrive m)).phase m = .idle ∧
      ∀ n, n ≠ m → posS (nxt s adv (.arrive m)) n = posS s n ∧
        (nxt s adv (.arrive m)).phase n = s.phase n := by
  refine ⟨?_, ?_, fun n hnm => ⟨?_, ?_⟩⟩
  · simp only [posS, nxt, Assemble.PlaneEvents.EState.run, hph]
    erw [Function.update_self]
  · simp [nxt, Assemble.PlaneEvents.EState.run, hph]
  · simp only [posS, nxt, Assemble.PlaneEvents.EState.run, hph]
    erw [Function.update_of_ne hnm]
  · simp [nxt, Assemble.PlaneEvents.EState.run, hph, Function.update_of_ne hnm]


/-- What the robots that stay (at `A` and `B`) may hold: a snapshot with `A`, `B` and a good
third point. -/
def SnapOk {target : View .none → P} (A B : P) (i j k : Fin 3)
    (cf : Fin 3 → (Sys target).Pos × (Sys target).Light) : Prop :=
  (cf i).1 = A ∧ (cf j).1 = B ∧ TriGood A B (cf k).1

/-- The state of a robot that stays at `X`. -/
def GI {target : View .none → P} (A B : P) (i j k : Fin 3) (X x : P) (ph : Ph target) : Prop :=
  x = X ∧ (∀ a cf, ph = .looked a cf → SnapOk A B i j k cf) ∧ (∀ y, ph = .moving y → y = X)

/-- The state of the moving robot, with the bound `M` on the potential of its last *Look*. -/
def GK {target : View .none → P} (A B : P) (Φ : P → ℝ) (i j k : Fin 3) (M : ℝ) (x : P)
    (ph : Ph target) : Prop :=
  TriGood A B x ∧ (ph = .idle → Φ x ≤ M) ∧
    (∀ a cf, ph = .looked a cf → (cf i).1 = A ∧ (cf j).1 = B ∧ (cf k).1 = x ∧ Φ x ≤ M) ∧
    (∀ y, ph = .moving y → ∃ p D, TriGood A B p ∧ D ∈ triDest A B p ∧ x ∈ segment ℝ p D ∧
      y ∈ segment ℝ p D ∧ (y = D ∨ 1 ≤ dist p y) ∧ Φ p ≤ M)

/-- The invariant of the run. -/
def Inv {target : View .none → P} (A B : P) (Φ : P → ℝ) (i j k : Fin 3) (M : ℝ) (s : St target) :
    Prop :=
  GI A B i j k A (posS s i) (s.phase i) ∧ GI A B i j k B (posS s j) (s.phase j) ∧
    GK A B Φ i j k M (posS s k) (s.phase k)

/-- A staying robot preserves `GI` at `X` across one step of its cycle: if every `SnapOk` snapshot makes `mv target a cf m st = X` for every `a`, `cf` and `st`, the current snapshot `s.seen` is `SnapOk`, robot `m` satisfies `GI A B i j k X (posS s m) (s.phase m)`, and `Tr s adv m x' ph'` holds, then `GI A B i j k X x' ph'` holds. -/
theorem GI_step {target : View .none → P} {A B : P} {i j k m : Fin 3} {X : P} {s : St target}
    {adv : PlaneAdv 3} {x' : P} {ph' : Ph target}
    (hcomp : ∀ a cf st, SnapOk A B i j k cf → mv target a cf m st = X)
    (hseen : SnapOk A B i j k s.seen) (hG : GI A B i j k X (posS s m) (s.phase m))
    (hT : Tr s adv m x' ph') : GI A B i j k X x' ph' := by
  obtain ⟨hx, hl, hmv⟩ := hG
  rcases hT with ⟨hph, rfl, rfl⟩ | ⟨a, cf, hph, rfl, rfl⟩ | ⟨y, hph, hx', rfl⟩ |
    ⟨y, hph, hxy, rfl⟩
  · refine ⟨hx, fun a cf h => ?_, fun y h => (by cases h)⟩
    cases h
    exact hseen
  · refine ⟨hx, fun a' cf' h => (by cases h), fun y h => ?_⟩
    cases h
    exact hcomp a cf _ (hl a cf hph)
  · have hy := hmv y hph
    refine ⟨?_, fun a cf h => (by cases h), fun y' h => ?_⟩
    · rw [hx, hy, segment_same, Set.mem_singleton_iff] at hx'
      exact hx'
    · cases h
      exact hy
  · exact ⟨hxy.trans (hmv y hph), fun a cf h => (by cases h), fun y h => (by cases h)⟩

/-- The moving robot `k` preserves `GK` with bound `M` across one step of its cycle: if `h : TriSpec target`, the potential `Φ` decreases along segments in `triDest` as stated by `hΦ2`, the robots `k`, `i` and `j` exhaust the team with `i ≠ k` and `j ≠ k`, robots `i` and `j` stand at `A` and `B` in `s`, and `k` satisfies `GK A B Φ i j k M (posS s k) (s.phase k)`, then a step `Tr s adv k x' ph'` gives `GK A B Φ i j k M x' ph'`. -/
theorem GK_step {target : View .none → P} (h : TriSpec target) {A B : P} {Φ : P → ℝ}
    (hΦ2 : ∀ p D, TriGood A B p → D ∈ triDest A B p → ∀ q ∈ segment ℝ p D,
      TriGood A B q ∧ Φ q ≤ Φ p - dist p q)
    {i j k : Fin 3} (hall : ∀ a, a = k ∨ a = i ∨ a = j) (hki : i ≠ k) (hkj : j ≠ k) {M : ℝ}
    {s : St target} {adv : PlaneAdv 3} {x' : P} {ph' : Ph target}
    (hsi : posS s i = A) (hsj : posS s j = B)
    (hG : GK A B Φ i j k M (posS s k) (s.phase k)) (hT : Tr s adv k x' ph') :
    GK A B Φ i j k M x' ph' := by
  obtain ⟨hg, hidle, hlk, hmv⟩ := hG
  rcases hT with ⟨hph, rfl, rfl⟩ | ⟨a, cf, hph, rfl, rfl⟩ | ⟨y, hph, hx', rfl⟩ |
    ⟨y, hph, hxy, rfl⟩
  · refine ⟨hg, fun h => (by cases h), fun a cf h => ?_, fun y h => (by cases h)⟩
    cases h
    exact ⟨hsi, hsj, rfl, hidle hph⟩
  · obtain ⟨hci, hcj, hck, hΦx⟩ := hlk a cf hph
    have hne := triGood_ne hg
    obtain ⟨D, hD, hy⟩ := mv_spec h a cf k i j hall hki hkj (s.conf k).2
      (by rw [hci, hcj]; exact hg.1) (by rw [hci, hck]; exact hne.1.symm)
      (by rw [hcj, hck]; exact hne.2.symm)
    rw [hci, hcj, hck] at hD
    refine ⟨hg, fun h => (by cases h), fun a' cf' h => (by cases h), fun y h => ?_⟩
    cases h
    rw [hy, hck]
    exact ⟨posS s k, D, hg, hD, left_mem_segment ℝ _ _, stopPoint_mem_segment _ _ _ _,
      stopPoint_reaches_or_far _ _ _ _, hΦx⟩
  · obtain ⟨p, D, hp, hD, hxs, hys, hfar, hΦp⟩ := hmv y hph
    have hx's : x' ∈ segment ℝ p D := (convex_segment p D).segment_subset hxs hys hx'
    refine ⟨(hΦ2 p D hp hD x' hx's).1, fun h => (by cases h), fun a cf h => (by cases h),
      fun y' h => ?_⟩
    cases h
    exact ⟨p, D, hp, hD, hx's, hys, hfar, hΦp⟩
  · obtain ⟨p, D, hp, hD, hxs, hys, hfar, hΦp⟩ := hmv y hph
    have h2 := hΦ2 p D hp hD y hys
    rw [hxy]
    refine ⟨h2.1, fun _ => by linarith [h2.2, dist_nonneg (x := p) (y := y)],
      fun a cf h => (by cases h), fun y' h => (by cases h)⟩

/-- If `k` satisfies `GK A B Φ i j k M x (.moving y)`, the potential `Φ` decreases along segments in `triDest` as stated by `hΦ2`, and `Φ` drops by at least `1` or reaches `0` at destinations as stated by `hΦ3`, then at arrival the idle state at `y` satisfies `GK` with the sharper bound `Φ y`, and `Φ y ≤ M - 1` or `Φ y = 0`. -/
theorem GK_arrive {target : View .none → P} {A B : P} {Φ : P → ℝ}
    (hΦ2 : ∀ p D, TriGood A B p → D ∈ triDest A B p → ∀ q ∈ segment ℝ p D,
      TriGood A B q ∧ Φ q ≤ Φ p - dist p q)
    (hΦ3 : ∀ p D, TriGood A B p → D ∈ triDest A B p → Φ D ≤ Φ p - 1 ∨ Φ D = 0)
    {i j k : Fin 3} {M : ℝ} {x y : P}
    (hG : GK (target := target) A B Φ i j k M x (.moving y)) :
    GK (target := target) A B Φ i j k (Φ y) y .idle ∧ (Φ y ≤ M - 1 ∨ Φ y = 0) := by
  obtain ⟨p, D, hp, hD, hxs, hys, hfar, hΦp⟩ := hG.2.2.2 y rfl
  have h2 := hΦ2 p D hp hD y hys
  refine ⟨⟨h2.1, fun _ => le_rfl, fun a cf h => (by cases h), fun y' h => (by cases h)⟩, ?_⟩
  rcases hfar with rfl | hd
  · rcases hΦ3 p y hp hD with h | h
    · left; linarith
    · right; exact h
  · left; linarith [h2.2]

/-- `GK` is monotone in its bound: if `GK A B Φ i j k M x ph` holds and `M ≤ M'`, then `GK A B Φ i j k M' x ph` holds. -/
theorem GK_mono {target : View .none → P} {A B : P} {Φ : P → ℝ} {i j k : Fin 3} {M M' : ℝ}
    {x : P} {ph : Ph target} (hG : GK A B Φ i j k M x ph) (hM : M ≤ M') :
    GK A B Φ i j k M' x ph := by
  obtain ⟨hg, hidle, hlk, hmv⟩ := hG
  refine ⟨hg, fun h => (hidle h).trans hM, fun a cf h => ?_, fun y h => ?_⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hlk a cf h
    exact ⟨h1, h2, h3, h4.trans hM⟩
  · obtain ⟨p, D, h1, h2, h3, h4, h5, h6⟩ := hmv y h
    exact ⟨p, D, h1, h2, h3, h4, h5, h6.trans hM⟩

theorem GK_zero {target : View .none → P} {A B : P} {Φ : P → ℝ} (hΦ0 : ∀ p, 0 ≤ Φ p)
    (hΦ4 : ∀ p, TriGood A B p → Φ p = 0 → dist A B = dist A p ∧ dist A B = dist B p)
    {i j k : Fin 3} {x : P} {ph : Ph target} (hG : GK A B Φ i j k 0 x ph) :
    Φ x = 0 ∧ ∀ y, ph = .moving y → y = x := by
  obtain ⟨hg, hidle, hlk, hmv⟩ := hG
  have key : ∀ y, ph = .moving y → x = y ∧ Φ x ≤ 0 := by
    intro y hph
    obtain ⟨p, D, hp, hD, hxs, hys, -, hΦp⟩ := hmv y hph
    obtain ⟨e1, e2⟩ := hΦ4 p hp (le_antisymm hΦp (hΦ0 p))
    have hDp : D = p := by
      unfold triDest at hD
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨e1, e2⟩)] at hD
      exact hD
    rw [hDp, segment_same] at hxs hys
    have hxs' : x = p := hxs
    have hys' : y = p := hys
    exact ⟨hxs'.trans hys'.symm, hxs' ▸ hΦp⟩
  have hΦx : Φ x ≤ 0 := by
    cases ph with
    | idle => exact hidle rfl
    | looked a cf => exact (hlk a cf rfl).2.2.2
    | moving y => exact (key y rfl).2
  exact ⟨le_antisymm hΦx (hΦ0 x), fun y h => (key y h).1.symm⟩

theorem pos_frozen {target : View .none → P} {s : St target} {adv : PlaneAdv 3} {n : Fin 3}
    {x' : P} {ph' : Ph target} (hfz : ∀ y, s.phase n = .moving y → y = posS s n)
    (hT : Tr s adv n x' ph') : x' = posS s n := by
  rcases hT with ⟨-, rfl, -⟩ | ⟨_, _, -, rfl, -⟩ | ⟨y, hph, hx', -⟩ | ⟨y, hph, hxy, -⟩
  · rfl
  · rfl
  · rw [hfz y hph, segment_same, Set.mem_singleton_iff] at hx'
    exact hx'
  · exact hxy.trans (hfz y hph)

/-- The labels and the potential of a run. -/
structure Setup (target : View .none → P) (A B : P) (Φ : P → ℝ) (i j k : Fin 3) : Prop where
  spec : TriSpec target
  hall : ∀ a, a = i ∨ a = j ∨ a = k
  hij : i ≠ j
  hik : i ≠ k
  hjk : j ≠ k
  nn : ∀ p, 0 ≤ Φ p
  seg : ∀ p D, TriGood A B p → D ∈ triDest A B p → ∀ q ∈ segment ℝ p D,
      TriGood A B q ∧ Φ q ≤ Φ p - dist p q
  last : ∀ p D, TriGood A B p → D ∈ triDest A B p → Φ D ≤ Φ p - 1 ∨ Φ D = 0
  zero : ∀ p, TriGood A B p → Φ p = 0 → dist A B = dist A p ∧ dist A B = dist B p

theorem hcomp_i {target : View .none → P} {A B : P} {Φ : P → ℝ} {i j k : Fin 3}
    (S : Setup target A B Φ i j k) :
    ∀ a cf st, SnapOk A B i j k cf → mv target a cf i st = A := by
  rintro a cf st ⟨hci, hcj, hck⟩
  have hne := triGood_ne hck
  have hall' : ∀ a, a = i ∨ a = j ∨ a = k := S.hall
  obtain ⟨D, hD, hy⟩ := mv_spec S.spec a cf i j k hall' S.hij.symm S.hik.symm st
    (by rw [hcj]; exact hne.2.symm) (by rw [hcj, hci]; exact hck.1.symm) (by rw [hci]; exact hne.1)
  rw [hci, hcj, triDest_stay_left hck, Set.mem_singleton_iff] at hD
  rw [hy, hci, hD, stopPoint_self]

theorem hcomp_j {target : View .none → P} {A B : P} {Φ : P → ℝ} {i j k : Fin 3}
    (S : Setup target A B Φ i j k) :
    ∀ a cf st, SnapOk A B i j k cf → mv target a cf j st = B := by
  rintro a cf st ⟨hci, hcj, hck⟩
  have hne := triGood_ne hck
  have hall' : ∀ a, a = j ∨ a = i ∨ a = k := fun a => by
    rcases S.hall a with h | h | h <;> tauto
  obtain ⟨D, hD, hy⟩ := mv_spec S.spec a cf j i k hall' S.hij S.hjk.symm st
    (by rw [hci]; exact hne.1.symm) (by rw [hci, hcj]; exact hck.1) (by rw [hcj]; exact hne.2)
  rw [hci, hcj, triDest_stay_right hck, Set.mem_singleton_iff] at hD
  rw [hy, hcj, hD, stopPoint_self]

theorem inv_step {target : View .none → P} {A B : P} {Φ : P → ℝ} {i j k : Fin 3}
    (S : Setup target A B Φ i j k) {M : ℝ} {s : St target} (adv : PlaneAdv 3)
    (e : Assemble.PlaneEvents.Ev 3 P) (hI : Inv A B Φ i j k M s) :
    Inv A B Φ i j k M (nxt s adv e) := by
  obtain ⟨hi, hj, hk⟩ := hI
  have hseen : SnapOk A B i j k s.seen := ⟨hi.1, hj.1, hk.1⟩
  have hallk : ∀ a, a = k ∨ a = i ∨ a = j := fun a => by
    rcases S.hall a with h | h | h <;> tauto
  refine ⟨?_, ?_, ?_⟩
  · rcases step_cases s adv e i with ⟨hp, hph⟩ | hT
    · rw [hp, hph]; exact hi
    · exact GI_step (hcomp_i S) hseen hi hT
  · rcases step_cases s adv e j with ⟨hp, hph⟩ | hT
    · rw [hp, hph]; exact hj
    · exact GI_step (hcomp_j S) hseen hj hT
  · rcases step_cases s adv e k with ⟨hp, hph⟩ | hT
    · rw [hp, hph]; exact hk
    · exact GK_step S.spec S.seg hallk S.hik S.hjk hi.1 hj.1 hk hT

theorem inv_mono {target : View .none → P} {A B : P} {Φ : P → ℝ} {i j k : Fin 3} {M M' : ℝ}
    {s : St target} (hI : Inv A B Φ i j k M s) (hM : M ≤ M') : Inv A B Φ i j k M' s :=
  ⟨hI.1, hI.2.1, GK_mono hI.2.2 hM⟩

theorem inv_arrive {target : View .none → P} {A B : P} {Φ : P → ℝ} {i j k : Fin 3}
    (S : Setup target A B Φ i j k) {M : ℝ} {s : St target} (adv : PlaneAdv 3) {y : P}
    (hph : s.phase k = .moving y) (hI : Inv A B Φ i j k M s) :
    ∃ M', (M' ≤ M - 1 ∨ M' = 0) ∧ Inv A B Φ i j k M' (nxt s adv (.arrive k)) := by
  obtain ⟨hpk, hphk, hoth⟩ := run_arrive s adv k y hph
  have hG := hI.2.2
  rw [hph] at hG
  obtain ⟨hK, hM⟩ := GK_arrive S.seg S.last hG
  refine ⟨Φ y, hM, ?_, ?_, ?_⟩
  · rw [(hoth i S.hik).1, (hoth i S.hik).2]; exact hI.1
  · rw [(hoth j S.hjk).1, (hoth j S.hjk).2]; exact hI.2.1
  · rw [hpk, hphk]; exact hK

theorem inv_frozen {target : View .none → P} {A B : P} {Φ : P → ℝ} {i j k : Fin 3}
    (S : Setup target A B Φ i j k) {s : St target} (adv : PlaneAdv 3)
    (e : Assemble.PlaneEvents.Ev 3 P) (hI : Inv A B Φ i j k 0 s) :
    posS (nxt s adv e) = posS s := by
  obtain ⟨hi, hj, hk⟩ := hI
  have hfk := (GK_zero S.nn S.zero hk).2
  funext n
  rcases step_cases s adv e n with ⟨hp, -⟩ | hT
  · exact hp
  · refine pos_frozen (fun y hy => ?_) hT
    rcases S.hall n with rfl | rfl | rfl
    · rw [hi.2.2 y hy, hi.1]
    · rw [hj.2.2 y hy, hj.1]
    · exact hfk y hy

theorem inj_of_inv {target : View .none → P} {A B : P} {Φ : P → ℝ} {i j k : Fin 3}
    (S : Setup target A B Φ i j k) {M : ℝ} {s : St target} (hI : Inv A B Φ i j k M s) :
    Function.Injective (posS s) := by
  have hI1 : posS s i = A := hI.1.1
  have hJ1 : posS s j = B := hI.2.1.1
  have hg := hI.2.2.1
  have hne := triGood_ne hg
  have hAB := hg.1
  intro a b hab
  rcases S.hall a with rfl | rfl | rfl <;> rcases S.hall b with rfl | rfl | rfl <;>
    first
    | rfl
    | (exfalso; rw [hI1, hJ1] at hab; exact hAB hab)
    | (exfalso; rw [hI1, hJ1] at hab; exact hAB hab.symm)
    | (exfalso; rw [hI1] at hab; exact hne.1 hab.symm)
    | (exfalso; rw [hI1] at hab; exact hne.1 hab)
    | (exfalso; rw [hJ1] at hab; exact hne.2 hab.symm)
    | (exfalso; rw [hJ1] at hab; exact hne.2 hab)

theorem regular_of_inv {target : View .none → P} {A B : P} {Φ : P → ℝ} {i j k : Fin 3}
    (S : Setup target A B Φ i j k) {s : St target} (hI : Inv A B Φ i j k 0 s) :
    IsRegularPolygon (posS s) := by
  have hinj := inj_of_inv S hI
  have hI1 : posS s i = A := hI.1.1
  have hJ1 : posS s j = B := hI.2.1.1
  have hg := hI.2.2.1
  obtain ⟨e1, e2⟩ := S.zero _ hg (GK_zero S.nn S.zero hI.2.2).1
  have hd : ∀ a b, a ≠ b → dist (posS s a) (posS s b) = dist A B := by
    intro a b hab
    rcases S.hall a with rfl | rfl | rfl <;> rcases S.hall b with rfl | rfl | rfl <;>
      first
      | exact absurd rfl hab
      | (rw [hI1, hJ1, dist_comm])
      | (rw [hI1]; exact e1.symm)
      | (rw [hI1, dist_comm]; exact e1.symm)
      | (rw [hJ1]; exact e2.symm)
      | (rw [hJ1, dist_comm]; exact e2.symm)
  exact isRegularPolygon_of_equilateral (hinj.ne (by decide))
    ((hd 0 1 (by decide)).trans (hd 0 2 (by decide)).symm)
    ((hd 0 1 (by decide)).trans (hd 1 2 (by decide)).symm)

theorem inv_forward {target : View .none → P} {A B : P} {Φ : P → ℝ} {i j k : Fin 3}
    (S : Setup target A B Φ i j k) {M : ℝ}
    (r : Assemble.Plane.PlaneEventRun Models.axes_async (localAlgo 3 target)) {t : ℕ}
    (hI : Inv A B Φ i j k M (r.state t)) : ∀ d, Inv A B Φ i j k M (r.state (t + d)) := by
  intro d
  induction d with
  | zero => exact hI
  | succ d ih =>
    rw [← Nat.add_assoc, state_succ]
    exact inv_step S _ _ ih

theorem live {target : View .none → P} {A B : P} {Φ : P → ℝ} {i j k : Fin 3}
    (S : Setup target A B Φ i j k)
    (r : Assemble.Plane.PlaneEventRun Models.axes_async (localAlgo 3 target)) (hfair : r.Fair) :
    ∀ N : ℕ, ∀ t (M : ℝ), M ≤ (N : ℝ) → Inv A B Φ i j k M (r.state t) → ∃ T, Inv A B Φ i j k 0 (r.state T) := by
  intro N
  induction N with
  | zero =>
    intro t M hM hI
    exact ⟨t, inv_mono hI (by exact_mod_cast hM)⟩
  | succ N ih =>
    intro t M hM hI
    by_cases hM0 : M ≤ 0
    · exact ⟨t, inv_mono hI hM0⟩
    obtain ⟨b, hb, hev, y, hph⟩ := hfair k t
    have hIb : Inv A B Φ i j k M (r.state b) := by
      have := inv_forward S r hI (b - t)
      rwa [Nat.add_sub_cancel' hb] at this
    obtain ⟨M', hM', hI'⟩ := inv_arrive S (r.adv b) hph hIb
    have hs : r.state (b + 1) = nxt (r.state b) (r.adv b) (.arrive k) := by
      rw [state_succ, hev]; try rfl
    refine ih (b + 1) M' ?_ (hs ▸ hI')
    push_cast at hM
    rcases hM' with h | h
    · linarith
    · rw [h]; positivity

/-- **Theorem 5.4.1 over the event runs**: a rule that realizes the algorithm solves the team of
three robots, collision-free on every run. -/
theorem solvesTeam_of_triSpec {target : View .none → P} (h : TriSpec target) :
    SolvesTeam 3 target := by
  intro r h0
  obtain ⟨σ, hσ⟩ := exists_triGood_perm h0
  obtain ⟨Φ, hΦ0, hΦ2, hΦ3, hΦ4⟩ := exists_triPot (r.posAt 0 (σ 0)) (r.posAt 0 (σ 1))
  have hall : ∀ a, a = σ 0 ∨ a = σ 1 ∨ a = σ 2 := by
    intro a
    have key : ∀ b : Fin 3, b = 0 ∨ b = 1 ∨ b = 2 := by decide
    rcases key (σ.symm a) with hb | hb | hb
    · left; rw [← hb, Equiv.apply_symm_apply]
    · right; left; rw [← hb, Equiv.apply_symm_apply]
    · right; right; rw [← hb, Equiv.apply_symm_apply]
  have S : Setup target (r.posAt 0 (σ 0)) (r.posAt 0 (σ 1)) Φ (σ 0) (σ 1) (σ 2) :=
    ⟨h, hall, σ.injective.ne (by decide), σ.injective.ne (by decide),
      σ.injective.ne (by decide), hΦ0, hΦ2, hΦ3, hΦ4⟩
  have hI0 : Inv (r.posAt 0 (σ 0)) (r.posAt 0 (σ 1)) Φ (σ 0) (σ 1) (σ 2)
      (Φ (r.posAt 0 (σ 2))) (r.state 0) :=
    ⟨⟨rfl, fun a cf h => (by cases h), fun y h => (by cases h)⟩,
      ⟨rfl, fun a cf h => (by cases h), fun y h => (by cases h)⟩,
      ⟨hσ, fun _ => le_rfl, fun a cf h => (by cases h), fun y h => (by cases h)⟩⟩
  have hsafe : ∀ t, Inv (r.posAt 0 (σ 0)) (r.posAt 0 (σ 1)) Φ (σ 0) (σ 1) (σ 2)
      (Φ (r.posAt 0 (σ 2))) (r.state t) := fun t => by
    have := inv_forward S r hI0 t
    rwa [Nat.zero_add] at this
  refine ⟨fun t => inj_of_inv S (hsafe t), fun hfair => ?_⟩
  obtain ⟨T, hT⟩ := live S r hfair ⌈Φ (r.posAt 0 (σ 2))⌉₊ 0 _ (Nat.le_ceil _) hI0
  have hfwd : ∀ d, Inv (r.posAt 0 (σ 0)) (r.posAt 0 (σ 1)) Φ (σ 0) (σ 1) (σ 2) 0
      (r.state (T + d)) ∧ posS (r.state (T + d)) = posS (r.state T) := by
    intro d
    induction d with
    | zero => exact ⟨hT, rfl⟩
    | succ d ih =>
      rw [← Nat.add_assoc, state_succ]
      exact ⟨inv_step S _ _ ih.1, (inv_frozen S _ _ ih.1).trans ih.2⟩
  rw [formsRegularPolygon_iff]
  refine ⟨T, regular_of_inv S hT, fun t ht => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact (hfwd d).2

end MobilityMatters.Survey.UniformCircleFormation.AsyncTriangleRun

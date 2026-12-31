module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.MvsFS3
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.OtsFPairCommon
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.OtaPerm3
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.DupOtaModSucc

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 moves, a pair robot may stay: case OneSMoveInOneTToward

Piece of hub task 1428 (`RingRRUC.fiveTowerMoveS_oneSMoveIn`, [Navarra2025Oblivious] Theorem III.3,
p.5).  Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two robots on `0`,
at least one on `1` and exactly one on `3`; no multiplicity detection, sequential round robin (ONE
cyclic order for the whole run; orientation free per activation).  Views (frame `z`, node
`p + sign o * z`): `V1 = {0,1,3}`, `V2 = {0,2,4}` (pair robots; one of them stays, `hS`), `V3 = {0,2,3}`
(the robot on `3`, moves), centre `S = {-1,0,1}` (moves), ends `E = {0,1,2}`, `E' = {0,-1,-2}` (never
stay, can be sent inward), two adjacent `T = {0,1}`, `T' = {0,-1}`.

Case: exactly one robot on `1`; `T`, `T'` never stay and a robot on two adjacent nodes can be sent toward the other node.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The robot activated at round `t` by round robin in the order `π`. -/
def ottAct {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (t : ℕ) : Fin k :=
  π ⟨t % k, Nat.mod_lt t hk⟩

/-- If `t % k = q` with `q < k`, the robot activated at round `t` by
`ottAct hk π` is `π ⟨q, hq⟩`: activation depends on `t` only through `t % k`. -/
theorem ottAct_eq {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (t q : ℕ) (hq : q < k)
    (h : t % k = q) : ottAct hk π t = π ⟨q, hq⟩ := by
  unfold ottAct
  rw [show (⟨t % k, Nat.mod_lt t hk⟩ : Fin k) = ⟨q, hq⟩ from Fin.ext h]

/-- The converse of `ottAct_eq`: if `ottAct hk π t = π ⟨q, hq⟩`, then
`t % k = q`. The hypothesis `hq : q < k` identifies the index `⟨q, hq⟩`. -/
theorem ottAct_val {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (t q : ℕ) (hq : q < k)
    (h : ottAct hk π t = π ⟨q, hq⟩) : t % k = q := by
  unfold ottAct at h
  exact congrArg Fin.val (π.injective h)

/-- Round robin in the order `π`. -/
def ottSched (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) : Schedule.RoundSchedule (Fin k) :=
  fun t => {ottAct hk π t}

/-- `ottSched k hk π`, the round-robin schedule activating `ottAct hk π t`
at round `t`, is allowed for axes with `axes.scheduler = .sequential` and
`axes.order = .roundRobin`. -/
theorem ottSched_allows (axes : GatherAxes) (hs : axes.scheduler = .sequential)
    (ho : axes.order = .roundRobin) (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    axes.scheduler.allows axes.order (ottSched k hk π) := by
  rw [hs, ho]
  refine ⟨⟨fun t => ⟨_, rfl⟩, ?_⟩, π, fun t j htj => ?_⟩
  · intro a t
    obtain ⟨t', ht', hmem⟩ := rrSchedule_fair k hk (π.symm a) t
    refine ⟨t', ht', ?_⟩
    simp only [rrSchedule, Set.mem_singleton_iff] at hmem
    simp only [ottSched, ottAct, Set.mem_singleton_iff]
    rw [← hmem]
    simp
  · have hj : (⟨t % k, Nat.mod_lt t hk⟩ : Fin k) = j := Fin.ext htj
    simp only [ottSched, ottAct, hj]

/-- A permutation with three prescribed first values. -/
theorem ott_perm3 {k : ℕ} (h3 : 3 ≤ k) (r a b : Fin k) (hra : r ≠ a) (hrb : r ≠ b)
    (hab : a ≠ b) :
    ∃ π : Equiv.Perm (Fin k), π ⟨0, by omega⟩ = r ∧ π ⟨1, by omega⟩ = a ∧ π ⟨2, by omega⟩ = b :=
  Shared.exists_perm_three_prescribed h3 r a b hra hrb hab

/-- Successor modulo `k`: either `(t + 1) % k = t % k + 1`, or the
remainder wraps, `(t + 1) % k = 0` and `t % k + 1 = k`. -/
theorem ott_mod_succ {k : ℕ} (hk : 0 < k) (t : ℕ) :
    (t + 1) % k = t % k + 1 ∨ ((t + 1) % k = 0 ∧ t % k + 1 = k) := by
  exact Shared.dupOtaModSucc hk t

/-- The run: round robin in the order `act`; the first two activated robots go to `4` and to
`0`, afterwards each activated robot goes to the other of the two adjacent nodes `4, 0`. -/
def ottPos {n k : ℕ} (s : Fin k → ZMod n) (act : ℕ → Fin k) : ℕ → Fin k → ZMod n
  | 0 => s
  | t + 1 => Function.update (ottPos s act t) (act t)
      (if t = 0 then 4 else if t = 1 then 0 else -1 - ottPos s act t (act t))

/-- At round `0`, `ottPos s act` is the initial configuration `s`. -/
theorem ottPos_zero {n k : ℕ} (s : Fin k → ZMod n) (act : ℕ → Fin k) : ottPos s act 0 = s := rfl

/-- One step of `ottPos`: `ottPos s act (t + 1)` updates `ottPos s act t`
at the activated robot `act t`, sending it to `4` if `t = 0`, to `0` if
`t = 1`, and otherwise to `-1 - ottPos s act t (act t)`, the other of the
nodes `0` and `4`. -/
theorem ottPos_succ {n k : ℕ} (s : Fin k → ZMod n) (act : ℕ → Fin k) (t : ℕ) :
    ottPos s act (t + 1) = Function.update (ottPos s act t) (act t)
      (if t = 0 then 4 else if t = 1 then 0 else -1 - ottPos s act t (act t)) := rfl

/-- After the first round, `ottPos s act 1` is `s` updated at `act 0` to
`4`, by the `t = 0` case of `ottPos_succ`. -/
theorem ottPos_one {n k : ℕ} (s : Fin k → ZMod n) (act : ℕ → Fin k) :
    ottPos s act 1 = Function.update s (act 0) 4 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, ottPos_succ, ottPos_zero, ite_eq_left rfl]

/-- The orientations of the run. -/
def ottOri {n k : ℕ} (o0 o1 b : Bool) (pos : ℕ → Fin k → ZMod n) (t : ℕ) (j : Fin k) : Bool :=
  if t = 0 then o0 else if t = 1 then o1 else if pos t j = 4 then b else !b

/-- The phase invariant (on the two nodes `0, 4`), read at the position `q` of the order. -/
def ottInv {n k : ℕ} (c : Fin k → ZMod n) (q : ℕ) (a r i : Fin k) : Prop :=
  (∀ j, c j = 0 ∨ c j = 4) ∧
  (q = 1 → c a = c r ∧ c r ≠ c i) ∧ (q = 2 → c a ≠ c r ∧ c a = c i) ∧
  (q ≠ 1 → q ≠ 2 → c a ≠ c r ∧ c r = c i)

/-- If every robot of `c` is on `0` or `4` and `c u ≠ c v`, then `c` is
not gathered, and both `0` and `4` are occupied. -/
theorem ott_split {n k : ℕ} (c : Fin k → ZMod n) (hc : ∀ j, c j = 0 ∨ c j = 4) (u v : Fin k)
    (h : c u ≠ c v) : ¬ Gathered c ∧ (∃ j, c j = 0) ∧ (∃ j, c j = 4) := by
  refine ⟨fun hg => h (hg u v), ?_⟩
  rcases hc u with hu | hu <;> rcases hc v with hv | hv
  · exact absurd (hu.trans hv.symm) h
  · exact ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  · exact ⟨⟨v, hv⟩, ⟨u, hu⟩⟩
  · exact absurd (hu.trans hv.symm) h

/-- From the phase invariant `ottInv c q a r i`, `c` is not gathered and
both `0` and `4` are occupied. The case `q = 1` uses `c r ≠ c i`, the case
`q = 2` uses `c a ≠ c r`, and every other `q` uses `c a ≠ c r`. -/
theorem ottInv_split {n k : ℕ} (c : Fin k → ZMod n) (q : ℕ) (a r i : Fin k)
    (h : ottInv c q a r i) : ¬ Gathered c ∧ (∃ j, c j = 0) ∧ (∃ j, c j = 4) := by
  obtain ⟨hc, h1, h2, h3⟩ := h
  by_cases hq1 : q = 1
  · exact ott_split c hc r i (h1 hq1).2
  · by_cases hq2 : q = 2
    · exact ott_split c hc a r (h2 hq2).1
    · exact ott_split c hc a r (h3 hq1 hq2).1

/-! Finite facts on the ring of five nodes. -/

/-- On the ring of five nodes (`m = 5`), for every orientation `o` and
every frame `z`, the indicator that `3 + sign o * z` lies in `{0, 1, 3}`
equals the indicator that `z ∈ {0, 2, 3}`. -/
theorem ott_f_s3 : ∀ m, m = 5 → ∀ (o : Bool) (z : ZMod m),
    (if ((3 : ZMod m) + sign o * z = 0 ∨ (3 : ZMod m) + sign o * z = 1 ∨
      (3 : ZMod m) + sign o * z = 3) then 1 else 0 : ℕ) =
      if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0 :=
  mvsFS3_core

/-- On the ring of five nodes (`m = 5`), the indicator that
`1 + sign o * z` lies in `{4, 0, 1}` is `1` exactly for `z ∈ {0, 1, 2}`
when `o = false`, and exactly for `z ∈ {0, -1, -2}` when `o = true`. -/
theorem ott_f_end : ∀ m, m = 5 →
    (∀ z : ZMod m,
      (if ((1 : ZMod m) + sign false * z = 4 ∨ (1 : ZMod m) + sign false * z = 0 ∨
        (1 : ZMod m) + sign false * z = 1) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) ∧
    (∀ z : ZMod m,
      (if ((1 : ZMod m) + sign true * z = 4 ∨ (1 : ZMod m) + sign true * z = 0 ∨
        (1 : ZMod m) + sign true * z = 1) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) :=
  otsFPairCommon_end

/-- On the ring of five nodes (`m = 5`), for each base node `0` and `4`
and each orientation, the indicator that `base + sign o * z` lies in
`{4, 0}` is `1` exactly for `z ∈ {0, 1}` or `z ∈ {0, -1}`, according to
the pair (base, orientation): `{0, 1}` for `(0, false)` and `(4, true)`,
and `{0, -1}` for `(0, true)` and `(4, false)`. -/
theorem ott_f_pair : ∀ m, m = 5 →
    (∀ z : ZMod m,
      (if ((0 : ZMod m) + sign false * z = 4 ∨ (0 : ZMod m) + sign false * z = 0) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = 1 then 1 else 0) ∧
    (∀ z : ZMod m,
      (if ((0 : ZMod m) + sign true * z = 4 ∨ (0 : ZMod m) + sign true * z = 0) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = -1 then 1 else 0) ∧
    (∀ z : ZMod m,
      (if ((4 : ZMod m) + sign true * z = 4 ∨ (4 : ZMod m) + sign true * z = 0) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = 1 then 1 else 0) ∧
    (∀ z : ZMod m,
      (if ((4 : ZMod m) + sign false * z = 4 ∨ (4 : ZMod m) + sign false * z = 0) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = -1 then 1 else 0) :=
  otsFPairCommon_pair

theorem ott_f_ne : ∀ m, m = 5 → (0 : ZMod m) ≠ 3 ∧ (1 : ZMod m) ≠ 3 ∧ (0 : ZMod m) ≠ 1 ∧
    (4 : ZMod m) ≠ 0 ∧ (4 : ZMod m) ≠ 1 ∧ (4 : ZMod m) ≠ 3 := by
  rintro m rfl
  decide

theorem ott_f_num : ∀ m, m = 5 →
    (0 : ZMod m) + sign false * (Move.fwd.delta : ZMod m) = -1 - 0 ∧
    (4 : ZMod m) + sign true * (Move.fwd.delta : ZMod m) = -1 - 4 ∧
    (4 : ZMod m) + sign false * (Move.bwd.delta : ZMod m) = -1 - 4 ∧
    (0 : ZMod m) + sign true * (Move.bwd.delta : ZMod m) = -1 - 0 ∧ (0 : ZMod m) ≠ 4 := by
  rintro m rfl
  decide

theorem ott_f_flip : ∀ m, m = 5 → ∀ x y : ZMod m, (x = 0 ∨ x = 4) → (y = 0 ∨ y = 4) →
    (x ≠ y → y = -1 - x) ∧ (-1 - x ≠ x) ∧ (-1 - x = 0 ∨ -1 - x = 4) := by
  rintro m rfl
  decide

/-- **Toward moves on two adjacent nodes.**  On the nodes `0, 4` (both occupied) some choice of
orientation sends every robot to the other node. -/
theorem ott_flip (alg : RingProgram) {n : ℕ} (h5 : n = 5)
    (hTw : alg.move n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .fwd ∨
      alg.move n (fun z => if z = 0 ∨ z = -1 then 1 else 0) = .bwd) :
    ∃ b : Bool, ∀ c : Fin alg.robots → ZMod n, (∀ j, c j = 0 ∨ c j = 4) → (∃ j, c j = 0) →
      (∃ j, c j = 4) → ∀ j, dest .none alg c (if c j = 4 then b else !b) j = -1 - c j := by
  obtain ⟨f0f, f0t, f4t, f4f⟩ := ott_f_pair n h5
  obtain ⟨a1, a2, a3, a4, n04⟩ := ott_f_num n h5
  have hPof : ∀ c : Fin alg.robots → ZMod n, (∀ j, c j = 0 ∨ c j = 4) → (∃ j, c j = 0) →
      (∃ j, c j = 4) → ∀ x, (x = 4 ∨ x = 0) ↔ ∃ j, c j = x := by
    intro c hc ⟨j0, hj0⟩ ⟨j4, hj4⟩ x
    constructor
    · rintro (rfl | rfl)
      exacts [⟨j4, hj4⟩, ⟨j0, hj0⟩]
    · rintro ⟨j, rfl⟩
      exact (hc j).symm
  rcases hTw with hT | hT
  · refine ⟨true, fun c hc h0 h4 j => ?_⟩
    have hP := hPof c hc h0 h4
    rcases hc j with hj | hj
    · rw [hj, ite_eq_right n04, Bool.not_true, tower5_dest_of alg c _ hP j 0 hj false _ f0f _ hT]
      exact a1
    · rw [hj, ite_eq_left rfl, tower5_dest_of alg c _ hP j 4 hj true _ f4t _ hT]
      exact a2
  · refine ⟨false, fun c hc h0 h4 j => ?_⟩
    have hP := hPof c hc h0 h4
    rcases hc j with hj | hj
    · rw [hj, ite_eq_right n04, Bool.not_false, tower5_dest_of alg c _ hP j 0 hj true _ f0t _ hT]
      exact a4
    · rw [hj, ite_eq_left rfl, tower5_dest_of alg c _ hP j 4 hj false _ f4f _ hT]
      exact a3

/-- **The 5-ring tower start, case OneSMoveInOneTToward** ([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTowerMoveS_oneSMoveIn_oneTToward (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hS : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hc1 : ∀ i j, w.start alg.robots i = 3 → w.start alg.robots j = 3 → i = j)
    (hSm : alg.move w.n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) ≠ .stay)
    (hE : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) ≠ .stay) (hE' : alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) ≠ .stay)
    (hIn : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .fwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .bwd)
    (hb1 : ∀ i j, w.start alg.robots i = 1 → w.start alg.robots j = 1 → i = j)
    (hT : alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0) ≠ .stay ∧ alg.move w.n (fun z => if z = 0 ∨ z = -1 then 1 else 0) ≠ .stay)
    (hTw : alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .fwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = -1 then 1 else 0) = .bwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  -- the pair, centre, end-stay and `T`-stay hypotheses are not needed in this case
  have _unused := And.intro hS (And.intro hSm (And.intro hE (And.intro hE' hT)))
  obtain ⟨hall, ⟨i0, -, -, hi0, -⟩, ⟨a, ha⟩, ⟨r, hr⟩⟩ := hn
  obtain ⟨n03, n13, n01, n40, -, -⟩ := ott_f_ne w.n h5
  obtain ⟨fE, fE'⟩ := ott_f_end w.n h5
  have flip := ott_f_flip w.n h5
  have hi0r : i0 ≠ r := fun h => n03 (by rw [← hi0, ← hr, h])
  have har : a ≠ r := fun h => n13 (by rw [← ha, ← hr, h])
  have hia : i0 ≠ a := fun h => n01 (by rw [← hi0, ← ha, h])
  -- the robot on `3` goes to `4`
  have hP0 : ∀ x, (x = 0 ∨ x = 1 ∨ x = 3) ↔ ∃ j, w.start alg.robots j = x := by
    intro x
    constructor
    · rintro (rfl | rfl | rfl)
      exacts [⟨i0, hi0⟩, ⟨a, ha⟩, ⟨r, hr⟩]
    · rintro ⟨j, rfl⟩
      exact hall j
  have hd : ∃ o0, dest .none alg (w.start alg.robots) o0 r = 4 := by
    cases hmv : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) with
    | stay => exact absurd hmv h3
    | fwd =>
      refine ⟨true, ?_⟩
      rw [tower5_dest_of alg _ _ hP0 r 3 hr true _ (ott_f_s3 w.n h5 true) _ hmv]
      norm_num [Move.delta, sign]
    | bwd =>
      refine ⟨false, ?_⟩
      rw [tower5_dest_of alg _ _ hP0 r 3 hr false _ (ott_f_s3 w.n h5 false) _ hmv]
      norm_num [Move.delta, sign]
  obtain ⟨o0, hd⟩ := hd
  -- the robot on `1`, now an end of `4, 0, 1`, goes inward to `0`
  have hP1 : ∀ x, (x = 4 ∨ x = 0 ∨ x = 1) ↔
      ∃ j, Function.update (w.start alg.robots) r 4 j = x := by
    intro x
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨r, by simp⟩
      · exact ⟨i0, by rw [Function.update_of_ne hi0r, hi0]⟩
      · exact ⟨a, by rw [Function.update_of_ne har, ha]⟩
    · rintro ⟨j, rfl⟩
      by_cases hjr : j = r
      · subst hjr
        simp
      · rw [Function.update_of_ne hjr]
        rcases hall j with h | h | h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
        · exact absurd (hc1 j r h hr) hjr
  have hc1a : Function.update (w.start alg.robots) r 4 a = 1 := by
    rw [Function.update_of_ne har, ha]
  have hd' : ∃ o1, dest .none alg (Function.update (w.start alg.robots) r 4) o1 a = 0 := by
    rcases hIn with hmv | hmv
    · refine ⟨false, ?_⟩
      rw [tower5_dest_of alg _ _ hP1 a 1 hc1a false _ fE _ hmv]
      norm_num [Move.delta, sign]
    · refine ⟨true, ?_⟩
      rw [tower5_dest_of alg _ _ hP1 a 1 hc1a true _ fE' _ hmv]
      norm_num [Move.delta, sign]
  obtain ⟨o1, hd'⟩ := hd'
  -- afterwards, every activated robot goes to the other of the two adjacent nodes `4, 0`
  obtain ⟨b, hb⟩ := ott_flip alg h5 hTw
  have hk3 : 3 ≤ alg.robots := by
    have := r.isLt
    have := a.isLt
    have := i0.isLt
    have e1 : a.val ≠ r.val := fun h => har (Fin.ext h)
    have e2 : i0.val ≠ r.val := fun h => hi0r (Fin.ext h)
    have e3 : i0.val ≠ a.val := fun h => hia (Fin.ext h)
    omega
  have hk : 0 < alg.robots := by omega
  obtain ⟨π, hπ0, hπ1, hπ2⟩ := ott_perm3 hk3 r a i0 (Ne.symm har) (Ne.symm hi0r) (Ne.symm hia)
  have h0 : ottAct hk π 0 = r := by
    rw [ottAct_eq hk π 0 0 (by omega) (Nat.zero_mod _)]
    exact hπ0
  have h1 : ottAct hk π 1 = a := by
    rw [ottAct_eq hk π 1 1 (by omega) (Nat.mod_eq_of_lt (by omega))]
    exact hπ1
  have hp2 : ottPos (w.start alg.robots) (ottAct hk π) 2 =
      Function.update (Function.update (w.start alg.robots) r 4) a 0 := by
    show ottPos (w.start alg.robots) (ottAct hk π) (1 + 1) = _
    rw [ottPos_succ, ottPos_one, h1, h0, ite_eq_right one_ne_zero, ite_eq_left rfl]
  -- the phase invariant from round `2` on
  have key : ∀ t, 2 ≤ t →
      ottInv (ottPos (w.start alg.robots) (ottAct hk π) t) (t % alg.robots) a r i0 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      rw [hp2, Nat.mod_eq_of_lt (by omega : 2 < alg.robots)]
      have pa : Function.update (Function.update (w.start alg.robots) r 4) a 0 a = 0 :=
        Function.update_self _ _ _
      have pr : Function.update (Function.update (w.start alg.robots) r 4) a 0 r = 4 := by
        rw [Function.update_of_ne (Ne.symm har), Function.update_self]
      have pi : Function.update (Function.update (w.start alg.robots) r 4) a 0 i0 = 0 := by
        rw [Function.update_of_ne hia, Function.update_of_ne hi0r, hi0]
      refine ⟨fun j => ?_, fun h => absurd h (by norm_num), fun _ => ⟨?_, ?_⟩,
        fun _ h => absurd rfl h⟩
      · by_cases hja : j = a
        · subst hja
          exact Or.inl pa
        · by_cases hjr : j = r
          · subst hjr
            exact Or.inr pr
          · rw [Function.update_of_ne hja, Function.update_of_ne hjr]
            rcases hall j with h | h | h
            · exact Or.inl h
            · exact absurd (hb1 j a h ha) hja
            · exact absurd (hc1 j r h hr) hjr
      · rw [pa, pr]
        exact Ne.symm n40
      · rw [pa, pi]
    | succ t ht ih =>
      rw [ottPos_succ, ite_eq_right (by omega : t ≠ 0), ite_eq_right (by omega : t ≠ 1)]
      set c := ottPos (w.start alg.robots) (ottAct hk π) t with hc
      obtain ⟨hall', i1, i2, i3⟩ := ih
      have hall'' : ∀ j, Function.update c (ottAct hk π t) (-1 - c (ottAct hk π t)) j = 0 ∨
          Function.update c (ottAct hk π t) (-1 - c (ottAct hk π t)) j = 4 := by
        intro j
        by_cases hj : j = ottAct hk π t
        · subst hj
          rw [Function.update_self]
          exact (flip _ _ (hall' _) (hall' (ottAct hk π t))).2.2
        · rw [Function.update_of_ne hj]
          exact hall' j
      have hm := ott_mod_succ hk t
      have hq := Nat.mod_lt t hk
      rcases (show t % alg.robots = 0 ∨ t % alg.robots = 1 ∨ t % alg.robots = 2 ∨
          3 ≤ t % alg.robots by omega) with hq0 | hq1 | hq2 | hq3
      · have hact : ottAct hk π t = r := by
          rw [ottAct_eq hk π t 0 (by omega) hq0]
          exact hπ0
        have hq' : (t + 1) % alg.robots = 1 := by
          rcases hm with h | ⟨_, h⟩ <;> omega
        rw [hact] at hall''
        rw [hq', hact]
        obtain ⟨j1, j2⟩ := i3 (by omega) (by omega)
        refine ⟨hall'', fun _ => ⟨?_, ?_⟩, fun h => absurd h (by norm_num),
          fun h => absurd rfl h⟩
        · rw [Function.update_of_ne har, Function.update_self]
          exact (flip (c r) (c a) (hall' r) (hall' a)).1 (Ne.symm j1)
        · rw [Function.update_of_ne hi0r, Function.update_self, ← j2]
          exact (flip (c r) (c r) (hall' r) (hall' r)).2.1
      · have hact : ottAct hk π t = a := by
          rw [ottAct_eq hk π t 1 (by omega) hq1]
          exact hπ1
        have hq' : (t + 1) % alg.robots = 2 := by
          rcases hm with h | ⟨_, h⟩ <;> omega
        rw [hact] at hall''
        rw [hq', hact]
        obtain ⟨j1, j2⟩ := i1 hq1
        refine ⟨hall'', fun h => absurd h (by norm_num), fun _ => ⟨?_, ?_⟩,
          fun _ h => absurd rfl h⟩
        · rw [Function.update_of_ne (Ne.symm har), Function.update_self, j1]
          exact (flip (c r) (c r) (hall' r) (hall' r)).2.1
        · rw [Function.update_of_ne hia, Function.update_self, j1]
          exact ((flip (c r) (c i0) (hall' r) (hall' i0)).1 j2).symm
      · have hact : ottAct hk π t = i0 := by
          rw [ottAct_eq hk π t 2 (by omega) hq2]
          exact hπ2
        have hq'1 : (t + 1) % alg.robots ≠ 1 := by
          rcases hm with h | ⟨h, _⟩ <;> omega
        have hq'2 : (t + 1) % alg.robots ≠ 2 := by
          rcases hm with h | ⟨h, _⟩ <;> omega
        rw [hact] at hall''
        rw [hact]
        obtain ⟨j1, j2⟩ := i2 hq2
        refine ⟨hall'', fun h => absurd h hq'1, fun h => absurd h hq'2, fun _ _ => ⟨?_, ?_⟩⟩
        · rw [Function.update_of_ne (Ne.symm hia), Function.update_of_ne (Ne.symm hi0r)]
          exact j1
        · rw [Function.update_of_ne (Ne.symm hi0r), Function.update_self]
          refine (flip (c i0) (c r) (hall' i0) (hall' r)).1 ?_
          rw [← j2]
          exact j1
      · have nr : ottAct hk π t ≠ r := by
          intro h
          have := ottAct_val hk π t 0 (by omega) (h.trans hπ0.symm)
          omega
        have na : ottAct hk π t ≠ a := by
          intro h
          have := ottAct_val hk π t 1 (by omega) (h.trans hπ1.symm)
          omega
        have ni : ottAct hk π t ≠ i0 := by
          intro h
          have := ottAct_val hk π t 2 (by omega) (h.trans hπ2.symm)
          omega
        have hq'1 : (t + 1) % alg.robots ≠ 1 := by
          rcases hm with h | ⟨h, _⟩ <;> omega
        have hq'2 : (t + 1) % alg.robots ≠ 2 := by
          rcases hm with h | ⟨h, _⟩ <;> omega
        obtain ⟨j1, j2⟩ := i3 (by omega) (by omega)
        refine ⟨hall'', fun h => absurd h hq'1, fun h => absurd h hq'2, fun _ _ => ⟨?_, ?_⟩⟩
        · rw [Function.update_of_ne (Ne.symm na), Function.update_of_ne (Ne.symm nr)]
          exact j1
        · rw [Function.update_of_ne (Ne.symm nr), Function.update_of_ne (Ne.symm ni)]
          exact j2
  refine ⟨⟨ottPos (w.start alg.robots) (ottAct hk π), ottSched alg.robots hk π,
    ottOri o0 o1 b (ottPos (w.start alg.robots) (ottAct hk π)), rfl, ?_, ?_,
    ottSched_allows axes hs ho _ hk π⟩, ?_⟩
  · intro t j hj
    simp only [ottSched, Set.mem_singleton_iff] at hj
    subst hj
    rw [hm]
    rcases (show t = 0 ∨ t = 1 ∨ 2 ≤ t by omega) with rfl | rfl | ht
    · rw [ottPos_succ, Function.update_self, ite_eq_left rfl, ottPos_zero, h0]
      exact hd.symm
    · rw [ottPos_succ, Function.update_self, ite_eq_right one_ne_zero, ite_eq_left rfl, ottPos_one, h1, h0]
      exact hd'.symm
    · rw [ottPos_succ, Function.update_self, ite_eq_right (by omega : t ≠ 0),
        ite_eq_right (by omega : t ≠ 1)]
      have hori : ottOri o0 o1 b (ottPos (w.start alg.robots) (ottAct hk π)) t (ottAct hk π t) =
          if ottPos (w.start alg.robots) (ottAct hk π) t (ottAct hk π t) = 4 then b else !b := by
        simp only [ottOri, ite_eq_right (by omega : t ≠ 0), ite_eq_right (by omega : t ≠ 1)]
      rw [hori]
      have hK := key t ht
      obtain ⟨-, hz, hf⟩ := ottInv_split _ _ _ _ _ hK
      exact (hb _ hK.1 hz hf _).symm
  · intro t j hj
    simp only [ottSched, Set.mem_singleton_iff] at hj
    rw [ottPos_succ, Function.update_of_ne hj]
  · apply not_gathers_of_forall
    intro t
    show ¬ Gathered (ottPos (w.start alg.robots) (ottAct hk π) t)
    rcases (show t = 0 ∨ t = 1 ∨ 2 ≤ t by omega) with rfl | rfl | ht
    · intro hg
      have := hg i0 a
      rw [ottPos_zero, hi0, ha] at this
      exact n01 this
    · intro hg
      have := hg r i0
      rw [ottPos_one, h0, Function.update_self, Function.update_of_ne hi0r, hi0] at this
      exact n40 this
    · exact (ottInv_split _ _ _ _ _ (key t ht)).1

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC


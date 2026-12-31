module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.ThreeConsecutiveConverge

@[expose] public section

/-!
# The 5-ring with one hole, forced pair views: the centre stays, `E'` stays

Navarra2025Oblivious, Corollary III.1 (pp. 5–6). Piece of hub task #1421 (for #1395, #1374) under
no multiplicity detection and round robin. PROVED: `fiveFour_eitoFr_eStay` below, accepted with #1374 (Lean 54df89c6f).

The preceding status records the initial stub.

| Source | Lean theorem | Status |
| --- | --- | --- |
| Navarra2025Oblivious, Corollary III.1 (pp. 5–6), centre and `E'` stay | `fiveFour_eitoFr_eStay` | PROVED (accepted with #1374, Lean 54df89c6f) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

private theorem fiveFourEStay_forward (alg : RingProgram)
    (c : Fin alg.robots → ZMod 5) (j : Fin alg.robots) (v : ZMod 5 → ℕ)
    (hv : view .none c (c j) true = v) (hm : alg.move 5 v = .fwd) :
    dest .none alg c true j = c j + 1 := by
  unfold dest
  rw [hv, hm]
  rfl

private theorem fiveFourEStay_still (alg : RingProgram)
    (c : Fin alg.robots → ZMod 5) (j : Fin alg.robots) (o : Bool) (v : ZMod 5 → ℕ)
    (hv : view .none c (c j) o = v) (hm : alg.move 5 v = .stay) :
    dest .none alg c o j = c j := by
  simp [dest, hv, hm, Move.delta]

/-- **Forced case, `S` stays, `V` forced, `E'` stays**: as the parent stub, with the centre view `S`
answering `stay`, `V = {0,1,-2}` → `fwd`, `V' = {0,-1,2}` → `bwd`, and `E' = {0,-1,-2}` → `stay`. -/
theorem fiveFour_eitoFr_eStay (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hk : 5 ≤ alg.robots) (hng : ¬ Gathered (w.start alg.robots))
    (hc : ∃ y : ZMod w.n, (∀ j, w.start alg.robots j ≠ y) ∧ ∀ x, x ≠ y → ∃ j, w.start alg.robots j = x)
    (h0 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .fwd)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd)
    (hE' : ¬ alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .bwd)
    (hT : alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .fwd)
    (hT' : alg.move w.n (fun z => if z = 0 ∨ z = -1 then 1 else 0) = .bwd)
    (hD : alg.move w.n (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .fwd)
    (hD' : alg.move w.n (fun z => if z = 0 ∨ z = -2 then 1 else 0) = .bwd)
    (hS : alg.move w.n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) = .stay)
    (hV : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = -2 then 1 else 0) = .fwd)
    (hV' : alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = 2 then 1 else 0) = .bwd)
    (hEs : alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  rcases w with ⟨n, hn, start⟩
  change n = 5 at h5
  subst n
  obtain ⟨y, hole, cover⟩ := hc
  have hkpos : 0 < alg.robots := by omega
  let s : Fin alg.robots → ZMod 5 := fun j => start alg.robots j - y
  have hs0 (j : Fin alg.robots) : s j ≠ 0 := fun h => hole j (sub_eq_zero.mp h)
  have hsocc (x : ZMod 5) (hx : x ≠ 0) : ∃ j, s j = x := by
    have hxy : y + x ≠ y := by
      intro he
      apply hx
      calc
        x = (y + x) - y := by ring
        _ = 0 := by rw [he, sub_self]
    obtain ⟨j, hj⟩ := cover (y + x) hxy
    refine ⟨j, ?_⟩
    change start alg.robots j - y = x
    change start alg.robots j = y + x at hj
    rw [hj]
    abel

  -- Activate all robots at the first endpoint before any other robot.
  let key : Fin alg.robots → ℕ := fun j => if s j = 1 then 0 else 1
  let π := Tuple.sort key
  let rank (j : Fin alg.robots) := (π.symm j).val
  let act (t : ℕ) := π ⟨t % alg.robots, Nat.mod_lt _ hkpos⟩
  have rank_bound (j : Fin alg.robots) : rank j < alg.robots := (π.symm j).isLt
  have rank_act (t : ℕ) : rank (act t) = t % alg.robots := by simp [rank, act]
  have rank_first {i j : Fin alg.robots} (hi : s i = 1) (hj : s j ≠ 1) :
      rank i < rank j := cv_place_lt key i j (by simp [key, hi, hj])

  -- The first endpoint drains into its neighbour. The other robots never move.
  let q (t : ℕ) (j : Fin alg.robots) : ZMod 5 :=
    if s j = 1 ∧ rank j < t then 2 else s j
  let pos (t : ℕ) (j : Fin alg.robots) := y + q t j
  let orient (t : ℕ) (j : Fin alg.robots) := if q t j = 2 then false else true
  have q0 (t : ℕ) (j : Fin alg.robots) : q t j ≠ 0 := by
    unfold q
    split
    · decide
    · exact hs0 j
  have qocc (t : ℕ) (x : ZMod 5) (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
      ∃ j, q t j = x := by
    obtain ⟨j, hj⟩ := hsocc x hx0
    exact ⟨j, by simp [q, hj, hx1]⟩
  have hfirst (t : ℕ) (h : ∃ j, q t j = 1) :
      rank (act t) = t ∧ s (act t) = 1 := by
    obtain ⟨j, hj⟩ := h
    have hsource : s j = 1 ∧ t ≤ rank j := by
      unfold q at hj
      split at hj
      · exact False.elim ((by decide : (2 : ZMod 5) ≠ 1) hj)
      · rename_i h
        exact ⟨hj, Nat.le_of_not_gt (fun hlt => h ⟨hj, hlt⟩)⟩
    have ht : t < alg.robots := lt_of_le_of_lt hsource.2 (rank_bound j)
    have hr : rank (act t) = t := (rank_act t).trans (Nat.mod_eq_of_lt ht)
    refine ⟨hr, ?_⟩
    by_contra h
    have hlt := rank_first hsource.1 h
    omega
  have qidle (t : ℕ) (j : Fin alg.robots) (hj : j ≠ act t) : q (t + 1) j = q t j := by
    have hne : rank j ≠ t := by
      intro he
      have ht : t < alg.robots := he ▸ rank_bound j
      have ha : rank (act t) = t := (rank_act t).trans (Nat.mod_eq_of_lt ht)
      exact hj (π.symm.injective (Fin.ext (he.trans ha.symm)))
    have hlt : rank j < t + 1 ↔ rank j < t := by omega
    simp only [q, hlt]
  have qstill (t : ℕ) (h : ¬ ∃ j, q t j = 1) (j : Fin alg.robots) :
      q (t + 1) j = q t j := by
    by_cases hj : s j = 1
    · have hr : rank j < t := by
        by_contra hlt
        exact h ⟨j, by simp [q, hj, hlt]⟩
      have hr' : rank j < t + 1 := by omega
      simp [q, hj, hr, hr']
    · simp [q, hj]

  have view_of (t : ℕ) (p : ZMod 5) (o : Bool) (P : ZMod 5 → Prop)
      [dP : DecidablePred P]
      (hP : ∀ z, (∃ j, q t j = p + sign o * z) ↔ P z) :
      view .none (pos t) (y + p) o = fun z => if P z then 1 else 0 := by
    refine @cv_view_of 5 alg.robots (pos t) (y + p) o P dP ?_
    intro z
    rw [← hP z]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j, add_left_cancel (by simpa only [pos, add_assoc] using hj)⟩
    · rintro ⟨j, hj⟩
      exact ⟨j, by simp only [pos, hj, add_assoc]⟩
  have sign_true : (sign true : ZMod 5) = 1 := rfl
  have view_first (t : ℕ) (h : ∃ j, q t j = 1) :
      view .none (pos t) (y + 1) true = (fun z => if z = -1 then 0 else 1) := by
    have hocc (x : ZMod 5) : (∃ j, q t j = x) ↔ x ≠ 0 := by
      constructor
      · rintro ⟨j, rfl⟩
        exact q0 t j
      · intro hx
        by_cases hx1 : x = 1
        · simpa only [hx1] using h
        · exact qocc t x hx hx1
    have hv : view .none (pos t) (y + 1) true =
        (fun z => if z ≠ -1 then 1 else 0) := by
      apply view_of
      intro z
      rw [hocc, sign_true, one_mul]
      exact (by decide : ∀ z : ZMod 5, 1 + z ≠ 0 ↔ z ≠ -1) z
    rw [hv]
    funext z
    by_cases hz : z = -1 <;> simp [hz]

  refine ⟨{ pos := pos
            active := cv_sched alg.robots hkpos π
            orient := orient
            start := ?_
            step_active := ?_
            step_idle := ?_
            sched := by
              rw [hs, ho]
              exact cv_sched_ok alg.robots hkpos π },
    not_gathers_of_forall ?_⟩
  · funext j
    change y + q 0 j = start alg.robots j
    simp only [q, Nat.not_lt_zero, and_false, ite_false, s]
    ring
  · intro t j hj
    have hj' : j = act t := Set.mem_singleton_iff.mp hj
    subst j
    rw [hm]
    change y + q (t + 1) (act t) =
      dest .none alg (pos t) (orient t (act t)) (act t)
    by_cases h : ∃ j, q t j = 1
    · obtain ⟨hr, hj⟩ := hfirst t h
      have hq : q t (act t) = 1 := by simp [q, hj, hr]
      have hnext : q (t + 1) (act t) = 2 := by simp [q, hj, hr]
      have hor : orient t (act t) = true := by
        simp [orient, hq, show (1 : ZMod 5) ≠ 2 by decide]
      have hp : pos t (act t) = y + 1 := congrArg (fun x => y + x) hq
      rw [hnext, hor]
      calc
        y + 2 = pos t (act t) + 1 := by rw [hp]; ring
        _ = dest .none alg (pos t) true (act t) :=
          (fiveFourEStay_forward alg (pos t) (act t) _
            (by simpa only [hp] using view_first t h) h0).symm
    · have hocc (x : ZMod 5) : (∃ j, q t j = x) ↔ x ≠ 0 ∧ x ≠ 1 := by
        constructor
        · rintro ⟨j, rfl⟩
          exact ⟨q0 t j, fun he => h ⟨j, he⟩⟩
        · rintro ⟨hx0, hx1⟩
          exact qocc t x hx0 hx1
      have stay_at (p : ZMod 5) (o : Bool) (P : ZMod 5 → Prop)
          [DecidablePred P] (hp : q t (act t) = p) (hor : orient t (act t) = o)
          (hP : ∀ z, (p + sign o * z ≠ 0 ∧ p + sign o * z ≠ 1) ↔ P z)
          (hrule : alg.move 5 (fun z => if P z then 1 else 0) = .stay) :
          dest .none alg (pos t) (orient t (act t)) (act t) = pos t (act t) := by
        have he : pos t (act t) = y + p := congrArg (fun x => y + x) hp
        have hv : view .none (pos t) (y + p) o = fun z => if P z then 1 else 0 := by
          apply view_of
          intro z
          exact (hocc _).trans (hP z)
        rw [hor]
        exact fiveFourEStay_still alg (pos t) (act t) o _
          (by simpa only [he] using hv) hrule
      have nodes : ∀ p : ZMod 5, p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by decide
      rw [qstill t h (act t)]
      change pos t (act t) = dest .none alg (pos t) (orient t (act t)) (act t)
      symm
      rcases nodes (q t (act t)) with hp | hp | hp | hp | hp
      · exact (q0 t (act t) hp).elim
      · exact (h ⟨act t, hp⟩).elim
      · refine @stay_at 2 false (fun z => z = 0 ∨ z = -1 ∨ z = -2)
          (fun z => inferInstanceAs (Decidable (z = 0 ∨ z = -1 ∨ z = -2))) hp
          (by simp [orient, hp]) (by decide) hEs
      · refine @stay_at 3 true (fun z => z = -1 ∨ z = 0 ∨ z = 1)
          (fun z => inferInstanceAs (Decidable (z = -1 ∨ z = 0 ∨ z = 1))) hp
          (by simp [orient, hp, show (3 : ZMod 5) ≠ 2 by decide]) (by decide) hS
      · refine @stay_at 4 true (fun z => z = 0 ∨ z = -1 ∨ z = -2)
          (fun z => inferInstanceAs (Decidable (z = 0 ∨ z = -1 ∨ z = -2))) hp
          (by simp [orient, hp, show (4 : ZMod 5) ≠ 2 by decide]) (by decide) hEs
  · intro t j hj
    have hj' : j ≠ act t := fun he => hj (Set.mem_singleton_iff.mpr he)
    change y + q (t + 1) j = y + q t j
    rw [qidle t j hj']
  · intro t hg
    obtain ⟨i, hi⟩ := qocc t 2 (by decide) (by decide)
    obtain ⟨j, hj⟩ := qocc t 3 (by decide) (by decide)
    have he : pos t i = pos t j := hg i j
    change y + q t i = y + q t j at he
    rw [hi, hj] at he
    exact (by decide : (2 : ZMod 5) ≠ 3) (add_left_cancel he)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

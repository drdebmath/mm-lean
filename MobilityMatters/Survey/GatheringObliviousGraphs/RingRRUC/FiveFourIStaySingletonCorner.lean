module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers12
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.ThreeConsecutiveConverge

@[expose] public section

/-!
Navarra2025Oblivious, Corollary III.1 (pp. 5–6) → `fiveFour_iStaySingletonCorner` → PROVED.
One hole of a 5-ring, no multiplicity detection, round-robin scheduling, case `I` stays.

The stub of hub task #1628 recorded STATED ONLY; the theorem is now proved.

| Source | Lean theorem | Status |
| --- | --- | --- |
| Navarra2025Oblivious, Corollary III.1 (pp. 5–6), singleton endpoint and its interior neighbour | `fiveFour_iStaySingletonCorner` | PROVED |

The adversary's run, in signed offsets `d` (node `y + sign b * d`) from the hole `y`: the
order activates all robots at `1`, then the robot at `3`, then the robot at `4`, then all
robots at `2`.  A robot activated for the `m`-th time stands, after it, at `1 + m`, `2 + m`
(`3` after the first), `4 + m`, `2 + m` according to its start block; the robots at `3` and
`4` never meet, so the robots never gather.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The signed offset of a robot of start block `σ` after `m` activations. -/
def fsc_val (σ : ZMod 5) (m : ℕ) : ZMod 5 :=
  if σ = 3 then (if m = 0 then 3 else 2 + (m : ZMod 5)) else σ + (m : ZMod 5)

/-- The place of a start block in the order: `1`, `3`, `4`, `2`. -/
def fsc_key (σ : ZMod 5) : ℕ :=
  if σ = 1 then 0 else if σ = 3 then 1 else if σ = 4 then 2 else 3

/-- For every number `m` of activations, the signed offset `fsc_val 1 m` of a robot of start block `1` is `1 + (m : ZMod 5)`: the block at `1` is not the exceptional block `3`, so the `σ + m` branch of `fsc_val` applies. -/
private theorem fsc_val_one (m : ℕ) : fsc_val 1 m = 1 + (m : ZMod 5) := by
  unfold fsc_val; rw [ite_eq_right (show (1 : ZMod 5) ≠ 3 by decide)]

/-- For every number `m` of activations, the signed offset `fsc_val 2 m` of a robot of start block `2` is `2 + (m : ZMod 5)`: the block at `2` is not the exceptional block `3`, so the `σ + m` branch of `fsc_val` applies. -/
private theorem fsc_val_two (m : ℕ) : fsc_val 2 m = 2 + (m : ZMod 5) := by
  unfold fsc_val; rw [ite_eq_right (show (2 : ZMod 5) ≠ 3 by decide)]

/-- For every number `m` of activations, the signed offset `fsc_val 4 m` of a robot of start block `4` is `4 + (m : ZMod 5)`: the block at `4` is not the exceptional block `3`, so the `σ + m` branch of `fsc_val` applies. -/
private theorem fsc_val_four (m : ℕ) : fsc_val 4 m = 4 + (m : ZMod 5) := by
  unfold fsc_val; rw [ite_eq_right (show (4 : ZMod 5) ≠ 3 by decide)]

/-- A robot of start block `3` that has not yet been activated (`m = 0`) is still at offset `3`: `fsc_val 3 0 = 3`. -/
private theorem fsc_val_three_zero : fsc_val 3 0 = 3 := by
  unfold fsc_val; rw [ite_eq_left rfl, ite_eq_left rfl]

/-- For a robot of start block `3` activated `m` times with `hm : m ≠ 0`, the signed offset is `fsc_val 3 m = 2 + (m : ZMod 5)`. Its first activation moves it from `3` to `3`, so only later activations follow the `2 + m` pattern. -/
private theorem fsc_val_three (m : ℕ) (hm : m ≠ 0) : fsc_val 3 m = 2 + (m : ZMod 5) := by
  unfold fsc_val; rw [ite_eq_left rfl, ite_eq_right hm]


set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
/-- Navarra2025Oblivious, Corollary III.1 (pp. 5–6): one hole of a 5-ring, no multiplicity detection, round-robin scheduling, case `I` stays. Under `axes` with `hm : axes.multiplicity = .none`, `hs : axes.scheduler = .sequential` and `ho : axes.order = .roundRobin`, take a ring `w` with `h5 : w.n = 5` and an algorithm `alg` with at least five robots (`hk`). The node `y` is the hole (`hh`: no robot starts there) and every other node is occupied (`hpop`). The hypotheses `h0`, `h1`, `hT`, `hT'`, `hD`, `hD'`, `hS`, `hV`, `hV'`, `hEf`, `hW` and `hI` fix the move of `alg.move w.n` on the listed views, where a view marks the offsets `z` from the robot that carry a robot; in particular `hI` says that the view with only offset `-2` empty yields `.stay`. The hypotheses `h3` and `h4` say that at most one robot starts at signed distance `3`, respectively `4`, from `y` in direction `b`. The conclusion is an execution `e : Execution axes w alg` in which the robots never gather (`¬ Gathers e.pos`). -/
theorem fiveFour_iStaySingletonCorner (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance)
    (h5 : w.n = 5) (hk : 5 ≤ alg.robots)
    (y : ZMod w.n) (b : Bool)
    (hh : ∀ j, w.start alg.robots j ≠ y)
    (hpop : ∀ x, x ≠ y → ∃ j, w.start alg.robots j = x)
    (h0 : alg.move w.n (fun z => if z = -1 then 0 else 1) = .fwd)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd)
    (hT : alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .fwd)
    (hT' : alg.move w.n (fun z => if z = 0 ∨ z = -1 then 1 else 0) = .bwd)
    (hD : alg.move w.n (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .fwd)
    (hD' : alg.move w.n (fun z => if z = 0 ∨ z = -2 then 1 else 0) = .bwd)
    (hS : alg.move w.n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) = .stay)
    (hV : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = -2 then 1 else 0) = .fwd)
    (hV' : alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = 2 then 1 else 0) = .bwd)
    (hEf : alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .fwd)
    (hW : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = -2 then 1 else 0) ≠ .stay)
    (hI : alg.move w.n (fun z => if z = -2 then 0 else 1) = .stay)
    (h3 : Set.Subsingleton
      {j : Fin alg.robots | w.start alg.robots j = y + sign b * 3})
    (h4 : Set.Subsingleton
      {j : Fin alg.robots | w.start alg.robots j = y + sign b * 4}) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  rcases w with ⟨n, hn, start⟩
  change n = 5 at h5
  subst n
  dsimp only at hh hpop h3 h4 h0 h1 hS hV hD hEf
  replace h0 : alg.move 5 (fun z : ZMod 5 => if z = -1 then 0 else 1) = .fwd := h0
  replace h1 : alg.move 5 (fun z : ZMod 5 => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .bwd := h1
  replace hD : alg.move 5 (fun z : ZMod 5 => if z = 0 ∨ z = 2 then 1 else 0) = .fwd := hD
  replace hS : alg.move 5 (fun z : ZMod 5 => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) = .stay := hS
  replace hV : alg.move 5 (fun z : ZMod 5 => if z = 0 ∨ z = 1 ∨ z = -2 then 1 else 0) = .fwd := hV
  replace hEf : alg.move 5 (fun z : ZMod 5 => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .fwd :=
    hEf
  have hkpos : 0 < alg.robots := by omega
  have hk1 : 1 < alg.robots := by omega
  have hsb : (sign b : ZMod 5) * sign b = 1 := sign_mul_self b
  -- Signed offsets from the hole.
  let s : Fin alg.robots → ZMod 5 := fun j => sign b * (start alg.robots j - y)
  have hstart (j : Fin alg.robots) : start alg.robots j = y + sign b * s j := by
    show _ = y + sign b * (sign b * (start alg.robots j - y))
    linear_combination (y - start alg.robots j) * hsb
  have hs0 (j : Fin alg.robots) : s j ≠ 0 := by
    intro h; apply hh j; rw [hstart j, h, mul_zero, add_zero]
  have hsocc (x : ZMod 5) (hx : x ≠ 0) : ∃ j, s j = x := by
    have hne : y + sign b * x ≠ y := by
      intro he; apply hx
      linear_combination (sign b : ZMod 5) * he - x * hsb
    obtain ⟨j, hj⟩ := hpop _ hne
    refine ⟨j, ?_⟩
    show sign b * (start alg.robots j - y) = x
    rw [hj]; linear_combination x * hsb
  have huniq (x : ZMod 5)
      (hx : Set.Subsingleton {j : Fin alg.robots | start alg.robots j = y + sign b * x})
      (i j : Fin alg.robots) (hi : s i = x) (hj : s j = x) : i = j :=
    hx (show start alg.robots i = y + sign b * x by rw [hstart, hi])
      (show start alg.robots j = y + sign b * x by rw [hstart, hj])
  obtain ⟨jD, hjD⟩ := hsocc 2 (by decide)
  obtain ⟨jB, hjB⟩ := hsocc 3 (by decide)
  obtain ⟨jC, hjC⟩ := hsocc 4 (by decide)
  have hBu (l : Fin alg.robots) (hl : s l = 3) : l = jB := huniq 3 h3 l jB hl hjB
  have nodes : ∀ p : ZMod 5, p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 ∨ p = 4 := by decide
  -- The order `[1] [3] [4] [2]`.
  let key : Fin alg.robots → ℕ := fun j => fsc_key (s j)
  let π := Tuple.sort key
  let rank (j : Fin alg.robots) : ℕ := (π.symm j).val
  let act (t : ℕ) : Fin alg.robots := π ⟨t % alg.robots, Nat.mod_lt _ hkpos⟩
  have rank_act (t : ℕ) : rank (act t) = t % alg.robots := by simp [rank, act]
  -- The number of activations of each robot before round `t`.
  let f (t : ℕ) (j : Fin alg.robots) : ℕ := cv_flips alg.robots (rank j) t
  have f_lt (t c : ℕ) (hc : t / alg.robots = c) (l : Fin alg.robots)
      (h : fsc_key (s l) < fsc_key (s (act t))) : f t l = c + 1 := by
    have hr : rank l < t % alg.robots := by
      rw [← rank_act t]; exact cv_place_lt key l (act t) h
    show t / alg.robots + (if rank l < t % alg.robots then 1 else 0) = c + 1
    rw [ite_eq_left hr, hc]
  have f_gt (t c : ℕ) (hc : t / alg.robots = c) (l : Fin alg.robots)
      (h : fsc_key (s (act t)) < fsc_key (s l)) : f t l = c := by
    have hr : ¬ rank l < t % alg.robots := by
      rw [← rank_act t]; exact Nat.lt_asymm (cv_place_lt key (act t) l h)
    show t / alg.robots + (if rank l < t % alg.robots then 1 else 0) = c
    rw [ite_eq_right hr, hc, Nat.add_zero]
  have f_self (t c : ℕ) (hc : t / alg.robots = c) : f t (act t) = c := by
    show t / alg.robots + (if rank (act t) < t % alg.robots then 1 else 0) = c
    rw [rank_act, ite_eq_right (lt_irrefl _), hc, Nat.add_zero]
  have f_any (t c : ℕ) (hc : t / alg.robots = c) (l : Fin alg.robots) :
      f t l = c ∨ f t l = c + 1 := by
    show t / alg.robots + (if rank l < t % alg.robots then 1 else 0) = c ∨
      t / alg.robots + (if rank l < t % alg.robots then 1 else 0) = c + 1
    rw [hc]; split_ifs <;> simp
  have f_next (t : ℕ) : f (t + 1) (act t) = f t (act t) + 1 := by
    show cv_flips alg.robots (rank (act t)) (t + 1) = cv_flips alg.robots (rank (act t)) t + 1
    rw [rank_act]; exact cv_flips_self _ _ hk1
  have f_idle (t : ℕ) (l : Fin alg.robots) (h : l ≠ act t) : f (t + 1) l = f t l := by
    apply cv_flips_other _ _ _ hk1 (π.symm l).isLt
    intro he; apply h
    apply π.symm.injective; apply Fin.ext
    exact he.trans (rank_act t).symm
  -- The run in signed offsets, the effective orientation, and the actual run.
  let q (t : ℕ) (j : Fin alg.robots) : ZMod 5 := fsc_val (s j) (f t j)
  let u (t : ℕ) (j : Fin alg.robots) : Bool := if s j = 4 ∧ f t j = 0 then false else true
  let pos (t : ℕ) (j : Fin alg.robots) : ZMod 5 := y + sign b * q t j
  let orient (t : ℕ) (j : Fin alg.robots) : Bool := b == u t j
  have qv (t : ℕ) (l : Fin alg.robots) (m : ℕ) (hf : f t l = m) : q t l = fsc_val (s l) m := by
    show fsc_val (s l) (f t l) = _; rw [hf]
  have hu_true (t : ℕ) (h : ¬ (s (act t) = 4 ∧ f t (act t) = 0)) : u t (act t) = true := by
    show (if s (act t) = 4 ∧ f t (act t) = 0 then false else true) = true
    rw [ite_eq_right h]
  have step (t : ℕ) (p : ZMod 5) (hp : q t (act t) = p) (uu : Bool) (hu : u t (act t) = uu)
      (V : ZMod 5 → ℕ) (mv : Move) (hmv : alg.move 5 V = mv)
      (hV01 : ∀ z, V z = 0 ∨ V z = 1)
      (hP : ∀ z, (∃ l, q t l = p + sign uu * z) ↔ V z = 1)
      (hnext : q (t + 1) (act t) = p + sign uu * mv.delta) :
      pos (t + 1) (act t) = dest .none alg (pos t) (orient t (act t)) (act t) := by
    have hpos : pos t (act t) = y + sign b * p := by
      show y + sign b * q t (act t) = _; rw [hp]
    have hor : orient t (act t) = (b == uu) := by
      show (b == u t (act t)) = _; rw [hu]
    have hVeq : (fun z => if V z = 1 then 1 else 0) = V := by
      funext z; rcases hV01 z with h | h <;> simp [h]
    have hv : view .none (pos t) (y + sign b * p) (b == uu) = V := by
      refine (cv_view_of (pos t) (y + sign b * p) (b == uu) (fun z => V z = 1) ?_).trans hVeq
      intro z
      show (∃ l, pos t l = y + sign b * p + sign (b == uu) * z) ↔ V z = 1
      rw [← hP z, sign_beq]
      constructor
      · rintro ⟨l, hl⟩
        refine ⟨l, ?_⟩
        change y + sign b * q t l = y + sign b * p + sign b * sign uu * z at hl
        linear_combination (sign b : ZMod 5) * hl - (q t l - p - sign uu * z) * hsb
      · rintro ⟨l, hl⟩
        refine ⟨l, ?_⟩
        show y + sign b * q t l = y + sign b * p + sign b * sign uu * z
        rw [hl]; ring
    unfold dest
    rw [hor, hpos, hv, hmv, sign_beq]
    show y + sign b * q (t + 1) (act t) = _
    rw [hnext]; ring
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
    have h0f : f 0 j = 0 := by simp [f, cv_flips]
    have hval : fsc_val (s j) 0 = s j := by
      by_cases h : s j = 3
      · rw [h, fsc_val_three_zero]
      · unfold fsc_val; rw [ite_eq_right h]; simp
    show y + sign b * q 0 j = start alg.robots j
    rw [qv 0 j 0 h0f, hval, hstart j]
  · intro t j hj
    have hj' : j = act t := Set.mem_singleton_iff.mp hj
    subst hj'
    rw [hm]
    obtain ⟨c, hc⟩ : ∃ c, t / alg.robots = c := ⟨_, rfl⟩
    have hfs := f_self t c hc
    have hfn : f (t + 1) (act t) = c + 1 := by rw [f_next, hfs]
    rcases nodes (s (act t)) with hsj | hsj | hsj | hsj | hsj
    · exact absurd hsj (hs0 _)
    · -- The block at `1`.
      have hu := hu_true t (by rw [hsj]; rintro ⟨h, -⟩; exact absurd h (by decide))
      by_cases hc0 : c = 0
      · subst hc0
        have hocc : ∀ x, (∃ l, q t l = x) ↔ (x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4) := by
          intro x; constructor
          · rintro ⟨l, rfl⟩
            rcases nodes (s l) with hl | hl | hl | hl | hl
            · exact absurd hl (hs0 l)
            · rcases f_any t 0 hc l with hf | hf <;> rw [qv t l _ hf, hl, fsc_val_one] <;> ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))
            · rw [qv t l _ (f_gt t 0 hc l (by rw [hl, hsj]; decide)), hl, fsc_val_two]; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))
            · rw [qv t l _ (f_gt t 0 hc l (by rw [hl, hsj]; decide)), hl, fsc_val_three_zero]
              ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))
            · rw [qv t l _ (f_gt t 0 hc l (by rw [hl, hsj]; decide)), hl, fsc_val_four]; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))
          · rintro (rfl | rfl | rfl | rfl)
            · exact ⟨act t, by rw [qv t _ _ hfs, hsj, fsc_val_one]; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))⟩
            · exact ⟨jD, by
                rw [qv t jD _ (f_gt t 0 hc jD (by rw [hjD, hsj]; decide)), hjD, fsc_val_two]
                ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))⟩
            · exact ⟨jB, by
                rw [qv t jB _ (f_gt t 0 hc jB (by rw [hjB, hsj]; decide)), hjB,
                  fsc_val_three_zero]⟩
            · exact ⟨jC, by
                rw [qv t jC _ (f_gt t 0 hc jC (by rw [hjC, hsj]; decide)), hjC, fsc_val_four]
                ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))⟩
        exact step t 1 (by rw [qv t _ _ hfs, hsj, fsc_val_one]; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))) true hu _ .fwd h0
          (by decide) (fun z => (hocc _).trans (by revert z; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))))
          (by rw [qv (t + 1) _ _ hfn, hsj, fsc_val_one]; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide)))
      · have hocc : ∀ x, (∃ l, q t l = x) ↔
            (x = 1 + (c : ZMod 5) ∨ x = 2 + (c : ZMod 5) ∨ x = 4 + (c : ZMod 5)) := by
          intro x; constructor
          · rintro ⟨l, rfl⟩
            rcases nodes (s l) with hl | hl | hl | hl | hl
            · exact absurd hl (hs0 l)
            · rcases f_any t c hc l with hf | hf <;> rw [qv t l _ hf, hl, fsc_val_one] <;> ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))
            · rw [qv t l _ (f_gt t c hc l (by rw [hl, hsj]; decide)), hl, fsc_val_two]; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))
            · rw [qv t l _ (f_gt t c hc l (by rw [hl, hsj]; decide)), hl, fsc_val_three _ hc0]
              ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))
            · rw [qv t l _ (f_gt t c hc l (by rw [hl, hsj]; decide)), hl, fsc_val_four]; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))
          · rintro (rfl | rfl | rfl)
            · exact ⟨act t, by rw [qv t _ _ hfs, hsj, fsc_val_one]⟩
            · exact ⟨jD, by
                rw [qv t jD _ (f_gt t c hc jD (by rw [hjD, hsj]; decide)), hjD, fsc_val_two]⟩
            · exact ⟨jC, by
                rw [qv t jC _ (f_gt t c hc jC (by rw [hjC, hsj]; decide)), hjC, fsc_val_four]⟩
        exact step t (1 + (c : ZMod 5)) (by rw [qv t _ _ hfs, hsj, fsc_val_one]) true hu _ .fwd hV
          (by decide) (fun z => (hocc _).trans (by revert z; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))))
          (by rw [qv (t + 1) _ _ hfn, hsj, fsc_val_one]; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide)))
    · -- The block at `2`.
      have hu := hu_true t (by rw [hsj]; rintro ⟨h, -⟩; exact absurd h (by decide))
      have hocc : ∀ x, (∃ l, q t l = x) ↔
          (x = (c : ZMod 5) ∨ x = 2 + (c : ZMod 5) ∨ x = 3 + (c : ZMod 5)) := by
        intro x; constructor
        · rintro ⟨l, rfl⟩
          rcases nodes (s l) with hl | hl | hl | hl | hl
          · exact absurd hl (hs0 l)
          · rw [qv t l _ (f_lt t c hc l (by rw [hl, hsj]; decide)), hl, fsc_val_one]; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))
          · rcases f_any t c hc l with hf | hf <;> rw [qv t l _ hf, hl, fsc_val_two] <;> ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))
          · rw [qv t l _ (f_lt t c hc l (by rw [hl, hsj]; decide)), hl,
              fsc_val_three _ (Nat.succ_ne_zero _)]
            ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))
          · rw [qv t l _ (f_lt t c hc l (by rw [hl, hsj]; decide)), hl, fsc_val_four]; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))
        · rintro (rfl | rfl | rfl)
          · exact ⟨jC, by
              rw [qv t jC _ (f_lt t c hc jC (by rw [hjC, hsj]; decide)), hjC, fsc_val_four]
              ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))⟩
          · exact ⟨act t, by rw [qv t _ _ hfs, hsj, fsc_val_two]⟩
          · exact ⟨jB, by
              rw [qv t jB _ (f_lt t c hc jB (by rw [hjB, hsj]; decide)), hjB,
                fsc_val_three _ (Nat.succ_ne_zero _)]
              ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))⟩
      exact step t (2 + (c : ZMod 5)) (by rw [qv t _ _ hfs, hsj, fsc_val_two]) true hu _ .fwd hV
        (by decide) (fun z => (hocc _).trans (by revert z; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))))
        (by rw [qv (t + 1) _ _ hfn, hsj, fsc_val_two]; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide)))
    · -- The robot at `3`.
      have hu := hu_true t (by rw [hsj]; rintro ⟨h, -⟩; exact absurd h (by decide))
      have hself (l : Fin alg.robots) (hl : s l = 3) : l = act t :=
        (hBu l hl).trans (hBu (act t) hsj).symm
      by_cases hc0 : c = 0
      · subst hc0
        have hocc : ∀ x, (∃ l, q t l = x) ↔ (x = 2 ∨ x = 3 ∨ x = 4) := by
          intro x; constructor
          · rintro ⟨l, rfl⟩
            rcases nodes (s l) with hl | hl | hl | hl | hl
            · exact absurd hl (hs0 l)
            · rw [qv t l _ (f_lt t 0 hc l (by rw [hl, hsj]; decide)), hl, fsc_val_one]; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))
            · rw [qv t l _ (f_gt t 0 hc l (by rw [hl, hsj]; decide)), hl, fsc_val_two]; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))
            · rw [hself l hl, qv t _ _ hfs, hsj, fsc_val_three_zero]; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))
            · rw [qv t l _ (f_gt t 0 hc l (by rw [hl, hsj]; decide)), hl, fsc_val_four]; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))
          · rintro (rfl | rfl | rfl)
            · exact ⟨jD, by
                rw [qv t jD _ (f_gt t 0 hc jD (by rw [hjD, hsj]; decide)), hjD, fsc_val_two]
                ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))⟩
            · exact ⟨act t, by rw [qv t _ _ hfs, hsj, fsc_val_three_zero]⟩
            · exact ⟨jC, by
                rw [qv t jC _ (f_gt t 0 hc jC (by rw [hjC, hsj]; decide)), hjC, fsc_val_four]
                ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))⟩
        exact step t 3 (by rw [qv t _ _ hfs, hsj, fsc_val_three_zero]) true hu _ .stay hS
          (by decide) (fun z => (hocc _).trans (by revert z; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))))
          (by rw [qv (t + 1) _ _ hfn, hsj, fsc_val_three _ (Nat.succ_ne_zero _)]; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide)))
      · have hocc : ∀ x, (∃ l, q t l = x) ↔ (x = 2 + (c : ZMod 5) ∨ x = 4 + (c : ZMod 5)) := by
          intro x; constructor
          · rintro ⟨l, rfl⟩
            rcases nodes (s l) with hl | hl | hl | hl | hl
            · exact absurd hl (hs0 l)
            · rw [qv t l _ (f_lt t c hc l (by rw [hl, hsj]; decide)), hl, fsc_val_one]; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))
            · rw [qv t l _ (f_gt t c hc l (by rw [hl, hsj]; decide)), hl, fsc_val_two]; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))
            · rw [hself l hl, qv t _ _ hfs, hsj, fsc_val_three _ hc0]; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))
            · rw [qv t l _ (f_gt t c hc l (by rw [hl, hsj]; decide)), hl, fsc_val_four]; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))
          · rintro (rfl | rfl)
            · exact ⟨jD, by
                rw [qv t jD _ (f_gt t c hc jD (by rw [hjD, hsj]; decide)), hjD, fsc_val_two]⟩
            · exact ⟨jC, by
                rw [qv t jC _ (f_gt t c hc jC (by rw [hjC, hsj]; decide)), hjC, fsc_val_four]⟩
        exact step t (2 + (c : ZMod 5)) (by rw [qv t _ _ hfs, hsj, fsc_val_three _ hc0])
          true hu _ .fwd hD
          (by decide) (fun z => (hocc _).trans (by revert z; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))))
          (by rw [qv (t + 1) _ _ hfn, hsj, fsc_val_three _ (Nat.succ_ne_zero _)]; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide)))
    · -- The robot at `4`.
      have hself (l : Fin alg.robots) (hl : s l = 4) : l = act t :=
        (huniq 4 h4 l jC hl hjC).trans (huniq 4 h4 (act t) jC hsj hjC).symm
      have hocc : ∀ x, (∃ l, q t l = x) ↔
          (x = 2 + (c : ZMod 5) ∨ x = 3 + (c : ZMod 5) ∨ x = 4 + (c : ZMod 5)) := by
        intro x; constructor
        · rintro ⟨l, rfl⟩
          rcases nodes (s l) with hl | hl | hl | hl | hl
          · exact absurd hl (hs0 l)
          · rw [qv t l _ (f_lt t c hc l (by rw [hl, hsj]; decide)), hl, fsc_val_one]; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))
          · rw [qv t l _ (f_gt t c hc l (by rw [hl, hsj]; decide)), hl, fsc_val_two]; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))
          · rw [qv t l _ (f_lt t c hc l (by rw [hl, hsj]; decide)), hl,
              fsc_val_three _ (Nat.succ_ne_zero _)]
            ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))
          · rw [hself l hl, qv t _ _ hfs, hsj, fsc_val_four]; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))
        · rintro (rfl | rfl | rfl)
          · exact ⟨jD, by
              rw [qv t jD _ (f_gt t c hc jD (by rw [hjD, hsj]; decide)), hjD, fsc_val_two]⟩
          · exact ⟨jB, by
              rw [qv t jB _ (f_lt t c hc jB (by rw [hjB, hsj]; decide)), hjB,
                fsc_val_three _ (Nat.succ_ne_zero _)]
              ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))⟩
          · exact ⟨act t, by rw [qv t _ _ hfs, hsj, fsc_val_four]⟩
      by_cases hc0 : c = 0
      · subst hc0
        have hu : u t (act t) = false := by
          show (if s (act t) = 4 ∧ f t (act t) = 0 then false else true) = false
          rw [ite_eq_left ⟨hsj, hfs⟩]
        exact step t 4 (by rw [qv t _ _ hfs, hsj, fsc_val_four]; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))) false hu _ .bwd h1
          (by decide) (fun z => (hocc _).trans (by revert z; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))))
          (by rw [qv (t + 1) _ _ hfn, hsj, fsc_val_four]; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide)))
      · have hu := hu_true t (by rintro ⟨-, h⟩; exact hc0 (hfs.symm.trans h))
        exact step t (4 + (c : ZMod 5)) (by rw [qv t _ _ hfs, hsj, fsc_val_four])
          true hu _ .fwd hEf
          (by decide) (fun z => (hocc _).trans (by revert z; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))))
          (by rw [qv (t + 1) _ _ hfn, hsj, fsc_val_four]; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide)))
  · intro t j hj
    have hj' : j ≠ act t := fun he => hj (Set.mem_singleton_iff.mpr he)
    show y + sign b * fsc_val (s j) (f (t + 1) j) = y + sign b * fsc_val (s j) (f t j)
    rw [f_idle t j hj']
  · intro t hg
    have he : pos t jB = pos t jC := hg jB jC
    have hq : q t jB = q t jC := by
      change y + sign b * q t jB = y + sign b * q t jC at he
      linear_combination (sign b : ZMod 5) * he - (q t jB - q t jC) * hsb
    have hrk : rank jB < rank jC :=
      cv_place_lt key jB jC (by show fsc_key (s jB) < fsc_key (s jC); rw [hjB, hjC]; decide)
    obtain ⟨c, hc⟩ : ∃ c, t / alg.robots = c := ⟨_, rfl⟩
    have fB : f t jB = c + if rank jB < t % alg.robots then 1 else 0 := by
      show t / alg.robots + _ = _; rw [hc]
    have fC : f t jC = c + if rank jC < t % alg.robots then 1 else 0 := by
      show t / alg.robots + _ = _; rw [hc]
    rw [qv t jB _ fB, qv t jC _ fC, hjB, hjC, fsc_val_four] at hq
    by_cases hC1 : rank jC < t % alg.robots
    · rw [ite_eq_left (lt_trans hrk hC1), ite_eq_left hC1, fsc_val_three _ (by omega)] at hq
      revert hq; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))
    · rw [ite_eq_right hC1, Nat.add_zero] at hq
      by_cases hB1 : rank jB < t % alg.robots
      · rw [ite_eq_left hB1, fsc_val_three _ (by omega)] at hq
        revert hq; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))
      · rw [ite_eq_right hB1, Nat.add_zero] at hq
        by_cases hc0 : c = 0
        · subst hc0
          rw [fsc_val_three_zero] at hq
          revert hq; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))
        · rw [fsc_val_three _ hc0] at hq
          revert hq; ((try push_cast) <;> first | decide | (generalize (c : ZMod 5) = C; revert C; decide))

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

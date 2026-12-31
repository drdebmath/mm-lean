module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import Mathlib.Tactic.Abel
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 stays, EndAway: StayDistOut

[Navarra2025Oblivious] Theorem III.3, p.5 → `fiveTower_awayStay_endAway_StayDistOut` → PROVED (CONDITIONAL: StayDistOut move profile, V3 stays).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- Every element of `ZMod 5` is one of `0`, `1`, `2`, `3` or `4`. -/
private theorem towerDistOut_nodes : ∀ z : ZMod 5,
    z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 ∨ z = 4 := by
  decide

/-- The occupied-offset set containing `0`, and containing `1`, `2`, `3` and `4` exactly when the corresponding Boolean `a`, `b`, `c` and `d` is `true`. -/
def towerDistOut_mask (a b c d : Bool) : Finset (ZMod 5) :=
  ({0} : Finset (ZMod 5)) ∪ (if a then {1} else ∅) ∪ (if b then {2} else ∅) ∪
    (if c then {3} else ∅) ∪ (if d then {4} else ∅)

/-- Membership in `towerDistOut_mask a b c d` is characterised by `0` always being present and by `1`, `2`, `3` and `4` being present exactly when `a`, `b`, `c` and `d` are `true`, respectively. -/
private theorem towerDistOut_mask_mem (a b c d : Bool) :
    let s := towerDistOut_mask a b c d
    0 ∈ s ∧ (1 ∈ s ↔ a = true) ∧ (2 ∈ s ↔ b = true) ∧
      (3 ∈ s ↔ c = true) ∧ (4 ∈ s ↔ d = true) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Every `Finset (ZMod 5)` containing `0` is `towerDistOut_mask a b c d` for the Booleans recording membership of `1`, `2`, `3` and `4`. -/
private theorem towerDistOut_mask_exists (s : Finset (ZMod 5)) (h0 : 0 ∈ s) :
    ∃ a b c d, s = towerDistOut_mask a b c d := by
  let a := decide ((1 : ZMod 5) ∈ s)
  let b := decide ((2 : ZMod 5) ∈ s)
  let c := decide ((3 : ZMod 5) ∈ s)
  let d := decide ((4 : ZMod 5) ∈ s)
  obtain ⟨m0, m1, m2, m3, m4⟩ := towerDistOut_mask_mem a b c d
  refine ⟨a, b, c, d, ?_⟩
  ext z
  rcases towerDistOut_nodes z with rfl | rfl | rfl | rfl | rfl
  · exact iff_of_true h0 m0
  · simpa [a] using m1.symm
  · simpa [b] using m2.symm
  · simpa [c] using m3.symm
  · simpa [d] using m4.symm

/-- The set `s` is separated when some `x ∈ s` also has `x + 2 ∈ s`, i.e. when two occupied offsets differ by `2` in `ZMod 5`. -/
abbrev towerDistOut_separated (s : Finset (ZMod 5)) : Prop :=
  ∃ x ∈ s, x + 2 ∈ s

/-- The prescribed moves for the two orientations on the occupied-offset set `s`: on `{0, 1, 2}` or `{0, 3, 4}` at least one of `f` and `r` is `.stay`, while `f` is forced to `.bwd` on `{0, 1, 3}`, `.fwd` on `{0, 2, 4}`, `.stay` on `{0, 2, 3}`, `.bwd` on `{0, 2}` and `.fwd` on `{0, 3}`. -/
abbrev towerDistOut_rules (s : Finset (ZMod 5)) (f r : Move) : Prop :=
  ((s = {0, 1, 2} ∨ s = {0, 3, 4}) → f = .stay ∨ r = .stay) ∧
    (s = {0, 1, 3} → f = .bwd) ∧ (s = {0, 2, 4} → f = .fwd) ∧
    (s = {0, 2, 3} → f = .stay) ∧
    (s = {0, 2} → f = .bwd) ∧ (s = {0, 3} → f = .fwd)

-- Erasing the active site is safe for this check even when other robots remain there.
/-- Starting from the separated mask `towerDistOut_mask a b c d`, if `towerDistOut_rules` holds for the moves `f` and `r`, then erasing `0` and inserting `f.delta`, or erasing `0` and inserting `-r.delta`, leaves a separated set. -/
private theorem towerDistOut_mask_step (a b c d : Bool) (f r : Move) :
    let s := towerDistOut_mask a b c d
    towerDistOut_rules s f r → towerDistOut_separated s →
      towerDistOut_separated (insert f.delta (s.erase 0)) ∨
        towerDistOut_separated (insert (-r.delta) (s.erase 0)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> cases r <;> decide

/-- The occupancy view of `s` under orientation `o`: the indicator of `sign o * z ∈ s`, taking value `1` on occupied offsets and `0` otherwise. -/
def towerDistOut_frame (s : Finset (ZMod 5)) (o : Bool) : ZMod 5 → ℕ :=
  fun z => if sign o * z ∈ s then 1 else 0

/-- Under orientation `true`, the frame is the plain occupancy indicator of `s`. -/
private theorem towerDistOut_frame_true (s : Finset (ZMod 5)) :
    towerDistOut_frame s true = fun z => if z ∈ s then 1 else 0 := by
  funext z
  simp [towerDistOut_frame, sign]

/-- Reflection identifies the two orientations on the reflected pair: the `false` frame of `{0, 1, 2}` equals the `true` frame of `{0, 3, 4}`, and vice versa. -/
private theorem towerDistOut_reflect :
    towerDistOut_frame {0, 1, 2} false = towerDistOut_frame {0, 3, 4} true ∧
      towerDistOut_frame {0, 3, 4} false = towerDistOut_frame {0, 1, 2} true := by
  constructor <;> funext z
  all_goals rcases towerDistOut_nodes z with rfl | rfl | rfl | rfl | rfl <;> decide

/-- A configuration `c` is safe when two robots are at distance `2` in `ZMod 5`: some indices `i` and `j` satisfy `c j = c i + 2`. -/
abbrev towerDistOut_safe {k : ℕ} (c : Fin k → ZMod 5) : Prop :=
  ∃ i j, c j = c i + 2

/-- If `alg` obeys `towerDistOut_rules` on every occupied-offset set and `c` is safe, then some orientation `o` keeps the configuration safe after robot `j` moves to `dest .none alg c o j`. -/
private theorem towerDistOut_step (alg : RingProgram)
    (hrules : ∀ s, towerDistOut_rules s (alg.move 5 (towerDistOut_frame s true))
      (alg.move 5 (towerDistOut_frame s false)))
    (c : Fin alg.robots → ZMod 5) (j : Fin alg.robots) (hc : towerDistOut_safe c) :
    ∃ o, towerDistOut_safe (Function.update c j (dest .none alg c o j)) := by
  classical
  let s : Finset (ZMod 5) := Finset.univ.filter (fun x => ∃ i, c i = c j + x)
  have hS (x : ZMod 5) : x ∈ s ↔ ∃ i, c i = c j + x := by
    simp [s]
  have h0 : 0 ∈ s := (hS 0).2 ⟨j, by simp⟩
  have hsep : towerDistOut_separated s := by
    obtain ⟨i, l, hil⟩ := hc
    refine ⟨c i - c j, (hS _).2 ⟨i, by abel⟩, (hS _).2 ⟨l, ?_⟩⟩
    rw [hil] <;> abel
  have hdest (o : Bool) : dest .none alg c o j =
      c j + sign o * (alg.move 5 (towerDistOut_frame s o)).delta := by
    have hp (x : ZMod 5) : x - c j ∈ s ↔ ∃ i, c i = x := by
      have hx : c j + (x - c j) = x := by abel
      rw [hS, hx]
    have hv : view .none c (c j) o = towerDistOut_frame s o := by
      rw [tower5_view_indicator c (fun x => x - c j ∈ s) hp]
      funext z
      have hz : c j + sign o * z - c j = sign o * z := by abel
      simp only [towerDistOut_frame, hz]
    simp only [dest, hv]
  have hkeep (d : ZMod 5) (hd : towerDistOut_separated (insert d (s.erase 0))) :
      towerDistOut_safe (Function.update c j (c j + d)) := by
    have hmem (x : ZMod 5) (hx : x ∈ insert d (s.erase 0)) :
        ∃ i, Function.update c j (c j + d) i = c j + x := by
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨j, by simp⟩
      · obtain ⟨hne, hxs⟩ := Finset.mem_erase.mp hx
        obtain ⟨i, hi⟩ := (hS x).1 hxs
        have hij : i ≠ j := by
          intro he
          subst i
          apply hne
          have heq : c j + x = c j + 0 := by simpa only [add_zero] using hi.symm
          exact add_left_cancel heq
        exact ⟨i, by rw [Function.update_of_ne hij, hi]⟩
    obtain ⟨x, hx, hx₂⟩ := hd
    obtain ⟨i, hi⟩ := hmem x hx
    obtain ⟨l, hl⟩ := hmem (x + 2) hx₂
    exact ⟨i, l, by rw [hl, hi, add_assoc]⟩
  obtain ⟨a, b, e, d, hmask⟩ := towerDistOut_mask_exists s h0
  have hstep := towerDistOut_mask_step a b e d
    (alg.move 5 (towerDistOut_frame s true)) (alg.move 5 (towerDistOut_frame s false))
  rw [← hmask] at hstep
  rcases hstep (hrules s) hsep with hf | hr
  · refine ⟨true, ?_⟩
    rw [hdest true]
    simpa [sign] using hkeep _ hf
  · refine ⟨false, ?_⟩
    rw [hdest false]
    simpa [sign] using hkeep _ hr

theorem fiveTower_awayStay_endAway_StayDistOut
    (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) = .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .bwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .fwd)
    (hE1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd) (hE2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hIs : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay)
    (hceStay : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .stay ∨
      alg.move w.n (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .stay))
    (hctrMoves : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) ≠ .stay)
    (hdistOut : (alg.move w.n (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .bwd ∧
      alg.move w.n (fun z => if z = 0 ∨ z = 3 then 1 else 0) = .fwd)) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  rcases w with ⟨n, hnmin, start⟩
  change n = 5 at h5
  subst n
  obtain ⟨v, hv⟩ := hn.2.2.1
  obtain ⟨q, hq⟩ := hn.2.2.2
  change start alg.robots v = 1 at hv
  change start alg.robots q = 3 at hq
  have hk : 0 < alg.robots := Nat.lt_of_le_of_lt (Nat.zero_le _) v.isLt
  have hinit : towerDistOut_safe (start alg.robots) := by
    refine ⟨v, q, ?_⟩
    rw [hv, hq] <;> decide
  have hrules : ∀ s, towerDistOut_rules s (alg.move 5 (towerDistOut_frame s true))
      (alg.move 5 (towerDistOut_frame s false)) := by
    intro s
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (rfl | rfl)
      · rw [towerDistOut_reflect.1]
        simpa only [towerDistOut_frame_true, Finset.mem_insert, Finset.mem_singleton] using hceStay
      · rw [towerDistOut_reflect.2]
        simpa only [towerDistOut_frame_true, Finset.mem_insert, Finset.mem_singleton] using hceStay.symm
    · rintro rfl
      simpa only [towerDistOut_frame_true, Finset.mem_insert, Finset.mem_singleton] using h1
    · rintro rfl
      simpa only [towerDistOut_frame_true, Finset.mem_insert, Finset.mem_singleton] using h2
    · rintro rfl
      simpa only [towerDistOut_frame_true, Finset.mem_insert, Finset.mem_singleton] using h3
    · rintro rfl
      simpa only [towerDistOut_frame_true, Finset.mem_insert, Finset.mem_singleton] using hdistOut.1
    · rintro rfl
      simpa only [towerDistOut_frame_true, Finset.mem_insert, Finset.mem_singleton] using hdistOut.2
  let act (t : ℕ) : Fin alg.robots := ⟨t % alg.robots, Nat.mod_lt t hk⟩
  let pick (t : ℕ) (c : Fin alg.robots → ZMod 5) : Bool :=
    if h : ∃ o, towerDistOut_safe (Function.update c (act t) (dest .none alg c o (act t)))
    then Classical.choose h else true
  let pos : ℕ → Fin alg.robots → ZMod 5 := fun t =>
    Nat.rec (start alg.robots) (fun t c => Function.update c (act t)
      (dest .none alg c (pick t c) (act t))) t
  have hpos (t : ℕ) : pos (t + 1) =
      Function.update (pos t) (act t) (dest .none alg (pos t) (pick t (pos t)) (act t)) := rfl
  have hinv (t : ℕ) : towerDistOut_safe (pos t) := by
    induction t with
    | zero => exact hinit
    | succ t ih =>
      have he := towerDistOut_step alg hrules (pos t) (act t) ih
      rw [hpos]
      dsimp only [pick]
      rw [dite_eq_left he]
      exact Classical.choose_spec he
  have hng (t : ℕ) : ¬ Gathered (pos t) := by
    intro hg
    obtain ⟨i, j, hij⟩ := hinv t
    have he : pos t i + 2 = pos t i + 0 := by
      rw [← hij, add_zero]
      exact hg j i
    exact (by decide : (2 : ZMod 5) ≠ 0) (add_left_cancel he)
  refine ⟨⟨pos, rrSchedule alg.robots hk, fun t _ => pick t (pos t), rfl, ?_, ?_, ?_⟩,
    not_gathers_of_forall hng⟩
  · intro t i hi
    change i ∈ ({act t} : Set (Fin alg.robots)) at hi
    obtain rfl := Set.mem_singleton_iff.mp hi
    rw [hpos, hm, Function.update_self]
  · intro t i hi
    change i ∉ ({act t} : Set (Fin alg.robots)) at hi
    rw [hpos, Function.update_of_ne (fun h => hi (Set.mem_singleton_iff.mpr h))]
  · rw [hs, ho]
    refine ⟨⟨fun t => ⟨act t, rfl⟩, rrSchedule_fair _ _⟩, Equiv.refl _, ?_⟩
    intro t i hi
    have he : act t = i := Fin.ext hi
    change ({act t} : Set (Fin alg.robots)) = {i}
    rw [he]

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

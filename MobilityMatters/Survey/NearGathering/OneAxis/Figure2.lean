module

public import MobilityMatters.Survey.NearGathering.OneAxis.Program

/-!
# Near-gathering, ASYNC: Figure 2 of [Pagli2015Near] as printed fails

Hub task 6836.  Figure 2 (p. 10) stops a robot by the line "If ∀r1, r2 ∈ Z, dist(Pos[r1], Pos[r2]) ≤ ε0
Then Terminate".  With this test and a final `Terminate`, Theorem 4 (p. 22) is false in ASYNC, and so
is the proof of Corollary 5 (p. 23), which uses the same program.  Corollary 5 itself holds, with a
corrected stop test: `Rows/AsyncOneAxis.lean`.

| source | Lean name | status |
|---|---|---|
| the stop test of Figure 2, p. 10, as printed | `PairStop` | DEFINED |
| Figure 2 as printed, turned by 45 degrees (p. 23) | `printedProg` | DEFINED |
| Theorem 4, p. 22, for Figure 2 as printed | `printed_run` | REFUTED (a run in Lean) |
| Figure 2 as printed solves the variant's model | `printed_fails` | REFUTED |
| the start satisfies Assumption 1, p. 6 | `badStart_ok` | PROVED |

## The run

Four robots, `V = 1`, `D = 3/4`, `ε = 1/10`, `δ = 1`, all moves complete.  In the turned axes and in
units of 1/1000 they start at `r = (0, 0)`, `s = (98, 0)`, `q = (50, 80)`, `z = (86, -22)`.

1. `s` looks.  The distance of `q` and `z` is above 100, so `s` does not stop; its target is `(98, 40)`.
2. `z` looks and moves to `(86, -11)`.  Now all distances are at most 100.
3. `z`, `r` and `q` look, one after the other, and terminate.
4. `s` makes its old move to `(98, 40)`.  Its distance from `r` is now above 100, so `s` never stops:
   it halves its distance to the height 80 of `q` for ever.

The three terminated robots cannot help, and `s` never terminates.  The gap in the paper is in the use
of Lemma 6 (p. 22): a robot with a pending move can leave the set of diameter `ε0` that another robot
saw.  All frames of the run are equal, so it is also a run of robots that agree on both axes.
-/

@[expose] public section

namespace MobilityMatters.Survey.NearGathering.OneAxis

open MobilityMatters.Common
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.Compose
open MobilityMatters.Assemble.Plane.Assumptions
open MobilityMatters.Survey.NearGathering.AsyncOneAxisModel

noncomputable section

/-! ## The program as printed -/

/-- **The stop test of Figure 2 (p. 10) as printed**: all pairs of visible robots are within `ε`. -/
def PairStop (ε : ℝ) (Z : Finset (ℝ × ℝ)) : Prop :=
  ∀ a ∈ Z, ∀ b ∈ Z, (a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2 ≤ ε ^ 2

theorem pairStop_swap (ε : ℝ) (Z : Finset (ℝ × ℝ)) :
    PairStop ε (Z.image Prod.swap) ↔ PairStop ε Z := by
  simp only [PairStop, Finset.forall_mem_image, Prod.fst_swap, Prod.snd_swap]
  exact ⟨fun h a ha b hb => by linarith [h ha hb], fun h a ha b hb => by linarith [h a ha b hb]⟩

/-- **Figure 2 as printed**, turned by 45 degrees (Corollary 5, p. 23). -/
def printedProg (σ ε : ℝ) : PlaneUniformProgram (axesAt 1) :=
  prog (rho σ) (PairStop (eps0 σ ε))

/-! ## The four robots, in turned coordinates -/

/-- The start: `r`, `s`, `q`, `z`. -/
def T0 : Fin 4 → ℝ × ℝ := ![(0, 0), (98 / 1000, 0), (50 / 1000, 80 / 1000), (86 / 1000, -22 / 1000)]

/-- The team when `z` has made its move and `s` stands at height `y`. -/
def U (y : ℝ) : Fin 4 → ℝ × ℝ :=
  ![(0, 0), (98 / 1000, y), (50 / 1000, 80 / 1000), (86 / 1000, -11 / 1000)]

/-- A full move upwards by `v/2`: the lowest robot above and not to the right is `v` higher, and all
robots are less than `v` to the right. -/
theorem up_only {Z : Finset (ℝ × ℝ)} {v : ℝ} (hZ : (0 : ℝ × ℝ) ∈ Z) (hv0 : 0 < v) (hv : v ≤ 1 / 8)
    (h1 : ∃ u ∈ Z, u.1 ≤ 0 ∧ u.2 = v)
    (h2 : ∀ u ∈ Z, -(1 / 8) ≤ u.2 ∧ (0 < u.2 → u.1 ≤ 0 → v ≤ u.2) ∧ u.1 < v)
    {d : ℝ × ℝ} (hd : Goes (1 / 4) 1 Z d) : d = (0, v / 2) := by
  obtain ⟨u, hu, hu1, hu2⟩ := h1
  have hX : reach (1 / 4) Z < v := by
    obtain ⟨b, hb, h⟩ := reach_le_fst (ρ := 1 / 4) Z hZ
    exact h.trans_lt (h2 b hb).2.2
  have hY : reachY (1 / 4) Z = v := by
    refine le_antisymm ?_ (not_lt.1 fun hlt => ?_)
    · have := (reach_le_cap (ρ := 1 / 4) (Finset.mem_image_of_mem Prod.swap hu)).trans
        (cap_le_fst (by simpa [hu2] using hv0) (by simpa using hu1))
      rw [Prod.fst_swap, hu2] at this
      exact this
    · obtain ⟨b, hb', hcap⟩ := exists_cap_lt (ρ := 1 / 4) (Z := Z.image Prod.swap) (c := v)
        (Finset.mem_image.2 ⟨0, hZ, rfl⟩) (by linarith)
        ⟨_, Finset.mem_image_of_mem _ hu, by simp [hu2]⟩ hlt
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hb'
      obtain ⟨g1, g2, -⟩ := h2 b hb
      rcases of_cap_lt (by norm_num) le_rfl (by linarith) hcap with ⟨q1, q2, q3⟩ | ⟨-, q⟩
      · simp only [Prod.fst_swap, Prod.snd_swap] at q1 q2 q3
        linarith [g2 q1 q2]
      · simp only [Prod.fst_swap] at q
        linarith
  rcases hd with ⟨h, -⟩ | ⟨-, e, ⟨-, he1, he2⟩, rfl⟩
  · linarith
  · rw [hY] at he1 he2
    rcases he2 with h | h
    · rw [h]
    · linarith

theorem s_first {d : ℝ × ℝ} (hd : Goes (1 / 4) 1 (rel T0 1) d) : d = (0, 40 / 1000) := by
  have := up_only (v := 80 / 1000) (zero_mem_rel _ _) (by norm_num) (by norm_num)
    ⟨_, mem_rel.2 ⟨2, by norm_num [T0], rfl⟩, by norm_num [T0], by norm_num [T0]⟩ ?_ hd
  · rw [this]; norm_num
  · intro u hu
    obtain ⟨j, -, rfl⟩ := mem_rel.1 hu
    fin_cases j <;> norm_num [T0]

theorem s_first_goes : ¬ PairStop (1 / 10) (rel T0 1) := fun h => by
  have := h _ (mem_rel.2 ⟨2, by norm_num [T0], rfl⟩) _ (mem_rel.2 ⟨3, by norm_num [T0], rfl⟩)
  norm_num [T0] at this

theorem z_first {d : ℝ × ℝ} (hd : Goes (1 / 4) 1 (rel T0 3) d) : d = (0, 11 / 1000) := by
  have := up_only (v := 22 / 1000) (zero_mem_rel _ _) (by norm_num) (by norm_num)
    ⟨_, mem_rel.2 ⟨0, by norm_num [T0], rfl⟩, by norm_num [T0], by norm_num [T0]⟩ ?_ hd
  · rw [this]; norm_num
  · intro u hu
    obtain ⟨j, -, rfl⟩ := mem_rel.1 hu
    fin_cases j <;> norm_num [T0]

theorem z_first_goes : ¬ PairStop (1 / 10) (rel T0 3) := fun h => by
  have := h _ (mem_rel.2 ⟨2, by norm_num [T0], rfl⟩) _ (mem_rel.2 ⟨3, by norm_num [T0], rfl⟩)
  norm_num [T0] at this

/-- After the move of `z` every robot that looks terminates. -/
theorem all_stop (i : Fin 4) : PairStop (1 / 10) (rel (U 0) i) := by
  intro a ha b hb
  obtain ⟨j, -, rfl⟩ := mem_rel.1 ha
  obtain ⟨l, -, rfl⟩ := mem_rel.1 hb
  simp only [Prod.fst_sub, Prod.snd_sub, sub_sub_sub_cancel_right]
  fin_cases j <;> fin_cases l <;> norm_num [U]

theorem s_later {y : ℝ} (h1 : 40 / 1000 ≤ y) (h2 : y < 80 / 1000) {d : ℝ × ℝ}
    (hd : Goes (1 / 4) 1 (rel (U y) 1) d) : d = (0, (80 / 1000 - y) / 2) := by
  refine up_only (zero_mem_rel _ _) (by linarith) (by linarith)
    ⟨_, mem_rel.2 ⟨2, ?_, rfl⟩, by norm_num [U], by simp [U]⟩ ?_ hd
  · simp [U]; nlinarith
  · intro u hu
    obtain ⟨j, -, rfl⟩ := mem_rel.1 hu
    fin_cases j <;> simp [U] <;> (try constructor) <;> (try constructor) <;>
      (try intros) <;> linarith

theorem s_later_goes {y : ℝ} (h1 : 40 / 1000 ≤ y) (h2 : y < 80 / 1000) :
    ¬ PairStop (1 / 10) (rel (U y) 1) := fun h => by
  have := h _ (mem_rel.2 ⟨0, by simp [U]; nlinarith, rfl⟩) _
    (mem_rel.2 ⟨1, by simp, rfl⟩)
  simp [U] at this
  nlinarith

/-! ## The run -/

/-- The start in the plane. -/
def badStart : PlaneInstance 4 := ⟨fun i => untilt (T0 i), 0⟩

/-- `s` looks; `z` moves once, looks and terminates; `r` and `q` look and terminate; only then does
`s` move, and it cycles for ever. -/
def badEv : ℕ → Ev 4 P
  | 0 => .look 1
  | 1 => .look 3
  | 2 => .compute 3
  | 3 => .arrive 3
  | 4 => .look 3
  | 5 => .compute 3
  | 6 => .look 0
  | 7 => .compute 0
  | 8 => .look 2
  | 9 => .compute 2
  | 10 => .compute 1
  | 11 => .arrive 1
  | t + 12 => if t % 3 = 0 then .look 1 else if t % 3 = 1 then .compute 1 else .arrive 1

/-- The algorithm of the run: Figure 2 as printed, `σ = 1/4`, `ε = 1/10`, all moves full. -/
abbrev badAlg : PlaneAlgo (axesAt 1) 4 := algAt (prog (1 / 4) (PairStop (1 / 10))) 1 badStart

def badRun : PlaneEventRun (axesAt 1) badAlg where
  c₀ := PlaneInstance.initialConf (axesAt 1) badAlg rfl badStart
  ev := badEv
  adv := fun _ => (⟨fun _ => compassFrame, fun _ => 1⟩ : PlaneAdv 4)

/-- One Look of the run at the team `T`. -/
theorem bad_look {t : ℕ} {T : Fin 4 → ℝ × ℝ} (h : ∀ j, tilt (badRun.posAt t j) = T j) (i : Fin 4) :
    (Ends badAlg (badRun.adv t) (badRun.state t).seen i ↔ PairStop (1 / 10) (rel T i)) ∧
    (¬ PairStop (1 / 10) (rel T i) → Goes (1 / 4) 1 (rel T i)
      (tilt (goal badAlg (badRun.adv t) (badRun.state t).seen i) - T i)) := by
  obtain ⟨h1, -, h2⟩ := look_step (w := badStart) (δ := 1) (ρ := 1 / 4) (by norm_num) le_rfl
    (pairStop_swap (1 / 10)) (badRun.adv t) (badRun.state t).seen i rfl
    (by change (compassFrame).R 0 1 = 0; simp [compassFrame])
    (by change (compassFrame).R 1 1 = 1; simp [compassFrame])
  have e : (fun j => tilt ((badRun.state t).seen j).1) = T := funext h
  rw [e] at h1 h2
  refine ⟨h1, fun hn => ?_⟩
  have := h2 hn
  rw [show tilt ((badRun.state t).seen i).1 = T i from h i] at this
  exact this

theorem goal_eq {q : P} {a d : ℝ × ℝ} (h : tilt q - a = d) : tilt q = a + d := by
  rw [← h]; abel

/-- The heights of `s` in its later cycles. -/
def height : ℕ → ℝ
  | 0 => 40 / 1000
  | m + 1 => (height m + 80 / 1000) / 2

theorem height_mem (m : ℕ) : 40 / 1000 ≤ height m ∧ height m < 80 / 1000 := by
  induction m with
  | zero => norm_num [height]
  | succ m ih => simp only [height]; constructor <;> linarith [ih.1, ih.2]

/-- The first twelve events. -/
theorem bad_prefix :
    badRun.HaltsAt 5 3 ∧ badRun.HaltsAt 7 0 ∧ badRun.HaltsAt 9 2 ∧ ¬ badRun.HaltsAt 2 3 ∧
      ¬ badRun.HaltsAt 10 1 ∧ (badRun.state 12).phase 1 = .idle ∧
      ∀ j, tilt (badRun.posAt 12 j) = U (height 0) j := by
  have x0 : ∀ j, tilt (badRun.posAt 0 j) = T0 j := fun j => tilt_untilt (T0 j)
  obtain ⟨p1, y1⟩ := ev_look badRun (t := 0) (i := 1) rfl rfl
  have x1 : ∀ j, tilt (badRun.posAt 1 j) = T0 j := fun j => by rw [y1]; exact x0 j
  obtain ⟨p2, y2⟩ := ev_look badRun (t := 1) (i := 3) rfl (by rw [p1]; rfl)
  have a3 : (badRun.state 2).phase 3 = .looked (badRun.adv 1) (badRun.state 1).seen := by
    rw [p2, Function.update_self]
  obtain ⟨p3, y3⟩ := ev_compute badRun (t := 2) (i := 3) rfl a3
  obtain ⟨p4, y4⟩ := ev_arrive badRun (t := 3) (i := 3)
    (y := goal badAlg (badRun.adv 1) (badRun.state 1).seen 3) rfl (by rw [p3, Function.update_self])
  have gz : tilt (goal badAlg (badRun.adv 1) (badRun.state 1).seen 3) = U 0 3 := by
    rw [goal_eq (z_first ((bad_look x1 3).2 z_first_goes))]
    ext <;> norm_num [T0, U]
  have x4 : ∀ j, tilt (badRun.posAt 4 j) = U 0 j := by
    intro j
    rw [y4]
    by_cases hj : j = 3
    · subst hj; exact (congrArg tilt (Function.update_self 3 _ (badRun.posAt 3))).trans gz
    · rw [Function.update_of_ne hj, y3, y2, x1]
      fin_cases j <;> first | rfl | exact absurd rfl hj
  obtain ⟨p5, y5⟩ := ev_look badRun (t := 4) (i := 3) rfl (by rw [p4, Function.update_self])
  have a5 : (badRun.state 5).phase 3 = .looked (badRun.adv 4) (badRun.state 4).seen := by
    rw [p5, Function.update_self]
  obtain ⟨p6, y6⟩ := ev_compute badRun (t := 5) (i := 3) rfl a5
  have x6 : ∀ j, tilt (badRun.posAt 6 j) = U 0 j := fun j => by rw [y6, y5]; exact x4 j
  have s6 : ∀ j, j ≠ 3 → (badRun.state 6).phase j = (badRun.state 1).phase j := by
    intro j hj
    rw [p6, Function.update_of_ne hj, p5, Function.update_of_ne hj, p4, Function.update_of_ne hj,
      p3, Function.update_of_ne hj, p2, Function.update_of_ne hj]
  obtain ⟨p7, y7⟩ := ev_look badRun (t := 6) (i := 0) rfl (by rw [s6 0 (by decide), p1]; rfl)
  have a7 : (badRun.state 7).phase 0 = .looked (badRun.adv 6) (badRun.state 6).seen := by
    rw [p7, Function.update_self]
  obtain ⟨p8, y8⟩ := ev_compute badRun (t := 7) (i := 0) rfl a7
  have x8 : ∀ j, tilt (badRun.posAt 8 j) = U 0 j := fun j => by rw [y8, y7]; exact x6 j
  have s8 : ∀ j, j ≠ 0 → (badRun.state 8).phase j = (badRun.state 6).phase j := by
    intro j hj
    rw [p8, Function.update_of_ne hj, p7, Function.update_of_ne hj]
  obtain ⟨p9, y9⟩ := ev_look badRun (t := 8) (i := 2) rfl
    (by rw [s8 2 (by decide), s6 2 (by decide), p1]; rfl)
  have a9 : (badRun.state 9).phase 2 = .looked (badRun.adv 8) (badRun.state 8).seen := by
    rw [p9, Function.update_self]
  obtain ⟨p10, y10⟩ := ev_compute badRun (t := 9) (i := 2) rfl a9
  have a10 : (badRun.state 10).phase 1 = .looked (badRun.adv 0) (badRun.state 0).seen := by
    rw [p10, Function.update_of_ne (by decide), p9, Function.update_of_ne (by decide),
      s8 1 (by decide), s6 1 (by decide), p1, Function.update_self]
  obtain ⟨p11, y11⟩ := ev_compute badRun (t := 10) (i := 1) rfl a10
  obtain ⟨p12, y12⟩ := ev_arrive badRun (t := 11) (i := 1)
    (y := goal badAlg (badRun.adv 0) (badRun.state 0).seen 1) rfl (by rw [p11, Function.update_self])
  have gs : tilt (goal badAlg (badRun.adv 0) (badRun.state 0).seen 1) = U (height 0) 1 := by
    rw [goal_eq (s_first ((bad_look x0 1).2 s_first_goes))]
    ext <;> norm_num [T0, U, height]
  refine ⟨⟨rfl, rfl, _, _, a5, (bad_look x4 3).1.2 (all_stop 3)⟩,
    ⟨rfl, rfl, _, _, a7, (bad_look x6 0).1.2 (all_stop 0)⟩,
    ⟨rfl, rfl, _, _, a9, (bad_look x8 2).1.2 (all_stop 2)⟩, ?_, ?_,
    by rw [p12, Function.update_self], fun j => ?_⟩
  · rintro ⟨-, -, a, cf, hph, hh⟩
    rw [a3] at hph
    cases hph
    exact z_first_goes ((bad_look x1 3).1.1 hh)
  · rintro ⟨-, -, a, cf, hph, hh⟩
    rw [a10] at hph
    cases hph
    exact s_first_goes ((bad_look x0 1).1.1 hh)
  · rw [y12]
    by_cases hj : j = 1
    · subst hj; exact (congrArg tilt (Function.update_self 1 _ (badRun.posAt 11))).trans gs
    · rw [Function.update_of_ne hj, y11, y10, y9, x8]
      fin_cases j <;> first | rfl | exact absurd rfl hj

theorem bad_ev_look (m : ℕ) : badRun.ev (3 * m + 12) = .look 1 := by
  have h : badEv (3 * m + 12) = .look 1 := by simp [badEv]
  exact h

theorem bad_ev_compute (m : ℕ) : badRun.ev (3 * m + 1 + 12) = .compute 1 := by
  have h1 : (3 * m + 1) % 3 = 1 := by omega
  have h : badEv (3 * m + 1 + 12) = .compute 1 := by simp [badEv, h1]
  exact h

theorem bad_ev_arrive (m : ℕ) : badRun.ev (3 * m + 2 + 12) = .arrive 1 := by
  have h1 : (3 * m + 2) % 3 = 2 := by omega
  have h : badEv (3 * m + 2 + 12) = .arrive 1 := by simp [badEv, h1]
  exact h

/-- One later cycle of `s`: it halves its distance to the height of `q` and does not terminate. -/
theorem bad_cycle (m : ℕ) (hp : (badRun.state (3 * m + 12)).phase 1 = .idle)
    (hx : ∀ j, tilt (badRun.posAt (3 * m + 12) j) = U (height m) j) :
    ¬ badRun.HaltsAt (3 * m + 1 + 12) 1 ∧ badRun.Completes (3 * m + 2 + 12) 1 ∧
      (badRun.state (3 * (m + 1) + 12)).phase 1 = .idle ∧
      ∀ j, tilt (badRun.posAt (3 * (m + 1) + 12) j) = U (height (m + 1)) j := by
  obtain ⟨h1, h2⟩ := height_mem m
  obtain ⟨p1, y1⟩ := ev_look badRun (bad_ev_look m) hp
  have a1 : (badRun.state (3 * m + 1 + 12)).phase 1 =
      .looked (badRun.adv (3 * m + 12)) (badRun.state (3 * m + 12)).seen := by
    rw [show 3 * m + 1 + 12 = 3 * m + 12 + 1 by omega, p1, Function.update_self]
  obtain ⟨p2, y2⟩ := ev_compute badRun (bad_ev_compute m) a1
  have a2 : (badRun.state (3 * m + 2 + 12)).phase 1 = .moving
      (goal badAlg (badRun.adv (3 * m + 12)) (badRun.state (3 * m + 12)).seen 1) := by
    rw [show 3 * m + 2 + 12 = 3 * m + 1 + 12 + 1 by omega, p2, Function.update_self]
  obtain ⟨p3, y3⟩ := ev_arrive badRun (bad_ev_arrive m) a2
  have gs : tilt (goal badAlg (badRun.adv (3 * m + 12)) (badRun.state (3 * m + 12)).seen 1) =
      U (height (m + 1)) 1 := by
    rw [goal_eq (s_later h1 h2 ((bad_look hx 1).2 (s_later_goes h1 h2)))]
    ext
    · simp [U]
    · simp only [U, height, Prod.snd_add, Matrix.cons_val_one, Matrix.cons_val_zero]; ring
  refine ⟨?_, ⟨bad_ev_arrive m, _, a2⟩, ?_, fun j => ?_⟩
  · rintro ⟨-, -, a, cf, hph, hh⟩
    rw [a1] at hph
    cases hph
    exact s_later_goes h1 h2 ((bad_look hx 1).1.1 hh)
  · rw [show 3 * (m + 1) + 12 = 3 * m + 2 + 12 + 1 by omega, p3, Function.update_self]
  · rw [show 3 * (m + 1) + 12 = 3 * m + 2 + 12 + 1 by omega, y3]
    by_cases hj : j = 1
    · subst hj
      exact (congrArg tilt (Function.update_self 1 _ (badRun.posAt (3 * m + 2 + 12)))).trans gs
    · rw [Function.update_of_ne hj, show 3 * m + 2 + 12 = 3 * m + 1 + 12 + 1 by omega, y2,
        show 3 * m + 1 + 12 = 3 * m + 12 + 1 by omega, y1, hx]
      fin_cases j <;> first | rfl | exact absurd rfl hj

theorem bad_state (m : ℕ) : (badRun.state (3 * m + 12)).phase 1 = .idle ∧
    ∀ j, tilt (badRun.posAt (3 * m + 12) j) = U (height m) j := by
  induction m with
  | zero => exact bad_prefix.2.2.2.2.2
  | succ m ih => exact (bad_cycle m ih.1 ih.2).2.2

/-- The events of the run from time `12` on. -/
theorem bad_ev_late (t : ℕ) (ht : 12 ≤ t) : ∃ m, (t = 3 * m + 12 ∧ badRun.ev t = .look 1) ∨
    (t = 3 * m + 1 + 12 ∧ badRun.ev t = .compute 1) ∨
      (t = 3 * m + 2 + 12 ∧ badRun.ev t = .arrive 1) := by
  refine ⟨(t - 12) / 3, ?_⟩
  have h : t = 3 * ((t - 12) / 3) + 12 ∨ t = 3 * ((t - 12) / 3) + 1 + 12 ∨
      t = 3 * ((t - 12) / 3) + 2 + 12 := by omega
  rcases h with h | h | h
  · exact Or.inl ⟨h, by rw [h]; exact bad_ev_look _⟩
  · exact Or.inr (Or.inl ⟨h, by rw [h]; exact bad_ev_compute _⟩)
  · exact Or.inr (Or.inr ⟨h, by rw [h]; exact bad_ev_arrive _⟩)

/-- `s` never terminates. -/
theorem s_never : ¬ badRun.Halts 1 := by
  rintro ⟨t, ht⟩
  rcases lt_or_ge t 12 with h | h
  · have hev := ht.2.1
    interval_cases t <;> first | (cases hev; done) | exact bad_prefix.2.2.2.2.1 ht
  · obtain ⟨m, ⟨-, h2⟩ | ⟨h1, -⟩ | ⟨-, h2⟩⟩ := bad_ev_late t h
    · have h3 := ht.2.1
      rw [h2] at h3; cases h3
    · subst h1
      exact (bad_cycle m (bad_state m).1 (bad_state m).2).1 ht
    · have h3 := ht.2.1
      rw [h2] at h3; cases h3

/-- The run is an admitted run of the model. -/
theorem bad_admitted : AdmittedRun (1 / 4) 1 (prog (1 / 4) (PairStop (1 / 10))) badStart badRun
    ⟨∅, fun _ => 0, fun _ hi => absurd hi (Set.notMem_empty _)⟩ := by
  refine ⟨rfl, ?_, AtMostFaulty.empty _, fun i _ hn T => ?_, fun i t ht t' htt' => ?_⟩
  · apply PlaneUnit.withUnit_intro
    · apply Model.FramePersistence.guard_intro
      · intro t i
        change compassFrame.similarity ∈ Common.Plane.oneAxisFrames
        exact mem_oneAxisFrames_similarity.2 ⟨by simp [compassFrame], by simp [compassFrame]⟩
      · intro t i; rfl
    · apply PlaneUnit.holds_of_one
      intro t i; rfl
  · have hi : i = 1 := by
      fin_cases i
      · exact absurd ⟨7, bad_prefix.2.1⟩ hn
      · rfl
      · exact absurd ⟨9, bad_prefix.2.2.1⟩ hn
      · exact absurd ⟨5, bad_prefix.1⟩ hn
    subst hi
    exact ⟨3 * T + 2 + 12, by omega, (bad_cycle T (bad_state T).1 (bad_state T).2).2.1⟩
  · intro hrob
    by_cases hi : i = 1
    · subst hi; exact s_never ⟨t, ht⟩
    have hev := ht.2.1
    have late : ∀ u, 12 ≤ u → (badRun.ev u).robot ≠ some i := by
      intro u hu h
      obtain ⟨m, ⟨-, h2⟩ | ⟨-, h2⟩ | ⟨-, h2⟩⟩ := bad_ev_late u hu <;>
        (rw [h2] at h; exact hi (Option.some.inj h).symm)
    have ht' : t' < 12 := not_le.1 fun h => late t' h hrob
    have ht2 : t = 2 → i = 3 → False := by
      rintro rfl rfl; exact bad_prefix.2.2.2.1 ht
    have hc : (badRun.ev t).robot = some i := by rw [hev]; rfl
    interval_cases t' <;> interval_cases t <;>
      first
        | (cases hev; done)
        | (have h3 := (Option.some.inj hrob).trans (Option.some.inj hc).symm
           exact absurd h3 (by decide))
        | exact hi (Option.some.inj hc).symm
        | exact ht2 rfl (Option.some.inj hc).symm

/-! ## The refutation -/

theorem printed_eq : printedProg (1 / 4) (1 / 10) = prog (1 / 4) (PairStop (1 / 10)) := by
  have h1 : rho (1 / 4) = 1 / 4 := min_self _
  have h2 : eps0 (1 / 4) (1 / 10) = 1 / 10 := by
    unfold eps0; rw [h1]; exact min_eq_left (by norm_num)
  rw [printedProg, h1, h2]

/-- The start satisfies Assumption 1 (p. 6) with `D = 3/4`. -/
theorem badStart_ok : Function.Injective badStart.start ∧
    (VisibilityGraph (1 - 1 / 4) badStart.start).Connected := by
  have hd : ∀ i j, dist (badStart.start i) (badStart.start j) ^ 2 =
      (T0 i - T0 j).1 ^ 2 + (T0 i - T0 j).2 ^ 2 := fun i j => by
    rw [← tilt_sq]; simp only [badStart, tilt_untilt]
  constructor
  · intro i j hij
    have h : T0 i = T0 j := by
      have := congrArg tilt hij
      simpa only [badStart, tilt_untilt] using this
    fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [T0] at h)
  · have hadj : ∀ i j, i ≠ j → (VisibilityGraph (1 - 1 / 4) badStart.start).Adj i j := by
      intro i j hij
      refine (visibilityGraph_adj _ i j).2 ⟨hij, ?_⟩
      refine (sq_le_sq₀ dist_nonneg (by norm_num)).1 ?_
      rw [hd]
      fin_cases i <;> fin_cases j <;> norm_num [T0]
    exact { preconnected := fun i j => by
              by_cases h : i = j
              · subst h; exact SimpleGraph.Reachable.refl i
              · exact (hadj i j h).reachable
            nonempty := ⟨0⟩ }

/-- The instance of the counterexample, in the variant's model. -/
def badWorld : (model (1 / 4)).World :=
  ⟨⟨1, one_pos⟩, ⟨⟨4, badStart⟩, ⟨by change 2 ≤ 4; norm_num, trivial, by norm_num, badStart_ok⟩⟩⟩

/-- **Theorem 4 of [Pagli2015Near] (p. 22) is false for Figure 2 (p. 10) as printed**, with a final
`Terminate`: an admitted ASYNC run from a start under Assumption 1 in which three robots terminate and
the fourth moves for ever. -/
theorem printed_run : ∃ r d, AdmittedRun (1 / 4) 1 (printedProg (1 / 4) (1 / 10)) badStart r d ∧
    r.Halts 0 ∧ r.Halts 2 ∧ r.Halts 3 ∧ ¬ r.Halts 1 ∧ ∀ T, ∃ t ≥ T, r.posAt t ≠ r.posAt T := by
  rw [printed_eq]
  refine ⟨badRun, _, bad_admitted, ⟨7, bad_prefix.2.1⟩, ⟨9, bad_prefix.2.2.1⟩, ⟨5, bad_prefix.1⟩,
    s_never, fun T => ?_⟩
  by_contra hcon
  push Not at hcon
  have h1 := (bad_state T).2 1
  have h2 := (bad_state (T + 1)).2 1
  rw [hcon _ (by omega)] at h1 h2
  have h3 := congrArg Prod.snd (h1.symm.trans h2)
  simp only [U, height, Matrix.cons_val_one, Matrix.cons_val_zero] at h3
  linarith [(height_mem T).2]

/-- Figure 2 as printed does not solve the variant's model. -/
theorem printed_fails : ¬ model_async_one_axis.Solves (printedProg (1 / 4) (1 / 10)) badWorld := by
  intro h
  obtain ⟨r, d, hr, -, -, -, -, hm⟩ := printed_run
  obtain ⟨-, T, -, hT⟩ := (solves_iff (1 / 4) (printedProg (1 / 4) (1 / 10)) badWorld).1 h r d hr
  obtain ⟨t, ht, hne⟩ := hm T
  exact hne (hT t ht)

end

end MobilityMatters.Survey.NearGathering.OneAxis

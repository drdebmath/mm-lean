module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Bridge
public import MobilityMatters.Survey.MutualVisibility.Shared.P1FlipInj
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.EntrantsS2SeesAbove
public import MobilityMatters.Survey.MutualVisibility.Shared.DupIvCases

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): pivots ready, case S2, i's vertical move (cVmove)

Piece of hub task #3404 (`ready_s2`, S2 of #3395, plan of #924).
[Bhagat2024Fat] §3.2 case S2, §3.3 vertical move (pp. 87-88).  **To prove** `vertical_i`: if the start
has exactly one robot `i` on the topmost line, then within any 2 epochs from time `0` there is a time
at which `i` shows `vertical move` (`cVmove`), holds no snapshot (`idle`, it has arrived), lies more
than 8 above every other robot's start line, and every other robot is still `off` at its start
point.  (Route: `i` sees no robot above and no line-mate, every colour `off`, so branch 1 of
`selectRule` moves it up by `8 ⌈nearD⌉ ≥ 8` (`vDest`, no touching line-mate); no other robot changes
colour or point: each sees a robot strictly above (a top-to-top boundary segment), none `cand`/`mid`
on its line and no `pivot`.)

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] §3.2-3.3, case S2 | `vertical_i` | PROVED (hub task #3431; no open stub) |

Status (hub task #3431): `vertical_i` PROVED here, resting on
no open stub (it no longer imports `EntrantsS2OffAbove`, #3442): an `off` robot `l ≠ i` sees a
robot above it by `sv_sees_above`, from the proved plane geometry `SeesAbove.sees_above` and the
separation `sv_sep` of the configuration before `i` arrives (`PosI`: `i` stays on its start
column, not below its start line).  Route: an invariant
up to the first arrival of `i` (`GoodL`, `GoodI`): every other robot is `off` at its start point,
holding at most a snapshot in which it sees a robot above it and only `off`/`vertical move`
colours (so `selectRule` keeps it: `stay_rule`), or moving to its own point; `i` is `off` at its
start with a snapshot in which every other robot is lower and `off` (branch 1 of `selectRule`:
`vert_rule`), or `vertical move` moving to a target more than 8 above every other start line.
One epoch suffices: `i` completes a cycle in it (no robot crashes, none halts).
Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS2Vert

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-! Helpers (hub task #3431). -/

theorem sv_upd {n : ℕ} {sys : Common.System (Fin n)} {S : Type*}
    (s : Assemble.PlaneEvents.EState sys S) (i j : Fin n) (v : (sys.Pos × sys.Light) × S) :
    Function.update s.conf i v j = if j = i then v else s.conf j :=
  Function.update_apply _ _ _ _

/-- How one event changes one robot (the shared `Shared.dup_iv_cases`). -/
theorem sv_cases {n : ℕ} {sys : Common.System (Fin n)} {S : Type*}
    {alg : Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (s : Assemble.PlaneEvents.EState sys S) (adv : sys.Adv)
    (e : Assemble.PlaneEvents.Ev n sys.Pos) (j : Fin n) :
    (((s.run alg paths adv e).conf j).1 = (s.conf j).1 ∧
        (s.run alg paths adv e).phase j = s.phase j) ∨
    (s.phase j = .idle ∧ ((s.run alg paths adv e).conf j).1 = (s.conf j).1 ∧
        (s.run alg paths adv e).phase j = .looked adv s.seen) ∨
    (e = .compute j ∧ ∃ a cf, s.phase j = .looked a cf ∧
        ((s.run alg paths adv e).conf j).1.1 = (s.conf j).1.1) ∨
    (∃ y q, s.phase j = .moving y ∧ paths.on (s.conf j).1.1 y q ∧
        ((s.run alg paths adv e).conf j).1 = (q, (s.conf j).1.2) ∧
        (s.run alg paths adv e).phase j = s.phase j) ∨
    (e = .arrive j ∧ ∃ y, s.phase j = .moving y ∧
        ((s.run alg paths adv e).conf j).1 = (y, (s.conf j).1.2) ∧
        (s.run alg paths adv e).phase j = .idle) :=
  MobilityMatters.Survey.MutualVisibility.Shared.dup_iv_cases s adv e j

theorem sv_flip_inj {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {x y : P} (h : flipX σ x = flipX σ y) :
    x = y :=
  MobilityMatters.Survey.MutualVisibility.Shared.P1FlipInj.p1_flip_inj hσ h

theorem sv_mem_oth {p : P} {O : Finset (P × Col)} {x : P × Col} :
    x ∈ oth p O ↔ x ∈ O ∧ x.1 ≠ p := by
  simp [oth]

theorem sv_notTwo {O : Finset (P × Col)} (hc : ∀ x ∈ O, x.2 = cOff ∨ x.2 = cVmove) :
    ¬ TwoPiv O := by
  rintro ⟨h2, -⟩
  have h : pivs O = ∅ := by
    apply Finset.filter_eq_empty_iff.2
    intro x hx
    rcases hc x hx with h | h <;> rw [h] <;> decide
  rw [h] at h2
  simp at h2

/-- An `off` robot that sees a robot above it and only `off` / `vertical move` colours stays. -/
theorem sv_bRule_stay (q : P) (O : Finset (P × Col)) (hab : (aboveS q O).Nonempty)
    (hc : ∀ x ∈ O, x.2 = cOff ∨ x.2 = cVmove) : bRule q cOff O = (cOff, q) := by
  have hmem : ∀ x, x ∈ aboveS q O → x ∈ O := fun x hx => by
    simp only [aboveS, Finset.mem_filter, sv_mem_oth] at hx; exact hx.1.1
  unfold bRule offRule selectRule
  rw [if_pos (Or.inl rfl), if_neg (fun h => sv_notTwo hc h.1), if_neg (fun h => h rfl),
    if_neg (fun h => (Finset.nonempty_iff_ne_empty.1 hab) h.1)]
  rw [if_neg, if_neg]
  · rintro ⟨-, h2, -⟩
    obtain ⟨x, hx⟩ := hab
    have h3 := h2 x hx
    rcases hc x (hmem x hx) with h | h <;> rw [h] at h3 <;> exact absurd h3 (by decide)
  · rintro ⟨-, -, x, hx, h3⟩
    simp only [lineS, Finset.mem_filter, sv_mem_oth] at hx
    rcases hc x hx.1.1 with h | h <;> rw [h] at h3 <;> exact absurd h3 (by decide)

/-- The global rule keeps such a robot `off` at its point. -/
theorem sv_stay_rule {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col))
    (hab : (aboveS p O).Nonempty) (hc : ∀ x ∈ O, x.2 = cOff ∨ x.2 = cVmove) :
    gRule σ p cOff O = (cOff, p) := by
  have hab' : (aboveS (flipX σ p) (O.image (fun x => (flipX σ x.1, x.2)))).Nonempty := by
    obtain ⟨x, hx⟩ := hab
    simp only [aboveS, Finset.mem_filter, sv_mem_oth] at hx
    refine ⟨(flipX σ x.1, x.2), ?_⟩
    simp only [aboveS, Finset.mem_filter, sv_mem_oth]
    exact ⟨⟨Finset.mem_image.2 ⟨x, hx.1.1, rfl⟩, fun h => hx.1.2 (sv_flip_inj hσ h)⟩, hx.2⟩
  have hc' : ∀ x ∈ O.image (fun x => (flipX σ x.1, x.2)), x.2 = cOff ∨ x.2 = cVmove := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact hc y hy
  simp only [gRule, sv_bRule_stay _ _ hab' hc', Bridge.fb_flip_flip hσ]

/-- An `off` robot that sees only `off` robots, all lower, moves up by at least `8`. -/
theorem sv_bRule_vert (q : P) (O : Finset (P × Col)) (hc : ∀ x ∈ O, x.2 = cOff)
    (hlow : ∀ x ∈ O, x.1 ≠ q → x.1 1 < q 1) :
    (bRule q cOff O).1 = cVmove ∧ q 1 + 8 ≤ (bRule q cOff O).2 1 := by
  have habove : aboveS q O = ∅ := by
    apply Finset.filter_eq_empty_iff.2
    intro x hx
    rw [sv_mem_oth] at hx
    exact not_lt.2 (hlow x hx.1 hx.2).le
  have hline : lineS q O = ∅ := by
    apply Finset.filter_eq_empty_iff.2
    intro x hx
    rw [sv_mem_oth] at hx
    exact (hlow x hx.1 hx.2).ne
  have hb : bRule q cOff O = (cVmove, vDest q O) := by
    unfold bRule offRule selectRule
    rw [if_pos (Or.inl rfl), if_neg (fun h => sv_notTwo (fun x hx => Or.inl (hc x hx)) h.1),
      if_neg (fun h => h rfl), if_pos ⟨habove, fun x hx => Or.inl (hc x hx)⟩, if_pos hline]
  rw [hb]
  refine ⟨rfl, ?_⟩
  have hpos : 0 < nearD q O := by
    unfold nearD
    split_ifs with h
    · exact (Finset.lt_inf'_iff h).2 (fun x hx => dist_pos.2 (sv_mem_oth.1 hx).2)
    · norm_num
  have h1 : (1 : ℝ) ≤ (⌈nearD q O⌉₊ : ℝ) := by exact_mod_cast Nat.ceil_pos.2 hpos
  unfold vDest
  rw [if_neg (by rw [hline]; simp)]
  show q 1 + 8 ≤ q 1 + 8 * (⌈nearD q O⌉₊ : ℝ)
  linarith

/-- The global rule: branch 1 of `selectRule`, a vertical move of at least `8`. -/
theorem sv_vert_rule {σ : ℝ} (_hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col))
    (hc : ∀ x ∈ O, x.2 = cOff) (hlow : ∀ x ∈ O, x.1 ≠ p → x.1 1 < p 1) :
    (gRule σ p cOff O).1 = cVmove ∧ p 1 + 8 ≤ (gRule σ p cOff O).2 1 := by
  have hc' : ∀ x ∈ O.image (fun x => (flipX σ x.1, x.2)), x.2 = cOff := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact hc y hy
  have hlow' : ∀ x ∈ O.image (fun x => (flipX σ x.1, x.2)), x.1 ≠ flipX σ p →
      x.1 1 < (flipX σ p) 1 := by
    intro x hx hne
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact hlow y hy (fun h => hne (by rw [h]))
  exact sv_bRule_vert _ _ hc' hlow'

/-- The target of the vertical move is on the mover's own column (`vDest`, no line-mate). -/
theorem sv_bRule_vert_x (q : P) (O : Finset (P × Col)) (hc : ∀ x ∈ O, x.2 = cOff)
    (hlow : ∀ x ∈ O, x.1 ≠ q → x.1 1 < q 1) :
    (bRule q cOff O).2 0 = q 0 := by
  have habove : aboveS q O = ∅ := by
    apply Finset.filter_eq_empty_iff.2
    intro x hx
    rw [sv_mem_oth] at hx
    exact not_lt.2 (hlow x hx.1 hx.2).le
  have hline : lineS q O = ∅ := by
    apply Finset.filter_eq_empty_iff.2
    intro x hx
    rw [sv_mem_oth] at hx
    exact (hlow x hx.1 hx.2).ne
  have hb : bRule q cOff O = (cVmove, vDest q O) := by
    unfold bRule offRule selectRule
    rw [if_pos (Or.inl rfl), if_neg (fun h => sv_notTwo (fun x hx => Or.inl (hc x hx)) h.1),
      if_neg (fun h => h rfl), if_pos ⟨habove, fun x hx => Or.inl (hc x hx)⟩, if_pos hline]
  rw [hb]
  unfold vDest
  rw [if_neg (by rw [hline]; simp)]
  rfl

/-- The global rule, branch 1: the target keeps the mover's `x` coordinate. -/
theorem sv_vert_x {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (p : P) (O : Finset (P × Col))
    (hc : ∀ x ∈ O, x.2 = cOff) (hlow : ∀ x ∈ O, x.1 ≠ p → x.1 1 < p 1) :
    (gRule σ p cOff O).2 0 = p 0 := by
  have hc' : ∀ x ∈ O.image (fun x => (flipX σ x.1, x.2)), x.2 = cOff := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact hc y hy
  have hlow' : ∀ x ∈ O.image (fun x => (flipX σ x.1, x.2)), x.1 ≠ flipX σ p →
      x.1 1 < (flipX σ p) 1 := by
    intro x hx hne
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
    exact hlow y hy (fun h => hne (by rw [h]))
  have h := sv_bRule_vert_x _ _ hc' hlow'
  show σ * (bRule (flipX σ p) cOff (O.image (fun x => (flipX σ x.1, x.2)))).2 0 = p 0
  rw [h]
  show σ * (σ * p 0) = p 0
  rcases hσ with rfl | rfl <;> ring

/-- The snapshot of an `off` robot `l ≠ i` before `i` arrives. -/
def SnapL {k : ℕ} (l : Fin k) (cf : Fin k → P × Col) : Prop :=
  (cf l).2 = cOff ∧ (aboveS (cf l).1 (gviewF cf l)).Nonempty ∧
    ∀ j, (cf j).2 = cOff ∨ (cf j).2 = cVmove

/-- The snapshot of `i` at its first *Look*. -/
def SnapI {k : ℕ} (i : Fin k) (cf : Fin k → P × Col) : Prop :=
  ∀ j, (cf j).2 = cOff ∧ (j ≠ i → (cf j).1 1 < (cf i).1 1)

/-- The other robots before `i` arrives. -/
def GoodL {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (i : Fin k)
    (t : ℕ) : Prop :=
  ∀ l, l ≠ i → colAt r t l = cOff ∧ r.posAt t l = inst.start l ∧
    ((r.state t).phase l = .idle ∨ (∃ a cf, (r.state t).phase l = .looked a cf ∧ SnapL l cf) ∨
      (r.state t).phase l = .moving (inst.start l))

/-- Robot `i` before it arrives. -/
def GoodI {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (i : Fin k)
    (t : ℕ) : Prop :=
  (colAt r t i = cOff ∧ r.posAt t i = inst.start i ∧
      ((r.state t).phase i = .idle ∨ ∃ a cf, (r.state t).phase i = .looked a cf ∧ SnapI i cf)) ∨
    (colAt r t i = cVmove ∧ ∃ y : P, (r.state t).phase i = .moving y ∧
      ∀ l, l ≠ i → inst.start l 1 + 8 < y 1)

/-- What the theorem asks of `i`. -/
def GoalI {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (i : Fin k)
    (t : ℕ) : Prop :=
  colAt r t i = cVmove ∧ (r.state t).phase i = .idle ∧
    ∀ l, l ≠ i → inst.start l 1 + 8 < r.posAt t i 1

/-- Robot `i` before it arrives: on its start column, not below its start line, and so is its
target. -/
def PosI {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst) (i : Fin k)
    (t : ℕ) : Prop :=
  (r.posAt t i 0 = inst.start i 0 ∧ inst.start i 1 ≤ r.posAt t i 1) ∧
    ∀ y : P, (r.state t).phase i = .moving y → y 0 = inst.start i 0 ∧ inst.start i 1 ≤ y 1

/-- Before `i` arrives, every two robots are at distance at least `2`. -/
theorem sv_sep {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {i : Fin k}
    (hfat : FatConfig inst.start) (hi : ∀ j, j ≠ i → inst.start j 1 < inst.start i 1) {t : ℕ}
    (hL : GoodL inst r i t) (hP : PosI inst r i t) :
    ∀ a b, a ≠ b → 2 ≤ dist (r.posAt t a) (r.posAt t b) := by
  have key : ∀ l, l ≠ i → 2 ≤ dist (r.posAt t i) (r.posAt t l) := by
    intro l hl
    have hs := SeesAbove.sa_ge2 (hfat i l (Ne.symm hl))
    rw [(hL l hl).2.1]
    have hl1 := hi l hl
    obtain ⟨⟨hx, hy⟩, -⟩ := hP
    have hm : 0 ≤ (r.posAt t i 1 - inst.start i 1) *
        (r.posAt t i 1 + inst.start i 1 - 2 * inst.start l 1) :=
      mul_nonneg (sub_nonneg.2 hy) (by linarith)
    have h4 : 4 ≤ (r.posAt t i 0 - inst.start l 0) ^ 2 +
        (r.posAt t i 1 - inst.start l 1) ^ 2 := by
      rw [hx]; nlinarith
    have h := SeesAbove.sa_dsq (r.posAt t i) (inst.start l)
    have hd := dist_nonneg (x := r.posAt t i) (y := inst.start l)
    nlinarith
  intro a b hab
  by_cases ha : a = i
  · rw [ha] at hab ⊢; exact key b (Ne.symm hab)
  · by_cases hb : b = i
    · rw [hb, dist_comm]; exact key a ha
    · rw [(hL a ha).2.1, (hL b hb).2.1]; exact hfat a b hab

/-- Before `i` arrives, an `off` robot `l ≠ i` sees a robot above it (`SeesAbove.sees_above`). -/
theorem sv_sees_above {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst}
    {i : Fin k} (hfat : FatConfig inst.start)
    (hi : ∀ j, j ≠ i → inst.start j 1 < inst.start i 1) {t : ℕ}
    (hL : GoodL inst r i t) (hP : PosI inst r i t) (l : Fin k) (hl : l ≠ i) :
    (aboveS (r.posAt t l) (gviewF (fun j => (r.posAt t j, colAt r t j)) l)).Nonempty := by
  have hup : r.posAt t l 1 < r.posAt t i 1 := by
    rw [(hL l hl).2.1]; exact lt_of_lt_of_le (hi l hl) hP.1.2
  obtain ⟨e, hel, hup', hsee⟩ :=
    SeesAbove.sees_above (r.posAt t) (sv_sep hfat hi hL hP) l ⟨i, hup⟩
  refine ⟨(r.posAt t e, colAt r t e), ?_⟩
  simp only [aboveS, oth, Finset.mem_filter]
  refine ⟨⟨(Bridge.fb_mem_gviewF _ l _).2 ⟨e, Or.inr ⟨hel, hsee⟩, rfl⟩, ?_⟩, hup'⟩
  intro h
  rw [h] at hup'
  exact lt_irrefl _ hup'

theorem sv_cols {k : ℕ} {inst : PlaneInstance k} {r : Stmts.Run bhagatProg k inst} {i : Fin k}
    {t : ℕ} (hL : GoodL inst r i t) (hI : GoodI inst r i t) (j : Fin k) :
    colAt r t j = cOff ∨ colAt r t j = cVmove := by
  by_cases hj : j = i
  · subst hj
    rcases hI with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  · exact Or.inl (hL j hj).1

theorem sv_step_state {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) :
    r.state (t + 1) = (r.state t).run
      (PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
      (Assemble.PlaneEvents.planePaths axes_fat ((bhagatProg.run k).at inst.pattern))
      (r.adv t) (r.ev t) := rfl

/-- The other robots keep their colour and point while `i` has not arrived. -/
theorem sv_stepL (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i : Fin k) (hi : ∀ j, j ≠ i → inst.start j 1 < inst.start i 1) (t : ℕ)
    (hL : GoodL inst r i t) (hI : GoodI inst r i t) (hP : PosI inst r i t) :
    GoodL inst r i (t + 1) := by
  intro l hl
  obtain ⟨hcol, hpos, hph⟩ := hL l hl
  have hc := sv_cases (alg := PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_fat ((bhagatProg.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) l
  rw [← sv_step_state] at hc
  rcases hc with ⟨hc, hp⟩ | ⟨hidle, hc, hp⟩ | ⟨hev, a, cf, hph', hc⟩ | ⟨y, q, hy, hq, hc, hp⟩ |
      ⟨hev, y, hy, hc, hp⟩
  · refine ⟨?_, ?_, ?_⟩
    · show ((r.state (t + 1)).conf l).1.2 = _
      rw [hc]; exact hcol
    · show ((r.state (t + 1)).conf l).1.1 = _
      rw [hc]; exact hpos
    · rw [hp]; exact hph
  · refine ⟨?_, ?_, ?_⟩
    · show ((r.state (t + 1)).conf l).1.2 = _
      rw [hc]; exact hcol
    · show ((r.state (t + 1)).conf l).1.1 = _
      rw [hc]; exact hpos
    · right; left
      refine ⟨r.adv t, (r.state t).seen, hp, hcol, ?_, fun j => sv_cols hL hI j⟩
      exact sv_sees_above hfat hi hL hP l hl
  · obtain ⟨hposcf, σ, hσ, hcol', hph''⟩ :=
      Bridge.compute_gRule inst r d hadm t l a cf hev hph'
    have hsnap : SnapL l cf := by
      rcases hph with h | ⟨a0, cf0, h, hs⟩ | h <;> rw [h] at hph'
      · cases hph'
      · cases hph'; exact hs
      · cases hph'
    obtain ⟨hsl, hab, hcs⟩ := hsnap
    have hcv : ∀ x ∈ gviewF cf l, x.2 = cOff ∨ x.2 = cVmove := by
      intro x hx
      obtain ⟨j, -, rfl⟩ := (Bridge.fb_mem_gviewF cf l x).1 hx
      exact hcs j
    rw [hsl, sv_stay_rule hσ _ _ hab hcv] at hcol' hph''
    refine ⟨hcol', ?_, ?_⟩
    · show ((r.state (t + 1)).conf l).1.1 = _
      rw [hc]; exact hpos
    · right; right
      rw [hph'', hposcf, hpos]
  · have hy' : y = inst.start l := by
      rcases hph with h | ⟨a0, cf0, h, hs⟩ | h <;> rw [h] at hy
      · cases hy
      · cases hy
      · cases hy; rfl
    subst hy'
    have hq' : q = inst.start l := by
      have hseg : ∀ z : P, z ∈ segment ℝ (inst.start l) (inst.start l) → z = inst.start l :=
        fun z hz => by rwa [segment_same] at hz
      have hp0 : ((r.state t).conf l).1.1 = inst.start l := hpos
      rw [hp0] at hq
      exact hseg q hq
    refine ⟨?_, ?_, ?_⟩
    · show ((r.state (t + 1)).conf l).1.2 = _
      rw [hc]; exact hcol
    · show ((r.state (t + 1)).conf l).1.1 = _
      rw [hc]; exact hq'
    · rw [hp]; exact hph
  · have hy' : y = inst.start l := by
      rcases hph with h | ⟨a0, cf0, h, hs⟩ | h <;> rw [h] at hy
      · cases hy
      · cases hy
      · cases hy; rfl
    refine ⟨?_, ?_, ?_⟩
    · show ((r.state (t + 1)).conf l).1.2 = _
      rw [hc]; exact hcol
    · show ((r.state (t + 1)).conf l).1.1 = _
      rw [hc]; exact hy'
    · left; exact hp

/-- Robot `i`: before its first arrival it stays in `GoodI`; at its arrival it meets `GoalI`. -/
theorem sv_stepI (k : ℕ) (inst : PlaneInstance k)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i : Fin k) (hi : ∀ j, j ≠ i → inst.start j 1 < inst.start i 1) (t : ℕ)
    (hL : GoodL inst r i t) (hI : GoodI inst r i t) :
    (r.Completes t i → GoalI inst r i (t + 1)) ∧
      (¬ r.Completes t i → GoodI inst r i (t + 1)) := by
  have hc := sv_cases (alg := PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_fat ((bhagatProg.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) i
  rw [← sv_step_state] at hc
  constructor
  · intro hC
    obtain ⟨hev, y0, hy0⟩ := hC
    obtain ⟨y, hy⟩ : ∃ y : P, (r.state t).phase i = .moving y := ⟨y0, hy0⟩
    have hB : colAt r t i = cVmove ∧ ∀ l, l ≠ i → inst.start l 1 + 8 < y 1 := by
      rcases hI with ⟨-, -, h | ⟨a, cf, h, -⟩⟩ | ⟨hcv, y', h, hy'⟩ <;> rw [h] at hy
      · cases hy
      · cases hy
      · cases hy; exact ⟨hcv, hy'⟩
    have hcol : colAt r (t + 1) i = colAt r t i := by
      rcases hc with ⟨hc, -⟩ | ⟨-, hc, -⟩ | ⟨hev', -⟩ | ⟨_, _, _, _, hc, _⟩ | ⟨_, _, _, hc, _⟩
      · show ((r.state (t + 1)).conf i).1.2 = _
        rw [hc]; rfl
      · show ((r.state (t + 1)).conf i).1.2 = _
        rw [hc]; rfl
      · rw [hev] at hev'; cases hev'
      · show ((r.state (t + 1)).conf i).1.2 = _
        rw [hc]; rfl
      · show ((r.state (t + 1)).conf i).1.2 = _
        rw [hc]; rfl
    have hpos : r.posAt (t + 1) i = y := by
      show ((r.state (t + 1)).conf i).1.1 = y
      rw [sv_step_state, hev]
      exact Assemble.PlaneEvents.EState.pos_arrive _ _ _ hy
    refine ⟨hcol.trans hB.1, Stmts.ep_idle_of_completes r ⟨hev, y, hy⟩, ?_⟩
    rw [hpos]; exact hB.2
  · intro hnC
    rcases hc with ⟨hc, hp⟩ | ⟨hidle, hc, hp⟩ | ⟨hev, a, cf, hph', hc⟩ | ⟨y, q, hy, hq, hc, hp⟩ |
        ⟨hev, y, hy, hc, hp⟩
    · have hcol : colAt r (t + 1) i = colAt r t i := by
        show ((r.state (t + 1)).conf i).1.2 = _
        rw [hc]; rfl
      have hpos : r.posAt (t + 1) i = r.posAt t i := by
        show ((r.state (t + 1)).conf i).1.1 = _
        rw [hc]; rfl
      rcases hI with ⟨h1, h2, h3⟩ | ⟨h1, y, h2, h3⟩
      · left; exact ⟨hcol.trans h1, hpos.trans h2, by rw [hp]; exact h3⟩
      · right; exact ⟨hcol.trans h1, y, by rw [hp]; exact h2, h3⟩
    · have hA : colAt r t i = cOff ∧ r.posAt t i = inst.start i := by
        rcases hI with ⟨h1, h2, -⟩ | ⟨-, y, h2, -⟩
        · exact ⟨h1, h2⟩
        · rw [h2] at hidle; cases hidle
      left
      refine ⟨?_, ?_, Or.inr ⟨r.adv t, (r.state t).seen, hp, fun j => ⟨?_, fun hj => ?_⟩⟩⟩
      · show ((r.state (t + 1)).conf i).1.2 = _
        rw [hc]; exact hA.1
      · show ((r.state (t + 1)).conf i).1.1 = _
        rw [hc]; exact hA.2
      · by_cases hj : j = i
        · subst hj; exact hA.1
        · exact (hL j hj).1
      · show r.posAt t j 1 < r.posAt t i 1
        rw [(hL j hj).2.1, hA.2]
        exact hi j hj
    · have hA : colAt r t i = cOff ∧ r.posAt t i = inst.start i ∧ SnapI i cf := by
        rcases hI with ⟨h1, h2, h | ⟨a0, cf0, h, hs⟩⟩ | ⟨-, y, h, -⟩ <;> rw [h] at hph'
        · cases hph'
        · cases hph'; exact ⟨h1, h2, hs⟩
        · cases hph'
      obtain ⟨hposcf, σ, hσ, hcol', hph''⟩ :=
        Bridge.compute_gRule inst r d hadm t i a cf hev hph'
      have hsi : (cf i).2 = cOff := (hA.2.2 i).1
      have hcv : ∀ x ∈ gviewF cf i, x.2 = cOff := by
        intro x hx
        obtain ⟨j, -, rfl⟩ := (Bridge.fb_mem_gviewF cf i x).1 hx
        exact (hA.2.2 j).1
      obtain ⟨hv1, hv2⟩ := sv_vert_rule hσ (cf i).1 (gviewF cf i) hcv (fun x hx hne => by
        obtain ⟨j, -, rfl⟩ := (Bridge.fb_mem_gviewF cf i x).1 hx
        have hj : j ≠ i := fun h => hne (by rw [h])
        exact (hA.2.2 j).2 hj)
      rw [hsi] at hcol' hph''
      right
      refine ⟨hcol'.trans hv1, _, hph'', fun l hl => ?_⟩
      have h1 := hi l hl
      have h2 := congrArg (fun z : P => z 1) (hposcf.trans hA.2.1)
      dsimp only at h2
      linarith
    · have hB : colAt r t i = cVmove ∧ ∃ y : P, (r.state t).phase i = .moving y ∧
          ∀ l, l ≠ i → inst.start l 1 + 8 < y 1 := by
        rcases hI with ⟨-, -, h | ⟨a0, cf0, h, -⟩⟩ | hB <;> try (rw [h] at hy; cases hy)
        exact hB
      right
      obtain ⟨h1, y', h2, h3⟩ := hB
      refine ⟨?_, y', by rw [hp]; exact h2, h3⟩
      show ((r.state (t + 1)).conf i).1.2 = _
      rw [hc]; exact h1
    · exact absurd ⟨hev, y, hy⟩ hnC

/-- Robot `i` stays on its start column, not below its start line, before it arrives. -/
theorem sv_stepP (k : ℕ) (inst : PlaneInstance k)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d) (i : Fin k) (t : ℕ)
    (hI : GoodI inst r i t) (hP : PosI inst r i t) : PosI inst r i (t + 1) := by
  obtain ⟨⟨hx, hy⟩, hD⟩ := hP
  have hc := sv_cases (alg := PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_fat ((bhagatProg.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) i
  rw [← sv_step_state] at hc
  rcases hc with ⟨hc, hp⟩ | ⟨hidle, hc, hp⟩ | ⟨hev, a, cf, hph', hc⟩ | ⟨y, q, hy', hq, hc, hp⟩ |
      ⟨hev, y, hy', hc, hp⟩
  · have hpos : r.posAt (t + 1) i = r.posAt t i := congrArg Prod.fst hc
    refine ⟨by rw [hpos]; exact ⟨hx, hy⟩, fun y h => hD y (by rw [← hp]; exact h)⟩
  · have hpos : r.posAt (t + 1) i = r.posAt t i := congrArg Prod.fst hc
    refine ⟨by rw [hpos]; exact ⟨hx, hy⟩, fun y h => ?_⟩
    rw [hp] at h; cases h
  · have hpos : r.posAt (t + 1) i = r.posAt t i := hc
    obtain ⟨hposcf, σ, hσ, -, hph''⟩ := Bridge.compute_gRule inst r d hadm t i a cf hev hph'
    have hS : SnapI i cf := by
      rcases hI with ⟨-, -, h | ⟨a0, cf0, h, hs⟩⟩ | ⟨-, y0, h, -⟩ <;> rw [h] at hph'
      · cases hph'
      · cases hph'; exact hs
      · cases hph'
    have hsi : (cf i).2 = cOff := (hS i).1
    have hcv : ∀ x ∈ gviewF cf i, x.2 = cOff := by
      intro x hx
      obtain ⟨j, -, rfl⟩ := (Bridge.fb_mem_gviewF cf i x).1 hx
      exact (hS j).1
    obtain ⟨p, hp⟩ : ∃ p : P, (cf i).1 = p := ⟨_, rfl⟩
    have hlow : ∀ x ∈ gviewF cf i, x.1 ≠ p → x.1 1 < p 1 := by
      intro x hx hne
      obtain ⟨j, -, rfl⟩ := (Bridge.fb_mem_gviewF cf i x).1 hx
      have hj : j ≠ i := fun h => hne (by rw [h]; exact hp)
      rw [← hp]
      exact (hS j).2 hj
    have h0 := sv_vert_x hσ p (gviewF cf i) hcv hlow
    have h1 := (sv_vert_rule hσ p (gviewF cf i) hcv hlow).2
    rw [hp] at hposcf
    have hx' : p 0 = inst.start i 0 := by rw [hposcf]; exact hx
    have hy' : inst.start i 1 ≤ p 1 := by rw [hposcf]; exact hy
    refine ⟨by rw [hpos]; exact ⟨hx, hy⟩, fun y h => ?_⟩
    rw [hph'', hsi, hp] at h
    cases h
    exact ⟨h0.trans hx', by linarith⟩
  · obtain ⟨q, rfl⟩ : ∃ q0 : P, q0 = q := ⟨q, rfl⟩
    obtain ⟨y, rfl⟩ : ∃ y0 : P, y0 = y := ⟨y, rfl⟩
    have hpos : r.posAt (t + 1) i = q := congrArg Prod.fst hc
    obtain ⟨hyx, hyy⟩ := hD y hy'
    have hq' : q ∈ segment ℝ (r.posAt t i) y := hq
    obtain ⟨a, b, ha, hb, hab, hqe⟩ := hq'
    have e0 : q 0 = a * r.posAt t i 0 + b * y 0 := by
      rw [← hqe]
      first
        | rfl
        | simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have e1 : q 1 = a * r.posAt t i 1 + b * y 1 := by
      rw [← hqe]
      first
        | rfl
        | simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hs1 : a * inst.start i 1 + b * inst.start i 1 = inst.start i 1 := by
      linear_combination (inst.start i 1) * hab
    have m1 := mul_le_mul_of_nonneg_left hy ha
    have m2 := mul_le_mul_of_nonneg_left hyy hb
    refine ⟨⟨?_, ?_⟩, fun y' h => hD y' (by rw [← hp]; exact h)⟩
    · rw [hpos, e0, hx, hyx]; linear_combination (inst.start i 0) * hab
    · rw [hpos, e1]; linarith
  · have hpos : r.posAt (t + 1) i = y := congrArg Prod.fst hc
    refine ⟨by rw [hpos]; exact hD y hy', fun y' h => ?_⟩
    rw [hp] at h; cases h

/-- **i's vertical move (cVmove)** ([Bhagat2024Fat] §3.2-3.3, case S2). -/
theorem vertical_i (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i : Fin k) (hi : ∀ j, j ≠ i → inst.start j 1 < inst.start i 1) :
    ∀ T, r.EpochsOn d.crashedᶜ 2 0 T →
      ∃ t ≤ T, colAt r t i = cVmove ∧ (r.state t).phase i = .idle ∧
        (∀ l, l ≠ i → colAt r t l = cOff ∧ r.posAt t l = inst.start l) ∧
        ∀ l, l ≠ i → inst.start l 1 + 8 < r.posAt t i 1 := by
  intro T hT
  have hcr : d.crashed = ∅ := by
    obtain ⟨-, -, ⟨hfin, hcard⟩, -, -⟩ := hadm
    have hc : d.crashed.ncard ≤ 0 := hcard
    exact (Set.ncard_eq_zero hfin).1 (Nat.le_zero.1 hc)
  have h0 : r.c₀ = PlaneInstance.initialConf axes_fat ((bhagatProg.run k).at inst.pattern) rfl
      inst := hadm.1
  have hL0 : GoodL inst r i 0 := by
    intro l _
    refine ⟨?_, ?_, Or.inl rfl⟩
    · show (r.c₀ l).1.2 = cOff
      rw [h0]; rfl
    · show (r.c₀ l).1.1 = inst.start l
      rw [h0]; rfl
  have hI0 : GoodI inst r i 0 := by
    left
    refine ⟨?_, ?_, Or.inl rfl⟩
    · show (r.c₀ i).1.2 = cOff
      rw [h0]; rfl
    · show (r.c₀ i).1.1 = inst.start i
      rw [h0]; rfl
  have hP0 : PosI inst r i 0 := by
    have hp0 : r.posAt 0 i = inst.start i := by
      show (r.c₀ i).1.1 = inst.start i
      rw [h0]; rfl
    refine ⟨⟨congrArg (fun z : P => z 0) hp0, (congrArg (fun z : P => z 1) hp0).ge⟩,
      fun y h => ?_⟩
    have h' : (r.state 0).phase i = .idle := rfl
    rw [h'] at h; cases h
  have key : ∀ t, (GoodL inst r i t ∧ GoodI inst r i t ∧ PosI inst r i t) ∨
      ∃ t' ≤ t, GoalI inst r i t' ∧ GoodL inst r i t' := by
    intro t
    induction t with
    | zero => exact Or.inl ⟨hL0, hI0, hP0⟩
    | succ t ih =>
      rcases ih with ⟨hL, hI, hP⟩ | ⟨t', ht', hG⟩
      · have hL' := sv_stepL k inst hk hinj hfat r d hadm i hi t hL hI hP
        have hI' := sv_stepI k inst r d hadm i hi t hL hI
        by_cases hC : r.Completes t i
        · exact Or.inr ⟨t + 1, le_rfl, hI'.1 hC, hL'⟩
        · exact Or.inl ⟨hL', hI'.2 hC, sv_stepP k inst r d hadm i t hI hP⟩
      · exact Or.inr ⟨t', by omega, hG⟩
  obtain ⟨u, ⟨-, hep⟩, u', ⟨huu', -⟩, hu'T⟩ := hT
  have huT : u ≤ T := huu'.trans hu'T
  have hiC : i ∈ d.crashedᶜ := by simp [hcr]
  have hdone : ∃ t ≤ u, GoalI inst r i t ∧ GoodL inst r i t := by
    rcases hep i hiC with ⟨t, -, hH⟩ | ⟨a, b, -, -, hb, -, hC⟩
    · exact absurd hH.1 (by rw [show axes_fat.terminate = false from rfl]; decide)
    · rcases key b with ⟨hL, hI, hP⟩ | ⟨t', ht', hG⟩
      · exact ⟨b + 1, by omega, (sv_stepI k inst r d hadm i hi b hL hI).1 hC,
          sv_stepL k inst hk hinj hfat r d hadm i hi b hL hI hP⟩
      · exact ⟨t', by omega, hG⟩
  obtain ⟨t, htu, ⟨g1, g2, g3⟩, hL⟩ := hdone
  exact ⟨t, htu.trans huT, g1, g2, fun l hl => ⟨(hL l hl).1, (hL l hl).2.1⟩, g3⟩

/-- The history up to `i`'s first arrival, with `i`'s position (`PosI`). -/
theorem sv_historyP (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i : Fin k) (hi : ∀ j, j ≠ i → inst.start j 1 < inst.start i 1) :
    ∀ t, (GoodL inst r i t ∧ GoodI inst r i t ∧ PosI inst r i t) ∨
      ∃ t' ≤ t, GoalI inst r i t' ∧ GoodL inst r i t' := by
  have h0 : r.c₀ = PlaneInstance.initialConf axes_fat ((bhagatProg.run k).at inst.pattern) rfl
      inst := hadm.1
  have hL0 : GoodL inst r i 0 := by
    intro l _
    refine ⟨?_, ?_, Or.inl rfl⟩
    · show (r.c₀ l).1.2 = cOff
      rw [h0]; rfl
    · show (r.c₀ l).1.1 = inst.start l
      rw [h0]; rfl
  have hI0 : GoodI inst r i 0 := by
    left
    refine ⟨?_, ?_, Or.inl rfl⟩
    · show (r.c₀ i).1.2 = cOff
      rw [h0]; rfl
    · show (r.c₀ i).1.1 = inst.start i
      rw [h0]; rfl
  have hP0 : PosI inst r i 0 := by
    have hp0 : r.posAt 0 i = inst.start i := by
      show (r.c₀ i).1.1 = inst.start i
      rw [h0]; rfl
    refine ⟨⟨congrArg (fun z : P => z 0) hp0, (congrArg (fun z : P => z 1) hp0).ge⟩,
      fun y h => ?_⟩
    have h' : (r.state 0).phase i = .idle := rfl
    rw [h'] at h; cases h
  intro t
  induction t with
  | zero => exact Or.inl ⟨hL0, hI0, hP0⟩
  | succ t ih =>
    rcases ih with ⟨hL, hI, hP⟩ | ⟨t', ht', hG⟩
    · have hL' := sv_stepL k inst hk hinj hfat r d hadm i hi t hL hI hP
      have hI' := sv_stepI k inst r d hadm i hi t hL hI
      by_cases hC : r.Completes t i
      · exact Or.inr ⟨t + 1, le_rfl, hI'.1 hC, hL'⟩
      · exact Or.inl ⟨hL', hI'.2 hC, sv_stepP k inst r d hadm i t hI hP⟩
    · exact Or.inr ⟨t', by omega, hG⟩

/-- The history up to `i`'s first arrival (the form used by `PivotsS2Select`). -/
theorem sv_history (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i : Fin k) (hi : ∀ j, j ≠ i → inst.start j 1 < inst.start i 1) :
    ∀ t, (GoodL inst r i t ∧ GoodI inst r i t) ∨
      ∃ t' ≤ t, GoalI inst r i t' ∧ GoodL inst r i t' := by
  intro t
  rcases sv_historyP k inst hk hinj hfat r d hadm i hi t with ⟨hL, hI, -⟩ | h
  · exact Or.inl ⟨hL, hI⟩
  · exact Or.inr h

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS2Vert

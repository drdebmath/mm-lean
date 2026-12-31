module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Bridge
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS1UpMono
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS1UpVmove
public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.PivotsS1UpQuiet

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): case S1, both ends leave the topmost line (corners_up)

Piece of hub task #3405 (`ready_s1`, case S1 of #3400), [Bhagat2024Fat] §3.2 case S1 and §3.3,
Lemmas 3.1-3.3 (pp. 87-89).  Common hypotheses: the S1 start of `ready_s1` (`i ≠ j` on the topmost line `Y = start i 1`) and
its two ends `a ≠ b` (least and largest `x` on the topmost start line).
**Statement** of `corners_up`: within any `2 k + 10` epochs from time `0` there is a time that is ready
(two robots `pivot` on one horizontal line, every other robot `off`/`mid`, more than 8 below), or at
which both ends show `horizontal move`, `horizontal alignment move` or `pivot` and every other robot
is `off` or `mid` at its start point.  (Route: in the first epoch the robots of the topmost line mark
themselves (`cand` at the ends, `mid` inside); once an end has left, the marking spreads from a marked
neighbour at most one robot per epoch (branch 2 of `selectRule`), at most `k` epochs; an end with its
neighbour marked moves up (`candRule`), then horizontally (`hDest`), within a few epochs.  The sibling
piece `PivotsS1Inv.inv_s1` (#3405 split) gives the invariant.)

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemmas 3.1-3.3, case S1 (piece) | `corners_up` | PROVED (hub task #3501; pieces #3609-#3614 proved) |

Status (hub task #3501): `corners_up` PROVED here by a potential argument.  The progress class `rk`
of a colour is `off` 0, `cand` 1, `vertical move` 2, any other 3; the potential `pot` sums, over the
robots of the topmost start line, `3 - rk` at the two ends and `1` for an inner robot not yet marked,
so `pot 0 ≤ k + 4` (`pot_zero_le`).  Before a ready time it never increases (`up_mono`, #3609) and it
drops in every epoch while positive: an end showing `vertical move` turns `horizontal move`
(`up_vmove`, #3611); otherwise some robot of the line changes class, or the epoch is quiet, which
`up_quiet` (#3612; it uses `up_left` #3610, `up_sight` #3613, `up_rule_*` #3614) excludes.  After
`2 k + 10 ≥ k + 4` epochs the potential is `0`, so at the last time `T` both ends are past
`vertical move` and, by `up_mono`, show `horizontal move`, `horizontal alignment move` or `pivot`,
and every other robot is `off`/`mid` at its start point.  The bound `k + 4` is below the stated
`2 k + 10`.  No `sorry` in the import
chain.  Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1Up

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

/-! Helpers (hub task #3501): the progress class `rk` of a colour of the topmost line, the weight
`wt` of a robot (`3 - rk` at an end, `1` for an unmarked inner robot) and the potential `pot`
(at most `k + 4` at the start), which drops in every epoch until it is `0`. -/

/-- A ready time (the formula of the statement). -/
def RdyAt {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (t : ℕ) : Prop :=
  ∃ x y : Fin k, x ≠ y ∧ colAt r t x = cPivot ∧ colAt r t y = cPivot ∧
    r.posAt t x 1 = r.posAt t y 1 ∧
    ∀ l, l ≠ x → l ≠ y → (colAt r t l = cOff ∨ colAt r t l = cMid) ∧
      r.posAt t l 1 + 8 < r.posAt t x 1

/-- The progress class of a colour: `off` 0, `cand` 1, `vertical move` 2, any other 3. -/
def rk (c : Col) : ℕ := if c = cOff then 0 else if c = cCand then 1 else if c = cVmove then 2 else 3

/-- The progress class of any colour is at most `3`: `off` has class `0`, `cand` class `1`, `vertical move` class `2`, and every other colour class `3`. -/
theorem rk_le (c : Col) : rk c ≤ 3 := by
  unfold rk; split_ifs <;> omega

/-- A colour has progress class `0` exactly when it is `cOff`. -/
theorem rk0 (x : Col) : rk x = 0 ↔ x = cOff := by
  unfold rk; split_ifs <;> simp_all

/-- A colour has progress class `1` exactly when it is `cCand`. -/
theorem rk1 (x : Col) : rk x = 1 ↔ x = cCand := by
  unfold rk; split_ifs <;> simp_all [cOff, cCand]

/-- A colour has progress class `2` exactly when it is `cVmove`. -/
theorem rk2 (x : Col) : rk x = 2 ↔ x = cVmove := by
  unfold rk; split_ifs <;> simp_all [cOff, cCand, cVmove]

/-- A colour has progress class `3` exactly when it is none of `cOff`, `cCand` and `cVmove`, i.e. when it lies outside the finset `{cOff, cCand, cVmove}`. -/
theorem rk3 (x : Col) : rk x = 3 ↔ x ∉ ({cOff, cCand, cVmove} : Finset Col) := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  unfold rk; split_ifs <;> simp_all

/-- Monotonicity of the progress class. If `x` being outside each threshold set `{cOff}`, `{cOff, cCand}` and `{cOff, cCand, cVmove}` forces `y` to be outside the same set (hypotheses `h1`, `h2`, `h3`), then `y` is at least as advanced as `x`, so `rk x ≤ rk y`. -/
theorem rk_mono {x y : Col} (h1 : x ≠ cOff → y ≠ cOff)
    (h2 : x ∉ ({cOff, cCand} : Finset Col) → y ∉ ({cOff, cCand} : Finset Col))
    (h3 : x ∉ ({cOff, cCand, cVmove} : Finset Col) → y ∉ ({cOff, cCand, cVmove} : Finset Col)) :
    rk x ≤ rk y := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h2 h3
  unfold rk; split_ifs <;> simp_all

/-- Colours with the same progress class agree on being `cOff`, on being `cCand` and on being `cVmove`: each of the three equalities holds for `x` exactly when it holds for `y`. -/
theorem rk_class {x y : Col} (h : rk x = rk y) :
    (x = cOff ↔ y = cOff) ∧ (x = cCand ↔ y = cCand) ∧ (x = cVmove ↔ y = cVmove) :=
  ⟨by rw [← rk0, ← rk0, h], by rw [← rk1, ← rk1, h], by rw [← rk2, ← rk2, h]⟩

/-- Among the six colours `{cOff, cCand, cVmove, cHmove, cAmove, cPivot}`, class `3` leaves only `cHmove`, `cAmove` and `cPivot`: if `x` is in the six and `rk x = 3`, then `x` is in `{cHmove, cAmove, cPivot}`. -/
theorem col3 : ∀ x : Col, x ∈ ({cOff, cCand, cVmove, cHmove, cAmove, cPivot} : Finset Col) →
    rk x = 3 → x ∈ ({cHmove, cAmove, cPivot} : Finset Col) := by
  decide

open Classical in
/-- The weight of robot `l` showing `col`: `3 - rk` at an end of the topmost line `Y`, `1` for an
unmarked inner robot of that line, `0` otherwise. -/
noncomputable def wt {k : ℕ} (inst : PlaneInstance k) (Y : ℝ) (a b l : Fin k) (col : Col) : ℕ :=
  if inst.start l 1 = Y then (if l = a ∨ l = b then 3 - rk col else if rk col = 3 then 0 else 1)
  else 0

/-- The potential at time `t`. -/
noncomputable def pot {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (Y : ℝ)
    (a b : Fin k) (t : ℕ) : ℕ :=
  ∑ l, wt inst Y a b l (colAt r t l)

/-- The weight `wt` is antitone in the progress class: if robot `l` starts on the line `Y` (`inst.start l 1 = Y`) then `rk x ≤ rk y` implies `wt inst Y a b l y ≤ wt inst Y a b l x`. The hypothesis is stated as an implication so that the statement also holds, with both weights `0`, when `l` is off the line. -/
theorem wt_le {k : ℕ} {inst : PlaneInstance k} {Y : ℝ} {a b l : Fin k} {x y : Col}
    (h : inst.start l 1 = Y → rk x ≤ rk y) : wt inst Y a b l y ≤ wt inst Y a b l x := by
  have := rk_le x
  have := rk_le y
  unfold wt
  by_cases h1 : inst.start l 1 = Y
  · have := h h1
    simp only [h1, if_true]
    split_ifs <;> omega
  · simp [h1]

/-- Strict drop of the weight on a strict class increase. If `l` starts on the line `Y`, `rk x < rk y`, and an inner robot (`l ≠ a` and `l ≠ b`) can only reach the higher class `y` when `rk y = 3` (hypothesis `hin`), then `wt inst Y a b l y < wt inst Y a b l x`. -/
theorem wt_lt {k : ℕ} {inst : PlaneInstance k} {Y : ℝ} {a b l : Fin k} {x y : Col}
    (hl : inst.start l 1 = Y) (h : rk x < rk y) (hin : l ≠ a → l ≠ b → rk y = 3) :
    wt inst Y a b l y < wt inst Y a b l x := by
  have := rk_le y
  unfold wt; rw [if_pos hl, if_pos hl]
  by_cases he : l = a ∨ l = b
  · rw [if_pos he, if_pos he]; omega
  · push_neg at he
    have h3 := hin he.1 he.2
    have h4 : rk x ≠ 3 := by omega
    simp [he.1, he.2, h3, h4]

/-- A per-robot bound on the weight: `wt inst Y a b l x` is at most `1`, plus `2` if `l = a` and `2` if `l = b`. Hence an end of the topmost line contributes at most `3`, an inner robot of the line at most `1`, and a robot off the line `0`. -/
theorem wt_bound {k : ℕ} (inst : PlaneInstance k) (Y : ℝ) (a b l : Fin k) (x : Col) :
    wt inst Y a b l x ≤ 1 + (if l = a then 2 else 0) + (if l = b then 2 else 0) := by
  unfold wt; split_ifs <;> simp_all <;> omega

/-- The potential `pot r Y a b t` is at most `k + 4` at every time `t`: summing `wt_bound` over the `k` robots gives `k` for the base contribution plus `2` for each of the two ends `a` and `b`. -/
theorem pot_zero_le {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (Y : ℝ)
    (a b : Fin k) (t : ℕ) : pot r Y a b t ≤ k + 4 := by
  unfold pot
  calc ∑ l, wt inst Y a b l (colAt r t l)
      ≤ ∑ l : Fin k, (1 + (if l = a then 2 else 0) + (if l = b then 2 else 0)) :=
        Finset.sum_le_sum (fun l _ => wt_bound inst Y a b l _)
    _ = k + 4 := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]

theorem ep_le {k : ℕ} {inst : PlaneInstance k} (r : Stmts.Run bhagatProg k inst) (C : Set (Fin k))
    (T : ℕ) : ∀ m u, r.EpochsOn C m u T → u ≤ T := by
  intro m
  induction m with
  | zero => intro u h; exact h
  | succ m ih => intro u ⟨v, hv, hr⟩; exact hv.1.trans (ih v hr)

/-- **Both ends of the topmost line leave it within `2 k + 10` epochs** (or a ready time comes first). -/
theorem corners_up (k : ℕ) (inst : PlaneInstance k) (hk : 3 ≤ k)
    (hinj : Function.Injective inst.start) (hfat : FatConfig inst.start)
    (r : Stmts.Run bhagatProg k inst) (d : PlaneEventCrash r)
    (hadm : RunAdmitted bhagatProg inst r d)
    (i j : Fin k) (hij : i ≠ j) (hy : inst.start i 1 = inst.start j 1)
    (htop : ∀ l, inst.start l 1 ≤ inst.start i 1)
    (a b : Fin k) (hab : a ≠ b) (ha : inst.start a 1 = inst.start i 1)
    (hb : inst.start b 1 = inst.start i 1)
    (hend : ∀ l, inst.start l 1 = inst.start i 1 →
      inst.start a 0 ≤ inst.start l 0 ∧ inst.start l 0 ≤ inst.start b 0) :
    ∀ T, r.EpochsOn d.crashedᶜ (2 * k + 10) 0 T →
      ∃ t ≤ T, (∃ x y : Fin k, x ≠ y ∧ colAt r t x = cPivot ∧ colAt r t y = cPivot ∧
          r.posAt t x 1 = r.posAt t y 1 ∧
          ∀ l, l ≠ x → l ≠ y → (colAt r t l = cOff ∨ colAt r t l = cMid) ∧
            r.posAt t l 1 + 8 < r.posAt t x 1) ∨
        (colAt r t a ∈ ({cHmove, cAmove, cPivot} : Finset Col) ∧
          colAt r t b ∈ ({cHmove, cAmove, cPivot} : Finset Col) ∧
          ∀ l, l ≠ a → l ≠ b → (colAt r t l = cOff ∨ colAt r t l = cMid) ∧
            r.posAt t l = inst.start l) := by
  intro T hT
  by_cases hR : ∃ t ≤ T, RdyAt r t
  · obtain ⟨t, ht, h⟩ := hR
    exact ⟨t, ht, Or.inl h⟩
  have hNR : ∀ t' ≤ T, ¬ RdyAt r t' := fun t' ht' h => hR ⟨t', ht', h⟩
  have M := PivotsS1UpMono.up_mono k inst hk hinj hfat r d hadm i j hij hy htop a b hab ha hb hend
  have hrk : ∀ s t l, s ≤ t → t ≤ T → inst.start l 1 = inst.start i 1 →
      rk (colAt r s l) ≤ rk (colAt r t l) := by
    intro s t l hst htT hl
    obtain ⟨-, -, h3⟩ := M t (fun t' ht' => hNR t' (ht'.trans htT))
    obtain ⟨x1, x2, x3⟩ := h3 s l hst hl
    exact rk_mono x1 x2 x3
  have hmono : ∀ s t, s ≤ t → t ≤ T →
      pot r (inst.start i 1) a b t ≤ pot r (inst.start i 1) a b s := by
    intro s t hst htT
    exact Finset.sum_le_sum (fun l _ => wt_le (hrk s t l hst htT))
  have hstep : ∀ s u, r.EpochOn d.crashedᶜ s u → u ≤ T → 0 < pot r (inst.start i 1) a b s →
      pot r (inst.start i 1) a b u < pot r (inst.start i 1) a b s := by
    intro s u hu huT hpos
    have hsu := hu.1
    have NRu : ∀ t' ≤ u, ¬ RdyAt r t' := fun t' h => hNR t' (h.trans huT)
    suffices hex : ∃ l, inst.start l 1 = inst.start i 1 ∧ rk (colAt r s l) < rk (colAt r u l) by
      obtain ⟨l, hl, hlt⟩ := hex
      refine Finset.sum_lt_sum (fun l _ => wt_le (hrk s u l hsu huT)) ⟨l, Finset.mem_univ _, ?_⟩
      refine wt_lt hl hlt (fun hla hlb => ?_)
      rcases ((M u NRu).1 l hla hlb).1 with h | h
      · rw [h] at hlt
        exact absurd hlt (by simp [rk])
      · rw [h]; decide
    by_cases hv : ∃ c, (c = a ∨ c = b) ∧ colAt r s c = cVmove
    · obtain ⟨c, hc, hcv⟩ := hv
      obtain ⟨τ, hsτ, hτu, hτ⟩ := PivotsS1UpVmove.up_vmove k inst r d hadm s u c hu hcv
      have hcY : inst.start c 1 = inst.start i 1 := by rcases hc with rfl | rfl <;> assumption
      refine ⟨c, hcY, ?_⟩
      have h1 := hrk τ u c hτu huT hcY
      rw [hτ] at h1
      rw [hcv]
      have e1 : rk cHmove = 3 := by decide
      have e2 : rk cVmove = 2 := by decide
      omega
    · have hv' : ∀ c, (c = a ∨ c = b) → colAt r s c ≠ cVmove := fun c hc h => hv ⟨c, hc, h⟩
      by_cases hq : ∀ τ, s ≤ τ → τ ≤ u → ∀ l, inst.start l 1 = inst.start i 1 →
          (colAt r τ l = cOff ↔ colAt r s l = cOff) ∧ (colAt r τ l = cCand ↔ colAt r s l = cCand) ∧
            (colAt r τ l = cVmove ↔ colAt r s l = cVmove)
      · exfalso
        have hall := PivotsS1UpQuiet.up_quiet k inst hk hinj hfat r d hadm i j hij hy htop a b hab
          ha hb hend s u hu NRu hv' hq
        have h0 : pot r (inst.start i 1) a b s = 0 := by
          refine Finset.sum_eq_zero (fun l _ => ?_)
          unfold wt
          split_ifs with h1 h2 h3
          · simp [(rk3 _).2 (hall l h1)]
          · rfl
          · exact absurd ((rk3 _).2 (hall l h1)) h3
          · rfl
        omega
      · simp only [not_forall] at hq
        obtain ⟨τ, hsτ, hτu, l, hl, hne⟩ := hq
        refine ⟨l, hl, ?_⟩
        have h1 := hrk s τ l hsτ (hτu.trans huT) hl
        have h2 := hrk τ u l hτu huT hl
        have h3 : rk (colAt r τ l) ≠ rk (colAt r s l) := fun heq => hne (rk_class heq)
        omega
  have hind : ∀ m s, r.EpochsOn d.crashedᶜ m s T →
      pot r (inst.start i 1) a b T ≤ pot r (inst.start i 1) a b s - m := by
    intro m
    induction m with
    | zero =>
      intro s h
      have := hmono s T h le_rfl
      omega
    | succ m ih =>
      intro s ⟨u, hu, hrest⟩
      have h1 := ih u hrest
      have huT := ep_le r _ T m u hrest
      rcases Nat.eq_zero_or_pos (pot r (inst.start i 1) a b s) with h0 | hpos
      · have := hmono s u hu.1 huT
        omega
      · have := hstep s u hu huT hpos
        omega
  have hT0 : pot r (inst.start i 1) a b T = 0 := by
    have h1 := hind _ 0 hT
    have h2 := pot_zero_le r (inst.start i 1) a b 0
    omega
  have MT := M T hNR
  have hendT : ∀ c, (c = a ∨ c = b) → colAt r T c ∈ ({cHmove, cAmove, cPivot} : Finset Col) := by
    intro c hc
    have hw := (Finset.sum_eq_zero_iff.mp hT0) c (Finset.mem_univ _)
    have hcY : inst.start c 1 = inst.start i 1 := by rcases hc with rfl | rfl <;> assumption
    have hr3 : rk (colAt r T c) = 3 := by
      unfold wt at hw
      rw [if_pos hcY, if_pos hc] at hw
      have := rk_le (colAt r T c)
      omega
    exact col3 _ (MT.2.1 c hc) hr3
  exact ⟨T, le_rfl, Or.inr ⟨hendT a (Or.inl rfl), hendT b (Or.inr rfl), fun l hla hlb => MT.1 l hla hlb⟩⟩

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.PivotsS1Up

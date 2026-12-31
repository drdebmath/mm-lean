module

public import MobilityMatters.Survey.Dispersion.CrashGridSqrt.Rule

@[expose] public section

/-!
# Crash-tolerant dispersion on unoriented square grids: one long step

Helper file of hub task 6075 (row `obligation_Banerjee2024UnorientedGrids_crash_grid_0` of the
variant `crash_grid`; the row and all declared deviations are in `Rows/CrashGrid.lean`).  The
algorithm is **not** that of the source ([Banerjee2024UnorientedGrids] Alg. 3, pp. 13-14):
it is an own algorithm with the bounds of its Theorem 12 (p. 17), for at most one crash.

| source | Lean name | status |
|---|---|---|
| a robot is live exactly when its clock shows the round (own) | `Run.clk_iff` | PROVED |
| the walks give the degrees of the neighbours and the squares (own) | `Good`, `Run.explored` | PROVED |
| the `2050` rounds of a long step realise one decision (own) | `Run.macro_step` | PROVED |

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.Dispersion.CrashGridSqrt

open Classical
open MobilityMatters.Graphs.AgentsRound

/-! ## The probing walks -/

section walk
variable {s : ℕ} (P : GP s)

/-- The nodes of the walk `j` from `v`. -/
def wp (v : V s) (j : Fin 256) : ℕ → V s
  | 0 => v
  | m + 1 => P.nb (wp v j m) (dig j m)

/-- The reverse ports of the walk `j` from `v`. -/
noncomputable def rvo (v : V s) (j : Fin 256) (m : ℕ) : Option P4 :=
  if (dig j m).val < P.dg (wp P v j m) then some (P.rv (wp P v j m) (dig j m)) else none

/-- What the walk `j` from the marker's node `v` reports. -/
noncomputable def hitT (v : V s) (j : Fin 256) : Option P4 :=
  hitS (fun m => rvo P v j m) j (wp P v j 4 = v)

/-- The records `J` are right for the node `v`. -/
def Good (J : Fin 256 → Obs) (v : V s) : Prop :=
  ∀ j, (J j).d1.val = P.dg (wp P v j 1) ∧ (P.dg v = 4 → (J j).hit = hitT P v j)

theorem wp_back (v : V s) (j : Fin 256) (m : ℕ) :
    mv P (wp P v j (m + 1)) (rvo P v j m) = wp P v j m := by
  unfold rvo
  split_ifs with h
  · exact P.nb_rv h
  · exact P.inv _ _ h

theorem wp_fwd (v : V s) (j : Fin 256) (m : ℕ) :
    mv P (wp P v j m) (if (dig j m).val < P.dg (wp P v j m) then some (dig j m) else none) =
      wp P v j (m + 1) := by
  split_ifs with h
  · rfl
  · exact (P.inv _ _ h).symm

end walk

/-! ## Clocks -/

namespace Run

variable {pr : Par} {k : ℕ} (R : Run pr k)

theorem al_mono {t t' : ℕ} (h : t ≤ t') {i : Fin k} (hi : R.al t' i) : R.al t i := by
  induction t', h using Nat.le_induction with
  | base => exact hi
  | succ t' _ ih => exact ih (R.al_anti _ _ hi)

theorem rule_clk (deg : ℕ) (arr : P4 → P4) (lab : ℕ) (me : Dat) (O : Multiset (ℕ × Dat)) :
    (rule pr deg arr lab me O).1.clk = if pr.tend ≤ me.clk then me.clk else me.clk + 1 := by
  unfold rule; split_ifs <;> rfl

theorem clk_al {t : ℕ} {i : Fin k} (h : R.al t i) : (R.lt t i).clk = min t pr.tend := by
  induction t with
  | zero => rw [R.init]; simp [d0]
  | succ t ih =>
    rw [(R.step t i h).2, rule_clk, ih (R.al_anti _ _ h)]
    split_ifs <;> omega

theorem clk_le (t : ℕ) (i : Fin k) : (R.lt t i).clk ≤ t := by
  induction t with
  | zero => rw [R.init]; simp [d0]
  | succ t ih =>
    by_cases h : R.al (t + 1) i
    · rw [R.clk_al h]; omega
    · rw [(R.froz t i h).2]; omega

theorem clk_iff {t : ℕ} (ht : t ≤ pr.tend) (i : Fin k) : (R.lt t i).clk = t ↔ R.al t i := by
  constructor
  · intro h
    by_contra hn
    cases t with
    | zero => exact hn (R.al0 i)
    | succ t =>
      rw [(R.froz t i hn).2] at h
      have := R.clk_le t i
      omega
  · intro h; rw [R.clk_al h]; omega

theorem mem_cur {t : ℕ} (ht : t ≤ pr.tend) {i : Fin k} (hi : R.al t i) (m : ℕ × Dat) :
    m ∈ cur (R.lt t i) (R.O t i) ↔
      ∃ a, a ≠ i ∧ R.al t a ∧ R.pos t a = R.pos t i ∧ (R.lab a, R.lt t a) = m := by
  unfold cur
  rw [Multiset.mem_filter, R.hO, (R.clk_iff ht i).2 hi]
  constructor
  · rintro ⟨⟨a, h1, h2, rfl⟩, h3⟩
    exact ⟨a, h1, (R.clk_iff ht a).1 h3, h2, rfl⟩
  · rintro ⟨a, h1, h2, h3, rfl⟩
    exact ⟨⟨a, h1, h3, rfl⟩, (R.clk_iff ht a).2 h2⟩

theorem mem_Cs {t : ℕ} (ht : t ≤ pr.tend) {i : Fin k} (hi : R.al t i) (x : ℕ × MS) :
    x ∈ Cs (R.lab i) (R.lt t i) (R.O t i) ↔
      ∃ a, R.al t a ∧ R.pos t a = R.pos t i ∧ (R.lab a, (R.lt t a).st) = x := by
  unfold Cs
  rw [Finset.mem_insert, Multiset.mem_toFinset, Multiset.mem_map]
  constructor
  · rintro (rfl | ⟨m, hm, rfl⟩)
    · exact ⟨i, hi, rfl, rfl⟩
    · obtain ⟨a, -, h2, h3, rfl⟩ := (R.mem_cur ht hi m).1 hm
      exact ⟨a, h2, h3, rfl⟩
  · rintro ⟨a, h1, h2, rfl⟩
    by_cases ha : a = i
    · subst ha; left; rfl
    · right; exact ⟨_, (R.mem_cur ht hi _).2 ⟨a, ha, h1, h2, rfl⟩, rfl⟩

/-! ## One macro-step -/

/-- The first round of the macro-step `τ`. -/
abbrev T0 (τ : ℕ) : ℕ := KK * τ

theorem mn_mem {C : Finset (ℕ × MS)} (h : C.Nonempty) : ∃ m, (mn C, m) ∈ C := by
  obtain ⟨⟨l, m⟩, hx⟩ := h
  exact Nat.sInf_mem (s := {l | ∃ m, (l, m) ∈ C}) ⟨l, m, hx⟩

theorem mn_le {C : Finset (ℕ × MS)} {x : ℕ × MS} (h : x ∈ C) : mn C ≤ x.1 :=
  Nat.sInf_le ⟨x.2, h⟩

/-- The marker label of the node `v` in the macro-step `τ`. -/
def Mark (τ : ℕ) (v : V pr.s) (l : ℕ) : Prop :=
  (∃ a, R.al (T0 τ) a ∧ R.pos (T0 τ) a = v ∧ R.lab a = l) ∧
    ∀ a, R.al (T0 τ) a → R.pos (T0 τ) a = v → l ≤ R.lab a

theorem Mark.uniq {R : Run pr k} {τ : ℕ} {v : V pr.s} {l l' : ℕ} (h : R.Mark τ v l)
    (h' : R.Mark τ v l') : l = l' := by
  obtain ⟨⟨a, a1, a2, a3⟩, a4⟩ := h
  obtain ⟨⟨b, b1, b2, b3⟩, b4⟩ := h'
  have := a4 b b1 b2; have := b4 a a1 a2; omega

/-- The rule inside the program's time. -/
theorem step_core {t : ℕ} (ht : t < pr.tend) {i : Fin k} (h : R.al (t + 1) i) :
    R.pos (t + 1) i = mv R.P (R.pos t i) (core pr (R.P.dg (R.pos t i)) (R.P.rv (R.pos t i))
        (R.lab i) (R.lt t i) (R.O t i) (t % KK)).2 ∧
      R.lt (t + 1) i = { (core pr (R.P.dg (R.pos t i)) (R.P.rv (R.pos t i))
        (R.lab i) (R.lt t i) (R.O t i) (t % KK)).1 with clk := t + 1 } := by
  have hc : (R.lt t i).clk = t := (R.clk_iff ht.le i).2 (R.al_anti _ _ h)
  have h1 := R.step t i h
  unfold rule at h1
  rw [hc, ite_eq_right (by omega), ] at h1
  exact h1

theorem T0_lt {τ ρ : ℕ} (hτ : τ < pr.o8) (hρ : ρ < KK) : T0 τ + ρ < pr.tend := by
  unfold T0 Par.tend
  calc KK * τ + ρ < KK * (τ + 1) := Nat.add_lt_add_left hρ _
    _ ≤ KK * pr.o8 := Nat.mul_le_mul_left _ hτ

theorem T0_mod {τ ρ : ℕ} (hρ : ρ < KK) : (T0 τ + ρ) % KK = ρ := by
  unfold T0; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hρ]

theorem T0_div {τ ρ : ℕ} (hρ : ρ < KK) : (T0 τ + ρ) / KK = τ := by
  unfold T0; rw [Nat.mul_add_div (by norm_num), Nat.div_eq_of_lt hρ]; rfl

/-- The invariant of an agent in the round `1 + 8 j + i` of a macro-step (`j` walks done, `i`
rounds of the walk `j` done). -/
structure WInv (τ : ℕ) (i : Fin k) (j : ℕ) (r : ℕ) (t : ℕ) : Prop where
  st : (R.lt t i).st = (R.lt (T0 τ) i).st
  ml : R.P.dg (R.pos (T0 τ) i) = 4 → R.Mark τ (R.pos (T0 τ) i) (R.lt t i).ml
  mkr : (R.lt t i).mkr = true ↔ R.P.dg (R.pos (T0 τ) i) = 4 ∧ (R.lt t i).ml = R.lab i
  mpos : (R.lt t i).mkr = true → R.pos t i = R.pos (T0 τ) i
  tr : (R.lt t i).mkr = false → ∀ j' : Fin 256, j'.val < j →
    ((R.lt t i).tr j').d1.val = R.P.dg (wp R.P (R.pos (T0 τ) i) j' 1) ∧
      (R.P.dg (R.pos (T0 τ) i) = 4 → ((R.lt t i).tr j').hit = hitT R.P (R.pos (T0 τ) i) j')
  wk : (R.lt t i).mkr = false → ∀ j' : Fin 256, j'.val = j →
    R.pos t i = wp R.P (R.pos (T0 τ) i) j' (if r ≤ 4 then r else 8 - r) ∧
      (∀ m : Fin 4, m.val < r → (R.lt t i).stk m = rvo R.P (R.pos (T0 τ) i) j' m) ∧
      (2 ≤ r → ((R.lt t i).tr j').d1.val = R.P.dg (wp R.P (R.pos (T0 τ) i) j' 1)) ∧
      (5 ≤ r → R.P.dg (R.pos (T0 τ) i) = 4 →
        ((R.lt t i).tr j').hit = hitT R.P (R.pos (T0 τ) i) j')
  hm : (R.lt t i).mkr = false → j = 256 → R.pos t i = R.pos (T0 τ) i

theorem winv_zero {τ : ℕ} (hτ : τ < pr.o8) {i : Fin k} (h : R.al (T0 τ + 1) i) :
    R.WInv τ i 0 0 (T0 τ + 1) := by
  have hlt : T0 τ < pr.tend := T0_lt (ρ := 0) hτ (by norm_num)
  have h0 := R.al_anti _ _ h
  obtain ⟨h1, h2⟩ := R.step_core hlt h
  have hm : T0 τ % KK = 0 := T0_mod (ρ := 0) (by norm_num)
  rw [hm] at h1 h2
  simp only [core, ↓reduceIte, mv] at h1 h2
  have hC := fun x => R.mem_Cs hlt.le h0 x
  have hne : (Cs (R.lab i) (R.lt (T0 τ) i) (R.O (T0 τ) i)).Nonempty :=
    ⟨_, (hC _).2 ⟨i, h0, rfl, rfl⟩⟩
  have hmark : R.Mark τ (R.pos (T0 τ) i) (mn (Cs (R.lab i) (R.lt (T0 τ) i) (R.O (T0 τ) i))) := by
    constructor
    · obtain ⟨m, hm⟩ := mn_mem hne
      obtain ⟨a, a1, a2, a3⟩ := (hC _).1 hm
      exact ⟨a, a1, a2, (Prod.ext_iff.1 a3).1⟩
    · intro a a1 a2
      exact mn_le ((hC (R.lab a, (R.lt (T0 τ) a).st)).2 ⟨a, a1, a2, rfl⟩)
  constructor
  · rw [h2]; rfl
  · intro _; rw [h2]; exact hmark
  · rw [h2]; simp [r0]
  · intro _; exact h1
  · intro _ j' hj'; exact absurd hj' (Nat.not_lt_zero _)
  · intro _ j' _
    exact ⟨h1, fun m hm => absurd hm (Nat.not_lt_zero _), fun h => absurd h (by norm_num),
      fun h => absurd h (by norm_num)⟩
  · intro _ h; exact absurd h (by norm_num)

/-- The marker stays at its node. -/
theorem mark_pos {τ : ℕ} (hτ : τ < pr.o8) {a : Fin k} (_ha : R.al (T0 τ) a)
    (hd : R.P.dg (R.pos (T0 τ) a) = 4) (hm : R.Mark τ (R.pos (T0 τ) a) (R.lab a)) :
    ∀ ρ, ρ < KK → R.pos (T0 τ + ρ) a = R.pos (T0 τ) a ∧
      (1 ≤ ρ → R.al (T0 τ + ρ) a → (R.lt (T0 τ + ρ) a).mkr = true) := by
  intro ρ
  induction ρ with
  | zero => intro _; exact ⟨rfl, fun h => absurd h (by norm_num)⟩
  | succ ρ ih =>
    intro hρ
    obtain ⟨h1, h2⟩ := ih (by omega)
    by_cases hal : R.al (T0 τ + (ρ + 1)) a
    · rcases Nat.eq_zero_or_pos ρ with rfl | hpos
      · have hw := R.winv_zero hτ hal
        have hk : (R.lt (T0 τ + 1) a).mkr = true := hw.mkr.2 ⟨hd, (hw.ml hd).uniq hm⟩
        exact ⟨hw.mpos hk, fun _ _ => hk⟩
      · have hk := h2 hpos (R.al_anti _ _ hal)
        obtain ⟨g1, g2⟩ := R.step_core (T0_lt hτ (show ρ < KK by omega)) hal
        rw [T0_mod (by omega)] at g1 g2
        have hcore : core pr (R.P.dg (R.pos (T0 τ + ρ) a)) (R.P.rv (R.pos (T0 τ + ρ) a))
            (R.lab a) (R.lt (T0 τ + ρ) a) (R.O (T0 τ + ρ) a) ρ = (R.lt (T0 τ + ρ) a, none) := by
          unfold core
          have hρ' : ρ + 1 < 2050 := hρ
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hk]
        rw [hcore] at g1 g2
        exact ⟨g1.trans h1, fun _ _ => by
          rw [show T0 τ + (ρ + 1) = T0 τ + ρ + 1 by omega, g2]; exact hk⟩
    · have hf := R.froz (T0 τ + ρ) a hal
      exact ⟨hf.1.trans h1, fun _ h => absurd h hal⟩

/-- The marker is in the view exactly at its node. -/
theorem mark_seen {τ ρ : ℕ} (hτ : τ < pr.o8) (hρ : ρ < KK) {i : Fin k} {l : ℕ}
    (hd : R.P.dg (R.pos (T0 τ) i) = 4) (hm : R.Mark τ (R.pos (T0 τ) i) l) (hne : l ≠ R.lab i) :
    (∃ m ∈ R.O (T0 τ + ρ) i, m.1 = l) ↔ R.pos (T0 τ + ρ) i = R.pos (T0 τ) i := by
  obtain ⟨⟨a, a1, a2, rfl⟩, a4⟩ := hm
  have hp := (R.mark_pos hτ a1 (by rw [a2]; exact hd) (by rw [a2]; exact ⟨⟨a, a1, a2, rfl⟩, a4⟩)
    ρ hρ).1
  constructor
  · rintro ⟨m, hm, h⟩
    obtain ⟨b, -, h2, rfl⟩ := (R.hO _ _ _).1 hm
    have : b = a := R.hlab h
    subst this
    rw [← h2, hp, a2]
  · intro h
    exact ⟨_, (R.hO _ _ _).2 ⟨a, fun h' => hne (by rw [h']), by rw [hp, a2, h], rfl⟩, rfl⟩

theorem winv_step {τ j r : ℕ} (hτ : τ < pr.o8) (hj : j < 256) (hr : r < 8) {i : Fin k}
    (h : R.al (T0 τ + (1 + 8 * j + r) + 1) i) (hI : R.WInv τ i j r (T0 τ + (1 + 8 * j + r))) :
    (r < 7 → R.WInv τ i j (r + 1) (T0 τ + (1 + 8 * j + r) + 1)) ∧
      (r = 7 → R.WInv τ i (j + 1) 0 (T0 τ + (1 + 8 * j + r) + 1)) := by
  have hρ : 1 + 8 * j + r < KK := by unfold KK; omega
  obtain ⟨g1, g2⟩ := R.step_core (T0_lt hτ hρ) h
  rw [T0_mod hρ] at g1 g2
  have hseen := fun hd hne => R.mark_seen (ρ := 1 + 8 * j + r) hτ hρ (i := i) hd (hI.ml hd) hne
  have hI' := hI
  obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := hI
  generalize T0 τ + (1 + 8 * j + r) = t at *
  unfold core at g1 g2
  rw [ite_eq_right (by omega), ite_eq_right (by omega)] at g1 g2
  by_cases hk : (R.lt t i).mkr = true
  · rw [ite_eq_left hk] at g1 g2
    simp only [mv] at g1
    have hk' : (R.lt (t + 1) i).mkr = true := by rw [g2]; exact hk
    constructor <;> intro _ <;>
    exact ⟨by rw [g2]; exact i1, by rw [g2]; exact i2, by rw [g2]; exact i3,
      fun _ => by rw [g1]; exact i4 hk, fun h => absurd (hk'.symm.trans h) (by simp),
      fun h => absurd (hk'.symm.trans h) (by simp), fun h => absurd (hk'.symm.trans h) (by simp)⟩
  · have hkf : (R.lt t i).mkr = false := by simpa using hk
    rw [ite_eq_right hk] at g1 g2
    have e1 : (1 + 8 * j + r - 1) / 8 = j := by omega
    have e2 : (1 + 8 * j + r - 1) % 8 = r := by omega
    rw [e1, e2] at g1 g2
    obtain ⟨J, hJ⟩ : ∃ J : Fin 256, J = Fin.ofNat 256 j := ⟨_, rfl⟩
    have hJv : J.val = j := by rw [hJ]; exact Nat.mod_eq_of_lt hj
    rw [← hJ] at g1 g2
    obtain ⟨w1, w2, w3, w4⟩ := i6 hkf J hJv
    have i5' := i5 hkf
    have hJne : ∀ j' : Fin 256, j'.val < j → j' ≠ J := fun j' h h' => by rw [h', hJv] at h; omega
    have hJeq : ∀ j' : Fin 256, j'.val = j → j' = J := fun j' h => Fin.ext (h.trans hJv.symm)
    -- the forward steps
    have fw : ∀ (m : Fin 4) (me : Dat), me.st = (R.lt t i).st → me.ml = (R.lt t i).ml →
        me.mkr = (R.lt t i).mkr → me.stk = (R.lt t i).stk → r = m.val →
        (∀ j', j' ≠ J → me.tr j' = (R.lt t i).tr j') →
        (2 ≤ r + 1 → (me.tr J).d1.val = R.P.dg (wp R.P (R.pos (T0 τ) i) J 1)) →
        R.pos (t + 1) i = mv R.P (R.pos t i)
          (fwd (R.P.dg (R.pos t i)) (R.P.rv (R.pos t i)) J m me).2 →
        R.lt (t + 1) i = { (fwd (R.P.dg (R.pos t i)) (R.P.rv (R.pos t i)) J m me).1 with
          clk := t + 1 } →
        r < 7 → R.WInv τ i j (r + 1) (t + 1) := by
      intro m me m1 m2 m3 m4 hrm m5 m6 g1 g2 _
      have hm4 := m.isLt
      have hwp : R.pos t i = wp R.P (R.pos (T0 τ) i) J m := by rw [w1, ite_eq_left (by omega), hrm]
      have hst : (fwd (R.P.dg (R.pos t i)) (R.P.rv (R.pos t i)) J m me).1 =
          { me with stk := Function.update me.stk m (rvo R.P (R.pos (T0 τ) i) J m) } := by
        unfold fwd rvo; rw [hwp]; split_ifs <;> rfl
      have hac : (fwd (R.P.dg (R.pos t i)) (R.P.rv (R.pos t i)) J m me).2 =
          if (dig J m).val < R.P.dg (wp R.P (R.pos (T0 τ) i) J m) then some (dig J m)
            else none := by
        unfold fwd; rw [hwp]; split_ifs <;> rfl
      rw [hac, hwp, wp_fwd] at g1
      rw [hst] at g2
      have hsm : ∀ q : Fin 4, q.val < r + 1 → (R.lt (t + 1) i).stk q =
          rvo R.P (R.pos (T0 τ) i) J q := by
        intro q hq
        rw [g2]
        show Function.update me.stk m (rvo R.P (R.pos (T0 τ) i) J m) q = _
        by_cases hqm : q = m
        · subst hqm; simp
        · rw [Function.update_of_ne hqm, m4]
          exact w2 q (by have : q.val ≠ m.val := fun h => hqm (Fin.ext h)
                         omega)
      refine ⟨by rw [g2]; exact m1.trans i1, by rw [g2]; simpa only [m2] using i2,
        by rw [g2]; simpa only [m2, m3] using i3, fun h => ?_, fun _ j' hj' => ?_,
        fun _ j' hj' => ?_, fun _ h => absurd h (by omega)⟩
      · rw [g2] at h; exact absurd (m3.symm.trans h) hk
      · rw [g2]; simp only [m5 j' (hJne j' hj')]; exact i5' j' hj'
      · obtain rfl := hJeq j' hj'
        exact ⟨by rw [g1, ite_eq_left (by omega), hrm], hsm, fun h => by rw [g2]; exact m6 h,
          fun h => absurd h (by omega)⟩
    -- the backward steps
    have bw : ∀ (m : Fin 4), r + m.val = 7 → 5 ≤ r →
        R.pos (t + 1) i = mv R.P (R.pos t i) ((R.lt t i).stk m) →
        R.lt (t + 1) i = { R.lt t i with clk := t + 1 } →
        (r < 7 → R.WInv τ i j (r + 1) (t + 1)) ∧ (r = 7 → R.WInv τ i (j + 1) 0 (t + 1)) := by
      intro m hrm h5 b1 b2
      have hm4 := m.isLt
      have hwp : R.pos t i = wp R.P (R.pos (T0 τ) i) J (m.val + 1) := by
        rw [w1, ite_eq_right (by omega)]; congr 1; omega
      rw [w2 m (by omega), hwp, wp_back] at b1
      constructor
      · intro h7
        refine ⟨by rw [b2]; exact i1, by rw [b2]; exact i2, by rw [b2]; exact i3,
          fun h => ?_, fun _ j' hj' => by rw [b2]; exact i5' j' hj',
          fun _ j' hj' => ?_, fun _ h => absurd h (by omega)⟩
        · rw [b2] at h; exact absurd h hk
        · obtain rfl := hJeq j' hj'
          exact ⟨by rw [b1, ite_eq_right (by omega)]; congr 1; omega,
            fun q hq => by rw [b2]; exact w2 q (by omega),
            fun _ => by rw [b2]; exact w3 (by omega), fun _ => by rw [b2]; exact w4 h5⟩
      · intro h7
        have hm0 : m.val = 0 := by omega
        rw [hm0] at b1
        refine ⟨by rw [b2]; exact i1, by rw [b2]; exact i2, by rw [b2]; exact i3,
          fun h => ?_, fun _ j' hj' => ?_,
          fun _ j' hj' => ⟨b1, fun q hq => absurd hq (Nat.not_lt_zero _),
            fun h => absurd h (by norm_num), fun h => absurd h (by norm_num)⟩, fun _ _ => b1⟩
        · rw [b2] at h; exact absurd h hk
        · rw [b2]
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj' with h | h
          · exact i5' j' h
          · obtain rfl := hJeq j' h
            exact ⟨w3 (by omega), w4 h5⟩
    interval_cases r
    · exact ⟨fw 0 _ rfl rfl rfl rfl rfl (fun _ _ => rfl) (fun h => absurd h (by norm_num)) g1 g2,
        fun h => absurd h (by norm_num)⟩
    · refine ⟨fw 1 { R.lt t i with tr := Function.update (R.lt t i).tr J (Obs.mk
        (Fin.ofNat 5 (R.P.dg (R.pos t i))) ((R.lt t i).tr J).hit) } rfl rfl rfl rfl rfl ?_ ?_ g1 g2,
        fun h => absurd h (by norm_num)⟩
      · intro j' hj'; exact Function.update_of_ne hj' _ _
      · intro _
        simp only [Function.update_self]
        have hle := R.P.dg_le (R.pos t i)
        rw [w1] at hle ⊢
        exact Nat.mod_eq_of_lt (by simpa using Nat.lt_succ_of_le hle)
    · exact ⟨fw 2 _ rfl rfl rfl rfl rfl (fun _ _ => rfl) (fun _ => w3 le_rfl) g1 g2,
        fun h => absurd h (by norm_num)⟩
    · exact ⟨fw 3 _ rfl rfl rfl rfl rfl (fun _ _ => rfl) (fun _ => w3 (by norm_num)) g1 g2,
        fun h => absurd h (by norm_num)⟩
    · refine ⟨fun _ => ?_, fun h => absurd h (by norm_num)⟩
      simp only [wstep] at g1 g2
      have hwp : R.pos t i = wp R.P (R.pos (T0 τ) i) J (3 + 1) := by rw [w1]; rfl
      rw [w2 3 (by decide), hwp] at g1
      have g1' := g1.trans (wp_back R.P (R.pos (T0 τ) i) J 3)
      refine ⟨by rw [g2]; exact i1, by rw [g2]; exact i2, by rw [g2]; exact i3,
          fun h => ?_, fun _ j' hj' => ?_, fun _ j' hj' => ?_, fun _ h => absurd h (by omega)⟩
      · rw [g2] at h; exact absurd h hk
      · rw [g2]; simp only [Function.update_of_ne (hJne j' hj')]; exact i5' j' hj'
      · obtain rfl := hJeq j' hj'
        refine ⟨g1', fun q _ => by rw [g2]; exact w2 q q.isLt, fun _ => ?_, fun _ hd => ?_⟩
        · rw [g2]; simp only [Function.update_self]; exact w3 (by norm_num)
        · rw [g2]; simp only [Function.update_self]
          have hs := hseen hd (fun h => hk (i3.2 ⟨hd, h⟩))
          unfold hitT
          have hfun : (R.lt t i).stk = fun m : Fin 4 => rvo R.P (R.pos (T0 τ) i) j' m := by
            funext q; exact w2 q q.isLt
          rw [hfun, propext hs, w1]; rfl
    · exact bw 2 rfl le_rfl g1 g2
    · exact bw 1 rfl (by norm_num) g1 g2
    · exact bw 0 rfl (by norm_num) g1 g2

theorem winv_all {τ : ℕ} (hτ : τ < pr.o8) {i : Fin k} : ∀ j r, j ≤ 256 → r < 8 → (j = 256 → r = 0) →
    R.al (T0 τ + (1 + 8 * j + r)) i → R.WInv τ i j r (T0 τ + (1 + 8 * j + r)) := by
  intro j
  induction j with
  | zero =>
    intro r
    induction r with
    | zero => intro _ _ _ h; exact R.winv_zero hτ h
    | succ r ih =>
      intro h1 h2 _ h
      exact (R.winv_step hτ (by norm_num) (by omega) h
        (ih h1 (by omega) (by norm_num) (R.al_anti _ _ h))).1 (by omega)
  | succ j ihj =>
    intro r
    induction r with
    | zero =>
      intro h1 _ _ h
      have e : T0 τ + (1 + 8 * (j + 1) + 0) = T0 τ + (1 + 8 * j + 7) + 1 := by ring
      rw [e] at h ⊢
      exact (R.winv_step hτ (by omega) (by norm_num) h
        (ihj 7 (by omega) (by norm_num) (by omega) (R.al_anti _ _ h))).2 rfl
    | succ r ih =>
      intro h1 h2 h3 h
      exact (R.winv_step hτ (by omega) (by omega) h
        (ih h1 (by omega) (by omega) (R.al_anti _ _ h))).1 (by omega)

/-- **The end of the exploration**: every live agent is back, its state unchanged; its records are
right unless it is the marker of a node of degree four. -/
theorem explored {τ : ℕ} (hτ : τ < pr.o8) {i : Fin k} (h : R.al (T0 τ + 2049) i) :
    R.pos (T0 τ + 2049) i = R.pos (T0 τ) i ∧ (R.lt (T0 τ + 2049) i).st = (R.lt (T0 τ) i).st ∧
      ((R.lt (T0 τ + 2049) i).mkr = false → Good R.P (R.lt (T0 τ + 2049) i).tr (R.pos (T0 τ) i)) ∧
      ((R.lt (T0 τ + 2049) i).mkr = true → R.P.dg (R.pos (T0 τ) i) = 4 ∧
        R.Mark τ (R.pos (T0 τ) i) (R.lab i)) := by
  have hI := R.winv_all hτ 256 0 le_rfl (by norm_num) (fun _ => rfl) h
  refine ⟨?_, hI.st, fun hk j => hI.tr hk j j.isLt, fun hk => ?_⟩
  · by_cases hk : (R.lt (T0 τ + 2049) i).mkr = true
    · exact hI.mpos hk
    · exact hI.hm (by simpa using hk) rfl
  · obtain ⟨h1, h2⟩ := hI.mkr.1 hk
    exact ⟨h1, h2 ▸ hI.ml h1⟩

/-- **One macro-step**: a live agent decides with the labels and states of all the agents at its
node that are live in the last round, and with right records when its node is on the border or
when it is not alone. -/
theorem macro_step {τ : ℕ} (hτ : τ < pr.o8) {i : Fin k} (h : R.al (T0 (τ + 1)) i) :
    ∃ C J, (∀ x, x ∈ C ↔ ∃ a, R.al (T0 τ + 2049) a ∧ R.pos (T0 τ) a = R.pos (T0 τ) i ∧
        (R.lab a, (R.lt (T0 τ) a).st) = x) ∧
      ((R.P.dg (R.pos (T0 τ) i) ≠ 4 ∨ ∃ a, a ≠ i ∧ R.al (T0 τ + 2049) a ∧
        R.pos (T0 τ) a = R.pos (T0 τ) i) → Good R.P J (R.pos (T0 τ) i)) ∧
      R.pos (T0 (τ + 1)) i = mv R.P (R.pos (T0 τ) i)
        (dec pr τ (R.P.dg (R.pos (T0 τ) i)) (R.P.rv (R.pos (T0 τ) i)) (R.lab i)
          (R.lt (T0 τ) i).st C J).2 ∧
      (R.lt (T0 (τ + 1)) i).st = (dec pr τ (R.P.dg (R.pos (T0 τ) i)) (R.P.rv (R.pos (T0 τ) i))
        (R.lab i) (R.lt (T0 τ) i).st C J).1 := by
  have e : T0 (τ + 1) = T0 τ + 2049 + 1 := by unfold T0; ring
  rw [e] at h ⊢
  have ha := R.al_anti _ _ h
  have hlt : T0 τ + 2049 < pr.tend := T0_lt hτ (by norm_num)
  obtain ⟨g1, g2⟩ := R.step_core hlt h
  rw [T0_mod (by norm_num)] at g1 g2
  simp only [core, (R.clk_iff hlt.le i).2 ha, T0_div (show 2049 < KK by norm_num)] at g1 g2
  rw [ite_eq_right (by norm_num), ite_eq_left trivial] at g1 g2
  obtain ⟨e1, e2, e3, e4⟩ := R.explored hτ ha
  rw [e1, e2] at g1 g2
  refine ⟨Cs (R.lab i) (R.lt (T0 τ + 2049) i) (R.O (T0 τ + 2049) i),
    Js (R.lt (T0 τ + 2049) i) (R.O (T0 τ + 2049) i), ?_, ?_, g1, by rw [g2]⟩
  · intro x
    rw [R.mem_Cs hlt.le ha]
    constructor
    · rintro ⟨a, a1, a2, a3⟩
      obtain ⟨b1, b2, -⟩ := R.explored hτ a1
      exact ⟨a, a1, by rw [← b1, a2, e1], by rw [← b2]; exact a3⟩
    · rintro ⟨a, a1, a2, a3⟩
      obtain ⟨b1, b2, -⟩ := R.explored hτ a1
      exact ⟨a, a1, by rw [b1, a2, e1], by rw [b2]; exact a3⟩
  · intro hc
    unfold Js
    split_ifs with h1 h2
    · exact e3 h1
    · obtain ⟨b1, b2⟩ := h2.choose_spec
      obtain ⟨a, -, a2, a3, a4⟩ := (R.mem_cur hlt.le ha _).1 b1
      rw [← a4] at b2 ⊢
      obtain ⟨c1, -, c3, -⟩ := R.explored hτ a2
      have := c3 b2
      rwa [show R.pos (T0 τ) a = R.pos (T0 τ) i by rw [← c1, a3, e1]] at this
    · exfalso
      have hk : (R.lt (T0 τ + 2049) i).mkr = true := by simpa using h1
      obtain ⟨d1, d2⟩ := e4 hk
      rcases hc with hc | ⟨a, hai, a1, a2⟩
      · exact hc d1
      · apply h2
        obtain ⟨c1, -, -, c4⟩ := R.explored hτ a1
        refine ⟨_, (R.mem_cur hlt.le ha _).2 ⟨a, hai, a1, by rw [c1, a2, e1], rfl⟩, ?_⟩
        by_contra hk'
        have hk'' : (R.lt (T0 τ + 2049) a).mkr = true := by simpa using hk'
        have := (c4 hk'').2
        rw [a2] at this
        exact hai (R.hlab (this.uniq d2))

end Run

end MobilityMatters.Survey.Dispersion.CrashGridSqrt

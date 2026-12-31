module

public import MobilityMatters.Survey.Dispersion.CrashGridSqrt.Explore

@[expose] public section

/-!
# Crash-tolerant dispersion on unoriented square grids: the run of decisions

Helper file of hub task 6075 (row `obligation_Banerjee2024UnorientedGrids_crash_grid_0` of the
variant `crash_grid`; the row and all declared deviations are in `Rows/CrashGrid.lean`).  The
algorithm is **not** that of the source ([Banerjee2024UnorientedGrids] Alg. 3, pp. 13-14):
it is an own algorithm with the bounds of its Theorem 12 (p. 17), for at most one crash.

| source | Lean name | status |
|---|---|---|
| the run seen at the ends of the long steps (own) | `MRun`, `Run.toM` | PROVED |
| the border step, the step into a column, the straight step (own) | `ringP_spec`, `inwP_spec`, `strP_spec` | PROVED |
| of two consecutive intervals one is free of crashes (own) | `MRun.cf_or` | PROVED |

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.Dispersion.CrashGridSqrt

open Classical
open MobilityMatters.Graphs.AgentsRound

/-! ## What right records say -/

section good
variable {s : ℕ} {P : GP s} {J : Fin 256 → Obs} {v : V s}

theorem dig_wj (p : P4) : dig (wj p) 0 = p := by
  apply Fin.ext; simp [dig, wj]

theorem Good.d1 (hJ : Good P J v) (p : P4) : (J (wj p)).d1.val = P.dg (P.nb v p) := by
  rw [(hJ (wj p)).1]; simp only [wp, dig_wj]

theorem nextI_iff (hJ : Good P J v) (e : Option P4) (p : P4) :
    NextI (P.dg v) J e p ↔ IsNext P v e p := by
  unfold NextI IsNext; simp only [hJ.d1]

/-- **The border step** made with right records. -/
theorem ringP_spec (hJ : Good P J v) (m : MS) :
    mv P v (ringP (P.dg v) (P.rv v) J m).2 = (rs P (v, m.e)).1 ∧
      (ringP (P.dg v) (P.rv v) J m).1 = { m with e := (rs P (v, m.e)).2 } := by
  unfold ringP
  split_ifs with h
  · have h1 := (nextI_iff hJ _ _).1 h.choose_spec
    rw [rs_of_next h1]; exact ⟨rfl, rfl⟩
  · have : rs P (v, m.e) = (v, m.e) := by
      unfold rs
      exact dite_eq_right (fun ⟨p, hp⟩ => h ⟨p, (nextI_iff hJ _ _).2 hp⟩)
    rw [this]; exact ⟨rfl, rfl⟩

/-- **The step into a column** made with right records. -/
theorem inwP_spec (hJ : Good P J v) (m : MS) {w : V s} (hw : Ad v w) (hd : P.dg w = 4) :
    ∃ p : P4, p.val < P.dg v ∧ P.dg (P.nb v p) = 4 ∧
      inwP (P.dg v) (P.rv v) J m = goP (P.rv v) m p := by
  obtain ⟨q, hq, rfl⟩ := (P.ad_iff _ _).1 hw
  have h : ∃ p : P4, p.val < P.dg v ∧ (J (wj p)).d1.val = 4 := ⟨q, hq, by rw [hJ.d1]; exact hd⟩
  refine ⟨h.choose, h.choose_spec.1, by rw [← hJ.d1]; exact h.choose_spec.2, ?_⟩
  unfold inwP; exact dite_eq_left h

theorem exists_dig (a b c d : P4) : ∃ j : Fin 256, dig j 0 = a ∧ dig j 1 = b ∧ dig j 2 = c ∧
    dig j 3 = d := by
  refine ⟨⟨a.val + 4 * b.val + 16 * c.val + 64 * d.val, by omega⟩, ?_, ?_, ?_, ?_⟩ <;>
    apply Fin.ext <;> simp only [dig] <;> omega

theorem hit_square {j : Fin 256} {q : P4} (h : hitT P v j = some q) :
    (dig j 0).val < P.dg v ∧ ∃ w2, Ad (P.nb v (dig j 0)) w2 ∧ Ad w2 (P.nb v q) ∧
      Ad (P.nb v q) v ∧ w2 ≠ v ∧ P.nb v q ≠ P.nb v (dig j 0) := by
  unfold hitT hitS at h
  split_ifs at h with hc
  obtain ⟨c0, c1, c2, d0, d1, d2, hv⟩ := hc
  have val : ∀ m, rvo P v j m ≠ none → (dig j m).val < P.dg (wp P v j m) := by
    intro m hm; unfold rvo at hm; split_ifs at hm with h'
    · exact h'
    · exact absurd rfl hm
  have ev : ∀ m, (dig j m).val < P.dg (wp P v j m) →
      rvo P v j m = some (P.rv (wp P v j m) (dig j m)) := by
    intro m hm; unfold rvo; exact ite_eq_left hm
  have v0 := val 0 c0
  have v1 := val 1 c1
  have v2 := val 2 c2
  have v3 : (dig j 3).val < P.dg (wp P v j 3) := by
    apply val; intro h0
    have h' : rvo P v j 3 = some q := h
    rw [h0] at h'; exact absurd h' (by simp)
  have hq : P.rv (wp P v j 3) (dig j 3) = q := by
    have h' : rvo P v j 3 = some q := h
    rw [ev 3 v3] at h'; exact Option.some.inj h'
  have nq : P.nb v q = wp P v j 3 := by
    have := P.nb_rv v3
    rw [hq] at this
    have hv' : P.nb (wp P v j 3) (dig j 3) = v := hv
    rwa [hv'] at this
  have nob : ∀ m, (dig j m).val < P.dg (wp P v j m) →
      (dig j (m + 1)).val < P.dg (wp P v j (m + 1)) →
      rvo P v j m ≠ some (dig j (m + 1)) → wp P v j (m + 1 + 1) ≠ wp P v j m := by
    intro m h1 h2 h3 h4
    apply h3
    rw [ev m h1]
    congr 1
    refine P.nb_inj (v := wp P v j (m + 1)) (P.rv_lt h1) h2 ?_
    exact (P.nb_rv h1).trans h4.symm
  refine ⟨v0, wp P v j 2, P.ad_nb v1, by rw [nq]; exact P.ad_nb v2, ?_, nob 0 v0 v1 d0, ?_⟩
  · rw [nq]; have := P.ad_nb v3; rwa [show P.nb (wp P v j 3) (dig j 3) = v from hv] at this
  · rw [nq]; exact nob 1 v1 v2 d1

theorem square_hit {p q : P4} (hp : p.val < P.dg v) (hq : q.val < P.dg v) {w2 : V s}
    (h1 : Ad (P.nb v p) w2) (h2 : Ad w2 (P.nb v q)) (h02 : w2 ≠ v)
    (h13 : P.nb v q ≠ P.nb v p) : ∃ j, dig j 0 = p ∧ hitT P v j = some q := by
  obtain ⟨b, hb, eb⟩ := (P.ad_iff _ _).1 h1
  obtain ⟨c, hc, ec⟩ := (P.ad_iff _ _).1 h2
  obtain ⟨j, j0, j1, j2, j3⟩ := exists_dig p b c (P.rv v q)
  have w1 : wp P v j 1 = P.nb v p := by simp only [wp, j0]
  have w2' : wp P v j 2 = w2 := by
    show P.nb (wp P v j 1) (dig j 1) = w2; rw [w1, j1]; exact eb
  have w3 : wp P v j 3 = P.nb v q := by
    show P.nb (wp P v j 2) (dig j 2) = _; rw [w2', j2]; exact ec
  have w4 : wp P v j 4 = v := by
    show P.nb (wp P v j 3) (dig j 3) = _; rw [w3, j3]; exact P.nb_rv hq
  have r0 : rvo P v j 0 = some (P.rv v p) := by
    unfold rvo; simp only [wp, j0]; exact ite_eq_left hp
  have r1 : rvo P v j 1 = some (P.rv (P.nb v p) b) := by
    unfold rvo; rw [w1, j1]; exact ite_eq_left hb
  have r2 : rvo P v j 2 = some (P.rv w2 c) := by
    unfold rvo; rw [w2', j2]; exact ite_eq_left hc
  have r3 : rvo P v j 3 = some q := by
    unfold rvo; rw [w3, j3, ite_eq_left (P.rv_lt hq)]
    congr 1
    refine P.nb_inj (v := v) ?_ hq ?_
    · have := P.rv_lt (P.rv_lt hq); rwa [P.nb_rv hq] at this
    · have := P.nb_rv (P.rv_lt hq); rwa [P.nb_rv hq] at this
  refine ⟨j, j0, ?_⟩
  unfold hitT hitS
  rw [ite_eq_left]
  · exact r3
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, w4⟩
    · show rvo P v j 0 ≠ none; rw [r0]; simp
    · show rvo P v j 1 ≠ none; rw [r1]; simp
    · show rvo P v j 2 ≠ none; rw [r2]; simp
    · show rvo P v j 0 ≠ _
      rw [r0, j1]; intro h; apply h02
      rw [← eb, ← Option.some.inj h]; exact P.nb_rv hp
    · show rvo P v j 1 ≠ _
      rw [r1, j2]; intro h; apply h13
      rw [← ec, ← Option.some.inj h, ← eb]; exact P.nb_rv hb
    · show rvo P v j 2 ≠ _
      rw [r2, j3]; intro h; apply h02
      have := P.nb_rv hc
      rw [Option.some.inj h, ec, P.nb_rv hq] at this
      exact this.symm

/-- **The straight step** made with right records. -/
theorem strP_spec (hJ : Good P J v) (hv : P.dg v = 4) (m : MS) {e : P4} (he : m.e = some e) :
    ∃ q : P4, q.val < P.dg v ∧
      (P.nb v q).1.val + (P.nb v e).1.val = 2 * v.1.val ∧
      (P.nb v q).2.val + (P.nb v e).2.val = 2 * v.2.val ∧
      strP (P.rv v) J m = goP (P.rv v) m q := by
  have hval : ∀ q : P4, q.val < P.dg v := fun q => by rw [hv]; exact q.isLt
  have hne : ∀ {a b : P4}, a ≠ b → P.nb v a ≠ P.nb v b :=
    fun h h' => h (P.nb_inj (hval _) (hval _) h')
  have hex : ∃ q : P4, q ≠ e ∧ ∀ j, dig j 0 = e → (J j).hit ≠ some q := by
    obtain ⟨q, -, q1, q2⟩ := P.exists_opp hv (P.ad_nb (hval e))
    refine ⟨q, ?_, ?_⟩
    · rintro rfl
      have := P.ad_nb (hval q)
      unfold Ad at this; omega
    · intro j hj hh
      rw [(hJ j).2 hv] at hh
      obtain ⟨-, w2, a1, a2, a3, a4, a5⟩ := hit_square hh
      rw [hj] at a1 a5
      exact GP.square_perp (P.ad_nb (hval e)) a1 a2 a3 a4 a5 ⟨by omega, by omega⟩
  obtain ⟨c1, c2⟩ := hex.choose_spec
  refine ⟨hex.choose, hval _, ?_⟩
  rw [← and_assoc]
  constructor
  · by_contra hcon
    obtain ⟨w2, a1, a2, a3⟩ := GP.perp_square (P.ad_nb (hval e)) (P.ad_nb (hval hex.choose))
      (hne c1) (by intro h; apply hcon; omega)
    obtain ⟨j, j0, j1⟩ := square_hit (hval e) (hval _) a1 a2 a3 (hne c1)
    exact c2 j j0 (by rw [(hJ j).2 hv]; exact j1)
  · unfold strP oppI
    rw [he]; simp only; rw [dite_eq_left hex]

end good

/-! ## The run between macro-steps -/

/-- **A run read once per macro-step.**  `A τ i`: the agent `i` is live at the start of the
macro-step `τ`; `A' τ i`: in its last round. -/
structure MRun (pr : Par) (k : ℕ) where
  P : GP pr.s
  lab : Fin k → ℕ
  hlab : Function.Injective lab
  h : ℕ → Fin k → V pr.s
  σ : ℕ → Fin k → MS
  A : ℕ → Fin k → Prop
  A' : ℕ → Fin k → Prop
  A0 : ∀ i, A 0 i
  AA : ∀ τ i, A' τ i → A τ i
  AS : ∀ τ i, A (τ + 1) i → A' τ i
  one : ∀ τ τ' i j, ¬ A τ i → ¬ A τ' j → i = j
  init : ∀ i, σ 0 i = ⟨.I, 0, none, 0⟩
  step : ∀ τ i, τ < pr.o8 → A (τ + 1) i →
    ∃ C J, (∀ x, x ∈ C ↔ ∃ a, A' τ a ∧ h τ a = h τ i ∧ (lab a, σ τ a) = x) ∧
      ((P.dg (h τ i) ≠ 4 ∨ ∃ a, a ≠ i ∧ A' τ a ∧ h τ a = h τ i) → Good P J (h τ i)) ∧
      h (τ + 1) i = mv P (h τ i)
        (dec pr τ (P.dg (h τ i)) (P.rv (h τ i)) (lab i) (σ τ i) C J).2 ∧
      σ (τ + 1) i = (dec pr τ (P.dg (h τ i)) (P.rv (h τ i)) (lab i) (σ τ i) C J).1

/-- The macro-run of a run. -/
def Run.toM {pr : Par} {k : ℕ} (R : Run pr k) : MRun pr k where
  P := R.P
  lab := R.lab
  hlab := R.hlab
  h := fun τ => R.pos (Run.T0 τ)
  σ := fun τ i => (R.lt (Run.T0 τ) i).st
  A := fun τ => R.al (Run.T0 τ)
  A' := fun τ => R.al (Run.T0 τ + 2049)
  A0 := R.al0
  AA := fun τ i h => R.al_mono (Nat.le_add_right _ _) h
  AS := fun τ i h => R.al_mono (by show 2050 * τ + 2049 ≤ 2050 * (τ + 1); omega) h
  one := fun τ τ' i j h h' => R.one _ _ i j h h'
  init := fun i => by show (R.lt 0 i).st = _; rw [R.init]; rfl
  step := fun τ i hτ h => R.macro_step hτ h

namespace MRun
variable {pr : Par} {k : ℕ} (M : MRun pr k)

theorem A_mono {a b : ℕ} (hab : a ≤ b) {i : Fin k} (h : M.A b i) : M.A a i := by
  induction b, hab using Nat.le_induction with
  | base => exact h
  | succ b _ ih => exact ih (M.AA _ _ (M.AS _ _ h))

/-- The macro-steps from `a` to `b` are free of crashes. -/
def CF (a b : ℕ) : Prop := ∀ i, M.A a i → M.A b i

/-- **At most one crash**: of two consecutive intervals one is free of crashes. -/
theorem cf_or {a b c : ℕ} : M.CF a b ∨ M.CF b c := by
  by_contra h
  rw [not_or] at h
  obtain ⟨h1, h2⟩ := h
  unfold CF at h1 h2
  push Not at h1 h2
  obtain ⟨i, i1, i2⟩ := h1
  obtain ⟨j, j1, j2⟩ := h2
  exact i2 (M.one _ _ i j i2 j2 ▸ j1)

theorem cf_sub {a b c d : ℕ} (h : M.CF a b) (hac : a ≤ c) (hdb : d ≤ b) : M.CF c d :=
  fun _ hi => M.A_mono hdb (h _ (M.A_mono hac hi))

end MRun

end MobilityMatters.Survey.Dispersion.CrashGridSqrt

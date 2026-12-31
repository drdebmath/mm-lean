module

public import MobilityMatters.Survey.Dispersion.CrashGridSqrt.Gather

@[expose] public section

/-!
# Crash-tolerant dispersion on unoriented square grids: sweep and placement

Helper file of hub task 6075 (row `obligation_Banerjee2024UnorientedGrids_crash_grid_0` of the
variant `crash_grid`; the row and all declared deviations are in `Rows/CrashGrid.lean`).  The
algorithm is **not** that of the source ([Banerjee2024UnorientedGrids] Alg. 3, pp. 13-14):
it is an own algorithm with the bounds of its Theorem 12 (p. 17), for at most one crash.

| source | Lean name | status |
|---|---|---|
| ranks in a common view are different (own) | `MRun.r_inj`, `MRun.r_surj` | PROVED |
| the sweep empties the inner nodes (own) | `MRun.sweep_end` | PROVED |
| the fill puts the robots on different nodes (own) | `MRun.fill` | PROVED |
| dispersion at the end of the program ([Banerjee2024UnorientedGrids] Def. 2 p. 5, without termination) | `MRun.placed` | PROVED |

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.Dispersion.CrashGridSqrt

open Classical
open MobilityMatters.Graphs.AgentsRound

/-! ## Which decision is taken when -/

section times
variable (pr : Par) (d : ℕ) (arr : P4 → P4) (lab : ℕ) (me : MS) (C : Finset (ℕ × MS))
  (J : Fin 256 → Obs)

theorem dec_D1 : dec pr pr.o1 d arr lab me C J = dD1 pr lab me C := by
  unfold dec
  rw [ite_eq_right (by unfold Par.o1; omega), ite_eq_right (by omega), ite_eq_left (by omega)]

theorem dec_W1 {u : ℕ} (hu : u < Nb pr.s) :
    dec pr (pr.o1 + 1 + u) d arr lab me C J = dW d arr me J := by
  unfold dec
  rw [ite_eq_right (by unfold Par.o1; omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by unfold Par.o3; omega)]

theorem dec_S {u : ℕ} (hu : u < pr.s) :
    dec pr (pr.o3 + u) d arr lab me C J = dS d arr me C J := by
  have e3 : pr.o3 = pr.o1 + 1 + Nb pr.s := rfl
  have e4 : pr.o4 = pr.o3 + pr.s := rfl
  have e1 : pr.o1 = pr.o0 + pr.gl := rfl
  unfold dec
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega)]

theorem dec_D2 : dec pr pr.o5 d arr lab me C J = dD2 pr lab me C := by
  have e3 : pr.o3 = pr.o1 + 1 + Nb pr.s := rfl
  have e4 : pr.o4 = pr.o3 + pr.s := rfl
  have e1 : pr.o1 = pr.o0 + pr.gl := rfl
  have e5 : pr.o5 = pr.o4 + pr.gl := rfl
  unfold dec
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]

theorem dec_W2 {u : ℕ} (hu : u < Nb pr.s) :
    dec pr (pr.o5 + 1 + u) d arr lab me C J = dW d arr me J := by
  have e3 : pr.o3 = pr.o1 + 1 + Nb pr.s := rfl
  have e4 : pr.o4 = pr.o3 + pr.s := rfl
  have e1 : pr.o1 = pr.o0 + pr.gl := rfl
  have e5 : pr.o5 = pr.o4 + pr.gl := rfl
  have e7 : pr.o7 = pr.o5 + 1 + Nb pr.s := rfl
  unfold dec
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega)]

theorem dec_F (u : ℕ) : dec pr (pr.o7 + u) d arr lab me C J = dF d arr lab me C J := by
  have e3 : pr.o3 = pr.o1 + 1 + Nb pr.s := rfl
  have e4 : pr.o4 = pr.o3 + pr.s := rfl
  have e1 : pr.o1 = pr.o0 + pr.gl := rfl
  have e5 : pr.o5 = pr.o4 + pr.gl := rfl
  have e7 : pr.o7 = pr.o5 + 1 + Nb pr.s := rfl
  unfold dec
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega)]

end times

/-! ## One step in a column -/

/-- An agent at `v` with entry port `e` has come from `w`. -/
def From {s : ℕ} (P : GP s) (v w : V s) (e : Option P4) : Prop :=
  ∃ p : P4, e = some p ∧ p.val < P.dg v ∧ P.nb v p = w

theorem goP_from {s : ℕ} {P : GP s} {v : V s} {p : P4} (hp : p.val < P.dg v) (m : MS) :
    mv P v (goP (P.rv v) m p).2 = P.nb v p ∧
      ∃ e, (goP (P.rv v) m p).1 = { m with e := e } ∧ From P (P.nb v p) v e :=
  ⟨rfl, _, rfl, _, rfl, P.rv_lt hp, P.nb_rv hp⟩

theorem str_col {s : ℕ} {P : GP s} {x : V s × Option P4} {L : ℕ → ℕ → V s} (hL : Chart P x L)
    {t j : ℕ} (ht : t + 2 < s) (h0 : 0 < j) (hj : j + 1 < s) {J : Fin 256 → Obs}
    (hJ : Good P J (L (t + 1) j)) (m : MS) (hm : From P (L (t + 1) j) (L t j) m.e) :
    mv P (L (t + 1) j) (strP (P.rv (L (t + 1) j)) J m).2 = L (t + 2) j ∧
      ∃ e, (strP (P.rv (L (t + 1) j)) J m).1 = { m with e := e } ∧
        From P (L (t + 2) j) (L (t + 1) j) e := by
  obtain ⟨p, p1, p2, p3⟩ := hm
  have hd : P.dg (L (t + 1) j) = 4 := (hL.deg _ _ (by omega) (by omega)).2 (by omega)
  obtain ⟨q, q1, q2, q3, q4⟩ := strP_spec hJ hd m p1
  rw [p3] at q2 q3
  have hw := hL.opp t j _ ht (by omega) q2 q3
  rw [q4, ← hw]
  exact goP_from q1 m

theorem inw_col {s : ℕ} {P : GP s} {x : V s × Option P4} {L : ℕ → ℕ → V s} (hL : Chart P x L)
    {j : ℕ} (h0 : 0 < j) (hj : j + 1 < s) {J : Fin 256 → Obs}
    (hJ : Good P J (L 0 j)) (m : MS) :
    mv P (L 0 j) (inwP (P.dg (L 0 j)) (P.rv (L 0 j)) J m).2 = L 1 j ∧
      ∃ e, (inwP (P.dg (L 0 j)) (P.rv (L 0 j)) J m).1 = { m with e := e } ∧
        From P (L 1 j) (L 0 j) e := by
  obtain ⟨p, p1, p2, p3⟩ := inwP_spec hJ m (hL.ad 0 j (by omega) (by omega))
    ((hL.deg 1 j (by omega) (by omega)).2 (by omega))
  have hw := hL.inw j _ h0 hj (P.ad_nb p1) p2
  rw [p3, ← hw]
  exact goP_from p1 m

namespace MRun
variable {pr : Par} {k : ℕ} (M : MRun pr k)

theorem isG0 : M.IsG pr.o0 := by
  have e3 : pr.o3 = pr.o1 + 1 + Nb pr.s := rfl
  have e4 : pr.o4 = pr.o3 + pr.s := rfl
  have e1 : pr.o1 = pr.o0 + pr.gl := rfl
  have e5 : pr.o5 = pr.o4 + pr.gl := rfl
  have e7 : pr.o7 = pr.o5 + 1 + Nb pr.s := rfl
  have e8 : pr.o8 = pr.o7 + pr.s := rfl
  refine ⟨by omega, fun u hu d arr lab me C J => ?_⟩
  unfold dec
  rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem isG4 : M.IsG pr.o4 := by
  have e3 : pr.o3 = pr.o1 + 1 + Nb pr.s := rfl
  have e4 : pr.o4 = pr.o3 + pr.s := rfl
  have e1 : pr.o1 = pr.o0 + pr.gl := rfl
  have e5 : pr.o5 = pr.o4 + pr.gl := rfl
  have e7 : pr.o7 = pr.o5 + 1 + Nb pr.s := rfl
  have e8 : pr.o8 = pr.o7 + pr.s := rfl
  refine ⟨by omega, fun u hu d arr lab me C J => ?_⟩
  unfold dec
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

/-! ## Ranks -/

/-- The live movers at `w` in the macro-step `τ`. -/
noncomputable def F (τ : ℕ) (w : V pr.s) : Finset (Fin k) :=
  Finset.univ.filter fun a => M.A' τ a ∧ M.h τ a = w ∧ (M.σ τ a).kd = .Mv

/-- The rank of `i` among them. -/
noncomputable def r (τ : ℕ) (w : V pr.s) (i : Fin k) : ℕ :=
  ((M.F τ w).filter fun a => M.lab a < M.lab i).card

theorem mem_F {τ : ℕ} {w : V pr.s} {a : Fin k} :
    a ∈ M.F τ w ↔ M.A' τ a ∧ M.h τ a = w ∧ (M.σ τ a).kd = .Mv := by simp [F]

theorem pair_inj (τ : ℕ) : Function.Injective fun a => (M.lab a, M.σ τ a) :=
  fun _ _ h => lab_eq h

theorem card_F {τ : ℕ} {w : V pr.s} {C : Finset (ℕ × MS)} (hC : M.View τ w C) :
    (C.filter fun x => x.2.kd = .Mv).card = (M.F τ w).card := by
  rw [← Finset.card_image_of_injective (M.F τ w) (M.pair_inj τ)]
  congr 1
  ext x
  rw [Finset.mem_filter, hC x, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, h1, h2, rfl⟩, h3⟩; exact ⟨a, M.mem_F.2 ⟨h1, h2, h3⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩; obtain ⟨h1, h2, h3⟩ := M.mem_F.1 ha; exact ⟨⟨a, h1, h2, rfl⟩, h3⟩

theorem rk_eq {τ : ℕ} {w : V pr.s} {C : Finset (ℕ × MS)} (hC : M.View τ w C) (i : Fin k) :
    rk C (M.lab i) = M.r τ w i := by
  unfold rk r
  rw [← Finset.card_image_of_injective ((M.F τ w).filter _) (M.pair_inj τ)]
  congr 1
  ext x
  rw [Finset.mem_filter, hC x, Finset.mem_image]
  constructor
  · rintro ⟨⟨a, h1, h2, rfl⟩, h3, h4⟩
    exact ⟨a, Finset.mem_filter.2 ⟨M.mem_F.2 ⟨h1, h2, h3⟩, h4⟩, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨ha, h4⟩ := Finset.mem_filter.1 ha
    obtain ⟨h1, h2, h3⟩ := M.mem_F.1 ha; exact ⟨⟨a, h1, h2, rfl⟩, h3, h4⟩

theorem r_lt {τ : ℕ} {w : V pr.s} {i : Fin k} (hi : i ∈ M.F τ w) : M.r τ w i < (M.F τ w).card :=
  Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, hi, lt_irrefl _⟩)

theorem r_mono {τ : ℕ} {w : V pr.s} {i j : Fin k} (hi : i ∈ M.F τ w) (h : M.lab i < M.lab j) :
    M.r τ w i < M.r τ w j := by
  apply Finset.card_lt_card
  refine ⟨fun a ha => ?_, fun hs => ?_⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 ha
    exact Finset.mem_filter.2 ⟨h1, h2.trans h⟩
  · exact lt_irrefl _ (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨hi, h⟩))).2

theorem r_inj {τ : ℕ} {w : V pr.s} {i j : Fin k} (hi : i ∈ M.F τ w) (hj : j ∈ M.F τ w)
    (h : M.r τ w i = M.r τ w j) : i = j := by
  rcases lt_trichotomy (M.lab i) (M.lab j) with h1 | h1 | h1
  · exact absurd h (M.r_mono hi h1).ne
  · exact M.hlab h1
  · exact absurd h (M.r_mono hj h1).ne'

theorem r_surj {τ : ℕ} {w : V pr.s} {m : ℕ} (hm : m < (M.F τ w).card) :
    ∃ i ∈ M.F τ w, M.r τ w i = m := by
  have h : (M.F τ w).image (M.r τ w) = Finset.range (M.F τ w).card := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      exact Finset.mem_range.2 (M.r_lt ha)
    · rw [Finset.card_range, Finset.card_image_of_injOn (fun a ha b hb h => M.r_inj ha hb h)]
  have := Finset.mem_range.2 hm
  rw [← h] at this
  obtain ⟨a, ha, h⟩ := Finset.mem_image.1 this
  exact ⟨a, ha, h⟩

/-! ## The walk to a border place -/

/-- The kinds that walk to a border place. -/
def Wk (x : Kd) : Prop := x = .Pl ∨ x = .S0 ∨ x = .F0

theorem walk (hs : 2 ≤ pr.s) {a : ℕ} (ha : a + Nb pr.s ≤ pr.o8)
    (hd : ∀ u < Nb pr.s, ∀ d arr lab me C J, dec pr (a + u) d arr lab me C J = dW d arr me J)
    {i : Fin k} (hw : Wk (M.σ a i).kd → RSt M.P (M.X a i)) : ∀ u ≤ Nb pr.s, M.A (a + u) i →
      (Wk (M.σ a i).kd → (M.σ (a + u) i).kd = (M.σ a i).kd ∧
        M.X (a + u) i = (rs M.P)^[min u (M.σ a i).c] (M.X a i) ∧
        (M.σ (a + u) i).c = (M.σ a i).c - u) ∧
      (¬ Wk (M.σ a i).kd → M.h (a + u) i = M.h a i ∧ M.σ (a + u) i = M.σ a i) := by
  intro u
  induction u with
  | zero =>
    intro _ _
    exact ⟨fun _ => ⟨rfl, by rw [Nat.zero_min]; rfl, rfl⟩, fun _ => ⟨rfl, rfl⟩⟩
  | succ u ih =>
    intro hu hi
    obtain ⟨h1, h2⟩ := ih (by omega) (M.A_mono (by omega) hi)
    obtain ⟨C, J, -, hJ, g1, g2⟩ := M.step (a + u) i (by omega) hi
    rw [hd u (by omega)] at g1 g2
    unfold dW at g1 g2
    rw [show a + (u + 1) = a + u + 1 by omega]
    constructor
    · intro hk
      obtain ⟨k1, k2, k3⟩ := h1 hk
      by_cases hc : 0 < (M.σ (a + u) i).c
      · rw [ite_eq_left ⟨by rw [k1]; exact hk, hc⟩] at g1 g2
        have hst := rs_state M.P hs (hw hk) (min u (M.σ a i).c)
        rw [← k2] at hst
        have hdd : M.P.dg (M.h (a + u) i) ≠ 4 := by
          have : M.P.dg (M.h (a + u) i) ≤ 3 := hst.1
          omega
        obtain ⟨r1, r2⟩ := ringP_spec (hJ (Or.inl hdd))
          { (M.σ (a + u) i) with c := (M.σ (a + u) i).c - 1 }
        rw [r1] at g1
        rw [r2] at g2
        refine ⟨by rw [g2]; exact k1, ?_, by rw [g2]; simp only; omega⟩
        rw [show min (u + 1) (M.σ a i).c = min u (M.σ a i).c + 1 by omega,
          Function.iterate_succ_apply', ← k2]
        exact Prod.ext g1 (by show (M.σ (a + u + 1) i).e = _; rw [g2]; rfl)
      · rw [ite_eq_right (fun h => hc h.2)] at g1 g2
        refine ⟨by rw [g2]; exact k1, ?_, by rw [g2]; show (M.σ (a + u) i).c = _; omega⟩
        rw [show min (u + 1) (M.σ a i).c = min u (M.σ a i).c by omega, ← k2]
        exact Prod.ext g1 (by show (M.σ (a + u + 1) i).e = _; rw [g2]; rfl)
    · intro hk
      obtain ⟨k1, k2⟩ := h2 hk
      rw [ite_eq_right (fun h => hk (by rw [← k2]; exact h.1))] at g1 g2
      exact ⟨g1.trans k1, g2.trans k2⟩

/-! ## The quiet ending -/

theorem quiet (hq : ∀ i, M.A pr.o3 i → (M.σ pr.o3 i).kd = .I ∨
    ((M.σ pr.o3 i).kd = .Pl ∧ (M.σ pr.o3 i).c = 0)) :
    ∀ u, pr.o3 + u ≤ pr.o8 → ∀ i, M.A (pr.o3 + u) i →
      M.h (pr.o3 + u) i = M.h pr.o3 i ∧ M.σ (pr.o3 + u) i = M.σ pr.o3 i := by
  intro u
  induction u with
  | zero => intro _ _ _; exact ⟨rfl, rfl⟩
  | succ u ih =>
    intro hu i hi
    have ih := ih (by omega)
    have hq' : ∀ a, M.A (pr.o3 + u) a → (M.σ (pr.o3 + u) a).kd = .I ∨
        ((M.σ (pr.o3 + u) a).kd = .Pl ∧ (M.σ (pr.o3 + u) a).c = 0) := fun a ha => by
      rw [(ih a ha).2]; exact hq a (M.A_mono (by omega) ha)
    have hiu : M.A (pr.o3 + u) i := M.A_mono (by omega) hi
    obtain ⟨C, J, hC, -, g1, g2⟩ := M.step (pr.o3 + u) i (by omega) hi
    have hCS : ¬ ∃ x ∈ C, x.2.kd = .Sw := by
      rintro ⟨x, hx, h⟩
      obtain ⟨a, a1, -, rfl⟩ := (hC x).1 hx
      rcases hq' a (M.AA _ _ a1) with h' | ⟨h', -⟩ <;> rw [h'] at h <;> exact absurd h (by simp)
    have key : ∀ d arr lab, dec pr (pr.o3 + u) d arr lab (M.σ (pr.o3 + u) i) C J =
        (M.σ (pr.o3 + u) i, none) := by
      intro d arr lab
      have hme := hq' i hiu
      generalize M.σ (pr.o3 + u) i = me at *
      have e3 : pr.o3 = pr.o1 + 1 + Nb pr.s := rfl
      have e1 : pr.o1 = pr.o0 + pr.gl := rfl
      unfold dec
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
      unfold dG dT dS dD2 dW dF Gk
      rcases hme with h | ⟨h, h'⟩ <;> simp [h, hCS]
      simp [h']
    rw [key] at g1 g2
    obtain ⟨k1, k2⟩ := ih i hiu
    exact ⟨g1.trans k1, g2.trans k2⟩

/-! ## The sweep -/

variable (hs : 2 ≤ pr.s)

/-- The state of the sweep at the depth `t`. -/
structure SwI (w : V pr.s) (L : ℕ → ℕ → V pr.s) (t : ℕ) : Prop where
  kinds : ∀ i, M.A (pr.o3 + t) i →
    ((M.σ (pr.o3 + t) i).kd = .I ∧ ∃ t' j, t ≤ t' ∧ t' + 1 < pr.s ∧ 0 < j ∧ j + 1 < pr.s ∧
      M.h (pr.o3 + t) i = L t' j) ∨
    ((M.σ (pr.o3 + t) i).kd = .Mv ∧ M.h (pr.o3 + t) i = w) ∨
    ((M.σ (pr.o3 + t) i).kd = .Sw ∧ ∃ t0 j, t0 + 1 = min t (pr.s - 1) ∧ 0 < j ∧ j + 1 < pr.s ∧
      M.h (pr.o3 + t) i = L (t0 + 1) j ∧ From M.P (L (t0 + 1) j) (L t0 j) (M.σ (pr.o3 + t) i).e)
  two : ∀ j, 0 < j → j + 1 < pr.s → ∃ y z, y ≠ z ∧ M.A pr.o4 y ∧ M.A pr.o4 z ∧
    ((M.σ (pr.o3 + t) y).kd = .Sw ∧ M.h (pr.o3 + t) y = L (min t (pr.s - 1)) j) ∧
    ((M.σ (pr.o3 + t) z).kd = .Sw ∧ M.h (pr.o3 + t) z = L (min t (pr.s - 1)) j)

theorem sweep_step
    {f : ℕ → (P4 → P4) → ℕ → MS → Finset (ℕ × MS) → (Fin 256 → Obs) → MS × Option P4}
    {τ : ℕ} (hτ : τ < pr.o8)
    (hd : ∀ d arr lab me C J, dec pr τ d arr lab me C J = f d arr lab me C J)
    {i : Fin k} (hi : M.A (τ + 1) i) :
    ∃ C J, M.View τ (M.h τ i) C ∧
      ((M.P.dg (M.h τ i) ≠ 4 ∨ ∃ a, a ≠ i ∧ M.A' τ a ∧ M.h τ a = M.h τ i) → Good M.P J (M.h τ i)) ∧
      M.h (τ + 1) i = mv M.P (M.h τ i)
        (f (M.P.dg (M.h τ i)) (M.P.rv (M.h τ i)) (M.lab i) (M.σ τ i) C J).2 ∧
      M.σ (τ + 1) i = (f (M.P.dg (M.h τ i)) (M.P.rv (M.h τ i)) (M.lab i) (M.σ τ i) C J).1 := by
  obtain ⟨C, J, h1, h2, h3, h4⟩ := M.step τ i hτ hi
  rw [hd] at h3 h4
  exact ⟨C, J, h1, h2, h3, h4⟩

theorem o34 (_M : MRun pr k) : pr.o4 = pr.o3 + pr.s := rfl

theorem o48 (_M : MRun pr k) : pr.o4 ≤ pr.o8 := by
  have e5 : pr.o5 = pr.o4 + pr.gl := rfl
  have e7 : pr.o7 = pr.o5 + 1 + Nb pr.s := rfl
  have e8 : pr.o8 = pr.o7 + pr.s := rfl
  omega

include hs in
theorem sweep0 {w : V pr.s} {L : ℕ → ℕ → V pr.s} (hL : Chart M.P (w, none) L)
    (hw : M.P.dg w = 2)
    (h0 : ∀ i, M.A pr.o3 i → ((M.σ pr.o3 i).kd = .I ∧ M.P.dg (M.h pr.o3 i) = 4) ∨
      ((M.σ pr.o3 i).kd = .Mv ∧ M.h pr.o3 i = w) ∨
      ((M.σ pr.o3 i).kd = .S0 ∧ ∃ j, 0 < j ∧ j + 1 < pr.s ∧ M.h pr.o3 i = L 0 j))
    (h2 : ∀ j, 0 < j → j + 1 < pr.s → ∃ y z, y ≠ z ∧ M.A pr.o4 y ∧ M.A pr.o4 z ∧
      ((M.σ pr.o3 y).kd = .S0 ∧ M.h pr.o3 y = L 0 j) ∧
      ((M.σ pr.o3 z).kd = .S0 ∧ M.h pr.o3 z = L 0 j)) : M.SwI w L 1 := by
  have h34 := M.o34
  have h48 := M.o48
  -- a sweeper enters its column
  have ent : ∀ i j, M.A (pr.o3 + 1) i → (M.σ pr.o3 i).kd = .S0 → 0 < j → j + 1 < pr.s →
      M.h pr.o3 i = L 0 j → (M.σ (pr.o3 + 1) i).kd = .Sw ∧ M.h (pr.o3 + 1) i = L 1 j ∧
        From M.P (L 1 j) (L 0 j) (M.σ (pr.o3 + 1) i).e := by
    intro i j hi hk hj hj' hh
    obtain ⟨C, J, -, hJ, g1, g2⟩ := M.sweep_step (τ := pr.o3) (by omega)
      (fun d arr lab me C J => dec_S pr d arr lab me C J (u := 0) (by omega)) hi
    have hd : M.P.dg (L 0 j) ≠ 4 := fun h => by
      have := (hL.deg 0 j (by omega) (by omega)).1 h; omega
    rw [hh] at hJ g1 g2
    unfold dS at g1 g2
    rw [ite_eq_right hd, ite_eq_left hk] at g1 g2
    obtain ⟨r1, e, r2, r3⟩ := inw_col hL hj hj' (hJ (Or.inl hd)) ⟨.Sw, 0, (M.σ pr.o3 i).e, 0⟩
    rw [r1] at g1; rw [r2] at g2
    exact ⟨by rw [g2], g1, by rw [g2]; exact r3⟩
  refine ⟨fun i hi => ?_, fun j hj hj' => ?_⟩
  · rcases h0 i (M.A_mono (by omega) hi) with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, j, j1, j2, j3⟩
    · obtain ⟨C, J, hC, -, g1, g2⟩ := M.sweep_step (τ := pr.o3) (by omega)
        (fun d arr lab me C J => dec_S pr d arr lab me C J (u := 0) (by omega)) hi
      unfold dS at g1 g2
      have hn : ¬ ∃ x ∈ C, x.2.kd = .Sw := by
        rintro ⟨x, hx, h⟩
        obtain ⟨a, a1, -, rfl⟩ := (hC x).1 hx
        rcases h0 a (M.AA _ _ a1) with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ <;> rw [h'] at h <;>
          exact absurd h (by simp)
      rw [ite_eq_left k2, dite_eq_right hn] at g1 g2
      left
      obtain ⟨t', j, t1, j1, hh⟩ := hL.surj (M.h pr.o3 i)
      have := (hL.deg t' j t1 j1).1 (by rw [← hh]; exact k2)
      exact ⟨by rw [g2]; exact k1, t', j, by omega, by omega, by omega, by omega, g1.trans hh⟩
    · obtain ⟨C, J, -, -, g1, g2⟩ := M.sweep_step (τ := pr.o3) (by omega)
        (fun d arr lab me C J => dec_S pr d arr lab me C J (u := 0) (by omega)) hi
      unfold dS at g1 g2
      rw [ite_eq_right (by rw [k2, hw]; norm_num), ite_eq_right (by rw [k1]; simp)] at g1 g2
      right; left; exact ⟨by rw [g2]; exact k1, g1.trans k2⟩
    · obtain ⟨r1, r2, r3⟩ := ent i j hi k1 j1 j2 j3
      right; right; exact ⟨r1, 0, j, by omega, j1, j2, r2, r3⟩
  · obtain ⟨y, z, hyz, hy, hz, ⟨y1, y2⟩, z1, z2⟩ := h2 j hj hj'
    obtain ⟨p1, p2, -⟩ := ent y j (M.A_mono (by omega) hy) y1 hj hj' y2
    obtain ⟨q1, q2, -⟩ := ent z j (M.A_mono (by omega) hz) z1 hj hj' z2
    rw [show min 1 (pr.s - 1) = 1 by omega]
    exact ⟨y, z, hyz, hy, hz, ⟨p1, p2⟩, q1, q2⟩

include hs in
theorem sweep1 {w : V pr.s} {L : ℕ → ℕ → V pr.s} (hL : Chart M.P (w, none) L)
    (hw : M.P.dg w = 2) {t : ℕ} (ht0 : 1 ≤ t) (ht : t < pr.s) (hI : M.SwI w L t) :
    M.SwI w L (t + 1) := by
  have h34 := M.o34
  have h48 := M.o48
  have stp : ∀ i, M.A (pr.o3 + t + 1) i → _ := fun i hi => M.sweep_step (τ := pr.o3 + t) (by omega)
      (fun d arr lab me C J => dec_S pr d arr lab me C J (u := t) ht) hi
  -- everybody at a swept node goes on
  have go : ∀ i j, M.A (pr.o3 + t + 1) i → t + 1 < pr.s → 0 < j → j + 1 < pr.s →
      M.h (pr.o3 + t) i = L t j → (M.σ (pr.o3 + t + 1) i).kd = .Sw ∧
        M.h (pr.o3 + t + 1) i = L (t + 1) j ∧
        From M.P (L (t + 1) j) (L t j) (M.σ (pr.o3 + t + 1) i).e := by
    intro i j hi htt hj hj' hh
    obtain ⟨C, J, hC, hJ, g1, g2⟩ := stp i hi
    obtain ⟨y, z, hyz, hy, hz, ⟨y1, y2⟩, z1, z2⟩ := hI.two j hj hj'
    rw [show min t (pr.s - 1) = t by omega] at y2 z2
    have hy' : M.A' (pr.o3 + t) y := M.AS _ _ (M.A_mono (by omega) hy)
    have hz' : M.A' (pr.o3 + t) z := M.AS _ _ (M.A_mono (by omega) hz)
    have hG : Good M.P J (M.h (pr.o3 + t) i) := by
      apply hJ; right
      by_cases h : y = i
      · exact ⟨z, fun h' => hyz (h.trans h'.symm), hz', z2.trans hh.symm⟩
      · exact ⟨y, h, hy', y2.trans hh.symm⟩
    have hx : ∃ x ∈ C, x.2.kd = .Sw := ⟨_, (hC _).2 ⟨y, hy', y2.trans hh.symm, rfl⟩, y1⟩
    have hd : M.P.dg (L t j) = 4 := (hL.deg t j (by omega) (by omega)).2 (by omega)
    rw [hh] at hG g1 g2
    unfold dS at g1 g2
    rw [ite_eq_left hd, dite_eq_left hx] at g1 g2
    obtain ⟨c1, c2⟩ := hx.choose_spec
    obtain ⟨a, a1, a2, a3⟩ := (hC _).1 c1
    have hF : ∃ t0, t = t0 + 1 ∧ From M.P (L (t0 + 1) j) (L t0 j) hx.choose.2.e := by
      rw [← a3] at c2 ⊢
      rcases hI.kinds a (M.AA _ _ a1) with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, t0, j', j1, j2, j3, j4, j5⟩
      · rw [h] at c2; exact absurd c2 (by simp)
      · rw [h] at c2; exact absurd c2 (by simp)
      · obtain ⟨-, rfl⟩ := hL.inj _ _ _ _ (by omega) (by omega) (by omega) (by omega)
          (j4.symm.trans (a2.trans hh))
        exact ⟨t0, by omega, j5⟩
    obtain ⟨t0, rfl, hF⟩ := hF
    obtain ⟨r1, e, r2, r3⟩ := str_col hL (by omega) hj hj' hG ⟨.Sw, 0, hx.choose.2.e, 0⟩ hF
    rw [r1] at g1; rw [r2] at g2
    exact ⟨by rw [g2], g1, by rw [g2]; exact r3⟩
  -- at the last border nothing changes
  have stay : ∀ i, M.A (pr.o3 + t + 1) i → M.P.dg (M.h (pr.o3 + t) i) ≠ 4 →
      (M.σ (pr.o3 + t) i).kd ≠ .S0 →
      M.h (pr.o3 + t + 1) i = M.h (pr.o3 + t) i ∧ M.σ (pr.o3 + t + 1) i = M.σ (pr.o3 + t) i := by
    intro i hi hd hk
    obtain ⟨C, J, -, -, g1, g2⟩ := stp i hi
    unfold dS at g1 g2
    rw [ite_eq_right hd, ite_eq_right hk] at g1 g2
    exact ⟨g1, g2⟩
  have last : ∀ j, j < pr.s → M.P.dg (L (pr.s - 1) j) ≠ 4 := fun j hj h => by
    have := (hL.deg _ _ (by omega) hj).1 h; omega
  refine ⟨fun i hi => ?_, fun j hj hj' => ?_⟩
  · rw [show pr.o3 + (t + 1) = pr.o3 + t + 1 by omega] at hi ⊢
    rcases hI.kinds i (M.A_mono (by omega) hi) with ⟨k1, t', j, j1, j2, j3, j4, j5⟩ | ⟨k1, k2⟩ |
      ⟨k1, t0, j, j1, j2, j3, j4, j5⟩
    · rcases j1.eq_or_lt with rfl | hlt
      · obtain ⟨r1, r2, r3⟩ := go i j hi j2 j3 j4 j5
        right; right; exact ⟨r1, t, j, by omega, j3, j4, r2, r3⟩
      · obtain ⟨C, J, hC, -, g1, g2⟩ := stp i hi
        have hn : ¬ ∃ x ∈ C, x.2.kd = .Sw := by
          rintro ⟨x, hx, h⟩
          obtain ⟨a, a1, a2, rfl⟩ := (hC x).1 hx
          rcases hI.kinds a (M.AA _ _ a1) with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, t0, j', i1, i2, i3, i4, -⟩
          · rw [h'] at h; exact absurd h (by simp)
          · rw [h'] at h; exact absurd h (by simp)
          · have := (hL.inj _ _ _ _ (by omega) (by omega) (by omega) (by omega)
              (i4.symm.trans (a2.trans j5))).1
            omega
        unfold dS at g1 g2
        rw [ite_eq_left (by rw [j5]; exact (hL.deg _ _ (by omega) (by omega)).2 (by omega)),
          dite_eq_right hn] at g1 g2
        left; exact ⟨by rw [g2]; exact k1, t', j, hlt, j2, j3, j4, g1.trans j5⟩
    · obtain ⟨r1, r2⟩ := stay i hi (by rw [k2, hw]; norm_num) (by rw [k1]; simp)
      right; left; exact ⟨by rw [r2]; exact k1, r1.trans k2⟩
    · right; right
      by_cases htt : t + 1 < pr.s
      · obtain rfl : t = t0 + 1 := by omega
        obtain ⟨r1, r2, r3⟩ := go i j hi htt j2 j3 j4
        exact ⟨r1, t0 + 1, j, by omega, j2, j3, r2, r3⟩
      · obtain ⟨r1, r2⟩ := stay i hi (by rw [j4, show t0 + 1 = pr.s - 1 by omega]
                                         exact last j (by omega)) (by rw [k1]; simp)
        exact ⟨by rw [r2]; exact k1, t0, j, by omega, j2, j3, r1.trans j4, by rw [r2]; exact j5⟩
  · obtain ⟨y, z, hyz, hy, hz, ⟨y1, y2⟩, z1, z2⟩ := hI.two j hj hj'
    have hy1 : M.A (pr.o3 + t + 1) y := M.A_mono (by omega) hy
    have hz1 : M.A (pr.o3 + t + 1) z := M.A_mono (by omega) hz
    refine ⟨y, z, hyz, hy, hz, ?_⟩
    rw [show pr.o3 + (t + 1) = pr.o3 + t + 1 by omega]
    by_cases htt : t + 1 < pr.s
    · rw [show min t (pr.s - 1) = t by omega] at y2 z2
      rw [show min (t + 1) (pr.s - 1) = t + 1 by omega]
      obtain ⟨r1, r2, -⟩ := go y j hy1 htt hj hj' y2
      obtain ⟨q1, q2, -⟩ := go z j hz1 htt hj hj' z2
      exact ⟨⟨r1, r2⟩, q1, q2⟩
    · rw [show min t (pr.s - 1) = pr.s - 1 by omega] at y2 z2
      rw [show min (t + 1) (pr.s - 1) = pr.s - 1 by omega]
      obtain ⟨r1, r2⟩ := stay y hy1 (by rw [y2]; exact last j (by omega)) (by rw [y1]; simp)
      obtain ⟨q1, q2⟩ := stay z hz1 (by rw [z2]; exact last j (by omega)) (by rw [z1]; simp)
      exact ⟨⟨by rw [r2]; exact y1, r1.trans y2⟩, by rw [q2]; exact z1, q1.trans z2⟩

/-- **After the sweep** every live agent is a mover or a sweeper on the border. -/
theorem sweep_end {w : V pr.s} {L : ℕ → ℕ → V pr.s} (hs : 2 ≤ pr.s) (hL : Chart M.P (w, none) L)
    (hw : M.P.dg w = 2) (h1 : M.SwI w L 1) :
    ∀ i, M.A pr.o4 i → Gk (M.σ pr.o4 i).kd ∧ M.P.dg (M.h pr.o4 i) ≤ 3 := by
  have all : ∀ t, 1 ≤ t → t ≤ pr.s → M.SwI w L t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro _; exact h1
    | succ t ht ih => intro h; exact M.sweep1 hs hL hw ht (by omega) (ih (by omega))
  have h := all pr.s (by omega) le_rfl
  intro i hi
  rcases h.kinds i hi with ⟨-, t', j, j1, j2, -⟩ | ⟨k1, k2⟩ | ⟨k1, t0, j, j1, j2, j3, j4, -⟩
  · omega
  · exact ⟨Or.inl k1, by show M.P.dg (M.h (pr.o3 + pr.s) i) ≤ 3; rw [k2, hw]; norm_num⟩
  · refine ⟨Or.inr (Or.inr k1), ?_⟩
    show M.P.dg (M.h (pr.o3 + pr.s) i) ≤ 3
    have := M.P.dg_le (L (t0 + 1) j)
    have h4 : M.P.dg (L (t0 + 1) j) ≠ 4 := fun h => by
      have := (hL.deg _ _ (by omega) (by omega)).1 h; omega
    rw [j4]; omega

end MRun

open Classical
open MobilityMatters.Graphs.AgentsRound

namespace MRun
variable {pr : Par} {k : ℕ} (M : MRun pr k)

/-! ## The fill -/

/-- The column of the agent `i`. -/
noncomputable def cl (w : V pr.s) (i : Fin k) : ℕ :=
  1 + (M.r pr.o5 w i - Nb pr.s) / (pr.s - 2)

/-- The live fillers of the column `j`. -/
noncomputable def S (w : V pr.s) (t j : ℕ) : Finset (Fin k) :=
  Finset.univ.filter fun a => M.A (pr.o7 + t) a ∧ (M.σ (pr.o7 + t) a).kd = .Fi ∧ M.cl w a = j

/-- The border place number `u`. -/
noncomputable def bp (w : V pr.s) (u : ℕ) : V pr.s := ((rs M.P)^[u] (w, none)).1

/-- The state of the fill at the depth `t`. -/
structure FiI (w : V pr.s) (L : ℕ → ℕ → V pr.s) (t : ℕ) : Prop where
  kinds : ∀ i, M.A (pr.o7 + t) i →
    ((M.σ (pr.o7 + t) i).kd = .Pl ∧ M.r pr.o5 w i < Nb pr.s ∧
      M.h (pr.o7 + t) i = M.bp w (M.r pr.o5 w i)) ∨
    ((M.σ (pr.o7 + t) i).kd = .Fi ∧ ∃ t0, t = t0 + 1 ∧ M.h (pr.o7 + t) i = L (t0 + 1) (M.cl w i) ∧
      From M.P (L (t0 + 1) (M.cl w i)) (L t0 (M.cl w i)) (M.σ (pr.o7 + t) i).e ∧
      (M.S w t (M.cl w i)).card + t < pr.s) ∨
    ((M.σ (pr.o7 + t) i).kd = .Dn ∧ ∃ t', 1 ≤ t' ∧ t' < t ∧ t' + 1 < pr.s ∧
      M.h (pr.o7 + t) i = L t' (M.cl w i))
  dn : ∀ i j, M.A (pr.o7 + t) i → M.A (pr.o7 + t) j → (M.σ (pr.o7 + t) i).kd = .Dn →
    (M.σ (pr.o7 + t) j).kd = .Dn → M.h (pr.o7 + t) i = M.h (pr.o7 + t) j → i = j
  col : ∀ i, M.A (pr.o7 + t) i → (M.σ (pr.o7 + t) i).kd ≠ .Pl → M.cl w i + 1 < pr.s

variable (hs : 2 ≤ pr.s)
include hs

omit hs in
theorem rst_corner {w : V pr.s} (hw : M.P.dg w = 2) : RSt M.P (w, none) :=
  ⟨by show M.P.dg w ≤ 3; omega, fun _ h => absurd h (by simp)⟩

theorem bp_dg {w : V pr.s} (hw : M.P.dg w = 2) (u : ℕ) : M.P.dg (M.bp w u) ≠ 4 := by
  have := (rs_state M.P hs (M.rst_corner hw) u).1
  unfold bp; omega

omit hs in
theorem fill1 {w : V pr.s} {L : ℕ → ℕ → V pr.s} (hL : Chart M.P (w, none) L)
    (hcl : ∀ i, 0 < M.cl w i) {t : ℕ} (ht0 : 1 ≤ t) (ht : t < pr.s)
    (hI : M.FiI w L t) : M.FiI w L (t + 1) := by
  have e8 : pr.o8 = pr.o7 + pr.s := rfl
  have stp : ∀ i, M.A (pr.o7 + t + 1) i → _ := fun i hi => M.sweep_step (τ := pr.o7 + t) (by omega)
      (fun d arr lab me C J => dec_F pr d arr lab me C J t) hi
  have dn : ∀ {i}, M.A (pr.o7 + t + 1) i → M.A (pr.o7 + t) i := fun h => M.A_mono (by omega) h
  have hcl' := hI.col
  -- the least filler at its node
  let Lst : Fin k → Prop := fun i => ∀ a, M.A' (pr.o7 + t) a →
    M.h (pr.o7 + t) a = M.h (pr.o7 + t) i → (M.σ (pr.o7 + t) a).kd = .Fi → M.lab i ≤ M.lab a
  have pl : ∀ i, M.A (pr.o7 + t + 1) i → (M.σ (pr.o7 + t) i).kd ≠ .Fi →
      M.h (pr.o7 + t + 1) i = M.h (pr.o7 + t) i ∧ M.σ (pr.o7 + t + 1) i = M.σ (pr.o7 + t) i := by
    intro i hi hk
    have hk0 : (M.σ (pr.o7 + t) i).kd ≠ .F0 := by
      rcases hI.kinds i (dn hi) with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> simp
    obtain ⟨C, J, -, -, g1, g2⟩ := stp i hi
    unfold dF at g1 g2
    simp only [hk, hk0, ite_false, ite_self] at g1 g2
    exact ⟨g1, g2⟩
  have fi : ∀ i, M.A (pr.o7 + t + 1) i → (M.σ (pr.o7 + t) i).kd = .Fi →
      (Lst i ∧ (M.σ (pr.o7 + t + 1) i).kd = .Dn ∧ M.h (pr.o7 + t + 1) i = L t (M.cl w i)) ∨
      (¬ Lst i ∧ (M.σ (pr.o7 + t + 1) i).kd = .Fi ∧
        M.h (pr.o7 + t + 1) i = L (t + 1) (M.cl w i) ∧
        From M.P (L (t + 1) (M.cl w i)) (L t (M.cl w i)) (M.σ (pr.o7 + t + 1) i).e) := by
    intro i hi hk
    rcases hI.kinds i (dn hi) with ⟨h, -⟩ | ⟨-, t0, rfl, h1, h2, h3⟩ | ⟨h, -⟩
    · rw [hk] at h; exact absurd h (by simp)
    swap
    · rw [hk] at h; exact absurd h (by simp)
    have hc := hcl' i (dn hi) (by rw [hk]; simp)
    have hc0 := hcl i
    have hmem : i ∈ M.S w (t0 + 1) (M.cl w i) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, dn hi, hk, rfl⟩
    have hpos := Finset.card_pos.2 ⟨i, hmem⟩
    have hd : M.P.dg (L (t0 + 1) (M.cl w i)) = 4 :=
      (hL.deg _ _ (by omega) (by omega)).2 (by omega)
    obtain ⟨C, J, hC, hJ, g1, g2⟩ := stp i hi
    have hi' := M.AS _ _ hi
    obtain ⟨z, z1, z2, z3, z4, z5⟩ := M.mn_view hC (fun x => x.2.kd = .Fi) hi' rfl hk
    have z4 : mn (C.filter fun x => x.2.kd = .Fi) = M.lab z := by convert z4
    have hiff : M.lab i = mn (C.filter fun x => x.2.kd = .Fi) ↔ Lst i := by
      rw [z4]
      constructor
      · intro h a a1 a2 a3; rw [h]; exact z5 a a1 a2 a3
      · intro h; exact le_antisymm (h z z1 z2 z3) (z5 i hi' rfl hk)
    rw [h1] at hJ g1 g2
    unfold dF at g1 g2
    rw [ite_eq_left hd, ite_eq_left hk] at g1 g2
    by_cases hl : Lst i
    · rw [ite_eq_left (hiff.2 hl)] at g1 g2
      left; exact ⟨hl, by rw [g2], g1⟩
    · rw [ite_eq_right (fun h => hl (hiff.1 h))] at g1 g2
      have hG : Good M.P J (L (t0 + 1) (M.cl w i)) := by
        apply hJ; right
        refine ⟨z, ?_, z1, z2.trans h1⟩
        rintro rfl; exact hl (hiff.1 z4.symm)
      obtain ⟨r1, e, r2, r3⟩ := str_col hL (by omega) hc0 hc hG _ h2
      rw [r1] at g1; rw [r2] at g2
      right; exact ⟨hl, by rw [g2]; exact hk, g1, by rw [g2]; exact r3⟩
  -- the number of fillers of a column falls
  have cnt : ∀ i, M.A (pr.o7 + t + 1) i → (M.σ (pr.o7 + t) i).kd = .Fi →
      (M.S w (t + 1) (M.cl w i)).card < (M.S w t (M.cl w i)).card := by
    intro i hi hk
    obtain ⟨C, J, hC, -, -, -⟩ := stp i hi
    obtain ⟨z, z1, z2, z3, -, z5⟩ := M.mn_view hC (fun x => x.2.kd = .Fi) (M.AS _ _ hi) rfl hk
    have hzl : Lst z := fun a a1 a2 a3 => z5 a a1 (a2.trans z2) a3
    have hzc : M.cl w z = M.cl w i := by
      rcases hI.kinds z (M.AA _ _ z1) with ⟨h, -⟩ | ⟨-, t0, rfl, h1, -⟩ | ⟨h, -⟩
      · rw [show (M.σ (pr.o7 + t) z).kd = .Fi from z3] at h; exact absurd h (by simp)
      · rcases hI.kinds i (dn hi) with ⟨h, -⟩ | ⟨-, t1, i0, i1, -⟩ | ⟨h, -⟩
        · rw [hk] at h; exact absurd h (by simp)
        · obtain rfl : t0 = t1 := by omega
          have b1 := hcl' z (M.AA _ _ z1)
            (by rw [show (M.σ (pr.o7 + (t0 + 1)) z).kd = .Fi from z3]; simp)
          have b2 := hcl' i (dn hi) (by rw [hk]; simp)
          exact (hL.inj _ _ _ _ (by omega) (by omega) (by omega) (by omega)
            (h1.symm.trans (z2.trans i1))).2
        · rw [hk] at h; exact absurd h (by simp)
      · rw [show (M.σ (pr.o7 + t) z).kd = .Fi from z3] at h; exact absurd h (by simp)
    apply Finset.card_lt_card
    refine ⟨fun a ha => ?_, fun hsub => ?_⟩
    · obtain ⟨-, a1, a2, a3⟩ := Finset.mem_filter.1 ha
      have a1 : M.A (pr.o7 + t + 1) a := a1
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, dn a1, ?_, a3⟩
      by_contra hn
      have := (pl a a1 hn).2
      rw [show pr.o7 + (t + 1) = pr.o7 + t + 1 by omega, this] at a2
      exact hn a2
    · have hz : z ∈ M.S w t (M.cl w i) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, M.AA _ _ z1, z3, hzc⟩
      obtain ⟨-, a1, a2, -⟩ := Finset.mem_filter.1 (hsub hz)
      rcases fi z a1 z3 with ⟨-, h, -⟩ | ⟨h, -⟩
      · rw [show pr.o7 + (t + 1) = pr.o7 + t + 1 by omega, h] at a2; exact absurd a2 (by simp)
      · exact h hzl
  refine ⟨?_, ?_, ?_⟩
  rotate_left 2
  · intro i hi hn
    have hi : M.A (pr.o7 + t + 1) i := hi
    refine hcl' i (dn hi) (fun h => hn ?_)
    show (M.σ (pr.o7 + t + 1) i).kd = .Pl
    rw [(pl i hi (by rw [h]; simp)).2]; exact h
  · intro i hi
    have hi : M.A (pr.o7 + t + 1) i := hi
    rw [show pr.o7 + (t + 1) = pr.o7 + t + 1 by omega]
    rcases hI.kinds i (dn hi) with ⟨h, h1, h2⟩ | ⟨h, t0, h0, h1, h2, h3⟩ | ⟨h, t', h1, h2, h3, h4⟩
    · obtain ⟨p1, p2⟩ := pl i hi (by rw [h]; simp)
      left; exact ⟨by rw [p2]; exact h, h1, p1.trans h2⟩
    · have hc := cnt i hi h
      have hmem : i ∈ M.S w t (M.cl w i) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, dn hi, h, rfl⟩
      have hpos := Finset.card_pos.2 ⟨i, hmem⟩
      rcases fi i hi h with ⟨-, p1, p2⟩ | ⟨-, p1, p2, p3⟩
      · right; right; exact ⟨p1, t, ht0, by omega, by omega, p2⟩
      · right; left; exact ⟨p1, t, rfl, p2, p3, by omega⟩
    · obtain ⟨p1, p2⟩ := pl i hi (by rw [h]; simp)
      right; right; exact ⟨by rw [p2]; exact h, t', h1, by omega, h3, p1.trans h4⟩
  · -- settled agents: old ones, or the least filler of a node
    have old : ∀ i, M.A (pr.o7 + t + 1) i → (M.σ (pr.o7 + t + 1) i).kd = .Dn →
        ((M.σ (pr.o7 + t) i).kd = .Dn ∧ M.h (pr.o7 + t + 1) i = M.h (pr.o7 + t) i) ∨
        ((M.σ (pr.o7 + t) i).kd = .Fi ∧ Lst i ∧ M.h (pr.o7 + t + 1) i = M.h (pr.o7 + t) i ∧
          M.h (pr.o7 + t) i = L t (M.cl w i)) := by
      intro i hi hk
      by_cases h : (M.σ (pr.o7 + t) i).kd = .Fi
      · rcases fi i hi h with ⟨p0, -, p2⟩ | ⟨-, p1, -⟩
        · rcases hI.kinds i (dn hi) with ⟨h', -⟩ | ⟨-, t0, h0, h1, -⟩ | ⟨h', -⟩
          · rw [h] at h'; exact absurd h' (by simp)
          · have h1 : M.h (pr.o7 + t) i = L t (M.cl w i) := by rw [h1, h0]
            right; exact ⟨h, p0, p2.trans h1.symm, h1⟩
          · rw [h] at h'; exact absurd h' (by simp)
        · rw [p1] at hk; exact absurd hk (by simp)
      · obtain ⟨p1, p2⟩ := pl i hi h
        left; exact ⟨by rw [← p2]; exact hk, p1⟩
    have cross : ∀ i j, M.A (pr.o7 + t) i → M.A (pr.o7 + t) j → (M.σ (pr.o7 + t) i).kd = .Dn →
        (M.σ (pr.o7 + t) j).kd = .Fi → M.h (pr.o7 + t) j = L t (M.cl w j) →
        M.h (pr.o7 + t) i ≠ M.h (pr.o7 + t) j := by
      intro i j hi hj ki kj h2 he
      have b1 := hcl' i hi (by rw [ki]; simp)
      have b2 := hcl' j hj (by rw [kj]; simp)
      rcases hI.kinds i hi with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, t', h3, h4, h5, h6⟩
      · rw [ki] at h'; exact absurd h' (by simp)
      · rw [ki] at h'; exact absurd h' (by simp)
      · have := (hL.inj _ _ _ _ (by omega) (by omega) (by omega) (by omega)
          (h6.symm.trans (he.trans h2))).1
        omega
    intro i j hi hj ki kj he
    have hi : M.A (pr.o7 + t + 1) i := hi
    have hj : M.A (pr.o7 + t + 1) j := hj
    rw [show pr.o7 + (t + 1) = pr.o7 + t + 1 by omega] at ki kj he
    rcases old i hi ki with ⟨p1, p2⟩ | ⟨p1, p2, p3, p4⟩ <;>
      rcases old j hj kj with ⟨q1, q2⟩ | ⟨q1, q2, q3, q4⟩
    · exact hI.dn i j (dn hi) (dn hj) p1 q1 (p2.symm.trans (he.trans q2))
    · exact absurd (p2.symm.trans (he.trans q3)) (cross i j (dn hi) (dn hj) p1 q1 q4)
    · exact absurd (q2.symm.trans (he.symm.trans p3)) (cross j i (dn hj) (dn hi) q1 p1 p4)
    · have e := p3.symm.trans (he.trans q3)
      exact M.hlab (le_antisymm (p2 j (M.AS _ _ hj) e.symm q1) (q2 i (M.AS _ _ hi) e p1))

/-- **The end of the program** when all live agents stand together after the second gathering. -/
theorem fill (hk : k ≤ pr.s * pr.s) {w : V pr.s} (hw : M.P.dg w = 2)
    (h5 : ∀ i, M.A pr.o5 i → (M.σ pr.o5 i).kd = .Mv ∧ M.h pr.o5 i = w) :
    ∀ i j, M.A pr.o8 i → M.A pr.o8 j → M.h pr.o8 i = M.h pr.o8 j → i = j := by
  have e8 : pr.o8 = pr.o7 + pr.s := rfl
  have e7 : pr.o7 = pr.o5 + 1 + Nb pr.s := rfl
  have hNe : Nb pr.s = 4 * (pr.s - 1) := rfl
  obtain ⟨L, hL⟩ := exists_chart M.P hs (M.rst_corner hw) hw
  have hF : ∀ i, M.A (pr.o5 + 1) i → i ∈ M.F pr.o5 w := fun i hi => by
    have h := M.AS _ _ hi
    exact M.mem_F.2 ⟨h, (h5 i (M.AA _ _ h)).2, (h5 i (M.AA _ _ h)).1⟩
  have hcard : (M.F pr.o5 w).card ≤ k := by
    have := Finset.card_le_univ (M.F pr.o5 w); rwa [Fintype.card_fin] at this
  have hcl : ∀ i, 0 < M.cl w i := fun i => Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_add_right _ _)
  have hcl2 : ∀ i, M.A (pr.o5 + 1) i → Nb pr.s ≤ M.r pr.o5 w i → M.cl w i + 1 < pr.s := by
    intro i hi hr
    have h1 := M.r_lt (hF i hi)
    obtain ⟨q, hq⟩ : ∃ q, pr.s = q + 2 := ⟨pr.s - 2, by omega⟩
    have h2 : M.r pr.o5 w i - Nb pr.s < q * q := by
      have : pr.s * pr.s = q * q + 4 * q + 4 := by rw [hq]; ring
      omega
    unfold cl
    have : (M.r pr.o5 w i - Nb pr.s) / (pr.s - 2) < q := by
      rw [show pr.s - 2 = q by omega]; exact Nat.div_lt_of_lt_mul h2
    omega
  -- the second decision
  have hD : ∀ i, M.A (pr.o5 + 1) i → M.h (pr.o5 + 1) i = w ∧ M.σ (pr.o5 + 1) i =
      if M.r pr.o5 w i < Nb pr.s then ⟨.Pl, 0, none, M.r pr.o5 w i⟩
      else ⟨.F0, 0, none, M.cl w i⟩ := by
    intro i hi
    obtain ⟨C, J, hC, -, g1, g2⟩ := M.sweep_step (τ := pr.o5) (by omega)
      (fun d arr lab me C J => dec_D2 pr d arr lab me C J) hi
    obtain ⟨k1, k2⟩ := h5 i (M.A_mono (by omega) hi)
    rw [k2] at hC g1
    unfold dD2 at g1 g2
    rw [ite_eq_left k1, M.rk_eq hC] at g1 g2
    split_ifs at g1 g2 ⊢ with h
    · exact ⟨g1, g2⟩
    · exact ⟨g1, g2⟩
  -- the walk
  have hW : ∀ i, M.A pr.o7 i →
      (M.r pr.o5 w i < Nb pr.s ∧ (M.σ pr.o7 i).kd = .Pl ∧ M.h pr.o7 i = M.bp w (M.r pr.o5 w i)) ∨
      (Nb pr.s ≤ M.r pr.o5 w i ∧ (M.σ pr.o7 i).kd = .F0 ∧ M.h pr.o7 i = L 0 (M.cl w i)) := by
    intro i hi
    have hi1 : M.A (pr.o5 + 1) i := M.A_mono (by omega) hi
    obtain ⟨d1, d2⟩ := hD i hi1
    by_cases h : M.r pr.o5 w i < Nb pr.s
    · rw [ite_eq_left h] at d2
      have hX : M.X (pr.o5 + 1) i = (w, none) := Prod.ext d1 (by unfold X; rw [d2])
      obtain ⟨w1, w2, -⟩ := (M.walk hs (a := pr.o5 + 1) (by omega)
        (fun u hu d arr lab me C J => dec_W2 pr d arr lab me C J hu)
        (i := i) (fun _ => by rw [hX]; exact M.rst_corner hw) (Nb pr.s) le_rfl hi).1
        (by rw [d2]; exact Or.inl rfl)
      rw [hX, d2, show min (Nb pr.s) (M.r pr.o5 w i) = M.r pr.o5 w i by omega] at w2
      rw [d2] at w1
      left; exact ⟨h, w1, congrArg Prod.fst w2⟩
    · have hc := hcl2 i hi1 (by omega)
      rw [ite_eq_right h] at d2
      have hX : M.X (pr.o5 + 1) i = (w, none) := Prod.ext d1 (by unfold X; rw [d2])
      obtain ⟨w1, w2, -⟩ := (M.walk hs (a := pr.o5 + 1) (by omega)
        (fun u hu d arr lab me C J => dec_W2 pr d arr lab me C J hu)
        (i := i) (fun _ => by rw [hX]; exact M.rst_corner hw) (Nb pr.s) le_rfl hi).1
        (by rw [d2]; exact Or.inr (Or.inr rfl))
      rw [hX, d2, show min (Nb pr.s) (M.cl w i) = M.cl w i by omega] at w2
      rw [d2] at w1
      right; exact ⟨by omega, w1, (congrArg Prod.fst w2).trans (hL.top _ (by omega))⟩
  -- the first step of the fill
  have h1a : ∀ i, M.A (pr.o7 + 1) i →
      (M.r pr.o5 w i < Nb pr.s ∧ (M.σ (pr.o7 + 1) i).kd = .Pl ∧
        M.h (pr.o7 + 1) i = M.bp w (M.r pr.o5 w i)) ∨
      (Nb pr.s ≤ M.r pr.o5 w i ∧ (M.σ (pr.o7 + 1) i).kd = .Fi ∧
        M.h (pr.o7 + 1) i = L 1 (M.cl w i) ∧
        From M.P (L 1 (M.cl w i)) (L 0 (M.cl w i)) (M.σ (pr.o7 + 1) i).e) := by
    intro i hi
    obtain ⟨C, J, -, hJ, g1, g2⟩ := M.sweep_step (τ := pr.o7) (by omega)
      (fun d arr lab me C J => dec_F pr d arr lab me C J 0) hi
    rcases hW i (M.A_mono (by omega) hi) with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩
    · unfold dF at g1 g2
      rw [ite_eq_right (by rw [a3]; exact M.bp_dg hs hw _), ite_eq_right (by rw [a2]; simp)]
        at g1 g2
      left; exact ⟨a1, by rw [g2]; exact a2, g1.trans a3⟩
    · have hc := hcl2 i (M.A_mono (by omega) hi) a1
      have hd : M.P.dg (L 0 (M.cl w i)) ≠ 4 := fun h => by
        have := (hL.deg 0 _ (by omega) (by omega)).1 h; omega
      rw [a3] at hJ g1 g2
      unfold dF at g1 g2
      rw [ite_eq_right hd, ite_eq_left a2] at g1 g2
      obtain ⟨r1, e, r2, r3⟩ := inw_col hL (hcl i) hc (hJ (Or.inl hd)) ⟨.Fi, 0, (M.σ pr.o7 i).e, 0⟩
      rw [r1] at g1; rw [r2] at g2
      right; exact ⟨a1, by rw [g2], g1, by rw [g2]; exact r3⟩
  have hI1 : M.FiI w L 1 := by
    refine ⟨fun i hi => ?_, fun i j hi hj ki => ?_, fun i hi hn => ?_⟩
    rotate_left 2
    · rcases h1a i hi with ⟨-, a2, -⟩ | ⟨a1, -⟩
      · exact absurd a2 hn
      · exact hcl2 i (M.A_mono (by omega) hi) a1
    · rcases h1a i hi with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3, a4⟩
      · left; exact ⟨a2, a1, a3⟩
      · right; left
        refine ⟨a2, 0, rfl, a3, a4, ?_⟩
        have hc := hcl2 i (M.A_mono (by omega) hi) a1
        have hmem : ∀ a ∈ M.S w 1 (M.cl w i), a ∈ M.F pr.o5 w ∧ Nb pr.s ≤ M.r pr.o5 w a ∧
            M.cl w a = M.cl w i := by
          intro a ha
          obtain ⟨-, b1, b2, b3⟩ := Finset.mem_filter.1 ha
          refine ⟨hF a (M.A_mono (by omega) b1), ?_, b3⟩
          rcases h1a a b1 with ⟨-, c2, -⟩ | ⟨c1, -⟩
          · rw [c2] at b2; exact absurd b2 (by simp)
          · exact c1
        have hle : (M.S w 1 (M.cl w i)).card ≤ (Finset.range (pr.s - 2)).card := by
          apply Finset.card_le_card_of_injOn
            (fun a => (M.r pr.o5 w a - Nb pr.s) % (pr.s - 2))
          · intro a _
            exact Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ (by have := hcl i; omega)))
          · intro a ha b hb hab
            obtain ⟨a1, a2, a3⟩ := hmem a ha
            obtain ⟨b1, b2, b3⟩ := hmem b hb
            have e : M.cl w a = M.cl w b := a3.trans b3.symm
            unfold cl at e
            have e1 := Nat.div_add_mod (M.r pr.o5 w a - Nb pr.s) (pr.s - 2)
            have e2 := Nat.div_add_mod (M.r pr.o5 w b - Nb pr.s) (pr.s - 2)
            have e3 : (M.r pr.o5 w a - Nb pr.s) / (pr.s - 2) =
              (M.r pr.o5 w b - Nb pr.s) / (pr.s - 2) := by omega
            simp only at hab
            rw [e3, hab, e2] at e1
            exact M.r_inj a1 b1 (by omega)
        rw [Finset.card_range] at hle
        have := hcl i
        omega
    · rcases h1a i hi with ⟨-, a2, -⟩ | ⟨-, a2, -⟩ <;> rw [a2] at ki <;> exact absurd ki (by simp)
  have all : ∀ t, 1 ≤ t → t ≤ pr.s → M.FiI w L t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro _; exact hI1
    | succ t ht ih => intro h; exact M.fill1 hL hcl ht (by omega) (ih (by omega))
  have hI := all pr.s (by omega) le_rfl
  have fin : ∀ i, M.A pr.o8 i →
      ((M.σ pr.o8 i).kd = .Pl ∧ M.r pr.o5 w i < Nb pr.s ∧ M.h pr.o8 i = M.bp w (M.r pr.o5 w i)) ∨
      ((M.σ pr.o8 i).kd = .Dn ∧ M.P.dg (M.h pr.o8 i) = 4) := by
    intro i hi
    rcases hI.kinds i hi with h | ⟨-, t0, -, -, -, h⟩ | ⟨h, t', h1, h2, h3, h4⟩
    · left; exact h
    · omega
    · right
      have hc := hI.col i hi (by rw [h]; simp)
      have hc0 := hcl i
      refine ⟨h, ?_⟩
      rw [show M.h pr.o8 i = _ from h4]
      exact (hL.deg _ _ (by omega) (by omega)).2 (by omega)
  intro i j hi hj he
  have h0 : ∀ a, M.A pr.o8 a → a ∈ M.F pr.o5 w := fun a ha => hF a (M.A_mono (by omega) ha)
  rcases fin i hi with ⟨-, a2, a3⟩ | ⟨a1, a2⟩ <;> rcases fin j hj with ⟨-, b2, b3⟩ | ⟨b1, b2⟩
  · exact M.r_inj (h0 i hi) (h0 j hj)
      (rs_inj M.P hs (M.rst_corner hw) a2 b2 (a3.symm.trans (he.trans b3)))
  · rw [← he, a3] at b2; exact absurd b2 (M.bp_dg hs hw _)
  · rw [he, b3] at a2; exact absurd a2 (M.bp_dg hs hw _)
  · exact hI.dn i j hi hj a1 b1 he

/-! ## The first decision and the end -/

theorem home (hB : ∀ i, M.lab i < 2 ^ pr.B) : ∃ w, M.P.dg w = 2 ∧
    (∀ i, M.A pr.o1 i → ((M.σ pr.o1 i).kd = .I ∧ M.P.dg (M.h pr.o1 i) = 4) ∨
      ((M.σ pr.o1 i).kd = .Mv ∧ M.h pr.o1 i = w)) ∧
    ∀ i j, M.A pr.o1 i → M.A pr.o1 j → (M.σ pr.o1 i).kd = .I → (M.σ pr.o1 j).kd = .I →
      M.h pr.o1 i = M.h pr.o1 j → i = j := by
  obtain ⟨p1, p2⟩ := M.phase1 hs
  have hle : pr.o0 ≤ pr.o1 := Nat.le_add_right _ _
  obtain ⟨g1, w, hw, g2⟩ := M.gather hs M.isG0 hB (fun i hi hk => by
    rcases p1 i hi with ⟨h, -⟩ | ⟨-, h⟩
    · rw [h] at hk; rcases hk with h | h | h <;> exact absurd h (by simp)
    · exact h)
  have key : ∀ i, M.A pr.o1 i → ((M.σ pr.o0 i).kd = .I ∧ M.P.dg (M.h pr.o0 i) = 4 ∧
      M.h pr.o1 i = M.h pr.o0 i ∧ M.σ pr.o1 i = M.σ pr.o0 i) ∨
      ((M.σ pr.o1 i).kd = .Mv ∧ M.h pr.o1 i = w) := by
    intro i hi
    rcases p1 i (M.A_mono hle hi) with ⟨h, h'⟩ | ⟨h, -⟩
    · left; exact ⟨h, h', g1 i hi (by rw [h]; rintro (h | h | h) <;> exact absurd h (by simp))⟩
    · right; exact g2 i hi (Or.inl h)
  refine ⟨w, hw, fun i hi => ?_, fun i j hi hj ki kj he => ?_⟩
  · rcases key i hi with ⟨h1, h2, h3, h4⟩ | h
    · left; rw [h4, h3]; exact ⟨h1, h2⟩
    · right; exact h
  · rcases key i hi with ⟨h1, h2, h3, h4⟩ | ⟨h, -⟩
    · rcases key j hj with ⟨l1, l2, l3, l4⟩ | ⟨h, -⟩
      · exact p2 i j (M.A_mono hle hi) (M.A_mono hle hj) h1 l1 (h3.symm.trans (he.trans l3))
      · rw [h] at kj; exact absurd kj (by simp)
    · rw [h] at ki; exact absurd ki (by simp)

/-- **Dispersion at the end of the program.** -/
theorem placed (hk : k ≤ pr.s * pr.s) (hB : ∀ i, M.lab i < 2 ^ pr.B) :
    ∀ i j, M.A pr.o8 i → M.A pr.o8 j → M.h pr.o8 i = M.h pr.o8 j → i = j := by
  have e8 : pr.o8 = pr.o7 + pr.s := rfl
  have e7 : pr.o7 = pr.o5 + 1 + Nb pr.s := rfl
  have e5 : pr.o5 = pr.o4 + pr.gl := rfl
  have e4 : pr.o4 = pr.o3 + pr.s := rfl
  have e3 : pr.o3 = pr.o1 + 1 + Nb pr.s := rfl
  have hNe : Nb pr.s = 4 * (pr.s - 1) := rfl
  obtain ⟨w, hw, h1, h1'⟩ := M.home hs hB
  have hst := M.rst_corner hw
  obtain ⟨L, hL⟩ := exists_chart M.P hs hst hw
  -- the first decision
  have hD : ∀ i, M.A (pr.o1 + 1) i →
      ((M.σ pr.o1 i).kd = .I ∧ M.h (pr.o1 + 1) i = M.h pr.o1 i ∧
        M.σ (pr.o1 + 1) i = M.σ pr.o1 i) ∨
      (i ∈ M.F pr.o1 w ∧ M.h (pr.o1 + 1) i = w ∧ M.σ (pr.o1 + 1) i =
        if (M.F pr.o1 w).card ≤ Nb pr.s then ⟨.Pl, 0, none, M.r pr.o1 w i⟩
        else if M.r pr.o1 w i < 3 * (pr.s - 2) then ⟨.S0, 0, none, 1 + M.r pr.o1 w i / 3⟩
        else ⟨.Mv, 0, none, 0⟩) := by
    intro i hi
    obtain ⟨C, J, hC, -, g1, g2⟩ := M.sweep_step (τ := pr.o1) (by omega)
      (fun d arr lab me C J => dec_D1 pr d arr lab me C J) hi
    unfold dD1 at g1 g2
    rcases h1 i (M.A_mono (by omega) hi) with ⟨k1, -⟩ | ⟨k1, k2⟩
    · rw [ite_eq_right (by rw [k1]; simp)] at g1 g2
      left; exact ⟨k1, g1, g2⟩
    · rw [k2] at hC g1
      have hc : (C.filter fun x => x.2.kd = .Mv).card = (M.F pr.o1 w).card := by
        rw [← M.card_F hC]
      rw [ite_eq_left k1, M.rk_eq hC, hc] at g1 g2
      right
      refine ⟨M.mem_F.2 ⟨M.AS _ _ hi, k2, k1⟩, ?_⟩
      split_ifs at g1 g2 ⊢ <;> exact ⟨g1, g2⟩
  -- the walk
  have wk : ∀ i, M.A pr.o3 i → M.X (pr.o1 + 1) i = (w, none) →
      ((M.σ (pr.o1 + 1) i).kd = .Pl ∨ (M.σ (pr.o1 + 1) i).kd = .S0) →
      (M.σ (pr.o1 + 1) i).c ≤ Nb pr.s →
      (M.σ pr.o3 i).kd = (M.σ (pr.o1 + 1) i).kd ∧
        M.h pr.o3 i = M.bp w (M.σ (pr.o1 + 1) i).c ∧ (M.σ pr.o3 i).c = 0 := by
    intro i hi hX hkd hc
    obtain ⟨w1, w2, w3⟩ := (M.walk hs (a := pr.o1 + 1) (by omega)
      (fun u hu d arr lab me C J => dec_W1 pr d arr lab me C J hu)
      (i := i) (fun _ => by rw [hX]; exact hst) (Nb pr.s) le_rfl hi).1
      (by rcases hkd with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h))
    rw [hX, show min (Nb pr.s) (M.σ (pr.o1 + 1) i).c = (M.σ (pr.o1 + 1) i).c by omega] at w2
    exact ⟨w1, congrArg Prod.fst w2, w3.trans (by omega)⟩
  have wn : ∀ i, M.A pr.o3 i →
      ((M.σ (pr.o1 + 1) i).kd = .I ∨ (M.σ (pr.o1 + 1) i).kd = .Mv) →
      M.h pr.o3 i = M.h (pr.o1 + 1) i ∧ M.σ pr.o3 i = M.σ (pr.o1 + 1) i := by
    intro i hi hkd
    have hn : ¬ Wk (M.σ (pr.o1 + 1) i).kd := by
      rcases hkd with h | h <;> rw [h] <;> rintro (h | h | h) <;> exact absurd h (by simp)
    exact (M.walk hs (a := pr.o1 + 1) (by omega)
      (fun u hu d arr lab me C J => dec_W1 pr d arr lab me C J hu)
      (i := i) (fun h => absurd h hn) (Nb pr.s) le_rfl hi).2 hn
  by_cases hm : (M.F pr.o1 w).card ≤ Nb pr.s
  · -- few movers: they all find a place on the border
    have h3 : ∀ i, M.A pr.o3 i →
        ((M.σ pr.o3 i).kd = .I ∧ (M.σ pr.o1 i).kd = .I ∧ M.h pr.o3 i = M.h pr.o1 i) ∨
        (((M.σ pr.o3 i).kd = .Pl ∧ (M.σ pr.o3 i).c = 0) ∧ i ∈ M.F pr.o1 w ∧
          M.h pr.o3 i = M.bp w (M.r pr.o1 w i)) := by
      intro i hi
      rcases hD i (M.A_mono (by omega) hi) with ⟨d1, d2, d3⟩ | ⟨d1, d2, d3⟩
      · obtain ⟨n1, n2⟩ := wn i hi (Or.inl (by rw [d3]; exact d1))
        left; exact ⟨by rw [n2, d3]; exact d1, d1, n1.trans d2⟩
      · rw [ite_eq_left hm] at d3
        have := M.r_lt d1
        obtain ⟨n1, n2, n3⟩ := wk i hi (Prod.ext d2 (by unfold X; rw [d3]))
          (Or.inl (by rw [d3])) (by rw [d3]; simp only; omega)
        rw [d3] at n1 n2
        right; exact ⟨⟨n1, n3⟩, d1, n2⟩
    have hQ := M.quiet (fun i hi => (h3 i hi).imp (fun h => h.1) (fun h => h.1))
      (pr.o8 - pr.o3) (by omega)
    rw [show pr.o3 + (pr.o8 - pr.o3) = pr.o8 by omega] at hQ
    have up : ∀ i, M.A pr.o8 i → M.A pr.o3 i := fun i h => M.A_mono (by omega) h
    have up1 : ∀ i, M.A pr.o8 i → M.A pr.o1 i := fun i h => M.A_mono (by omega) h
    have dI : ∀ i, M.A pr.o8 i → (M.σ pr.o1 i).kd = .I → M.P.dg (M.h pr.o1 i) = 4 := by
      intro i hi h
      rcases h1 i (up1 i hi) with ⟨-, h'⟩ | ⟨h', -⟩
      · exact h'
      · rw [h] at h'; exact absurd h' (by simp)
    intro i j hi hj he
    rw [(hQ i hi).1, (hQ j hj).1] at he
    rcases h3 i (up i hi) with ⟨-, a1, a2⟩ | ⟨-, a1, a2⟩ <;>
      rcases h3 j (up j hj) with ⟨-, b1, b2⟩ | ⟨-, b1, b2⟩
    · exact h1' i j (up1 i hi) (up1 j hj) a1 b1 (a2.symm.trans (he.trans b2))
    · have := dI i hi a1
      rw [← a2, he, b2] at this; exact absurd this (M.bp_dg hs hw _)
    · have := dI j hj b1
      rw [← b2, ← he, a2] at this; exact absurd this (M.bp_dg hs hw _)
    · have l1 := M.r_lt a1
      have l2 := M.r_lt b1
      exact M.r_inj a1 b1 (rs_inj M.P hs hst (by omega) (by omega)
        (a2.symm.trans (he.trans b2)))
  · -- many movers: the interior is swept
    have h3 : ∀ i, M.A pr.o3 i →
        ((M.σ pr.o3 i).kd = .I ∧ M.P.dg (M.h pr.o3 i) = 4) ∨
        (i ∈ M.F pr.o1 w ∧ 3 * (pr.s - 2) ≤ M.r pr.o1 w i ∧
          (M.σ pr.o3 i).kd = .Mv ∧ M.h pr.o3 i = w) ∨
        (i ∈ M.F pr.o1 w ∧ M.r pr.o1 w i < 3 * (pr.s - 2) ∧ (M.σ pr.o3 i).kd = .S0 ∧
          M.h pr.o3 i = L 0 (1 + M.r pr.o1 w i / 3)) := by
      intro i hi
      rcases hD i (M.A_mono (by omega) hi) with ⟨d1, d2, d3⟩ | ⟨d1, d2, d3⟩
      · obtain ⟨n1, n2⟩ := wn i hi (Or.inl (by rw [d3]; exact d1))
        left
        refine ⟨by rw [n2, d3]; exact d1, ?_⟩
        rcases h1 i (M.A_mono (by omega) hi) with ⟨-, h'⟩ | ⟨h', -⟩
        · rw [n1, d2]; exact h'
        · rw [d1] at h'; exact absurd h' (by simp)
      · rw [ite_eq_right hm] at d3
        by_cases hr : M.r pr.o1 w i < 3 * (pr.s - 2)
        · rw [ite_eq_left hr] at d3
          obtain ⟨n1, n2, -⟩ := wk i hi (Prod.ext d2 (by unfold X; rw [d3]))
            (Or.inr (by rw [d3])) (by rw [d3]; simp only; omega)
          rw [d3] at n1 n2
          right; right; exact ⟨d1, hr, n1, n2.trans (hL.top (1 + M.r pr.o1 w i / 3) (by omega))⟩
        · rw [ite_eq_right hr] at d3
          obtain ⟨n1, n2⟩ := wn i hi (Or.inr (by rw [d3]))
          right; left; exact ⟨d1, by omega, by rw [n2, d3], n1.trans d2⟩
    have hS := M.sweep0 hs hL hw
      (fun i hi => by
        rcases h3 i hi with h | ⟨-, -, h⟩ | ⟨-, hr, h, h'⟩
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨h, _, by omega, by omega, h'⟩))
      (fun j hj hj' => by
        have get : ∀ q < 3, ∃ a ∈ M.F pr.o1 w, M.r pr.o1 w a = 3 * (j - 1) + q := fun q hq =>
          M.r_surj (by omega)
        have ok : ∀ q < 3, ∀ a ∈ M.F pr.o1 w, M.r pr.o1 w a = 3 * (j - 1) + q → M.A pr.o4 a →
            (M.σ pr.o3 a).kd = .S0 ∧ M.h pr.o3 a = L 0 j := by
          intro q hq a ha hr h4
          rcases h3 a (M.A_mono (by omega) h4) with ⟨hI, hI'⟩ | ⟨-, h, -⟩ | ⟨-, -, h, h'⟩
          · exfalso
            rcases hD a (M.A_mono (by omega) h4) with ⟨d1, -⟩ | ⟨-, d2, d3⟩
            · rw [(M.mem_F.1 ha).2.2] at d1; exact absurd d1 (by simp)
            · rw [ite_eq_right hm, ite_eq_left (by omega)] at d3
              obtain ⟨n1, -⟩ := wk a (M.A_mono (by omega) h4) (Prod.ext d2 (by unfold X; rw [d3]))
                (Or.inr (by rw [d3])) (by rw [d3]; simp only; omega)
              rw [d3, hI] at n1; exact absurd n1 (by simp)
          · omega
          · exact ⟨h, by rw [h', show 1 + M.r pr.o1 w a / 3 = j by omega]⟩
        obtain ⟨a, a1, a2⟩ := get 0 (by omega)
        obtain ⟨b, b1, b2⟩ := get 1 (by omega)
        obtain ⟨c, c1, c2⟩ := get 2 (by omega)
        have hab : a ≠ b := by rintro rfl; omega
        have hac : a ≠ c := by rintro rfl; omega
        have hbc : b ≠ c := by rintro rfl; omega
        have O := fun x y => M.one pr.o4 pr.o4 x y
        by_cases ha : M.A pr.o4 a
        · by_cases hb : M.A pr.o4 b
          · exact ⟨a, b, hab, ha, hb, ok 0 (by omega) a a1 a2 ha, ok 1 (by omega) b b1 b2 hb⟩
          · have hc : M.A pr.o4 c := by
              by_contra hc; exact hbc (O b c hb hc)
            exact ⟨a, c, hac, ha, hc, ok 0 (by omega) a a1 a2 ha, ok 2 (by omega) c c1 c2 hc⟩
        · have hb : M.A pr.o4 b := by
            by_contra hb; exact hab (O a b ha hb)
          have hc : M.A pr.o4 c := by
            by_contra hc; exact hac (O a c ha hc)
          exact ⟨b, c, hbc, hb, hc, ok 1 (by omega) b b1 b2 hb, ok 2 (by omega) c c1 c2 hc⟩)
    have h4 := M.sweep_end hs hL hw hS
    obtain ⟨-, w', hw', g⟩ := M.gather hs M.isG4 hB (fun i hi _ => (h4 i hi).2)
    exact M.fill hs hk hw' (fun i hi => g i hi (h4 i (M.A_mono (by omega) hi)).1)

end MRun

end MobilityMatters.Survey.Dispersion.CrashGridSqrt

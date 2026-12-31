module

public import MobilityMatters.Survey.Dispersion.CrashGridSqrt.Reach

@[expose] public section

/-!
# Crash-tolerant dispersion on unoriented square grids: gathering at a corner

Helper file of hub task 6075 (row `obligation_Banerjee2024UnorientedGrids_crash_grid_0` of the
variant `crash_grid`; the row and all declared deviations are in `Rows/CrashGrid.lean`).  The
algorithm is **not** that of the source ([Banerjee2024UnorientedGrids] Alg. 3, pp. 13-14):
it is an own algorithm with the bounds of its Theorem 12 (p. 17), for at most one crash.

| source | Lean name | status |
|---|---|---|
| one tour: groups stay groups, and without a crash all labels agree in one more bit (own) | `MRun.tour_end` | PROVED |
| after two passes over the bits there is one group (own) | `MRun.sm_end` | PROVED |
| at the end all robots that take part are at one corner (own) | `MRun.gather` | PROVED |

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.Dispersion.CrashGridSqrt

open Classical
open MobilityMatters.Graphs.AgentsRound

namespace MRun
variable {pr : Par} {k : ℕ} (M : MRun pr k)

/-- The macro-steps from `o` on are a gathering. -/
def IsG (_M : MRun pr k) (o : ℕ) : Prop := o + pr.gl ≤ pr.o8 ∧
  ∀ u < pr.gl, ∀ d arr lab me C J, dec pr (o + u) d arr lab me C J = dG pr u d arr me C J

/-- The border state of an agent. -/
def X (τ : ℕ) (i : Fin k) : V pr.s × Option P4 := (M.h τ i, (M.σ τ i).e)

/-- `i` is a live mover. -/
def Lm (τ : ℕ) (i : Fin k) : Prop := M.A τ i ∧ (M.σ τ i).kd = .Mv

/-- The invariant between two tours: the group labels name the home nodes. -/
structure BInv (τ : ℕ) : Prop where
  ring : ∀ i, M.Lm τ i → RSt M.P (M.X τ i)
  bd : ∀ i, M.Lm τ i → (M.σ τ i).g < 2 ^ pr.B
  gh : ∀ i j, M.Lm τ i → M.Lm τ j → ((M.σ τ i).g = (M.σ τ j).g ↔ M.h τ i = M.h τ j)
  ge : ∀ i j, M.Lm τ i → M.Lm τ j → (M.σ τ i).g = (M.σ τ j).g → (M.σ τ i).e = (M.σ τ j).e

/-- The step of a gathering. -/
theorem gstep {o u : ℕ} (hG : M.IsG o) (hu : u < pr.gl) {i : Fin k} (hi : M.A (o + u + 1) i) :
    ∃ C J, M.View (o + u) (M.h (o + u) i) C ∧
      (M.P.dg (M.h (o + u) i) ≠ 4 → Good M.P J (M.h (o + u) i)) ∧
      M.h (o + u + 1) i = mv M.P (M.h (o + u) i) (dG pr u (M.P.dg (M.h (o + u) i))
        (M.P.rv (M.h (o + u) i)) (M.σ (o + u) i) C J).2 ∧
      M.σ (o + u + 1) i = (dG pr u (M.P.dg (M.h (o + u) i))
        (M.P.rv (M.h (o + u) i)) (M.σ (o + u) i) C J).1 := by
  obtain ⟨C, J, hC, hJ, h1, h2⟩ := M.step (o + u) i (by have := hG.1; omega) hi
  rw [hG.2 u hu] at h1 h2
  exact ⟨C, J, hC, fun h => hJ (Or.inl h), h1, h2⟩

/-- An agent outside the gathering does nothing. -/
theorem gskip {o u : ℕ} (hG : M.IsG o) (hu : u < pr.gl) {i : Fin k} (hi : M.A (o + u + 1) i)
    (hk : ¬ Gk (M.σ (o + u) i).kd) :
    M.h (o + u + 1) i = M.h (o + u) i ∧ M.σ (o + u + 1) i = M.σ (o + u) i := by
  obtain ⟨C, J, -, -, h1, h2⟩ := M.gstep hG hu hi
  have hm : (M.σ (o + u) i).kd ≠ .Mv := fun h => hk (Or.inl h)
  have : dG pr u (M.P.dg (M.h (o + u) i)) (M.P.rv (M.h (o + u) i)) (M.σ (o + u) i) C J =
      (M.σ (o + u) i, none) := by
    unfold dG dT
    simp [hm, hk]
  rw [this] at h1 h2; exact ⟨h1, h2⟩

theorem gskip_all {o : ℕ} (hG : M.IsG o) {i : Fin k} (hk : ¬ Gk (M.σ o i).kd) :
    ∀ u, u ≤ pr.gl → M.A (o + u) i → M.h (o + u) i = M.h o i ∧ M.σ (o + u) i = M.σ o i := by
  intro u
  induction u with
  | zero => intro _ _; exact ⟨rfl, rfl⟩
  | succ u ih =>
    intro hu hi
    obtain ⟨h1, h2⟩ := ih (by omega) (M.A_mono (by omega) hi)
    obtain ⟨g1, g2⟩ := M.gskip hG (by omega) hi (by rw [h2]; exact hk)
    exact ⟨g1.trans h1, g2.trans h2⟩

/-- The first macro-step: the group label is the least label at the node. -/
theorem gsetup {o : ℕ} (hG : M.IsG o) (hB : ∀ i, M.lab i < 2 ^ pr.B)
    (hr : ∀ i, M.A o i → Gk (M.σ o i).kd → M.P.dg (M.h o i) ≤ 3) :
    M.BInv (o + 1) ∧ ∀ i, M.A (o + 1) i → Gk (M.σ o i).kd → (M.σ (o + 1) i).kd = .Mv := by
  have hgl : 0 < pr.gl := by unfold Par.gl; omega
  have key : ∀ i, M.A (o + 1) i → Gk (M.σ o i).kd → M.h (o + 1) i = M.h o i ∧
      ∃ z, M.A' o z ∧ M.h o z = M.h o i ∧ Gk (M.σ o z).kd ∧
        (∀ a, M.A' o a → M.h o a = M.h o i → Gk (M.σ o a).kd → M.lab z ≤ M.lab a) ∧
        M.σ (o + 1) i = ⟨.Mv, M.lab z, none, 0⟩ := by
    intro i hi hk
    obtain ⟨C, J, hC, -, h1, h2⟩ := M.gstep (u := 0) hG hgl hi
    simp only [Nat.add_zero] at hC h1 h2
    obtain ⟨z, z1, z2, z3, z4, z5⟩ := M.mn_view hC (fun x => Gk x.2.kd) (M.AS _ _ hi) rfl hk
    unfold dG at h1 h2
    rw [ite_eq_left rfl, ite_eq_left hk] at h1 h2
    exact ⟨h1, z, z1, z2, z3, z5, by rw [h2]; simp only; rw [← z4]⟩
  have back : ∀ i, M.Lm (o + 1) i → M.A (o + 1) i ∧ Gk (M.σ o i).kd := by
    rintro i ⟨hi, hk⟩
    refine ⟨hi, ?_⟩
    by_contra hn
    have := (M.gskip (u := 0) hG hgl hi hn).2
    rw [this] at hk
    exact hn (Or.inl hk)
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun i hi hk => by obtain ⟨-, z, -, -, -, -, h⟩ := key i hi hk; rw [h]⟩
  · intro i hi
    obtain ⟨h1, h2⟩ := back i hi
    obtain ⟨k1, z, -, -, -, -, k2⟩ := key i h1 h2
    refine ⟨?_, fun p hp => ?_⟩
    · show M.P.dg (M.h (o + 1) i) ≤ 3
      rw [k1]; exact hr i (M.AA _ _ (M.AS _ _ h1)) h2
    · have : (M.σ (o + 1) i).e = some p := hp
      rw [k2] at this; exact absurd this (by simp)
  · intro i hi
    obtain ⟨h1, h2⟩ := back i hi
    obtain ⟨-, z, -, -, -, -, k2⟩ := key i h1 h2
    rw [k2]; exact hB z
  · intro i j hi hj
    obtain ⟨h1, h2⟩ := back i hi
    obtain ⟨g1, g2⟩ := back j hj
    obtain ⟨k1, z, z1, z2, z3, z4, k2⟩ := key i h1 h2
    obtain ⟨l1, y, y1, y2, y3, y4, l2⟩ := key j g1 g2
    rw [k1, l1, k2, l2]
    constructor
    · intro h; have : z = y := M.hlab h
      subst this; exact z2.symm.trans y2
    · intro h
      exact le_antisymm (z4 y y1 (y2.trans h.symm) y3) (y4 z z1 (z2.trans h) z3)
  · intro i j hi hj _
    obtain ⟨h1, h2⟩ := back i hi
    obtain ⟨g1, g2⟩ := back j hj
    obtain ⟨-, z, -, -, -, -, k2⟩ := key i h1 h2
    obtain ⟨-, y, -, -, -, -, l2⟩ := key j g1 g2
    rw [k2, l2]

/-- The agent `i` has the group data of the agent `j` at the start `t0` of the tour. -/
def Like (t0 τ : ℕ) (i j : Fin k) : Prop :=
  M.Lm t0 j ∧ M.h τ i = M.h t0 j ∧ (M.σ τ i).g = (M.σ t0 j).g ∧ (M.σ τ i).e = (M.σ t0 j).e

/-- The state of a mover after `u` steps of the tour for the bit `b`. -/
def Tst (t0 b u : ℕ) (i : Fin k) : Prop :=
  (M.σ (t0 + u) i).kd = .Mv ∧
    ((∃ j, M.Like t0 (t0 + u) i j ∧ (M.σ t0 j).g.testBit b = false ∧
        ((M.σ t0 i).g.testBit b = false → j = i)) ∨
      ((M.σ t0 i).g.testBit b = true ∧ (M.σ (t0 + u) i).g = (M.σ t0 i).g ∧
        M.X (t0 + u) i = (rs M.P)^[u] (M.X t0 i) ∧
        ∀ u' < u, ∀ a, M.A' (t0 + u') a → M.Lm t0 a →
          M.h t0 a = ((rs M.P)^[u'] (M.X t0 i)).1 → (M.σ t0 a).g.testBit b = true))

variable (hs : 2 ≤ pr.s)
include hs

theorem tour {t0 b : ℕ}
    (hstep : ∀ u < Nb pr.s, ∀ i, M.A (t0 + u + 1) i →
      ∃ C J, M.View (t0 + u) (M.h (t0 + u) i) C ∧
      (M.P.dg (M.h (t0 + u) i) ≠ 4 → Good M.P J (M.h (t0 + u) i)) ∧
      M.h (t0 + u + 1) i = mv M.P (M.h (t0 + u) i) (dT b (M.P.dg (M.h (t0 + u) i))
        (M.P.rv (M.h (t0 + u) i)) (M.σ (t0 + u) i) C J).2 ∧
      M.σ (t0 + u + 1) i = (dT b (M.P.dg (M.h (t0 + u) i))
        (M.P.rv (M.h (t0 + u) i)) (M.σ (t0 + u) i) C J).1)
    (hI : M.BInv t0) : ∀ u, u ≤ Nb pr.s →
      (∀ i, M.A (t0 + u) i → (M.σ t0 i).kd = .Mv → M.Tst t0 b u i) ∧
      (∀ i, M.A (t0 + u) i → (M.σ t0 i).kd ≠ .Mv → (M.σ (t0 + u) i).kd ≠ .Mv) := by
  intro u
  induction u with
  | zero =>
    intro _
    refine ⟨fun i hi hk => ⟨hk, ?_⟩, fun i _ h => h⟩
    cases hb : (M.σ t0 i).g.testBit b
    · left; exact ⟨i, ⟨⟨hi, hk⟩, rfl, rfl, rfl⟩, hb, fun _ => rfl⟩
    · right; exact ⟨rfl, rfl, rfl, fun u' h => absurd h (Nat.not_lt_zero _)⟩
  | succ u ih =>
    intro hu
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    constructor
    · intro i hi hk
      have hi' := M.AS _ _ (show M.A (t0 + u + 1) i from hi)
      have hiu := M.AA _ _ hi'
      have hi0 : M.Lm t0 i := ⟨M.A_mono (by omega) hiu, hk⟩
      obtain ⟨C, J, hC, hJ, h1, h2⟩ := hstep u (by omega) i hi
      obtain ⟨k1, k2⟩ := ih1 i hiu hk
      unfold Tst
      rw [show t0 + (u + 1) = t0 + u + 1 by omega]
      rcases k2 with ⟨j, ⟨j1, j2, j3, j4⟩, j5, j6⟩ | ⟨t1, t2, t3, t4⟩
      · unfold dT at h1 h2
        rw [ite_eq_right (by rw [j3, j5]; simp)] at h1 h2
        rw [h2]
        exact ⟨k1, Or.inl ⟨j, ⟨j1, h1.trans j2, by rw [h2]; exact j3,
          by rw [h2]; exact j4⟩, j5, j6⟩⟩
      · unfold dT at h1 h2
        rw [ite_eq_left ⟨k1, by rw [t2]; exact t1⟩] at h1 h2
        by_cases hx : ∃ x ∈ C, x.2.kd = .Mv ∧ x.2.g.testBit b = false
        · rw [dite_eq_left hx] at h1 h2
          obtain ⟨c1, c2, c3⟩ := hx.choose_spec
          obtain ⟨a, a1, a2, a3⟩ := (hC _).1 c1
          rw [← a3] at h2 c2 c3
          simp only at h1 h2 c2 c3
          have ha0 : (M.σ t0 a).kd = .Mv := by
            by_contra hn; exact ih2 a (M.AA _ _ a1) hn c2
          obtain ⟨-, l⟩ := ih1 a (M.AA _ _ a1) ha0
          rcases l with ⟨j, ⟨j1, j2, j3, j4⟩, j5, -⟩ | ⟨l1, l2, -, -⟩
          · rw [h2]
            refine ⟨c2, Or.inl ⟨j, ⟨j1, ?_, by rw [h2]; exact j3, by rw [h2]; exact j4⟩, j5,
              fun h => by rw [t1] at h; exact absurd h (by simp)⟩⟩
            exact (h1.trans a2.symm).trans j2
          · rw [l2, l1] at c3; exact absurd c3 (by simp)
        · rw [dite_eq_right hx] at h1 h2
          have hst := rs_state M.P hs (hI.ring i hi0) u
          rw [← t3] at hst
          have hd : M.P.dg (M.h (t0 + u) i) ≠ 4 := by
            have : M.P.dg (M.h (t0 + u) i) ≤ 3 := hst.1
            omega
          obtain ⟨r1, r2⟩ := ringP_spec (hJ hd) (M.σ (t0 + u) i)
          rw [r1] at h1
          rw [r2] at h2
          have hX : M.X (t0 + u + 1) i = (rs M.P)^[u + 1] (M.X t0 i) := by
            rw [Function.iterate_succ_apply', ← t3]
            exact Prod.ext h1 (by show (M.σ (t0 + u + 1) i).e = _; rw [h2]; rfl)
          refine ⟨by rw [h2]; exact k1, Or.inr ⟨t1, by rw [h2]; exact t2, hX, ?_⟩⟩
          intro u' hu' a ha hla hh
          rcases Nat.lt_succ_iff_lt_or_eq.1 hu' with h | rfl
          · exact t4 u' h a ha hla hh
          · by_contra hb
            have hb' : (M.σ t0 a).g.testBit b = false := by simpa using hb
            obtain ⟨m1, m2⟩ := ih1 a (M.AA _ _ ha) hla.2
            rcases m2 with ⟨j, ⟨j1, j2, j3, j4⟩, j5, j6⟩ | ⟨l1, -⟩
            · obtain rfl := j6 hb'
              apply hx
              refine ⟨_, (hC _).2 ⟨j, ha, ?_, rfl⟩, m1, by simp only; rw [j3]; exact j5⟩
              rw [j2, hh, ← t3]; rfl
            · exact hb l1
    · intro i hi hk
      have hiu := M.AA _ _ (M.AS _ _ (show M.A (t0 + u + 1) i from hi))
      obtain ⟨C, J, -, -, -, h2⟩ := hstep u (by omega) i hi
      unfold dT at h2
      rw [ite_eq_right (fun h => ih2 i hiu hk h.1)] at h2
      rw [show t0 + (u + 1) = t0 + u + 1 by omega, h2]
      exact ih2 i hiu hk

/-- The start of the tour number `c`. -/
def tt (_M : MRun pr k) (o c : ℕ) : ℕ := o + 1 + Nb pr.s * c

omit hs in
theorem tt_succ (o c : ℕ) : M.tt o (c + 1) = M.tt o c + Nb pr.s := by
  unfold tt; rw [Nat.mul_succ]; omega

/-- **One tour**: the group labels still name the homes, no new label appears, and without a crash
all group labels then agree in the bit of the tour. -/
theorem tour_end {o c : ℕ} (hG : M.IsG o) (hc : c < 2 * pr.B) (hI : M.BInv (M.tt o c)) :
    M.BInv (M.tt o (c + 1)) ∧
      (∀ i, M.Lm (M.tt o (c + 1)) i → ∃ r, M.Lm (M.tt o c) r ∧
        (M.σ (M.tt o (c + 1)) i).g = (M.σ (M.tt o c) r).g) ∧
      (M.CF (M.tt o c) (M.tt o (c + 1)) → ∀ i j, M.Lm (M.tt o (c + 1)) i →
        M.Lm (M.tt o (c + 1)) j →
        (M.σ (M.tt o (c + 1)) i).g.testBit (c % pr.B) =
          (M.σ (M.tt o (c + 1)) j).g.testBit (c % pr.B)) := by
  have hN : 0 < Nb pr.s := by unfold Nb; omega
  have hcN : Nb pr.s * c + Nb pr.s ≤ 2 * (pr.B * Nb pr.s) := by
    calc Nb pr.s * c + Nb pr.s = Nb pr.s * (c + 1) := by ring
      _ ≤ Nb pr.s * (2 * pr.B) := Nat.mul_le_mul_left _ hc
      _ = _ := by ring
  have hstep : ∀ u < Nb pr.s, ∀ i, M.A (M.tt o c + u + 1) i →
      ∃ C J, M.View (M.tt o c + u) (M.h (M.tt o c + u) i) C ∧
      (M.P.dg (M.h (M.tt o c + u) i) ≠ 4 → Good M.P J (M.h (M.tt o c + u) i)) ∧
      M.h (M.tt o c + u + 1) i = mv M.P (M.h (M.tt o c + u) i)
        (dT (c % pr.B) (M.P.dg (M.h (M.tt o c + u) i))
        (M.P.rv (M.h (M.tt o c + u) i)) (M.σ (M.tt o c + u) i) C J).2 ∧
      M.σ (M.tt o c + u + 1) i = (dT (c % pr.B) (M.P.dg (M.h (M.tt o c + u) i))
        (M.P.rv (M.h (M.tt o c + u) i)) (M.σ (M.tt o c + u) i) C J).1 := by
    intro u hu i hi
    have e : M.tt o c + u = o + (1 + Nb pr.s * c + u) := by unfold tt; omega
    rw [e] at hi ⊢
    obtain ⟨C, J, h0, h1, h2, h3⟩ := M.gstep hG (by unfold Par.gl; omega) hi
    have hd : ∀ d arr me, dG pr (1 + Nb pr.s * c + u) d arr me C J =
        dT (c % pr.B) d arr me C J := by
      intro d arr me
      unfold dG
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 2
      rw [show 1 + Nb pr.s * c + u - 1 = Nb pr.s * c + u by omega, Nat.mul_add_div hN,
        Nat.div_eq_of_lt hu, Nat.add_zero]
    rw [hd] at h2 h3
    exact ⟨C, J, h0, h1, h2, h3⟩
  obtain ⟨T1, T2⟩ := M.tour hs hstep hI (Nb pr.s) le_rfl
  rw [← M.tt_succ] at T1 T2
  have hle : M.tt o c ≤ M.tt o (c + 1) := by rw [M.tt_succ]; omega
  -- each live mover has the data of a mover at the start of the tour
  have rep : ∀ i, M.Lm (M.tt o (c + 1)) i → ∃ r, M.Lm (M.tt o c) r ∧
      (M.σ (M.tt o (c + 1)) i).g = (M.σ (M.tt o c) r).g ∧
      M.h (M.tt o (c + 1)) i = M.h (M.tt o c) r ∧
      (M.σ (M.tt o (c + 1)) i).e = (if (M.σ (M.tt o c) r).g.testBit (c % pr.B) = true then
        ((rs M.P)^[Nb pr.s] (M.X (M.tt o c) r)).2 else (M.σ (M.tt o c) r).e) ∧
      ((M.σ (M.tt o c) r).g.testBit (c % pr.B) = true → r = i ∧
        ∀ u' < Nb pr.s, ∀ a, M.A' (M.tt o c + u') a → M.Lm (M.tt o c) a →
          M.h (M.tt o c) a = ((rs M.P)^[u'] (M.X (M.tt o c) i)).1 →
            (M.σ (M.tt o c) a).g.testBit (c % pr.B) = true) := by
    intro i hi
    have hk : (M.σ (M.tt o c) i).kd = .Mv := by
      by_contra hn; exact T2 i hi.1 hn hi.2
    have hi0 : M.Lm (M.tt o c) i := ⟨M.A_mono hle hi.1, hk⟩
    obtain ⟨-, h⟩ := T1 i hi.1 hk
    unfold Like at h
    rw [← M.tt_succ] at h
    rcases h with ⟨j, ⟨j1, j2, j3, j4⟩, j5, -⟩ | ⟨t1, t2, t3, t4⟩
    · exact ⟨j, j1, j3, j2, by rw [ite_eq_right (by rw [j5]; simp)]; exact j4,
        fun h => by rw [j5] at h; exact absurd h (by simp)⟩
    · refine ⟨i, hi0, t2, ?_, ?_, fun _ => ⟨rfl, t4⟩⟩
      · have := congrArg Prod.fst t3
        rw [rs_return M.P hs (hI.ring i hi0)] at this; exact this
      · rw [ite_eq_left t1, ← t3]; rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi
    obtain ⟨r, r1, r2, r3, r4, -⟩ := rep i hi
    have hX : M.X (M.tt o (c + 1)) i = if (M.σ (M.tt o c) r).g.testBit (c % pr.B) = true then
        ((rs M.P)^[Nb pr.s] (M.X (M.tt o c) r)) else M.X (M.tt o c) r := by
      split_ifs with hb
      · rw [ite_eq_left hb] at r4
        exact Prod.ext (r3.trans (rs_return M.P hs (hI.ring r r1)).symm) r4
      · rw [ite_eq_right hb] at r4
        exact Prod.ext r3 r4
    rw [hX]
    split_ifs
    · exact rs_state M.P hs (hI.ring r r1) _
    · exact hI.ring r r1
  · intro i hi
    obtain ⟨r, r1, r2, -⟩ := rep i hi
    rw [r2]; exact hI.bd r r1
  · intro i j hi hj
    obtain ⟨r, r1, r2, r3, -⟩ := rep i hi
    obtain ⟨q, q1, q2, q3, -⟩ := rep j hj
    rw [r2, q2, r3, q3]; exact hI.gh r q r1 q1
  · intro i j hi hj hg
    obtain ⟨r, r1, r2, r3, r4, -⟩ := rep i hi
    obtain ⟨q, q1, q2, q3, q4, -⟩ := rep j hj
    rw [r2, q2] at hg
    have e1 := (hI.gh r q r1 q1).1 hg
    have e2 := hI.ge r q r1 q1 hg
    have e3 : M.X (M.tt o c) r = M.X (M.tt o c) q := Prod.ext e1 e2
    rw [r4, q4, hg, e2, e3]
  · intro i hi
    obtain ⟨r, r1, r2, -⟩ := rep i hi
    exact ⟨r, r1, r2⟩
  · intro hF
    have half : ∀ i j, M.Lm (M.tt o (c + 1)) i → M.Lm (M.tt o (c + 1)) j →
        (M.σ (M.tt o (c + 1)) i).g.testBit (c % pr.B) = true →
        (M.σ (M.tt o (c + 1)) j).g.testBit (c % pr.B) = true := by
      intro i j hi hj hb
      obtain ⟨r, r1, r2, r3, r4, r5⟩ := rep i hi
      obtain ⟨q, q1, q2, -⟩ := rep j hj
      rw [r2] at hb
      obtain ⟨rfl, r6⟩ := r5 hb
      obtain ⟨u, hu, hh⟩ := rs_cover M.P hs (hI.ring r r1) (w := M.h (M.tt o c) q)
        (hI.ring q q1).1
      rw [q2]
      refine r6 u hu q ?_ q1 hh.symm
      apply M.AS
      exact M.A_mono (by rw [M.tt_succ]; omega) (hF q q1.1)
    intro i j hi hj
    cases h1 : (M.σ (M.tt o (c + 1)) i).g.testBit (c % pr.B) <;>
      cases h2 : (M.σ (M.tt o (c + 1)) j).g.testBit (c % pr.B)
    · rfl
    · rw [half j i hj hi h2] at h1; exact h1.symm
    · rw [half i j hi hj h1] at h2; exact h2
    · rfl

theorem binv_all {o : ℕ} (hG : M.IsG o) (hI : M.BInv (o + 1)) :
    ∀ c ≤ 2 * pr.B, M.BInv (M.tt o c) := by
  intro c
  induction c with
  | zero => intro _; exact hI
  | succ c ih => intro h; exact (M.tour_end hs hG h (ih (by omega))).1

/-- All live movers have the same group label. -/
def Sm (τ : ℕ) : Prop := ∀ i j, M.Lm τ i → M.Lm τ j → (M.σ τ i).g = (M.σ τ j).g

theorem sm_pass {o : ℕ} (hG : M.IsG o) (hI : M.BInv (o + 1)) {q : ℕ} (hq : q < 2)
    (hF : M.CF (M.tt o (q * pr.B)) (M.tt o ((q + 1) * pr.B))) : M.Sm (M.tt o ((q + 1) * pr.B)) := by
  have mono : ∀ {c d}, c ≤ d → M.tt o c ≤ M.tt o d := fun h => by
    unfold tt; exact Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _
  have hqB : (q + 1) * pr.B ≤ 2 * pr.B := Nat.mul_le_mul_right _ hq
  have e1 : (q + 1) * pr.B = q * pr.B + pr.B := by ring
  have key : ∀ b ≤ pr.B, ∀ b' < b, ∀ i j, M.Lm (M.tt o (q * pr.B + b)) i →
      M.Lm (M.tt o (q * pr.B + b)) j →
      (M.σ (M.tt o (q * pr.B + b)) i).g.testBit b' =
        (M.σ (M.tt o (q * pr.B + b)) j).g.testBit b' := by
    intro b
    induction b with
    | zero => intro _ b' h; exact absurd h (Nat.not_lt_zero _)
    | succ b ih =>
      intro hb b' hb' i j hi hj
      obtain ⟨-, g2, g3⟩ := M.tour_end hs hG (c := q * pr.B + b) (by omega)
        (M.binv_all hs hG hI _ (by omega))
      rcases Nat.lt_succ_iff_lt_or_eq.1 hb' with h | rfl
      · obtain ⟨r, r1, r2⟩ := g2 i hi
        obtain ⟨p, p1, p2⟩ := g2 j hj
        rw [show q * pr.B + (b + 1) = q * pr.B + b + 1 by omega, r2, p2]
        exact ih (by omega) b' h r p r1 p1
      · have hm : (q * pr.B + b') % pr.B = b' := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        have := g3 (M.cf_sub hF (mono (by omega)) (mono (by omega))) i j hi hj
        rwa [hm] at this
  rw [e1]
  intro i j hi hj
  have hb := M.binv_all hs hG hI (q * pr.B + pr.B) (by omega)
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases h : b < pr.B
  · exact key pr.B le_rfl b h i j hi hj
  · have hle : 2 ^ pr.B ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (hb.bd i hi) hle),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (hb.bd j hj) hle)]

/-- After the two passes all live movers have the same group label. -/
theorem sm_end {o : ℕ} (hG : M.IsG o) (hI : M.BInv (o + 1)) : M.Sm (M.tt o (2 * pr.B)) := by
  rcases M.cf_or (a := M.tt o (0 * pr.B)) (b := M.tt o ((0 + 1) * pr.B))
    (c := M.tt o ((1 + 1) * pr.B)) with h | h
  · have h1 := M.sm_pass hs hG hI (q := 0) (by norm_num) h
    have : ∀ c, (0 + 1) * pr.B ≤ c → c ≤ 2 * pr.B → M.Sm (M.tt o c) := by
      intro c hc
      induction c, hc using Nat.le_induction with
      | base => intro _; exact h1
      | succ c hc ih =>
        intro h2 i j hi hj
        obtain ⟨-, g2, -⟩ := M.tour_end hs hG (c := c) (by omega) (M.binv_all hs hG hI _ (by omega))
        obtain ⟨r, r1, r2⟩ := g2 i hi
        obtain ⟨p, p1, p2⟩ := g2 j hj
        rw [r2, p2]; exact ih (by omega) r p r1 p1
    exact this _ (by omega) le_rfl
  · exact M.sm_pass hs hG hI (q := 1) (by norm_num) h

/-- **The gathering**: at its end all live agents that took part stand at one corner; the others
did not move. -/
theorem gather {o : ℕ} (hG : M.IsG o) (hB : ∀ i, M.lab i < 2 ^ pr.B)
    (hr : ∀ i, M.A o i → Gk (M.σ o i).kd → M.P.dg (M.h o i) ≤ 3) :
    (∀ i, M.A (o + pr.gl) i → ¬ Gk (M.σ o i).kd →
      M.h (o + pr.gl) i = M.h o i ∧ M.σ (o + pr.gl) i = M.σ o i) ∧
    ∃ w, M.P.dg w = 2 ∧ ∀ i, M.A (o + pr.gl) i → Gk (M.σ o i).kd →
      (M.σ (o + pr.gl) i).kd = .Mv ∧ M.h (o + pr.gl) i = w := by
  refine ⟨fun i hi hk => M.gskip_all hG hk _ le_rfl hi, ?_⟩
  obtain ⟨hI, hK⟩ := M.gsetup hG hB hr
  -- the kinds during the tours
  have kinds : ∀ c ≤ 2 * pr.B, ∀ i, M.A (M.tt o c) i → Gk (M.σ o i).kd →
      (M.σ (M.tt o c) i).kd = .Mv := by
    have one : ∀ u, 1 ≤ u → u < pr.gl → ∀ i, M.A (o + u + 1) i → (M.σ (o + u) i).kd = .Mv →
        (M.σ (o + u + 1) i).kd = .Mv := by
      intro u h1 hu i hi hk
      obtain ⟨C, J, hC, -, -, h2⟩ := M.gstep hG hu hi
      rw [h2]
      have ring : ∀ d arr m, m.kd = .Mv → (ringP d arr J m).1.kd = .Mv := by
        intro d arr m hm; unfold ringP; split_ifs <;> exact hm
      unfold dG dT
      rw [ite_eq_right (by omega)]
      split_ifs with g1 g2 g3
      · exact g3.choose_spec.2.1
      · exact ring _ _ _ hk
      · exact hk
      · exact ring _ _ _ hk
      · exact hk
    have all : ∀ u, 1 ≤ u → u ≤ pr.gl → ∀ i, M.A (o + u) i → Gk (M.σ o i).kd →
        (M.σ (o + u) i).kd = .Mv := by
      intro u hu
      induction u, hu using Nat.le_induction with
      | base => intro _ i hi hk; exact hK i hi hk
      | succ u h1 ih =>
        intro h2 i hi hk
        exact one u h1 (by omega) i hi (ih (by omega) i (M.A_mono (by omega) hi) hk)
    intro c hc i hi hk
    have hcN : Nb pr.s * c ≤ 2 * (pr.B * Nb pr.s) := by
      calc Nb pr.s * c ≤ Nb pr.s * (2 * pr.B) := Nat.mul_le_mul_left _ hc
        _ = _ := by ring
    have e : M.tt o c = o + (1 + Nb pr.s * c) := by unfold tt; omega
    rw [e] at hi ⊢
    exact all _ (by omega) (by unfold Par.gl; omega) i hi hk
  have hte : M.tt o (2 * pr.B) = o + (1 + 2 * (pr.B * Nb pr.s)) := by
    unfold tt; rw [show Nb pr.s * (2 * pr.B) = 2 * (pr.B * Nb pr.s) by ring]; omega
  have hglv : pr.gl = 1 + 2 * (pr.B * Nb pr.s) + pr.s := rfl
  by_cases hex : ∃ i0, M.A (o + pr.gl) i0 ∧ Gk (M.σ o i0).kd
  swap
  · refine ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), ?_, fun i hi hk => absurd ⟨i, hi, hk⟩ hex⟩
    rw [M.P.dg2 hs]; simp
  obtain ⟨i0, hi0, hk0⟩ := hex
  have hb := M.binv_all hs hG hI _ le_rfl
  have hsm := M.sm_end hs hG hI
  have hl0 : M.Lm (M.tt o (2 * pr.B)) i0 :=
    ⟨M.A_mono (by rw [hte]; omega) hi0, kinds _ le_rfl _ (M.A_mono (by rw [hte]; omega) hi0) hk0⟩
  obtain ⟨x, hx⟩ : ∃ x, x = M.X (M.tt o (2 * pr.B)) i0 := ⟨_, rfl⟩
  have hxr : RSt M.P x := hx ▸ hb.ring i0 hl0
  -- the walk to the corner
  have walk : ∀ m ≤ pr.s, ∃ y : V pr.s × Option P4, RSt M.P y ∧
      (M.P.dg y.1 = 2 ∨ (y = (rs M.P)^[m] x ∧ ∀ u < m, M.P.dg ((rs M.P)^[u] x).1 ≠ 2)) ∧
      ∀ i, M.A (M.tt o (2 * pr.B) + m) i → Gk (M.σ o i).kd →
        (M.σ (M.tt o (2 * pr.B) + m) i).kd = .Mv ∧ M.X (M.tt o (2 * pr.B) + m) i = y := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨x, hxr, Or.inr ⟨rfl, fun u h => absurd h (Nat.not_lt_zero _)⟩, fun i hi hk => ?_⟩
      have hl : M.Lm (M.tt o (2 * pr.B)) i := ⟨hi, kinds _ le_rfl i hi hk⟩
      refine ⟨hl.2, ?_⟩
      have hg := hsm i i0 hl hl0
      rw [hx]
      exact Prod.ext ((hb.gh i i0 hl hl0).1 hg) (hb.ge i i0 hl hl0 hg)
    | succ m ih =>
      intro hm
      obtain ⟨y, y1, y2, y3⟩ := ih (by omega)
      have e : M.tt o (2 * pr.B) + m = o + (1 + 2 * (pr.B * Nb pr.s) + m) := by rw [hte]; omega
      have st : ∀ i, M.A (M.tt o (2 * pr.B) + (m + 1)) i → Gk (M.σ o i).kd →
          (M.σ (M.tt o (2 * pr.B) + (m + 1)) i).kd = .Mv ∧
          M.X (M.tt o (2 * pr.B) + (m + 1)) i = if M.P.dg y.1 = 2 then y else rs M.P y := by
        intro i hi hk
        obtain ⟨k1, k2⟩ := y3 i (M.A_mono (by omega) hi) hk
        have hi' : M.A (o + (1 + 2 * (pr.B * Nb pr.s) + m) + 1) i := by
          rw [← e]; exact hi
        obtain ⟨C, J, -, hJ, h1, h2⟩ := M.gstep hG (by omega) hi'
        rw [← e] at hJ h1 h2
        have hh : M.h (M.tt o (2 * pr.B) + m) i = y.1 := congrArg Prod.fst k2
        have hd : M.P.dg (M.h (M.tt o (2 * pr.B) + m) i) ≠ 4 := by
          rw [hh]; have := y1.1; omega
        unfold dG at h1 h2
        rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h1 h2
        rw [show M.tt o (2 * pr.B) + (m + 1) = M.tt o (2 * pr.B) + m + 1 by omega]
        by_cases h2' : M.P.dg y.1 = 2
        · rw [ite_eq_right (by rw [hh]; exact fun h => h.2 h2')] at h1 h2
          rw [ite_eq_left h2']
          refine ⟨by rw [h2]; exact k1, ?_⟩
          rw [← k2]; exact Prod.ext h1 (by show (M.σ _ i).e = _; rw [h2]; rfl)
        · rw [ite_eq_left ⟨k1, by rw [hh]; exact h2'⟩] at h1 h2
          obtain ⟨r1, r2⟩ := ringP_spec (hJ hd) (M.σ (M.tt o (2 * pr.B) + m) i)
          rw [r1] at h1; rw [r2] at h2
          rw [ite_eq_right h2']
          refine ⟨by rw [h2]; exact k1, ?_⟩
          rw [← k2]; exact Prod.ext h1 (by show (M.σ _ i).e = _; rw [h2]; rfl)
      by_cases h2' : M.P.dg y.1 = 2
      · refine ⟨y, y1, Or.inl h2', fun i hi hk => ?_⟩
        have := st i hi hk; rwa [ite_eq_left h2'] at this
      · refine ⟨rs M.P y, by have := rs_state M.P hs y1 1; exact this, Or.inr ?_, fun i hi hk => ?_⟩
        · rcases y2 with y2 | ⟨y2, y4⟩
          · exact absurd y2 h2'
          · refine ⟨by rw [Function.iterate_succ_apply', ← y2], fun u hu => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.1 hu with h | rfl
            · exact y4 u h
            · rw [← y2]; exact h2'
        · have := st i hi hk; rwa [ite_eq_right h2'] at this
  obtain ⟨y, -, y2, y3⟩ := walk pr.s le_rfl
  have hend : M.tt o (2 * pr.B) + pr.s = o + pr.gl := by rw [hte]; omega
  rw [hend] at y3
  refine ⟨y.1, ?_, fun i hi hk => ⟨(y3 i hi hk).1, congrArg Prod.fst (y3 i hi hk).2⟩⟩
  rcases y2 with h | ⟨-, h⟩
  · exact h
  · obtain ⟨u, hu, hc⟩ := rs_corner M.P hs hxr
    exact absurd hc (h u (by omega))

end MRun

end MobilityMatters.Survey.Dispersion.CrashGridSqrt

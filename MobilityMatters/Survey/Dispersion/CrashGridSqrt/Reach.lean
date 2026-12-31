module

public import MobilityMatters.Survey.Dispersion.CrashGridSqrt.Macro

@[expose] public section

/-!
# Crash-tolerant dispersion on unoriented square grids: groups reach the border

Helper file of hub task 6075 (row `obligation_Banerjee2024UnorientedGrids_crash_grid_0` of the
variant `crash_grid`; the row and all declared deviations are in `Rows/CrashGrid.lean`).  The
algorithm is **not** that of the source ([Banerjee2024UnorientedGrids] Alg. 3, pp. 13-14):
it is an own algorithm with the bounds of its Theorem 12 (p. 17), for at most one crash.

| source | Lean name | status |
|---|---|---|
| after `2 s + 4` long steps a live robot is on the border or alone at an inner node (own) | `MRun.phase1` | PROVED |

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.Dispersion.CrashGridSqrt

open Classical
open MobilityMatters.Graphs.AgentsRound

namespace MRun
variable {pr : Par} {k : ℕ} (M : MRun pr k)

/-- `i` is alone in its group, among the agents live in the last round of `τ`. -/
def Ln (τ : ℕ) (i : Fin k) : Prop :=
  ∀ a, M.A' τ a → M.h τ a = M.h τ i → (M.σ τ a).kd = .Mv → (M.σ τ a).g = (M.σ τ i).g → a = i

/-- `i` waits for company. -/
def Zz (τ : ℕ) (i : Fin k) : Prop :=
  (M.σ τ i).kd = .I ∨ ((M.σ τ i).kd = .Mv ∧ M.Ln τ i)

/-- The view of the node `v`. -/
def View (τ : ℕ) (v : V pr.s) (C : Finset (ℕ × MS)) : Prop :=
  ∀ x, x ∈ C ↔ ∃ a, M.A' τ a ∧ M.h τ a = v ∧ (M.lab a, M.σ τ a) = x

theorem lab_eq {M : MRun pr k} {τ : ℕ} {a b : Fin k}
    (h : (M.lab a, M.σ τ a) = (M.lab b, M.σ τ b)) : a = b :=
  M.hlab (Prod.ext_iff.1 h).1

theorem inZ_iff {τ : ℕ} {v : V pr.s} {C : Finset (ℕ × MS)} (hC : M.View τ v C) {i : Fin k}
    (hv : M.h τ i = v) : InZ C (M.lab i, M.σ τ i) ↔ M.Zz τ i := by
  unfold InZ Zz
  refine or_congr Iff.rfl (and_congr Iff.rfl ⟨fun h a h1 h2 h3 h4 => ?_, fun h y hy h3 h4 => ?_⟩)
  · exact lab_eq (h _ ((hC _).2 ⟨a, h1, h2.trans hv, rfl⟩) h3 h4)
  · obtain ⟨a, h1, h2, rfl⟩ := (hC y).1 hy
    rw [h a h1 (h2.trans hv.symm) h3 h4]

/-- The least label of a nonempty part of the view. -/
theorem mn_view {τ : ℕ} {v : V pr.s} {C : Finset (ℕ × MS)} (hC : M.View τ v C)
    (p : ℕ × MS → Prop) {i : Fin k} (hi : M.A' τ i) (hv : M.h τ i = v)
    (hp : p (M.lab i, M.σ τ i)) :
    ∃ z, M.A' τ z ∧ M.h τ z = v ∧ p (M.lab z, M.σ τ z) ∧ mn (C.filter p) = M.lab z ∧
      ∀ a, M.A' τ a → M.h τ a = v → p (M.lab a, M.σ τ a) → M.lab z ≤ M.lab a := by
  have hmem : ∀ a, M.A' τ a → M.h τ a = v → p (M.lab a, M.σ τ a) →
      (M.lab a, M.σ τ a) ∈ C.filter p := fun a h1 h2 h3 =>
    Finset.mem_filter.2 ⟨(hC _).2 ⟨a, h1, h2, rfl⟩, h3⟩
  obtain ⟨m, hm⟩ := Run.mn_mem ⟨_, hmem i hi hv hp⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hm
  obtain ⟨z, z1, z2, z3⟩ := (hC _).1 h1
  have hz : M.lab z = mn (C.filter p) := (Prod.ext_iff.1 z3).1
  exact ⟨z, z1, z2, by rw [z3]; exact h2, hz.symm, fun a a1 a2 a3 => by
    rw [hz]; exact Run.mn_le (hmem a a1 a2 a3)⟩

/-- **The outcomes of a macro-step of phase 1.** -/
inductive Out1 (τ : ℕ) (i : Fin k) : Prop where
  | join (z b : Fin k) (hd : M.P.dg (M.h τ i) = 4) (hi : M.Zz τ i)
      (hb : M.A' τ b ∧ M.h τ b = M.h τ i ∧ M.Zz τ b ∧ b ≠ i)
      (hz : M.A' τ z ∧ M.h τ z = M.h τ i ∧ M.Zz τ z)
      (hm : ∀ a, M.A' τ a → M.h τ a = M.h τ i → M.Zz τ a → M.lab z ≤ M.lab a)
      (h1 : M.h (τ + 1) i = M.P.nb (M.h τ i) 0)
      (h2 : M.σ (τ + 1) i = ⟨.Mv, M.lab z, some (M.P.rv (M.h τ i) 0), 0⟩) : Out1 τ i
  | wait (hd : M.P.dg (M.h τ i) = 4) (hi : M.Zz τ i)
      (ho : ∀ b, M.A' τ b → M.h τ b = M.h τ i → M.Zz τ b → b = i)
      (h1 : M.h (τ + 1) i = M.h τ i) (h2 : M.σ (τ + 1) i = ⟨.I, 0, none, 0⟩) : Out1 τ i
  | go (e q : P4) (hd : M.P.dg (M.h τ i) = 4) (hk : (M.σ τ i).kd = .Mv) (hi : ¬ M.Zz τ i)
      (he : (M.σ τ i).e = some e) (hq : q.val < M.P.dg (M.h τ i))
      (q1 : (M.P.nb (M.h τ i) q).1.val + (M.P.nb (M.h τ i) e).1.val = 2 * (M.h τ i).1.val)
      (q2 : (M.P.nb (M.h τ i) q).2.val + (M.P.nb (M.h τ i) e).2.val = 2 * (M.h τ i).2.val)
      (h1 : M.h (τ + 1) i = M.P.nb (M.h τ i) q)
      (h2 : M.σ (τ + 1) i = ⟨.Mv, (M.σ τ i).g, some (M.P.rv (M.h τ i) q), (M.σ τ i).c⟩) : Out1 τ i
  | start (hd : M.P.dg (M.h τ i) ≠ 4) (hk : (M.σ τ i).kd = .I)
      (h1 : M.h (τ + 1) i = M.h τ i) (h2 : M.σ (τ + 1) i = ⟨.Mv, M.lab i, none, 0⟩) : Out1 τ i
  | stay (hd : M.P.dg (M.h τ i) ≠ 4) (hk : (M.σ τ i).kd = .Mv)
      (h1 : M.h (τ + 1) i = M.h τ i) (h2 : M.σ (τ + 1) i = M.σ τ i) : Out1 τ i

/-- The invariant of phase 1. -/
structure Inv1 (τ : ℕ) : Prop where
  kd : ∀ i, M.A τ i → (M.σ τ i).kd = .I ∨ (M.σ τ i).kd = .Mv
  same : ∀ i j, M.A τ i → M.A τ j → (M.σ τ i).kd = .Mv → (M.σ τ j).kd = .Mv →
    (M.σ τ i).g = (M.σ τ j).g → M.h τ i = M.h τ j ∧ (M.σ τ i).e = (M.σ τ j).e
  own : ∀ i j, M.A τ i → M.A τ j → (M.σ τ i).kd = .Mv → (M.σ τ i).g = M.lab j →
    (M.σ τ j).kd = .Mv ∧ (M.σ τ j).g = (M.σ τ i).g
  ent : ∀ i, M.A τ i → (M.σ τ i).kd = .Mv → M.P.dg (M.h τ i) = 4 → ∃ e, (M.σ τ i).e = some e

variable (hs : 2 ≤ pr.s)
include hs

theorem out1 {τ : ℕ} (hτ : τ < pr.o0) (hI : M.Inv1 τ) {i : Fin k} (hi : M.A (τ + 1) i) :
    M.Out1 τ i := by
  have hi' := M.AS _ _ hi
  have hiA := M.AA _ _ hi'
  have h8 : τ < pr.o8 := by unfold Par.o8 Par.o7 Par.o5 Par.o4 Par.o3 Par.o1; omega
  obtain ⟨C, J, hC, hJ, h1, h2⟩ := M.step τ i h8 hi
  have hdec : ∀ d arr lab me, dec pr τ d arr lab me C J = dA d arr lab me C J := by
    intro d arr lab me; unfold dec; exact ite_eq_left hτ
  rw [hdec] at h1 h2
  have hV : M.View τ (M.h τ i) C := hC
  have hz := M.inZ_iff hV (i := i) rfl
  unfold dA at h1 h2
  by_cases hd : M.P.dg (M.h τ i) = 4
  · rw [ite_eq_left hd] at h1 h2
    by_cases hZ : M.Zz τ i
    · rw [ite_eq_left (hz.2 hZ)] at h1 h2
      have hcond : (∃ x ∈ Zs C, x ≠ (M.lab i, M.σ τ i)) ↔
          ∃ b, M.A' τ b ∧ M.h τ b = M.h τ i ∧ M.Zz τ b ∧ b ≠ i := by
        constructor
        · rintro ⟨x, hx, hne⟩
          obtain ⟨x1, x2⟩ := Finset.mem_filter.1 hx
          obtain ⟨b, b1, b2, rfl⟩ := (hC x).1 x1
          exact ⟨b, b1, b2, (M.inZ_iff hV b2).1 x2, fun h => hne (by rw [h])⟩
        · rintro ⟨b, b1, b2, b3, b4⟩
          exact ⟨_, Finset.mem_filter.2 ⟨(hC _).2 ⟨b, b1, b2, rfl⟩, (M.inZ_iff hV b2).2 b3⟩,
            fun h => b4 (lab_eq h)⟩
      by_cases hb : ∃ b, M.A' τ b ∧ M.h τ b = M.h τ i ∧ M.Zz τ b ∧ b ≠ i
      · rw [ite_eq_left (hcond.2 hb)] at h1 h2
        obtain ⟨b, hb⟩ := hb
        obtain ⟨z, z1, z2, z3, z4, z5⟩ := M.mn_view hV (InZ C) hi' rfl (hz.2 hZ)
        refine .join z b hd hZ hb ⟨z1, z2, (M.inZ_iff hV z2).1 z3⟩
          (fun a a1 a2 a3 => z5 a a1 a2 ((M.inZ_iff hV a2).2 a3)) h1 ?_
        rw [h2]; unfold goP Zs; simp only; rw [z4]
      · rw [ite_eq_right (fun h => hb (hcond.1 h))] at h1 h2
        exact .wait hd hZ (fun b b1 b2 b3 => by
          by_contra hne; exact hb ⟨b, b1, b2, b3, hne⟩) h1 h2
    · rw [ite_eq_right (fun h => hZ (hz.1 h))] at h1 h2
      have hk : (M.σ τ i).kd = .Mv := (hI.kd i hiA).resolve_left fun h => hZ (Or.inl h)
      rw [ite_eq_left hk] at h1 h2
      obtain ⟨e, he⟩ := hI.ent i hiA hk hd
      have hc : ∃ a, a ≠ i ∧ M.A' τ a ∧ M.h τ a = M.h τ i := by
        by_contra hcon
        exact hZ (Or.inr ⟨hk, fun a a1 a2 _ _ => by
          by_contra hne; exact hcon ⟨a, hne, a1, a2⟩⟩)
      obtain ⟨q, q0, q1, q2, q3⟩ := strP_spec (hJ (Or.inr hc)) hd (M.σ τ i) he
      rw [q3] at h1 h2
      refine .go e q hd hk hZ he q0 q1 q2 h1 ?_
      rw [h2]; unfold goP; simp only; rw [hk]
  · rw [ite_eq_right hd] at h1 h2
    have h23 : M.P.dg (M.h τ i) = 2 ∨ M.P.dg (M.h τ i) = 3 := by
      have := M.P.dg_ge hs (M.h τ i); have := M.P.dg_le (M.h τ i); omega
    rcases hI.kd i hiA with hk | hk
    · rw [ite_eq_left ⟨h23, hk⟩] at h1 h2
      exact .start hd hk h1 h2
    · rw [ite_eq_right (by rw [hk]; simp)] at h1 h2
      exact .stay hd hk h1 h2

omit hs in
theorem inv1_zero : M.Inv1 0 := by
  constructor
  · intro i _; left; rw [M.init]
  · intro i j _ _ h; rw [M.init] at h; exact absurd h (by simp)
  · intro i j _ _ h; rw [M.init] at h; exact absurd h (by simp)
  · intro i _ h; rw [M.init] at h; exact absurd h (by simp)

theorem inv1_step {τ : ℕ} (hτ : τ < pr.o0) (hI : M.Inv1 τ) : M.Inv1 (τ + 1) := by
  have L : ∀ {i}, M.A (τ + 1) i → M.A' τ i := fun h => M.AS _ _ h
  have L' : ∀ {i}, M.A' τ i → M.A τ i := fun h => M.AA _ _ h
  -- a member of `Z` cannot carry the label of the group of an agent outside `Z`
  have key : ∀ i j, M.A' τ i → M.A' τ j → (M.σ τ i).kd = .Mv → (M.σ τ i).g = M.lab j →
      M.Zz τ j → i = j := by
    intro i j hi hj hk hg hz
    obtain ⟨k1, k2⟩ := hI.own i j (L' hi) (L' hj) hk hg
    have hh := (hI.same i j (L' hi) (L' hj) hk k1 k2.symm).1
    rcases hz with hz | ⟨-, hz⟩
    · rw [hz] at k1; exact absurd k1 (by simp)
    · exact hz i hi hh hk k2.symm
  have same : ∀ i j, M.A (τ + 1) i → M.A (τ + 1) j → (M.σ (τ + 1) i).kd = .Mv →
      (M.σ (τ + 1) j).kd = .Mv → (M.σ (τ + 1) i).g = (M.σ (τ + 1) j).g →
      M.h (τ + 1) i = M.h (τ + 1) j ∧ (M.σ (τ + 1) i).e = (M.σ (τ + 1) j).e := by
    have half : ∀ i j, M.A (τ + 1) i → M.A (τ + 1) j → (M.σ (τ + 1) i).kd = .Mv →
        (M.σ (τ + 1) j).kd = .Mv → (M.σ (τ + 1) i).g = (M.σ (τ + 1) j).g →
        (M.h (τ + 1) i = M.h (τ + 1) j ∧ (M.σ (τ + 1) i).e = (M.σ (τ + 1) j).e) ∨
        (M.h (τ + 1) j = M.h (τ + 1) i ∧ (M.σ (τ + 1) j).e = (M.σ (τ + 1) i).e) ∨
        ¬ ((∃ (z b : Fin k), M.A' τ z ∧ M.Zz τ z ∧ M.h τ z = M.h τ i ∧ b = b ∧
          (M.σ (τ + 1) i).g = M.lab z ∧ M.P.dg (M.h τ i) = 4) ∨ True) := by
      intro i j hi hj ki kj hg
      left
      rcases M.out1 hs hτ hI hi with ⟨z, b, a1, a2, a3, a4, a5, a6, a7⟩ | ⟨a1, a2, a3, a4, a5⟩ |
        ⟨e, q, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;>
      rcases M.out1 hs hτ hI hj with ⟨z', b', c1, c2, c3, c4, c5, c6, c7⟩ | ⟨c1, c2, c3, c4, c5⟩ |
        ⟨e', q', c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
      · rw [a7, c7] at hg
        have : z = z' := M.hlab hg
        subst this
        have hh : M.h τ i = M.h τ j := a4.2.1.symm.trans c4.2.1
        rw [a6, c6, a7, c7, hh]; exact ⟨rfl, rfl⟩
      · rw [c5] at kj; exact absurd kj (by simp)
      · rw [a7, c9] at hg
        exact absurd (key j z (L hj) a4.1 c2 hg.symm a4.2.2 ▸ a4.2.2) c3
      · rw [a7, c4] at hg
        have : z = j := M.hlab hg
        subst this; rw [a4.2.1] at c1; exact absurd a1 c1
      · rw [a7, c4] at hg
        have := key j z (L hj) a4.1 c2 hg.symm a4.2.2
        subst this; rw [a4.2.1] at c1; exact absurd a1 c1
      · rw [a5] at ki; exact absurd ki (by simp)
      · rw [a5] at ki; exact absurd ki (by simp)
      · rw [a5] at ki; exact absurd ki (by simp)
      · rw [a5] at ki; exact absurd ki (by simp)
      · rw [a5] at ki; exact absurd ki (by simp)
      · rw [a9, c7] at hg
        exact absurd (key i z' (L hi) c4.1 a2 hg c4.2.2 ▸ c4.2.2) a3
      · rw [c5] at kj; exact absurd kj (by simp)
      · rw [a9, c9] at hg
        obtain ⟨g1, g2⟩ := hI.same i j (L' (L hi)) (L' (L hj)) a2 c2 hg
        have hee : e = e' := by rw [a4, c4] at g2; exact Option.some.inj g2
        subst hee
        rw [g1] at a5 a6 a7 a8 a9
        have hqq : q = q' := M.P.nb_inj a5 c5 (vext (by omega) (by omega))
        subst hqq
        rw [a8, c8, a9, c9]; exact ⟨rfl, rfl⟩
      · rw [a9, c4] at hg
        have := (hI.own i j (L' (L hi)) (L' (L hj)) a2 hg).1
        rw [c2] at this; exact absurd this (by simp)
      · rw [a9, c4] at hg
        have := (hI.same i j (L' (L hi)) (L' (L hj)) a2 c2 hg).1
        rw [this] at a1; exact absurd a1 c1
      · rw [a4, c7] at hg
        have : i = z' := M.hlab hg
        subst this; rw [c4.2.1] at a1; exact absurd c1 a1
      · rw [c5] at kj; exact absurd kj (by simp)
      · rw [a4, c9] at hg
        have := (hI.own j i (L' (L hj)) (L' (L hi)) c2 hg.symm).1
        rw [a2] at this; exact absurd this (by simp)
      · rw [a4, c4] at hg
        have : i = j := M.hlab hg
        subst this; exact ⟨rfl, rfl⟩
      · rw [a4, c4] at hg
        have := (hI.own j i (L' (L hj)) (L' (L hi)) c2 hg.symm).1
        rw [a2] at this; exact absurd this (by simp)
      · rw [a4, c7] at hg
        have := key i z' (L hi) c4.1 a2 hg c4.2.2
        subst this; rw [c4.2.1] at a1; exact absurd c1 a1
      · rw [c5] at kj; exact absurd kj (by simp)
      · rw [a4, c9] at hg
        have := (hI.same i j (L' (L hi)) (L' (L hj)) a2 c2 hg).1
        rw [this] at a1; exact absurd c1 a1
      · rw [a4, c4] at hg
        have := (hI.own i j (L' (L hi)) (L' (L hj)) a2 hg).1
        rw [c2] at this; exact absurd this (by simp)
      · rw [a4, c4] at hg
        rw [a3, a4, c3, c4]
        exact hI.same i j (L' (L hi)) (L' (L hj)) a2 c2 hg
    intro i j hi hj ki kj hg
    rcases half i j hi hj ki kj hg with h | h | h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact absurd (Or.inr trivial) h
  refine ⟨?_, same, ?_, ?_⟩
  · intro i hi
    rcases M.out1 hs hτ hI hi with ⟨z, b, a1, a2, a3, a4, a5, a6, a7⟩ | ⟨a1, a2, a3, a4, a5⟩ |
      ⟨e, q, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
    · right; rw [a7]
    · left; rw [a5]
    · right; rw [a9]
    · right; rw [a4]
    · right; rw [a4]; exact a2
  · intro i j hi hj ki hg
    by_cases hij : i = j
    · subst hij; exact ⟨ki, rfl⟩
    rcases M.out1 hs hτ hI hi with ⟨z, b, a1, a2, a3, a4, a5, a6, a7⟩ | ⟨a1, a2, a3, a4, a5⟩ |
      ⟨e, q, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
    · rw [a7] at hg
      have : z = j := M.hlab hg
      subst this
      obtain ⟨z1, z2, z3⟩ := a4
      rcases M.out1 hs hτ hI hj with ⟨z', b', c1, c2, c3, c4, c5, c6, c7⟩ | ⟨c1, c2, c3, c4, c5⟩ |
        ⟨e', q', c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
      · rw [c7, a7]
        refine ⟨rfl, le_antisymm (c5 z z1 rfl z3) (a5 z' c4.1 (c4.2.1.trans z2) c4.2.2)⟩
      · exact absurd (c3 i (L hi) z2.symm a2) hij
      · exact absurd z3 c3
      · rw [z2] at c1; exact absurd a1 c1
      · rw [z2] at c1; exact absurd a1 c1
    · rw [a5] at ki; exact absurd ki (by simp)
    · rw [a9] at hg
      obtain ⟨k1, k2⟩ := hI.own i j (L' (L hi)) (L' (L hj)) a2 hg
      have hh := (hI.same i j (L' (L hi)) (L' (L hj)) a2 k1 k2.symm).1
      rcases M.out1 hs hτ hI hj with ⟨z', b', c1, c2, c3, c4, c5, c6, c7⟩ | ⟨c1, c2, c3, c4, c5⟩ |
        ⟨e', q', c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
      · exact absurd (key i j (L hi) (L hj) a2 hg c2) hij
      · exact absurd (key i j (L hi) (L hj) a2 hg c2) hij
      · rw [c9, a9]; exact ⟨rfl, k2⟩
      · rw [hh] at a1; exact absurd a1 c1
      · rw [hh] at a1; exact absurd a1 c1
    · rw [a4] at hg; exact absurd (M.hlab hg) hij
    · rw [a4] at hg
      obtain ⟨k1, k2⟩ := hI.own i j (L' (L hi)) (L' (L hj)) a2 hg
      have hh := (hI.same i j (L' (L hi)) (L' (L hj)) a2 k1 k2.symm).1
      rcases M.out1 hs hτ hI hj with ⟨z', b', c1, c2, c3, c4, c5, c6, c7⟩ | ⟨c1, c2, c3, c4, c5⟩ |
        ⟨e', q', c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ | ⟨c1, c2, c3, c4⟩ | ⟨c1, c2, c3, c4⟩
      · rw [← hh] at c1; exact absurd c1 a1
      · rw [← hh] at c1; exact absurd c1 a1
      · rw [← hh] at c1; exact absurd c1 a1
      · rw [k1] at c2; exact absurd c2 (by simp)
      · rw [c4, a4]; exact ⟨k1, k2⟩
  · intro i hi ki hd
    rcases M.out1 hs hτ hI hi with ⟨z, b, a1, a2, a3, a4, a5, a6, a7⟩ | ⟨a1, a2, a3, a4, a5⟩ |
      ⟨e, q, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
    · exact ⟨_, by rw [a7]⟩
    · rw [a5] at ki; exact absurd ki (by simp)
    · exact ⟨_, by rw [a9]⟩
    · rw [a3] at hd; exact absurd hd a1
    · rw [a3] at hd; exact absurd hd a1

theorem inv1 {τ : ℕ} (hτ : τ ≤ pr.o0) : M.Inv1 τ := by
  induction τ with
  | zero => exact M.inv1_zero
  | succ τ ih => exact M.inv1_step hs (by omega) (ih (by omega))

/-- After the first macro-step at most one idle agent stands at a node, and it is interior. -/
theorem idle1 {τ : ℕ} (hτ : τ < pr.o0) :
    (∀ i, M.A (τ + 1) i → (M.σ (τ + 1) i).kd = .I → M.P.dg (M.h (τ + 1) i) = 4) ∧
    ∀ i j, M.A (τ + 1) i → M.A (τ + 1) j → (M.σ (τ + 1) i).kd = .I →
      (M.σ (τ + 1) j).kd = .I → M.h (τ + 1) i = M.h (τ + 1) j → i = j := by
  have hI := M.inv1 hs (Nat.le_of_lt hτ)
  have key : ∀ i, M.A (τ + 1) i → (M.σ (τ + 1) i).kd = .I → M.P.dg (M.h τ i) = 4 ∧ M.Zz τ i ∧
      (∀ b, M.A' τ b → M.h τ b = M.h τ i → M.Zz τ b → b = i) ∧ M.h (τ + 1) i = M.h τ i := by
    intro i hi ki
    rcases M.out1 hs hτ hI hi with ⟨z, b, a1, a2, a3, a4, a5, a6, a7⟩ | ⟨a1, a2, a3, a4, a5⟩ |
      ⟨e, q, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
    · rw [a7] at ki; exact absurd ki (by simp)
    · exact ⟨a1, a2, a3, a4⟩
    · rw [a9] at ki; exact absurd ki (by simp)
    · rw [a4] at ki; exact absurd ki (by simp)
    · rw [a4, a2] at ki; exact absurd ki (by simp)
  refine ⟨fun i hi ki => ?_, fun i j hi hj ki kj hh => ?_⟩
  · obtain ⟨a1, -, -, a4⟩ := key i hi ki; rw [a4]; exact a1
  · obtain ⟨-, a2, -, a4⟩ := key i hi ki
    obtain ⟨-, -, b3, b4⟩ := key j hj kj
    exact b3 i (M.AS _ _ hi) (by rw [← a4, hh, b4]) a2

/-- The number of straight steps left to the border. -/
def rem (s : ℕ) (v u : V s) : ℕ :=
  if u.1.val < v.1.val then s - 1 - v.1.val else if v.1.val < u.1.val then v.1.val
  else if u.2.val < v.2.val then s - 1 - v.2.val else v.2.val

omit hs in
theorem rem_le (P : GP pr.s) {v u : V pr.s} (hv : P.dg v = 4) :
    1 ≤ rem pr.s v u ∧ rem pr.s v u ≤ pr.s - 2 := by
  rw [P.dg4] at hv; unfold rem; split_ifs <;> omega

omit hs in
theorem rem_go {v u w : V pr.s} (ha : Ad v u) (h1 : w.1.val + u.1.val = 2 * v.1.val)
    (h2 : w.2.val + u.2.val = 2 * v.2.val) (_hw : 1 ≤ rem pr.s w v) :
    rem pr.s w v + 1 = rem pr.s v u := by
  have := w.1.isLt; have := w.2.isLt
  unfold Ad at ha; unfold rem
  split_ifs <;> omega

/-- In an interval without a crash the groups reach the border. -/
theorem reach_free {a b : ℕ} (hb : b ≤ pr.o0) (hF : M.CF a b) :
    ∀ m, a + 1 + m ≤ b → ∀ i, M.A b i → (M.σ (a + 1 + m) i).kd = .Mv →
      M.P.dg (M.h (a + 1 + m) i) = 4 →
      (∃ j, j ≠ i ∧ M.A b j ∧ (M.σ (a + 1 + m) j).kd = .Mv ∧
        (M.σ (a + 1 + m) j).g = (M.σ (a + 1 + m) i).g) ∧
      ∀ e, (M.σ (a + 1 + m) i).e = some e →
        rem pr.s (M.h (a + 1 + m) i) (M.P.nb (M.h (a + 1 + m) i) e) + m ≤ pr.s - 2 := by
  have hall : ∀ {τ i}, a ≤ τ → M.A τ i → M.A b i := fun h hi => hF _ (M.A_mono h hi)
  -- companions after any macro-step of the interval
  have comp : ∀ τ, a ≤ τ → τ + 1 ≤ b → ∀ i, M.A b i → (M.σ (τ + 1) i).kd = .Mv →
      M.P.dg (M.h (τ + 1) i) = 4 → ∃ j, j ≠ i ∧ M.A b j ∧ (M.σ (τ + 1) j).kd = .Mv ∧
        (M.σ (τ + 1) j).g = (M.σ (τ + 1) i).g := by
    intro τ h1 h2 i hi ki hd
    have hτ : τ < pr.o0 := by omega
    have hI := M.inv1 hs hτ.le
    have hi1 := M.A_mono h2 hi
    rcases M.out1 hs hτ hI hi1 with ⟨z, b', a1, a2, a3, a4, a5, a6, a7⟩ | ⟨a1, a2, a3, a4, a5⟩ |
      ⟨e, q, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
    · obtain ⟨b1, b2, b3, b4⟩ := a3
      have hbb := hall h1 (M.AA _ _ b1)
      refine ⟨b', b4, hbb, ?_⟩
      rcases M.out1 hs hτ hI (M.A_mono h2 hbb) with ⟨z', b'', c1, c2, c3, c4, c5, c6, c7⟩ |
        ⟨c1, c2, c3, c4, c5⟩ | ⟨e', q', c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ | ⟨c1, c2, c3, c4⟩ |
        ⟨c1, c2, c3, c4⟩
      · rw [c7, a7]
        refine ⟨rfl, le_antisymm (c5 z a4.1 (a4.2.1.trans b2.symm) a4.2.2)
          (a5 z' c4.1 (c4.2.1.trans b2) c4.2.2)⟩
      · exact absurd (c3 i (M.AS _ _ hi1) b2.symm a2).symm b4
      · exact absurd b3 c3
      · rw [b2] at c1; exact absurd a1 c1
      · rw [b2] at c1; exact absurd a1 c1
    · rw [a5] at ki; exact absurd ki (by simp)
    · have : ¬ M.Ln τ i := fun h => a3 (Or.inr ⟨a2, h⟩)
      unfold Ln at this
      push Not at this
      obtain ⟨j, j1, j2, j3, j4, j5⟩ := this
      have hjb := hall h1 (M.AA _ _ j1)
      refine ⟨j, j5, hjb, ?_⟩
      have hnz : ¬ M.Zz τ j := by
        rintro (h | ⟨-, h⟩)
        · rw [h] at j3; exact absurd j3 (by simp)
        · exact j5 (h i (M.AS _ _ hi1) j2.symm a2 j4.symm).symm
      rcases M.out1 hs hτ hI (M.A_mono h2 hjb) with ⟨z', b'', c1, c2, c3, c4, c5, c6, c7⟩ |
        ⟨c1, c2, c3, c4, c5⟩ | ⟨e', q', c1, c2, c3, c4, c5, c6, c7, c8, c9⟩ | ⟨c1, c2, c3, c4⟩ |
        ⟨c1, c2, c3, c4⟩
      · exact absurd c2 hnz
      · exact absurd c2 hnz
      · rw [c9, a9]; exact ⟨rfl, j4⟩
      · rw [j2] at c1; exact absurd a1 c1
      · rw [j2] at c1; exact absurd a1 c1
    · rw [a3] at hd; exact absurd hd a1
    · rw [a3] at hd; exact absurd hd a1
  intro m
  induction m with
  | zero =>
    intro hm i hi ki hd
    refine ⟨comp a le_rfl hm i hi ki hd, fun e _ => ?_⟩
    exact (rem_le M.P hd).2
  | succ m ih =>
    intro hm i hi ki hd
    refine ⟨comp (a + 1 + m) (by omega) hm i hi ki hd, fun e' he' => ?_⟩
    have hτ : a + 1 + m < pr.o0 := by omega
    have hI := M.inv1 hs hτ.le
    have hi1 := M.A_mono hm hi
    have hid := M.idle1 hs (τ := a + m) (by omega)
    rw [show a + m + 1 = a + 1 + m by omega] at hid
    rw [show a + 1 + (m + 1) = a + 1 + m + 1 by omega] at *
    rcases M.out1 hs hτ hI hi1 with ⟨z, b', a1, a2, a3, a4, a5, a6, a7⟩ | ⟨a1, a2, a3, a4, a5⟩ |
      ⟨e, q, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
    · exfalso
      have idl : ∀ x, M.A b x → M.P.dg (M.h (a + 1 + m) x) = 4 → M.Zz (a + 1 + m) x →
          (M.σ (a + 1 + m) x).kd = .I := by
        rintro x hx hdx (h | ⟨h1, h2⟩)
        · exact h
        · obtain ⟨j, j1, j2, j3, j4⟩ := (ih (by omega) x hx h1 hdx).1
          have hA : ∀ {y}, M.A b y → M.A (a + 1 + m) y := fun h => M.A_mono (by omega) h
          exact absurd (h2 j (M.AS _ _ (M.A_mono hm j2))
            (hI.same j x (hA j2) (hA hx) j3 h1 j4).1 j3 j4) j1
      obtain ⟨b1, b2, b3, b4⟩ := a3
      have hbb : M.A b b' := hall (by omega) (M.AA _ _ b1)
      exact b4 (hid.2 b' i (M.AA _ _ b1) (M.A_mono (by omega) hi)
        (idl b' hbb (by rw [b2]; exact a1) b3) (idl i hi a1 a2) b2)
    · rw [a5] at ki; exact absurd ki (by simp)
    · have h1 := (ih (by omega) i hi a2 a1).2 e a4
      have he : e' = M.P.rv (M.h (a + 1 + m) i) q := by
        rw [a9] at he'; exact (Option.some.inj he').symm
      have hn : M.P.nb (M.h (a + 1 + m + 1) i) e' = M.h (a + 1 + m) i := by
        rw [he, a8]; exact M.P.nb_rv a5
      have h2 := (rem_le M.P (u := M.h (a + 1 + m) i) hd).1
      rw [hn]
      have h3 := rem_go (M.P.ad_nb (v := M.h (a + 1 + m) i) (p := e) (by rw [a1]; exact e.isLt))
        (w := M.h (a + 1 + m + 1) i) (by rw [a8]; exact a6) (by rw [a8]; exact a7) h2
      omega
    · rw [a3] at hd; exact absurd hd a1
    · rw [a3] at hd; exact absurd hd a1

/-- All movers are on the border. -/
def OnB (τ : ℕ) : Prop := ∀ i, M.A τ i → (M.σ τ i).kd = .Mv → M.P.dg (M.h τ i) ≠ 4

theorem onB_step {τ : ℕ} (hτ : τ + 1 < pr.o0) (h : M.OnB (τ + 1)) : M.OnB (τ + 1 + 1) := by
  intro i hi ki hd
  have hI := M.inv1 hs hτ.le
  have hid := M.idle1 hs (τ := τ) (by omega)
  rcases M.out1 hs hτ hI hi with ⟨z, b', a1, a2, a3, a4, a5, a6, a7⟩ | ⟨a1, a2, a3, a4, a5⟩ |
    ⟨e, q, a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ | ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
  · obtain ⟨b1, b2, b3, b4⟩ := a3
    have idl : ∀ x, M.A (τ + 1) x → M.P.dg (M.h (τ + 1) x) = 4 → M.Zz (τ + 1) x →
        (M.σ (τ + 1) x).kd = .I := by
      rintro x hx hdx (h' | ⟨h1, -⟩)
      · exact h'
      · exact absurd hdx (h x hx h1)
    exact b4 (hid.2 b' i (M.AA _ _ b1) (M.AA _ _ (M.AS _ _ hi))
      (idl b' (M.AA _ _ b1) (by rw [b2]; exact a1) b3) (idl i (M.AA _ _ (M.AS _ _ hi)) a1 a2) b2)
  · rw [a5] at ki; exact absurd ki (by simp)
  · exact h i (M.AA _ _ (M.AS _ _ hi)) a2 a1
  · rw [a3] at hd; exact absurd hd a1
  · rw [a3] at hd; exact absurd hd a1

/-- **The end of phase 1**: every live agent is an idle agent, alone among the idle agents of its
interior node, or a mover on the border. -/
theorem phase1 :
    (∀ i, M.A pr.o0 i → ((M.σ pr.o0 i).kd = .I ∧ M.P.dg (M.h pr.o0 i) = 4) ∨
      ((M.σ pr.o0 i).kd = .Mv ∧ M.P.dg (M.h pr.o0 i) ≤ 3)) ∧
    ∀ i j, M.A pr.o0 i → M.A pr.o0 j → (M.σ pr.o0 i).kd = .I → (M.σ pr.o0 j).kd = .I →
      M.h pr.o0 i = M.h pr.o0 j → i = j := by
  have h0 : pr.o0 = 2 * pr.s + 4 := rfl
  have on : ∀ a b, b = a + 1 + pr.s → b ≤ pr.o0 → M.CF a b → M.OnB b := by
    intro a b hab hb hF i hi ki hd
    subst hab
    obtain ⟨e, he⟩ := (M.inv1 hs hb).ent i hi ki hd
    have h1 := (M.reach_free hs hb hF pr.s le_rfl i hi ki hd).2 e he
    have h2 := (rem_le M.P (u := M.P.nb (M.h (a + 1 + pr.s) i) e) hd).1
    omega
  have pers : ∀ b c, 1 ≤ b → b ≤ c → c ≤ pr.o0 → M.OnB b → M.OnB c := by
    intro b c hb hbc
    induction c, hbc using Nat.le_induction with
    | base => intro _ h; exact h
    | succ c hc ih =>
      intro h1 h2
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
      exact M.onB_step hs (by omega) (ih (by omega) h2)
  have hB : M.OnB pr.o0 := by
    rcases M.cf_or (a := 0) (b := 0 + 1 + pr.s) (c := (0 + 1 + pr.s) + 1 + pr.s) with h | h
    · exact pers _ _ (by omega) (by omega) le_rfl (on _ _ rfl (by omega) h)
    · exact pers _ _ (by omega) (by omega) le_rfl (on _ _ rfl (by omega) h)
  have hid := M.idle1 hs (τ := pr.o0 - 1) (by omega)
  rw [show pr.o0 - 1 + 1 = pr.o0 by omega] at hid
  refine ⟨fun i hi => ?_, hid.2⟩
  rcases (M.inv1 hs le_rfl).kd i hi with h | h
  · exact Or.inl ⟨h, hid.1 i hi h⟩
  · right
    have := hB i hi h; have := M.P.dg_le (M.h pr.o0 i)
    exact ⟨h, by omega⟩

end MRun

end MobilityMatters.Survey.Dispersion.CrashGridSqrt

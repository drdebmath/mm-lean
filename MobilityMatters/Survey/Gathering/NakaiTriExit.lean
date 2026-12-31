module

public import MobilityMatters.Survey.Gathering.NakaiTri

@[expose] public section

/-!
# Nakai et al., three robots: how the triangle phase ends

`proof/gathering-lights-async.md` §8, step 2.  The geometric core of the source's Lemma 14 for
three robots: while the triangle-phase invariant holds, the robots are on one line only when two of
them share a point (`tri_exit`).  Equilateral base: the robots are at `c + μᵢ wᵢ` with
`Σ wᵢ = 0`, and the orientation is `K (μ₀μ₁ + μ₁μ₂ + μ₂μ₀)` with `K ≠ 0`; otherwise one robot moves
along the contracted edge, and the orientation is `(1 - θ)` times the base's.
-/

namespace MobilityMatters.Survey.Gathering.Nakai

open Classical MobilityMatters.Plane MobilityMatters.Survey.Gathering.EventAbs MobilityMatters.Assemble.PlaneEvents

theorem orient_swap12 (p q r : P) : orient q p r = -orient p q r := by
  unfold orient cross; simp only [PiLp.sub_apply]; ring

theorem orient_swap23 (p q r : P) : orient p r q = -orient p q r := by
  unfold orient cross; simp only [PiLp.sub_apply]; ring

theorem orient_cycle (p q r : P) : orient q r p = orient p q r := by
  unfold orient cross; simp only [PiLp.sub_apply]; ring

theorem perm3 : ∀ a b c : Fin 3, a ≠ b → b ≠ c → a ≠ c →
    (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 0 ∧ c = 2) ∨
      (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) ∨ (a = 2 ∧ b = 1 ∧ c = 0) := by decide

/-- The orientation of any ordering of three robots is `±` the orientation of `0, 1, 2`. -/
theorem orient_perm (cf : Cf) {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    orient (cf a).1 (cf b).1 (cf c).1 = orient (cf 0).1 (cf 1).1 (cf 2).1 ∨
      orient (cf a).1 (cf b).1 (cf c).1 = -orient (cf 0).1 (cf 1).1 (cf 2).1 := by
  rcases perm3 a b c hab hbc hac with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (orient_swap23 _ _ _)
  · exact Or.inr (orient_swap12 _ _ _)
  · exact Or.inl (orient_cycle _ _ _)
  · exact Or.inl ((orient_cycle _ _ _).symm.trans rfl |>.trans (by rw [orient_cycle, orient_cycle]))
  · right; rw [orient_swap12, orient_cycle, orient_swap23]

theorem onLine_iff_perm (cf : Cf) {a b c : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    OnLine cf ↔ orient (cf a).1 (cf b).1 (cf c).1 = 0 := by
  unfold OnLine
  rcases orient_perm cf hab hbc hac with h | h <;> rw [h] <;> simp

theorem exists_third : ∀ a b : Fin 3, a ≠ b → ∃ c, a ≠ c ∧ b ≠ c := by decide

/-- A point on a segment from `p` to `q`: `p + θ (q - p)`. -/
theorem seg_param {p q x : P} (h : x ∈ segment ℝ p q) : ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ x = p + θ • (q - p) := by
  rw [segment_eq_image'] at h
  obtain ⟨θ, ⟨h0, h1⟩, rfl⟩ := h
  exact ⟨θ, h0, h1, rfl⟩

/-- Sliding the first vertex along the edge towards the second scales the orientation. -/
theorem orient_slide (p q r : P) (θ : ℝ) :
    orient (p + θ • (q - p)) q r = (1 - θ) * orient p q r := by
  unfold orient cross
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  ring

/-- Three robots on their rays towards the centre of an equilateral triangle. -/
theorem orient_rays (c w0 w1 : P) (μ0 μ1 μ2 : ℝ) :
    orient (c + μ0 • w0) (c + μ1 • w1) (c + μ2 • (-w0 - w1)) =
      cross w0 w1 * (μ0 * μ1 + μ1 * μ2 + μ0 * μ2) := by
  unfold orient cross
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  ring

theorem segment_toward {p y d x : P} (hy : y ∈ segment ℝ p d) (hx : x ∈ segment ℝ p y) :
    x ∈ segment ℝ p d :=
  (convex_segment p d).segment_subset (left_mem_segment ℝ p d) hy hx

/-- **The triangle phase ends on two points**: under the triangle-phase invariant, if the robots
are on one line, two of them share a point. -/
theorem tri_exit {g : G3} {R : Rd} (hI : TInv g R) (hL : OnLine (cur g)) :
    ∃ a b, a ≠ b ∧ g.pos a = g.pos b := by
  by_contra hno
  push_neg at hno
  -- every robot is on its way: at the base, or between the base and its destination
  have hway : ∀ i, ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧
      g.pos i = R.p i + θ • (electDest (baseS R) i - R.p i) ∧ (i ∉ R.X → θ = 0) := by
    intro i
    by_cases hi : i ∈ R.X
    · obtain ⟨-, τ, hy⟩ := hI.ex i hi
      have h1 : R.y i ∈ segment ℝ (R.p i) (electDest (baseS R) i) := by
        rw [hy]; exact stopPoint_mem_segment _ _ _ _
      obtain ⟨θ, h0, h1', he⟩ := seg_param (segment_toward h1 (hI.pos_seg i hi))
      exact ⟨θ, h0, h1', he, fun h => absurd hi h⟩
    · exact ⟨0, le_rfl, zero_le_one, by rw [hI.pos_out i hi]; simp, fun _ => rfl⟩
  choose θ hθ0 hθ1 hθ hθX using hway
  by_cases hE : Equi (baseS R)
  · -- the centre and the rays
    set c := centroid (baseS R) with hc
    have hdest : ∀ j, electDest (baseS R) j = c := fun j => by simp [electDest, hE, hc]
    set w : Fin 3 → P := fun j => R.p j - c with hw
    have hsum : w 2 = -(w 0) - w 1 := by
      simp only [hw, hc, centroid, baseS]; module
    have hpos : ∀ j, g.pos j = c + (1 - θ j) • w j := by
      intro j; rw [hθ j, hdest]; simp only [hw]; module
    have hbase : orient (R.p 0) (R.p 1) (R.p 2) = 3 * cross (w 0) (w 1) := by
      have := orient_rays c (w 0) (w 1) 1 1 1
      rw [← hsum] at this
      simp only [one_smul, hw, add_sub_cancel] at this
      rw [this]; ring
    have hK : cross (w 0) (w 1) ≠ 0 := by
      intro h0; apply hI.base; unfold OnLine; show orient (R.p 0) (R.p 1) (R.p 2) = 0
      rw [hbase, h0, mul_zero]
    have hnow : orient (g.pos 0) (g.pos 1) (g.pos 2) = 0 := hL
    rw [hpos 0, hpos 1, hpos 2, hsum, orient_rays] at hnow
    have hprod : (1 - θ 0) * (1 - θ 1) + (1 - θ 1) * (1 - θ 2) + (1 - θ 0) * (1 - θ 2) = 0 := by
      rcases mul_eq_zero.1 hnow with h | h
      · exact absurd h hK
      · exact h
    have hn : ∀ j, 0 ≤ 1 - θ j := fun j => by linarith [hθ1 j]
    have p01 := mul_nonneg (hn 0) (hn 1); have p12 := mul_nonneg (hn 1) (hn 2)
    have p02 := mul_nonneg (hn 0) (hn 2)
    have z01 : (1 - θ 0) * (1 - θ 1) = 0 := by linarith
    have z12 : (1 - θ 1) * (1 - θ 2) = 0 := by linarith
    have z02 : (1 - θ 0) * (1 - θ 2) = 0 := by linarith
    have hat : ∀ j, 1 - θ j = 0 → g.pos j = c := fun j h => by rw [hpos j, h, zero_smul, add_zero]
    rcases mul_eq_zero.1 z01 with h0 | h1
    · rcases mul_eq_zero.1 z12 with h1 | h2
      · exact hno 0 1 (by decide) (by rw [hat 0 h0, hat 1 h1])
      · exact hno 0 2 (by decide) (by rw [hat 0 h0, hat 2 h2])
    · rcases mul_eq_zero.1 z02 with h0 | h2
      · exact hno 0 1 (by decide) (by rw [hat 0 h0, hat 1 h1])
      · exact hno 1 2 (by decide) (by rw [hat 1 h1, hat 2 h2])
  · -- one mover along the contracted edge
    by_cases hX : ∃ m, m ∈ R.X
    · obtain ⟨m, hm⟩ := hX
      have hen := (hI.ex m hm).1
      obtain ⟨-, hdest, -⟩ := electDest_enabled (baseS R) hE hen
      have hothers : ∀ j, j ≠ m → g.pos j = R.p j := by
        intro j hj
        by_cases hjX : j ∈ R.X
        · exact absurd (enabled_unique (baseS R) hE (hI.ex j hjX).1 hen) hj
        · exact hI.pos_out j hjX
      set k := pv (baseS R) m with hk
      have hkm : m ≠ k := (pv_ne _ m).symm
      obtain ⟨l, hml, hkl⟩ := exists_third m k hkm
      have hline := (onLine_iff_perm (cur g) hkm hkl hml).1 hL
      simp only [cur] at hline
      rw [hθ m, hdest, hothers k (Ne.symm hkm), hothers l (Ne.symm hml)] at hline
      rw [show (baseS R k).1 = R.p k from rfl, orient_slide] at hline
      have hb : orient (R.p m) (R.p k) (R.p l) ≠ 0 := by
        intro h0; apply hI.base
        exact (onLine_iff_perm (baseS R) hkm hkl hml).2 h0
      rcases mul_eq_zero.1 hline with h | h
      · apply hno m k hkm
        rw [hθ m, hdest, hothers k (Ne.symm hkm), show θ m = 1 by linarith]
        simp [baseS]
      · exact hb h
    · push_neg at hX
      apply hI.base
      have : ∀ j, g.pos j = R.p j := fun j => hI.pos_out j (hX j)
      unfold OnLine; show orient (R.p 0) (R.p 1) (R.p 2) = 0
      rw [← this 0, ← this 1, ← this 2]; exact hL

/-- The invariant holds up to the first time on a line. -/
theorem inv_upto {g : ℕ → G3} {tr : ℕ → Fin 3 → ℝ} {bit : ℕ → Fin 3 → Bool} {ev : ℕ → Ev 3 P}
    {R₀ : Rd} (hR : EventAbs.IsRun out4 g tr bit ev) (hI0 : TInv (g 0) R₀) :
    ∀ t, (∀ s < t, ¬ OnLine (cur (g s))) → TInv (g t) (recR g ev R₀ t) := by
  intro t
  induction t with
  | zero => intro _; exact hI0
  | succ t ih =>
    intro h
    rw [hR.step]
    exact inv_step (ih fun s hs => h s (by omega)) (h t (by omega)) (tr t) (bit t) (ev t)

/-- **The first time on a line** (Lemma 14 for three robots, positions): it exists, the
triangle-phase invariant still holds there, and two robots share a point. -/
theorem tri_first_line {g : ℕ → G3} {tr : ℕ → Fin 3 → ℝ} {bit : ℕ → Fin 3 → Bool}
    {ev : ℕ → Ev 3 P} {R₀ : Rd} (hR : EventAbs.IsRun out4 g tr bit ev) (hI0 : TInv (g 0) R₀) :
    ∃ t, OnLine (cur (g t)) ∧ (∀ s < t, ¬ OnLine (cur (g s))) ∧
      TInv (g t) (recR g ev R₀ t) ∧ ∃ a b, a ≠ b ∧ (g t).pos a = (g t).pos b := by
  have hex := tri_phase_ends hR hI0
  refine ⟨Nat.find hex, Nat.find_spec hex, fun s hs => Nat.find_min hex hs, ?_⟩
  have hI := inv_upto hR hI0 (Nat.find hex) (fun s hs => Nat.find_min hex hs)
  exact ⟨hI, tri_exit hI (Nat.find_spec hex)⟩

end MobilityMatters.Survey.Gathering.Nakai

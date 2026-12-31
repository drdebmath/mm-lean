module

public import MobilityMatters.Survey.MutualVisibility.Shared.OlGaplLeOfSeen
public import MobilityMatters.Survey.MutualVisibility.Shared.OlGaplCommon
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressCoreNC
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyNC

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC one axis ([Poudel2021FaultTolerant], f = 0)

| source | Lean name | status |
|---|---|---|
| Algorithm 4, outward and strip step | `lateral_le_drop`, `drop_le_south`, `drop_le_line` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.OneLineStepNC

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.Program MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgramNC MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.ProgressCoreNC
open MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetyNC MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.SafetySight MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.GeometryNC

/-! ## Helpers -/

/-- A robot of the line of robot `i` in its sight is in the seen line, and bounds the line gap. -/
theorem ol_gapL_le_of_seen {k : ℕ} (cf : Fin k → P × Fin 3) (i m : Fin k) (hmi : m ≠ i)
    (hsee : SeesOpaque (fun l => (cf l).1) i m) (h1 : (cf m).1 1 = (cf i).1 1)
    (h0 : (cf m).1 0 ≠ (cf i).1 0) :
    (lineL (cf i).1 (gview cf i)).Nonempty ∧
      gapL (cf i).1 (gview cf i) ≤ |(cf m).1 0 - (cf i).1 0| := by
  exact MobilityMatters.Survey.MutualVisibility.Shared.OlGaplLeOfSeen.ol_gapL_le_of_seen
    cf i m hmi hsee h1 h0

/-- The seen line is nonempty and its gap is at most the distance to any robot of the line. -/
theorem ol_gapL {k : ℕ} (cf : Fin k → P × Fin 3) (i j : Fin k) (p : P) (hi : (cf i).1 = p)
    (hj1 : (cf j).1 1 = p 1) (hj0 : (cf j).1 0 ≠ p 0) :
    (lineL p (gview cf i)).Nonempty ∧ gapL p (gview cf i) ≤ |(cf j).1 0 - p 0| := by
  exact MobilityMatters.Survey.MutualVisibility.Shared.OlGaplCommon.ol_gapL_common cf i j p hi hj1 hj0

/-- A point of a segment is its start plus a fraction in `[0, 1]` of the displacement. -/
theorem ol_seg_coord {p d q : P} (hq : q ∈ segment ℝ p d) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ c : Fin 2, q c = p c + t * (d c - p c) := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hq
  refine ⟨b, hb, by linarith, fun c => ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have h : a = 1 - b := by linarith
  subst h
  ring

/-- Eight times the drop of a move is at most four steps. -/
theorem ol_drop_le_eps (σ : ℝ) {p q : P} {O : Finset (P × Fin 3)}
    (hq : q ∈ segment ℝ p (destNCσ σ p O)) :
    8 * (p 1 - q 1) ≤ 4 * epsNC p O := by
  obtain ⟨t, ht0, ht1, hc⟩ := ol_seg_coord hq
  have h1 := hc 1
  rw [nc_dest1] at h1
  have he := epsNC_pos p O
  rw [h1]
  nlinarith

/-- The move's horizontal displacement is at most its vertical drop. -/
theorem lateral_le_drop (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) {p q : P} {O : Finset (P × Fin 3)}
    (hq : q ∈ segment ℝ p (destNCσ σ p O)) :
    |q 0 - p 0| ≤ p 1 - q 1 := by
  obtain ⟨t, ht0, ht1, hc⟩ := ol_seg_coord hq
  have h0 := hc 0
  have h1 := hc 1
  rw [nc_dest0] at h0
  rw [nc_dest1] at h1
  have he := epsNC_pos p O
  have hK0 : (0 : ℝ) ≤ (slopeIdxNCσ σ p O : ℝ) := Nat.cast_nonneg _
  have hKpos : (0 : ℝ) < (slopeIdxNCσ σ p O : ℝ) + 1 := by linarith
  have hσa : |σ| = 1 := by rcases hσ with h | h <;> simp [h]
  have hs : |σ / ((slopeIdxNCσ σ p O : ℝ) + 1)| ≤ 1 := by
    rw [abs_div, hσa, abs_of_pos hKpos, div_le_one hKpos]
    linarith
  have hnn : 0 ≤ t * (epsNC p O / 2) := by positivity
  have hm := mul_le_mul_of_nonneg_left hs hnn
  have hx : q 0 - p 0 = t * (epsNC p O / 2) * (σ / ((slopeIdxNCσ σ p O : ℝ) + 1)) := by
    rw [h0]; ring
  rw [hx, abs_mul, abs_of_nonneg hnn, h1]
  nlinarith

/-- The drop is at most an eighth of the distance to any robot South at the Look. -/
theorem drop_le_south {k : ℕ} {inst : PlaneInstance k} (r : RunNC k inst)
    {s : ℕ} {σ : ℝ} {i : Fin k} (hR : NcRec r s σ i) {q : P}
    (hq : q ∈ segment ℝ (inst.start i) (NcD r s σ i)) (j : Fin k)
    (hj : r.posAt s j 1 < inst.start i 1) :
    8 * (inst.start i 1 - q 1) ≤ inst.start i 1 - r.posAt s j 1 := by
  have hps : r.posAt s i = inst.start i := hR.2.2.2.2
  have hd : 8 * (inst.start i 1 - q 1) ≤ 4 * epsNC (inst.start i) (gview (ncC r s) i) :=
    ol_drop_le_eps σ hq
  have he := nc_eps_le_hS (inst.start i) (gview (ncC r s) i)
  obtain ⟨m, hmi, hsee, hm1, hjm⟩ := exists_seen_south_above (fun l => r.posAt s l) i j
    (by show r.posAt s j 1 < r.posAt s i 1; rw [hps]; exact hj)
  have hjm' : r.posAt s j 1 ≤ r.posAt s m 1 := hjm
  have hmem : ncC r s m ∈ southL (inst.start i) (gview (ncC r s) i) := by
    unfold southL
    rw [Finset.mem_filter]
    refine ⟨(mem_gview (ncC r s) i _).2 ⟨m, Or.inr ⟨hmi, hsee⟩, rfl⟩, ?_⟩
    show r.posAt s m 1 < inst.start i 1
    rw [← hps]
    exact hm1
  have hne : (southL (inst.start i) (gview (ncC r s) i)).Nonempty := ⟨_, hmem⟩
  have hh : hS (inst.start i) (gview (ncC r s) i) ≤ inst.start i 1 - r.posAt s m 1 := by
    unfold hS gapS
    rw [ite_eq_left hne, dite_eq_left hne]
    have h2 : r.posAt s m 1 ≤
        (southL (inst.start i) (gview (ncC r s) i)).sup' hne (fun x => x.1 1) :=
      Finset.le_sup' (fun x : P × Fin 3 => x.1 1) hmem
    linarith
  linarith

/-- The drop is at most an eighth of the distance to any other robot of the horizontal line. -/
theorem drop_le_line {k : ℕ} {inst : PlaneInstance k} (r : RunNC k inst)
    {s : ℕ} {σ : ℝ} {i : Fin k} (hR : NcRec r s σ i) {q : P}
    (hq : q ∈ segment ℝ (inst.start i) (NcD r s σ i)) (j : Fin k)
    (hj : r.posAt s j 1 = inst.start i 1) (hne : r.posAt s j 0 ≠ inst.start i 0) :
    8 * (inst.start i 1 - q 1) ≤ |r.posAt s j 0 - inst.start i 0| := by
  have hps : r.posAt s i = inst.start i := hR.2.2.2.2
  have hd : 8 * (inst.start i 1 - q 1) ≤ 4 * epsNC (inst.start i) (gview (ncC r s) i) :=
    ol_drop_le_eps σ hq
  obtain ⟨hn, hg⟩ := ol_gapL (ncC r s) i j (inst.start i) hps hj hne
  have hg' : gapL (inst.start i) (gview (ncC r s) i) ≤ |r.posAt s j 0 - inst.start i 0| := hg
  by_cases hsn : (southL (inst.start i) (gview (ncC r s) i)).Nonempty
  · obtain ⟨y, hy⟩ := hsn
    obtain ⟨x, hx, hxeq⟩ := Finset.exists_mem_eq_inf' hn (fun x : P × Fin 3 => |x.1 0 - inst.start i 0|)
    have hgx : gapL (inst.start i) (gview (ncC r s) i) = |x.1 0 - inst.start i 0| := by
      unfold gapL
      rw [dite_eq_left hn]
      exact hxeq
    have hxl := hx
    unfold lineL at hxl
    rw [Finset.mem_filter] at hxl
    obtain ⟨hxO, hx1, hxp⟩ := hxl
    have hyl := hy
    unfold southL at hyl
    rw [Finset.mem_filter] at hyl
    obtain ⟨hyO, hy1⟩ := hyl
    have hx0 : x.1 0 ≠ inst.start i 0 := fun h0 => hxp (Geometry.g_ext h0 hx1)
    have hyp : y.1 ≠ inst.start i := by
      intro h
      rw [h] at hy1
      exact lt_irrefl _ hy1
    have hcross : crossAt (inst.start i) x.1 y.1 =
        (x.1 0 - inst.start i 0) * (y.1 1 - inst.start i 1) := by
      unfold crossAt
      rw [hx1]
      ring
    have hcne : crossAt (inst.start i) x.1 y.1 ≠ 0 := by
      rw [hcross]
      exact mul_ne_zero (sub_ne_zero.2 hx0) (ne_of_lt (sub_neg.2 hy1))
    have hmem : (x, y) ∈ allPairs (inst.start i) (gview (ncC r s) i) := by
      unfold allPairs
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hxO, hyO⟩, hcne⟩
    have hsh : shadowA (inst.start i) (gview (ncC r s) i) ≤
        |crossAt (inst.start i) x.1 y.1| /
          (l1At (inst.start i) x.1 + l1At (inst.start i) y.1) := by
      unfold shadowA
      rw [dite_eq_left ⟨_, hmem⟩]
      exact Finset.inf'_le (fun z : (P × Fin 3) × (P × Fin 3) =>
        |crossAt (inst.start i) z.1.1 z.2.1| /
          (l1At (inst.start i) z.1.1 + l1At (inst.start i) z.2.1)) hmem
    have hpos : 0 < l1At (inst.start i) x.1 + l1At (inst.start i) y.1 :=
      add_pos (nc_l1_pos_of_ne hxp) (nc_l1_pos_of_ne hyp)
    have hb : |crossAt (inst.start i) x.1 y.1| /
        (l1At (inst.start i) x.1 + l1At (inst.start i) y.1) ≤ |x.1 0 - inst.start i 0| := by
      rw [div_le_iff₀ hpos, hcross, abs_mul]
      unfold l1At
      rw [hx1, sub_self, abs_zero]
      nlinarith [abs_nonneg (x.1 0 - inst.start i 0), abs_nonneg (y.1 0 - inst.start i 0),
        abs_nonneg (y.1 1 - inst.start i 1)]
    have he := nc_eps_le_sh (inst.start i) (gview (ncC r s) i)
    linarith
  · have he := nc_eps_le_hS (inst.start i) (gview (ncC r s) i)
    have hh : hS (inst.start i) (gview (ncC r s) i) = gapL (inst.start i) (gview (ncC r s) i) := by
      unfold hS
      rw [ite_eq_right hsn]
    linarith

end MobilityMatters.Survey.MutualVisibility.LightsAsyncOneAxis.Poudel2021FaultTolerant.OneLineStepNC

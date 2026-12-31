module

public import MobilityMatters.Survey.Dispersion.AsvlSolver
public import MobilityMatters.Survey.Dispersion.AsvlPorts
public import MobilityMatters.Survey.Dispersion.UniformRotorUpper
public import MobilityMatters.Survey.Dispersion.Models.Assumptions.Base
public import MobilityMatters.Survey.Dispersion.RowLemmas

@[expose] public section

/-!
# Asvl: rows `base_3` and `base_2` (12 Nov 2026)

Over the generated model `model_base` (`composeTCounted`: a program that reads labels pays
`⌈log₂ k⌉` bits), exactly as generated:

* `obligation_Shintaku2020Knowledge_base_3` — memory `O(log (k + Δ))`, time
  `O(min (m, min (k Δ, k²)) log k)`.

The program is `Asvl.asvlProgram` (Shintaku, Sudo, Kakugawa, Masuzawa 2020).  Time
`≤ 82 min (m, kΔ, k²) log₂ k + 28` (from `ARun.dispersed`); memory
`≤ ⌈log₂ (D+1)⌉ + 8 size (k + D + 4) + ⌈log₂ k⌉ ≤ 10 log₂ (k + D) + 34`.
-/

namespace MobilityMatters.Survey.Dispersion.AsvlRows

open Classical
open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.Dispersion.Models
open MobilityMatters.Survey.Dispersion.AsvlSolver
open MobilityMatters.Survey.Dispersion.AsvlEngine (P)
open MobilityMatters.Survey.Dispersion.IDDFSSolver (n_le_edges)
open MobilityMatters.Survey.Dispersion.GraphFacts (sum_degree_le degree_eq_H)

/-! ## Arithmetic -/

/-- For `1 ≤ x`, `2 ^ ⌊log₂ x⌋` is at least `1` and `x < 2 · 2 ^ ⌊log₂ x⌋`.  Used by `mem3` and
`memN` to turn the `Nat.size` and `Nat.clog` terms of the memory bounds into multiples of
`Nat.log2`. -/
theorem log2_facts (x : ℕ) (hx : 1 ≤ x) :
    1 ≤ 2 ^ Nat.log2 x ∧ x < 2 * 2 ^ Nat.log2 x := by
  refine ⟨Nat.one_le_two_pow, ?_⟩
  have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) x
  rw [← Nat.log2_eq_log_two, pow_succ] at this
  linarith

/-- **The memory bound**: `⌈log₂ (D+1)⌉ + 8 size (k + D + 4) + ⌈log₂ k⌉ ≤ 40 log₂ (k + D) + 40`. -/
theorem mem3 (k D : ℕ) (hk : 1 ≤ k) :
    Nat.clog 2 (D + 1) + 8 * Nat.size (k + D + 4) + Nat.clog 2 k ≤
      40 * Nat.log2 (k + D) + 40 := by
  obtain ⟨hP1, hx⟩ := log2_facts (k + D) (by omega)
  set L := Nat.log2 (k + D)
  set Q := 2 ^ L with hQ
  have e1 : 2 ^ (L + 1) = 2 * Q := by rw [pow_succ]; ring
  have e4 : 2 ^ (L + 4) = 16 * Q := by rw [pow_add]; norm_num; ring
  have h1 : Nat.size (k + D + 4) ≤ L + 4 := Nat.size_le.mpr (by rw [e4]; omega)
  have h2 : Nat.clog 2 (D + 1) ≤ L + 1 := Nat.clog_le_of_le_pow (by rw [e1]; omega)
  have h3 : Nat.clog 2 k ≤ L + 1 := Nat.clog_le_of_le_pow (by rw [e1]; omega)
  omega

/-- `2 m ≤ Σ deg` (in fact equal). -/
theorem twoM_le (w : GraphAgentInstance) : 2 * instanceEdges w ≤ ∑ v, w.G.degree v := by
  letI := w.hAdj
  unfold instanceEdges
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  exact Finset.sum_le_sum (fun v _ => (degree_eq_H w v).ge)

/-- **The time bound**: `tEndA ≤ 82 min (m, min (kD, k²)) log₂ k + 28`. -/
theorem time3 (w : GraphAgentInstance) (hc : w.H.Connected) (hkn : w.team ≤ w.n) :
    tEndA w ≤ 82 * (min (instanceEdges w) (min (w.team * w.D) (w.team ^ 2)) *
      Nat.log2 w.team) + 28 := by
  have hag : (P w.team).agents = w.team := Nat.max_eq_right w.hteam
  have hk := w.hteam
  unfold tEndA
  rw [hag]
  have hS := sum_degree_le w
  set K := w.team
  set m := instanceEdges w
  set M := min m (min (K * w.D) (K ^ 2)) with hM
  have hsq : K ^ 2 = K * K := by ring
  -- `min (Σ deg, min (KD, KK)) ≤ 2 M`
  have hB : min (∑ v, w.G.degree v) (min (K * w.D) (K * K)) ≤ 2 * M := by
    rw [hM, ← hsq]
    rcases le_total m (min (K * w.D) (K ^ 2)) with h | h
    · rw [min_eq_left h]; exact (min_le_left _ _).trans hS
    · rw [min_eq_right h]; exact (min_le_right _ _).trans (by omega)
  rcases Nat.lt_or_ge K 2 with hK1 | hK2
  · have hK : K = 1 := by omega
    have hl : Nat.log 2 K = 0 := by rw [hK]; rfl
    have hmin : min (∑ v, w.G.degree v) (min (K * w.D) (K * K)) ≤ 1 := by
      rw [hK]; exact (min_le_right _ _).trans (min_le_right _ _)
    rw [hl]
    omega
  · have hn : 2 ≤ w.n := by omega
    have hD := RowLemmas.one_le_D w hc hn
    have hm := n_le_edges w hc
    have hKD : K ≤ K * w.D := Nat.le_mul_of_pos_right _ hD
    have hKK : K ≤ K ^ 2 := by rw [hsq]; exact Nat.le_mul_of_pos_right _ (by omega)
    have hM1 : K ≤ 2 * M := by
      rw [hM]
      rcases le_total m (min (K * w.D) (K ^ 2)) with h | h
      · rw [min_eq_left h]; omega
      · rw [min_eq_right h]
        rcases le_total (K * w.D) (K ^ 2) with h' | h'
        · rw [min_eq_left h']; omega
        · rw [min_eq_right h']; omega
    have hL : 1 ≤ Nat.log 2 K := Nat.le_log_of_pow_le (by norm_num) (by simpa using hK2)
    rw [← Nat.log2_eq_log_two] at hL ⊢
    have hX : 4 * K + 4 + (5 * min (∑ v, w.G.degree v) (min (K * w.D) (K * K)) + 5) + 4 * K + 6
        ≤ 41 * M := by omega
    calc (Nat.log2 K + 1) *
          (4 * K + 4 + (5 * min (∑ v, w.G.degree v) (min (K * w.D) (K * K)) + 5) + 4 * K + 6)
        ≤ (2 * Nat.log2 K) * (41 * M) := Nat.mul_le_mul (by omega) hX
      _ = 82 * (M * Nat.log2 K) := by ring
      _ ≤ 82 * (M * Nat.log2 K) + 28 := by omega

/-! ## The rows -/

/-- **Row `base_3`** ([Shintaku2020Knowledge]): memory `O(log (k + Δ))`, time
`O(min (m, min (k Δ, k²)) log k)`, over `model_base`, exactly as generated. -/
theorem obligation_Shintaku2020Knowledge_base_3_asvl :
    Claims.dispersion.obligation_Shintaku2020Knowledge_base_3 model_base
      model_base_assumptions := by
  have hcomm : axes_base.communication ≠ .none := by decide
  have hknow : axes_base.knowledge ≠ .boundN := by decide
  unfold Claims.dispersion.obligation_Shintaku2020Knowledge_base_3
  rw [show model_base = composeTCounted axes_base familyGoal false (partsOf axes_base familyGoal) from rfl]
  have hadm : ∀ w, Covers (composeTCounted axes_base familyGoal false (partsOf axes_base familyGoal)) .finite 0
      (asvlAlg axes_base hcomm) w → (partsOf axes_base familyGoal).instanceOk axes_base w :=
    fun w hw => (composeU_admits _ _ _ _ _ _).1 ((Covers_finite _ _ _ _).1 hw)
  refine ⟨asvlAlg axes_base hcomm, 0, ⟨⟨GraphFacts.oneDispInst, ?_⟩, trivial,
    ⟨40, fun w hw => ?_⟩, ⟨⟨82, fun w hw => ?_⟩, fun w hw => ?_⟩, fun w hw => ?_⟩⟩
  · exact (Covers_finite _ _ _ _).2 ((composeU_admits _ _ _ _ _ _).2
      (GraphFacts.oneDispInst_ok axes_base rfl (Or.inl rfl)))
  · have hw' := hadm w hw
    have hag : (P w.team).agents = w.team := Nat.max_eq_right w.hteam
    have h1 := composeTCounted_bits_le axes_base familyGoal false (partsOf axes_base familyGoal)
      (asvlAlg axes_base hcomm) w
    have h2 := asvl_bits_le axes_base hcomm rfl rfl rfl rfl rfl trivial hknow w hw'
    have h3 := mem3 w.team w.D w.hteam
    unfold regA at h2
    rw [hag] at h2
    show (composeTCounted axes_base familyGoal false (partsOf axes_base familyGoal)).bits (asvlAlg axes_base hcomm) w ≤
      40 * Nat.log2 (w.team + w.D) + 40
    omega
  · have hw' := hadm w hw
    have hc : w.H.Connected := hw'.2.2.2.2.2.2.1 trivial
    have hkn : w.team ≤ w.n := by have := hw'.1; exact this.2
    have h1 := (asvl_time_le axes_base hcomm rfl rfl rfl rfl rfl trivial w hw').1
    have h2 := time3 w hc hkn
    show (composeU axes_base familyGoal false (partsOf axes_base familyGoal)).time (asvlAlg axes_base hcomm) w ≤
      82 * (min (instanceEdges w) (min (w.team * w.D) (w.team ^ 2)) * Nat.log2 w.team) + 82
    omega
  · exact (asvl_time_le axes_base hcomm rfl rfl rfl rfl rfl trivial w (hadm w hw)).2
  · exact asvl_solves axes_base hcomm rfl rfl rfl rfl rfl trivial w (hadm w hw)

#print axioms obligation_Shintaku2020Knowledge_base_3_asvl

/-! ## Row `base_2`: memory `O(log n)` -/

section base2

open MobilityMatters.Common MobilityMatters.Schedule MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Dispersion.AsvlEngine

/-- **The memory part of the light never changes** (`entry = none`, `data = 0`): Asvl keeps
everything in its register. -/
theorem mem_const {w : GraphAgentInstance} (axes : GraphAgentAxes)
    (h : (P w.team).agents = w.team) (e : Exec w w.team)
    (hs : ∀ t, e.sched t = Set.univ) (h0 : e.conf 0 = (partsOf axes familyGoal).initialConf w (P w.team) h)
    (hnf : NoFaults e) : ∀ t i, (eLight e t i).mem.entry = none := by
  intro t
  induction t with
  | zero =>
    intro i
    simp [eLight, h0, Parts.initialConf, P, GraphUniformProgram.runProgram, Asvl.asvlProgram]
  | succ t _ =>
    intro i
    have hf := hnf t i
    have ha : i ∈ e.sched t := by rw [hs t]; trivial
    unfold RelaxedExecution.FollowsStep at hf
    unfold eLight
    rw [hf, Common.step]
    simp only [ha, ↓reduceIte]
    simp only [graphAgentSystem, labelledAgentSystem, P, GraphUniformProgram.runProgram,
      GraphAgentProgram.toAlgorithm, Asvl.asvlProgram, GraphAgentProgram.computeFixed]

/-- **Asvl's memory in the measure of `composeU` is at most `8 size (n + 3)` bits.** -/
theorem bits_n (hcomm : axes_base.communication ≠ .none) (w : GraphAgentInstance)
    (hw : (partsOf axes_base familyGoal).instanceOk axes_base w) :
    (composeU axes_base familyGoal false (partsOf axes_base familyGoal)).bits (asvlAlg axes_base hcomm) w ≤
      8 * Nat.size (w.n + 3) := by
  have hcount : axes_base.count = .kLeN := rfl
  have hsync : axes_base.timing = .sync := rfl
  have hconn : w.H.Connected := hw.2.2.2.2.2.2.1 trivial
  -- the executions behind a used memory value or register
  have hrun : ∀ (h : (P w.team).agents = w.team) (e : Exec w w.team),
      (timingOf axes_base.timing).predicate e.sched → e.conf 0 = (partsOf axes_base familyGoal).initialConf w (P w.team) h →
      (partsOf axes_base familyGoal).execOk axes_base w h e →
      (∀ t, e.sched t = Set.univ) ∧ NoFaults e := by
    intro h e ht h0 hok
    exact ⟨by rw [hsync] at ht; exact ht, noFaults_of_ok axes_base rfl w h e hok⟩
  change (partsOf axes_base familyGoal).instanceBits axes_base w (P w.team) ≤ _
  unfold Parts.instanceBits
  change (knowledgeOf axes_base.knowledge).control _ _ + _ ≤ _
  rw [GraphFacts.knowledgeOf_control_of_ne_boundN _ (by decide)]
  · have hcard : ((partsOf axes_base familyGoal).usedMemory axes_base w (P w.team)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      have key : ∀ x ∈ (partsOf axes_base familyGoal).usedMemory axes_base w (P w.team), x.2.2 = none := by
        intro x hx
        simp only [Parts.usedMemory, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨h, e, t, i, ht, h0, hok, -, rfl⟩ := hx
        obtain ⟨hs, hnf⟩ := hrun h e ht h0 hok
        exact mem_const axes_base h e hs h0 hnf t i
      intro x hx y hy
      have hs1 : (P w.team).states = 1 := rfl
      have hd1 : (P w.team).dataStates = 1 := rfl
      refine Prod.ext (Fin.ext (by have := x.1.isLt; have := y.1.isLt; omega))
        (Prod.ext (Fin.ext (by have := x.2.1.isLt; have := y.2.1.isLt; omega)) ?_)
      rw [key x hx, key y hy]
    have hreg : (partsOf axes_base familyGoal).registerBits axes_base w (P w.team) ≤ 8 * Nat.size (w.n + 3) := by
      have hb : ∀ z ∈ (P w.team).regBits '' (partsOf axes_base familyGoal).usedRegs axes_base w (P w.team),
          z ≤ 8 * Nat.size (w.n + 3) := by
        rintro _ ⟨r, hr, rfl⟩
        obtain ⟨h, e, t, i, htime, h0, hok, _, _, hr⟩ := hr
        have ht : (timingOf axes_base.timing).predicate e.sched := htime
        obtain ⟨hs, hnf⟩ := hrun h e ht h0 hok
        have hinv := reg_eq axes_base rfl h e hs h0 hnf t i
        have hR := (toARun axes_base rfl hw rfl h e hs h0 hnf hcount hconn).reg_size_all t i
        change Nat.size r ≤ _
        rw [← hr]
        change Nat.size (eLight e t i).reg ≤ _
        rw [hinv.1]
        exact hR
      exact csSup_le' hb
    have : Nat.clog 2 ((partsOf axes_base familyGoal).usedMemory axes_base w (P w.team)).card = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h | h <;> rw [h] <;> rfl
    omega

/-- `8 size (n + 3) + ⌈log₂ k⌉ ≤ 30 log₂ n + 30` for `1 ≤ k ≤ n`. -/
theorem memN (n k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ n) :
    8 * Nat.size (n + 3) + Nat.clog 2 k ≤ 30 * Nat.log2 n + 30 := by
  obtain ⟨hP1, hx⟩ := log2_facts n (by omega)
  set L := Nat.log2 n
  set Q := 2 ^ L with hQ
  have e1 : 2 ^ (L + 1) = 2 * Q := by rw [pow_succ]; ring
  have e3 : 2 ^ (L + 3) = 8 * Q := by rw [pow_add]; norm_num; ring
  have h1 : Nat.size (n + 3) ≤ L + 3 := Nat.size_le.mpr (by rw [e3]; omega)
  have h3 : Nat.clog 2 k ≤ L + 1 := Nat.clog_le_of_le_pow (by rw [e1]; omega)
  omega

/-- **Row `base_2`** ([Kshemkalyani2019Fast]): memory `O(log n)`, time
`O(min (m, k Δ) log k)`, over `model_base`, exactly as generated. -/
theorem obligation_Kshemkalyani2019Fast_base_2_asvl :
    Claims.dispersion.obligation_Kshemkalyani2019Fast_base_2 model_base
      model_base_assumptions := by
  have hcomm : axes_base.communication ≠ .none := by decide
  unfold Claims.dispersion.obligation_Kshemkalyani2019Fast_base_2
  rw [show model_base = composeTCounted axes_base familyGoal false (partsOf axes_base familyGoal) from rfl]
  have hadm : ∀ w, Covers (composeTCounted axes_base familyGoal false (partsOf axes_base familyGoal)) .finite 0
      (asvlAlg axes_base hcomm) w → (partsOf axes_base familyGoal).instanceOk axes_base w :=
    fun w hw => (composeU_admits _ _ _ _ _ _).1 ((Covers_finite _ _ _ _).1 hw)
  refine ⟨asvlAlg axes_base hcomm, 0, ⟨⟨GraphFacts.oneDispInst, ?_⟩, trivial,
    ⟨30, fun w hw => ?_⟩, ⟨⟨82, fun w hw => ?_⟩, fun w hw => ?_⟩, fun w hw => ?_⟩⟩
  · exact (Covers_finite _ _ _ _).2 ((composeU_admits _ _ _ _ _ _).2
      (GraphFacts.oneDispInst_ok axes_base rfl (Or.inl rfl)))
  · have hw' := hadm w hw
    have hkn : w.team ≤ w.n := by have := hw'.1; exact this.2
    have h1 := composeTCounted_bits_le axes_base familyGoal false (partsOf axes_base familyGoal)
      (asvlAlg axes_base hcomm) w
    have h2 := bits_n hcomm w hw'
    have h3 := memN w.n w.team w.hteam hkn
    show (composeTCounted axes_base familyGoal false (partsOf axes_base familyGoal)).bits (asvlAlg axes_base hcomm) w ≤
      30 * Nat.log2 (instanceSize w) + 30
    unfold instanceSize
    omega
  · have hw' := hadm w hw
    have hc : w.H.Connected := hw'.2.2.2.2.2.2.1 trivial
    have hkn : w.team ≤ w.n := by have := hw'.1; exact this.2
    have h1 := (asvl_time_le axes_base hcomm rfl rfl rfl rfl rfl trivial w hw').1
    have h2 := time3 w hc hkn
    have h3 : min (instanceEdges w) (min (w.team * w.D) (w.team ^ 2)) * Nat.log2 w.team ≤
        min (instanceEdges w) (w.team * w.D) * Nat.log2 w.team :=
      Nat.mul_le_mul_right _ (min_le_min_left _ (min_le_left _ _))
    show (composeU axes_base familyGoal false (partsOf axes_base familyGoal)).time (asvlAlg axes_base hcomm) w ≤
      82 * (min (instanceEdges w) (w.team * w.D) * Nat.log2 w.team) + 82
    omega
  · exact (asvl_time_le axes_base hcomm rfl rfl rfl rfl rfl trivial w (hadm w hw)).2
  · exact asvl_solves axes_base hcomm rfl rfl rfl rfl rfl trivial w (hadm w hw)

#print axioms obligation_Kshemkalyani2019Fast_base_2_asvl

end base2

/-! ## Rows that follow: `base_0`, `directed_0` -/

/-- `log₂ k ≤ k`. -/
theorem log2_le_self (k : ℕ) : Nat.log2 k ≤ k := by
  rcases Nat.eq_zero_or_pos k with h0 | h0
  · subst h0; simp
  · rw [Nat.log2_eq_log_two]; exact (Nat.log_lt_self 2 (by omega)).le

/-- **Row `base_0`** ([Augustine2018Tradeoffs]): memory `O(log n)`, time `O(m n)`, on the
instances with `k = n`, over `model_base`, exactly as generated. -/
theorem obligation_Augustine2018Tradeoffs_base_0_asvl :
    Claims.dispersion.obligation_Augustine2018Tradeoffs_base_0 model_base
      model_base_assumptions := by
  have hcomm : axes_base.communication ≠ .none := by decide
  unfold Claims.dispersion.obligation_Augustine2018Tradeoffs_base_0
  rw [show model_base = composeTCounted axes_base familyGoal false (partsOf axes_base familyGoal) from rfl]
  have hadm : ∀ w, Covers (composeTCounted axes_base familyGoal false (partsOf axes_base familyGoal)) .finite 0
      (asvlAlg axes_base hcomm) w → (partsOf axes_base familyGoal).instanceOk axes_base w :=
    fun w hw => (composeU_admits _ _ _ _ _ _).1 ((Covers_finite _ _ _ _).1 hw)
  refine ⟨asvlAlg axes_base hcomm, 0, ⟨⟨GraphFacts.oneDispInst, ?_, rfl⟩, trivial,
    ⟨30, fun w hw => ?_⟩, ⟨⟨82, fun w hw => ?_⟩, fun w hw => ?_⟩, fun w hw => ?_⟩⟩
  · exact (Covers_finite _ _ _ _).2 ((composeU_admits _ _ _ _ _ _).2
      (GraphFacts.oneDispInst_ok axes_base rfl (Or.inl rfl)))
  · have hw' := hadm w hw.1
    have hkn : w.team ≤ w.n := by have := hw'.1; exact this.2
    have h1 := composeTCounted_bits_le axes_base familyGoal false (partsOf axes_base familyGoal)
      (asvlAlg axes_base hcomm) w
    have h2 := bits_n hcomm w hw'
    have h3 := memN w.n w.team w.hteam hkn
    show (composeTCounted axes_base familyGoal false (partsOf axes_base familyGoal)).bits (asvlAlg axes_base hcomm) w ≤
      30 * Nat.log2 (instanceSize w) + 30
    unfold instanceSize
    omega
  · have hw' := hadm w hw.1
    have hc : w.H.Connected := hw'.2.2.2.2.2.2.1 trivial
    have hkn : w.team ≤ w.n := by have := hw'.1; exact this.2
    have h1 := (asvl_time_le axes_base hcomm rfl rfl rfl rfl rfl trivial w hw').1
    have h2 := time3 w hc hkn
    have h3 : min (instanceEdges w) (min (w.team * w.D) (w.team ^ 2)) * Nat.log2 w.team ≤
        instanceEdges w * instanceSize w :=
      Nat.mul_le_mul (min_le_left _ _) ((log2_le_self _).trans hkn)
    show (composeU axes_base familyGoal false (partsOf axes_base familyGoal)).time (asvlAlg axes_base hcomm) w ≤
      82 * (instanceEdges w * instanceSize w) + 82
    omega
  · exact (asvl_time_le axes_base hcomm rfl rfl rfl rfl rfl trivial w (hadm w hw.1)).2
  · exact asvl_solves axes_base hcomm rfl rfl rfl rfl rfl trivial w (hadm w hw.1)

#print axioms obligation_Augustine2018Tradeoffs_base_0_asvl

end MobilityMatters.Survey.Dispersion.AsvlRows

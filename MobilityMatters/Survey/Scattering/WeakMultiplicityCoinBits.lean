module

public import MobilityMatters.Survey.Scattering.WeakMultiplicityCoins

@[expose] public section

/-!
# Scattering with weak multiplicity detection: `Θ(log log n)` for bit-optimal programs (#7061)

[Bramas2017RandomBit] (arXiv version, printed pages), Theorem 4.5 and Corollary 4.1, over
`model_weak_multiplicity_coins`, for the class `BitOptimal`: `O(n log n)` expected random bits in
the FSYNC runs (`WeakMultiplicityCoinModel.lean`). The class is larger than the paper's, hence the
lower half is stronger.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4.4, p. 18, for `f = log log`, upper bound | `saLog_bitOptimal` | PROVED, for `saLog` |
| Theorem 4.5, p. 18, "bit optimal, so `k` is polynomial" | `bits_le_of_bitOptimal` | PROVED |
| Theorem 4.5, pp. 18-19 | `time_lower`, `obligation_lb_Bramas2017RandomBit_weak_multiplicity_1_at_model` | PROVED |
| the class has a solver | `bitOptimal_programsMet` | PROVED |
| Corollary 4.1, p. 19 | `obligation_optimal_time_weak_multiplicity_at_model` | PROVED |
| Theorem 3.1 (`n log n` random bits are necessary) | - | NOT STATED (not needed) |
| Theorem 4.1 (no `O(1)`) | - | NOT STATED here (#7062) |

## The proof

* **Bits of `saLog`.** With `u` occupied points a round costs `O(n 2 ^ f(u))` bits, and with
  probability at least `1 / 2` it raises `f(u)` or scatters the team. The potential `potBits` pays
  for every round, so the sum is `O(n 2 ^ f(n)) = O(n log n)`. Theorem 4.3 is not used.
* **Lower half.** A view does not show how many robots stand on a multiplicity point. Put as many
  robots there as there are points: the first round pays for all of them, so a bit-optimal program
  draws `O(log u)` bits on every view of `u` points with common axes. From the gathered start in
  FSYNC the number of points grows at most polynomially in a round, on every outcome of the coins,
  so `n` points need `Ω(log log n)` rounds. The bound already holds against the FSYNC adversary with
  common axes and full moves.

## Finding on the source

G2. Theorem 4.5, p. 18, says "bit optimal, so `k_A(C, P) = O(|C| ^ K)`" without an argument
(Theorem 3.2 is the other direction). `bits_le_of_bitOptimal` supplies one for weak detection.
-/

namespace MobilityMatters.Survey.Scattering.WeakMultiplicityCoinBits

open MeasureTheory Filter
open scoped ENNReal
open MobilityMatters.Common MobilityMatters.Plane MobilityMatters.Schedule
open MobilityMatters.Formalization
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.Plane.CoinRuns
open MobilityMatters.Survey.ObliviousExploration.ProbabilisticContract
open MobilityMatters.Survey.Scattering.WeakMultiplicityCoinModel
open MobilityMatters.Survey.Scattering.WeakMultiplicityCoins

noncomputable section

/-! ## The program is random bit optimal -/

section Upper

/-- The bits of one activation at the level `f u`: `O(2 ^ f u)`. -/
theorem bitsFor_le (N u : ℕ) : bitsFor N u ≤ (8 * N ^ 3 + 20) * 2 ^ phi u := by
  set i := phi u with hi
  have h1 : 1 ≤ 2 ^ i := Nat.one_le_two_pow
  have p1 : 2 ^ (i + 1) = 2 * 2 ^ i := by ring
  have p2 : 2 ^ (i + 1 + 1) = 4 * 2 ^ i := by ring
  refine Nat.clog_le_of_le_pow ?_
  unfold dests
  refine max_le ?_ (max_le ?_ ?_)
  · refine (Nat.lt_two_pow_self (n := 8 * N ^ 3)).le.trans (Nat.pow_le_pow_right (by norm_num)
      ((Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_right _ h1)))
  · have hx : target u ≤ 2 ^ (4 * 2 ^ i) := by
      unfold target phiInv; rw [← hi, p2]; exact Nat.sub_le _ _
    calc 16 * target u ^ 4 ≤ 16 * (2 ^ (4 * 2 ^ i)) ^ 4 := by gcongr
      _ = 2 ^ (4 + 16 * 2 ^ i) := by rw [← pow_mul, pow_add]; norm_num; ring_nf
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith [Nat.zero_le (8 * N ^ 3 * 2 ^ i)])
  · have hu : u ≤ 2 ^ (2 * 2 ^ i) := by
      have : u ≤ phiInv i := (phiInv_isGreatest i).2 hi.symm
      unfold phiInv at this; rw [p1] at this; exact this.trans (Nat.sub_le _ _)
    calc u ^ 3 ≤ (2 ^ (2 * 2 ^ i)) ^ 3 := by gcongr
      _ = 2 ^ (6 * 2 ^ i) := by rw [← pow_mul]; ring_nf
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by nlinarith [Nat.zero_le (8 * N ^ 3 * 2 ^ i)])

/-- The constant of the bit count. -/
def bitC (N : ℕ) : ℕ := 8 * N ^ 3 + 20

open Classical in
/-- A bound on the expected number of bits still to draw. -/
def potBits (N : ℕ) {n : ℕ} (c : Config n) : ℕ :=
  if IsScattered c then 0 else 2 * n * bitC N * (2 ^ (phi n + 1) - 2 ^ phi (occ c))

variable {N : ℕ} {w : ScatterWorld} {adv : AdaptAdv w.n}

/-- The bits of a round. -/
theorem roundBits_le (ω : CoinOutcome w.n) (t : ℕ) : roundBits (saLog N) w adv ω t ≤
    w.n * bitC N * 2 ^ phi (occ (runOf (saLog N) w adv ω t)) := by
  classical
  unfold roundBits
  refine (Finset.sum_le_card_nsmul _ _
    (bitC N * 2 ^ phi (occ (runOf (saLog N) w adv ω t))) fun i _ => ?_).trans ?_
  · split_ifs
    · exact (saLog_bits_le N _ _ _).trans (bitsFor_le N _)
    · exact Nat.zero_le _
  · rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

/-- A scattered team draws no bit. -/
theorem roundBits_scattered (A : BitProgram) {ω : CoinOutcome w.n} {t : ℕ}
    (h : IsScattered (runOf A w adv ω t)) : roundBits A w adv ω t = 0 := by
  classical
  unfold roundBits
  refine Finset.sum_eq_zero fun i _ => ite_eq_right ?_
  rintro ⟨-, j, hj, e⟩
  exact hj (h e)

/-- The bits of round `t` are a function of the coins used before it. -/
theorem roundBits_same (hA : Allowed (saLog N) w adv) {t : ℕ} {ω ω' : CoinOutcome w.n}
    (h : SameBits (bitsFor N w.n) t ω ω') :
    roundBits (saLog N) w adv ω t = roundBits (saLog N) w adv ω' t := by
  obtain ⟨h1, h2, h3, -⟩ := run_sameBits (saLog_bits_le' N) hA.2.2 t ω ω' h
  have hact : adv.active ω t = adv.active ω' t := by rw [active_eq hA, active_eq hA, h2]
  have hv : ∀ i, viewAt (saLog N) w adv ω t i = viewAt (saLog N) w adv ω' t i := fun i => by
    simp only [viewAt, AdaptAdv.planeAdv, h1, h3]
  unfold roundBits
  rw [hact, h1]
  exact Finset.sum_congr rfl fun i _ => by rw [hv i]

/-- **The bits of a round are paid by the potential**, in FSYNC. -/
theorem potBits_step (hA : Allowed (saLog N) w adv) (hF : ∀ ω, IsFSync (adv.sched ω)) (t : ℕ)
    (ω : CoinOutcome w.n) :
    (roundBits (saLog N) w adv ω t : ℝ≥0∞) + ∫⁻ ω', (potBits N (runOf (saLog N) w adv
        (redraw (now w.n t) ω ω') (t + 1)) : ℝ≥0∞) ∂(coinLaw w.n) ≤
      (potBits N (runOf (saLog N) w adv ω t) : ℝ≥0∞) := by
  classical
  have hrun := fun ω' => (run_sameBits (saLog_bits_le' N) hA.2.2 t _ ω
    (redraw_same (bitsFor N w.n) t ω ω')).1
  by_cases hs : IsScattered (runOf (saLog N) w adv ω t)
  · rw [roundBits_scattered _ hs]
    have h : ∀ ω', potBits N (runOf (saLog N) w adv (redraw (now w.n t) ω ω') (t + 1)) = 0 := by
      intro ω'
      have hs' := hs
      rw [← hrun ω'] at hs'
      rw [run_stop hA _ (Nat.le_succ t) hs']
      exact ite_eq_left hs'
    simp [h]
  · set c := runOf (saLog N) w adv ω t with hc
    set i := phi (occ c) with hi
    set K := w.n * bitC N with hK
    have hin : i ≤ phi w.n := phi_mono (occ_le c)
    have hpow : 2 * 2 ^ i ≤ 2 ^ (phi w.n + 1) := by
      rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hin)
    have hpt : ∀ ω', (potBits N (runOf (saLog N) w adv (redraw (now w.n t) ω ω') (t + 1)) : ℝ≥0∞) ≤
        ((2 * K * (2 ^ (phi w.n + 1) - 2 * 2 ^ i) : ℕ) : ℝ≥0∞) + ((K * 2 ^ i : ℕ) : ℝ≥0∞) *
          (2 * pairs N c (runOf (saLog N) w adv (redraw (now w.n t) ω ω') (t + 1)) Set.univ) := by
      intro ω'
      have hk : ∀ a b, c a ≠ c b → runOf (saLog N) w adv (redraw (now w.n t) ω ω') (t + 1) a ≠
          runOf (saLog N) w adv (redraw (now w.n t) ω ω') (t + 1) b := by
        intro a b h
        rw [← hrun ω'] at h
        exact run_keep hA _ (Nat.le_succ t) h
      set c' := runOf (saLog N) w adv (redraw (now w.n t) ω ω') (t + 1)
      unfold potBits
      by_cases hs' : IsScattered c'
      · rw [ite_eq_left hs']; simp
      rw [ite_eq_right hs', mul_assoc 2 w.n]
      by_cases hl : phi (occ c') < i + 1
      · have h1 := pairs_fail N hk hs' (lt_target hl).le
        have h2 : (2 : ℝ≥0∞) ≤ 2 * pairs N c c' Set.univ := by
          simpa using mul_le_mul_right h1 (2 : ℝ≥0∞)
        have h3 : phi (occ c') = i := le_antisymm (by omega) (phi_mono (occ_mono hk))
        rw [h3]
        refine le_trans ?_ (add_le_add_right (mul_le_mul_right h2 _) _)
        have h4 : 2 * K * (2 ^ (phi w.n + 1) - 2 ^ i) =
            2 * K * (2 ^ (phi w.n + 1) - 2 * 2 ^ i) + K * 2 ^ i * 2 := by
          obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hpow
          rw [hz, Nat.add_sub_cancel_left, show 2 * 2 ^ i + z - 2 ^ i = 2 ^ i + z by omega]
          ring
        exact_mod_cast h4.le
      · refine le_trans ?_ le_self_add
        have h5 : 2 * 2 ^ i ≤ 2 ^ phi (occ c') := by
          rw [mul_comm, ← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        exact_mod_cast Nat.mul_le_mul_left (2 * K) (Nat.sub_le_sub_left h5 _)
    have hint : ∫⁻ ω', (potBits N (runOf (saLog N) w adv
        (redraw (now w.n t) ω ω') (t + 1)) : ℝ≥0∞) ∂(coinLaw w.n) ≤
        ((2 * K * (2 ^ (phi w.n + 1) - 2 * 2 ^ i) : ℕ) : ℝ≥0∞) + ((K * 2 ^ i : ℕ) : ℝ≥0∞) := by
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_add_left measurable_const, lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _),
        lintegral_const_mul' _ _ (by simp)]
      simp only [lintegral_const, measure_univ, mul_one]
      refine add_le_add_right ?_ _
      refine (mul_le_mul_right (two_mul_half_le (le_trans ?_ (pairs_start N c))) _).trans
        (mul_one _).le
      exact pairs_step hA ω t ∅ (by rw [hF ω t, Set.empty_union]) fun _ _ h => h
    refine (add_le_add (Nat.cast_le.2 (roundBits_le ω t)) hint).trans ?_
    rw [← hc, ← hi, ← hK]
    unfold potBits
    rw [ite_eq_right hs, ← hi, mul_assoc 2 w.n, ← hK]
    have h4 : K * 2 ^ i + (2 * K * (2 ^ (phi w.n + 1) - 2 * 2 ^ i) + K * 2 ^ i) =
        2 * K * (2 ^ (phi w.n + 1) - 2 ^ i) := by
      obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le hpow
      rw [hz, Nat.add_sub_cancel_left, show 2 * 2 ^ i + z - 2 ^ i = 2 ^ i + z by omega]
      ring
    exact_mod_cast h4.le

/-- The expected number of bits drawn so far, plus the potential, is at most its first bound. -/
theorem expect_bits (hA : Allowed (saLog N) w adv) (hF : ∀ ω, IsFSync (adv.sched ω)) (t : ℕ) :
    ∫⁻ ω, (((∑ r ∈ Finset.range t, roundBits (saLog N) w adv ω r) +
        potBits N (runOf (saLog N) w adv ω t) : ℕ) : ℝ≥0∞) ∂(coinLaw w.n) ≤
      ((2 * w.n * bitC N * 2 ^ (phi w.n + 1) : ℕ) : ℝ≥0∞) := by
  classical
  induction t with
  | zero =>
    refine (lintegral_mono (g := fun _ => ((2 * w.n * bitC N * 2 ^ (phi w.n + 1) : ℕ) : ℝ≥0∞))
      fun ω => ?_).trans (by simp)
    refine Nat.cast_le.2 ?_
    rw [Finset.sum_range_zero, zero_add]
    unfold potBits
    split_ifs
    · exact Nat.zero_le _
    · exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  | succ t ih =>
    have hsame : ∀ s, ∀ ω ω', SameBits (bitsFor N w.n) s ω ω' →
        ∑ r ∈ Finset.range s, roundBits (saLog N) w adv ω r =
          ∑ r ∈ Finset.range s, roundBits (saLog N) w adv ω' r := fun s ω ω' h =>
      Finset.sum_congr rfl fun r hr => roundBits_same hA (h.mono (Finset.mem_range.1 hr).le)
    have hm : Measurable fun ω => (((∑ r ∈ Finset.range (t + 1), roundBits (saLog N) w adv ω r) +
        potBits N (runOf (saLog N) w adv ω (t + 1)) : ℕ) : ℝ≥0∞) :=
      measurable_of_sameBits fun ω ω' h => by
        rw [hsame (t + 1) ω ω' h, (run_sameBits (saLog_bits_le' N) hA.2.2 (t + 1) ω ω' h).1]
    rw [lintegral_redraw (now w.n t) hm]
    refine (lintegral_mono fun ω => ?_).trans ih
    have h1 : ∀ ω', (((∑ r ∈ Finset.range (t + 1),
        roundBits (saLog N) w adv (redraw (now w.n t) ω ω') r) +
        potBits N (runOf (saLog N) w adv (redraw (now w.n t) ω ω') (t + 1)) : ℕ) : ℝ≥0∞) =
        ((∑ r ∈ Finset.range t, roundBits (saLog N) w adv ω r : ℕ) : ℝ≥0∞) +
        ((roundBits (saLog N) w adv ω t : ℝ≥0∞) +
        (potBits N (runOf (saLog N) w adv (redraw (now w.n t) ω ω') (t + 1)) : ℝ≥0∞)) := by
      intro ω'
      have hs := redraw_same (bitsFor N w.n) t ω ω'
      rw [Finset.sum_range_succ, hsame t _ ω hs, roundBits_same hA hs]
      push_cast; ring
    simp only [h1]
    rw [lintegral_add_left measurable_const, lintegral_add_left measurable_const]
    simp only [lintegral_const, measure_univ, mul_one]
    rw [Nat.cast_add]
    exact add_le_add_right (potBits_step hA hF t ω) _

/-- **The program is random bit optimal**: `O(n log n)` expected bits in FSYNC (Theorem 4.4
for `f = log ∘ log`, p. 18). -/
theorem saLog_bitOptimal (N : ℕ) : BitOptimal (saLog N) := by
  refine ⟨4 * bitC N, fun w hw adv hA hF => ?_⟩
  have h1 : expBits (saLog N) w adv ≤ ((2 * w.n * bitC N * 2 ^ (phi w.n + 1) : ℕ) : ℝ≥0∞) := by
    have hm : ∀ t, Measurable fun ω => (roundBits (saLog N) w adv ω t : ℝ≥0∞) := fun t =>
      measurable_of_sameBits (B := bitsFor N w.n) (t := t) fun ω ω' h => by
        rw [roundBits_same hA h]
    unfold expBits
    rw [lintegral_tsum fun t => (hm t).aemeasurable]
    refine ENNReal.tsum_le_of_sum_range_le fun t => ?_
    rw [← lintegral_finsetSum _ fun r _ => hm r]
    refine (lintegral_mono fun ω => ?_).trans (expect_bits hA hF t)
    push_cast
    exact le_self_add
  refine h1.trans (Nat.cast_le.2 ?_)
  have h2 : 2 * w.n * bitC N * 2 ^ (phi w.n + 1) = 4 * bitC N * (w.n * 2 ^ phi w.n) := by ring
  rw [h2]
  by_cases h0 : Nat.log2 w.n = 0
  · have h3 : w.n < 2 ^ (Nat.log2 w.n + 1) := Nat.lt_log2_self
    rw [h0] at h3
    have h4 : w.n = 1 := by omega
    rw [h4]
    have h5 : phi 1 = 0 := by decide
    rw [h5]; omega
  · have h3 : 2 ^ phi w.n ≤ Nat.log2 w.n := Nat.log2_self_le h0
    have := Nat.mul_le_mul_left (4 * bitC N) (Nat.mul_le_mul_left w.n h3)
    omega

end Upper

/-! ## Bit-optimal programs draw few bits on every view -/

section Lower

/-- A frame with the common axes and the origin `p`. -/
abbrev frameAt (p : P) : Frame := { compassFrame with origin := p }

/-- Equal supports and equal multiplicity points give equal weak observations. -/
theorem weak_congr {m m' : Multiset P} (h1 : ∀ q, q ∈ m ↔ q ∈ m')
    (h2 : ∀ q, m.count q = 1 ↔ m'.count q = 1) :
    Multiplicity.observe .weak m = Multiplicity.observe .weak m' := by
  refine Finset.ext fun ⟨q, o⟩ => ?_
  rw [mem_weak, mem_weak, h1 q]
  have : Occupancy.ofCount (m.count q) = Occupancy.ofCount (m'.count q) := by
    unfold Occupancy.ofCount
    simp only [h2 q]
  rw [this]

/-- Every finite collection of positions is a configuration. -/
theorem exists_config (m : Multiset P) :
    ∃ (n : ℕ) (c : Config n), n = Multiset.card m ∧ Finset.univ.val.map c = m := by
  refine Quotient.inductionOn m fun l => ⟨l.length, l.get, rfl, ?_⟩
  exact (Fin.univ_val_map l.get).trans (congrArg _ (List.ofFn_get l))

/-- The multiplicity of a point counts the robots on it. -/
theorem count_config {n : ℕ} (c : Config n) (p : P) [DecidablePred fun i => c i = p] :
    (Finset.univ.val.map c).count p = (Finset.univ.filter fun i => c i = p).card := by
  classical
  rw [Multiset.count_map]
  have : (Finset.univ.filter fun i => c i = p) = Finset.univ.filter fun i => p = c i :=
    Finset.filter_congr fun _ _ => eq_comm
  rw [Finset.card_def, this]
  rfl

/-- **Theorem 4.5, p. 18, the step "bit optimal, so `k` is polynomial in the number of points"**,
which the paper states without an argument. The view does not show how many robots stand on a
multiplicity point; with as many robots there as there are points, the first round already pays
`u · bits`. -/
theorem bits_le_of_bitOptimal {A : BitProgram} {C : ℕ}
    (hC : ∀ w : ScatterWorld, 1 ≤ w.n → ∀ adv : AdaptAdv w.n, Allowed A w adv →
      (∀ ω, IsFSync (adv.sched ω)) →
      expBits A w adv ≤ ((C * (w.n * Nat.log2 w.n) + C : ℕ) : ℝ≥0∞))
    {n : ℕ} (c : Config n) {i : Fin n} (hi : ∃ j ≠ i, c j = c i) :
    A.bits (look (frameAt (c i)) c i) ≤ 3 * C * Nat.log2 (occ c) + 7 * C := by
  classical
  set p := c i with hp
  set M := Finset.univ.val.map c with hM
  set D := Finset.univ.image c with hD
  set D₂ := D.filter fun q => M.count q ≠ 1 with hD₂
  set u := occ c with hu
  have huD : D.card = u := by rw [hu, occ]
  have hu1 : 1 ≤ u := occ_pos (Nat.one_le_iff_ne_zero.2 fun h => by subst h; exact i.elim0) c
  have hmemM : ∀ q, q ∈ M ↔ q ∈ D := fun q => by simp [hM, hD]
  have hpM : M.count p ≠ 1 := by
    obtain ⟨j, hj, e⟩ := hi
    have : 2 ≤ M.count p := by
      rw [hM, count_config]
      refine (Finset.card_pair hj).symm.le.trans (Finset.card_le_card fun l hl => ?_)
      rcases Finset.mem_insert.1 hl with h | h
      · simp [h, e]
      · simp [Finset.mem_singleton.1 h, hp]
    omega
  have hpD : p ∈ D := by simp [hD, hp]
  set M' : Multiset P := D.val + D₂.val + Multiset.replicate u p with hM'
  obtain ⟨n', c', hn', hc'⟩ := exists_config M'
  have hcount : ∀ q, M'.count q = (if q ∈ D then 1 else 0) + (if q ∈ D₂ then 1 else 0) +
      if p = q then u else 0 := by
    intro q
    rw [hM', Multiset.count_add, Multiset.count_add, Multiset.count_replicate,
      Multiset.count_eq_of_nodup D.nodup, Multiset.count_eq_of_nodup D₂.nodup]
    rfl
  have hcp : 2 + u = M'.count p := by
    rw [hcount, ite_eq_left hpD, ite_eq_left (Finset.mem_filter.2 ⟨hpD, hpM⟩), ite_eq_left rfl]
  have hmem' : ∀ q, q ∈ M ↔ q ∈ M' := by
    intro q
    rw [hmemM, hM']
    simp only [Multiset.mem_add, Finset.mem_val, Multiset.mem_replicate]
    constructor
    · exact fun h => Or.inl (Or.inl h)
    · rintro ((h | h) | ⟨-, rfl⟩)
      · exact h
      · exact (Finset.mem_filter.1 h).1
      · exact hpD
  have hone : ∀ q, M.count q = 1 ↔ M'.count q = 1 := by
    intro q
    rw [hcount]
    by_cases hqD : q ∈ D
    · by_cases hq1 : M.count q = 1
      · have h1 : q ∉ D₂ := fun h => (Finset.mem_filter.1 h).2 hq1
        have h2 : p ≠ q := fun h => hpM (h ▸ hq1)
        simp [hqD, hq1, h1, h2]
      · have h1 : q ∈ D₂ := Finset.mem_filter.2 ⟨hqD, hq1⟩
        simp only [hq1, false_iff, ite_eq_left hqD, ite_eq_left h1]
        omega
    · have h1 : q ∉ D₂ := fun h => hqD (Finset.mem_filter.1 h).1
      have h2 : p ≠ q := fun h => hqD (h ▸ hpD)
      have h3 : M.count q = 0 := Multiset.count_eq_zero.2 fun h => hqD ((hmemM q).1 h)
      simp [hqD, h1, h2, h3]
  -- the views agree
  have hview : ∀ l, c' l = p → look (frameAt (c' l)) c' l = look (frameAt p) c i := by
    intro l hl
    have h1 : Multiplicity.observe .weak (visiblePositions .unlimited (frameAt p) c' l) =
        Multiplicity.observe .weak (visiblePositions .unlimited (frameAt p) c i) := by
      have e1 : visiblePositions .unlimited (frameAt p) c' l = M'.map (frameAt p).toLocal := by
        rw [visiblePositions_all, ← hc', Multiset.map_map]; rfl
      have e2 : visiblePositions .unlimited (frameAt p) c i = M.map (frameAt p).toLocal := by
        rw [visiblePositions_all, hM, Multiset.map_map]; rfl
      rw [e1, e2]
      refine weak_congr (fun q => ?_) fun q => ?_
      · simp only [Multiset.mem_map, hmem']
      · by_cases hq : ∃ q', (frameAt p).toLocal q' = q
        · obtain ⟨q', rfl⟩ := hq
          rw [Multiset.count_map_eq_count' _ _ (toLocal_inj _),
            Multiset.count_map_eq_count' _ _ (toLocal_inj _), hone]
        · have z : ∀ m : Multiset P, (m.map (frameAt p).toLocal).count q = 0 := fun m =>
            Multiset.count_eq_zero.2 fun h => by
              obtain ⟨q', -, e⟩ := Multiset.mem_map.1 h; exact hq ⟨q', e⟩
          rw [z, z]
    simp only [look, hl, h1, ← hp]
  have hn3 : n' ≤ 3 * u := by
    have h1 : D₂.card ≤ D.card := Finset.card_filter_le _ _
    have h2 : n' = D.card + D₂.card + u := by
      rw [hn', hM', Multiset.card_add, Multiset.card_add, Multiset.card_replicate]; rfl
    omega
  have hn1 : 1 ≤ n' := by
    have : M'.count p ≤ n' := hn' ▸ Multiset.count_le_card _ _
    omega
  let w' : ScatterWorld := ⟨n', c'⟩
  have hcost : ∀ ω, u * A.bits (look (frameAt p) c i) ≤ roundBits A w' (fsyncAdv n') ω 0 := by
    intro ω
    set G := Finset.univ.filter fun l => c' l = p with hG
    have hGc : 2 + u = G.card := by rw [hcp, ← hc', count_config]
    have h1 : ∀ l ∈ G, (if l ∈ (fsyncAdv n').active ω 0 ∧
        ∃ j ≠ l, runOf A w' (fsyncAdv n') ω 0 j = runOf A w' (fsyncAdv n') ω 0 l
        then A.bits (viewAt A w' (fsyncAdv n') ω 0 l) else 0) =
        A.bits (look (frameAt p) c i) := by
      intro l hl
      have hl' : c' l = p := (Finset.mem_filter.1 hl).2
      have h2 : ∃ j ≠ l, c' j = c' l := by
        obtain ⟨j, hj, hjl⟩ := Finset.exists_mem_ne (s := G) (by omega) l
        exact ⟨j, hjl, (Finset.mem_filter.1 hj).2.trans hl'.symm⟩
      rw [ite_eq_left ⟨by simp [AdaptAdv.active, fsyncAdv], h2⟩]
      exact congrArg A.bits (hview l hl')
    unfold roundBits
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (Finset.subset_univ G))
    rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have hexp : ((u * A.bits (look (frameAt p) c i) : ℕ) : ℝ≥0∞) ≤ expBits A w' (fsyncAdv n') := by
    unfold expBits
    calc ((u * A.bits (look (frameAt p) c i) : ℕ) : ℝ≥0∞)
        = ∫⁻ _ω, ((u * A.bits (look (frameAt p) c i) : ℕ) : ℝ≥0∞) ∂(coinLaw w'.n) := by simp
      _ ≤ _ := lintegral_mono fun ω => (Nat.cast_le.2 (hcost ω)).trans
          (ENNReal.le_tsum (f := fun t => (roundBits A w' (fsyncAdv n') ω t : ℝ≥0∞)) 0)
  have hfin : u * A.bits (look (frameAt p) c i) ≤ C * (n' * Nat.log2 n') + C := by
    exact_mod_cast hexp.trans (hC w' hn1 (fsyncAdv n') (fsync_allowed A hn1) fun _ _ => rfl)
  have hlog : Nat.log2 n' ≤ Nat.log2 u + 2 := by
    have h1 : n' ≤ u * 2 ^ 2 := by omega
    simp only [Nat.log2_eq_log_two]
    refine (Nat.log_mono_right h1).trans ?_
    rw [pow_two, ← mul_assoc, Nat.log_mul_base (by norm_num) (by omega),
      Nat.log_mul_base (by norm_num) (by omega)]
  refine Nat.le_of_mul_le_mul_left (hfin.trans ?_) hu1
  calc C * (n' * Nat.log2 n') + C ≤ C * (3 * u * (Nat.log2 u + 2)) + C * u := by
        gcongr; exact Nat.le_mul_of_pos_right _ hu1
    _ = u * (3 * C * Nat.log2 u + 7 * C) := by ring

/-! ## The number of points grows at most polynomially in a round -/

/-- A robot's position is a function of `g`: there are at most as many points as values of `g`. -/
theorem occ_le_of_factor {n : ℕ} {β : Type*} [DecidableEq β] {f : Config n} {g : Fin n → β}
    (h : ∀ i j, g i = g j → f i = f j) : occ f ≤ (Finset.univ.image g).card := by
  classical
  obtain ⟨e, he⟩ := (Function.factorsThrough_iff (f := g) f).1 fun i j hij => h i j hij
  unfold occ
  rw [show Finset.univ.image f = (Finset.univ.image g).image e by
    rw [Finset.image_image, ← he]]
  exact Finset.card_image_le

/-- Robots on one point have the same view through the same frame. -/
theorem look_congr {n : ℕ} (F : Frame) (c : Config n) {i j : Fin n} (h : c i = c j) :
    look F c i = look F c j := by
  simp only [look, visiblePositions_all, h]

/-- **In FSYNC with common axes each point splits into at most `k` points.** -/
theorem occ_succ_le {A : BitProgram} {C n : ℕ}
    (hb : ∀ (c : Config n) (i : Fin n), (∃ j ≠ i, c j = c i) →
      A.bits (look (frameAt (c i)) c i) ≤ 3 * C * Nat.log2 (occ c) + 7 * C)
    (s : Config n) (ω : CoinOutcome n) (t : ℕ) :
    occ (runOf A ⟨n, s⟩ (fsyncAdv n) ω (t + 1)) ≤ occ (runOf A ⟨n, s⟩ (fsyncAdv n) ω t) *
      2 ^ (3 * C * Nat.log2 (occ (runOf A ⟨n, s⟩ (fsyncAdv n) ω t)) + 7 * C) := by
  classical
  set c := runOf A ⟨n, s⟩ (fsyncAdv n) ω t with hc
  set b := 3 * C * Nat.log2 (occ c) + 7 * C with hbd
  have hact : ∀ i, i ∈ (fsyncAdv n).active ω t := fun i => by simp [AdaptAdv.active, fsyncAdv]
  have hpos : ∀ i, runOf A ⟨n, s⟩ (fsyncAdv n) ω (t + 1) i = stopPoint (c i)
      ((frameAt (c i)).toGlobal (A.prog (look (frameAt (c i)) c i) (ω.tape t i))) 1 1 := by
    intro i
    rw [run_succ]
    exact coinStep_active .unlimited (.nonRigid 1) A.prog _ _ _ (hact i)
  let g : Fin n → P × (Fin b → Bool) := fun i => (c i, fun l => ω.tape t i l)
  refine (occ_le_of_factor (g := g) fun i j hij => ?_).trans ?_
  · by_cases h : i = j
    · rw [h]
    obtain ⟨h1, h2⟩ := Prod.mk.inj hij
    rw [hpos, hpos]
    have h3 : A.prog (look (frameAt (c i)) c i) (ω.tape t i) =
        A.prog (look (frameAt (c j)) c j) (ω.tape t j) := by
      rw [show look (frameAt (c j)) c j = look (frameAt (c i)) c i by
        rw [← h1]; exact look_congr _ c h1.symm]
      exact A.reads _ _ _ fun l hl =>
        congrFun h2 ⟨l, hl.trans_le (hb c i ⟨j, Ne.symm h, h1.symm⟩)⟩
    rw [h3, h1]
  · have hsub : Finset.univ.image g ⊆
        (Finset.univ.image c) ×ˢ (Finset.univ : Finset (Fin b → Bool)) := by
      intro q hq
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
      simp [g]
    refine (Finset.card_le_card hsub).trans ?_
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, occ]

/-- **At least `f n / E` rounds from a gathered start**, on every outcome of the coins. -/
theorem phi_le_of_scattered {A : BitProgram} {C n : ℕ}
    (hb : ∀ (c : Config n) (i : Fin n), (∃ j ≠ i, c j = c i) →
      A.bits (look (frameAt (c i)) c i) ≤ 3 * C * Nat.log2 (occ c) + 7 * C)
    (ω : CoinOutcome n) {T : ℕ}
    (hT : IsScattered (runOf A (gathered n) (fsyncAdv n) ω T)) : phi n ≤ (14 * C + 2) * T := by
  classical
  have key : ∀ t, ∃ l, occ (runOf A (gathered n) (fsyncAdv n) ω t) ≤ 2 ^ l ∧
      l + 1 ≤ (14 * C + 2) ^ t := by
    intro t
    induction t with
    | zero =>
      refine ⟨0, ?_, by simp⟩
      have : Finset.univ.image (gathered n).start ⊆ {0} := by
        intro q hq
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hq
        exact Finset.mem_singleton_self _
      exact (Finset.card_le_card this).trans (by simp)
    | succ t ih =>
      obtain ⟨l, h1, h2⟩ := ih
      refine ⟨l + (3 * C * l + 7 * C), ?_, ?_⟩
      · refine (occ_succ_le hb (gathered n).start ω t).trans ?_
        rw [pow_add 2 l]
        refine Nat.mul_le_mul h1 (Nat.pow_le_pow_right (by norm_num) ?_)
        have h3 : Nat.log2 (occ (runOf A (gathered n) (fsyncAdv n) ω t)) ≤ l := by
          rw [Nat.log2_eq_log_two]
          exact (Nat.log_mono_right h1).trans (Nat.log_pow (by norm_num) l).le
        exact Nat.add_le_add_right (Nat.mul_le_mul_left _ h3) _
      · rw [pow_succ]
        nlinarith [Nat.mul_le_mul_right (14 * C + 2) h2, Nat.zero_le (C * l)]
  obtain ⟨l, h1, h2⟩ := key T
  rw [occ_scattered hT] at h1
  change n ≤ 2 ^ l at h1
  set E := 14 * C + 2
  have h3 : Nat.log2 n ≤ 2 ^ (E * T) := by
    calc Nat.log2 n ≤ l := by
          rw [Nat.log2_eq_log_two]
          exact (Nat.log_mono_right h1).trans (Nat.log_pow (by norm_num) l).le
      _ ≤ E ^ T := by omega
      _ ≤ (2 ^ E) ^ T := Nat.pow_le_pow_left Nat.lt_two_pow_self.le T
      _ = _ := (pow_mul 2 E T).symm
  unfold phi
  rw [Nat.log2_eq_log_two (n := Nat.log2 n)]
  exact (Nat.log_mono_right h3).trans (Nat.log_pow (by norm_num) _).le

/-- In FSYNC `t` rounds are `t` epochs. -/
theorem le_epochsUpTo {n : ℕ} (hn : 1 ≤ n) (ω : CoinOutcome n) (t : ℕ) :
    t ≤ epochsUpTo ((fsyncAdv n).sched ω) t := by
  classical
  unfold epochsUpTo
  exact Nat.le_findGreatest le_rfl
    ((epochsBetween_fsync_iff hn fun _ => rfl).2 (by omega))

/-- **[Bramas2017RandomBit] Theorem 4.5, pp. 18-19**, at one team: a bit-optimal program needs
`Ω(log log n)` expected epochs from the gathered start, already in FSYNC. -/
theorem time_lower {A : BitProgram} {C n : ℕ} (hn : 1 ≤ n)
    (hb : ∀ (c : Config n) (i : Fin n), (∃ j ≠ i, c j = c i) →
      A.bits (look (frameAt (c i)) c i) ≤ 3 * C * Nat.log2 (occ c) + 7 * C)
    {m : ℕ} (hm : ExpTimeLe A (gathered n) m) : phi n ≤ (14 * C + 2) * m := by
  classical
  have h1 := hm (fsyncAdv n) (fsync_allowed A (w := gathered n) hn)
  have hpt : ∀ ω : CoinOutcome n, ((phi n : ℕ) : ℝ≥0∞) ≤ ((14 * C + 2 : ℕ) : ℝ≥0∞) *
      ((hitEpochs ((fsyncAdv n).sched ω) IsScattered
        (runOf A (gathered n) (fsyncAdv n) ω) : ℕ∞) : ℝ≥0∞) := by
    intro ω
    by_cases h : ∃ T, IsScattered (runOf A (gathered n) (fsyncAdv n) ω T)
    · have h2 : ((Nat.find h : ℕ) : ℕ∞) ≤ hitEpochs ((fsyncAdv n).sched ω) IsScattered
          (runOf A (gathered n) (fsyncAdv n) ω) := le_iInf₂ fun T hT => by
        exact_mod_cast (Nat.find_min' h hT).trans (le_epochsUpTo hn ω T)
      have h3 := phi_le_of_scattered hb ω (Nat.find_spec h)
      calc ((phi n : ℕ) : ℝ≥0∞) ≤ (((14 * C + 2) * Nat.find h : ℕ) : ℝ≥0∞) := Nat.cast_le.2 h3
        _ = ((14 * C + 2 : ℕ) : ℝ≥0∞) * (((Nat.find h : ℕ) : ℕ∞) : ℝ≥0∞) := by
            rw [Nat.cast_mul]; rfl
        _ ≤ _ := mul_le_mul_right (ENat.toENNReal_le.2 h2) _
    · have h2 : hitEpochs ((fsyncAdv n).sched ω) IsScattered
          (runOf A (gathered n) (fsyncAdv n) ω) = ⊤ := iInf₂_eq_top.2 fun T hT => absurd ⟨T, hT⟩ h
      rw [h2, ENat.toENNReal_top, ENNReal.mul_top (by simp)]
      exact le_top
  have h2 : ((phi n : ℕ) : ℝ≥0∞) ≤ ((14 * C + 2 : ℕ) : ℝ≥0∞) * (m : ℝ≥0∞) := by
    calc ((phi n : ℕ) : ℝ≥0∞) = ∫⁻ _ω, ((phi n : ℕ) : ℝ≥0∞) ∂(coinLaw n) := by simp
      _ ≤ _ := lintegral_mono hpt
      _ = _ := lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)
      _ ≤ _ := mul_le_mul_right h1 _
  exact_mod_cast h2

end Lower

/-! ## The rows -/

/-- **[Bramas2017RandomBit] Theorem 4.5, pp. 18-19**: a bit-optimal program does not scatter in
`o(log log n)` expected epochs. -/
theorem obligation_lb_Bramas2017RandomBit_weak_multiplicity_1_at_model :
    Claims.scattering.obligation_lb_Bramas2017RandomBit_weak_multiplicity_1
      model_weak_multiplicity_coins model_weak_multiplicity_coins_assumptions BitOptimal := by
  rintro ⟨A, C, hC⟩ -
  refine ⟨14 * C + 2, by omega, fun N => ⟨gathered (2 ^ 2 ^ N), Nat.one_le_two_pow, trivial,
    ?_, ?_⟩⟩
  · show N ≤ Nat.log2 (Nat.log2 (2 ^ 2 ^ N))
    rw [Nat.log2_two_pow, Nat.log2_two_pow]
  · by_cases hT : model_weak_multiplicity_coins.timeBounded A (gathered (2 ^ 2 ^ N))
    · right
      have h1 : ExpTimeLe A (gathered (2 ^ 2 ^ N))
          (model_weak_multiplicity_coins.time A (gathered (2 ^ 2 ^ N))) := Nat.sInf_mem hT
      exact (time_lower Nat.one_le_two_pow (fun c i hi => bits_le_of_bitOptimal hC c hi) h1).trans
        (Nat.le_add_right _ _)
    · exact Or.inl hT

/-- The class of the bit-optimal programs has a solver. -/
theorem bitOptimal_programsMet : model_weak_multiplicity_coins.ProgramsMet BitOptimal :=
  ⟨saLog 1, saLog_bitOptimal 1, ⟨gathered 1, le_rfl⟩, fun _ hw => saLog_solves 1 hw⟩

/-- **[Bramas2017RandomBit] Corollary 4.1, p. 19**: the time `Θ(log log n)` is optimal among the
bit-optimal programs, and `saLog` attains it. -/
theorem obligation_optimal_time_weak_multiplicity_at_model :
    Claims.scattering.obligation_optimal_time_weak_multiplicity
      model_weak_multiplicity_coins model_weak_multiplicity_coins_assumptions BitOptimal := by
  refine ⟨⟨⟨saLog 1, saLog_bitOptimal 1⟩, 0, ?_⟩,
    obligation_lb_Bramas2017RandomBit_weak_multiplicity_1_at_model⟩
  exact saLog_meets 1 0

end

end MobilityMatters.Survey.Scattering.WeakMultiplicityCoinBits

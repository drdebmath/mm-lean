module

public import MobilityMatters.Theorems.TreesEveryN

@[expose] public section

/-!
# Corridor pumping (Lemma P of the report), continued: (F2), the corridor, the forward phase

**Report.** `proof/trees-known-n-every-n-closure.md`, Section 4.1.

This file continues `MobilityMatters.Theorems.TreesEveryN`, which formalises the free walk
of the corridor (`eps`, `sigma`, `qSeq`, `dSeq`), its periodicity, (F1) and `Lambda_K`.
Here we formalise

* **(F2)**: the first hitting time `T h` of a level `h` by the free walk (`hitTime`, defined
  with `Nat.find`), its existence above the first period, `T h > mu + p`,
  `T (h + Delta) = T h + p`, the equality of the states before the two hits, and the
  consequence that the state before the first hit of `h` depends only on `h mod Delta`;
  both for `Delta > 0`, `h > M+` and for `Delta < 0`, `h < M-`;
* the **corridor dynamics**: the map `tau`, one step of the robot in the corridor of length
  `L` (`corrStep`) and the run (`corrRun`), and the fact that the run follows the free walk
  while the walk stays strictly between `ell` and the tip (`corrRun_free`);
* the **forward phase**: the outcome of the excursion of a robot arriving at `v_1`, up to its
  first visit of the tip (`FwdOutcome`, `FwdResult`), the four cases of the report, and the
  headline `forward_pumping`: for `L, L' ≥ K + 2` with `L ≡ L' [MOD Lambda_K]` the outcome is
  the same.

## The model

As in `MobilityMatters.Theorems.TreesEveryN`: a robot is a Moore machine `A` with `K` states
(`MooreAgent`); at a node of degree `d` it leaves by the port `lambda s mod d`, and on
entering a node it reads the entry port and the degree (`delta s port degree`); it stops
when it is in a halting state.  The corridor of length `L` is the path `v_1 … v_L` attached at
the node `ell` of the core tree through the port `pℓ` of `ell` (`Corr`).  The positions are
`0, …, L`: the position `0` is `ell`, the position `i ≥ 1` is `v_i`, and `L` is the tip.  At
`v_i` (`1 ≤ i < L`) the port `0` leads towards `ell` and the port `1` towards `v_{i+1}`; the
tip `v_L` has the single port `0`.  The node `ell` has degree `degℓ` in the corridor tree.

The corridor step `corrStep` is the report's paragraph "Corridor dynamics": from an inner
position `1 ≤ i ≤ L - 1` in a non-halting state `s` the robot moves forward if `lambda s` is
odd and backward otherwise; it arrives at an inner node in state `sigma s`, at the tip in state
`tau s = delta s 0 1`, at `ell` in state `delta s pℓ degℓ`; from the tip it moves back to
`L - 1` and arrives in state `delta s 1 2`.  The excursion is over once the robot is at `ell`:
what happens there depends on the core tree, which is not modelled here, so `corrStep` keeps
the robot at the position `0`.  A robot in a halting state does not move.

## Correspondence

| human proof (report `proof/trees-known-n-every-n-closure.md`) | Lean declaration | status |
|---|---|---|
| §4.1 "(F2)": the first hitting time `T h` of the level `h` | `Reaches`, `hitTime`, `dSeq_hitTime`, `hitTime_le`, `dSeq_ne_of_lt_hitTime`, `hitTime_pos`, `IsFirstHit`, `isFirstHit_hitTime`, `hitTime_eq` | defined; basic properties proved |
| §4.1 `M+`, `M-`: the extreme levels over `t ≤ mu + p` | `levelMax`, `levelMin`, `dSeq_le_levelMax`, `levelMin_le_dSeq`, `levelMax_le` | defined; proved |
| §4.1 "(F2)", `Delta > 0`, `h > M+`: `T h` exists | `f2_reaches` | proved |
| — `T h > mu + p` | `f2_hitTime_gt` | proved |
| — `T (h + Delta) = T h + p` (and `T (h + k Delta) = T h + k p`) | `f2_hitTime_add`, `f2_hitTime_add_mul` | proved |
| — `q_{T(h+Delta)-1} = q_{T(h)-1}` | `f2_state`, `f2_state_add` | proved |
| — "hence `q_{T(h)-1}` depends only on `h mod Delta`" | `f2_state_mod` | proved |
| §4.1 "(F2)", the symmetric statement for `Delta < 0`, `h < M-` | `f2_neg_reaches`, `f2_neg_hitTime_gt`, `f2_neg_hitTime_add`, `f2_neg_hitTime_add_mul`, `f2_neg_state`, `f2_neg_state_add`, `f2_neg_state_mod` | proved |
| the arithmetic behind (F2) (discrete intermediate values, shift of first hits) | `exists_eq_of_le_up`, `exists_eq_of_le_down`, `exists_firstHit`, `firstHit_exists`, `firstHit_gt`, `IsFirstHit.shift`, `IsFirstHit.shift_mul`, `isFirstHit_neg` | proved |
| §4.1 "Corridor dynamics": `tau`, the corridor step | `tau`, `corrStep`, `corrRun`, `corrStep_fwd`, `corrStep_back`, `corrStep_stop` | defined; proved |
| §4.1 "The robot inside the corridor follows the free walk until it arrives at position `0` or `L`, or halts" | `corrRun_free` (from any inner position `i`), `fwd_free` (from `v_1`) | proved |
| §4.1 "Forward phase": the outcome of the excursion up to the first visit of the tip | `FwdOutcome`, `FwdResult`, `FwdResult.unique` | defined; uniqueness proved |
| — the exits of the corridor run (return to `ell`, halt, run forever, reach the tip) | `fwd_ell`, `fwd_halt`, `fwd_forever`, `fwd_tip` | proved |
| — "If `rho < infinity` … `rho < mu + p ≤ K`" | `first_halt_lt` (with `qSeq_reduce`) | proved |
| — case 1, `rho < infinity`: the robot halts, or returns to `ell` first; independent of `L` | `forward_halts_early` | proved (the bound `rho ≤ K - 1` is used in the proof, `first_halt_lt`, but is not part of the conclusion) |
| — case 2, `rho = infinity`, `Delta ≤ 0`: the tip is never reached; return to `ell` or run forever, independent of `L` | `forward_drift_nonpos` | proved |
| — case 3, `rho = infinity`, `M- ≤ -1`: return to `ell` within `mu + p` steps, independent of `L` | `forward_returns_early` (the hypothesis `Delta > 0` is not needed) | proved |
| — case 4, `rho = infinity`, `Delta > 0`, `M- ≥ 0`: the robot reaches the tip at `T (L-1)` in state `tau (q_{T(L-1)-1})` | `forward_reaches_tip` | proved |
| — "hence only on `L mod Lambda_K` (`Delta` divides `Lambda_K`)": the outcome of the forward phase is the same for `L` and `L'` | `forward_common`, **`forward_pumping`** | proved |
| §4.1 "Tip phase", "Excursion function" | — | not formalised |
| §4.1 "The runs" (gluing with the core tree), §4.2 "Theorem A" | — | not formalised |

## What is not proved here

* The **tip phase** of the report (the robot at the tip, its return towards `ell`, the
  iteration of the tip-return map `g`) and hence the full **excursion function** (§4.1
  "Excursion function"): `forward_pumping` is about the outcome of the excursion *up to its
  first visit of the tip*.  When that outcome is "reach the tip in state `s`", what happens
  next is not analysed here.
* The **gluing** with the core tree (§4.1 "The runs") and the report's **Theorem A**, which
  also needs the unfolding lemma (Lemma 3 of `proof/trees-known-n.md`).
* The corridor run `corrRun` is the report's corridor dynamics, written directly; it is not
  derived here from a run of the robot on the whole tree `C_L` (that would be part of the
  gluing).
-/

namespace MobilityMatters.Theorems.TreesEveryN

open MobilityMatters.Theorems.ExplorationKnownN

variable {S : Type} {A : MooreAgent S} {q : S} {h : ℤ}

/-- The free walk from the state `q` **reaches** the level `h` at some time. -/
def Reaches (A : MooreAgent S) (q : S) (h : ℤ) : Prop := ∃ t : ℕ, dSeq A q t = h

/-- The **first hitting time** `T h` of the level `h` by the free walk from `q` (the
report's `T(h)` in (F2)), defined when the walk reaches `h`. -/
def hitTime (A : MooreAgent S) (q : S) (h : ℤ) (hr : Reaches A q h) : ℕ := Nat.find hr

/-- At its first hitting time the walk is at the level `h`. -/
theorem dSeq_hitTime (hr : Reaches A q h) : dSeq A q (hitTime A q h hr) = h :=
  Nat.find_spec hr

/-- The first hitting time is at most every hitting time. -/
theorem hitTime_le (hr : Reaches A q h) {t : ℕ} (ht : dSeq A q t = h) :
    hitTime A q h hr ≤ t :=
  Nat.find_min' hr ht

/-- Before its first hitting time the walk is never at the level `h`. -/
theorem dSeq_ne_of_lt_hitTime (hr : Reaches A q h) {t : ℕ} (ht : t < hitTime A q h hr) :
    dSeq A q t ≠ h :=
  Nat.find_min hr ht

/-- The first hitting time of a nonzero level is positive (the walk starts at level `0`). -/
theorem hitTime_pos (hr : Reaches A q h) (h0 : h ≠ 0) : 0 < hitTime A q h hr := by
  rcases Nat.eq_zero_or_pos (hitTime A q h hr) with h1 | h1
  · have h2 := dSeq_hitTime hr
    rw [h1, dSeq_zero] at h2
    exact absurd h2.symm h0
  · exact h1

/-! ## First hits of an integer sequence

The arithmetic behind (F2), for an arbitrary sequence of levels `d`: it is applied to the
level sequence `dSeq` of the free walk (drift `Delta > 0`) and to its negation (drift
`Delta < 0`). -/

/-- `T` is the **first time** the sequence `d` is at the level `h`. -/
structure IsFirstHit (d : ℕ → ℤ) (h : ℤ) (T : ℕ) : Prop where
  /-- at the time `T` the sequence is at the level `h` -/
  hit : d T = h
  /-- before `T` it is never at the level `h` -/
  before : ∀ t < T, d t ≠ h

section FirstHits

variable {d : ℕ → ℤ} {μ p : ℕ} {Δ : ℤ}

/-- The first hitting time is unique. -/
theorem IsFirstHit.unique {h : ℤ} {T T' : ℕ} (hT : IsFirstHit d h T)
    (hT' : IsFirstHit d h T') : T = T' := by
  rcases lt_trichotomy T T' with hlt | heq | hgt
  · exact absurd hT.1 (hT'.2 T hlt)
  · exact heq
  · exact absurd hT'.1 (hT.2 T' hgt)

/-- **Discrete intermediate values, upwards.**  A sequence that goes up by at most one at
each step, starts at or below `h` and is at or above `h` at the time `n`, is at `h` at some
time `≤ n`. -/
theorem exists_eq_of_le_up (hup : ∀ t, d (t + 1) ≤ d t + 1) {h : ℤ} (h0 : d 0 ≤ h) :
    ∀ n, h ≤ d n → ∃ t ≤ n, d t = h := by
  intro n
  induction n with
  | zero => intro hn; exact ⟨0, le_refl 0, le_antisymm h0 hn⟩
  | succ n ih =>
    intro hn
    by_cases hc : h ≤ d n
    · obtain ⟨t, ht, hdt⟩ := ih hc
      exact ⟨t, by omega, hdt⟩
    · have := hup n
      exact ⟨n + 1, le_refl _, by omega⟩

/-- **Discrete intermediate values, downwards.** -/
theorem exists_eq_of_le_down (hdown : ∀ t, d t - 1 ≤ d (t + 1)) {h : ℤ} (h0 : h ≤ d 0) :
    ∀ n, d n ≤ h → ∃ t ≤ n, d t = h := by
  intro n
  induction n with
  | zero => intro hn; exact ⟨0, le_refl 0, le_antisymm hn h0⟩
  | succ n ih =>
    intro hn
    by_cases hc : d n ≤ h
    · obtain ⟨t, ht, hdt⟩ := ih hc
      exact ⟨t, by omega, hdt⟩
    · have := hdown n
      exact ⟨n + 1, le_refl _, by omega⟩

/-- A level that is reached has a first hitting time, at most every hitting time. -/
theorem exists_firstHit {h : ℤ} {n : ℕ} (hn : d n = h) : ∃ T ≤ n, IsFirstHit d h T := by
  classical
  have hex : ∃ t, d t = h := ⟨n, hn⟩
  exact ⟨Nat.find hex, Nat.find_min' hex hn, Nat.find_spec hex, fun t ht => Nat.find_min hex ht⟩

/-- A sequence that goes up by at most one at each step, starts below `h` and is never at
`h` up to the time `n`, stays below `h` up to the time `n`. -/
theorem lt_of_forall_ne_up (hup : ∀ t, d (t + 1) ≤ d t + 1) {h : ℤ} (h0 : d 0 < h) :
    ∀ n, (∀ u ≤ n, d u ≠ h) → d n < h := by
  intro n
  induction n with
  | zero => intro _; exact h0
  | succ n ih =>
    intro hne
    have h1 := ih (fun u hu => hne u (by omega))
    have h2 := hne (n + 1) le_rfl
    have h3 := hup n
    omega

/-- The mirror image of `lt_of_forall_ne_up`. -/
theorem gt_of_forall_ne_down (hdown : ∀ t, d t - 1 ≤ d (t + 1)) {h : ℤ} (h0 : h < d 0) :
    ∀ n, (∀ u ≤ n, d u ≠ h) → h < d n := by
  intro n
  induction n with
  | zero => intro _; exact h0
  | succ n ih =>
    intro hne
    have h1 := ih (fun u hu => hne u (by omega))
    have h2 := hne (n + 1) le_rfl
    have h3 := hdown n
    omega

/-- After `j` periods the level has grown by `j` drifts. -/
theorem seq_add_mul (hper : ∀ t, μ ≤ t → d (t + p) = d t + Δ) {t : ℕ} (ht : μ ≤ t) :
    ∀ j : ℕ, d (t + j * p) = d t + j * Δ := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : t + (j + 1) * p = (t + j * p) + p := by ring
    rw [h1, hper _ (by omega), ih]
    push_cast
    ring

/-- If every level up to the time `mu + p` is below `h`, the first hit of `h` is after
`mu + p`. -/
theorem firstHit_gt {h : ℤ} (hh : ∀ t ≤ μ + p, d t < h) {T : ℕ} (hT : IsFirstHit d h T) :
    μ + p < T := by
  by_contra hc
  push Not at hc
  have := hh T hc
  rw [hT.1] at this
  exact lt_irrefl _ this

/-- **(F2), existence.**  With a positive drift, a level above the first period is
reached. -/
theorem firstHit_exists (hup : ∀ t, d (t + 1) ≤ d t + 1)
    (hper : ∀ t, μ ≤ t → d (t + p) = d t + Δ) (hΔ : 0 < Δ) {h : ℤ}
    (hh : ∀ t ≤ μ + p, d t < h) : ∃ T, IsFirstHit d h T := by
  have h1 := seq_add_mul hper (le_refl μ) (h - d μ).natAbs
  have h2 : h - d μ ≤ ((h - d μ).natAbs : ℤ) := by omega
  have h3 : ((h - d μ).natAbs : ℤ) ≤ ((h - d μ).natAbs : ℤ) * Δ :=
    le_mul_of_one_le_right (by positivity) (by omega)
  obtain ⟨t, -, ht⟩ := exists_eq_of_le_up hup (le_of_lt (hh 0 (Nat.zero_le _)))
    (μ + (h - d μ).natAbs * p) (by linarith)
  obtain ⟨T, -, hT⟩ := exists_firstHit ht
  exact ⟨T, hT⟩

/-- **(F2), the shift.**  With a positive drift `Δ` and a level `h` above the first period,
the first hit of `h + Δ` is one period after the first hit of `h` (the report's proof:
`d_{T(h)+p} = h + Delta`; conversely `d_{t'} = h + Delta` forces `t' > mu + p` and
`d_{t'-p} = h`). -/
theorem IsFirstHit.shift (hper : ∀ t, μ ≤ t → d (t + p) = d t + Δ) (hΔ : 0 < Δ) {h : ℤ}
    (hh : ∀ t ≤ μ + p, d t < h) {T : ℕ} (hT : IsFirstHit d h T) :
    IsFirstHit d (h + Δ) (T + p) := by
  have hTμ : μ + p < T := firstHit_gt hh hT
  refine ⟨?_, ?_⟩
  · rw [hper T (by omega), hT.1]
  · intro t ht hdt
    have h1 : μ + p < t := by
      by_contra hc
      push Not at hc
      have := hh t hc
      linarith
    have h2 : d (t - p + p) = d (t - p) + Δ := hper (t - p) (by omega)
    rw [show t - p + p = t by omega, hdt] at h2
    exact hT.2 (t - p) (by omega) (by linarith)

/-- **(F2), the shift by `k` periods.** -/
theorem IsFirstHit.shift_mul (hper : ∀ t, μ ≤ t → d (t + p) = d t + Δ) (hΔ : 0 < Δ) {h : ℤ}
    (hh : ∀ t ≤ μ + p, d t < h) {T : ℕ} (hT : IsFirstHit d h T) :
    ∀ k : ℕ, IsFirstHit d (h + k * Δ) (T + k * p) := by
  intro k
  induction k with
  | zero => simpa using hT
  | succ k ih =>
    have hh' : ∀ t ≤ μ + p, d t < h + k * Δ := by
      intro t ht
      have h1 := hh t ht
      have h2 : (0 : ℤ) ≤ k * Δ := mul_nonneg (by positivity) hΔ.le
      linarith
    have h3 := IsFirstHit.shift hper hΔ hh' ih
    have e1 : h + ((k + 1 : ℕ) : ℤ) * Δ = h + k * Δ + Δ := by push_cast; ring
    have e2 : T + (k + 1) * p = T + k * p + p := by ring
    rw [e1, e2]
    exact h3

/-- First hits of the negated sequence. -/
theorem isFirstHit_neg {h : ℤ} {T : ℕ} :
    IsFirstHit (fun t => -d t) (-h) T ↔ IsFirstHit d h T := by
  constructor
  · intro hT
    have h1 : -d T = -h := hT.1
    refine ⟨by linarith, fun t ht e => hT.2 t ht ?_⟩
    show -d t = -h
    rw [e]
  · intro hT
    refine ⟨?_, fun t ht e => hT.2 t ht ?_⟩
    · show -d T = -h
      rw [hT.1]
    · have h1 : -d t = -h := e
      linarith

end FirstHits

/-! ## More on the free walk -/

/-- The level goes up by at most one at each step. -/
theorem dSeq_up (A : MooreAgent S) (q : S) (t : ℕ) : dSeq A q (t + 1) ≤ dSeq A q t + 1 := by
  rcases dSeq_step A q t with h1 | h1 <;> omega

/-- The level goes down by at most one at each step. -/
theorem dSeq_down (A : MooreAgent S) (q : S) (t : ℕ) : dSeq A q t - 1 ≤ dSeq A q (t + 1) := by
  rcases dSeq_step A q t with h1 | h1 <;> omega

/-- The level grows by at most `k` in `k` steps. -/
theorem dSeq_add_le (A : MooreAgent S) (q : S) (t : ℕ) :
    ∀ k : ℕ, dSeq A q (t + k) ≤ dSeq A q t + k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := dSeq_up A q (t + k)
    rw [show t + (k + 1) = t + k + 1 by omega]
    push_cast
    linarith

/-- The drift is at most the period. -/
theorem drift_le (A : MooreAgent S) (q : S) (μ p : ℕ) : drift A q μ p ≤ p := by
  have := dSeq_add_le A q μ p
  unfold drift
  linarith

/-- The state sequence is periodic: `k` periods. -/
theorem qSeq_periodic_mul {μ p : ℕ} (hper : qSeq A q (μ + p) = qSeq A q μ) {t : ℕ}
    (ht : μ ≤ t) : ∀ k : ℕ, qSeq A q (t + k * p) = qSeq A q t := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show t + (k + 1) * p = (t + k * p) + p by ring, qSeq_periodic hper _ (by omega), ih]

/-- Every state of the orbit is one of its first `mu + p` states. -/
theorem qSeq_reduce {μ p : ℕ} (hp : 0 < p) (hper : qSeq A q (μ + p) = qSeq A q μ) :
    ∀ t, ∃ t' < μ + p, qSeq A q t = qSeq A q t' := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : t < μ + p
    · exact ⟨t, ht, rfl⟩
    · obtain ⟨t', ht', heq⟩ := ih (t - p) (by omega)
      refine ⟨t', ht', ?_⟩
      have h1 := qSeq_periodic hper (t - p) (by omega)
      rw [show t - p + p = t by omega] at h1
      rw [h1, heq]

/-- `hitTime` is the first hitting time. -/
theorem isFirstHit_hitTime (hr : Reaches A q h) : IsFirstHit (dSeq A q) h (hitTime A q h hr) :=
  ⟨dSeq_hitTime hr, fun _ ht => dSeq_ne_of_lt_hitTime hr ht⟩

/-- `hitTime` is every first hitting time. -/
theorem hitTime_eq {T : ℕ} (hr : Reaches A q h) (hT : IsFirstHit (dSeq A q) h T) :
    hitTime A q h hr = T :=
  (isFirstHit_hitTime hr).unique hT

/-- A level with a first hitting time is reached. -/
theorem IsFirstHit.reaches {T : ℕ} (hT : IsFirstHit (dSeq A q) h T) : Reaches A q h :=
  ⟨T, hT.1⟩

/-- The range `0, …, n` of times is not empty. -/
theorem levelRange_nonempty (n : ℕ) : (Finset.range (n + 1)).Nonempty :=
  ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩

/-- The highest level of the free walk up to the time `n`: the report's `M+` for
`n = mu + p`. -/
def levelMax (A : MooreAgent S) (q : S) (n : ℕ) : ℤ :=
  (Finset.range (n + 1)).sup' (levelRange_nonempty n) (dSeq A q)

/-- The lowest level of the free walk up to the time `n`: the report's `M-` for
`n = mu + p`. -/
def levelMin (A : MooreAgent S) (q : S) (n : ℕ) : ℤ :=
  (Finset.range (n + 1)).inf' (levelRange_nonempty n) (dSeq A q)

/-- Every level up to the time `n` is at most `levelMax`. -/
theorem dSeq_le_levelMax {t n : ℕ} (ht : t ≤ n) : dSeq A q t ≤ levelMax A q n := by
  unfold levelMax
  exact Finset.le_sup' (dSeq A q) (Finset.mem_range.mpr (by omega))

/-- Every level up to the time `n` is at least `levelMin`. -/
theorem levelMin_le_dSeq {t n : ℕ} (ht : t ≤ n) : levelMin A q n ≤ dSeq A q t := by
  unfold levelMin
  exact Finset.inf'_le (dSeq A q) (Finset.mem_range.mpr (by omega))

/-- `M+ ≤ mu + p`: the highest level up to the time `n` is at most `n`. -/
theorem levelMax_le (A : MooreAgent S) (q : S) (n : ℕ) : levelMax A q n ≤ n := by
  unfold levelMax
  refine Finset.sup'_le _ _ (fun t ht => ?_)
  have h1 := Finset.mem_range.mp ht
  have h2 := (dSeq_bounds A q t).2
  omega

/-- `levelMin` is attained. -/
theorem exists_le_of_levelMin_le {n : ℕ} {a : ℤ} (hle : levelMin A q n ≤ a) :
    ∃ t ≤ n, dSeq A q t ≤ a := by
  obtain ⟨t, ht, heq⟩ := Finset.exists_mem_eq_inf' (levelRange_nonempty n) (dSeq A q)
  refine ⟨t, by have := Finset.mem_range.mp ht; omega, ?_⟩
  rw [← heq]
  exact hle

/-- **(F1) with `M- ≥ 0`.**  If the drift is non-negative and the levels up to `mu + p` are
non-negative, every level is non-negative: the walk never returns to `ell`. -/
theorem nonneg_of_levelMin {μ p : ℕ} (hp : 0 < p) (hper : qSeq A q (μ + p) = qSeq A q μ)
    (hΔ : 0 ≤ drift A q μ p) (hM : 0 ≤ levelMin A q (μ + p)) : ∀ t, 0 ≤ dSeq A q t := by
  intro t
  by_cases ht : μ ≤ t
  · obtain ⟨r, hr, hle⟩ := level_bounded_below hp hper hΔ t ht
    exact le_trans (le_trans hM (levelMin_le_dSeq (by omega))) hle
  · exact le_trans hM (levelMin_le_dSeq (by omega))

/-! ## (F2) for the free walk, positive drift -/

section F2

variable {μ p : ℕ}

/-- **(F2), existence.**  If `Delta > 0` and `h > M+`, the free walk reaches `h`. -/
theorem f2_reaches (hper : qSeq A q (μ + p) = qSeq A q μ) (hΔ : 0 < drift A q μ p)
    (hh : levelMax A q (μ + p) < h) : Reaches A q h := by
  obtain ⟨T, hT⟩ := firstHit_exists (d := dSeq A q) (dSeq_up A q) (dSeq_periodic hper) hΔ
    (fun _ ht => lt_of_le_of_lt (dSeq_le_levelMax ht) hh)
  exact hT.reaches

/-- **(F2), `T h > mu + p`** for `h > M+`. -/
theorem f2_hitTime_gt (hh : levelMax A q (μ + p) < h) (hr : Reaches A q h) :
    μ + p < hitTime A q h hr :=
  firstHit_gt (d := dSeq A q) (fun _ ht => lt_of_le_of_lt (dSeq_le_levelMax ht) hh)
    (isFirstHit_hitTime hr)

/-- **(F2), `T (h + Delta) = T h + p`** for `Delta > 0` and `h > M+`. -/
theorem f2_hitTime_add (hper : qSeq A q (μ + p) = qSeq A q μ) (hΔ : 0 < drift A q μ p)
    (hh : levelMax A q (μ + p) < h) (hr : Reaches A q h)
    (hr' : Reaches A q (h + drift A q μ p)) :
    hitTime A q (h + drift A q μ p) hr' = hitTime A q h hr + p :=
  hitTime_eq hr' (IsFirstHit.shift (d := dSeq A q) (dSeq_periodic hper) hΔ
    (fun _ ht => lt_of_le_of_lt (dSeq_le_levelMax ht) hh) (isFirstHit_hitTime hr))

/-- **(F2), `q_{T(h+Delta)-1} = q_{T(h)-1}`** for `Delta > 0` and `h > M+`. -/
theorem f2_state (hper : qSeq A q (μ + p) = qSeq A q μ) (hΔ : 0 < drift A q μ p)
    (hh : levelMax A q (μ + p) < h) (hr : Reaches A q h)
    (hr' : Reaches A q (h + drift A q μ p)) :
    qSeq A q (hitTime A q (h + drift A q μ p) hr' - 1) = qSeq A q (hitTime A q h hr - 1) := by
  rw [f2_hitTime_add hper hΔ hh hr hr']
  have h1 := f2_hitTime_gt hh hr
  rw [show hitTime A q h hr + p - 1 = hitTime A q h hr - 1 + p by omega]
  exact qSeq_periodic hper _ (by omega)

/-- **(F2) iterated**: `T (h + k Delta) = T h + k p`. -/
theorem f2_hitTime_add_mul (hper : qSeq A q (μ + p) = qSeq A q μ) (hΔ : 0 < drift A q μ p)
    (hh : levelMax A q (μ + p) < h) (k : ℕ) (hr : Reaches A q h)
    (hr' : Reaches A q (h + k * drift A q μ p)) :
    hitTime A q (h + k * drift A q μ p) hr' = hitTime A q h hr + k * p :=
  hitTime_eq hr' (IsFirstHit.shift_mul (d := dSeq A q) (dSeq_periodic hper) hΔ
    (fun _ ht => lt_of_le_of_lt (dSeq_le_levelMax ht) hh) (isFirstHit_hitTime hr) k)

/-- The state before a first hit is unchanged when the hit is moved by `k` periods. -/
theorem qSeq_before_shift (hper : qSeq A q (μ + p) = qSeq A q μ) {T : ℕ} (hT : μ + p < T)
    (k : ℕ) : qSeq A q (T + k * p - 1) = qSeq A q (T - 1) := by
  rw [show T + k * p - 1 = T - 1 + k * p by omega]
  exact qSeq_periodic_mul hper (by omega) k

/-- **(F2) iterated**: `q_{T(h + k Delta)-1} = q_{T(h)-1}`. -/
theorem f2_state_add (hper : qSeq A q (μ + p) = qSeq A q μ) (hΔ : 0 < drift A q μ p)
    (hh : levelMax A q (μ + p) < h) (k : ℕ) (hr : Reaches A q h)
    (hr' : Reaches A q (h + k * drift A q μ p)) :
    qSeq A q (hitTime A q (h + k * drift A q μ p) hr' - 1) =
      qSeq A q (hitTime A q h hr - 1) := by
  rw [f2_hitTime_add_mul hper hΔ hh k hr hr']
  exact qSeq_before_shift hper (f2_hitTime_gt hh hr) k

/-- **(F2), the consequence**: for `Delta > 0`, the state before the first hit of a level
`h > M+` depends only on `h mod Delta`. -/
theorem f2_state_mod (hper : qSeq A q (μ + p) = qSeq A q μ) (hΔ : 0 < drift A q μ p)
    {h h' : ℤ} (hh : levelMax A q (μ + p) < h) (hh' : levelMax A q (μ + p) < h')
    (hmod : h ≡ h' [ZMOD drift A q μ p]) (hr : Reaches A q h) (hr' : Reaches A q h') :
    qSeq A q (hitTime A q h' hr' - 1) = qSeq A q (hitTime A q h hr - 1) := by
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hmod
  rcases le_or_gt 0 m with h0 | h0
  · have e : h' = h + (m.natAbs : ℕ) * drift A q μ p := by
      have h1 : ((m.natAbs : ℕ) : ℤ) = m := Int.natAbs_of_nonneg h0
      rw [h1]
      linear_combination hm
    subst e
    exact f2_state_add hper hΔ hh _ hr hr'
  · have e : h = h' + ((-m).natAbs : ℕ) * drift A q μ p := by
      have h1 : (((-m).natAbs : ℕ) : ℤ) = -m := Int.natAbs_of_nonneg (by omega)
      rw [h1]
      linear_combination -hm
    subst e
    exact (f2_state_add hper hΔ hh' _ hr' hr).symm

/-! ## (F2) for the free walk, negative drift -/

/-- The negated level goes up by at most one at each step. -/
theorem negDSeq_up (A : MooreAgent S) (q : S) (t : ℕ) :
    -dSeq A q (t + 1) ≤ -dSeq A q t + 1 := by
  have := dSeq_down A q t
  linarith

/-- The negated level grows by the negated drift over one period. -/
theorem negDSeq_periodic (hper : qSeq A q (μ + p) = qSeq A q μ) :
    ∀ t, μ ≤ t → -dSeq A q (t + p) = -dSeq A q t + -drift A q μ p := by
  intro t ht
  rw [dSeq_periodic hper t ht]
  ring

/-- Below `M-` means above the negated levels. -/
theorem negLevel_lt {n : ℕ} (hh : h < levelMin A q n) : ∀ t ≤ n, -dSeq A q t < -h := by
  intro t ht
  have := levelMin_le_dSeq (A := A) (q := q) ht
  linarith

/-- **(F2), `Delta < 0`, existence**: a level `h < M-` is reached. -/
theorem f2_neg_reaches (hper : qSeq A q (μ + p) = qSeq A q μ) (hΔ : drift A q μ p < 0)
    (hh : h < levelMin A q (μ + p)) : Reaches A q h := by
  obtain ⟨T, hT⟩ := firstHit_exists (d := fun t => -dSeq A q t) (Δ := -drift A q μ p)
    (negDSeq_up A q) (negDSeq_periodic hper) (by linarith) (negLevel_lt hh)
  exact (isFirstHit_neg.mp hT).reaches

/-- **(F2), `Delta < 0`: `T h > mu + p`** for `h < M-`. -/
theorem f2_neg_hitTime_gt (hh : h < levelMin A q (μ + p)) (hr : Reaches A q h) :
    μ + p < hitTime A q h hr :=
  firstHit_gt (d := fun t => -dSeq A q t) (negLevel_lt hh)
    (isFirstHit_neg.mpr (isFirstHit_hitTime hr))

/-- **(F2), `Delta < 0`: `T (h + Delta) = T h + p`** for `h < M-`. -/
theorem f2_neg_hitTime_add (hper : qSeq A q (μ + p) = qSeq A q μ) (hΔ : drift A q μ p < 0)
    (hh : h < levelMin A q (μ + p)) (hr : Reaches A q h)
    (hr' : Reaches A q (h + drift A q μ p)) :
    hitTime A q (h + drift A q μ p) hr' = hitTime A q h hr + p := by
  have h1 := IsFirstHit.shift (d := fun t => -dSeq A q t) (Δ := -drift A q μ p)
    (negDSeq_periodic hper) (by linarith) (negLevel_lt hh)
    (isFirstHit_neg.mpr (isFirstHit_hitTime hr))
  rw [show -h + -drift A q μ p = -(h + drift A q μ p) by ring] at h1
  exact hitTime_eq hr' (isFirstHit_neg.mp h1)

/-- **(F2), `Delta < 0`: `q_{T(h+Delta)-1} = q_{T(h)-1}`** for `h < M-`. -/
theorem f2_neg_state (hper : qSeq A q (μ + p) = qSeq A q μ) (hΔ : drift A q μ p < 0)
    (hh : h < levelMin A q (μ + p)) (hr : Reaches A q h)
    (hr' : Reaches A q (h + drift A q μ p)) :
    qSeq A q (hitTime A q (h + drift A q μ p) hr' - 1) = qSeq A q (hitTime A q h hr - 1) := by
  rw [f2_neg_hitTime_add hper hΔ hh hr hr']
  have h1 := f2_neg_hitTime_gt hh hr
  rw [show hitTime A q h hr + p - 1 = hitTime A q h hr - 1 + p by omega]
  exact qSeq_periodic hper _ (by omega)

/-- **(F2), `Delta < 0`, iterated**: `T (h + k Delta) = T h + k p`. -/
theorem f2_neg_hitTime_add_mul (hper : qSeq A q (μ + p) = qSeq A q μ)
    (hΔ : drift A q μ p < 0) (hh : h < levelMin A q (μ + p)) (k : ℕ) (hr : Reaches A q h)
    (hr' : Reaches A q (h + k * drift A q μ p)) :
    hitTime A q (h + k * drift A q μ p) hr' = hitTime A q h hr + k * p := by
  have h1 := IsFirstHit.shift_mul (d := fun t => -dSeq A q t) (Δ := -drift A q μ p)
    (negDSeq_periodic hper) (by linarith) (negLevel_lt hh)
    (isFirstHit_neg.mpr (isFirstHit_hitTime hr)) k
  rw [show -h + (k : ℤ) * -drift A q μ p = -(h + k * drift A q μ p) by ring] at h1
  exact hitTime_eq hr' (isFirstHit_neg.mp h1)

/-- **(F2), `Delta < 0`, iterated**: `q_{T(h + k Delta)-1} = q_{T(h)-1}`. -/
theorem f2_neg_state_add (hper : qSeq A q (μ + p) = qSeq A q μ) (hΔ : drift A q μ p < 0)
    (hh : h < levelMin A q (μ + p)) (k : ℕ) (hr : Reaches A q h)
    (hr' : Reaches A q (h + k * drift A q μ p)) :
    qSeq A q (hitTime A q (h + k * drift A q μ p) hr' - 1) =
      qSeq A q (hitTime A q h hr - 1) := by
  rw [f2_neg_hitTime_add_mul hper hΔ hh k hr hr']
  exact qSeq_before_shift hper (f2_neg_hitTime_gt hh hr) k

/-- **(F2), `Delta < 0`, the consequence**: the state before the first hit of a level
`h < M-` depends only on `h mod Delta`. -/
theorem f2_neg_state_mod (hper : qSeq A q (μ + p) = qSeq A q μ) (hΔ : drift A q μ p < 0)
    {h h' : ℤ} (hh : h < levelMin A q (μ + p)) (hh' : h' < levelMin A q (μ + p))
    (hmod : h ≡ h' [ZMOD drift A q μ p]) (hr : Reaches A q h) (hr' : Reaches A q h') :
    qSeq A q (hitTime A q h' hr' - 1) = qSeq A q (hitTime A q h hr - 1) := by
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hmod
  rcases le_or_gt 0 m with h0 | h0
  · have e : h' = h + (m.natAbs : ℕ) * drift A q μ p := by
      have h1 : ((m.natAbs : ℕ) : ℤ) = m := Int.natAbs_of_nonneg h0
      rw [h1]
      linear_combination hm
    subst e
    exact f2_neg_state_add hper hΔ hh _ hr hr'
  · have e : h = h' + ((-m).natAbs : ℕ) * drift A q μ p := by
      have h1 : (((-m).natAbs : ℕ) : ℤ) = -m := Int.natAbs_of_nonneg (by omega)
      rw [h1]
      linear_combination -hm
    subst e
    exact (f2_neg_state_add hper hΔ hh' _ hr' hr).symm

end F2

/-! ## The corridor dynamics -/

/-- The state of the robot on arriving at the tip of the corridor: it enters a node of
degree `1` by the port `0`, so `tau q = delta q 0 1` (§4.1 "Corridor dynamics"). -/
def tau (A : MooreAgent S) (q : S) : S := A.delta q 0 1

/-- **One step of the robot in the corridor** `c` of length `L = c.len`, from the position
`i` in the state `s` (§4.1 "Corridor dynamics").  The position `0` is `ell`, the position
`L` the tip.

* At `ell` (the excursion is over) or in a halting state the robot does not move; a
  position beyond the tip does not occur and is left unchanged.
* At an inner position `1 ≤ i < L` it leaves by the port `lambda s mod 2`: forward if
  `lambda s` is odd, entering `v_{i+1}` by its port `0` (state `delta s 0 2`, or
  `tau s = delta s 0 1` if `v_{i+1}` is the tip); backward otherwise.
* At the tip it leaves by its only port `0`, backward.
* Moving backward from `v_i` the robot enters `v_{i-1}` by its port `1` (state
  `delta s 1 2`), or, from `v_1`, enters `ell` by the port `pℓ` (state
  `delta s pℓ degℓ`). -/
def corrStep (A : MooreAgent S) (c : Corr) (i : ℕ) (s : S) : ℕ × S :=
  if i = 0 ∨ c.len < i ∨ A.halt s = true then (i, s)
  else if i < c.len ∧ A.lambda s % 2 = 1 then
    (i + 1, if i + 1 = c.len then tau A s else A.delta s 0 2)
  else
    (i - 1, if i = 1 then A.delta s c.pℓ c.degℓ else A.delta s 1 2)

/-- The **run** of the robot in the corridor from the configuration `x`
(position, state). -/
def corrRun (A : MooreAgent S) (c : Corr) (x : ℕ × S) : ℕ → ℕ × S
  | 0 => x
  | t + 1 => corrStep A c (corrRun A c x t).1 (corrRun A c x t).2

/-- One step of the corridor run. -/
theorem corrRun_succ (A : MooreAgent S) (c : Corr) (x : ℕ × S) (t : ℕ) :
    corrRun A c x (t + 1) = corrStep A c (corrRun A c x t).1 (corrRun A c x t).2 := rfl

/-- At `ell`, beyond the tip, or in a halting state, the robot does not move. -/
theorem corrStep_stop {c : Corr} {i : ℕ} {s : S}
    (hstop : i = 0 ∨ c.len < i ∨ A.halt s = true) : corrStep A c i s = (i, s) := by
  rw [corrStep, ite_eq_left hstop]

/-- A forward step from an inner position. -/
theorem corrStep_fwd {c : Corr} {i : ℕ} {s : S} (hi0 : 0 < i) (hi : i < c.len)
    (hnh : ¬ A.IsHalt s) (hodd : A.lambda s % 2 = 1) :
    corrStep A c i s = (i + 1, if i + 1 = c.len then tau A s else A.delta s 0 2) := by
  have h1 : ¬ (i = 0 ∨ c.len < i ∨ A.halt s = true) := by
    rintro (h2 | h2 | h2)
    · omega
    · omega
    · exact hnh h2
  rw [corrStep, ite_eq_right h1, ite_eq_left ⟨hi, hodd⟩]

/-- A backward step, from an inner position with an even exit port, or from the tip. -/
theorem corrStep_back {c : Corr} {i : ℕ} {s : S} (hi0 : 0 < i) (hi : i ≤ c.len)
    (hnh : ¬ A.IsHalt s) (hb : ¬ (i < c.len ∧ A.lambda s % 2 = 1)) :
    corrStep A c i s = (i - 1, if i = 1 then A.delta s c.pℓ c.degℓ else A.delta s 1 2) := by
  have h1 : ¬ (i = 0 ∨ c.len < i ∨ A.halt s = true) := by
    rintro (h2 | h2 | h2)
    · omega
    · omega
    · exact hnh h2
  rw [corrStep, ite_eq_right h1, ite_eq_right hb]

/-- Once the robot is in a halting state, the corridor run is constant. -/
theorem corrRun_halt_stays {c : Corr} {x : ℕ × S} {t i : ℕ} {s : S}
    (hrun : corrRun A c x t = (i, s)) (hs : A.IsHalt s) :
    ∀ u, t ≤ u → corrRun A c x u = (i, s) := by
  have key : ∀ k, corrRun A c x (t + k) = (i, s) := by
    intro k
    induction k with
    | zero => exact hrun
    | succ k ih =>
      rw [show t + (k + 1) = (t + k) + 1 by omega, corrRun_succ, ih]
      exact corrStep_stop (i := i) (s := s) (Or.inr (Or.inr hs))
  intro u hu
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hu
  exact key k

/-- **The corridor run follows the free walk** (§4.1: "The robot inside the corridor
follows the free walk until it arrives at position `0` or `L`, or halts").  Started at the
position `i` in the state `q`, as long as the positions `i + d_u` stay strictly between `0`
and `L` and the states `q_u` are not halting, the robot is at the position `i + d_t` in the
state `q_t` at the time `t`. -/
theorem corrRun_free {c : Corr} {i : ℕ} {q : S} : ∀ t : ℕ,
    (∀ u ≤ t, 1 ≤ (i : ℤ) + dSeq A q u ∧ (i : ℤ) + dSeq A q u + 1 ≤ c.len) →
    (∀ u < t, ¬ A.IsHalt (qSeq A q u)) →
    ((corrRun A c (i, q) t).1 : ℤ) = i + dSeq A q t ∧ (corrRun A c (i, q) t).2 = qSeq A q t := by
  intro t
  induction t with
  | zero =>
    intro _ _
    refine ⟨?_, rfl⟩
    show ((i : ℕ) : ℤ) = (i : ℤ) + dSeq A q 0
    rw [dSeq_zero, add_zero]
  | succ t ih =>
    intro hin hnh
    obtain ⟨h1, h2⟩ := ih (fun u hu => hin u (by omega)) (fun u hu => hnh u (by omega))
    have hb := hin t (by omega)
    have hb' := hin (t + 1) le_rfl
    have hs : ¬ A.IsHalt (qSeq A q t) := hnh t (by omega)
    obtain ⟨P, hP⟩ : ∃ P, (corrRun A c (i, q) t).1 = P := ⟨_, rfl⟩
    rw [hP] at h1
    rw [corrRun_succ, hP, h2]
    rcases eps_cases A (qSeq A q t) with ⟨hodd, he⟩ | ⟨hev, he⟩
    · have hd : dSeq A q (t + 1) = dSeq A q t + 1 := by rw [dSeq_succ, he]
      rw [corrStep_fwd (i := P) (s := qSeq A q t) (by omega) (by omega) hs hodd,
        ite_eq_right (show ¬ (P + 1 = c.len) by omega)]
      refine ⟨?_, ?_⟩
      · show ((P + 1 : ℕ) : ℤ) = (i : ℤ) + dSeq A q (t + 1)
        omega
      · show A.delta (qSeq A q t) 0 2 = qSeq A q (t + 1)
        rw [qSeq_succ, sigma, ite_eq_left hodd]
    · have hd : dSeq A q (t + 1) = dSeq A q t - 1 := by rw [dSeq_succ, he]; ring
      rw [corrStep_back (i := P) (s := qSeq A q t) (by omega) (by omega) hs (fun h3 => hev h3.2),
        ite_eq_right (show ¬ (P = 1) by omega)]
      refine ⟨?_, ?_⟩
      · show ((P - 1 : ℕ) : ℤ) = (i : ℤ) + dSeq A q (t + 1)
        omega
      · show A.delta (qSeq A q t) 1 2 = qSeq A q (t + 1)
        rw [qSeq_succ, sigma, ite_eq_right hev]

/-- The corridor run from `v_1` follows the free walk (`x_t = 1 + d_t`, report §4.1
"Forward phase"). -/
theorem fwd_free {c : Corr} {q : S} {t : ℕ}
    (hin : ∀ u ≤ t, 0 ≤ dSeq A q u ∧ dSeq A q u + 2 ≤ c.len)
    (hnh : ∀ u < t, ¬ A.IsHalt (qSeq A q u)) :
    ((corrRun A c (1, q) t).1 : ℤ) = 1 + dSeq A q t ∧ (corrRun A c (1, q) t).2 = qSeq A q t := by
  obtain ⟨h1, h2⟩ := corrRun_free (A := A) (c := c) (i := 1) (q := q) t
    (fun u hu => by have := hin u hu; constructor <;> omega) hnh
  exact ⟨by omega, h2⟩

/-! ## The forward phase -/

/-- The **outcome** of the forward phase of an excursion into the corridor, up to its first
visit of the tip (§4.1 "Forward phase"): the robot returns to `ell` in the state `s`, halts
at the position `i` (counted from `ell`) in the state `s`, runs forever inside the corridor,
or reaches the tip in the state `s`. -/
inductive FwdOutcome (S : Type) where
  /-- the robot returns to `ell`, arriving in the state `s` -/
  | ell (s : S)
  /-- the robot halts at the position `i`, in the state `s` -/
  | halt (i : ℕ) (s : S)
  /-- the robot walks forever strictly between `ell` and the tip -/
  | forever
  /-- the robot reaches the tip, arriving in the state `s` -/
  | tip (s : S)

/-- The robot, arriving at `v_1` in the state `q`, has the outcome `o` in the corridor `c`
(up to its first visit of the tip). -/
inductive FwdResult (A : MooreAgent S) (c : Corr) (q : S) : FwdOutcome S → Prop where
  /-- at the time `t` the robot arrives at `ell` in the state `s`, and before that it was
  strictly inside the corridor -/
  | ell (s : S) (t : ℕ) (hrun : corrRun A c (1, q) t = (0, s))
      (hin : ∀ u < t, 0 < (corrRun A c (1, q) u).1 ∧ (corrRun A c (1, q) u).1 < c.len) :
      FwdResult A c q (.ell s)
  /-- at the time `t` the robot is at the position `i` in the halting state `s`, and up to
  then it was strictly inside the corridor -/
  | halt (i : ℕ) (s : S) (t : ℕ) (hrun : corrRun A c (1, q) t = (i, s)) (hs : A.IsHalt s)
      (hin : ∀ u ≤ t, 0 < (corrRun A c (1, q) u).1 ∧ (corrRun A c (1, q) u).1 < c.len) :
      FwdResult A c q (.halt i s)
  /-- the robot stays strictly inside the corridor for ever, never in a halting state -/
  | forever (hin : ∀ t, (0 < (corrRun A c (1, q) t).1 ∧ (corrRun A c (1, q) t).1 < c.len) ∧
      ¬ A.IsHalt (corrRun A c (1, q) t).2) : FwdResult A c q .forever
  /-- at the time `t` the robot arrives at the tip in the state `s`, and before that it was
  strictly inside the corridor -/
  | tip (s : S) (t : ℕ) (hrun : corrRun A c (1, q) t = (c.len, s))
      (hin : ∀ u < t, 0 < (corrRun A c (1, q) u).1 ∧ (corrRun A c (1, q) u).1 < c.len) :
      FwdResult A c q (.tip s)

/-- After a halt strictly inside the corridor, the robot is strictly inside for ever. -/
theorem corrRun_halt_inner {c : Corr} {x : ℕ × S} {t i : ℕ} {s : S}
    (hrun : corrRun A c x t = (i, s)) (hs : A.IsHalt s)
    (hin : ∀ u ≤ t, 0 < (corrRun A c x u).1 ∧ (corrRun A c x u).1 < c.len) :
    ∀ u, 0 < (corrRun A c x u).1 ∧ (corrRun A c x u).1 < c.len := by
  intro u
  rcases le_or_gt u t with hu | hu
  · exact hin u hu
  · rw [corrRun_halt_stays hrun hs u hu.le, ← hrun]
    exact hin t le_rfl

/-- **The outcome of the forward phase is unique.** -/
theorem FwdResult.unique {c : Corr} {o o' : FwdOutcome S} (hc : 0 < c.len)
    (h1 : FwdResult A c q o) (h2 : FwdResult A c q o') : o = o' := by
  have hex : ∀ {t1 t2 : ℕ},
      ¬ (0 < (corrRun A c (1, q) t1).1 ∧ (corrRun A c (1, q) t1).1 < c.len) →
      (∀ u < t1, 0 < (corrRun A c (1, q) u).1 ∧ (corrRun A c (1, q) u).1 < c.len) →
      ¬ (0 < (corrRun A c (1, q) t2).1 ∧ (corrRun A c (1, q) t2).1 < c.len) →
      (∀ u < t2, 0 < (corrRun A c (1, q) u).1 ∧ (corrRun A c (1, q) u).1 < c.len) →
      t1 = t2 := by
    intro t1 t2 e1 i1 e2 i2
    rcases lt_trichotomy t1 t2 with hlt | heq | hgt
    · exact absurd (i2 t1 hlt) e1
    · exact heq
    · exact absurd (i1 t2 hgt) e2
  cases h1 with
  | ell s1 t1 r1 i1 =>
    cases h2 with
    | ell s2 t2 r2 i2 =>
      have e := hex (by rw [r1]; simp) i1 (by rw [r2]; simp) i2
      subst e
      rw [r1] at r2
      rw [(Prod.mk.inj r2).2]
    | halt i2 s2 t2 r2 hs2 in2 =>
      exact absurd (corrRun_halt_inner r2 hs2 in2 t1) (by rw [r1]; simp)
    | forever f2 => exact absurd (f2 t1).1 (by rw [r1]; simp)
    | tip s2 t2 r2 i2 =>
      have e := hex (by rw [r1]; simp) i1 (by rw [r2]; simp) i2
      subst e
      rw [r1] at r2
      exact absurd (Prod.mk.inj r2).1 (by omega)
  | halt i1 s1 t1 r1 hs1 in1 =>
    cases h2 with
    | ell s2 t2 r2 i2 =>
      exact absurd (corrRun_halt_inner r1 hs1 in1 t2) (by rw [r2]; simp)
    | halt i2 s2 t2 r2 hs2 in2 =>
      have e1 := corrRun_halt_stays r1 hs1 (max t1 t2) (le_max_left _ _)
      have e2 := corrRun_halt_stays r2 hs2 (max t1 t2) (le_max_right _ _)
      rw [e1] at e2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
      rfl
    | forever f2 =>
      exact absurd (show A.IsHalt (corrRun A c (1, q) t1).2 by rw [r1]; exact hs1) (f2 t1).2
    | tip s2 t2 r2 i2 =>
      exact absurd (corrRun_halt_inner r1 hs1 in1 t2) (by rw [r2]; simp)
  | forever f1 =>
    cases h2 with
    | ell s2 t2 r2 i2 => exact absurd (f1 t2).1 (by rw [r2]; simp)
    | halt i2 s2 t2 r2 hs2 in2 =>
      exact absurd (show A.IsHalt (corrRun A c (1, q) t2).2 by rw [r2]; exact hs2) (f1 t2).2
    | forever f2 => rfl
    | tip s2 t2 r2 i2 => exact absurd (f1 t2).1 (by rw [r2]; simp)
  | tip s1 t1 r1 i1 =>
    cases h2 with
    | ell s2 t2 r2 i2 =>
      have e := hex (by rw [r1]; simp) i1 (by rw [r2]; simp) i2
      subst e
      rw [r1] at r2
      exact absurd (Prod.mk.inj r2).1 (by omega)
    | halt i2 s2 t2 r2 hs2 in2 =>
      exact absurd (corrRun_halt_inner r2 hs2 in2 t1) (by rw [r1]; simp)
    | forever f2 => exact absurd (f2 t1).1 (by rw [r1]; simp)
    | tip s2 t2 r2 i2 =>
      have e := hex (by rw [r1]; simp) i1 (by rw [r2]; simp) i2
      subst e
      rw [r1] at r2
      rw [(Prod.mk.inj r2).2]

/-- **Exit to `ell`.**  If the free walk first hits the level `-1` at the time `σ`, without a
halting state and without coming near the tip before, the robot returns to `ell` at the
time `σ`, arriving in the state `delta (q_{σ-1}) pℓ degℓ`. -/
theorem fwd_ell {c : Corr} {q : S} {σ : ℕ} (hσ : IsFirstHit (dSeq A q) (-1) σ)
    (hnh : ∀ u < σ, ¬ A.IsHalt (qSeq A q u))
    (hlen : ∀ u < σ, dSeq A q u + 2 ≤ c.len) :
    FwdResult A c q (.ell (A.delta (qSeq A q (σ - 1)) c.pℓ c.degℓ)) := by
  have hσ0 : 0 < σ := by
    rcases Nat.eq_zero_or_pos σ with h0 | h0
    · have e := hσ.1
      rw [h0, dSeq_zero] at e
      omega
    · exact h0
  have hnn : ∀ u < σ, 0 ≤ dSeq A q u := by
    intro u hu
    have := gt_of_forall_ne_down (d := dSeq A q) (dSeq_down A q) (h := -1)
      (by rw [dSeq_zero]; norm_num) u (fun v hv => hσ.2 v (by omega))
    omega
  have hfree : ∀ u < σ, ((corrRun A c (1, q) u).1 : ℤ) = 1 + dSeq A q u ∧
      (corrRun A c (1, q) u).2 = qSeq A q u := fun u hu =>
    fwd_free (fun v hv => ⟨hnn v (by omega), hlen v (by omega)⟩) (fun v hv => hnh v (by omega))
  have hlen1 : 1 ≤ c.len := by
    have := hlen 0 hσ0
    rw [dSeq_zero] at this
    omega
  obtain ⟨k, rfl⟩ : ∃ k, σ = k + 1 := ⟨σ - 1, by omega⟩
  rw [show k + 1 - 1 = k by omega]
  obtain ⟨h1, h2⟩ := hfree k (by omega)
  have hdk : dSeq A q k = 0 := by
    have e1 := hσ.1
    rw [dSeq_succ] at e1
    have e2 := hnn k (by omega)
    rcases eps_cases A (qSeq A q k) with ⟨_, he⟩ | ⟨_, he⟩ <;> rw [he] at e1 <;> omega
  have hev : A.lambda (qSeq A q k) % 2 ≠ 1 := by
    have e1 := hσ.1
    rw [dSeq_succ, hdk] at e1
    rcases eps_cases A (qSeq A q k) with ⟨_, he⟩ | ⟨hev, _⟩
    · rw [he] at e1; omega
    · exact hev
  obtain ⟨P, hP⟩ : ∃ P, (corrRun A c (1, q) k).1 = P := ⟨_, rfl⟩
  rw [hP, hdk] at h1
  have hP1 : P = 1 := by omega
  refine FwdResult.ell _ (k + 1) ?_ (fun u hu => ?_)
  · rw [corrRun_succ, hP, h2, hP1, corrStep_back (i := 1) (s := qSeq A q k) (by norm_num) hlen1
      (hnh k (by omega)) (fun h3 => hev h3.2), ite_eq_left rfl, Nat.sub_self]
  · obtain ⟨e1, -⟩ := hfree u hu
    have e2 := hnn u hu
    have e3 := hlen u hu
    constructor <;> omega

/-- **Halt.**  If the first halting state of the free walk is at the time `ρ` and the walk
stays strictly inside the corridor up to `ρ`, the robot halts at the position `1 + d_ρ` in
the state `q_ρ`. -/
theorem fwd_halt {c : Corr} {q : S} {ρ : ℕ} (hρ : A.IsHalt (qSeq A q ρ))
    (hnh : ∀ u < ρ, ¬ A.IsHalt (qSeq A q u))
    (hin : ∀ u ≤ ρ, 0 ≤ dSeq A q u ∧ dSeq A q u + 2 ≤ c.len) :
    FwdResult A c q (.halt (1 + dSeq A q ρ).natAbs (qSeq A q ρ)) := by
  obtain ⟨h1, h2⟩ := fwd_free (c := c) hin hnh
  refine FwdResult.halt _ _ ρ ?_ hρ (fun u hu => ?_)
  · refine Prod.ext ?_ h2
    have := (hin ρ le_rfl).1
    show (corrRun A c (1, q) ρ).1 = (1 + dSeq A q ρ).natAbs
    omega
  · have e1 := (fwd_free (c := c) (t := u) (fun v hv => hin v (by omega))
      (fun v hv => hnh v (by omega))).1
    have e2 := hin u hu
    constructor <;> omega

/-- **Run forever.**  If the free walk never halts and stays strictly inside the corridor,
so does the robot. -/
theorem fwd_forever {c : Corr} {q : S} (hnh : ∀ t, ¬ A.IsHalt (qSeq A q t))
    (hin : ∀ t, 0 ≤ dSeq A q t ∧ dSeq A q t + 2 ≤ c.len) : FwdResult A c q .forever := by
  refine FwdResult.forever (fun t => ?_)
  obtain ⟨h1, h2⟩ := fwd_free (c := c) (t := t) (fun u _ => hin u) (fun u _ => hnh u)
  have := hin t
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rw [h2]
  exact hnh t

/-- **Reach the tip.**  If the free walk first hits the level `L - 1` at the time `T`,
without a halting state and without returning to `ell` before, the robot reaches the tip at
the time `T`, arriving in the state `tau (q_{T-1})`. -/
theorem fwd_tip {c : Corr} {q : S} {T : ℕ} (hc : 2 ≤ c.len)
    (hT : IsFirstHit (dSeq A q) ((c.len : ℤ) - 1) T)
    (hnh : ∀ u < T, ¬ A.IsHalt (qSeq A q u))
    (hnn : ∀ u < T, 0 ≤ dSeq A q u) :
    FwdResult A c q (.tip (tau A (qSeq A q (T - 1)))) := by
  have hT0 : 0 < T := by
    rcases Nat.eq_zero_or_pos T with h0 | h0
    · have e := hT.1
      rw [h0, dSeq_zero] at e
      omega
    · exact h0
  have hlt : ∀ u < T, dSeq A q u < (c.len : ℤ) - 1 := by
    intro u hu
    exact lt_of_forall_ne_up (d := dSeq A q) (dSeq_up A q) (h := (c.len : ℤ) - 1)
      (by rw [dSeq_zero]; omega) u (fun v hv => hT.2 v (by omega))
  have hfree : ∀ u < T, ((corrRun A c (1, q) u).1 : ℤ) = 1 + dSeq A q u ∧
      (corrRun A c (1, q) u).2 = qSeq A q u := fun u hu =>
    fwd_free (fun v hv => ⟨hnn v (by omega), by have := hlt v (by omega); omega⟩)
      (fun v hv => hnh v (by omega))
  obtain ⟨k, rfl⟩ : ∃ k, T = k + 1 := ⟨T - 1, by omega⟩
  rw [show k + 1 - 1 = k by omega]
  obtain ⟨h1, h2⟩ := hfree k (by omega)
  have hdk : dSeq A q k = (c.len : ℤ) - 2 := by
    have e1 := hT.1
    rw [dSeq_succ] at e1
    have e2 := hlt k (by omega)
    rcases eps_cases A (qSeq A q k) with ⟨_, he⟩ | ⟨_, he⟩ <;> rw [he] at e1 <;> omega
  have hodd : A.lambda (qSeq A q k) % 2 = 1 := by
    have e1 := hT.1
    rw [dSeq_succ, hdk] at e1
    rcases eps_cases A (qSeq A q k) with ⟨hodd, _⟩ | ⟨_, he⟩
    · exact hodd
    · rw [he] at e1; omega
  obtain ⟨P, hP⟩ : ∃ P, (corrRun A c (1, q) k).1 = P := ⟨_, rfl⟩
  rw [hP, hdk] at h1
  have hP1 : P + 1 = c.len := by omega
  refine FwdResult.tip _ (k + 1) ?_ (fun u hu => ?_)
  · rw [corrRun_succ, hP, h2, corrStep_fwd (i := P) (s := qSeq A q k) (by omega) (by omega)
      (hnh k (by omega)) hodd, ite_eq_left hP1, hP1]
  · obtain ⟨e1, -⟩ := hfree u hu
    have e2 := hnn u hu
    have e3 := hlt u hu
    constructor <;> omega

/-- **`rho < mu + p ≤ K`.**  If the free walk meets a halting state, the first one is
before the time `K` (the report: "If `rho < infinity` then `rho < mu + p ≤ K`"). -/
theorem first_halt_lt [Fintype S] {K : ℕ} (hK : Fintype.card S = K)
    (hρ : ∃ t, A.IsHalt (qSeq A q t)) :
    ∃ ρ < K, A.IsHalt (qSeq A q ρ) ∧ ∀ u < ρ, ¬ A.IsHalt (qSeq A q u) := by
  classical
  refine ⟨Nat.find hρ, ?_, Nat.find_spec hρ, fun u hu => Nat.find_min hρ hu⟩
  rcases orbit_case A K hK q with ⟨i, hi, hhi⟩ | ⟨μ, p, hμp, hp, hper⟩
  · exact lt_of_le_of_lt (Nat.find_min' hρ hhi) hi
  · obtain ⟨t', ht', heq⟩ := qSeq_reduce (by omega) hper (Nat.find hρ)
    have : Nat.find hρ ≤ t' :=
      Nat.find_min' hρ (show A.IsHalt (qSeq A q t') by rw [← heq]; exact Nat.find_spec hρ)
    omega

/-- **Forward phase, case 1** (`rho < infinity`).  The robot halts, or returns to `ell`
before it halts; the outcome (and the halting position, counted from `ell`) is the same for
every corridor length `L ≥ K + 2`.  The step bound is not stated: the proof uses that the
first halt is at a step `rho < K` (`first_halt_lt`), but the conclusion does not carry it. -/
theorem forward_halts_early [Fintype S] {K : ℕ} (hK : Fintype.card S = K) (pℓ degℓ : ℕ)
    (hρ : ∃ t, A.IsHalt (qSeq A q t)) :
    ∃ o : FwdOutcome S, ((∃ s, o = .ell s) ∨ (∃ i s, o = .halt i s)) ∧
      ∀ L, K + 2 ≤ L → FwdResult A ⟨L, pℓ, degℓ⟩ q o := by
  obtain ⟨ρ, hρK, hρh, hρmin⟩ := first_halt_lt hK hρ
  by_cases hret : ∃ u ≤ ρ, dSeq A q u = -1
  · obtain ⟨u, hu, hdu⟩ := hret
    obtain ⟨σ, hσu, hσ⟩ := exists_firstHit (d := dSeq A q) hdu
    refine ⟨.ell (A.delta (qSeq A q (σ - 1)) pℓ degℓ), Or.inl ⟨_, rfl⟩, fun L hL => ?_⟩
    refine fwd_ell (c := ⟨L, pℓ, degℓ⟩) hσ (fun v hv => hρmin v (by omega)) (fun v hv => ?_)
    have := (dSeq_bounds A q v).2
    show dSeq A q v + 2 ≤ ((L : ℕ) : ℤ)
    omega
  · push Not at hret
    have hnn : ∀ u ≤ ρ, 0 ≤ dSeq A q u := by
      intro u hu
      have := gt_of_forall_ne_down (d := dSeq A q) (dSeq_down A q) (h := -1)
        (by rw [dSeq_zero]; norm_num) u (fun v hv => hret v (by omega))
      omega
    refine ⟨.halt (1 + dSeq A q ρ).natAbs (qSeq A q ρ), Or.inr ⟨_, _, rfl⟩, fun L hL => ?_⟩
    refine fwd_halt (c := ⟨L, pℓ, degℓ⟩) hρh hρmin (fun u hu => ⟨hnn u hu, ?_⟩)
    have := (dSeq_bounds A q u).2
    show dSeq A q u + 2 ≤ ((L : ℕ) : ℤ)
    omega

/-- **Forward phase, case 2** (`rho = infinity`, `Delta ≤ 0`).  By (F1) the position never
exceeds `K`, so the tip is never reached: the robot returns to `ell` or walks forever near
`ell`; the outcome is the same for every `L ≥ K + 2`. -/
theorem forward_drift_nonpos {K : ℕ} (pℓ degℓ : ℕ) (hnh : ∀ t, ¬ A.IsHalt (qSeq A q t))
    {μ p : ℕ} (hp : 0 < p) (hμp : μ + p ≤ K) (hper : qSeq A q (μ + p) = qSeq A q μ)
    (hΔ : drift A q μ p ≤ 0) :
    ∃ o : FwdOutcome S, (o = .forever ∨ ∃ s, o = .ell s) ∧
      ∀ L, K + 2 ≤ L → FwdResult A ⟨L, pℓ, degℓ⟩ q o := by
  have hle := level_le hp hμp hper hΔ
  by_cases hret : ∃ u, dSeq A q u = -1
  · obtain ⟨u, hdu⟩ := hret
    obtain ⟨σ, -, hσ⟩ := exists_firstHit (d := dSeq A q) hdu
    refine ⟨.ell (A.delta (qSeq A q (σ - 1)) pℓ degℓ), Or.inr ⟨_, rfl⟩, fun L hL => ?_⟩
    refine fwd_ell (c := ⟨L, pℓ, degℓ⟩) hσ (fun v _ => hnh v) (fun v _ => ?_)
    have := hle v
    show dSeq A q v + 2 ≤ ((L : ℕ) : ℤ)
    omega
  · push Not at hret
    have hnn : ∀ u, 0 ≤ dSeq A q u := by
      intro u
      have := gt_of_forall_ne_down (d := dSeq A q) (dSeq_down A q) (h := -1)
        (by rw [dSeq_zero]; norm_num) u (fun v _ => hret v)
      omega
    refine ⟨.forever, Or.inl rfl, fun L hL => ?_⟩
    refine fwd_forever (c := ⟨L, pℓ, degℓ⟩) hnh (fun t => ⟨hnn t, ?_⟩)
    have := hle t
    show dSeq A q t + 2 ≤ ((L : ℕ) : ℤ)
    omega

/-- **Forward phase, case 3** (`rho = infinity`, `M- ≤ -1`).  The robot returns to `ell`
before it can reach the tip; the state on arrival is the same for every `L ≥ K + 2`.  The
step bound is not stated: the proof finds the return within the first `mu + p` steps, but the
conclusion does not carry it.  (The report states this case for `Delta > 0`; the drift plays
no role.) -/
theorem forward_returns_early {K : ℕ} (pℓ degℓ : ℕ) (hnh : ∀ t, ¬ A.IsHalt (qSeq A q t))
    {μ p : ℕ} (hμp : μ + p ≤ K) (hM : levelMin A q (μ + p) ≤ -1) :
    ∃ s : S, ∀ L, K + 2 ≤ L → FwdResult A ⟨L, pℓ, degℓ⟩ q (.ell s) := by
  obtain ⟨t, ht, hdt⟩ := exists_le_of_levelMin_le hM
  obtain ⟨u, hu, hdu⟩ := exists_eq_of_le_down (d := dSeq A q) (dSeq_down A q) (h := -1)
    (by rw [dSeq_zero]; norm_num) t hdt
  obtain ⟨σ, hσu, hσ⟩ := exists_firstHit (d := dSeq A q) hdu
  refine ⟨A.delta (qSeq A q (σ - 1)) pℓ degℓ, fun L hL => ?_⟩
  refine fwd_ell (c := ⟨L, pℓ, degℓ⟩) hσ (fun v _ => hnh v) (fun v hv => ?_)
  have := (dSeq_bounds A q v).2
  show dSeq A q v + 2 ≤ ((L : ℕ) : ℤ)
  omega

/-- **Forward phase, case 4** (`rho = infinity`, `Delta > 0`, `M- ≥ 0`).  By (F1) the robot
never returns to `ell`; it reaches the tip at the time `T (L - 1)`, arriving in the state
`tau (q_{T(L-1)-1})`. -/
theorem forward_reaches_tip {K : ℕ} (pℓ degℓ : ℕ) (hnh : ∀ t, ¬ A.IsHalt (qSeq A q t))
    {μ p : ℕ} (hp : 0 < p) (hμp : μ + p ≤ K) (hper : qSeq A q (μ + p) = qSeq A q μ)
    (hΔ : 0 < drift A q μ p) (hM : 0 ≤ levelMin A q (μ + p)) {L : ℕ} (hL : K + 2 ≤ L) :
    ∃ hr : Reaches A q ((L : ℤ) - 1),
      FwdResult A ⟨L, pℓ, degℓ⟩ q (.tip (tau A (qSeq A q (hitTime A q ((L : ℤ) - 1) hr - 1)))) := by
  have hnn := nonneg_of_levelMin hp hper hΔ.le hM
  have hmax : levelMax A q (μ + p) < (L : ℤ) - 1 := by
    have := levelMax_le A q (μ + p)
    omega
  have hr : Reaches A q ((L : ℤ) - 1) := f2_reaches hper hΔ hmax
  exact ⟨hr, fwd_tip (c := ⟨L, pℓ, degℓ⟩) (by show 2 ≤ L; omega) (isFirstHit_hitTime hr)
    (fun u _ => hnh u) (fun u _ => hnn u)⟩

/-- The forward phases in the corridors of lengths `L` and `L'` have a common outcome,
whenever `L, L' ≥ K + 2` and `L ≡ L' [MOD Lambda_K]`. -/
theorem forward_common [Fintype S] {K : ℕ} (hK : Fintype.card S = K) (q : S) (pℓ degℓ : ℕ)
    {L L' : ℕ} (hL : K + 2 ≤ L) (hL' : K + 2 ≤ L') (hmod : L ≡ L' [MOD lambdaK K]) :
    ∃ o, FwdResult A ⟨L, pℓ, degℓ⟩ q o ∧ FwdResult A ⟨L', pℓ, degℓ⟩ q o := by
  by_cases hρ : ∃ t, A.IsHalt (qSeq A q t)
  · obtain ⟨o, -, ho⟩ := forward_halts_early hK pℓ degℓ hρ
    exact ⟨o, ho L hL, ho L' hL'⟩
  push Not at hρ
  rcases orbit_case A K hK q with ⟨i, -, hi⟩ | ⟨μ, p, hμp, hp1, hper⟩
  · exact absurd hi (hρ i)
  have hp : 0 < p := by omega
  by_cases hΔ : drift A q μ p ≤ 0
  · obtain ⟨o, -, ho⟩ := forward_drift_nonpos pℓ degℓ hρ hp hμp hper hΔ
    exact ⟨o, ho L hL, ho L' hL'⟩
  push Not at hΔ
  by_cases hM : levelMin A q (μ + p) ≤ -1
  · obtain ⟨s, hs⟩ := forward_returns_early pℓ degℓ hρ hμp hM
    exact ⟨_, hs L hL, hs L' hL'⟩
  push Not at hM
  have hM' : 0 ≤ levelMin A q (μ + p) := by omega
  obtain ⟨hr, h1⟩ := forward_reaches_tip pℓ degℓ hρ hp hμp hper hΔ hM' hL
  obtain ⟨hr', h2⟩ := forward_reaches_tip pℓ degℓ hρ hp hμp hper hΔ hM' hL'
  -- the drift divides `Lambda_K`, so `L - 1 ≡ L' - 1 [ZMOD Delta]`
  have hdrift : drift A q μ p ≤ p := drift_le A q μ p
  have hd : drift A q μ p ∣ (lambdaK K : ℤ) := by
    have h3 : (drift A q μ p).natAbs ∣ lambdaK K :=
      dvd_lambdaK K _ (by omega) (by omega)
    have h4 : (((drift A q μ p).natAbs : ℕ) : ℤ) ∣ ((lambdaK K : ℕ) : ℤ) := by
      exact_mod_cast h3
    rwa [Int.natAbs_of_nonneg hΔ.le] at h4
  have hdiv : (lambdaK K : ℤ) ∣ (L' : ℤ) - L := Nat.modEq_iff_dvd.mp hmod
  have hcong : (L : ℤ) - 1 ≡ (L' : ℤ) - 1 [ZMOD drift A q μ p] := by
    apply Int.modEq_iff_dvd.mpr
    have e : ((L' : ℤ) - 1) - ((L : ℤ) - 1) = (L' : ℤ) - L := by ring
    rw [e]
    exact hd.trans hdiv
  have hmax : levelMax A q (μ + p) < (L : ℤ) - 1 := by
    have := levelMax_le A q (μ + p)
    omega
  have hmax' : levelMax A q (μ + p) < (L' : ℤ) - 1 := by
    have := levelMax_le A q (μ + p)
    omega
  have e := f2_state_mod hper hΔ hmax hmax' hcong hr hr'
  refine ⟨_, h1, ?_⟩
  rw [← e]
  exact h2

/-- **The forward excursion is independent of `L mod Lambda_K`** (the headline of this file;
§4.1 "Forward phase").  Let the robot have `K` states and arrive at `v_1` in the state `q`.
If `L, L' ≥ K + 2` and `L ≡ L' [MOD Lambda_K]`, then the outcome of the excursion up to its
first visit of the tip (return to `ell` in a given state, halt at a given position in a
given state, run forever, or reach the tip in a given state) is the same in the corridors of
lengths `L` and `L'`. -/
theorem forward_pumping [Fintype S] {K : ℕ} (hK : Fintype.card S = K) (q : S) (pℓ degℓ : ℕ)
    {L L' : ℕ} (hL : K + 2 ≤ L) (hL' : K + 2 ≤ L') (hmod : L ≡ L' [MOD lambdaK K])
    (o : FwdOutcome S) :
    FwdResult A ⟨L, pℓ, degℓ⟩ q o ↔ FwdResult A ⟨L', pℓ, degℓ⟩ q o := by
  obtain ⟨o₀, h₀, h₀'⟩ := forward_common hK q pℓ degℓ hL hL' hmod
  constructor
  · intro h3
    rw [FwdResult.unique (by show 0 < L; omega) h3 h₀]
    exact h₀'
  · intro h3
    rw [FwdResult.unique (by show 0 < L'; omega) h3 h₀']
    exact h₀

end MobilityMatters.Theorems.TreesEveryN

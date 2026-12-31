module

public import MobilityMatters.Survey.Dispersion.DirectedDeficiency.Gather
public import MobilityMatters.Survey.Dispersion.DirectedRows
public import MobilityMatters.Formalization.Bound.Dispersion.Directed

@[expose] public section

/-!
# Dispersion on directed graphs in `O(max(φ, 1) k² + m)` rounds with `O(k log (k + Δ_out))` bits (hub task #7365)

**Row.** `Claims.dispersion.obligation_Italiano2022Directed_directed_1` over `model_directed`
([Italiano2022Directed] Theorem 1(a), p. 2; Corollary 2, p. 5).  Here `φ` is the deficiency of the graph
(p. 4; `DirectedDeficiency/Basic.lean`; the paper writes `d`) and `m` the number of its arcs.

**The bound of the source.**  Theorem 1(a) says `O(d k²)` rounds, Corollary 2 says `O(d k² + m)`.  The first one
is false in the model at `d = 0`: the directed cycle has deficiency `0`, and `k` robots on one of its nodes need
`k - 1` rounds (Theorem 3, p. 4; `not_deficiency_only`).  Proved here, for EVERY start and at the same time
as the memory bound: at most `80 (m + φ k² + 3 k²)` rounds, which is `O(max(φ, 1) k² + m)`.  This is the bound of
Corollary 2 for `φ ≥ 1`, and `O(k² + m)` for `φ = 0`.  `O(φ k² + m)` holds at `φ = 0`
too: `DirectedMerge.lean`.

**The program is OURS, not the paper's** (Kwek's exploration, §4).  See `Program.lean` and `Search.lean`.

| statement | Lean name | status |
|---|---|---|
| the deficiency; least number of added arcs that balance the degrees | `DirectedDeficiency/Basic.lean` | PROVED |
| the deficiency of the directed cycle is `0` | `deficiency_cycle` | PROVED |
| no program disperses within `O(φ k²)` rounds (Theorem 1(a) read at `φ = 0`) | `not_deficiency_only` | PROVED |
| one search: invariant, step bound | `DirectedDeficiency/Search.lean` | PROVED |
| the program, its run and its registers | `DirectedDeficiency/Program.lean` | PROVED |
| many searches; one stage | `DirectedDeficiency/Explore.lean`, `DirectedDeficiency/Gather.lean` | PROVED |
| dispersed after at most `80 (m + φ k² + 3 k²)` rounds, every start | `deficiency_time` | PROVED (by our program) |
| at most `(8 L + 27) (7 k + 10) + 2 L + 3` bits, `L = log₂ (k + Δ_out)` | `deficiency_bits_le` | PROVED (by our program) |
| the row with `max(φ, 1)` in place of `φ` | `Directed1Deficiency`, `directed1_deficiency` | PROVED (by our program) |
| the generated row, `O(φ k² + m)` rounds, `φ = 0` included | `DirectedMerge.obligation_Italiano2022Directed_directed_1_merge` | PROVED in `DirectedMerge.lean` (task #7406) |
| [Italiano2022Directed] Corollary 2 for Kwek's exploration itself | — | NOT FORMALISED |

No theorem has a hypothesis besides `InstanceOk` (strongly connected graph, `k ≤ n`, distinct labels below
`k + k²`), which is the class of the model.
-/

namespace MobilityMatters.Survey.Dispersion.DirectedDeficiency

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DirectedAgents
open MobilityMatters.Survey.Dispersion.DirectedRows

/-! ## The directed cycle -/

/-- **The deficiency of the directed cycle is `0`.** -/
theorem deficiency_cycle (k : ℕ) (hk : 1 ≤ k) : deficiency (cycleGraph k hk) = 0 := by
  rw [deficiency_eq_zero_iff]
  have h1 : ∀ v ∈ Finset.univ, (cycleGraph k hk).deg v ≤ indeg (cycleGraph k hk) v := by
    intro v _
    let u : Fin k := ⟨(v.val + (k - 1)) % k, Nat.mod_lt _ (by omega)⟩
    let p : Fin ((cycleGraph k hk).deg u) := ⟨0, Nat.one_pos⟩
    have hu : (cycleGraph k hk).head u p = v := by
      apply Fin.ext
      show ((v.val + (k - 1)) % k + 1) % k = v.val
      rw [Nat.mod_add_mod, show v.val + (k - 1) + 1 = v.val + k by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt v.isLt]
    have h2 : 1 ≤ ∑ p : Fin ((cycleGraph k hk).deg u), if (cycleGraph k hk).head u p = v then 1 else 0 := by
      refine le_trans ?_ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ p))
      rw [ite_eq_left hu]
    exact h2.trans (Finset.single_le_sum (f := fun u => ∑ p : Fin ((cycleGraph k hk).deg u),
      if (cycleGraph k hk).head u p = v then 1 else 0) (fun _ _ => Nat.zero_le _) (Finset.mem_univ u))
  have h2 := (Finset.sum_eq_sum_iff_of_le h1).1 (sum_indeg _).symm
  exact fun v => (h2 v (Finset.mem_univ v)).symm

/-! ## The number of stages -/

/-- The round in which stage `j` starts. -/
def TT : ℕ → ℕ
  | 0 => 0
  | j + 1 => TT j + (4 * NN j + 1)

theorem NN_even (i : ℕ) : NN (2 * i) = 2 ^ i := by
  unfold NN; rw [show 2 * i / 2 = i by omega]

theorem NN_odd (i : ℕ) : NN (2 * i + 1) = 2 ^ i := by
  unfold NN; rw [show (2 * i + 1) / 2 = i by omega]

theorem TT_le : ∀ i, TT (2 * i) ≤ 10 * 2 ^ i
  | 0 => Nat.zero_le _
  | i + 1 => by
    have ih := TT_le i
    have h : 1 ≤ 2 ^ i := Nat.one_le_pow _ _ (by norm_num)
    have h1 : TT (2 * (i + 1)) = TT (2 * i) + (4 * NN (2 * i) + 1) + (4 * NN (2 * i + 1) + 1) := rfl
    rw [h1, NN_even, NN_odd, pow_succ]
    omega

theorem le_TT : ∀ j, j ≤ TT j
  | 0 => le_rfl
  | j + 1 => by
    have ih := le_TT j
    show j + 1 ≤ TT j + (4 * NN j + 1)
    omega

/-- A power of two between `M` and `2 M`. -/
theorem exists_two_pow (M : ℕ) (hM : 1 ≤ M) : ∃ e, M < 2 ^ e ∧ 2 ^ e ≤ 2 * M := by
  refine ⟨Nat.log 2 M + 1, Nat.lt_pow_succ_log_self (by norm_num) M, ?_⟩
  rw [pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 (by omega))

/-- **The recursion**: a stage with `N ≥ k` halves `a` up to `B / N`, so `a = 0` at the start of a stage that
begins by round `80 B`. -/
theorem halving {a : ℕ → ℕ} {k B : ℕ} (hk : 1 ≤ k) (hB : k * k ≤ B) (ha : ∀ j, a j ≤ k)
    (h : ∀ j, k ≤ NN j → ∃ u, 2 * a (j + 1) ≤ a j + u ∧ u * NN j ≤ B) :
    ∃ J, a J = 0 ∧ TT J ≤ 80 * B := by
  have hkk : k ≤ k * k := Nat.le_mul_of_pos_left _ hk
  obtain ⟨κ, κ1, κ2⟩ := exists_two_pow k hk
  obtain ⟨E, E1, E2⟩ := exists_two_pow (4 * B) (by omega)
  have hκE : κ ≤ E := by
    by_contra hlt
    have h1 : 2 ^ E ≤ 2 ^ κ := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have key : ∀ e, κ ≤ e → a (2 * e) * 2 ^ e ≤ 4 * B := by
    intro e he
    induction e, he using Nat.le_induction with
    | base =>
      have h1 : a (2 * κ) * 2 ^ κ ≤ k * (2 * k) := Nat.mul_le_mul (ha _) κ2
      have h2 : k * (2 * k) = 2 * (k * k) := by ring
      omega
    | succ e he ih =>
      have hkN : k ≤ 2 ^ e := by
        have h1 : 2 ^ κ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he
        omega
      obtain ⟨u, u1, u2⟩ := h (2 * e) (by rw [NN_even]; exact hkN)
      obtain ⟨u', u3, u4⟩ := h (2 * e + 1) (by rw [NN_odd]; exact hkN)
      rw [NN_even] at u2
      rw [NN_odd] at u4
      rw [show 2 * (e + 1) = 2 * e + 1 + 1 by ring]
      have h5 : 4 * a (2 * e + 1 + 1) ≤ a (2 * e) + u + 2 * u' := by omega
      have h6 := Nat.mul_le_mul_right (2 ^ e) h5
      have h7 : (a (2 * e) + u + 2 * u') * 2 ^ e = a (2 * e) * 2 ^ e + u * 2 ^ e + 2 * (u' * 2 ^ e) := by
        ring
      have h8 : 2 * (a (2 * e + 1 + 1) * 2 ^ (e + 1)) = 4 * a (2 * e + 1 + 1) * 2 ^ e := by ring
      omega
  refine ⟨2 * E, ?_, (TT_le E).trans (by omega)⟩
  have h1 := key E hκE
  by_contra hne
  have h2 : 2 ^ E ≤ a (2 * E) * 2 ^ E := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
  omega

/-! ## The run -/

theorem tr_add (w : DInstance) (T : ℕ) : ∀ s, tr w (T + s) = (nx w.G w.labels)^[s] (tr w T)
  | 0 => rfl
  | s + 1 => by
    rw [Function.iterate_succ_apply', ← tr_add w T s]
    rfl

theorem le_maxOut (w : DInstance) (v : Fin w.n) : w.G.deg v ≤ w.G.maxOut :=
  Finset.le_sup (f := w.G.deg) (Finset.mem_univ v)

/-- The bound of the source, with `3 k²` added. -/
def bndA (w : DInstance) : ℕ := w.G.arcs + deficiency w.G * w.team ^ 2 + 3 * w.team ^ 2

/-- A bound in `k` and `Δ_out` only: it keeps the clock short. -/
def bndB (w : DInstance) : ℕ :=
  w.team * w.G.maxOut + w.team * w.G.maxOut * w.team ^ 2 + 3 * w.team ^ 2

/-- What holds at the start of every stage. -/
theorem stage_start {w : DInstance} (hw : InstanceOk w) (hn : 2 ≤ w.n) (j : ℕ) :
    RF (tr w (TT j)) j 0 ∧ (∀ i mk r g, (tr w (TT j) i).2 = .S mk r g → mk ≤ j) ∧
      ∀ t ≤ TT j, ∀ i, Sh w.team (tr w t i).2 := by
  obtain ⟨hsc, hkn, hl, -⟩ := hw
  have hk := w.hteam
  let i₀ : Fin w.team := ⟨0, hk⟩
  induction j with
  | zero =>
    refine ⟨⟨fun i _ hi => absurd hi St.not_isS_U, fun i j' τ' r σ mx al h => ?_⟩,
      fun i mk r g h => ?_, fun t ht i => ?_⟩
    · have h' : St.U 0 0 0 GR.root 0 false = St.U j' τ' r σ mx al := h
      injection h' with e1 e2
      exact ⟨e1.symm, e2.symm⟩
    · have h' : St.U 0 0 0 GR.root 0 false = St.S mk r g := h
      cases h'
    · have ht0 : t = 0 := Nat.le_zero.1 ht
      subst ht0
      exact ⟨Nat.zero_le _, hk⟩
  | succ j ih =>
    obtain ⟨i1, i2, i3⟩ := ih
    obtain ⟨s1, s2, s3, -⟩ := stage hl hsc (fun v => deg_pos hsc hn v) hkn (w.start i₀) i₀ (le_maxOut w)
      i1 i2 (i3 _ le_rfl)
    have hrun : tr w (TT (j + 1)) = (nx w.G w.labels)^[4 * NN j + 1] (tr w (TT j)) := tr_add w _ _
    refine ⟨by rw [hrun]; exact s1, by rw [hrun]; exact s2, fun t ht i => ?_⟩
    rcases Nat.le_total t (TT j) with h | h
    · exact i3 t h i
    · obtain ⟨s, rfl⟩ : ∃ s, t = TT j + s := ⟨t - TT j, by omega⟩
      have ht' : TT j + s ≤ TT j + (4 * NN j + 1) := ht
      rw [tr_add]
      exact s3 s (by omega) i

/-- One robot is always dispersed. -/
theorem inj_of_small {w : DInstance} (hw : InstanceOk w) (hn : ¬ 2 ≤ w.n) (t : ℕ) :
    Function.Injective fun i => (tr w t i).1 := by
  intro i i' _
  have h1 := hw.2.1
  have h2 := i.isLt
  have h3 := i'.isLt
  exact Fin.ext (by omega)

/-- **The robots are on distinct nodes by round `80 (m + φ k² + 3 k²)`**, and by a round bounded in `k` and
`Δ_out`. -/
theorem stage_dispersed {w : DInstance} (hw : InstanceOk w) :
    ∃ T, T ≤ 80 * bndA w ∧ T ≤ 80 * bndB w ∧ Function.Injective fun i => (tr w T i).1 := by
  classical
  by_cases hn : 2 ≤ w.n
  · have hst := stage_start hw hn
    obtain ⟨hsc, hkn, hl, -⟩ := hw
    have hk := w.hteam
    let i₀ : Fin w.team := ⟨0, hk⟩
    have hsq : w.team * w.team ≤ min (bndA w) (bndB w) := by
      have e : w.team ^ 2 = w.team * w.team := pow_two _
      refine le_min ?_ ?_
      · unfold bndA; omega
      · unfold bndB; omega
    obtain ⟨J, h1, h2⟩ := halving (a := fun j => (multi (tr w (TT j))).card) hk hsq
      (fun j => multi_card_le _) (fun j hj => by
        obtain ⟨i1, i2, i3⟩ := hst j
        obtain ⟨u, h3, h4, h5⟩ := (stage hl hsc (fun v => deg_pos hsc hn v) hkn (w.start i₀) i₀
          (le_maxOut w) i1 i2 (i3 _ le_rfl)).2.2.2 hj
        have hrun : tr w (TT (j + 1)) = (nx w.G w.labels)^[4 * NN j + 1] (tr w (TT j)) := tr_add w _ _
        rw [← hrun] at h3
        exact ⟨u, h3, le_min h4 h5⟩)
    refine ⟨TT J, h2.trans (Nat.mul_le_mul_left _ (min_le_left _ _)),
      h2.trans (Nat.mul_le_mul_left _ (min_le_right _ _)), fun i i' he => ?_⟩
    by_contra hne
    have h3 : (tr w (TT J) i).1 ∈ multi (tr w (TT J)) := by
      simp only [multi, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨i, i', hne, rfl, he.symm⟩
    rw [Finset.card_eq_zero.1 h1] at h3
    exact absurd h3 (Finset.notMem_empty _)
  · exact ⟨0, Nat.zero_le _, Nat.zero_le _, inj_of_small hw hn 0⟩

/-- **The time of the program**: `80 (m + φ k² + 3 k²)` rounds from every start. -/
theorem deficiency_time {w : DInstance} (hop : Bool) (hw : InstanceOk w) :
    DTimeBound hop prog w (80 * (w.G.arcs + deficiency w.G * w.team ^ 2 + 3 * w.team ^ 2)) := by
  obtain ⟨T, hT, -, hinj⟩ := stage_dispersed hw
  obtain ⟨h1, h2⟩ := tr_static w hinj
  refine ⟨T, hT, ?_, fun t' ht' i => ?_⟩
  · rw [run_eq]; exact hinj
  · rw [run_eq, run_eq]
    show (tr w t' i).1 = (tr w T i).1
    rcases Nat.eq_or_lt_of_le ht' with rfl | hlt
    · rfl
    · obtain ⟨s, rfl⟩ : ∃ s, t' = T + 1 + s := ⟨t' - (T + 1), by omega⟩
      rw [h1 s]; exact h2.2 i

/-- The lists of the robots are short in every round. -/
theorem tr_short {w : DInstance} (hw : InstanceOk w) (t : ℕ) (i : Fin w.team) :
    Sh w.team (tr w t i).2 := by
  by_cases hn : 2 ≤ w.n
  · exact (stage_start hw hn t).2.2 t (le_TT t) i
  · rcases t with _ | t
    · exact ⟨Nat.zero_le _, w.hteam⟩
    · obtain ⟨-, h1, -⟩ := tr_static w (inj_of_small hw hn t)
      obtain ⟨mk, r, g, h⟩ := h1 i
      rw [h]; trivial

/-- The registers of the program in every round. -/
theorem deficiency_mem {w : DInstance} (hop : Bool) (hw : InstanceOk w) :
    MemBound hop prog w ((2 * (4 * Nat.log2 (w.team + w.G.maxOut) + 13) + 1) * (7 * w.team + 10)) := by
  have hsh := tr_short hw
  obtain ⟨T, -, hT, hinj⟩ := stage_dispersed hw
  obtain ⟨h1, -⟩ := tr_static w hinj
  obtain ⟨-, -, -, hlab⟩ := hw
  have hk := w.hteam
  have hD := le_maxOut w
  unfold bndB at hT
  set k := w.team
  set D := w.G.maxOut
  set L := Nat.log2 (k + D) with hL
  have hX : k + D < 2 ^ (L + 1) := Nat.lt_log2_self
  set X := 2 ^ (L + 1) with hXdef
  have hsmall : k + k ^ 2 + D + (T + 1) < 2 ^ (4 * L + 13) := by
    have e1 : 2 ^ (4 * L + 13) = 512 * X ^ 4 := by
      rw [hXdef, ← pow_mul, show 4 * L + 13 = 9 + (L + 1) * 4 by ring, pow_add]
      norm_num
    have hX1 : 1 ≤ X := by omega
    have hkX : k ≤ X := by omega
    have hDX : D ≤ X := by omega
    have a1 : k ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hkX 2
    have a2 : k * D ≤ X ^ 2 := by rw [pow_two]; exact Nat.mul_le_mul hkX hDX
    have a3 : k * D * k ^ 2 ≤ X ^ 4 := by
      calc k * D * k ^ 2 ≤ X ^ 2 * X ^ 2 := Nat.mul_le_mul a2 a1
        _ = X ^ 4 := by ring
    have a4 : X ^ 2 ≤ X ^ 4 := Nat.pow_le_pow_right hX1 (by norm_num)
    have a5 : X ≤ X ^ 4 := by
      calc X = X ^ 1 := (pow_one X).symm
        _ ≤ X ^ 4 := Nat.pow_le_pow_right hX1 (by norm_num)
    rw [e1]
    omega
  have hb : ∀ t i, Bdd (k + k ^ 2 + D + (T + 1)) (tr w t i).2 := by
    have h0 := bdd_tr w (B := k + k ^ 2 + D) (by omega)
      (fun i => (hlab i).le.trans (show k + k ^ 2 ≤ k + k ^ 2 + D by omega))
      (fun v => (hD v).trans (by omega))
    intro t i
    rcases Nat.lt_or_ge t (T + 1) with hlt | hge
    · exact (h0 t i).mono (by omega)
    · obtain ⟨s, rfl⟩ : ∃ s, t = T + 1 + s := ⟨t - (T + 1), by omega⟩
      rw [h1 s]; exact h0 (T + 1) i
  intro t i
  rw [run_eq]
  exact Nat.size_le.2 (enc_lt (by omega) hsmall (hb t i) (hsh t i))

/-- **The memory of the program.** -/
theorem deficiency_bits_le {w : DInstance} (hop : Bool) (hw : InstanceOk w) :
    dBits hop prog w ≤ (8 * Nat.log2 (w.team + w.G.maxOut) + 27) * (7 * w.team + 10) +
      (2 * Nat.log2 (w.team + w.G.maxOut) + 3) := by
  classical
  have hB := deficiency_mem hop hw
  set L := Nat.log2 (w.team + w.G.maxOut)
  rw [show 2 * (4 * L + 13) + 1 = 8 * L + 27 by ring] at hB
  have hfind : (if h : ∃ B, MemBound hop prog w B then Nat.find h else 0) ≤
      (8 * L + 27) * (7 * w.team + 10) := by
    rw [dite_eq_left ⟨_, hB⟩]; exact Nat.find_min' _ hB
  have hid : Nat.clog 2 (w.team + w.team ^ 2) ≤ 2 * L + 3 := by
    have h1 := MobilityMatters.Common.clog_add_sq_le w.team
    have h2 : Nat.log2 w.team ≤ L := by
      simp only [L, Nat.log2_eq_log_two]; exact Nat.log_mono_right (by omega)
    omega
  unfold dBits
  omega

/-- The memory is `O(k log (k + Δ_out))`. -/
theorem deficiency_bits_bigO {w : DInstance} (hop : Bool) (hw : InstanceOk w) :
    dBits hop prog w ≤ 500 * (w.team * Nat.log2 (w.team + w.G.maxOut)) + 500 := by
  have h := deficiency_bits_le hop hw
  have hk := w.hteam
  have hX : w.team + w.G.maxOut < 2 ^ (Nat.log2 (w.team + w.G.maxOut) + 1) := Nat.lt_log2_self
  set L := Nat.log2 (w.team + w.G.maxOut)
  set k := w.team
  have e : (8 * L + 27) * (7 * k + 10) = 56 * (k * L) + 80 * L + 189 * k + 270 := by ring
  rw [e] at h
  rcases Nat.eq_zero_or_pos L with h0 | h0
  · rw [h0] at hX h ⊢
    have h1 : k = 1 := by norm_num at hX; omega
    rw [h1] at h ⊢
    omega
  · have h1 : L ≤ k * L := Nat.le_mul_of_pos_left _ hk
    have h2 : k ≤ k * L := Nat.le_mul_of_pos_right _ h0
    omega

/-! ## The row -/

/-- The time bound of the row: `max(φ, 1) k² + m`. -/
def rowTime (w : DInstance) : ℕ := max (deficiency w.G) 1 * w.team ^ 2 + w.G.arcs

theorem time_bigO (w : DInstance) :
    80 * (w.G.arcs + deficiency w.G * w.team ^ 2 + 3 * w.team ^ 2) ≤ 320 * rowTime w + 320 := by
  have h1 : deficiency w.G * w.team ^ 2 ≤ max (deficiency w.G) 1 * w.team ^ 2 :=
    Nat.mul_le_mul_right _ (le_max_left _ _)
  have h2 : 1 * w.team ^ 2 ≤ max (deficiency w.G) 1 * w.team ^ 2 :=
    Nat.mul_le_mul_right _ (le_max_right _ _)
  unfold rowTime
  omega

/-- **The row `directed_1` with `max(φ, 1)` in place of `φ`** (weaker than the generated row at `φ = 0`): deterministic dispersion from
every start in `O(max(φ, 1) k² + m)` rounds and with `O(k log (k + Δ_out))` bits, at the same time. -/
def Directed1Deficiency : Prop :=
  ClaimT MobilityMatters.Survey.Dispersion.Models.model_directed .finite .finite
    (.bigO (fun w => MobilityMatters.Survey.Dispersion.Models.model_directed.team w *
      Nat.log2 (MobilityMatters.Survey.Dispersion.Models.model_directed.team w +
        MobilityMatters.Survey.Dispersion.Models.model_directed.degree w)))
    (.bigO (fun w => rowTime w))

/-- **The row with its time bound**, by our program. -/
theorem directed1_deficiency : Directed1Deficiency := by
  refine ⟨prog, 0, ⟨cycleInst 1 le_rfl, cycleInst_ok 1 le_rfl, trivial⟩, trivial,
    ⟨500, fun w hw => ?_⟩, ⟨⟨320, fun w hw => ?_⟩, fun w hw => ⟨_, deficiency_time _ hw.1⟩⟩,
    fun w hw => ⟨?_, _, deficiency_mem _ hw.1⟩⟩
  · change DInstance at w
    exact deficiency_bits_bigO (w := w)
      MobilityMatters.Survey.Dispersion.Models.parts_directed.communication.hHop hw.1
  · change DInstance at w
    show dTime _ prog w ≤ 320 * rowTime w + 320
    exact (dTime_le (deficiency_time _ hw.1)).trans (time_bigO w)
  · obtain ⟨t, -, ht⟩ := deficiency_time
      MobilityMatters.Survey.Dispersion.Models.parts_directed.communication.hHop hw.1
    exact ⟨t, ht⟩

/-- **`O(φ k²)` rounds alone are not possible**, with any memory: the directed cycle has deficiency `0`. -/
theorem not_deficiency_only :
    ¬ ClaimT MobilityMatters.Survey.Dispersion.Models.model_directed .finite .finite .finite
      (.bigO (fun w => (fun w : DInstance => deficiency w.G * w.team ^ 2) w)) := by
  rintro ⟨alg, C, -, -, -, ⟨⟨C', ht⟩, -⟩, hs⟩
  have hk : 1 ≤ C' + 2 := by omega
  obtain ⟨⟨t, h1⟩, -⟩ := hs (cycleInst (C' + 2) hk) ⟨cycleInst_ok _ hk, trivial⟩
  have h2 := ht (cycleInst (C' + 2) hk) ⟨cycleInst_ok _ hk, trivial⟩
  have hb : ∃ T, DTimeBound _ alg (cycleInst (C' + 2) hk) T := ⟨t, t, le_rfl, h1⟩
  have h3 := dTime_ge hb (fun t' h => Nat.sub_le_of_le_add (cycle_lower _ alg (C' + 2) hk t' h))
  have h4 : dTime MobilityMatters.Survey.Dispersion.Models.parts_directed.communication.hHop alg
      (cycleInst (C' + 2) hk) ≤ C' * (deficiency (cycleGraph (C' + 2) hk) * (C' + 2) ^ 2) + C' := h2
  rw [deficiency_cycle, Nat.zero_mul, Nat.mul_zero, Nat.zero_add] at h4
  have h5 := h3.trans h4
  omega

end MobilityMatters.Survey.Dispersion.DirectedDeficiency

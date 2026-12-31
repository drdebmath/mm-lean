module

public import MobilityMatters.Survey.Dispersion.DirectedTime.Gather
public import MobilityMatters.Survey.Dispersion.DirectedRows
public import MobilityMatters.Formalization.Bound.Dispersion.Directed

@[expose] public section

/-!
# Dispersion on directed graphs in `O(k² Δ_out)` rounds with `O(log (k + Δ_out))` bits (hub task #7297)

**Row.** `Claims.dispersion.obligation_Italiano2022Directed_directed_0` over `model_directed`
([Italiano2022Directed] Theorem 1(b), p. 2; general starts: Lemma 16 in §5): deterministic dispersion of
`k ≤ n` robots with distinct labels, from every start, on every strongly connected digraph, with local
communication, in `O(k² Δ_out)` rounds and with `O(log (k + Δ_out))` bits per robot, at the same time.

**The program is OURS, not the paper's.**  The paper's Algorithm 2 for general starts does not meet the
time bound as written (`DirectedDFS.lean`), so its proof is not followed.  What is kept is the paper's
idea of a DFS with ranked nodes and return paths (`Search.lean`).  The rest is the stage program of
`Program.lean`: only the unsettled robots keep a clock; in stage `j`, with `N = 4 ^ (j / 2)`, all groups
search at the same time for `N` rounds on disjoint sets of nodes, and then follow the pointers, which do
not change now, for `3 N` rounds, so that groups whose paths meet come together.

**Why the time is `O(k² Δ_out)`.**  If `N ≥ k`, then `2 a' ≤ a + u` for the numbers `a`, `a'` of nodes with
two robots at the start of this stage and of the next one, where the `u` searches that ran out of time hold
disjoint sets of more than `w` nodes for every `w` with `w² (Δ_out + 2) < N` (`Gather.stage`).  Two stages
have the same `N`, so `4 b' ≤ b + 3 k / w` while `w` doubles; from `b ≤ k` this gives `b = 0` as soon as
`N` is of order `k² Δ_out` (`halving`).

| statement | Lean name | status |
|---|---|---|
| one search alone: invariant, never stuck, step bound | `DirectedTime/Search.lean` | PROVED |
| the program as a `DProgram`, its run and its registers | `DirectedTime/Program.lean` | PROVED |
| many searches at once | `DirectedTime/Explore.lean` | PROVED |
| gathering, one whole stage | `DirectedTime/Gather.lean` | PROVED |
| dispersed from a round `≤ 4096 k² (Δ_out + 2)` | `stage_dispersed` | PROVED |
| `≤ 50 log₂ (k + Δ_out) + 275` bits | `stage_bits_le` | PROVED |
| the row `directed_0` at its bound model | `obligation_Italiano2022Directed_directed_0_directed` | PROVED (by our program) |
| [Italiano2022Directed] Algorithm 2 and Lemma 16 | — | NOT FORMALISED |
| [Italiano2022Directed] Theorem 1(b) with `f` crashes, `O(f k² Δ_out)` | — | NOT STATED (not part of the row) |
-/

namespace MobilityMatters.Survey.Dispersion.DirectedTime

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DirectedAgents
open MobilityMatters.Survey.Dispersion.DirectedRows

/-! ## The number of stages -/

/-- The round in which stage `j` starts. -/
def TT : ℕ → ℕ
  | 0 => 0
  | j + 1 => TT j + (4 * NN j + 1)

theorem NN_even (i : ℕ) : NN (2 * i) = 4 ^ i := by
  unfold NN; rw [show 2 * i / 2 = i by omega]

theorem NN_odd (i : ℕ) : NN (2 * i + 1) = 4 ^ i := by
  unfold NN; rw [show (2 * i + 1) / 2 = i by omega]

theorem TT_le : ∀ i, TT (2 * i) ≤ 4 * 4 ^ i
  | 0 => Nat.zero_le _
  | i + 1 => by
    have ih := TT_le i
    have h : 1 ≤ 4 ^ i := Nat.one_le_pow _ _ (by norm_num)
    have h1 : TT (2 * (i + 1)) = TT (2 * i) + (4 * NN (2 * i) + 1) + (4 * NN (2 * i + 1) + 1) := rfl
    rw [h1, NN_even, NN_odd, pow_succ]
    omega

/-- A power of `b` between `M` and `b * M`. -/
theorem exists_pow (b M : ℕ) (hb : 2 ≤ b) (hM : 1 ≤ M) : ∃ e, M < b ^ e ∧ b ^ e ≤ b * M := by
  refine ⟨Nat.log b M + 1, Nat.lt_pow_succ_log_self hb M, ?_⟩
  rw [pow_succ, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self b (by omega))

theorem four_pow (e : ℕ) : 4 ^ e = 2 ^ e * 2 ^ e := by
  rw [← Nat.mul_pow]

/-- **The recursion**: a stage with `N ≥ k` halves `a` up to the searches that ran out of time, so `a = 0`
at the start of a stage that begins by round `4096 k² (D + 2)`. -/
theorem halving {a : ℕ → ℕ} {k D : ℕ} (hk : 1 ≤ k) (ha : ∀ j, a j ≤ k)
    (h : ∀ j, k ≤ NN j → ∃ u, 2 * a (j + 1) ≤ a j + u ∧
      ∀ w, w * (D + 2) * w < NN j → u * w ≤ k) :
    ∃ J, a J = 0 ∧ TT J ≤ 4096 * (k ^ 2 * (D + 2)) := by
  obtain ⟨d, d1, d2⟩ := exists_pow 4 (D + 2) (by norm_num) (by omega)
  obtain ⟨κ, κ1, κ2⟩ := exists_pow 4 k (by norm_num) hk
  obtain ⟨E, E1, E2⟩ := exists_pow 2 (8 * k) (by norm_num) (by omega)
  have hd1 : 1 ≤ 4 ^ d := Nat.one_le_pow _ _ (by norm_num)
  have hκE : κ ≤ E := by
    by_contra hlt
    have h1 : 2 ^ E ≤ 2 ^ κ := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ κ ≤ 4 ^ κ := Nat.pow_le_pow_left (by norm_num) κ
    omega
  have key : ∀ e, κ ≤ e → a (2 * (d + e)) * 4 ^ e ≤ k * 4 ^ κ + 3 * k * 2 ^ e := by
    intro e he
    induction e, he using Nat.le_induction with
    | base => exact (Nat.mul_le_mul_right _ (ha _)).trans (Nat.le_add_right _ _)
    | succ e he ih =>
      have hNN : 4 ^ (d + e) = 4 ^ d * (2 ^ e * 2 ^ e) := by rw [pow_add, four_pow e]
      have h4e : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by norm_num)
      have hkN : k ≤ 4 ^ (d + e) := by
        have h1 : 4 ^ κ ≤ 4 ^ (d + e) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hw : 2 ^ e * (D + 2) * 2 ^ e < 4 ^ (d + e) := by
        rw [hNN, show 2 ^ e * (D + 2) * 2 ^ e = (D + 2) * (2 ^ e * 2 ^ e) by ring]
        exact Nat.mul_lt_mul_of_pos_right d1 (by positivity)
      obtain ⟨u, u1, u2⟩ := h (2 * (d + e)) (by rw [NN_even]; exact hkN)
      obtain ⟨u', u3, u4⟩ := h (2 * (d + e) + 1) (by rw [NN_odd]; exact hkN)
      have u2 := u2 _ (by rw [NN_even]; exact hw)
      have u4 := u4 _ (by rw [NN_odd]; exact hw)
      have hidx : 2 * (d + (e + 1)) = 2 * (d + e) + 1 + 1 := by ring
      rw [hidx]
      set b' := a (2 * (d + e) + 1 + 1)
      set b := a (2 * (d + e))
      have h5 : 4 * b' ≤ b + u + 2 * u' := by omega
      have h6 : (4 * b') * 4 ^ e ≤ (b + u + 2 * u') * 4 ^ e := Nat.mul_le_mul_right _ h5
      have h7 : u * 4 ^ e ≤ k * 2 ^ e := by
        rw [four_pow, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ u2
      have h8 : u' * 4 ^ e ≤ k * 2 ^ e := by
        rw [four_pow, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ u4
      calc b' * 4 ^ (e + 1) = (4 * b') * 4 ^ e := by ring
        _ ≤ (b + u + 2 * u') * 4 ^ e := h6
        _ = b * 4 ^ e + u * 4 ^ e + 2 * (u' * 4 ^ e) := by ring
        _ ≤ (k * 4 ^ κ + 3 * k * 2 ^ e) + k * 2 ^ e + 2 * (k * 2 ^ e) := by omega
        _ = k * 4 ^ κ + 3 * k * 2 ^ (e + 1) := by ring
  refine ⟨2 * (d + E), ?_, ?_⟩
  · have h1 := key E hκE
    by_contra hne
    have h2 : 4 ^ E ≤ a (2 * (d + E)) * 4 ^ E := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hne)
    have h3 : k * 4 ^ κ ≤ k * (4 * k) := Nat.mul_le_mul_left _ κ2
    have h4 : 8 * k * 2 ^ E ≤ 4 ^ E := by
      rw [four_pow]; exact Nat.mul_le_mul_right _ E1.le
    have h5 : k * (8 * k) ≤ k * 2 ^ E := Nat.mul_le_mul_left _ E1.le
    have h6 : 1 ≤ k * k := Nat.mul_pos hk hk
    nlinarith
  · refine (TT_le _).trans ?_
    have h1 : 4 ^ E ≤ (2 * (8 * k)) * (2 * (8 * k)) := by
      rw [four_pow]; exact Nat.mul_le_mul E2 E2
    calc 4 * 4 ^ (d + E) = 4 * (4 ^ d * 4 ^ E) := by rw [pow_add]
      _ ≤ 4 * ((4 * (D + 2)) * ((2 * (8 * k)) * (2 * (8 * k)))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul d2 h1)
      _ = 4096 * (k ^ 2 * (D + 2)) := by ring

/-! ## The run -/

theorem tr_add (w : DInstance) (T : ℕ) : ∀ s, tr w (T + s) = (nx w.G w.labels)^[s] (tr w T)
  | 0 => rfl
  | s + 1 => by
    rw [Function.iterate_succ_apply', ← tr_add w T s]
    rfl

/-- **The robots are on distinct nodes by round `4096 k² (Δ_out + 2)`.** -/
theorem stage_dispersed {w : DInstance} (hw : InstanceOk w) :
    ∃ T ≤ 4096 * (w.team ^ 2 * (w.G.maxOut + 2)),
      Function.Injective fun i => (tr w T i).1 := by
  classical
  obtain ⟨hsc, hkn, hl, -⟩ := hw
  have hk := w.hteam
  let i₀ : Fin w.team := ⟨0, hk⟩
  have hD : ∀ v, w.G.deg v ≤ w.G.maxOut := fun v =>
    Finset.le_sup (f := w.G.deg) (Finset.mem_univ v)
  have hrun : ∀ j, tr w (TT (j + 1)) = (nx w.G w.labels)^[4 * NN j + 1] (tr w (TT j)) :=
    fun j => tr_add w _ _
  have hst : ∀ j, RF (tr w (TT j)) j 0 ∧
      ∀ i mk r g, (tr w (TT j) i).2 = .S mk r g → mk ≤ j := by
    intro j
    induction j with
    | zero =>
      refine ⟨⟨fun i _ hi => absurd hi St.not_isS_U, fun i j' τ' r t m mx al h => ?_⟩,
        fun i mk r g h => ?_⟩
      · have h' : St.U 0 0 0 0 0 0 false = St.U j' τ' r t m mx al := h
        injection h' with e1 e2
        exact ⟨e1.symm, e2.symm⟩
      · have h' : St.U 0 0 0 0 0 0 false = St.S mk r g := h
        cases h'
    | succ j ih =>
      have := stage hl hsc hkn (w.start i₀) i₀ hD ih.1 ih.2
      rw [hrun]
      exact ⟨this.1, this.2.1⟩
  obtain ⟨J, h1, h2⟩ := halving (a := fun j => (multi (tr w (TT j))).card) (D := w.G.maxOut) hk
    (fun j => multi_card_le _) (fun j hj => by
      obtain ⟨u, h3, h4⟩ := (stage hl hsc hkn (w.start i₀) i₀ hD (hst j).1 (hst j).2).2.2 hj
      rw [← hrun] at h3
      exact ⟨u, h3, h4⟩)
  refine ⟨TT J, h2, fun i i' he => ?_⟩
  by_contra hne
  have h3 : (tr w (TT J) i).1 ∈ multi (tr w (TT J)) := by
    simp only [multi, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨i, i', hne, rfl, he.symm⟩
  rw [Finset.card_eq_zero.1 h1] at h3
  exact absurd h3 (Finset.notMem_empty _)

/-- **The time of the program.** -/
theorem stage_time {w : DInstance} (hop : Bool) (hw : InstanceOk w) :
    DTimeBound hop prog w (4096 * (w.team ^ 2 * (w.G.maxOut + 2))) := by
  obtain ⟨T, hT, hinj⟩ := stage_dispersed hw
  obtain ⟨h1, h2⟩ := tr_static w hinj
  refine ⟨T, hT, ?_, fun t' ht' i => ?_⟩
  · rw [run_eq]; exact hinj
  · rw [run_eq, run_eq]
    show (tr w t' i).1 = (tr w T i).1
    rcases Nat.eq_or_lt_of_le ht' with rfl | hlt
    · rfl
    · obtain ⟨s, rfl⟩ : ∃ s, t' = T + 1 + s := ⟨t' - (T + 1), by omega⟩
      rw [h1 s]; exact h2 i

/-- The registers of the program in every round. -/
theorem stage_mem {w : DInstance} (hop : Bool) (hw : InstanceOk w) :
    MemBound hop prog w (16 * (3 * Nat.log2 (w.team + w.G.maxOut) + 17)) := by
  obtain ⟨T, hT, hinj⟩ := stage_dispersed hw
  obtain ⟨h1, -⟩ := tr_static w hinj
  obtain ⟨-, -, -, hlab⟩ := hw
  have hk := w.hteam
  have hD : ∀ v, w.G.deg v ≤ w.G.maxOut := fun v =>
    Finset.le_sup (f := w.G.deg) (Finset.mem_univ v)
  set k := w.team
  set D := w.G.maxOut
  set L := Nat.log2 (k + D) with hL
  have hX : k + D < 2 ^ (L + 1) := Nat.lt_log2_self
  set X := 2 ^ (L + 1) with hXdef
  have hsmall : k + k ^ 2 + D + (T + 1) < 2 ^ (3 * L + 17) := by
    have e1 : 2 ^ (3 * L + 17) = 16384 * X ^ 3 := by
      rw [hXdef, ← pow_mul, show 3 * L + 17 = 14 + (L + 1) * 3 by ring, pow_add]
      norm_num
    have hX2 : 2 ≤ X := by
      rw [hXdef, pow_succ]
      have : 1 ≤ 2 ^ L := Nat.one_le_pow _ _ (by norm_num)
      omega
    have hkX : k ≤ X := by omega
    have hDX : D + 2 ≤ 2 * X := by omega
    have a1 : k ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hkX 2
    have a2 : k ^ 2 * (D + 2) ≤ X ^ 2 * (2 * X) := Nat.mul_le_mul a1 hDX
    have a3 : X ^ 2 * (2 * X) = 2 * X ^ 3 := by ring
    have a4 : X ^ 2 ≤ X ^ 3 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have a5 : X ≤ X ^ 2 := by
      calc X = X ^ 1 := (pow_one X).symm
        _ ≤ X ^ 2 := Nat.pow_le_pow_right (by omega) (by norm_num)
    rw [e1]
    omega
  have hb : ∀ t i, Bdd (k + k ^ 2 + D + (T + 1)) (tr w t i).2 := by
    have h0 := bdd_tr w (B := k + k ^ 2 + D) (fun i => (hlab i).le.trans (show k + k ^ 2 ≤ k + k ^ 2 + D by omega))
      (fun v => (hD v).trans (by omega))
    intro t i
    rcases Nat.lt_or_ge t (T + 1) with hlt | hge
    · exact (h0 t i).mono (by omega)
    · obtain ⟨s, rfl⟩ : ∃ s, t = T + 1 + s := ⟨t - (T + 1), by omega⟩
      rw [h1 s]; exact h0 (T + 1) i
  intro t i
  rw [run_eq]
  exact Nat.size_le.2 (enc_lt (by omega) hsmall (hb t i))

/-- **The memory of the program.** -/
theorem stage_bits_le {w : DInstance} (hop : Bool) (hw : InstanceOk w) :
    dBits hop prog w ≤ 50 * Nat.log2 (w.team + w.G.maxOut) + 275 := by
  classical
  have hB := stage_mem hop hw
  set L := Nat.log2 (w.team + w.G.maxOut)
  have hfind : (if h : ∃ B, MemBound hop prog w B then Nat.find h else 0) ≤ 16 * (3 * L + 17) := by
    rw [dite_eq_left ⟨_, hB⟩]; exact Nat.find_min' _ hB
  have hid : Nat.clog 2 (w.team + w.team ^ 2) ≤ 2 * L + 3 := by
    have h1 := MobilityMatters.Common.clog_add_sq_le w.team
    have h2 : Nat.log2 w.team ≤ L := by
      simp only [L, Nat.log2_eq_log_two]; exact Nat.log_mono_right (by omega)
    omega
  unfold dBits
  omega

/-- `4096 k² (Δ_out + 2)` is `O(k² Δ_out)`: only the graph of one node has no arcs to leave by. -/
theorem time_bigO {w : DInstance} (hw : InstanceOk w) :
    4096 * (w.team ^ 2 * (w.G.maxOut + 2)) ≤ 12288 * (w.team ^ 2 * w.G.maxOut) + 12288 := by
  obtain ⟨hsc, hkn, -, -⟩ := hw
  have hk := w.hteam
  by_cases hn : 2 ≤ w.n
  · have h1 : 1 ≤ w.G.maxOut := (deg_pos hsc hn ⟨0, by omega⟩).trans
      (Finset.le_sup (f := w.G.deg) (Finset.mem_univ _))
    have h2 : w.team ^ 2 * (w.G.maxOut + 2) ≤ w.team ^ 2 * (3 * w.G.maxOut) :=
      Nat.mul_le_mul_left _ (by omega)
    have h3 : w.team ^ 2 * (3 * w.G.maxOut) = 3 * (w.team ^ 2 * w.G.maxOut) := by ring
    omega
  · have h1 : w.team = 1 := by omega
    rw [h1]
    omega

/-- **Row `directed_0`** ([Italiano2022Directed] Theorem 1(b)), exactly as generated and at its bound model:
`O(k² Δ_out)` rounds and `O(log (k + Δ_out))` bits at the same time, from every start, by our program. -/
theorem obligation_Italiano2022Directed_directed_0_directed :
    Claims.dispersion.obligation_Italiano2022Directed_directed_0_at_model := by
  refine ⟨prog, 0, ⟨cycleInst 1 le_rfl, cycleInst_ok 1 le_rfl, trivial⟩, trivial,
    ⟨275, fun w hw => ?_⟩, ⟨⟨12288, fun w hw => ?_⟩, fun w hw => ⟨_, stage_time _ hw.1⟩⟩,
    fun w hw => ⟨?_, _, stage_mem _ hw.1⟩⟩
  · change DInstance at w
    have h := stage_bits_le (w := w)
      MobilityMatters.Survey.Dispersion.Models.parts_directed.communication.hHop hw.1
    show dBits _ prog w ≤ 275 * Nat.log2 (w.team + w.G.maxOut) + 275
    omega
  · change DInstance at w
    show dTime _ prog w ≤ 12288 * (w.team ^ 2 * w.G.maxOut) + 12288
    exact (dTime_le (stage_time _ hw.1)).trans (time_bigO hw.1)
  · obtain ⟨t, -, ht⟩ := stage_time
      MobilityMatters.Survey.Dispersion.Models.parts_directed.communication.hHop hw.1
    exact ⟨t, ht⟩

end MobilityMatters.Survey.Dispersion.DirectedTime

#print axioms MobilityMatters.Survey.Dispersion.DirectedTime.stage_time
#print axioms MobilityMatters.Survey.Dispersion.DirectedTime.stage_bits_le
#print axioms MobilityMatters.Survey.Dispersion.DirectedTime.obligation_Italiano2022Directed_directed_0_directed

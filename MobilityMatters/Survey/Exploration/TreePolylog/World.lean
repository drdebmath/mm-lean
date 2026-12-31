module

public import MobilityMatters.Survey.Exploration.TreePolylog.Engine
public import MobilityMatters.Survey.Exploration.TreePolylog.Size
public import MobilityMatters.Survey.Exploration.TreePolylog.NBCount

@[expose] public section

/-!
# The run of the explorer on an instance

For an instance `w` (admitted or not) and a start `s`:

* `iter_wf`: every state of the run satisfies the field bounds `WFs n`;
* if some level is good at `s` (`halting case`), every state of the run has outer level and
  entries bounded by the first good level `K` (`halting_memP`), and `K ≤ log₂ n + 1`
  (`K_le_log`, by `sz_le_card`): the register has at most `C (log₂ n)² + C` bits
  (`size_halting`);
* on a tree some level is good (`good_of_tree`).
-/

namespace MobilityMatters.Survey.Exploration.TreePolylog

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents

attribute [local irreducible] regOf decReg mstep

section world

variable (w : GraphAgentInstance)

/-- Every node `v` of the instance `w` has degree at most `w.n`: the neighbours `w.G.nbr v` through
the ports `j < w.G.degree v` are pairwise distinct (`w.G.nbr_inj`), so they inject into `Fin w.n`.
Used in `rvAt_le_n` and `iter_wf`, and in `TreeLog/World.lean` (`halt_le_sq` and the field
bounds of the run there). -/
theorem deg_le_n (v : Fin w.n) : w.G.degree v ≤ w.n := by
  have hinj : Function.Injective
      (fun j : Fin (w.G.degree v) => w.G.nbr v ⟨j.val, lt_of_lt_of_le j.isLt (w.G.degree_le v)⟩) := by
    intro a b hab
    by_contra hne
    exact w.G.nbr_inj v _ _ a.isLt b.isLt
      (fun h => hne (Fin.ext (by simpa using congrArg Fin.val h))) hab
  simpa using Fintype.card_le_of_injective _ hinj

/-- The reverse port `rvAt w.G x q` read at node `x` through port `q` is at most `w.n`: a valid port
gives a reverse port below the neighbour's degree (`w.G.rev_valid`), which is at most `w.n` by
`deg_le_n`; an invalid port gives `0`. Used in `iter_wf` and in `TreeLog/World.lean`. -/
theorem rvAt_le_n (x : Fin w.n) (q : ℕ) : rvAt w.G x q ≤ w.n := by
  unfold rvAt
  split_ifs with hq
  · exact (le_of_lt (w.G.rev_valid x _ hq)).trans (deg_le_n w _)
  · exact Nat.zero_le _

/-- The port graph `w.G` has no self-loops: through every valid port `q < w.G.degree u` the neighbour
`w.G.nbr u q` differs from `u`, because it is adjacent to `u` in the simple graph `w.H`
(`w.compat`). This is the hypothesis of `sz_le_card` used in `K_le_log` and `good_of_tree`, and of
`halt_bound` in `TreeLog/World.lean` (`halt_le_sq`). -/
theorem noloop_w : ∀ u (q : Fin w.D), q.val < w.G.degree u → w.G.nbr u q ≠ u := by
  intro u q hq h
  have hadj : w.H.Adj u (w.G.nbr u q) := (w.compat _ _).2 ⟨q, hq, rfl⟩
  rw [h] at hadj
  exact w.H.ne_of_adj hadj rfl

/-- The initial state `st0` satisfies the field bounds `WFs w.n`. Starts `iter_wf` in
`size_halting`. -/
theorem st0_wf : WFs w.n st0 := ⟨fun _ => Nat.zero_le _, fun h => absurd rfl h, trivial, by simp [st0]⟩

/-- **Every state of the run satisfies the field bounds.** For every `j` and configuration `x` whose
state satisfies `WFs w.n`, the state after `j` activations of `Fs w.G` does too; by induction on
`j`, each step by `mstep_wf` with the degree bound `deg_le_n` and the reverse-port bound
`rvAt_le_n`. Used in `size_halting` from `st0_wf`. -/
theorem iter_wf : ∀ (j : ℕ) (x : Fin w.n × St), WFs w.n x.2 → WFs w.n ((Fs w.G)^[j] x).2 := by
  intro j
  induction j with
  | zero => intro x h; exact h
  | succ j ih =>
    intro x h
    rw [Function.iterate_succ_apply]
    apply ih
    rw [Fs_def]
    exact mstep_wf _ _ (deg_le_n w x.1) (rvAt_le_n w x.1) _ h

/-- The first good level. -/
theorem first_good {s : Fin w.n} (hg : ∃ k, 1 ≤ k ∧ good w.G s k) :
    ∃ K, 1 ≤ K ∧ good w.G s K ∧ ∀ k', 1 ≤ k' → k' < K → ¬ good w.G s k' := by
  classical
  refine ⟨Nat.find hg, (Nat.find_spec hg).1, (Nat.find_spec hg).2, fun k' h1 h2 hk' => ?_⟩
  exact Nat.find_min hg h2 ⟨h1, hk'⟩

/-- **In the halting case every state has level and entries bounded by `K`.** -/
theorem halting_memP (s : Fin w.n) (K : ℕ) (hK : 1 ≤ K) (hgood : good w.G s K)
    (hng : ∀ k', 1 ≤ k' → k' < K → ¬ good w.G s k') :
    ∀ j, MemP K ((Fs w.G)^[j] (s, st0)) := by
  obtain ⟨m, hm, hP, -⟩ := run_halts (G := w.G) s K hK hgood hng
  have hfix : ∀ j, m ≤ j → (Fs w.G)^[j] (s, st0) = (s, hState K (w.G.degree s)) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact hm
    | succ j _ ih => rw [Function.iterate_succ_apply', ih, halt_fixed]
  intro j
  by_cases hj : j < m
  · exact hP j hj
  · rw [hfix j (by omega)]
    exact ⟨le_rfl, by simp [hState]⟩

/-- **The first good level is at most `log₂ n + 1`** (a finite branch has at most `n` walks). -/
theorem K_le_log (s : Fin w.n) (K : ℕ) (hK : 1 ≤ K) (hgood : good w.G s K)
    (hng : ∀ k', 1 ≤ k' → k' < K → ¬ good w.G s k') : K ≤ Nat.log2 w.n + 1 := by
  rcases Nat.lt_or_ge K 2 with h | h
  · omega
  have hn := hng (K - 1) (by omega) (by omega)
  simp only [good, not_forall] at hn
  obtain ⟨c, hc, hnone⟩ := hn
  have hval : val (G := w.G) (K - 1) s c = none := by
    cases hv : val (G := w.G) (K - 1) s c with
    | none => rfl
    | some v => rw [hv] at hnone; simp at hnone
  have hlow := (val_none_iff (G := w.G)).1 hval
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 (hgood c hc)
  have hsz := (val_some_iff (G := w.G)).1 hv
  have hle : v ≤ Fintype.card (Fin w.n) := sz_le_card (noloop_w w) hc hsz.1
  rw [Fintype.card_fin] at hle
  rw [hsz.1] at hlow
  have h2 : 2 ^ (K - 1) ≤ w.n := by
    have : ((2 ^ (K - 1) : ℕ) : ℕ∞) ≤ (v : ℕ∞) := by push_cast; exact hlow
    exact (ENat.natCast_le_natCast.1 this).trans hle
  have hn0 : w.n ≠ 0 := by have := Nat.one_le_two_pow (n := K - 1); omega
  have := (Nat.le_log2 hn0).2 h2
  omega

/-- The constant of the bound. -/
def Cst : ℕ := 10000

/-- For `1 ≤ n`, the bound `Mbnd n K` on the numbers of a frame code has at most
`Nat.log2 n + K + 6` bits. Used in `size_halting` to turn the register bound of
`size_regOf_le` into `Cst * (log₂ n)² + Cst`. -/
theorem size_M_le (n K : ℕ) (hn : 1 ≤ n) :
    Nat.size (Mbnd n K) ≤ Nat.log2 n + K + 6 := by
  rw [Nat.size_le]
  unfold Mbnd
  set L := Nat.log2 n
  have hnL : n < 2 ^ (L + 1) := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
    have hL : L = Nat.log 2 n := Nat.log2_eq_log_two
    rw [hL]; exact this
  have h1 : n + 2 ≤ 2 ^ (L + 2) := by
    have : 2 ≤ 2 ^ (L + 1) := by
      have := Nat.one_le_two_pow (n := L); rw [pow_succ]; omega
    rw [pow_succ]; omega
  have h2 : (n + 2) * 2 ^ K ≤ 2 ^ (L + K + 2) := by
    calc (n + 2) * 2 ^ K ≤ 2 ^ (L + 2) * 2 ^ K := Nat.mul_le_mul_right _ h1
      _ = 2 ^ (L + K + 2) := by rw [← pow_add]; ring_nf
  have h3 : 2 * K + 10 < 2 ^ (L + K + 5) := by
    have hK : K < 2 ^ K := Nat.lt_two_pow_self
    have : 2 ^ (K + 4) ≤ 2 ^ (L + K + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ (K + 4) = 16 * 2 ^ K := by rw [pow_add]; ring
    have := Nat.one_le_two_pow (n := K)
    omega
  have h4 : 2 ^ (L + K + 2) ≤ 2 ^ (L + K + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h5 : 2 ^ (L + K + 6) = 2 * 2 ^ (L + K + 5) := by rw [pow_succ]; ring
  omega

/-- **The register bound in the halting case.** -/
theorem size_halting (s : Fin w.n) (K : ℕ) (hK : 1 ≤ K) (hgood : good w.G s K)
    (hng : ∀ k', 1 ≤ k' → k' < K → ¬ good w.G s k') (j : ℕ) :
    Nat.size (regOf ((Fs w.G)^[j] (s, st0)).2) ≤ Cst * Nat.log2 w.n ^ 2 + Cst := by
  have hmem := halting_memP w s K hK hgood hng j
  have hwf := iter_wf w j (s, st0) (st0_wf w)
  have hb := size_regOf_le w.n K _ hwf hmem.1 hmem.2
  have hKL := K_le_log w s K hK hgood hng
  have hn : 1 ≤ w.n := Nat.one_le_iff_ne_zero.2 (fun h => by exact (h ▸ s).elim0)
  have hM := size_M_le w.n K hn
  set L := Nat.log2 w.n
  set sM := Nat.size (Mbnd w.n K)
  have hA : 21 + 20 * K ≤ 41 + 20 * L := by omega
  have hW : 21 + 20 * K + sM + 1 ≤ 49 + 22 * L := by omega
  refine hb.trans ?_
  calc 2 * ((21 + 20 * K + sM + 1) * (21 + 20 * K)) +
        4 * ((21 + 20 * K + sM + 1) + (21 + 20 * K)) + 8
      ≤ 2 * ((49 + 22 * L) * (41 + 20 * L)) + 4 * ((49 + 22 * L) + (41 + 20 * L)) + 8 := by
        gcongr
    _ ≤ Cst * L ^ 2 + Cst := by
        unfold Cst
        nlinarith [sq_nonneg (L - 1), Nat.zero_le L]

/-- **On a tree some level is good.** -/
theorem good_of_tree (htree : w.H.IsTree) (s : Fin w.n) : ∃ k, 1 ≤ k ∧ good w.G s k := by
  refine ⟨w.n + 1, by omega, fun c hc => ?_⟩
  have hfin := sz_ne_top_of_tree htree w.compat s c hc
  obtain ⟨v, hv⟩ := ENat.ne_top_iff_exists.1 hfin
  have hle : v ≤ Fintype.card (Fin w.n) := sz_le_card (noloop_w w) hc hv.symm
  rw [Fintype.card_fin] at hle
  have : v < 2 ^ (w.n + 1) := by
    have := Nat.lt_two_pow_self (n := w.n + 1); omega
  rw [Option.isSome_iff_exists]
  exact ⟨v, (val_some_iff (G := w.G)).2 ⟨hv.symm, this⟩⟩

end world

end MobilityMatters.Survey.Exploration.TreePolylog

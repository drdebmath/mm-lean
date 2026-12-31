module

public import MobilityMatters.Survey.Exploration.TreeLog.Engine
public import MobilityMatters.Survey.Exploration.TreePolylog.World

@[expose] public section

/-!
# The run of the explorer on an instance

For an instance `w` (admitted or not) and a start `s`:

* every state of the run keeps the bounds `Bnd n` (`iterL_bnd`) and its level never decreases;
* if `deg s = 0`, the agent halts at once; if some level passes, every state of the run has
  level at most the first passing level `Q ≤ 2n² + 1` (`halt_bound`), so the register has at
  most `CL · log₂ n + CL` bits (`size_halting`);
* if no level passes, the levels are unbounded (`run_unbounded`).
-/

namespace MobilityMatters.Survey.Exploration.TreeLog

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Exploration.TreePolylog
open Function

attribute [local irreducible] regL decL lstep vcode Lc

/-- The constant of the bound. -/
noncomputable def CL : ℕ := 92 * Nat.size (Lc + 20) + 2000

/-- The bit-size of a product is at most the sum of the bit-sizes of the factors: `size (a * b) ≤ size a + size b`. -/
theorem size_mul_le (a b : ℕ) : Nat.size (a * b) ≤ Nat.size a + Nat.size b := by
  rw [Nat.size_le, pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self _) (Nat.lt_size_self _)

/-- The bit-size of `n` is at most `log₂ n + 1`. -/
theorem size_le_log (n : ℕ) : Nat.size n ≤ Nat.log2 n + 1 := by
  rw [Nat.size_le]
  have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) n
  have hL : Nat.log2 n = Nat.log 2 n := Nat.log2_eq_log_two
  rw [hL]; exact this

/-- The number `44` has bit-size `6` (closed by `decide`). -/
theorem size44 : Nat.size 44 = 6 := by decide

/-- **The size of the register** of a bounded state. -/
theorem size_regL_le (N : ℕ) (S : LSt) (h : Bnd N S) :
    Nat.size (regL S) ≤ 92 * Nat.size (capq S.q + N + Lc + 3) + 828 := by
  have hp := size_pack_le (lcode S)
  have hw := wd_le (lcode S) _ (lcode_le N S h)
  rw [lcode_length] at hp hw
  rw [size44] at hw
  unfold regL
  nlinarith

section world

variable (w : GraphAgentInstance)

/-- The initial state `lst0` satisfies the bounds `Bnd N` for every `N`. -/
theorem lst0_bnd (N : ℕ) : Bnd N lst0 := by
  refine ⟨by simp [lst0], by simp [lst0], fun y => by simp [lst0], ?_⟩
  simp [lst0, f0]

/-- If `1 ≤ w.n` and a state satisfies `Bnd w.n`, then every state reached by iterating the round map `Fl w.G` from it also satisfies `Bnd w.n`. -/
theorem iterL_bnd (hn : 1 ≤ w.n) : ∀ (j : ℕ) (x : Fin w.n × LSt), Bnd w.n x.2 →
    Bnd w.n ((Fl w.G)^[j] x).2 := by
  intro j
  induction j with
  | zero => intro x h; exact h
  | succ j ih =>
    intro x h
    rw [iterate_succ_apply]
    apply ih
    rw [Fl_def]
    exact bnd_step w.n hn _ (deg_le_n w x.1) _ (rvAt_le_n w x.1) _ h

/-- Along the run of `Fl w.G`, the level `q` of the state never decreases: the level after `j` rounds is at least the starting level. -/
theorem iterL_q_mono (x : Fin w.n × LSt) : ∀ j, x.2.q ≤ ((Fl w.G)^[j] x).2.q := by
  intro j
  induction j generalizing x with
  | zero => exact le_rfl
  | succ j ih =>
    rw [iterate_succ_apply]
    refine le_trans ?_ (ih _)
    rw [Fl_def]
    exact q_step _ _ _

theorem iterL_q_mono' (x : Fin w.n × LSt) {j j' : ℕ} (h : j ≤ j') :
    ((Fl w.G)^[j] x).2.q ≤ ((Fl w.G)^[j'] x).2.q := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, iterate_add_apply]
  exact iterL_q_mono w _ d

/-- The first passing level. -/
theorem first_pass {s : Fin w.n} (h0 : 0 < w.G.degree s) (hg : ∃ q, 1 ≤ q ∧ Pass w.G s h0 q) :
    ∃ Q, 1 ≤ Q ∧ Pass w.G s h0 Q ∧ ∀ q', 1 ≤ q' → q' < Q → ¬ Pass w.G s h0 q' := by
  classical
  refine ⟨Nat.find hg, (Nat.find_spec hg).1, (Nat.find_spec hg).2, fun q' h1 h2 hq' => ?_⟩
  exact Nat.find_min hg h2 ⟨h1, hq'⟩

/-- **In the halting case every state has level at most `Q`.** -/
theorem halting_q (s : Fin w.n) (h0 : 0 < w.G.degree s) (Q : ℕ) (hQ : 1 ≤ Q)
    (hP : Pass w.G s h0 Q) (hng : ∀ q', 1 ≤ q' → q' < Q → ¬ Pass w.G s h0 q') :
    ∀ j, ((Fl w.G)^[j] (s, lst0)).2.q ≤ Q := by
  obtain ⟨m, st, hm, -⟩ := run_halts s h0 Q hQ hP hng
  have hfix : ∀ j, m ≤ j → (Fl w.G)^[j] (s, lst0) = (s, ⟨3, Q, Lc, st, f0⟩) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact hm
    | succ j _ ih => rw [iterate_succ_apply', ih, halt_fixed _ _ rfl]
  intro j
  rcases Nat.le_total j m with h | h
  · have := iterL_q_mono' w (s, lst0) h
    rw [hm] at this; exact this
  · rw [hfix j h]

/-- If a level `Q ≥ 1` passes from a start `s` of positive degree, then `Q ≤ 2 * n ^ 2 + 1`, where `n = w.n`. -/
theorem halt_le_sq (s : Fin w.n) (h0 : 0 < w.G.degree s) (Q : ℕ) (hQ : 1 ≤ Q)
    (hP : Pass w.G s h0 Q) : Q ≤ 2 * w.n ^ 2 + 1 := by
  have h := halt_bound (noloop_w w) s h0 Q hQ hP
  rw [Fintype.card_fin] at h
  have hd := deg_le_n w s
  nlinarith

/-- **The register bound when the size of the bounded states is known.** -/
theorem size_of_q (hn : 1 ≤ w.n) (S : LSt) (hS : Bnd w.n S) (hq : S.q ≤ 2 * w.n ^ 2 + 1) :
    Nat.size (regL S) ≤ CL * Nat.log2 w.n + CL := by
  have h1 := size_regL_le w.n S hS
  have h2 : capq S.q + w.n + Lc + 3 ≤ (Lc + 20) * w.n ^ 2 := by
    unfold capq
    have : w.n ≤ w.n ^ 2 := by nlinarith
    have : 1 ≤ w.n ^ 2 := by nlinarith
    nlinarith
  have h3 : Nat.size (capq S.q + w.n + Lc + 3) ≤ Nat.size (Lc + 20) + 2 * (Nat.log2 w.n + 1) := by
    refine (Nat.size_le_size h2).trans ((size_mul_le _ _).trans ?_)
    have := size_mul_le w.n w.n
    rw [← pow_two] at this
    have := size_le_log w.n
    omega
  unfold CL
  set L := Nat.log2 w.n
  set z := Nat.size (Lc + 20)
  nlinarith

/-- **The register bound in the halting case.** -/
theorem size_halting (s : Fin w.n) (h0 : 0 < w.G.degree s) (Q : ℕ) (hQ : 1 ≤ Q)
    (hP : Pass w.G s h0 Q) (hng : ∀ q', 1 ≤ q' → q' < Q → ¬ Pass w.G s h0 q') (j : ℕ) :
    Nat.size (regL ((Fl w.G)^[j] (s, lst0)).2) ≤ CL * Nat.log2 w.n + CL := by
  have hn : 1 ≤ w.n := Nat.one_le_iff_ne_zero.2 (fun h => by exact (h ▸ s).elim0)
  refine size_of_q w hn _ (iterL_bnd w hn j _ (lst0_bnd _)) ?_
  exact (halting_q w s h0 Q hQ hP hng j).trans (halt_le_sq w s h0 Q hQ hP)

/-- **A start of degree `0`**: the agent halts at once. -/
theorem deg0_run (s : Fin w.n) (h0 : w.G.degree s = 0) :
    ∀ j, 1 ≤ j → (Fl w.G)^[j] (s, lst0) = (s, { lst0 with mode := 3 }) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => exact init_step0 s h0
  | succ j _ ih => rw [iterate_succ_apply', ih, halt_fixed _ _ rfl]

/-- From a start `s` of degree `0`, at every round `j` the register has bit-size at most `CL * log₂ n + CL`. -/
theorem size_deg0 (s : Fin w.n) (h0 : w.G.degree s = 0) (j : ℕ) :
    Nat.size (regL ((Fl w.G)^[j] (s, lst0)).2) ≤ CL * Nat.log2 w.n + CL := by
  have hn : 1 ≤ w.n := Nat.one_le_iff_ne_zero.2 (fun h => by exact (h ▸ s).elim0)
  refine size_of_q w hn _ (iterL_bnd w hn j _ (lst0_bnd _)) ?_
  rcases j with _ | j
  · show lst0.q ≤ _; simp [lst0]
  · rw [deg0_run w s h0 (j + 1) (by omega)]; simp [lst0]

/-- **On a tree the tour length passes.** -/
theorem pass_of_tree (htree : w.H.IsTree) (s : Fin w.n) (h0 : 0 < w.G.degree s) :
    ∃ q, 1 ≤ q ∧ Pass w.G s h0 q :=
  ⟨tourLen s h0, tourLen_pos s h0, (pass_iff s h0 _).2 (checks_muO s h0 htree w.compat)⟩

end world

end MobilityMatters.Survey.Exploration.TreeLog

module

public import MobilityMatters.Survey.Exploration.TreeLog.Machine

@[expose] public section

/-!
# The run of the machine

From the start `(s, lst0)`: the levels `q = 1, 2, …` run `VERIFY(q)` in turn (`run_levels`); at
the first level `Q` that passes, the agent sweeps the tour for `Q` steps and halts at `s`
(`run_halts`).  A level passes exactly when the oracle's pairing passes the checks
(`verify_spec`, `allOk_iff`, `checksA_iff`); then, on **any** port graph, `Q ≤ 2 n deg s + 1`
(`halt_bound`, by `sound`), and the sweep visits every node of every branch at `s`.  On a tree
the level `L` passes (`checks_muO`).
-/

namespace MobilityMatters.Survey.Exploration.TreeLog

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Exploration.ChooseNextTree
open MobilityMatters.Survey.Exploration.TreePolylog
open Function

section run

variable {V : Type*} {D : ℕ} {G : PortGraph V D}

/-- The port read at time `i` through the oracle answers `ansG G δ` is the port `pd G δ i` of the walk
from the dart `δ`, as a natural number.  Used to rewrite `Pv` into `pd` in `checksA_iff`. -/
theorem Pv_ansG (δ : Dart G) (i : ℕ) : Pv (ansG G δ) i = (pd G δ i).val := rfl

/-- For `1 ≤ k`, the port entered at time `k`, read through the answers `ansG G δ` with `Av`, is
`(ar G δ k).val`.  Used with `Pv_ansG` to translate `ChecksA` into `Checks` in `checksA_iff`. -/
theorem Av_ansG (δ : Dart G) (k : ℕ) (hk : 1 ≤ k) : Av (ansG G δ) k = (ar G δ k).val := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  rw [ar_val_eq]; rfl

/-- **The checks through the answers are the checks.** -/
theorem checksA_iff (δ : Dart G) (q : ℕ) (μ : ℕ → ℕ) : ChecksA (ansG G δ) q μ ↔ Checks G δ q μ := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, fun k hk hkq h => ?_, fun k c hk hc hE h => ?_, fun c h1 h2 h3 hN => ?_, h5⟩
    · rw [← Pv_ansG, ← Av_ansG δ k hk]; exact h2 k hk hkq h
    · rw [← Pv_ansG, ← Av_ansG δ k hk]; exact h3 k c hk hc hE h
    · rw [← Pv_ansG]; exact h4 c h1 h2 h3 hN
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, fun k hk hkq h => ?_, fun k c hk hc hE h => ?_, fun c h1 h2 h3 hN => ?_, h5⟩
    · rw [Pv_ansG, Av_ansG δ k hk]; exact h2 k hk hkq h
    · rw [Pv_ansG, Av_ansG δ k hk]; exact h3 k c hk hc hE h
    · rw [Pv_ansG]; exact h4 c h1 h2 h3 hN

/-- A level passes. -/
def Pass (G : PortGraph V D) (s : V) (h0 : 0 < G.degree s) (q : ℕ) : Prop :=
  AllOk (ansG G (dart0 s h0)) q

/-- Level `q` passes (`Pass G s h0 q`) exactly when the graph-level `Checks` hold for the dart
`dart0 s h0` with the oracle pairing `muO (ansG G (dart0 s h0)) q`.  It combines `allOk_iff` with
`checksA_iff`, and is used in `halt_bound`, `Rows` (to feed `sound`) and `World` (with `checks_muO`). -/
theorem pass_iff (s : V) (h0 : 0 < G.degree s) (q : ℕ) :
    Pass G s h0 q ↔ Checks G (dart0 s h0) q (muO (ansG G (dart0 s h0)) q) := by
  unfold Pass; rw [allOk_iff, checksA_iff]

/-- **The levels.** -/
theorem run_levels (s : V) (h0 : 0 < G.degree s) : ∀ q, 1 ≤ q →
    (∀ q', 1 ≤ q' → q' < q → ¬ Pass G s h0 q') →
    ∃ j st, (Fl G)^[j] (s, lst0) = (s, rs q 0 st) := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => intro _; exact ⟨1, fun _ => 0, init_step s h0⟩
  | succ q hq ih =>
    intro hng
    obtain ⟨j, st, hj⟩ := ih (fun q' h1 h2 => hng q' h1 (by omega))
    obtain ⟨j2, h2⟩ := verify_run s h0 q st
    have hb : eval (ansG G (dart0 s h0)) q verifyC st vBad ≠ 0 := by
      rw [Ne, verify_spec]; exact hng q hq (by omega)
    refine ⟨(1 + j2) + j, eval (ansG G (dart0 s h0)) q verifyC st, ?_⟩
    rw [iterate_add_apply, hj, iterate_add_apply, h2, iterate_one, end_fail _ _ _ hb]

/-- **The halting run.** -/
theorem run_halts (s : V) (h0 : 0 < G.degree s) (Q : ℕ) (hQ : 1 ≤ Q) (hP : Pass G s h0 Q)
    (hng : ∀ q', 1 ≤ q' → q' < Q → ¬ Pass G s h0 q') :
    ∃ m st, (Fl G)^[m] (s, lst0) = (s, ⟨3, Q, Lc, st, f0⟩) ∧
      ∀ i ≤ Q, ∃ t, ((Fl G)^[t] (s, lst0)).1 = nd G (dart0 s h0) i := by
  obtain ⟨j, st, hj⟩ := run_levels s h0 Q hQ hng
  obtain ⟨j2, h2⟩ := verify_run s h0 Q st
  have hb : eval (ansG G (dart0 s h0)) Q verifyC st vBad = 0 := (verify_spec _ _ _).2 hP
  obtain ⟨j3, h3, hv⟩ := end_sweep s h0 Q _ hb
  refine ⟨(j3 + j2) + j, eval (ansG G (dart0 s h0)) Q verifyC st, ?_, fun i hi => ?_⟩
  · rw [iterate_add_apply, hj, iterate_add_apply, h2, h3]
  · obtain ⟨t, ht⟩ := hv i hi
    refine ⟨(t + j2) + j, ?_⟩
    rw [iterate_add_apply, hj, iterate_add_apply, h2, ht]

/-- **Without a passing level, every level is reached.** -/
theorem run_unbounded (s : V) (h0 : 0 < G.degree s) (hng : ∀ q, 1 ≤ q → ¬ Pass G s h0 q)
    (N : ℕ) (hN : 1 ≤ N) : ∃ j st, (Fl G)^[j] (s, lst0) = (s, rs N 0 st) :=
  run_levels s h0 N hN (fun q' h1 _ => hng q' h1)

variable [Fintype V] [DecidableEq V]

/-- **The halting level is small**, on any port graph without loops. -/
theorem halt_bound (noloop : ∀ u (c : Fin D), c.val < G.degree u → G.nbr u c ≠ u)
    (s : V) (h0 : 0 < G.degree s) (Q : ℕ) (hQ : 1 ≤ Q) (hP : Pass G s h0 Q) :
    Q ≤ 2 * (G.degree s * Fintype.card V) + 1 := by
  rw [pass_iff] at hP
  obtain ⟨hsum, -⟩ := sound s h0 Q hQ _ hP
  have hterm : ∀ t ∈ Finset.range (G.degree s), szP G s t ≤ (Fintype.card V : ℕ∞) := by
    intro t ht
    have hle : szP G s t ≤ ((Q / 2 : ℕ) : ℕ∞) := by
      rw [hsum]; exact Finset.single_le_sum (fun i _ => zero_le) ht
    have hne : szP G s t ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hle
    have htd : t < G.degree s := Finset.mem_range.1 ht
    unfold szP at hne ⊢
    rw [dif_pos htd] at hne ⊢
    obtain ⟨v, hv⟩ := ENat.ne_top_iff_exists.1 hne
    rw [← hv]
    exact ENat.natCast_le_natCast.2 (sz_le_card noloop htd hv.symm)
  have hs : ((Q / 2 : ℕ) : ℕ∞) ≤ ((G.degree s * Fintype.card V : ℕ) : ℕ∞) := by
    rw [hsum]
    calc ∑ t ∈ Finset.range (G.degree s), szP G s t
        ≤ ∑ t ∈ Finset.range (G.degree s), (Fintype.card V : ℕ∞) := Finset.sum_le_sum hterm
      _ = ((G.degree s * Fintype.card V : ℕ) : ℕ∞) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have := ENat.natCast_le_natCast.1 hs
  omega

end run

end MobilityMatters.Survey.Exploration.TreeLog

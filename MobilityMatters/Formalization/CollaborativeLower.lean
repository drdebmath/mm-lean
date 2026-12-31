module

public import MobilityMatters.Formalization.CollaborativeBounds

@[expose] public section

/-!
# Lower-bound shapes of collaborative exploration (task #53, 16 Nov 2026)

New, additive module (APPROVAL #53, notes of 16 Nov 2026). It adds the proposition shapes that the
survey's lower bounds of `collaborative-exploration` need and that `CollaborativeBounds` does not
have; nothing in `CollaborativeBounds` changes.

| source | Lean shape | used by |
|---|---|---|
| [Disser2020General] Thm 2.1, p.4 | `TreeRevelationLower` | `tree_global`, lower bound 0 |
| [Disser2020General] Thm 2.5, p.5 | `DepthSquaredLower` | `tree_n_agents`, lower bound 0 |
| [Dereniowski2015Fast] Thm 4.1 (i), (ii), p.47 | `LargeTeamDepthLower` (with `MeasuresTree`) | `large_global`, `large_local`, lower bound 0 |
| [Dereniowski2015Fast] Thm 3.4, p.46 | `RoundUpperOn`, `LargeTeamClass` | `large_global`, `large_local`, optimality `time` |

The lower bound of `tree_async_global` ([Cosson2025Asynchronous] Thm 3.2) is the existing
`MoveRegretLower` and needs no new shape. All shapes are statements only.
-/

namespace MobilityMatters.Formalization.CollaborativeBounds

/-- The family's measures together with the class of **tree** instances. [Dereniowski2015Fast]
Thm 4.1 is about trees while the variants `large_global` and `large_local` admit arbitrary graphs:
an algorithm of the lower bound has to solve the admitted tree instances only, as in the paper
(requiring it to solve every graph would quantify over fewer algorithms). -/
structure MeasuresTree (M : Model) extends Measures M where
  /-- the instance's graph is a tree -/
  tree : M.World → Prop

/-- **Online-tree lower bound of [Disser2020General], Theorem 2.1, p.4**, for the exponent `κ`:
there are constants `C > 0` and `N0` such that for every `n ≥ N0` and every team
`1 ≤ k ≤ n log^κ n` there is a depth `D` (chosen before the strategy, as in the theorem) such that
every algorithm that solves all its admitted instances needs, on some admitted instance of size
`n`, team `k` and depth `D`, at least `(log k / log log k) (n/k + D) / C - 1` rounds. The quotient
is cross-multiplied, `n/k` is rounded up, the logarithms are `Nat.log2` (a base change is a
constant factor) and `log log k` is at least `1`. -/
def TreeRevelationLower (M : Model) (m : Measures M) (κ : ℕ) : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∃ N0 : ℕ, ∀ n k : ℕ, N0 ≤ n → 1 ≤ k → k ≤ n * (Nat.log2 n) ^ κ →
    ∃ D : ℕ, ∀ alg : M.Algo, (∀ w, M.admits alg w → M.Solves alg w) →
      ∃ w, M.admits alg w ∧ M.size w = n ∧ M.team w = k ∧ m.depth w = D ∧
        (¬ M.timeBounded alg w ∨
          Nat.log2 k * ((n + k - 1) / k + D) ≤
            C * max 1 (Nat.log2 (Nat.log2 k)) * M.time alg w + C)

/-- **Depth-squared lower bound of [Disser2020General], Theorem 2.5, p.5**: there is a depth
function `D` with `D n → ∞` (the theorem's `D = ω(1)`; it does not depend on the strategy) and an
`N0` such that for every `n ≥ N0` every algorithm that solves all its admitted instances needs at
least `D²/3` rounds on some admitted instance of size `n` and depth `D n`. The team `k = n` is the
model's (`team = k-eq-n`). -/
def DepthSquaredLower (M : Model) (m : Measures M) : Prop :=
  ∃ D : ℕ → ℕ, Filter.Tendsto D Filter.atTop Filter.atTop ∧ ∃ N0 : ℕ, ∀ n, N0 ≤ n →
    ∀ alg : M.Algo, (∀ w, M.admits alg w → M.Solves alg w) →
      ∃ w, M.admits alg w ∧ M.size w = n ∧ m.depth w = D n ∧
        (¬ M.timeBounded alg w ∨ m.depth w ^ 2 ≤ 3 * M.time alg w)

/-- **Large-team lower bound of [Dereniowski2015Fast], Theorem 4.1, p.47**, with leading factor
`1 + a/c` (`a = 1` for global communication, part (i); `a = 2` for local communication,
part (ii)), for teams of `⌈D n^c⌉` agents. For every increasing real `f` with `f → ∞` and
`log f(n) = o(log n)` there is a family of depths `D = Θ(f)` (fixed before the strategy) such that
for every `ε > 0` and every large `n`, every algorithm that solves its admitted tree instances
needs at least `(1 + a/c - ε) D` rounds on some admitted tree instance with `n` nodes, depth `D n`
and team `⌈D n^c⌉`.

Reading of the hypotheses on `f` (FOLLOW-UP #53, 16 Nov 2026):
* `f` is **real** (`ℕ → ℝ`), as in the theorem ("every increasing function f, such that
  log f(n) = o(log n)"), and "increasing" is read as `StrictMono`.  (With `f : ℕ → ℕ`, `StrictMono`
  forces `f n ≥ n`, so `log f(n) / log n ≥ 1` and no `f` met the hypotheses: the shape was vacuous.)
* `f → ∞` is the proof's "1/D = o(1) because f is increasing" (p.48), which uses `D → ∞`.  Without
  it the bound is false: for a bounded `f`, `D` is a constant `d`, and for `c ≥ d + 1` flooding
  (each node splits its agents among its children) explores every tree of height `d` in `d`
  rounds, below `(1 + a/c - ε) d`.
* `D = Θ(f)` is **eventual** (from some `N1` on): a real `StrictMono` `f` may be `≤ 0` for small `n`.
* `largeTeamDepthLower_hyp_satisfiable` shows that the hypotheses can be met (`f n = log (n + 2)`).
The `o(1)` is as `n → ∞`. -/
def LargeTeamDepthLower (M : Model) (m : MeasuresTree M) (a c : ℝ) : Prop :=
  ∀ f : ℕ → ℝ, StrictMono f → Filter.Tendsto f Filter.atTop Filter.atTop →
    Filter.Tendsto (fun n : ℕ => Real.log (f n) / Real.log n) Filter.atTop (nhds 0) →
    ∃ D : ℕ → ℕ, ∃ C : ℝ, 0 < C ∧ ∃ N1 : ℕ,
      (∀ n, N1 ≤ n → f n ≤ C * (D n : ℝ) ∧ (D n : ℝ) ≤ C * f n) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ n, N0 ≤ n →
        ∀ alg : M.Algo, (∀ w, M.admits alg w → m.tree w → M.Solves alg w) →
          ∃ w, M.admits alg w ∧ m.tree w ∧ M.size w = n ∧ m.depth w = D n ∧
            M.team w = ⌈(D n : ℝ) * (n : ℝ) ^ c⌉₊ ∧
            (¬ M.timeBounded alg w ∨ (1 + a / c - ε) * (D n : ℝ) ≤ (M.time alg w : ℝ))

/-- The instances with a team of at least `D n^c` agents ([Dereniowski2015Fast], Thm 3.4, p.46:
`k ≥ D n^c`), on every graph. -/
def LargeTeamClass (M : Model) (m : Measures M) (c : ℝ) : M.World → Prop :=
  fun w => (m.depth w : ℝ) * (M.size w : ℝ) ^ c ≤ (M.team w : ℝ)

/-- `RoundUpper` on a class `P` of instances: one algorithm, admitted on some instance of `P`,
solves every admitted instance of `P` within `C f + C` rounds. -/
def RoundUpperOn (M : Model) (P : M.World → Prop) (f : M.World → ℕ) : Prop :=
  ∃ a : M.Algo, (∃ w, M.admits a w ∧ P w) ∧ ∃ C : ℕ,
    ∀ w, M.admits a w → P w → M.Solves a w ∧ M.timeBounded a w ∧
      M.time a w ≤ C * f w + C

/-- **The hypotheses of `LargeTeamDepthLower` can be met** (FOLLOW-UP #53, 16 Nov 2026), so the
shape is not vacuous on that side: `f n = log (n + 2)` is strictly increasing, tends to infinity,
and `log f(n) / log n = log log (n + 2) / log n → 0`.  Proof: `log =o id` at infinity, composed
with `log (n + 2) → ∞`, gives `log log (n + 2) = o(log (n + 2))`, and `log (n + 2) ≤ 2 log n` for
`n ≥ 2` (since `n + 2 ≤ n²`). -/
theorem largeTeamDepthLower_hyp_satisfiable :
    ∃ f : ℕ → ℝ, StrictMono f ∧ Filter.Tendsto f Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n : ℕ => Real.log (f n) / Real.log n) Filter.atTop (nhds 0) := by
  have hg : Filter.Tendsto (fun n : ℕ => (n : ℝ) + 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log ((n : ℝ) + 2)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp hg
  refine ⟨fun n => Real.log ((n : ℝ) + 2), ?_, hlog, ?_⟩
  · intro a b hab
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    exact Real.log_lt_log (by positivity) (by linarith)
  · have h1 : Asymptotics.IsLittleO Filter.atTop
        (fun n : ℕ => Real.log (Real.log ((n : ℝ) + 2)))
        (fun n : ℕ => Real.log ((n : ℝ) + 2)) :=
      Real.isLittleO_log_id_atTop.comp_tendsto hlog
    have h2 : Asymptotics.IsBigO Filter.atTop
        (fun n : ℕ => Real.log ((n : ℝ) + 2)) (fun n : ℕ => Real.log (n : ℝ)) := by
      refine Asymptotics.IsBigO.of_bound 2 ?_
      filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hpos : 0 < Real.log ((n : ℝ) + 2) := Real.log_pos (by linarith)
      have hlogn : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
      have hle : (n : ℝ) + 2 ≤ (n : ℝ) ^ 2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hn') (by linarith : (0 : ℝ) ≤ (n : ℝ) + 1)]
      have hl := Real.log_le_log (by linarith) hle
      rw [Real.log_pow] at hl
      push_cast at hl
      rw [Real.norm_of_nonneg hpos.le, Real.norm_of_nonneg hlogn.le]
      linarith
    exact (h1.trans_isBigO h2).tendsto_div_nhds_zero

end MobilityMatters.Formalization.CollaborativeBounds

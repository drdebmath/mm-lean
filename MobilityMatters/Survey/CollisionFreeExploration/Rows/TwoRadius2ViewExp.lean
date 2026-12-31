module

public import MobilityMatters.Survey.CollisionFreeExploration.Rows.TwoRadius2AnyExp
public import MobilityMatters.Formalization.Bound.CollisionFreeExploration.TwoRadius2

@[expose] public section

/-!
# Collision-free exploration, `two-radius-2`: explorations that read the view (hub task 7355)

Two identical agents with vision of radius 2 on an anonymous connected port-labelled graph with
`n ≥ 3` nodes, told a bound `N ≥ n`, adversarial wake-up (`Models.model_two_radius_2`). The black
box `Exp` of the source reads the whole view: "`self.target ← π(Exp(t + 1, view))`"
([Papin2026Deterministic] Algorithm 1, line 9, printed p. 6, PDF p. 7). Here the two rows are proved
for every such exploration.

| source | Lean name | status |
|---|---|---|
| `Exp` reading the view, and `R(N)` ([Papin2026Deterministic] §2.2, PDF p. 4; Algorithm 1, line 9, PDF p. 7) | `TwoRadius2ViewExp`, `TwoRadius2ViewExp.ExploresWithin` (of `Lemmas/TwoRadius2ViewExpDef.lean`) | DEFINED there |
| an `Exp` that reads the degree and the entry port (`TwoRadius2TimeExp`) is an instance, with the same `R(N)` | `twoRadius2ViewExp_degree` | PROVED |
| in every round the agent can show `Exp` the view it has when alone | `twoRadius2ViewExp_shown` | PROVED |
| `ExploresWithin` says nothing about views with the other agent in them | `twoRadius2ViewExp_blind` | PROVED |
| [Papin2026Deterministic] Theorem 9.1 (PDF p. 12), `6 R(N) + O(1)`: every admitted instance is solved, both agents have stopped `5 R(N) + 19` rounds after the later wake-up | `twoRadius2ViewExp_main` | PROVED (hypotheses: `P.ExploresWithin R`, `WellFormed axes_two_radius_2 w`) |
| row `Papin2026Deterministic_two_radius_2_1` | `obligation_Papin2026Deterministic_two_radius_2_1` | PROVED |
| the same for a given `P` | `twoRadius2ViewExp_papin` | PROVED (hypothesis: `P.ExploresWithin R`) |
| [Bhagat2025Deterministic] Theorem 3.1 (p. 15), row `Bhagat2025Deterministic_two_radius_2_0` | `obligation_Bhagat2025Deterministic_two_radius_2_0`, for a given `P` `twoRadius2ViewExp_bhagat` | PROVED, from the same algorithm, which is not that of the source |
| the hypothesis can be satisfied | `twoRadius2ViewExp_builtin` | PROVED |

## The proof

The accepted file `Rows/TwoRadius2AnyExp.lean` is generalised by its parameter, not copied: its `P`
was a `TwoRadius2TimeExp` and is now a `TwoRadius2ViewExp`. The transfer of the handshake
(`twoRadius2AnyExp_sim`) does not use what `P` reads, and its proof is unchanged. In the exploration and in the
synchronised phase, the degree given to `P` is replaced by the view with the other agent left out.

## When both agents are in view

The source calls `Exp` in Algorithm 1 only in the branch without an approach (lines 7 to 10).
In an approach, Progress (Algorithm 2, PDF p. 8) uses `self.target` and does not say how the next
target is computed, and §2.2 defines `Exp` as an algorithm for a single robot. In
[Bhagat2025Deterministic] (p. 13) the agents in an approach execute "the next step of their
respective exploration walks", the walk of one agent alone (p. 4). So the reading here is: `Exp` is
always given the view it would have if the agent were alone. The agent can compute this view: it
sees which node of its ball the other agent is on, and leaves it out.

This makes the reduction hold for every `P`, without a condition. It is needed: `ExploresWithin`
speaks about runs of one agent, so it does not limit what `P` returns on a view that contains the
other agent (`twoRadius2ViewExp_blind`: from every `P` one gets a `P'` with the same `R` that is over
as soon as it sees another agent). An `Exp` fed with the unchanged view has no guarantee then.

## Limits

An `Exp` that stays on its node in a round before it is over is not in the type; in the source it
returns a port at each step (§2.2). The agents know the value `R(N)`, as in Algorithm 1 of the
source. The bound of the Bhagat row is that of the source; the algorithm is not.
-/

namespace MobilityMatters.Survey.CollisionFreeExploration.RowsTwoRadius2ViewExp

open MobilityMatters.Formalization hiding Covers
open MobilityMatters.Assemble.CollisionFree
open MobilityMatters.Survey.CollisionFreeExploration.Models
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2Algo
open MobilityMatters.Survey.CollisionFreeExploration.RowsTwoRadius2Time
open MobilityMatters.Survey.CollisionFreeExploration.RowsTwoRadius2AnyExp
open MobilityMatters.Survey.CollisionFreeExploration.TwoRadius2ViewExpDef

/-! ## The exploration and the view -/

/-- **An exploration that reads the degree and the entry port is an instance**, with the same bound
on its time: some exploration that reads the view is on the same node in every round. -/
theorem twoRadius2ViewExp_degree (P : TwoRadius2TimeExp) (R : ℕ → ℕ) (hR : P.ExploresWithin R) :
    ∃ P' : TwoRadius2ViewExp, P'.ExploresWithin R ∧
      ∀ (g : CFGraph) (N : ℕ) (v : Fin g.n) (s : ℕ), (P'.run g N v s).1 = (P.run g N v s).1 :=
  ⟨twoRadius2AnyExp_toView P, twoRadius2AnyExp_toView_explores hR, fun g N v s =>
    (congrArg Prod.fst (twoRadius2AnyExp_toView_run P g N v s)).symm⟩

/-- **The agent can show the exploration the view of an agent alone**, in every round of the run and
wherever the other agent is; `e` is the entry port in the run of the exploration. -/
theorem twoRadius2ViewExp_shown (P : TwoRadius2ViewExp) (R : ℕ → ℕ) (w : CFInstance) (t : ℕ)
    (i : Fin w.k) (e : Option ℕ) :
    { twoRadius2ViewExp_bare (twoRadius2AnyExp_view P R w t i) with entry := e } =
      twoRadius2ViewExp_solo w.g (twoRadius2AnyExp_st P R w t i).pos e := by
  rw [twoRadius2AnyExp_bare]; rfl

/-- An agent alone sees nobody. -/
theorem twoRadius2ViewExp_otherAt_solo (g : CFGraph) (v : Fin g.n) (e : Option ℕ) :
    otherAt (twoRadius2ViewExp_solo g v e) = none := by
  unfold otherAt
  refine List.find?_eq_none.2 fun ws _ => ?_
  unfold occAt twoRadius2ViewExp_solo
  simp only [viewCore, CFVision.radius]
  by_cases h : ws.length ≤ 2
  · simp only [h, ↓reduceIte]
    cases g.walkEnd v 0 ws <;> simp
  · simp [h]

/-- A round of an exploration uses its step only on the present view. -/
theorem twoRadius2ViewExp_next_congr {S : Type} {a b : ℕ → S} (f f' : ℕ → S → View → Option (ℕ × S))
    (g : CFGraph) (N : ℕ) (x : Fin g.n × Option ℕ × S)
    (h : f N x.2.2 (twoRadius2ViewExp_solo g x.1 x.2.1) =
      f' N x.2.2 (twoRadius2ViewExp_solo g x.1 x.2.1)) :
    TwoRadius2ViewExp.next ⟨S, a, f⟩ g N x = TwoRadius2ViewExp.next ⟨S, b, f'⟩ g N x := by
  simp only [TwoRadius2ViewExp.next, h]
  cases f' N x.2.2 (twoRadius2ViewExp_solo g x.1 x.2.1) <;> rfl

/-- The exploration `P`, changed to be over as soon as another agent is in view. -/
def twoRadius2ViewExp_shy (P : TwoRadius2ViewExp) : TwoRadius2ViewExp where
  State := P.State
  init := P.init
  step N s v := if (otherAt v).isSome = true then none else P.step N s v

/-- **`ExploresWithin` says nothing about views with another agent in them**: from every
exploration one gets another with the same time that is over on all these views. So the two agents
must leave each other out of the view they give to the exploration. -/
theorem twoRadius2ViewExp_blind (P : TwoRadius2ViewExp) (R : ℕ → ℕ) (hR : P.ExploresWithin R) :
    (twoRadius2ViewExp_shy P).ExploresWithin R ∧
      ∀ N s v, (otherAt v).isSome = true → (twoRadius2ViewExp_shy P).step N s v = none := by
  have hstep : ∀ (g : CFGraph) (N : ℕ) (s : P.State) (v : Fin g.n) (e : Option ℕ),
      (twoRadius2ViewExp_shy P).step N s (twoRadius2ViewExp_solo g v e) =
        P.step N s (twoRadius2ViewExp_solo g v e) := by
    intro g N s v e
    show (if _ then _ else _) = _
    rw [twoRadius2ViewExp_otherAt_solo]; rfl
  have hnext : ∀ (g : CFGraph) (N : ℕ), (twoRadius2ViewExp_shy P).next g N = P.next g N := by
    intro g N
    funext x
    exact twoRadius2ViewExp_next_congr _ _ g N x (hstep g N x.2.2 x.1 x.2.1)
  have hrun : ∀ (g : CFGraph) (N : ℕ) (v : Fin g.n) (s : ℕ),
      (twoRadius2ViewExp_shy P).run g N v s = P.run g N v s := by
    intro g N v s
    unfold TwoRadius2ViewExp.run
    rw [hnext]; rfl
  refine ⟨fun g hg hc hn N hN v => ?_, fun N s v h => ite_eq_left h⟩
  obtain ⟨h1, h2, h3⟩ := hR g hg hc hn N hN v
  refine ⟨fun u => ?_, ?_, fun s p s' h => ?_⟩
  · obtain ⟨s, hs, hv⟩ := h1 u
    exact ⟨s, hs, by rw [hrun]; exact hv⟩
  · rw [← hrun] at h2
    exact (hstep g N _ _ _).trans h2
  · have h4 := h3 s p s'
    rw [← hrun] at h4
    exact h4 ((hstep g N _ _ _).symm.trans h)

/-! ## The theorem and the rows -/

/-- **[Papin2026Deterministic] Theorem 9.1 for every exploration that reads the view**: for every
`P` and every bound `R` on its time there is one admitted algorithm that solves every admitted
instance, and both agents have stopped `5 R(N) + 19` rounds after the later wake-up. -/
theorem twoRadius2ViewExp_main (P : TwoRadius2ViewExp) (R : ℕ → ℕ) (hR : P.ExploresWithin R) :
    ∃ alg : CFAlgo, Admissible axes_two_radius_2 alg ∧
      ∀ w : CFInstance, WellFormed axes_two_radius_2 w →
        Solves axes_two_radius_2 alg w ∧
          StoppedBy axes_two_radius_2 alg w (5 * R w.bound + 19) :=
  ⟨twoRadius2AnyExp_algo P R, twoRadius2AnyExp_admissible P R,
    fun w hw => twoRadius2AnyExp_main hR w hw⟩

/-- **The row `Papin2026Deterministic_two_radius_2_1` for a given exploration**: for every
single-agent exploration that reads the view and every bound `R` on its time, the claim holds with
time `O(R(N))`, `N` the known bound. -/
theorem twoRadius2ViewExp_papin : ∀ (P : TwoRadius2ViewExp) (R : ℕ → ℕ), P.ExploresWithin R →
    ClaimT model_two_radius_2 .finite .finite .finite (.bigO fun w => R w.1.bound) :=
  fun _ _ hR => twoRadius2AnyExp_claim hR _ fun _ => le_rfl

/-- **The row `Bhagat2025Deterministic_two_radius_2_0` for a given exploration**: the same with time
`O(R(N) log N)`, as `N ≥ n ≥ 3`. -/
theorem twoRadius2ViewExp_bhagat : ∀ (P : TwoRadius2ViewExp) (R : ℕ → ℕ), P.ExploresWithin R →
    ClaimT model_two_radius_2 .finite .finite .finite
      (.bigO fun w => R w.1.bound * Nat.log 2 w.1.bound) := by
  intro P R hR
  refine twoRadius2AnyExp_claim hR _ fun w => ?_
  have hn : 3 ≤ w.1.g.n := w.2.2.2.2.1.2
  have hN : w.1.g.n ≤ w.1.bound := w.2.2.2.2.2.1 rfl
  exact Nat.le_mul_of_pos_right _ (Nat.log_pos (by omega) (by omega))

/-- The hypothesis `ExploresWithin` can be satisfied: the route of `r2Algo` with its length. -/
theorem twoRadius2ViewExp_builtin : ∃ (P : TwoRadius2ViewExp) (R : ℕ → ℕ), P.ExploresWithin R :=
  ⟨_, _, twoRadius2AnyExp_toView_explores twoRadius2Time_exp_explores⟩

/-- **Row `Papin2026Deterministic_two_radius_2_1`** ([Papin2026Deterministic] Theorem 9.1): time
`O(R(N))` for every bound `R` on the time of a single-agent exploration that reads the view. -/
theorem obligation_Papin2026Deterministic_two_radius_2_1 :
    Claims.collision_free_exploration.obligation_Papin2026Deterministic_two_radius_2_1_at_model :=
  fun R ⟨P, hR⟩ => twoRadius2ViewExp_papin P R hR

/-- **Row `Bhagat2025Deterministic_two_radius_2_0`** ([Bhagat2025Deterministic] Theorem 3.1): time
`O(R(N) log N)`; the algorithm is not that of the source. -/
theorem obligation_Bhagat2025Deterministic_two_radius_2_0 :
    Claims.collision_free_exploration.obligation_Bhagat2025Deterministic_two_radius_2_0_at_model :=
  fun R ⟨P, hR⟩ => twoRadius2ViewExp_bhagat P R hR

end MobilityMatters.Survey.CollisionFreeExploration.RowsTwoRadius2ViewExp

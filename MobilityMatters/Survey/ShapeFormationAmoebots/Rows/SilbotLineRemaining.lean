module

public import MobilityMatters.Survey.ShapeFormationAmoebots.Rows.SilbotLine.WRainConn
public import MobilityMatters.Survey.ShapeFormationAmoebots.Rows.SilbotLine.WRainWork
public import MobilityMatters.Survey.ShapeFormationAmoebots.Rows.SilbotLine.WRainQuiet
public import MobilityMatters.Survey.ShapeFormationAmoebots.Rows.SilbotLine.WRainLine
public import MobilityMatters.Survey.ShapeFormationAmoebots.LineWorkLower
public import MobilityMatters.Formalization.Bound.ShapeFormationAmoebots.SilbotLine

@[expose] public section

/-!
# shape-formation-amoebots / silbot-line: line formation by WRain over the SILBOT engine

Hub task #951.  The rows `obligation_Navarra2023Line_silbot_line_0` (`O(n²)` moves) and
`obligation_Navarra2025Scattering_silbot_line_1` (finite moves), each as its bound statement
`Claims.shape_formation_amoebots.<row>_at_model` over `model_silbot_line`
(`Silbot.model _ Silbot.lineReading`, hub task 145 2b of 29 Nov 2026), on the move measure
(`Model.onMoves`, `Silbot.work`: expansions plus contractions).

Sources: [Navarra2023Line] Algorithm 1 WRain (PDF p. 6), Definition 6 and Figure 2c (pp. 4-5),
Claims 1-4 and Theorem 2 (pp. 7-9), Lemma 1 (`O(n²)` movements, p. 9); [Navarra2025Scattering]
(journal version, Theorem 2: line formation, finite) for row 1, which follows from row 0 (the
same covered class; the time slot `finite` asks no bound).

The algorithm is the SILBOT program `wrain` (`Rows/SilbotLine/WRainDefs.lean`); the proof is
assembled here from the split pieces (hub tasks 1980-1984):

| piece | statement | status |
|---|---|---|
| #1980 `WRainDefs` | `wrain`, `run_geometry` (expansions toward the frame's East/South-East only) | PROVED |
| #1981 `WRainConn` | `conn21_invariant` (support connected under adjacency or `±(E+SE)`) | PROVED (#1981) |
| #1982 `WRainWork` | `work_quadratic` (`work ≤ K n² + K` on every admitted run) | PROVED (#1982) |
| #1983 `WRainQuiet` | `eventually_quiet` (bounded work + fairness: constant, quiescent end) | PROVED (#1983) |
| #1984 `WRainLine` | `quiet_line` (quiescent + `Conn21`: a translate of `axisLine n a`, connected) | PROVED (#1984) |
| here | `rr_admitted_any`, `rr_admissible` (round-robin run admitted for every program) | PROVED |
| here | `config_card` (the size of an admitted start is `n`) | PROVED |
| here | `wrain_success` (every admitted run succeeds, within the work bound) | PROVED from the pieces |
| row 0 | `obligation_Navarra2023Line_silbot_line_0_proved` | PROVED from the pieces |
| row 1 | `obligation_Navarra2025Scattering_silbot_line_1_proved` | PROVED from row 0 |

The row `obligation_optimal_moves_silbot_line` stays NOT STATED (work against movements, the
model's docstring) and is not touched here.
-/

namespace MobilityMatters.Survey.ShapeFormationAmoebots.SilbotLineWRain

open MobilityMatters MobilityMatters.Matter MobilityMatters.Assemble.Matter
open MobilityMatters.Formalization
open MobilityMatters.Survey.ShapeFormationAmoebots.Models
open MobilityMatters.Survey.ShapeFormationAmoebots.LineWorkLower
open scoped Classical
noncomputable section

/-- Under any program the round-robin run holds no decision at even steps. -/
theorem rr_ready_any (L : ℕ) (hL : 0 < L) (P : Silbot.Program) (sig : Silbot.Sensing)
    (init : Fin L → Amp) (k : ℕ) :
    ((SilbotRow.rrRun L hL).state P sig init (2 * k)).pending = fun _ => none := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    simp only [Silbot.Run.state, SilbotRow.rr_even, SilbotRow.rr_odd, Silbot.State.step, ih,
      ite_true, Function.update_self]
    funext j
    by_cases hj : j = ⟨k % L, Nat.mod_lt _ hL⟩
    · subst hj; simp
    · simp [Function.update_of_ne hj]

/-- The round-robin run is phased and fair under every program. -/
theorem rr_admitted_any (L : ℕ) (hL : 0 < L) (P : Silbot.Program) (sig : Silbot.Sensing)
    (init : Fin L → Amp) :
    Silbot.Phased (SilbotRow.rrRun L hL) ((SilbotRow.rrRun L hL).state P sig init) ∧
      Silbot.Fair (SilbotRow.rrRun L hL) := by
  refine ⟨?_, (SilbotRow.rr_admitted L hL sig init).2⟩
  intro t i
  obtain ⟨k, ht | ht⟩ : ∃ k, t = 2 * k ∨ t = 2 * k + 1 := ⟨t / 2, by omega⟩
  all_goals subst t
  · refine ⟨fun _ => by rw [rr_ready_any], fun h => ?_⟩
    rw [SilbotRow.rr_even] at h; cases h
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [SilbotRow.rr_odd] at h; cases h
    · rw [SilbotRow.rr_odd] at h
      cases h
      simp [Silbot.Run.state, SilbotRow.rr_even, Silbot.State.step, rr_ready_any]

/-- WRain has an admitted run on every instance with a particle. -/
theorem rr_admissible (w : MatterInstance) (hn : 0 < w.n) :
    Silbot.Admissible Silbot.lineReading wrain w (SilbotRow.rrRun w.n hn) :=
  ⟨fun _ _ => rfl, rr_admitted_any w.n hn wrain _ _⟩

/-- The size of an admitted start (its occupied nodes) is the number of particles. -/
theorem config_card (w : MatterInstance) (hw : Start w) : w.config.card = w.n := by
  obtain ⟨-, -, hv, hc⟩ := hw
  have hc' : ∀ i, (w.init i).tail = none := hc
  have h1 : w.config = Finset.univ.image (fun i => (w.init i).head) := by
    unfold MatterInstance.config
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Amp.occupied_of_contracted _ (hc' _), Finset.mem_singleton]
    exact ⟨fun ⟨a, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, h.symm⟩⟩
  rw [h1, Finset.card_image_of_injective _ (fun i j h => ?_), Finset.card_univ,
    Fintype.card_fin]
  by_contra hij
  exact (hv.2 i j hij).1 h

/-- **Every admitted run of WRain succeeds within the work bound**: from the pieces, the
configuration is constant and quiescent from some step `T` (`eventually_quiet`, with the work
bound `work_quadratic`), its support is `Rel21`-connected (`conn21_invariant`), hence a line
(`quiet_line`), kept and contracted from `T`, and connected at the start and at `T`. -/
theorem wrain_success (K : ℕ)
    (hK : ∀ (w : MatterInstance), Start w → ∀ (r : Silbot.Run (Fin w.n)),
      Silbot.Admissible Silbot.lineReading wrain w r → ∀ (o : LocalOrientation), Framed r o →
      ∀ t, Silbot.work (shapes w r) t ≤ K * w.n ^ 2 + K)
    (w : MatterInstance) (hw : Start w) (r : Silbot.Run (Fin w.n))
    (hr : Silbot.Admissible Silbot.lineReading wrain w r) :
    ∃ t, Silbot.successAt Silbot.lineReading w (shapes w r) t ∧
      Silbot.work (shapes w r) t ≤ K * w.n ^ 2 + K := by
  have hn := hw.1
  have ho : Framed r (r.orient ⟨0, hn⟩) := fun i => hr.1 i ⟨0, hn⟩
  obtain ⟨T, hconst, hq⟩ :=
    eventually_quiet w hw r hr _ ho _ (hK w hw r hr _ ho)
  have hv : Silbot.Valid (shapes w r T) :=
    Silbot.Run.valid r wrain Silbot.lineReading.sensing hw.2.2.1 T
  obtain ⟨hline, hconn⟩ :=
    quiet_line hn (shapes w r T) hv _ hq (conn21_invariant w hw r hr _ ho T)
  refine ⟨T, ?_, hK w hw r hr _ ho T⟩
  show ((∃ a, Specs.IsTranslateOf (Silbot.support (shapes w r T)) (axisLine w.n a : Set Node)) ∧
      (∀ t ≥ T, Silbot.support (shapes w r t) = Silbot.support (shapes w r T)) ∧
      ∀ t ≥ T, Survey.LeaderElectionAmoebots.InitiallyContracted (shapes w r t)) ∧
    (ConnectedShape (Silbot.support (shapes w r 0)) ∧
      ConnectedShape (Silbot.support (shapes w r T)))
  refine ⟨⟨hline, fun t ht => by rw [hconst t ht], fun t ht => ?_⟩, ?_, hconn⟩
  · rw [hconst t ht]; exact hq.1
  · rw [Silbot.support_eq_occupiedNodes]; exact hw.2.1

/-- The moves of WRain on an admitted start are bounded, by `K n² + K`. -/
theorem moves_le (K : ℕ)
    (hK : ∀ (w : MatterInstance), Start w → ∀ (r : Silbot.Run (Fin w.n)),
      Silbot.Admissible Silbot.lineReading wrain w r → ∀ (o : LocalOrientation), Framed r o →
      ∀ t, Silbot.work (shapes w r) t ≤ K * w.n ^ 2 + K)
    (w : MatterInstance) (hw : Start w) :
    model_silbot_line.onMoves.timeBounded wrain w ∧
      model_silbot_line.onMoves.time wrain w ≤ K * w.n ^ 2 + K := by
  have hub : Silbot.UniformBound Silbot.lineReading wrain w true (K * w.n ^ 2 + K) := by
    refine ⟨⟨_, rr_admissible w hw.1⟩, fun r hr => ?_⟩
    obtain ⟨t, hs, hwk⟩ := wrain_success K hK w hw r hr
    exact ⟨t, hs, by simpa using hwk⟩
  have hb : ∃ b, Silbot.UniformBound Silbot.lineReading wrain w true b := ⟨_, hub⟩
  refine ⟨hb, ?_⟩
  show (if h : ∃ b, Silbot.UniformBound Silbot.lineReading wrain w true b then Nat.find h
    else 0) ≤ _
  rw [dite_eq_left hb]
  exact Nat.find_min' hb hub

/-- **Row `obligation_Navarra2023Line_silbot_line_0`** ([Navarra2023Line], Theorem 2 and
Lemma 1, pp. 7-9): WRain forms the line on every admitted start under every admitted run, with
`O(n²)` moves (`Silbot.work`), over `model_silbot_line`. -/
theorem obligation_Navarra2023Line_silbot_line_0_proved :
    Claims.shape_formation_amoebots.obligation_Navarra2023Line_silbot_line_0_at_model := by
  obtain ⟨K, hK⟩ := work_quadratic
  have hcov : ∀ w, Covers model_silbot_line.onMoves Bound.finite 0 wrain w → Start w :=
    fun w h => (Covers_finite _ _ _ _).1 h
  show ClaimT model_silbot_line.onMoves Bound.finite Bound.finite Bound.finite
    (Bound.bigO (fun w => model_silbot_line.size w ^ 2))
  unfold ClaimT MeetsOn
  refine ⟨wrain, 0, ⟨_, (Covers_finite _ _ _ _).2 (stay_meets_line 1 le_rfl).1⟩, trivial, trivial,
    ?_, ?_⟩
  · show (∃ C : ℕ, ∀ w, _ → _ ≤ C * _ + C) ∧ ∀ w, _ → _
    refine ⟨⟨K, fun w hw => ?_⟩, fun w hw => (moves_le K hK w (hcov w hw)).1⟩
    have h := (moves_le K hK w (hcov w hw)).2
    show model_silbot_line.onMoves.time wrain w ≤ K * (w.config.card ^ 2) + K
    rwa [config_card w (hcov w hw)]
  · intro w hw
    exact ⟨⟨_, rr_admissible w (hcov w hw).1⟩, fun r hr =>
      (wrain_success K hK w (hcov w hw) r hr).elim fun t h => ⟨t, h.1⟩⟩

/-- **Row `obligation_Navarra2025Scattering_silbot_line_1`** ([Navarra2025Scattering], journal
version, Theorem 2: line formation with finitely many moves): from row 0, the same algorithm on
the same covered class; the slot `finite` asks no bound. -/
theorem obligation_Navarra2025Scattering_silbot_line_1_proved :
    Claims.shape_formation_amoebots.obligation_Navarra2025Scattering_silbot_line_1_at_model := by
  obtain ⟨alg, C, h⟩ := obligation_Navarra2023Line_silbot_line_0_proved
  exact ⟨alg, C, h.finite⟩

end

end MobilityMatters.Survey.ShapeFormationAmoebots.SilbotLineWRain

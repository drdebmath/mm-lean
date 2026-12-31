module

public import MobilityMatters.Survey.Rendezvous.Rows.LabelledTaShmaDefs
public import MobilityMatters.Formalization.Bound.Rendezvous.Labelled
public import MobilityMatters.Survey.Rendezvous.Shared.KInstancetimedLe
public import MobilityMatters.Survey.Rendezvous.Shared.SoloRunBridge

@[expose] public section

/-! Hub task #2137 piece: from a solo meeting bound of a decision rule to the row at `model_labelled` (engine bridge). -/

namespace MobilityMatters.Survey.Rendezvous.Rows.TaShmaEngine

open MobilityMatters.Survey.Rendezvous.Rows.TaShmaDefs

/-!
| Source | Lean name | Status |
|---|---|---|
| TaShma2014Deterministic §2, Theorem 2.3 (engine bridge) | `claim_of_solo` | PROVED (CONDITIONAL: `SoloMeetTZ`) |
| the bridge for any time bound `T n λ` (hub task #6150) | `instance_of_solo` | PROVED (CONDITIONAL: `SoloMeetsWithin`) |

The register program, the solo-step lemmas and the run theorem are shared with
`Rows/LabelledInfiniteTreesUpper.lean` in `Shared/SoloRunBridge.lean` (hub task #6725); `tzProgram`,
`tzAlgorithm` and `stateAt` are thin names for it.

The bridge counts time from the later wake-up. The model counts a meeting with a dormant
agent and detects meetings at nodes. The bound from the earlier wake-up controls register
use across the delayed executions of each instance.
-/

/-- Encode the solo state in a register and stay once both agents occupy the same node
(`Shared.SoloRun.soloProgram`). -/
abbrev tzProgram {St : Type} [Denumerable St] (init : St) (dec : Rule St) :
    MobilityMatters.Assemble.GraphAgents.GraphAgentProgram :=
  Shared.SoloRun.soloProgram init dec

/-- The program, with an output channel that produces nothing. -/
abbrev tzAlgorithm {St : Type} [Denumerable St] (init : St) (dec : Rule St) :
    MobilityMatters.Assemble.GraphAgents.GraphAgentAlgorithm :=
  Shared.SoloRun.soloAlgorithm init dec

open MobilityMatters.Survey.Rendezvous.Shared.SoloRun (stateAt)

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose in
/-- If the time bound `t` holds for `X` at `axes`, algorithm `a` and instance `w` (`ht : X.TimeBoundD axes a w h t`), then the instance time `X.instanceTimeD axes a w` is at most `t`. -/
private theorem tz_instanceTimeD_le (X : Parts) (axes : GraphAgentAxes) (a : GraphAgentAlgorithm)
    (w : GraphAgentInstance) (h : a.program.agents = w.team) (t : ℕ)
    (ht : X.TimeBoundD axes a w h t) : X.instanceTimeD axes a w ≤ t :=
  Shared.instanceTimeD_le_of_timeBoundD X axes a w h t ht

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models in
/-- The smaller of the two labels of a two-agent instance is its `minLabel`. -/
private theorem tz_minLabel_pair (w : GraphAgentInstance) (hteam : w.team = 2) (ia ib : Fin w.team)
    (hiab : ia ≠ ib) :
    min (w.labels ia) (w.labels ib) = Assemble.GraphAgentsArbitraryLabels.minLabel w := by
  obtain ⟨k, hk⟩ := Assemble.GraphAgentsArbitraryLabels.minLabel_attained w
  have h1 := Assemble.GraphAgentsArbitraryLabels.minLabel_le w ia
  have h2 := Assemble.GraphAgentsArbitraryLabels.minLabel_le w ib
  have hc : Fin.cast hteam ia ≠ Fin.cast hteam ib :=
    fun he => hiab (Fin.cast_injective hteam he)
  have hk2 : k = ia ∨ k = ib := by
    rcases DelayRows.two_agents (Fin.cast hteam ia) (Fin.cast hteam ib) (Fin.cast hteam k) hc
      with he | he
    · exact Or.inl (Fin.cast_injective hteam he)
    · exact Or.inr (Fin.cast_injective hteam he)
  rcases hk2 with rfl | rfl <;> omega

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Survey.Rendezvous.Models in
/-- The algorithm `tzAlgorithm init dec` packaged as an algorithm `tzAlgo init dec : model_labelled.Algo`, with the admissibility component proved by `rfl`. -/
def tzAlgo {St : Type} [Denumerable St] (init : St) (dec : Rule St) :
    model_labelled.Algo :=
  ⟨tzAlgorithm init dec, fun _ _ _ _ => rfl⟩

open MobilityMatters.Assemble.GraphAgents MobilityMatters.Survey.Rendezvous.Models in
/-- If `hw : model_labelled.admits (tzAlgo init dec) w`, then `w.team = 2`, `w.labels` is injective, every label is positive, `w.H` is connected, and `w.goodCount = 2`. -/
private theorem tz_admitted_facts {St : Type} [Denumerable St] (init : St) (dec : Rule St)
    (w : GraphAgentInstance) (hw : model_labelled.admits (tzAlgo init dec) w) :
    w.team = 2 ∧ Function.Injective w.labels ∧ (∀ i, 0 < w.labels i) ∧ w.H.Connected ∧
      w.goodCount = 2 := by
  obtain ⟨hteam, -, hids, hpos, hgood, -, -, hconn, -⟩ := hw
  have ht : w.team = 2 := hteam
  exact ⟨ht, hids, hpos, hconn trivial, by rw [hgood.2.2 rfl, ht]⟩

open MobilityMatters.Graphs.AgentsRound in
/-- **The solo runs meet within `T n (min la lb)` rounds of the later wake-up**, for every pair of
wake-up rounds, and within a delay-independent number of rounds of the earlier one: `SoloMeetTZ`
with an arbitrary time bound `T`. -/
def SoloMeetsWithin (St : Type) (init : St) (dec : Rule St) (T : ℕ → ℕ → ℕ) : Prop :=
  ∃ G0 : ℕ → ℕ → ℕ → ℕ,
    ∀ {V : Type} [Fintype V] {D : ℕ} (G : PortGraph V D) (H : SimpleGraph V),
      (∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w) → H.Connected →
      ∀ la lb : ℕ, 1 ≤ la → 1 ≤ lb → la ≠ lb → ∀ (sA sB : V) (wA wB : ℕ), ∃ r,
        r - max wA wB ≤ T (Fintype.card V) (min la lb) ∧
        r - min wA wB ≤ G0 (Fintype.card V) la lb ∧
        posAt dec G la init sA wA r = posAt dec G lb init sB wB r

open MobilityMatters.Common MobilityMatters.Assemble.GraphAgents
  MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models in
/-- Transfer the solo guarantee, with any time bound `T n λ`, to every admitted execution, with
one register bound per instance. -/
theorem instance_of_solo {St : Type} [Denumerable St] (init : St) (dec : Rule St) (T : ℕ → ℕ → ℕ)
    (hS : SoloMeetsWithin St init dec T) (w : GraphAgentInstance)
    (hw : model_labelled.admits (tzAlgo init dec) w) :
    model_labelled.Solves (tzAlgo init dec) w ∧
      model_labelled.time (tzAlgo init dec) w ≤
        T (model_labelled.size w) (model_labelled.minLabel w) ∧
      model_labelled.timeBounded (tzAlgo init dec) w := by
  classical
  obtain ⟨G0, hS⟩ := hS
  obtain ⟨hteam, hinj, hpos, hconn, hgood⟩ := tz_admitted_facts init dec w hw
  let a : Fin (tzProgram init dec).agents := ⟨0, by show 0 < 2; decide⟩
  let b : Fin (tzProgram init dec).agents := ⟨1, by show 1 < 2; decide⟩
  have hab : a ≠ b := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have h : (tzProgram init dec).agents = w.team := hteam.symm
  let label (i : Fin (tzProgram init dec).agents) := w.labels (Fin.cast h i)
  let start (i : Fin (tzProgram init dec).agents) := w.start (Fin.cast h i)
  let K := G0 w.n (label a) (label b)
  let B := T w.n (Assemble.GraphAgentsArbitraryLabels.minLabel w)
  have hminLabel : min (label a) (label b) = Assemble.GraphAgentsArbitraryLabels.minLabel w :=
    tz_minLabel_pair w hteam _ _ (fun he => hab (Fin.cast_injective h he))
  have hlabels : label a ≠ label b := fun he => hab (Fin.cast_injective h (hinj he))
  have hrun (e : GraphAgentExecution (tzAlgorithm init dec) w)
      (hT : Assemble.GraphAgentsDelay.IsDelayedFSync e.sched)
      (h0 : e.conf 0 = parts_labelled.initialConf w (tzProgram init dec) h)
      (hok : parts_labelled.execOk axes_labelled w h e) :
      (∃ r ≤ execDelay e + B, parts_labelled.holdsAt e r) ∧
        ∀ t i, ∃ j ≤ K, (e.conf t i).1.2.reg =
          Encodable.encode ((TaShmaDefs.step dec w.G (label i))^[j] (start i, init)).2 := by
    obtain ⟨wake, hds⟩ := hT
    obtain ⟨r, htime, hmem, hmeet⟩ :=
      hS w.G w.H w.compat hconn (label a) (label b) (hpos _) (hpos _) hlabels
        (start a) (start b) (wake a) (wake b)
    rw [Fintype.card_fin, hminLabel] at htime
    rw [Fintype.card_fin] at hmem
    have hex : ∃ r, posAt dec w.G (label a) init (start a) (wake a) r =
        posAt dec w.G (label b) init (start b) (wake b) r := ⟨r, hmeet⟩
    let r0 := Nat.find hex
    have hmeet0 := Nat.find_spec hex
    have hmin0 : ∀ j < r0, posAt dec w.G (label a) init (start a) (wake a) j ≠
        posAt dec w.G (label b) init (start b) (wake b) j :=
      fun j hj => Nat.find_min hex hj
    have hle : r0 ≤ r := Nat.find_min' hex hmeet
    have hlabel (i : Fin (tzProgram init dec).agents) :
        (e.conf 0 i).1.2.label = some (label i) := by
      rw [h0]
      rfl
    have hinit (i : Fin (tzProgram init dec).agents) :
        stateAt init dec (e.conf 0) i = (start i, init) := by
      rw [h0]
      change (start i, Denumerable.ofNat St (Encodable.encode init)) = (start i, init)
      rw [Denumerable.ofNat_encode]
    have hfol : ∀ t i, e.FollowsStep t i :=
      execOk_noFaults (axes := axes_labelled) (goal := familyGoal) rfl hok
    have hR := Shared.SoloRun.solo_run_eq init dec (fun lab => TaShmaDefs.step dec w.G lab) (fun _ _ => rfl) e hfol wake hds a b hab (label a) (label b)
      (hlabel a) (hlabel b) r0 (by rw [hinit a, hinit b]; exact hmeet0)
      (by rw [hinit a, hinit b]; exact hmin0)
    have hpos0 : (e.conf r0 a).1.1 = (e.conf r0 b).1.1 := by
      obtain ⟨ha, hb⟩ := hR r0
      change (stateAt init dec (e.conf r0) a).1 = (stateAt init dec (e.conf r0) b).1
      rw [ha, hb, min_self, hinit a, hinit b]
      exact hmeet0
    have hd : max (wake a) (wake b) ≤ execDelay e :=
      max_le (Shared.SoloRun.solo_wake_le_execDelay init dec e wake hds a)
        (Shared.SoloRun.solo_wake_le_execDelay init dec e wake hds b)
    refine ⟨⟨r0, ?_, a, b, ?_, ?_, hab, hpos0⟩, fun t i => ?_⟩
    · change r - max (wake a) (wake b) ≤ B at htime
      omega
    · simp only [goodTeamOf]
      rw [hgood]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, a.isLt⟩
    · simp only [goodTeamOf]
      rw [hgood]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, b.isLt⟩
    · have hreg : (e.conf t i).1.2.reg = Encodable.encode (stateAt init dec (e.conf t) i).2 :=
        (Denumerable.encode_ofNat _).symm
      have hj : min t r0 - wake i ≤ K := by
        change r - min (wake a) (wake b) ≤ K at hmem
        have hi : min (wake a) (wake b) ≤ wake i := by
          rcases DelayRows.two_agents a b i hab with rfl | rfl
          · exact min_le_left _ _
          · exact min_le_right _ _
        have ht := min_le_right t r0
        omega
      refine ⟨min t r0 - wake i, hj, ?_⟩
      rcases DelayRows.two_agents a b i hab with rfl | rfl
      · rw [hreg, (hR t).1, hinit]
      · rw [hreg, (hR t).2, hinit]
  have hTB : parts_labelled.TimeBoundD axes_labelled (tzAlgorithm init dec) w h B :=
    fun e hT h0 hok => (hrun e hT h0 hok).1
  have htime : model_labelled.time (tzAlgo init dec) w ≤ B :=
    tz_instanceTimeD_le parts_labelled axes_labelled (tzAlgorithm init dec) w h B hTB
  refine ⟨?_, htime, ⟨h, B, hTB⟩⟩
  refine ⟨h, ⟨fun _ _ _ _ => rfl, ?_⟩, fun he => absurd he (by decide), fun _ => hteam, ?_⟩
  · let bits (i : Fin (tzProgram init dec).agents) (j : ℕ) :=
      Nat.size (Encodable.encode ((TaShmaDefs.step dec w.G (label i))^[j] (start i, init)).2)
    let maxima (i : Fin (tzProgram init dec).agents) := (Finset.range (K + 1)).sup (bits i)
    refine ⟨Finset.univ.sup maxima, ?_⟩
    rintro _ ⟨reg, ⟨h', e, t, i, hT, h0, hok, -, -, rfl⟩, rfl⟩
    obtain ⟨j, hjK, hjreg⟩ := (hrun e hT h0 hok).2 t i
    show Nat.size (e.conf t i).1.2.reg ≤ _
    rw [hjreg]
    exact (Finset.le_sup (f := bits i) (Finset.mem_range.2 (Nat.lt_succ_of_le hjK))).trans
      (Finset.le_sup (f := maxima) (Finset.mem_univ i))
  · intro h' e hT h0 hok
    obtain ⟨r, -, a', b', -, -, hab', hmeet⟩ := (hrun e hT h0 hok).1
    exact ⟨r, a', b', hab', hmeet⟩

/-- **The engine bridge**: a solo meeting bound for a decision rule gives the row. -/
theorem claim_of_solo {St : Type} [Denumerable St] (init : St) (dec : Rule St) (c p : ℕ)
    (h : SoloMeetTZ St init dec c p) :
    Claims.rendezvous.obligation_TaShma2014Deterministic_labelled_2_at_model := by
  refine ⟨p, tzAlgo init dec, 0,
    ⟨⟨DelayRows.twoPathL,
      ⟨rfl, DelayRows.twoPathL_ok Models.axes_labelled rfl rfl rfl rfl rfl rfl rfl⟩, trivial⟩, trivial, trivial, ⟨⟨c, fun w hw => ?_⟩,
        fun w hw => (instance_of_solo init dec (tzB c p) h w hw.1).2.2⟩,
      fun w hw => (instance_of_solo init dec (tzB c p) h w hw.1).1⟩⟩
  exact (instance_of_solo init dec (tzB c p) h w hw.1).2.1

end MobilityMatters.Survey.Rendezvous.Rows.TaShmaEngine

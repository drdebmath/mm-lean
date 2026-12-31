module

public import MobilityMatters.Assemble.GraphAgents.Execution
public import Mathlib.Combinatorics.SimpleGraph.Star

@[expose] public section

/-!
# The star witness of the graph-agent engine (technique layer)

Moved on 18 Dec 2026 (hub task 4676) from `Survey/Lemmas/GraphAgentStar.lean`, with the same
namespace and names: the families `exploration` and `collaborative-exploration` use it.  The only
change: it imports `Assemble.GraphAgents.Execution` instead of `Assemble.GraphAgentsFacts` (which
reaches the families' goal files), and the locality step of the engine (`round_pos` there) is
proved inline in `star_card_ge`.

Hub task 461 (follow-up of task 402).  One copy of the star witness used by the memory lower
bounds `Survey/Exploration/TreesPerpetualLower.lean` ([Diks2004Tree] Proposition 2.1) and
`Survey/CollaborativeExploration/Rows/AnonymousSmallTeam.lean` ([Disser2019Pebbles] Thm 24 row).
It states no generated row and reads no family's `parts`.

| Content | Lean name | Status |
|---|---|---|
| the star with `Δ` leaves, as a port graph | `starPG` | definition |
| the star instance, one agent at the centre | `starInst` | definition |
| memories with equal fields are equal | `light_ext` | PROVED |
| labels are constant in the synchronous run | `run_label` | PROVED |
| core: a lone agent that visits every node of the star takes `Δ` distinct (control, register) values on its departures from the centre | `star_card_ge` | PROVED |
| arithmetic: `Δ ≤ A · 2^B → ⌊log₂ Δ⌋ ≤ ⌈log₂ A⌉ + B` | `log2_le_clog_add_of_le_mul_pow` | PROVED |

**The argument.**  The first time the agent reaches leaf `q + 1` it comes from the centre (a leaf
leads only to the centre).  The agent is alone, so the configuration of a round is its position,
its memory, its label (constant) and its state.  Two departures towards two different leaves
from equal (state, data, entry port, register) would be equal configurations, with equal next
positions.  So the `Δ` departures take `Δ` distinct values.  The core lemma `star_card_ge` takes
any finset `S` that contains the value of every round before the full coverage (the models put
their `usedMemory ×ˢ univ` there), so it needs no family's model.
-/

namespace MobilityMatters.Survey.Lemmas.GraphAgentStar

open MobilityMatters.Common
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents

/-- The star with `Δ ≥ 1` leaves: node `0` is the centre, port `q` of the centre leads to
leaf `q + 1`, and the one port of a leaf leads back to the centre. -/
def starPG (Δ : ℕ) (hΔ : 1 ≤ Δ) : PortGraph (Fin (Δ + 1)) Δ where
  degree := fun v => if v = 0 then Δ else 1
  degree_le := by intro v; split <;> omega
  nbr := fun v q => if v = 0 then ⟨q.val + 1, by omega⟩ else 0
  nbr_inj := by
    intro v p q hp hq hpq
    by_cases hv : v = 0
    · simp only [hv, ↓reduceIte]
      intro h
      apply hpq
      exact Fin.ext (by have := congrArg Fin.val h; simp at this; omega)
    · simp only [hv, ↓reduceIte] at hp hq
      exact absurd (Fin.ext (by omega)) hpq
  rev := fun v _ => if v = 0 then ⟨0, by omega⟩ else ⟨v.val - 1, by omega⟩
  rev_valid := by
    intro v q hq
    by_cases hv : v = 0
    · simp only [hv, ↓reduceIte]
      have : (⟨q.val + 1, by omega⟩ : Fin (Δ + 1)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [this]
    · simp only [hv, ↓reduceIte]
      have : v.val ≤ Δ := by omega
      omega
  rev_spec := by
    intro v q hq
    by_cases hv : v = 0
    · simp only [hv, ↓reduceIte]
      have : (⟨q.val + 1, by omega⟩ : Fin (Δ + 1)) ≠ 0 := by
        intro h; have := congrArg Fin.val h; simp at this
      simp [this]
    · simp only [hv, ↓reduceIte]
      have hv' : v.val ≠ 0 := fun h => hv (Fin.ext h)
      exact Fin.ext (by simp; omega)

/-- The star instance: one agent, at the centre. -/
def starInst (Δ : ℕ) (hΔ : 1 ≤ Δ) : GraphAgentInstance where
  n := Δ + 1
  D := Δ
  G := starPG Δ hΔ
  H := SimpleGraph.starGraph 0
  hAdj := by classical exact inferInstance
  compat := by
    intro v w
    rw [SimpleGraph.starGraph_adj]
    constructor
    · rintro ⟨hne, hvw | hvw⟩
      · subst hvw
        have hw : w.val ≠ 0 := fun h => hne (Fin.ext h.symm)
        have hwl := w.isLt
        refine ⟨⟨w.val - 1, by omega⟩, ?_, ?_⟩
        · simp [starPG]; omega
        · simp only [starPG, ↓reduceIte]
          exact Fin.ext (by simp; omega)
      · subst hvw
        refine ⟨⟨0, by omega⟩, ?_, ?_⟩
        · show (0 : ℕ) < (if v = 0 then Δ else 1)
          split <;> omega
        · simp [starPG, hne]
    · rintro ⟨q, hq, hqw⟩
      simp only [starPG] at hqw
      by_cases hv : v = 0
      · simp only [hv, ↓reduceIte] at hqw
        subst hqw
        refine ⟨?_, Or.inl hv⟩
        rw [hv]; intro h; have := congrArg Fin.val h; simp at this
      · simp only [hv, ↓reduceIte] at hqw
        exact ⟨by rw [← hqw]; exact hv, Or.inr hqw.symm⟩
  team := 1
  hteam := le_rfl
  start := fun _ => 0
  labels := fun _ => 0
  blackHole := 0
  goodCount := 1
  hgoodCount := le_rfl
  weights := fun _ => 0
  treasure := 0

/-- Two memories with the same arrival port, data, label and register are equal. -/
theorem light_ext {d D : ℕ} {R : Type} (x y : GraphAgentMem d D R)
    (h1 : x.mem.entry = y.mem.entry) (h2 : x.mem.data = y.mem.data) (h3 : x.label = y.label)
    (h4 : x.reg = y.reg) : x = y := by
  obtain ⟨⟨e1, d1⟩, l1, r1⟩ := x
  obtain ⟨⟨e2, d2⟩, l2, r2⟩ := y
  simp_all

/-- The label of an agent never changes in the synchronous run. -/
theorem run_label (w : GraphAgentInstance) (p : GraphAgentProgram) (c₀ : GraphAgentConf w p)
    (t : ℕ) (i : Fin p.agents) : (graphAgentRun w p c₀ t i).1.2.label = (c₀ i).1.2.label := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← ih]
    change (Common.step (graphAgentSystem w p) (p.toAlgorithm w) Set.univ _ _ i).1.2.label = _
    unfold Common.step
    simp only [Set.mem_univ, ite_true]
    rfl

/-- **The model-free core of the star memory bound.**  A lone agent (`hsub`) that starts at the
centre of the star with `Δ` leaves and visits every node in the synchronous run takes, on its
departures from the centre, `Δ` distinct values (state, data, entry port, register code below
`2^B`).  `S` is any finset that holds the value of every round `t` before which some node is
still unvisited (`hS`); the models put `usedMemory ×ˢ univ` there. -/
theorem star_card_ge (Δ : ℕ) (hΔ : 1 ≤ Δ) (p : GraphAgentProgram)
    (c₀ : GraphAgentConf (starInst Δ hΔ) p) (i0 : Fin p.agents)
    (hsub : ∀ a b : Fin p.agents, a = b)
    (hstart : @Eq (Fin (Δ + 1)) (c₀ i0).1.1 0)
    (hvisit : ∀ v : Fin (Δ + 1), ∃ t,
      ((graphAgentRun (starInst Δ hΔ) p c₀ t i0).1.1 : Fin (Δ + 1)) = v)
    (B : ℕ)
    (S : Finset ((Fin p.states × Fin p.dataStates × Option (Fin (starInst Δ hΔ).D)) ×
      Fin (2 ^ B)))
    (hS : ∀ t, (∃ v : Fin (Δ + 1), ∀ t' ≤ t,
      ((graphAgentRun (starInst Δ hΔ) p c₀ t' i0).1.1 : Fin (Δ + 1)) ≠ v) →
      ∃ hlt : regCode p.usesReg (graphAgentRun (starInst Δ hΔ) p c₀ t i0).1.2.reg < 2 ^ B,
        (((graphAgentRun (starInst Δ hΔ) p c₀ t i0).2,
          (graphAgentRun (starInst Δ hΔ) p c₀ t i0).1.2.mem.data,
          (graphAgentRun (starInst Δ hΔ) p c₀ t i0).1.2.mem.entry),
          (⟨regCode p.usesReg (graphAgentRun (starInst Δ hΔ) p c₀ t i0).1.2.reg, hlt⟩ :
            Fin (2 ^ B))) ∈ S) :
    Δ ≤ S.card := by
  classical
  let w : GraphAgentInstance := starInst Δ hΔ
  let pos : ℕ → Fin (Δ + 1) := fun t => (graphAgentRun w p c₀ t i0).1.1
  -- the first visit of leaf `q + 1`, and the round before it
  have hleaf : ∀ q : Fin Δ, ∃ s, pos s = 0 ∧ pos (s + 1) = ⟨q.val + 1, by omega⟩ ∧
      ∀ t' ≤ s, pos t' ≠ ⟨q.val + 1, by omega⟩ := by
    intro q
    let leaf : Fin (Δ + 1) := ⟨q.val + 1, by omega⟩
    have hex : ∃ t, pos t = leaf := hvisit leaf
    let t := Nat.find hex
    have ht : pos t = leaf := Nat.find_spec hex
    have ht0 : t ≠ 0 := by
      intro h0
      have : pos 0 = leaf := by rw [← h0]; exact ht
      have h00 : pos 0 = 0 := hstart
      rw [h00] at this
      have := congrArg Fin.val this; simp [leaf] at this
    set s := t - 1 with hsdef
    have hts : t = s + 1 := by omega
    rw [hts] at ht
    have hprev : pos s ≠ leaf := Nat.find_min hex (by omega)
    refine ⟨s, ?_, ht, fun t' ht' => Nat.find_min hex (by omega)⟩
    have hround : (graphAgentRound w p (graphAgentRun w p c₀ s) i0).1.1 =
          (graphAgentRun w p c₀ s i0).1.1 ∨
        ∃ q, (graphAgentRound w p (graphAgentRun w p c₀ s) i0).1.1 =
          w.G.nbr (graphAgentRun w p c₀ s i0).1.1 q := by
      unfold graphAgentRound Common.step
      simp only [Set.mem_univ, ite_true]
      generalize ((p.toAlgorithm w).compute _ _).2.2 = act
      change AgentAct (Fin w.D) at act
      cases act with
      | stay => left; rfl
      | leave q =>
        by_cases hq : q.val < w.G.degree (graphAgentRun w p c₀ s i0).1.1
        · right; exact ⟨q, if_pos hq⟩
        · left; exact if_neg hq
      | terminate => left; rfl
    rcases hround with hs | ⟨q', hq'⟩
    · have hsl : pos s = leaf := by rw [← ht]; exact hs.symm
      exact absurd hsl hprev
    · by_contra hne
      have : pos (s + 1) = w.G.nbr (pos s) q' := hq'
      rw [ht] at this
      change leaf = (if pos s = 0 then _ else 0) at this
      simp only [hne, ↓reduceIte] at this
      have := congrArg Fin.val this; simp [leaf] at this
  choose s hs0 hs1 hbefore using hleaf
  have hS' := fun q : Fin Δ => hS (s q) ⟨_, hbefore q⟩
  choose hlt hmem using hS'
  let val : Fin Δ → (Fin p.states × Fin p.dataStates × Option (Fin w.D)) × Fin (2 ^ B) :=
    fun q =>
    let c := graphAgentRun w p c₀ (s q) i0
    ((c.2, c.1.2.mem.data, c.1.2.mem.entry), ⟨regCode p.usesReg c.1.2.reg, hlt q⟩)
  have hinj : Function.Injective val := by
    intro q q' hqq
    -- equal memory, equal position (the centre), equal label: equal configurations
    have hconf : graphAgentRun w p c₀ (s q) = graphAgentRun w p c₀ (s q') := by
      funext a
      rw [hsub a i0]
      have hp : (graphAgentRun w p c₀ (s q) i0).1.1 = (graphAgentRun w p c₀ (s q') i0).1.1 := by
        change pos (s q) = pos (s q'); rw [hs0, hs0]
      have hl : (graphAgentRun w p c₀ (s q) i0).1.2.label =
          (graphAgentRun w p c₀ (s q') i0).1.2.label := by
        rw [run_label, run_label]
      have hst := congrArg (fun x => x.1.1) hqq
      have hdat := congrArg (fun x => x.1.2.1) hqq
      have hent := congrArg (fun x => x.1.2.2) hqq
      have hrc := congrArg (fun x => (x.2 : ℕ)) hqq
      simp only [val] at hst hdat hent hrc
      exact Prod.ext (Prod.ext hp (light_ext _ _ hent hdat hl (regCode_injective _ hrc))) hst
    have hnext : pos (s q + 1) = pos (s q' + 1) := by
      change (graphAgentRound w p (graphAgentRun w p c₀ (s q)) i0).1.1 =
        (graphAgentRound w p (graphAgentRun w p c₀ (s q')) i0).1.1
      rw [hconf]
    rw [hs1, hs1] at hnext
    exact Fin.ext (by have := congrArg Fin.val hnext; simp at this; omega)
  have hc := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin Δ))) val
    (fun q _ => hmem q) (fun a _ b _ hab => hinj hab)
  simpa using hc

/-- `Δ ≤ A · 2^B` gives `⌊log₂ Δ⌋ ≤ ⌈log₂ A⌉ + B` (the bits of `A` memory values and a
`B`-bit register). -/
theorem log2_le_clog_add_of_le_mul_pow {Δ A B : ℕ} (h : Δ ≤ A * 2 ^ B) :
    Nat.log2 Δ ≤ Nat.clog 2 A + B := by
  have hle : Δ ≤ 2 ^ (Nat.clog 2 A + B) := by
    rw [pow_add]
    exact h.trans (Nat.mul_le_mul_right _ (Nat.le_pow_clog (by norm_num) A))
  rw [Nat.log2_eq_log_two]
  calc Nat.log 2 Δ ≤ Nat.log 2 (2 ^ (Nat.clog 2 A + B)) := Nat.log_mono_right hle
    _ = Nat.clog 2 A + B := Nat.log_pow (by norm_num) _

end MobilityMatters.Survey.Lemmas.GraphAgentStar

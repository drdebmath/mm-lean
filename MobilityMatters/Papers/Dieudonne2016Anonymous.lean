module

public import MobilityMatters.Papers.GatheringModel

@[expose] public section

/-!
# Anonymous meeting in networks (Dieudonné and Pelc, 2016)

Yoann Dieudonné and Andrzej Pelc, *Anonymous meeting in networks*, Journal of
Interconnection Networks 18(1-2), 2016 (arXiv:1111.0321v3).  The PDF is
`MobilityMatters/papers/Dieudonne2016Anonymous.arxiv.pdf`.

**Rewritten on 22 Oct 2026 on the faithful model `GatheringModel.lean`.**  The earlier version
of this file used its own model with the simultaneous wake-up built in, and its second case of
Lemma 3.1 was CONDITIONAL on a hypothesis `hhom` carrying the paper's induction; the audit
(`verify/papers-audit.md`) recorded this.  Here the model has the adversary's wake-up schedule,
dormant agents woken by visitors, the exchange of all information between co-located agents
(the paper's memory boxes), anonymity (labels in `Unit`: no agent can tell another apart
except by what it says), and the paper's induction is **proved**
(`GatheringModel.homologs_same`).  The earlier, tautological `no_universal_detection` is
removed (Theorem 4.1 is NOT STATED).

## The model (§1-§2), in `GatheringModel`

* the network is a port-labelled graph (ports `0..d-1` at a node of degree `d`, numbered
  independently at the two ends); the nodes are anonymous;
* at least two agents start at different nodes (`hinj`, `a ≠ b`); they are **anonymous**:
  their labels are in `Unit`, so the program, the perceptions and the messages cannot depend
  on who an agent is;
* synchronous rounds; an agent entering a node learns its degree and the port of entry;
  co-located agents exchange all their information (their memory and port of entry); agents
  crossing on an edge notice nothing (the perception only concerns the node);
* the adversary wakes some agents (`wake`); a dormant agent is woken by the first agent that
  visits its node; the memory is unlimited (any memory type);
* a configuration is **gatherable** if some algorithm (even dedicated to it) brings all the
  agents to one node, whatever the wake-up times chosen by the adversary (`Gatherable`).

## Correspondence

| paper statement (number, page) | Lean name | status |
|---|---|---|
| §1, p. 1-2, and §2, p. 4: the model; the memory as the sequence of memory boxes; the algorithm as a function of the memory | `GatheringModel.Algo`, `Instance`, `run`, `anonInstance` | DEFINED (faithful: wake-up schedule, dormant agents, exchange of information, anonymity; the memory type is arbitrary, so the paper's memories are an instance) |
| §1, p. 1: gatherable configuration | `Gatherable` | DEFINED |
| §2, p. 3: the view | `GatheringModel.SameView` | DEFINED (equality of the trees of port-labelled paths) |
| §2, p. 4: the enhanced view | `GatheringModel.SameEnhancedView` (labels in `Unit`: the binary marking) | DEFINED |
| §3, p. 5: condition G | `conditionG` | DEFINED |
| §3, p. 5, **Lemma 3.1**, first case: all agents have the same view; simultaneous wake-up; no two agents ever meet | `lemma3_1_case1` (from `GatheringModel.sameView_same`) | PROVED |
| §3, p. 5, **Lemma 3.1**, second case, first step: if two distinct agents have the same enhanced view then every agent has a homolog | `every_agent_has_homolog` | PROVED (on a connected network, as in the paper) |
| §3, p. 5, **Lemma 3.1**, second case, the induction: homologs have identical memories in every round (`hhom` of the earlier file), and never meet | `homologs_same_memory`, `lemma3_1_case2` (from `GatheringModel.homologs_same`) | PROVED |
| §3, p. 5, **Lemma 3.1**: a configuration that does not satisfy G is not gatherable | `lemma3_1` | PROVED |
| §3, p. 5, **Theorem 3.1**, "only if": a gatherable configuration satisfies G | `theorem3_1_only_if` | PROVED |
| §3, p. 5, **Theorem 3.1**, "if" and second part: the algorithm *Gathering-with-Detection* (Lemmas 3.2-3.4) | — | NOT STATED (the algorithm is not formalised) |
| §4, p. 15, **Theorem 4.1**: no universal algorithm for gathering with detection | — | NOT STATED (the earlier Lean lemma was a one-line rewrite and has been removed) |
| §4, p. 16-20: *Gathering-without-Detection*, Lemma 4.1 | — | NOT STATED |
| §5, p. 22: gathering with detection and leader election | — | NOT STATED |

## Notes on the formalisation

* Lemma 3.1 needs at least two agents (the paper's model assumes it): with a single agent
  every configuration is trivially gathered.  The Lean statements carry `a ≠ b`.
* The statements of Lemma 3.1 do not assume the network connected: the proofs do not need it
  (the paper's graphs are connected; the statements are therefore at least as strong).  Only
  `every_agent_has_homolog` uses connectivity.
* Non-vacuity of `Gatherable` (a configuration that some algorithm gathers under every
  wake-up schedule) is not witnessed in Lean: the "if" direction of Theorem 3.1 is not
  formalised.  Lemma 3.1 is an impossibility for the configurations it names, not a bound on
  a parameter.
* The paper's set of memory boxes is modelled as a `Finset` of messages, as in the paper (a
  set, not a multiset).

## Gaps and errors found in the paper

None.  The paper leaves implicit, in the second case, that the correspondence `B ↦ B′` given by
the enhanced view is preserved by the rounds; the formal proof (`GatheringModel.heard_subset`)
constructs `B′` from the walk `A → (meeting node) → B` and uses that the reverse of a walk
depends only on the view.  This is a matter of detail, not an error.
-/

set_option linter.unusedSectionVars false

namespace MobilityMatters.Papers.Dieudonne2016Anonymous

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Papers.GatheringModel

variable {V ι : Type} {D : ℕ} [Fintype ι]

/-- The instance of the paper: anonymous agents (labels in `Unit`), no Byzantine agent, the
starts and the wake-up times of the adversary.  (The fields for Byzantine agents are unused.) -/
def anonInstance {Mem : Type} (A : Algo Unit D Mem) (G : PortGraph V D) (start : ι → V)
    (wake : ι → Option ℕ) : Instance V Unit D Mem ι :=
  ⟨G, start, fun _ => (), wake, fun _ => false, fun _ _ => none, fun _ _ => (),
    fun _ _ => (none, A.init ())⟩

/-- A configuration is **gatherable** (§1): some deterministic algorithm, even dedicated to it,
brings all the agents to one node, whatever the wake-up times chosen by the adversary (which
wakes at least one agent). -/
def Gatherable (G : PortGraph V D) (start : ι → V) : Prop :=
  ∃ (Mem : Type) (A : Algo Unit D Mem), ∀ wake : ι → Option ℕ, (∃ i, (wake i).isSome) →
    ∃ t, AllMeet A (anonInstance A G start wake) t

/-- **Condition G** (§3): there exist agents with different views, and each agent has a unique
enhanced view. -/
def conditionG (G : PortGraph V D) (start : ι → V) : Prop :=
  (∃ a b, ¬ SameView G (start a) (start b)) ∧
    ∀ a b, SameEnhancedView G start (fun _ => ()) (start a) (start b) → a = b

/-- **Lemma 3.1, first case** (§3, p. 5): if all the agents have the same view, then with the
simultaneous wake-up no two agents ever meet, so the configuration is not gatherable. -/
theorem lemma3_1_case1 (G : PortGraph V D) (start : ι → V) (hinj : Function.Injective start)
    {a b : ι} (hab : a ≠ b) (hview : ∀ x y, SameView G (start x) (start y)) :
    ¬ Gatherable G start := by
  rintro ⟨Mem, A, hA⟩
  obtain ⟨t, v, hv⟩ := hA (fun _ => some 0) ⟨a, rfl⟩
  have h := sameView_same (A := A) (I := anonInstance A G start fun _ => some 0)
    (fun _ => rfl) (fun _ => rfl) hinj hview (fun _ _ => rfl) t a b
  exact apart_of_same_walk (I := anonInstance A G start fun _ => some 0) hinj hab
    (hview a b) t h.2 (by rw [hv a, hv b])

/-- **Lemma 3.1, second case, first step** (§3, p. 5): if two distinct agents have the same
enhanced view, then every agent has a homolog: another agent with the same enhanced view.
(The network is connected, as in the paper.) -/
theorem every_agent_has_homolog (G : PortGraph V D) (hconn : Connected G) (start : ι → V)
    (hinj : Function.Injective start) {a a' : ι} (haa' : a ≠ a')
    (h : SameEnhancedView G start (fun _ => ()) (start a) (start a')) (b : ι) :
    ∃ b', b' ≠ b ∧ SameEnhancedView G start (fun _ => ()) (start b) (start b') := by
  obtain ⟨q, hq, hqb⟩ := hconn (start a) (start b)
  obtain ⟨b', hb', -⟩ := (h.2 q hq ()).1 ⟨b, hqb.symm, rfl⟩
  have hs : SameEnhancedView G start (fun _ => ()) (start b) (start b') := by
    rw [← hqb, hb']; exact h.along q hq
  refine ⟨b', fun he => haa' (hinj (h.1.eq_of_reach_eq q hq ?_)), hs⟩
  rw [hqb, ← hb', he]

/-- **Lemma 3.1, second case, the induction** (§3, p. 5: "it follows by induction on the round
number that their memory will be identical in every round"): with the simultaneous wake-up,
two agents with the same enhanced view have the same memory, and follow the same ports, in
every round.  This is the hypothesis `hhom` of the earlier version of this file, now proved. -/
theorem homologs_same_memory {Mem : Type} (A : Algo Unit D Mem) (G : PortGraph V D)
    (start : ι → V) (hinj : Function.Injective start) {a b : ι}
    (h : SameEnhancedView G start (fun _ => ()) (start a) (start b)) (t : ℕ) :
    (run A (anonInstance A G start fun _ => some 0) t).mem a =
      (run A (anonInstance A G start fun _ => some 0) t).mem b ∧
    (run A (anonInstance A G start fun _ => some 0) t).walk a =
      (run A (anonInstance A G start fun _ => some 0) t).walk b :=
  homologs_same (I := anonInstance A G start fun _ => some 0) (fun _ => rfl) (fun _ => rfl)
    hinj t a b h

/-- **Lemma 3.1, second case** (§3, p. 5): if two distinct agents have the same enhanced view,
they never meet under the simultaneous wake-up, so the configuration is not gatherable. -/
theorem lemma3_1_case2 (G : PortGraph V D) (start : ι → V) (hinj : Function.Injective start)
    {a b : ι} (hab : a ≠ b) (h : SameEnhancedView G start (fun _ => ()) (start a) (start b)) :
    ¬ Gatherable G start := by
  rintro ⟨Mem, A, hA⟩
  obtain ⟨t, v, hv⟩ := hA (fun _ => some 0) ⟨a, rfl⟩
  exact apart_of_same_walk (I := anonInstance A G start fun _ => some 0) hinj hab h.1 t
    (homologs_same_memory A G start hinj h t).2 (by rw [hv a, hv b])

/-- **Lemma 3.1** (§3, p. 5): a configuration of at least two agents that does not satisfy
condition G is not gatherable. -/
theorem lemma3_1 (G : PortGraph V D) (start : ι → V) (hinj : Function.Injective start)
    {a b : ι} (hab : a ≠ b) (hG : ¬ conditionG G start) : ¬ Gatherable G start := by
  by_cases hv : ∀ x y, SameView G (start x) (start y)
  · exact lemma3_1_case1 G start hinj hab hv
  · have h1 : ∃ x y, ¬ SameView G (start x) (start y) := by
      by_contra hc; push Not at hc; exact hv hc
    have h2 : ¬ ∀ x y, SameEnhancedView G start (fun _ => ()) (start x) (start y) → x = y :=
      fun h => hG ⟨h1, h⟩
    push Not at h2
    obtain ⟨x, y, hxy, hne⟩ := h2
    exact lemma3_1_case2 G start hinj hne hxy

/-- **Theorem 3.1, "only if"** (§3, p. 5): a gatherable configuration of at least two agents
satisfies condition G. -/
theorem theorem3_1_only_if (G : PortGraph V D) (start : ι → V)
    (hinj : Function.Injective start) {a b : ι} (hab : a ≠ b) (hg : Gatherable G start) :
    conditionG G start := by
  by_contra h
  exact lemma3_1 G start hinj hab h hg

end MobilityMatters.Papers.Dieudonne2016Anonymous

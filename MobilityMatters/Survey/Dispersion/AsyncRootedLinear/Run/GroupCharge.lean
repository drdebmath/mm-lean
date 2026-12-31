module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.ChargeInv

@[expose] public section

/-!
# Runs of `rootedRule`: few settled agents stay behind (hub task 3507 split)

At a barrier after the start phase with an unsettled member, the settled agents (role `1`) are
at most the group members plus `3`. The settled agents are the root, the owner of the head and
the non-root owners that did not vacate at their first departure (`vacOK` false). Every one of
them except the head has departed (`dep = 1`; observed in simulation, hub task 3507 note).

Warning (hub task 3507, simulation): the charge "each staying non-root owner has a helper
anchored at it (`fLab = label + 2`)" is FALSE per agent; it fails at a child whose port `0` is a
loop and whose `f`-neighbour (port `1`) is its parent, e.g. a stayer with `loop0 = 1`,
`fLab = par + 1`. Also `#departed stayers ≤ #helpers` fails by up to `3`; the unsettled members
must be counted too. Over 700+ simulated runs (k ≤ 80, FSYNC / one-at-a-time / random halves),
`#settled ≤ #members + 2` held at every barrier.

| source | Lean name | status |
|---|---|---|

Model: fair SSYNC atomic LCM (finding A1), co-located lights only.  Graphs: no self-loops (hypothesis `hloop`;
source p. 5 "simple graph"; the loop witness of hub task 3723 is `Run/ChargeWitness.lean`).
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-! ## Proof (hub task 3545, 16 Dec 2026)

The proof charges the settled agents to helpers. `ChargeOk R t` (`Run/ChargeInv.lean`) says that
every settled agent, apart from at most three labels, has a helper anchored at it
(`fLab = label + 2`). Each helper is anchored at one label and labels are injective, so this is an
injection into the helpers, which are members.

| source | Lean name | status |
|---|---|---|
| (counting) `ChargeOk` gives settled ≤ members + 3 | `settled_le_of_chargeOk` | PROVED |
| [Pattanayak2025OptimalAsync] Thm 2 p. 19, for `rootedRule`: settled ≤ members + 3 at barriers | `rootedRule_settled_le_members` | PROVED (from `rootedRule_chargeOk`, `Run/ChargeInv.lean`, hub task 4095 done; standard axioms) |
-/

open Classical in
/-- **Counting from the charge**: if every settled agent outside three labels has a helper anchored
at it (`ChargeOk`), the settled agents are at most the members plus `3`. The map from such an
agent to its anchored helper is injective: the helper's `fLab` recovers the label, and labels are
injective (`R.hlab`). -/
theorem settled_le_of_chargeOk {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (t : ℕ) (h : ChargeOk R t) :
    (Finset.univ.filter (fun i => (R.lt t i).mem.data.val = 1)).card ≤
      (Finset.univ.filter (fun i => IsMember R t i)).card + 3 := by
  obtain ⟨hd, e, hc⟩ := h
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter (fun i => (R.lt t i).mem.data.val = 1))
    (fun i => R.lab i = 0 ∨ R.lab i = hd ∨ R.lab i = e)
  have h1 : ((Finset.univ.filter (fun i => (R.lt t i).mem.data.val = 1)).filter
      (fun i => R.lab i = 0 ∨ R.lab i = hd ∨ R.lab i = e)).card ≤ 3 := by
    calc _ ≤ ({0, hd, e} : Finset ℕ).card := by
          refine Finset.card_le_card_of_injOn R.lab (fun i hi => ?_) R.hlab.injOn
          have := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
          simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff]
          tauto
      _ ≤ 3 := Finset.card_le_three
  have hex : ∀ i ∈ (Finset.univ.filter (fun i => (R.lt t i).mem.data.val = 1)).filter
      (fun i => ¬ (R.lab i = 0 ∨ R.lab i = hd ∨ R.lab i = e)),
      ∃ j, (R.lt t j).mem.data.val = 3 ∧ (decode (R.lt t j).reg).fLab = R.lab i + 2 := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hi
    exact hc i hi.1 hi.2.1 hi.2.2.1 hi.2.2.2
  choose! f hf1 hf2 using hex
  have h2 : ((Finset.univ.filter (fun i => (R.lt t i).mem.data.val = 1)).filter
      (fun i => ¬ (R.lab i = 0 ∨ R.lab i = hd ∨ R.lab i = e))).card ≤
      (Finset.univ.filter (fun i => IsMember R t i)).card := by
    refine Finset.card_le_card_of_injOn f (fun i hi => ?_) (fun a ha b hb hab => ?_)
    · have := hf1 i (Finset.mem_coe.mp hi)
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
      exact Or.inr this
    · apply R.hlab
      have h3 := hf2 a (Finset.mem_coe.mp ha)
      have h4 := hf2 b (Finset.mem_coe.mp hb)
      rw [hab] at h3
      omega
  omega

open Classical in
/-- **Few settled agents**: at a barrier after the start phase with an unsettled member, the
settled agents are at most the group members plus `3`, on a graph without self-loops (`hloop`).
The source's graphs are simple ([Pattanayak2025OptimalAsync] p. 5); parallel links are excluded by
`PortGraph.nbr_inj`. Without `hloop` the bound is false: `Run/ChargeWitness.lean` (hub task 3723,
coordinator ruling 16 Dec 2026, decision 419). -/
theorem rootedRule_settled_le_members {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hloop : ∀ x (p : Fin D), p.val < R.G.degree x → R.G.nbr x p ≠ x)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 : ℕ} (hinit : InitState R t0) :
    ∀ t, t0 ≤ t → Barrier R t → (∃ i, (R.lt t i).mem.data.val = 2) →
      (Finset.univ.filter (fun i => (R.lt t i).mem.data.val = 1)).card ≤
        (Finset.univ.filter (fun i => IsMember R t i)).card + 3 := by
  intro t ht hb h2
  exact settled_le_of_chargeOk R t (rootedRule_chargeOk R hloop hroot hinit t ht hb h2)

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

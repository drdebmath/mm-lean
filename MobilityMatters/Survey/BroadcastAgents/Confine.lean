module

public import MobilityMatters.Survey.BroadcastAgents.HoleProgram

@[expose] public section

/-!
# Confinement: the common step of the region adversaries (rows 14 and 19)

The two adversaries of `BipartiteLower.lean` ([Das2026Broadcast], Lemma 6.3) and
`GridLower.lean` (Lemmas 5.4–5.5) are of one kind.  The nodes are split into regions; in every
round the snapshot keeps an edge between two regions only when its end is a **hole** (a node
with no agent).  Then no agent changes region in that round (`region_next`): an agent moves
along one edge of the snapshot or stays, and an edge leaving its region would start at its own
node, which is not a hole.  If the source agent's region holds no ignorant agent, the source
agent meets nobody (`informed_next_of_sep`), and an invariant kept in every round shows that
broadcast never happens (`never_broadcast`).
-/

namespace MobilityMatters.Survey.BroadcastAgents.Confine

open MobilityMatters.Assemble.BroadcastAgents
open MobilityMatters.Survey.BroadcastAgents.HoleProgram

/-- **One round moves an agent along one edge of the snapshot, or not at all.** -/
theorem next_pos_cases (alg : BAlgorithm) {n : ℕ} (G H : SimpleGraph (Fin n))
    (s : BState n alg.agents) (a : Fin alg.agents) :
    (s.next alg G H).pos a = s.pos a ∨ H.Adj (s.pos a) ((s.next alg G H).pos a) := by
  change moveTo H (s.pos a) _ = s.pos a ∨ H.Adj (s.pos a) (moveTo H (s.pos a) _)
  rcases moveTo_cases H (s.pos a) (alg.step n G ⟨H, s.pos, s.informed⟩ s.hist a) with
    ⟨hadj, heq⟩ | heq
  · right; rw [heq]; exact hadj
  · left; exact heq

/-- **No agent changes region** when every edge of the snapshot between two regions starts at
a hole. -/
theorem region_next {α : Type*} (alg : BAlgorithm) {n : ℕ} (G H : SimpleGraph (Fin n))
    (s : BState n alg.agents) (R : Fin n → α)
    (hH : ∀ u v, H.Adj u v → R u ≠ R v → IsHole s.pos u) (a : Fin alg.agents) :
    R ((s.next alg G H).pos a) = R (s.pos a) := by
  rcases next_pos_cases alg G H s a with h | h
  · rw [h]
  · by_contra hne
    exact hH _ _ h (Ne.symm hne) a rfl

/-- **The source agent meets nobody** when, after the round, it is in a region of its own: an
agent informed after the round was informed before. -/
theorem informed_next_of_sep {α : Type*} (alg : BAlgorithm) {n : ℕ} (G H : SimpleGraph (Fin n))
    (s : BState n alg.agents) (src : Fin alg.agents) (R : Fin n → α)
    (honly : ∀ a, a ≠ src → ¬ s.informed a)
    (hsep : ∀ a, a ≠ src → R ((s.next alg G H).pos a) ≠ R ((s.next alg G H).pos src))
    (a : Fin alg.agents) (ha : a ≠ src) : ¬ (s.next alg G H).informed a := by
  rintro (h | ⟨b, hb, hba⟩)
  · exact honly a ha h
  · have hbs : b = src := by
      by_contra hne; exact honly b hne hb
    subst hbs
    exact hsep a ha (congrArg R hba).symm

/-- **Broadcast never happens** when an invariant holds at the start, is kept by every round
against the adversary, and leaves some agent uninformed. -/
theorem never_broadcast (alg : BAlgorithm) {n : ℕ} (G : SimpleGraph (Fin n))
    (start : Fin alg.agents → Fin n) (adv : BAdversary n alg.agents)
    (Inv : BState n alg.agents → Prop) (h0 : Inv (initState start))
    (hstep : ∀ s, Inv s → Inv (s.next alg G (adv s))) (hno : ∀ s, Inv s → ¬ Broadcast s) :
    ∀ r, ¬ Broadcast (run alg G start adv r) := by
  have hinv : ∀ r, Inv (run alg G start adv r) := by
    intro r
    induction r with
    | zero => exact h0
    | succ r ih => exact hstep _ ih
  exact fun r => hno _ (hinv r)

/-- An adversary that is a connected spanning subgraph of `G` in every state is admissible in
every variant with 1-interval dynamics. -/
theorem advOk_of (ax : BroadcastAxes) (hdyn : ax.dynamics = .oneInterval) {n k : ℕ}
    {G : SimpleGraph (Fin n)} (adv : BAdversary n k) (hle : ∀ s, adv s ≤ G)
    (hconn : ∀ s, (adv s).Connected) : AdvOk ax G adv :=
  fun s => ⟨hle s, hconn s, fun h => absurd (hdyn.symm.trans h) (by decide)⟩

end MobilityMatters.Survey.BroadcastAgents.Confine

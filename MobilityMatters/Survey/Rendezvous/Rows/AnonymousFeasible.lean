module

public import MobilityMatters.Formalization.Bound.Rendezvous.Anonymous
public import MobilityMatters.Survey.Rendezvous.Shared.TwopathInstanceok

@[expose] public section

/-!
# Anonymous rendezvous from every feasible delayed start ([Pelc2019Time] Thm 3.1, Cor 3.1)

Hub task #6712: the row `obligation_Pelc2019Time_anonymous_1`, read on `model_anonymous_feasible`
(the runs whose delay between the agents is feasible: nonsymmetric starts, or delay at least
`Shrink`).

| source | Lean | status |
|---|---|---|
| [Pelc2019Time] Cor 3.1 part 1 (PDF p.9), sufficiency, on the solo runs: they meet for every feasible delay | `solo_meet` | PROVED |
| the meeting time is bounded over all feasible delays of one instance | `solo_meet_bounded` | PROVED |
| [Pelc2019Time] Thm 3.1, Cor 3.1: one algorithm meets on every feasible run | `obligation_Pelc2019Time_anonymous_1_at_model` | PROVED |
| the time `(n+τ)^{O(n+τ)}` of [Pelc2019Time] | none | NOT STATED |

**The algorithm.**  It is not UniversalRV, but it has the same skeleton: phases that run through all
hypotheses, each phase of a duration that does not depend on the agent, each ending at the
start node, so the delay between the agents is the same in every phase.  Phase `k` decodes `k` to
`(α, τ, γ₁, γ₂)`: follow the ports `α`; if the observed degrees and entry ports are `τ`, follow
`γ₁`, otherwise `γ₂` (`none` is a stay); then walk back through the recorded entry ports.
* Nonsymmetric starts: `α` tells the start nodes apart, the earlier agent stays, the later one walks
  to it.
* Symmetric starts, delay `δ ≥ Shrink`: after `α` the agents' nodes are at distance `≤ δ`; both
  walk a shortest path from the earlier agent's node to the later one's, and wait `δ` rounds.

**The register.**  It holds the phase and the observations of the phase, and grows with time.  It
is bounded over all feasible delays of an instance: for a large delay the earlier agent reaches
the start node of the later one while that one is dormant (a dormant agent occupies its node in
the model), finitely many delays remain, and an agent that sees company never moves or writes again.

**Declared deviations.**  Meeting a dormant agent counts (engine finding GA-delay-dormant-meeting).
The register bound rests on it; the meeting itself does not (`solo_meet` gives it with
both agents following their phases).  Two-agent row.

**Import closure**: 62 files (budget 60).  The mandatory statement file
`Formalization/Bound/Rendezvous/Anonymous.lean` has 61 by itself; this file adds no other import.
-/

namespace MobilityMatters.Survey.Rendezvous.Rows.AnonymousFeasible

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Survey.Rendezvous.FeasibleStarts

/-! ### The rule of one agent -/

/-- The observations of a phase: degrees and entry ports, the latest first. -/
abbrev Tr : Type := List (ℕ × Option ℕ)

/-- The state of an agent: the phase, and the observations, on the way out (`inl`) or those
still to be walked back (`inr`). -/
abbrev RvState : Type := ℕ × (Tr ⊕ Tr)

/-- The data of a phase: the ports `α`, the expected observations `τ`, and the two continuations. -/
abbrev Phase : Type := List ℕ × Tr × List (Option ℕ) × List (Option ℕ)

/-- The phase number `k`: every phase has a number. -/
def phase (k : ℕ) : Phase := Denumerable.ofNat Phase k

/-- The length of the way out of a phase. -/
def plen (P : Phase) : ℕ := P.1.length + max P.2.2.1.length P.2.2.2.length

/-- The next port of the way out (`none`: stay), from the observations so far. -/
def plan (P : Phase) (tr : Tr) : Option ℕ :=
  if tr.length < P.1.length then P.1[tr.length]?
  else if tr.drop (tr.length - P.1.length) = P.2.1 then
    P.2.2.1.getD (tr.length - P.1.length) none
  else P.2.2.2.getD (tr.length - P.1.length) none

/-- The action of an optional port. -/
def toAct (D : ℕ) : Option ℕ → AgentAct (Fin D)
  | none => .stay
  | some p => if h : p < D then .leave ⟨p, h⟩ else .stay

/-- The entry port an agent records for its next move, from the degree and the arrival ports. -/
def seenEntry (D d : ℕ) (arr : Fin D → Fin D) : Option ℕ → Option ℕ
  | none => none
  | some p => if h : p < D ∧ p < d then some (arr ⟨p, h.1⟩).val else none

/-- A deterministic rule: degree bound, degree, arrival ports, state ↦ next state and action. -/
abbrev Rule (St : Type) : Type :=
  (D : ℕ) → ℕ → (Fin D → Fin D) → St → St × AgentAct (Fin D)

/-- **The rule of the algorithm**: walk out by the plan of the phase, walk back, next phase. -/
def rvRule : Rule RvState := fun D d arr s =>
  match s with
  | (k, .inl tr) =>
    if tr.length < plen (phase k) then
      ((k, .inl ((d, seenEntry D d arr (plan (phase k) tr)) :: tr)), toAct D (plan (phase k) tr))
    else ((k, .inr tr), .stay)
  | (k, .inr []) => ((k + 1, .inl []), .stay)
  | (k, .inr (q :: tr)) => ((k, .inr tr), toAct D q.2)

section solo

variable {V : Type*} {D : ℕ} (G : PortGraph V D)

/-- The arrival ports the engine shows at `v`. -/
def arrivalAt (v : V) : Fin D → Fin D := fun q => if q.val < G.degree v then G.rev v q else q

/-- Where an action takes the agent; a port the node does not have is a stay.  The map of
`RetraceWalk.actMove`, stated here to keep the import closure small. -/
def actMove (v : V) : AgentAct (Fin D) → V
  | .leave p => if p.val < G.degree v then G.nbr v p else v
  | .stay => v
  | .terminate => v

/-- One step of the solo run of a rule. -/
def step {St : Type} (dec : Rule St) (x : V × St) : V × St :=
  (actMove G x.1 (dec D (G.degree x.1) (arrivalAt G x.1) x.2).2,
    (dec D (G.degree x.1) (arrivalAt G x.1) x.2).1)

/-- One optional port step. -/
def ostep (v : V) : Option ℕ → V
  | none => v
  | some p => portStep G v p

/-- The entry port of an optional port step. -/
def oentry (v : V) : Option ℕ → Option ℕ
  | none => none
  | some p => entryPort G v p

theorem actMove_toAct (v : V) (o : Option ℕ) :
    actMove G v (toAct D o) = ostep G v o := by
  cases o with
  | none => rfl
  | some p =>
    have hle := G.degree_le v
    unfold toAct ostep portStep
    by_cases h : p < G.degree v
    · have hD : p < D := by omega
      simp [h, hD, actMove]
    · by_cases hD : p < D <;> simp [h, hD, actMove]

theorem seenEntry_eq (v : V) (o : Option ℕ) :
    seenEntry D (G.degree v) (arrivalAt G v) o = oentry G v o := by
  cases o with
  | none => rfl
  | some p =>
    have hle := G.degree_le v
    unfold seenEntry oentry entryPort arrivalAt
    by_cases h : p < G.degree v
    · have hD : p < D := by omega
      simp [h, hD]
    · simp [h]

/-- Leaving through the recorded entry port undoes the step. -/
theorem ostep_back (v : V) (o : Option ℕ) : ostep G (ostep G v o) (oentry G v o) = v := by
  cases o with
  | none => rfl
  | some p =>
    by_cases h : p < G.degree v
    · have hD : p < D := lt_of_lt_of_le h (G.degree_le v)
      have h1 : ostep G v (some p) = G.nbr v ⟨p, hD⟩ := by simp [ostep, portStep, h]
      have h2 : oentry G v (some p) = some (G.rev v ⟨p, hD⟩).val := by
        simp [oentry, entryPort, h]
      have h3 := G.rev_valid v ⟨p, hD⟩ h
      rw [h1, h2]
      have h4 : ostep G (G.nbr v ⟨p, hD⟩) (some (G.rev v ⟨p, hD⟩).val) =
          G.nbr (G.nbr v ⟨p, hD⟩) (G.rev v ⟨p, hD⟩) := by
        simp only [ostep, portStep]
        exact dite_eq_left h3
      rw [h4]
      exact G.rev_spec v ⟨p, hD⟩ h
    · have h1 : ostep G v (some p) = v := by simp [ostep, portStep, h]
      have h2 : oentry G v (some p) = none := by simp [oentry, entryPort, h]
      rw [h1, h2]; rfl

theorem step_out (x : V) (k : ℕ) (tr : Tr) (h : tr.length < plen (phase k)) :
    step G rvRule (x, (k, .inl tr)) =
      (ostep G x (plan (phase k) tr),
        (k, .inl ((G.degree x, oentry G x (plan (phase k) tr)) :: tr))) := by
  simp only [step, rvRule, h, ite_true, actMove_toAct, seenEntry_eq]

theorem step_turn (x : V) (k : ℕ) (tr : Tr) (h : ¬ tr.length < plen (phase k)) :
    step G rvRule (x, (k, .inl tr)) = (x, (k, .inr tr)) := by
  simp only [step, rvRule, h, ite_false, actMove]

theorem step_next (x : V) (k : ℕ) :
    step G rvRule (x, (k, .inr [])) = (x, (k + 1, .inl [])) := rfl

theorem step_back (x : V) (k : ℕ) (q : ℕ × Option ℕ) (tr : Tr) :
    step G rvRule (x, (k, .inr (q :: tr))) = (ostep G x q.2, (k, .inr tr)) := by
  simp only [step, rvRule, actMove_toAct]

/-- The way out of a phase from `u`: node and observations after `j` steps. -/
def out (P : Phase) (u : V) : ℕ → V × Tr
  | 0 => (u, [])
  | j + 1 => (ostep G (out P u j).1 (plan P (out P u j).2),
      (G.degree (out P u j).1, oentry G (out P u j).1 (plan P (out P u j).2)) :: (out P u j).2)

theorem out_length (P : Phase) (u : V) (j : ℕ) : (out G P u j).2.length = j := by
  induction j with
  | zero => rfl
  | succ j ih => simp [out, ih]

/-- The node the recorded observations lead back to. -/
def goBack : V → Tr → V
  | x, [] => x
  | x, q :: tr => goBack (ostep G x q.2) tr

theorem goBack_out (P : Phase) (u : V) (j : ℕ) : goBack G (out G P u j).1 (out G P u j).2 = u := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [out, goBack, ostep_back]
    exact ih

theorem run_out (k : ℕ) (u : V) (j : ℕ) (hj : j ≤ plen (phase k)) :
    (step G rvRule)^[j] (u, (k, .inl [])) =
      ((out G (phase k) u j).1, (k, .inl (out G (phase k) u j).2)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega),
      step_out G _ _ _ (by rw [out_length]; omega)]
    rfl

theorem run_back (k : ℕ) : ∀ (tr : Tr) (x : V),
    (step G rvRule)^[tr.length] (x, (k, .inr tr)) = (goBack G x tr, (k, .inr []))
  | [], _ => rfl
  | q :: tr, x => by
    rw [List.length_cons, Function.iterate_succ_apply, step_back, run_back k tr]
    rfl

/-- The first round of phase `k`, in the agent's own time. -/
def phaseStart : ℕ → ℕ
  | 0 => 0
  | k + 1 => (1 + plen (phase k) + 1 + plen (phase k)) + phaseStart k

/-- **Every phase starts at the start node, at a time that does not depend on the agent.** -/
theorem run_phaseStart (u : V) (k : ℕ) :
    (step G rvRule)^[phaseStart k] (u, (0, .inl [])) = (u, (k, .inl [])) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hl := out_length G (phase k) u (plen (phase k))
    have hb := run_back G k (out G (phase k) u (plen (phase k))).2
      (out G (phase k) u (plen (phase k))).1
    rw [hl, goBack_out] at hb
    rw [phaseStart, Function.iterate_add_apply, ih, Function.iterate_add_apply,
      run_out G k u _ le_rfl, Function.iterate_add_apply, Function.iterate_one,
      step_turn G _ _ _ (by rw [hl]; omega), Function.iterate_add_apply, hb,
      Function.iterate_one, step_next]

/-- The node of the solo run at the agent's own time `t`. -/
def pos (u : V) (t : ℕ) : V := ((step G rvRule)^[t] (u, ((0, .inl []) : RvState))).1

theorem pos_phase (u : V) (k j : ℕ) (hj : j ≤ plen (phase k)) :
    pos G u (phaseStart k + j) = (out G (phase k) u j).1 := by
  rw [pos, add_comm, Function.iterate_add_apply, run_phaseStart, run_out G k u j hj]

/-! ### What the way out does -/

/-- The observations along a port sequence, in order. -/
def seen : V → List ℕ → Tr
  | _, [] => []
  | v, p :: ps => (G.degree v, entryPort G v p) :: seen (portStep G v p) ps

theorem walk_snoc (p : ℕ) : ∀ (β : List ℕ) (u : V),
    portWalk G u (β ++ [p]) = portStep G (portWalk G u β) p
  | [], _ => rfl
  | q :: β, u => by
    rw [List.cons_append, portWalk, portWalk, walk_snoc p β]

theorem seen_snoc (p : ℕ) : ∀ (β : List ℕ) (u : V),
    seen G u (β ++ [p]) =
      seen G u β ++ [(G.degree (portWalk G u β), entryPort G (portWalk G u β) p)]
  | [], _ => rfl
  | q :: β, u => by
    rw [List.cons_append, seen, seen, portWalk, seen_snoc p β, List.cons_append]

/-- Equal observations along `α` and one more port give equal traces along `α`. -/
theorem trace_eq_of_seen (p : ℕ) : ∀ (α : List ℕ) (u v : V),
    seen G u (α ++ [p]) = seen G v (α ++ [p]) → portTrace G u α = portTrace G v α
  | [], u, v, h => by
    simp only [List.nil_append, seen, List.cons.injEq, Prod.mk.injEq] at h
    simp only [portTrace, h.1.1]
  | q :: α, u, v, h => by
    simp only [List.cons_append, seen, List.cons.injEq] at h
    simp only [portTrace, h.1, trace_eq_of_seen p α _ _ h.2]

theorem out_first (P : Phase) (u : V) (j : ℕ) (hj : j ≤ P.1.length) :
    out G P u j = (portWalk G u (P.1.take j), (seen G u (P.1.take j)).reverse) := by
  induction j with
  | zero => simp [out, portWalk, seen]
  | succ j ih =>
    have hlt : j < P.1.length := by omega
    have hp : plan P (out G P u j).2 = some P.1[j] := by
      unfold plan
      rw [out_length]
      simp [hlt]
    have ht : P.1.take (j + 1) = P.1.take j ++ [P.1[j]] := by
      rw [List.take_succ_eq_append_getElem hlt]
    simp only [out]
    rw [hp, ih (by omega), ht, walk_snoc, seen_snoc, List.reverse_append]
    rfl

/-- The continuation an agent from `u` follows after `α`. -/
def cont (P : Phase) (u : V) : List (Option ℕ) :=
  if (seen G u P.1).reverse = P.2.1 then P.2.2.1 else P.2.2.2

/-- The node after `i` steps of a continuation (stays after its end). -/
def contPos (x : V) (γ : List (Option ℕ)) : ℕ → V
  | 0 => x
  | i + 1 => ostep G (contPos x γ i) (γ.getD i none)

theorem out_second (P : Phase) (u : V) (i : ℕ) :
    (out G P u (P.1.length + i)).1 = contPos G (portWalk G u P.1) (cont G P u) i ∧
      (out G P u (P.1.length + i)).2.drop i = (seen G u P.1).reverse := by
  induction i with
  | zero =>
    have h := out_first G P u P.1.length le_rfl
    rw [List.take_length] at h
    simp [h, contPos]
  | succ i ih =>
    obtain ⟨h1, h2⟩ := ih
    have hp : plan P (out G P u (P.1.length + i)).2 = (cont G P u).getD i none := by
      unfold plan cont
      rw [out_length, Nat.add_sub_cancel_left, h2]
      simp only [show ¬ P.1.length + i < P.1.length by omega, ite_false]
      split_ifs <;> rfl
    rw [← Nat.add_assoc]
    simp only [out, contPos]
    rw [hp, h1]
    exact ⟨rfl, by rw [List.drop_succ_cons]; exact h2⟩

/-- A continuation that is a port sequence followed by stays reaches its end and stays there. -/
theorem contPos_ports (x : V) (β : List ℕ) (m i : ℕ) (hi : β.length ≤ i) :
    contPos G x (β.map some ++ List.replicate m none) i = portWalk G x β := by
  have h1 : ∀ i ≤ β.length,
      contPos G x (β.map some ++ List.replicate m none) i = portWalk G x (β.take i) := by
    intro i hi
    induction i with
    | zero => simp [contPos, portWalk]
    | succ i ih =>
      have hlt : i < β.length := by omega
      rw [contPos, ih (by omega), List.take_succ_eq_append_getElem hlt, walk_snoc]
      have : (β.map some ++ List.replicate m none).getD i none = some β[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hlt)]
        simp [hlt]
      rw [this]; rfl
  induction i, hi using Nat.le_induction with
  | base => rw [h1 _ le_rfl, List.take_length]
  | succ i hi ih =>
    have : (β.map some ++ List.replicate m none).getD i none = none := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simpa using hi)]
      rw [List.getElem?_replicate]
      split_ifs <;> rfl
    rw [contPos, this]
    exact ih

/-- The node of the solo run in the phase with data `P`, after `α`. -/
theorem pos_cont (P : Phase) (u : V) (i : ℕ) (hi : i ≤ max P.2.2.1.length P.2.2.2.length) :
    pos G u (phaseStart (Encodable.encode P) + (P.1.length + i)) =
      contPos G (portWalk G u P.1) (cont G P u) i := by
  have hP : phase (Encodable.encode P) = P := Denumerable.ofNat_encode P
  rw [pos_phase G u _ _ (by rw [hP]; unfold plen; omega), hP]
  exact (out_second G P u i).1

/-- A walk of the underlying graph as a port sequence of the same length. -/
theorem ports_of_walk (H : SimpleGraph V)
    (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w) :
    ∀ {x y : V} (q : H.Walk x y), ∃ β : List ℕ, portWalk G x β = y ∧ β.length = q.length := by
  intro x y q
  induction q with
  | nil => exact ⟨[], rfl, rfl⟩
  | @cons a b c hab q ih =>
    obtain ⟨β, h1, h2⟩ := ih
    obtain ⟨p, hp, hpb⟩ := (compat a b).1 hab
    refine ⟨p.val :: β, ?_, by simp [h2]⟩
    have : portStep G a p.val = b := by
      unfold portStep
      exact (dite_eq_left hp).trans hpb
    rw [portWalk, this, h1]

/-- **The solo runs meet for every feasible delay** ([Pelc2019Time] Cor 3.1, sufficiency): the
agent from `u` wakes first, the one from `v` wakes `δ` rounds later; the starts have different
views, or some common port sequence brings them within distance `δ`. -/
theorem solo_meet (H : SimpleGraph V)
    (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
    (hconn : H.Connected) (u v : V) (δ : ℕ)
    (hf : ¬ EqualViews G u v ∨ ∃ α, H.dist (portWalk G u α) (portWalk G v α) ≤ δ) :
    ∃ t, δ ≤ t ∧ pos G u t = pos G v (t - δ) := by
  rcases hf with hne | ⟨α, hα⟩
  · obtain ⟨α₀, h₀⟩ := not_forall.1 hne
    let α := α₀ ++ [0]
    have hs : seen G u α ≠ seen G v α := fun h => h₀ (trace_eq_of_seen G 0 α₀ u v h)
    obtain ⟨q⟩ := hconn.preconnected (portWalk G v α) (portWalk G u α)
    obtain ⟨β, hβ, -⟩ := ports_of_walk G H compat q
    let P : Phase := (α, (seen G u α).reverse, [], β.map some ++ List.replicate δ none)
    have hlen : max P.2.2.1.length P.2.2.2.length = β.length + δ := by simp [P]
    have hu : cont G P u = [].map some ++ List.replicate 0 none := by simp [cont, P]
    have hv : cont G P v = β.map some ++ List.replicate δ none := by
      have : ¬ (seen G v α).reverse = (seen G u α).reverse :=
        fun h => hs (List.reverse_injective h).symm
      simp only [cont, P, this, ite_false]
    refine ⟨phaseStart (Encodable.encode P) + (P.1.length + (β.length + δ)), by omega, ?_⟩
    rw [show phaseStart (Encodable.encode P) + (P.1.length + (β.length + δ)) - δ =
      phaseStart (Encodable.encode P) + (P.1.length + β.length) by omega,
      pos_cont G P u _ hlen.ge, pos_cont G P v _ (by omega), hu, hv,
      contPos_ports G _ _ _ _ (Nat.zero_le _), contPos_ports G _ _ _ _ le_rfl]
    exact hβ.symm
  · obtain ⟨q, hq⟩ := hconn.exists_walk_length_eq_dist (portWalk G u α) (portWalk G v α)
    obtain ⟨β, hβ, hl⟩ := ports_of_walk G H compat q
    let γ := β.map some ++ List.replicate δ none
    let P : Phase := (α, [], γ, γ)
    have hlen : max P.2.2.1.length P.2.2.2.length = β.length + δ := by simp [P, γ]
    have hc : ∀ x, cont G P x = γ := fun x => by simp [cont, P]
    refine ⟨phaseStart (Encodable.encode P) + (P.1.length + δ), by omega, ?_⟩
    rw [show phaseStart (Encodable.encode P) + (P.1.length + δ) - δ =
      phaseStart (Encodable.encode P) + (P.1.length + 0) by omega,
      pos_cont G P u _ (by omega), pos_cont G P v _ (Nat.zero_le _), hc, hc,
      contPos_ports G _ _ _ _ (by omega)]
    exact hβ

/-- The solo run from `u` visits every node `v`. -/
theorem solo_visits (H : SimpleGraph V)
    (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
    (hconn : H.Connected) (u v : V) : ∃ t, pos G u t = v := by
  obtain ⟨q⟩ := hconn.preconnected u v
  obtain ⟨β, hβ, -⟩ := ports_of_walk G H compat q
  let γ := β.map some ++ List.replicate 0 none
  let P : Phase := ([], [], γ, γ)
  have hc : cont G P u = γ := by simp [cont, P]
  refine ⟨phaseStart (Encodable.encode P) + (P.1.length + β.length), ?_⟩
  rw [pos_cont G P u _ (by simp [P, γ]), hc, contPos_ports G _ _ _ _ le_rfl]
  exact hβ

/-- **One bound for all feasible delays**: for a large delay the earlier agent reaches the start
node of the later one while it is dormant (`t - δ = 0`); finitely many delays remain. -/
theorem solo_meet_bounded (H : SimpleGraph V)
    (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
    (hconn : H.Connected) (u v : V) :
    ∃ K, ∀ δ, (¬ EqualViews G u v ∨ ∃ α, H.dist (portWalk G u α) (portWalk G v α) ≤ δ) →
      ∃ t ≤ K, pos G u t = pos G v (t - δ) := by
  classical
  obtain ⟨T, hT⟩ := solo_visits G H compat hconn u v
  have hex : ∀ δ, ∃ t, (¬ EqualViews G u v ∨
      ∃ α, H.dist (portWalk G u α) (portWalk G v α) ≤ δ) → pos G u t = pos G v (t - δ) := by
    intro δ
    by_cases hf : ¬ EqualViews G u v ∨ ∃ α, H.dist (portWalk G u α) (portWalk G v α) ≤ δ
    · obtain ⟨t, -, ht⟩ := solo_meet G H compat hconn u v δ hf
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hf⟩
  choose g hg using hex
  refine ⟨max T ((Finset.range T).sup g), fun δ hf => ?_⟩
  by_cases hδ : δ < T
  · exact ⟨g δ, le_max_of_le_right (Finset.le_sup (f := g) (Finset.mem_range.2 hδ)), hg δ hf⟩
  · refine ⟨T, le_max_left _ _, ?_⟩
    rw [hT, show T - δ = 0 by omega]
    rfl

end solo

/-! ### The engine -/

open MobilityMatters.Common MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Assemble.GraphAgents.Compose MobilityMatters.Survey.Rendezvous.Models

/-- **The program**: the state of the rule in the register; an agent that sees another agent at its
node stays and writes nothing. -/
def rvProgram : GraphAgentProgram where
  agents := 2
  hagents := by decide
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, (Encodable.encode ((0, .inl []) : RvState) : ℕ)⟩
  compute := fun D _ snap =>
    if 2 ≤ snap.extra then (0, snap.own, .stay)
    else
      (0, { snap.own with
          reg := (Encodable.encode (rvRule D snap.degree snap.arrival
            (Denumerable.ofNat RvState snap.own.reg)).1 : ℕ) },
        (rvRule D snap.degree snap.arrival (Denumerable.ofNat RvState snap.own.reg)).2)

/-- The program, with an output channel that produces nothing. -/
def rvAlgorithm : GraphAgentAlgorithm where
  program := rvProgram
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- The algorithm of the row: the program is silent. -/
noncomputable def rvAlgo : model_anonymous_feasible.Algo := ⟨rvAlgorithm, fun _ _ _ _ => rfl⟩

/-- The configurations of the program on an instance. -/
abbrev RvConf (w : GraphAgentInstance) : Type :=
  Common.Configuration (graphAgentSystem w rvProgram) rvProgram.stateType

/-- The node and the state of an agent. -/
def stateAt {w : GraphAgentInstance} (c : RvConf w)
    (i : Fin rvProgram.agents) : Fin w.n × RvState :=
  ((c i).1.1, Denumerable.ofNat RvState (c i).1.2.reg)

private theorem two_agents (a b x : Fin rvProgram.agents) (hab : a ≠ b) : x = a ∨ x = b := by
  have ha : a.val < 2 := a.isLt
  have hb : b.val < 2 := b.isLt
  have hx : x.val < 2 := x.isLt
  have : a.val ≠ b.val := fun h => hab (Fin.ext h)
  rcases (by omega : x.val = a.val ∨ x.val = b.val) with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

private theorem look_extra {w : GraphAgentInstance} (adv : (graphAgentSystem w rvProgram).Adv)
    (c : RvConf w) (i : Fin rvProgram.agents) :
    ((graphAgentSystem w rvProgram).look adv (fun j => (c j).1) i).extra =
      (@Finset.filter _ (fun a => @Eq (Fin w.n) (c a).1.1 (c i).1.1)
        (fun _ => instDecidableEqFin w.n _ _) Finset.univ).card := rfl

private theorem extra_lt_two {w : GraphAgentInstance} (adv : (graphAgentSystem w rvProgram).Adv)
    (c : RvConf w) {a b : Fin rvProgram.agents} (hab : a ≠ b)
    (hne : (c a).1.1 ≠ (c b).1.1) :
    ((graphAgentSystem w rvProgram).look adv (fun j => (c j).1) b).extra < 2 := by
  rw [look_extra]
  have : (@Finset.filter _ (fun x => @Eq (Fin w.n) (c x).1.1 (c b).1.1)
      (fun _ => instDecidableEqFin w.n _ _) Finset.univ) = {b} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hx
      by_contra hxb
      have hxa : x = a := (two_agents a b x hab).resolve_right hxb
      exact hne (hxa ▸ hx)
    · rintro rfl; rfl
  rw [this, Finset.card_singleton]
  omega

private theorem two_le_extra {w : GraphAgentInstance} (adv : (graphAgentSystem w rvProgram).Adv)
    (c : RvConf w) {a b : Fin rvProgram.agents} (hab : a ≠ b)
    (heq : (c a).1.1 = (c b).1.1) :
    2 ≤ ((graphAgentSystem w rvProgram).look adv (fun j => (c j).1) b).extra := by
  rw [look_extra, ← Finset.card_pair hab]
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases hx with rfl | rfl
  · exact heq
  · rfl

/-- An agent that sees another agent at its node keeps its node and its light. -/
private theorem step_still {w : GraphAgentInstance} (active : Set (Fin rvProgram.agents))
    (adv : (graphAgentSystem w rvProgram).Adv) (c : RvConf w)
    (i : Fin rvProgram.agents)
    (hs : 2 ≤ ((graphAgentSystem w rvProgram).look adv (fun j => (c j).1) i).extra) :
    (Common.step (graphAgentSystem w rvProgram) (rvProgram.toAlgorithm w) active adv c i).1 =
      (c i).1 := by
  unfold Common.step
  by_cases hi : i ∈ active
  · simp only [hi, ite_true]
    have hc : rvProgram.compute w.D (c i).2
        ((graphAgentSystem w rvProgram).look adv (fun j => (c j).1) i) =
        (⟨0, rvProgram.hstates⟩,
          ((graphAgentSystem w rvProgram).look adv (fun j => (c j).1) i).own, .stay) :=
      ite_eq_left hs
    simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, hc]
    rfl
  · simp only [hi, ite_false]

private theorem move_eq {w : GraphAgentInstance} (adv : (graphAgentSystem w rvProgram).Adv)
    (ps : Fin rvProgram.agents → (graphAgentSystem w rvProgram).Pos ×
      (graphAgentSystem w rvProgram).Light) (i : Fin rvProgram.agents)
    (act : AgentAct (Fin w.D)) :
    (graphAgentSystem w rvProgram).move adv ps i act =
      actMove w.G (ps i).1 act := by
  cases act <;> rfl

/-- An active agent that is alone makes one step of its solo run. -/
private theorem step_walk {w : GraphAgentInstance} (active : Set (Fin rvProgram.agents))
    (adv : (graphAgentSystem w rvProgram).Adv) (c : RvConf w)
    (i : Fin rvProgram.agents) (hi : i ∈ active)
    (hx : ((graphAgentSystem w rvProgram).look adv (fun j => (c j).1) i).extra < 2) :
    stateAt (Common.step (graphAgentSystem w rvProgram) (rvProgram.toAlgorithm w) active adv c) i =
      step w.G rvRule (stateAt c i) := by
  unfold stateAt Common.step
  simp only [hi, ite_true]
  have hc : rvProgram.compute w.D (c i).2
      ((graphAgentSystem w rvProgram).look adv (fun j => (c j).1) i) =
      (⟨0, rvProgram.hstates⟩, { (c i).1.2 with
          reg := (Encodable.encode (rvRule w.D (w.G.degree (c i).1.1) (arrivalAt w.G (c i).1.1)
            (Denumerable.ofNat RvState (c i).1.2.reg)).1 : ℕ) },
        (rvRule w.D (w.G.degree (c i).1.1) (arrivalAt w.G (c i).1.1)
          (Denumerable.ofNat RvState (c i).1.2.reg)).2) :=
    (ite_eq_right (by omega)).trans rfl
  simp only [GraphAgentProgram.toAlgorithm, GraphAgentProgram.computeFixed, hc]
  unfold step
  rw [Denumerable.ofNat_encode, move_eq]

private theorem step_idle {w : GraphAgentInstance} (active : Set (Fin rvProgram.agents))
    (adv : (graphAgentSystem w rvProgram).Adv) (c : RvConf w)
    (i : Fin rvProgram.agents) (hi : i ∉ active) :
    Common.step (graphAgentSystem w rvProgram) (rvProgram.toAlgorithm w) active adv c i = c i := by
  unfold Common.step
  simp only [hi, ite_false]

/-- **The run follows the solo runs, each from its wake-up round, until their first common node,
and stays there.** -/
private theorem run_eq {w : GraphAgentInstance}
    (e : RelaxedExecution (graphAgentSystem w rvProgram) (rvProgram.toAlgorithm w))
    (hfol : ∀ t i, e.FollowsStep t i) (wake : Fin rvProgram.agents → ℕ)
    (hds : ∀ t i, i ∈ e.sched t ↔ wake i ≤ t) (a b : Fin rvProgram.agents) (hab : a ≠ b)
    (r0 : ℕ)
    (hr0 : ((step w.G rvRule)^[r0 - wake a] (stateAt (e.conf 0) a)).1 =
      ((step w.G rvRule)^[r0 - wake b] (stateAt (e.conf 0) b)).1)
    (hmin : ∀ r < r0, ((step w.G rvRule)^[r - wake a] (stateAt (e.conf 0) a)).1 ≠
      ((step w.G rvRule)^[r - wake b] (stateAt (e.conf 0) b)).1) (t : ℕ) :
    stateAt (e.conf t) a = (step w.G rvRule)^[min t r0 - wake a] (stateAt (e.conf 0) a) ∧
    stateAt (e.conf t) b = (step w.G rvRule)^[min t r0 - wake b] (stateAt (e.conf 0) b) := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨ha, hb⟩ := ih
    have hpa : (e.conf t a).1.1 = (stateAt (e.conf t) a).1 := rfl
    have hpb : (e.conf t b).1.1 = (stateAt (e.conf t) b).1 := rfl
    rw [show e.conf (t + 1) = Common.step (graphAgentSystem w rvProgram)
      (rvProgram.toAlgorithm w) (e.sched t) (e.adv t) (e.conf t) from funext (hfol t)]
    by_cases ht : t < r0
    · have hne : (e.conf t a).1.1 ≠ (e.conf t b).1.1 := by
        rw [hpa, hpb, ha, hb, min_eq_left ht.le]; exact hmin t ht
      have one : ∀ (i j : Fin rvProgram.agents), i ≠ j →
          (e.conf t i).1.1 ≠ (e.conf t j).1.1 →
          stateAt (e.conf t) i = (step w.G rvRule)^[min t r0 - wake i] (stateAt (e.conf 0) i) →
          stateAt (Common.step (graphAgentSystem w rvProgram) (rvProgram.toAlgorithm w)
            (e.sched t) (e.adv t) (e.conf t)) i =
            (step w.G rvRule)^[min (t + 1) r0 - wake i] (stateAt (e.conf 0) i) := by
        intro i j hij hn hi
        rw [min_eq_left (show t + 1 ≤ r0 by omega)]
        rw [min_eq_left ht.le] at hi
        by_cases hw : wake i ≤ t
        · rw [step_walk _ _ _ i ((hds t i).2 hw) (extra_lt_two _ _ (Ne.symm hij) (Ne.symm hn)), hi,
            show t + 1 - wake i = (t - wake i) + 1 by omega, Function.iterate_succ_apply']
        · have hidle := step_idle (e.sched t) (e.adv t) (e.conf t) i
            (fun h => hw ((hds t i).1 h))
          unfold stateAt at hi ⊢
          rw [hidle, hi, show t + 1 - wake i = t - wake i by omega]
      exact ⟨one a b hab hne ha, one b a (Ne.symm hab) (Ne.symm hne) hb⟩
    · have heq : (e.conf t a).1.1 = (e.conf t b).1.1 := by
        rw [hpa, hpb, ha, hb, min_eq_right (by omega)]; exact hr0
      have keep : ∀ (i j : Fin rvProgram.agents), i ≠ j →
          (e.conf t i).1.1 = (e.conf t j).1.1 →
          (Common.step (graphAgentSystem w rvProgram) (rvProgram.toAlgorithm w)
            (e.sched t) (e.adv t) (e.conf t) i).1 = (e.conf t i).1 := fun i j hij hq =>
        step_still (e.sched t) (e.adv t) (e.conf t) i (two_le_extra _ _ (Ne.symm hij) hq.symm)
      rw [min_eq_right (show r0 ≤ t + 1 by omega)]
      rw [min_eq_right (show r0 ≤ t by omega)] at ha hb
      refine ⟨?_, ?_⟩
      · unfold stateAt at ha ⊢; rw [keep a b hab heq]; exact ha
      · unfold stateAt at hb ⊢; rw [keep b a (Ne.symm hab) heq.symm]; exact hb

/-- The delay the model reads, `execDelay e - firstWake e`, is at most the difference of the
wake-up rounds. -/
private theorem delay_le {w : GraphAgentInstance}
    (e : RelaxedExecution (graphAgentSystem w rvProgram) (rvProgram.toAlgorithm w))
    (wake : Fin rvProgram.agents → ℕ) (hds : ∀ t i, i ∈ e.sched t ↔ wake i ≤ t)
    (a b : Fin rvProgram.agents) (hab : a ≠ b) (hle : wake a ≤ wake b) :
    execDelay e - firstWake e ≤ wake b - wake a := by
  classical
  have hw : ∀ i, wake a ≤ wake i ∧ wake i ≤ wake b := by
    intro i
    rcases two_agents a b i hab with rfl | rfl
    · exact ⟨le_rfl, hle⟩
    · exact ⟨hle, le_rfl⟩
  have hex : ∃ t, ∀ i, ∃ t' ≤ t, i ∈ e.sched t' :=
    ⟨wake b, fun i => ⟨wake i, (hw i).2, (hds _ i).2 le_rfl⟩⟩
  have hfw : ∃ t, ∃ i, i ∈ e.sched t := ⟨wake a, a, (hds _ a).2 le_rfl⟩
  have h1 : execDelay e ≤ wake b := by
    unfold execDelay
    rw [dite_eq_left hex]
    exact @Nat.find_min' _ (fun _ => Classical.propDecidable _) hex _
      (fun i => ⟨wake i, (hw i).2, (hds _ i).2 le_rfl⟩)
  have h2 : wake a ≤ firstWake e := by
    unfold firstWake
    rw [dite_eq_left hfw]
    obtain ⟨i, hi⟩ := @Nat.find_spec _ (fun _ => Classical.propDecidable _) hfw
    exact (hw i).1.trans ((hds _ i).1 hi)
  omega

/-- **The algorithm solves every admitted instance of `model_anonymous_feasible`.** -/
theorem rvAlgo_solves (w : GraphAgentInstance) (hw : model_anonymous_feasible.admits rvAlgo w) :
    model_anonymous_feasible.Solves rvAlgo w := by
  classical
  have hteam : w.team = 2 := hw.1
  have hconn : w.H.Connected := hw.2.2.2.2.2.2.2.1 trivial
  have h : rvProgram.agents = w.team := hteam.symm
  let a : Fin rvProgram.agents := ⟨0, by show 0 < 2; decide⟩
  let b : Fin rvProgram.agents := ⟨1, by show 1 < 2; decide⟩
  have hab : a ≠ b := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  let start (i : Fin rvProgram.agents) := w.start (Fin.cast h i)
  obtain ⟨K1, hK1⟩ := solo_meet_bounded w.G w.H w.compat hconn (start a) (start b)
  obtain ⟨K2, hK2⟩ := solo_meet_bounded w.G w.H w.compat hconn (start b) (start a)
  let K := max K1 K2
  have hrun (e : GraphAgentExecution rvAlgorithm w)
      (hT : Assemble.GraphAgentsDelay.IsDelayedFSync e.sched)
      (h0 : e.conf 0 = parts_anonymous.initialConf w rvProgram h)
      (hok : parts_anonymous.execOk axes_anonymous w h e)
      (hR : FeasibleRun w (firstWake e) (execDelay e)) :
      (∃ r, (e.conf r a).1.1 = (e.conf r b).1.1) ∧
        ∀ t i, ∃ j ≤ K, (e.conf t i).1.2.reg =
          Encodable.encode ((step w.G rvRule)^[j] (start i, ((0, .inl []) : RvState))).2 := by
    obtain ⟨wake, hds⟩ := hT
    -- the delay between the agents is feasible
    have hfeas : ∀ δ, execDelay e - firstWake e ≤ δ →
        (¬ EqualViews w.G (start a) (start b) ∨
          ∃ α, w.H.dist (portWalk w.G (start a) α) (portWalk w.G (start b) α) ≤ δ) := by
      intro δ hδ
      have h2 : 2 ≤ w.team := hteam.ge
      rcases hR with hR | hR
      · exact Or.inl fun hv => hR ⟨h2, hv⟩
      · right
        have hm := Nat.sInf_mem (shrink_set_nonempty w h2)
        have hs : shrink w = sInf {d | ∃ α : List ℕ,
            w.H.dist (portWalk w.G (w.start ⟨0, by omega⟩) α)
              (portWalk w.G (w.start ⟨1, h2⟩) α) = d} := by
          unfold shrink
          exact dite_eq_left h2
        rw [← hs] at hm
        obtain ⟨α, hα⟩ := hm
        exact ⟨α, hα.le.trans (hR.trans hδ)⟩
    have hmeet : ∃ r, r - min (wake a) (wake b) ≤ K ∧
        pos w.G (start a) (r - wake a) = pos w.G (start b) (r - wake b) := by
      rcases le_total (wake a) (wake b) with hle | hle
      · obtain ⟨t, ht, hm⟩ := hK1 (wake b - wake a)
          (hfeas _ (delay_le e wake hds a b hab hle))
        refine ⟨wake a + t, ?_, ?_⟩
        · rw [min_eq_left hle, Nat.add_sub_cancel_left]; exact le_max_of_le_left ht
        · rw [Nat.add_sub_cancel_left, hm]
          congr 1; omega
      · obtain ⟨t, ht, hm⟩ := hK2 (wake a - wake b) (by
          rcases hfeas _ (delay_le e wake hds b a hab.symm hle) with h1 | ⟨α, h1⟩
          · exact Or.inl fun hv => h1 fun α => (hv α).symm
          · exact Or.inr ⟨α, by rw [SimpleGraph.dist_comm]; exact h1⟩)
        refine ⟨wake b + t, ?_, ?_⟩
        · rw [min_eq_right hle, Nat.add_sub_cancel_left]; exact le_max_of_le_right ht
        · rw [Nat.add_sub_cancel_left, hm]
          congr 1; omega
    obtain ⟨r, hmem, hmeet⟩ := hmeet
    have hex : ∃ r, pos w.G (start a) (r - wake a) = pos w.G (start b) (r - wake b) := ⟨r, hmeet⟩
    let r0 := Nat.find hex
    have hmeet0 := Nat.find_spec hex
    have hmin0 : ∀ j < r0, pos w.G (start a) (j - wake a) ≠ pos w.G (start b) (j - wake b) :=
      fun j hj => Nat.find_min hex hj
    have hle : r0 ≤ r := Nat.find_min' hex hmeet
    have hinit (i : Fin rvProgram.agents) :
        stateAt (e.conf 0) i = (start i, ((0, .inl []) : RvState)) := by
      rw [h0]
      change (start i, Denumerable.ofNat RvState (Encodable.encode ((0, .inl []) : RvState))) = _
      rw [Denumerable.ofNat_encode]
    have hfol : ∀ t i, e.FollowsStep t i := hok.1
    have hE := run_eq e hfol wake hds a b hab r0 (by rw [hinit a, hinit b]; exact hmeet0)
      (by rw [hinit a, hinit b]; exact hmin0)
    refine ⟨⟨r0, ?_⟩, fun t i => ?_⟩
    · obtain ⟨ha, hb⟩ := hE r0
      change (stateAt (e.conf r0) a).1 = (stateAt (e.conf r0) b).1
      rw [ha, hb, min_self, hinit a, hinit b]
      exact hmeet0
    · have hreg : (e.conf t i).1.2.reg = Encodable.encode (stateAt (e.conf t) i).2 :=
        (Denumerable.encode_ofNat _).symm
      have hi : min (wake a) (wake b) ≤ wake i := by
        rcases two_agents a b i hab with rfl | rfl
        · exact min_le_left _ _
        · exact min_le_right _ _
      refine ⟨min t r0 - wake i, by omega, ?_⟩
      rcases two_agents a b i hab with rfl | rfl
      · rw [hreg, (hE t).1, hinit]
      · rw [hreg, (hE t).2, hinit]
  refine (show _ ∧ _ ∧ _ ∧ _ ∧ _ from ⟨h, ⟨fun _ _ _ _ => rfl, ?_⟩,
    fun h => absurd (h : GraphAgentFamily.rendezvous = .exploration) (by decide),
    fun _ => hteam, ?_⟩)
  · let bits (i : Fin rvProgram.agents) (j : ℕ) :=
      Nat.size (Encodable.encode ((step w.G rvRule)^[j] (start i, ((0, .inl []) : RvState))).2)
    let maxima (i : Fin rvProgram.agents) := (Finset.range (K + 1)).sup (bits i)
    refine ⟨Finset.univ.sup maxima, ?_⟩
    rintro _ ⟨reg, ⟨h', e, t, i, hT, h0, hok, hR, -, -, rfl⟩, rfl⟩
    obtain ⟨j, hjK, hjreg⟩ := (hrun e hT h0 hok hR).2 t i
    show Nat.size (e.conf t i).1.2.reg ≤ _
    rw [hjreg]
    exact (Finset.le_sup (f := bits i) (Finset.mem_range.2 (Nat.lt_succ_of_le hjK))).trans
      (Finset.le_sup (f := maxima) (Finset.mem_univ i))
  · intro h' e hT h0 hok hR
    obtain ⟨r, hr⟩ := (hrun e hT h0 hok hR).1
    exact ⟨r, a, b, hab, hr⟩

/-- The two-node path is admitted (the fact of `FeasibleStartsTwoPath.twoPath_instanceOk`, proved
here to keep the import closure small). -/
private theorem twoPath_ok :
    parts_anonymous.instanceOk axes_anonymous ComposeFacts.twoPathInstance :=
  MobilityMatters.Survey.Rendezvous.Shared.TwopathInstanceok.twoPath_instanceOk

/-- **[Pelc2019Time] Theorem 3.1 and Corollary 3.1 (PDF p.9)**: one deterministic algorithm brings
two anonymous agents together on every run whose delay is feasible.  The time bound of the paper is
NOT STATED. -/
theorem obligation_Pelc2019Time_anonymous_1_at_model :
    Claims.rendezvous.obligation_Pelc2019Time_anonymous_1_at_model :=
  ⟨rvAlgo, trivial, trivial, trivial, trivial,
    ⟨ComposeFacts.twoPathInstance, rfl, twoPath_ok⟩, rvAlgo_solves⟩

end MobilityMatters.Survey.Rendezvous.Rows.AnonymousFeasible

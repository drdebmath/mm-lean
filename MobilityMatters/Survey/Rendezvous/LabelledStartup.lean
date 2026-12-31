module

public import MobilityMatters.Survey.Rendezvous.Shared.StartupVariants
public import MobilityMatters.Survey.Rendezvous.Rows.LabelledWindowsTable
public import MobilityMatters.Survey.Rendezvous.Rows.Labelled

@[expose] public section

/-!
# Labelled rendezvous, agents that do not exist before their start (hub task #7305)

**The reading of the source.** [Pattanayak2026Rendezvous] §1.2 (PDF p.2): "An agent does not exist in
the graph before its start"; the time is counted from the start of the later agent. The accepted row
of `Rows/Labelled.lean` is over `model_labelled`, where a dormant agent occupies its start node, is
seen there and can be met, and its proof meets the dormant agent when the delay is long.

**The model** `model_labelled_startup` is `Shared.Startup.composeStartup` at the axes and parts of the
variant: a dormant agent is invisible, a meeting counts only when both agents exist, the time is
counted from the later start.

**The proof** is Algorithm Windows (§5.4, PDF p.25-31). Stage `i` is a waiting period and an active
period of `32 be i` rounds each. In the active period the agent explores the graph for `2^i` nodes,
then executes the `be i` rows of its label twice; closed explorations for all smaller sizes are
inserted, for the degree bound that the agent has seen. After the stage `g` with `n ≤ 2^g` the
degree bound is right (`latch_right`). A long delay: one agent waits while the other one completes an
exploration (`long_delay`). A short delay: both agents execute the frame of the same stage, and the
rows of the larger label meet the smaller one (`short_delay`).

**What differs from the source.** This is a variant of the program of the source.
The explorations are inserted in aligned blocks at the rates `2^(-k-2)`, not after a fixed number of
rounds at the rates `1/(16 (k+1)²)`; the bounds are the powers `2^g`, not `2^(g+1)`; the constants
are larger. The explorations and the rows exist by `Classical.choose`: no procedure that computes
them is given (the source finds them by exhaustive search).

| Source | Lean name | Status |
|---|---|---|
| the model has the assumptions of the variant | `model_labelled_startup_assumptions` | PROVED |
| the program, and its run on a port-labelled graph | `wDec`, `solo_pos` | PROVED |
| the degree bound is right from stage `g* + 1` on (p.30) | `latch_right` | PROVED |
| large delay (p.30-31) | `long_delay` | PROVED |
| small delay (p.31) | `short_delay` | PROVED |
| [Pattanayak2026Rendezvous] Theorem 1.3 (PDF p.4), `O(n^4 log n + n^2 log λ)`, `n` unknown, any delay | `obligation_Pattanayak2026Rendezvous_labelled_3_startup` | PROVED (constant `2953023 * 442368`) |
| some algorithm solves every admitted instance, and one is admitted | `labelled_startup_solver` | PROVED |
| some algorithm fails on an admitted instance | `labelled_startup_failing` | PROVED |
| the tables are computable | - | NOT FORMALISED |

The rows of [Dessmark2006Deterministic] for trees in this reading are in `LabelledTreesStartup.lean`.
-/

namespace MobilityMatters.Survey.Rendezvous.LabelledStartup

open MobilityMatters.Formalization MobilityMatters.Graphs MobilityMatters.Graphs.AgentsRound
  MobilityMatters.Assemble.GraphAgents MobilityMatters.Assemble.GraphAgents.Compose
  MobilityMatters.Survey.Rendezvous.Models MobilityMatters.Survey.Rendezvous.Shared.Startup
  MobilityMatters.Survey.Rendezvous.Shared.WindowSchedule
  MobilityMatters.Survey.Rendezvous.Rows.Metropolis MobilityMatters.Survey.Rendezvous.Rows.Windows
  MobilityMatters.Survey.Rendezvous.RowsLabelled

/-! ## The program: slots, a stack of return ports, and a degree bound -/

/-- The state: the own round, the data of a transition as in `mDec`, the stack of return ports plus
one (`0`: did not move), the largest degree seen, the degree bound of the current active period. -/
abbrev WState : Type := ℕ × (ℕ × ℕ) × List ℕ × ℕ × ℕ

/-- The first round of the return to the last recorded node. -/
def popAct (D k mx jl : ℕ) : List ℕ → WState × AgentAct (Fin D)
  | [] => ((k, (0, 0), [], mx, jl), .stay)
  | 0 :: l => ((k, (0, 0), l, mx, jl), .stay)
  | (p + 1) :: l =>
    if h : p < D then ((k, (0, 0), l, mx, jl), .leave ⟨p, h⟩) else ((k, (0, 0), l, mx, jl), .stay)

/-- The return port plus one that a transition records; `r` is the one of its first round. -/
def pushed {D : ℕ} : AgentAct (Fin D) → ℕ → ℕ
  | .stay, r => r
  | _, _ => 0

/-- **One round of the algorithm.** `op lab j t` is the instruction of slot `t` (rounds `2 t` and
`2 t + 1`) for the label `lab` and the degree bound `2^j`. At the slots in `start` an active period
starts: the agent takes a new degree bound from the degrees seen, and an empty stack. -/
def wDec (start : ℕ → Prop) [DecidablePred start] (op : ℕ → ℕ → ℕ → Op) :
    Shared.SoloRun.Rule WState := fun lab D d arr x =>
  if x.1 % 2 = 0 then
    let mx := max x.2.2.2.1 d
    let jl := if start (x.1 / 2) then Nat.size mx else x.2.2.2.2
    let st := if start (x.1 / 2) then [] else x.2.2.1
    match op lab jl (x.1 / 2) with
    | none => popAct D (x.1 + 1) mx jl st
    | some (_, ρ) =>
      let y := mDec (fun _ _ => ρ) lab D d arr (x.1, 0, 0)
      ((x.1 + 1, y.1.2, st, mx, jl), y.2)
  else
    match op lab x.2.2.2.2 (x.1 / 2) with
    | none => ((x.1 + 1, (0, 0), x.2.2), .stay)
    | some (b, ρ) =>
      let y := mDec (fun _ _ => ρ) lab D d arr (x.1, x.2.1)
      ((x.1 + 1, (0, 0), if b then pushed y.2 x.2.1.2 :: x.2.2.1 else [], x.2.2.2), y.2)

/-! ## The run on the code of the graph -/

section abstractRun

variable {n : ℕ} (c : Code n) (start : ℕ → Prop) [DecidablePred start] (op : ℕ → ℕ → ℕ → Op)
  (lab : ℕ)

/-- What the agent does at the start of slot `t`: it looks at the degree. -/
def pre (t : ℕ) (a : (Fin n × List (Fin n)) × ℕ × ℕ) : (Fin n × List (Fin n)) × ℕ × ℕ :=
  ((a.1.1, if start t then [] else a.1.2), max a.2.1 (c.1 a.1.1).val,
    if start t then Nat.size (max a.2.1 (c.1 a.1.1).val) else a.2.2)

theorem pre_of_not {t : ℕ} (h : ¬ start t) (a : (Fin n × List (Fin n)) × ℕ × ℕ) :
    (pre c start t a).1 = a.1 ∧ (pre c start t a).2.2 = a.2.2 := by
  unfold pre
  rw [ite_eq_right h, ite_eq_right h]
  exact ⟨rfl, rfl⟩

/-- Node, recorded nodes, largest degree and degree bound, before slot `t`. -/
def ab (s : Fin n) : ℕ → (Fin n × List (Fin n)) × ℕ × ℕ
  | 0 => ((s, []), 0, 0)
  | t + 1 => (astep c (op lab (pre c start t (ab s t)).2.2 t) (pre c start t (ab s t)).1,
      (pre c start t (ab s t)).2)

/-- The node at round `r`. -/
def apos (s : Fin n) (r : ℕ) : Fin n :=
  if r % 2 = 0 then (ab c start op lab s (r / 2)).1.1
  else amid c (op lab (pre c start (r / 2) (ab c start op lab s (r / 2))).2.2 (r / 2))
    (pre c start (r / 2) (ab c start op lab s (r / 2))).1

end abstractRun

section transport

variable {V : Type} [Fintype V] {D : ℕ} (G : PortGraph V D) {H : SimpleGraph V}
  (compat : ∀ v w, H.Adj v w ↔ ∃ p : Fin D, p.val < G.degree v ∧ G.nbr v p = w)
  (e : V ≃ Fin (Fintype.card V))

/-- The entry `p` of a stack leads from `v` to `u`. -/
def Link (v : V) : ℕ → V → Prop
  | 0, u => v = u
  | p + 1, u => ∃ h : p < D, p < G.degree v ∧ G.nbr v ⟨p, h⟩ = u

/-- The stack of ports at `v` leads through the recorded nodes. -/
def Rep : V → List ℕ → List (Fin (Fintype.card V)) → Prop
  | _, [], [] => True
  | v, p :: ps, u :: us => Link G v p (e.symm u) ∧ Rep (e.symm u) ps us
  | _, _, _ => False

omit [Fintype V] in
theorem actTo_eq (v : V) (a : AgentAct (Fin D)) :
    Shared.SoloRun.actTo G v a = DelayRows.actMove G v a := by cases a <;> rfl

omit [Fintype V] in
/-- The first round of a transition leaves a way back. -/
theorem mDec_link (ρ : Row) (lab : ℕ) (v : V) (j : ℕ) :
    (Rows.TaShmaDefs.step (mDec fun _ _ => ρ) G lab (v, (2 * j, 0, 0))).2.1 = 2 * j + 1 ∧
    Link G (Rows.TaShmaDefs.step (mDec fun _ _ => ρ) G lab (v, (2 * j, 0, 0))).1
      (Rows.TaShmaDefs.step (mDec fun _ _ => ρ) G lab (v, (2 * j, 0, 0))).2.2.2 v := by
  have e0 : 2 * j % 2 = 0 := by omega
  by_cases h : ρ.1 = false ∧ 0 < G.degree v ∧ ρ.2.1 % G.degree v < D
  · have hlt : ρ.2.1 % G.degree v < G.degree v := Nat.mod_lt _ h.2.1
    have hs1 : Rows.TaShmaDefs.step (mDec fun _ _ => ρ) G lab (v, (2 * j, 0, 0)) =
        (G.nbr v ⟨_, h.2.2⟩, (2 * j + 1, G.degree v, (G.rev v ⟨_, h.2.2⟩).val + 1)) := by
      unfold Rows.TaShmaDefs.step mDec
      simp only [e0, ite_true]
      rw [dite_eq_left h]
      simp only [DelayRows.actMove, Rows.TaShmaDefs.arrivalAt]
      rw [ite_eq_left hlt, ite_eq_left hlt]
    rw [hs1]
    exact ⟨rfl, (G.rev v ⟨_, h.2.2⟩).isLt, G.rev_valid v _ hlt, G.rev_spec v _ hlt⟩
  · have hs1 : Rows.TaShmaDefs.step (mDec fun _ _ => ρ) G lab (v, (2 * j, 0, 0)) =
        (v, (2 * j + 1, 0, 0)) := by
      unfold Rows.TaShmaDefs.step mDec
      simp only [e0, ite_true]
      rw [dite_eq_right h]
      rfl
    rw [hs1]
    exact ⟨rfl, rfl⟩

omit [Fintype V] in
/-- The second round of a transition records the way back. -/
theorem mDec_pushed (ρ : Row) (lab : ℕ) (v m : V) (j d r : ℕ) (hl : Link G m r v) :
    Link G (Shared.SoloRun.actTo G m
        (mDec (fun _ _ => ρ) lab D (G.degree m) (Shared.SoloRun.arrivalAt G m)
          (2 * j + 1, d, r)).2)
      (pushed (mDec (fun _ _ => ρ) lab D (G.degree m) (Shared.SoloRun.arrivalAt G m)
          (2 * j + 1, d, r)).2 r) v := by
  have o0 : ¬ (2 * j + 1) % 2 = 0 := by omega
  unfold mDec
  simp only [o0, ite_false]
  by_cases h : 0 < r ∧ d ≤ ρ.2.2 % G.degree m ∧ r - 1 < D
  · rw [dite_eq_left h]
    obtain ⟨q, rfl⟩ : ∃ q, r = q + 1 := ⟨r - 1, by omega⟩
    obtain ⟨hD, hq, hn⟩ := hl
    show (if q < G.degree m then G.nbr m ⟨q, _⟩ else m) = v
    rw [ite_eq_left hq]
    exact hn
  · rw [dite_eq_right h]
    exact hl

variable (start : ℕ → Prop) [DecidablePred start] (op : ℕ → ℕ → ℕ → Op)

/-- The two rounds of a slot, on the port-labelled graph and on its code. -/
theorem wDec_two (lab : ℕ) (a : (Fin (Fintype.card V) × List (Fin (Fintype.card V))) × ℕ × ℕ)
    (t : ℕ) (ps : List ℕ) (hR : Rep G e (e.symm a.1.1) ps a.1.2) :
    (soloStep (wDec start op) G lab (e.symm a.1.1, (2 * t, (0, 0), ps, a.2))).1 =
        e.symm (amid (codeOf G compat e) (op lab (pre (codeOf G compat e) start t a).2.2 t)
          (pre (codeOf G compat e) start t a).1) ∧
      ∃ ps', soloStep (wDec start op) G lab
          (soloStep (wDec start op) G lab (e.symm a.1.1, (2 * t, (0, 0), ps, a.2))) =
        (e.symm (astep (codeOf G compat e) (op lab (pre (codeOf G compat e) start t a).2.2 t)
          (pre (codeOf G compat e) start t a).1).1,
          (2 * (t + 1), (0, 0), ps', (pre (codeOf G compat e) start t a).2)) ∧
        Rep G e (e.symm (astep (codeOf G compat e) (op lab (pre (codeOf G compat e) start t a).2.2 t)
          (pre (codeOf G compat e) start t a).1).1) ps'
          (astep (codeOf G compat e) (op lab (pre (codeOf G compat e) start t a).2.2 t)
            (pre (codeOf G compat e) start t a).1).2 := by
  obtain ⟨⟨u, us⟩, mx, jl⟩ := a
  have e0 : 2 * t % 2 = 0 := by omega
  have e1 : 2 * t / 2 = t := by omega
  have o0 : ¬ (2 * t + 1) % 2 = 0 := by omega
  have o1 : (2 * t + 1) / 2 = t := by omega
  have hdeg : ((codeOf G compat e).1 u).val = G.degree (e.symm u) := rfl
  obtain ⟨ps0, hps0⟩ : ∃ ps0, ps0 = if start t then ([] : List ℕ) else ps := ⟨_, rfl⟩
  obtain ⟨us0, hus0⟩ : ∃ us0, us0 = if start t then ([] : List (Fin (Fintype.card V))) else us :=
    ⟨_, rfl⟩
  obtain ⟨mx', hmx⟩ : ∃ mx', mx' = max mx (G.degree (e.symm u)) := ⟨_, rfl⟩
  obtain ⟨jl', hjl⟩ : ∃ jl', jl' = if start t then Nat.size mx' else jl := ⟨_, rfl⟩
  have hpre : pre (codeOf G compat e) start t ((u, us), mx, jl) = ((u, us0), mx', jl') := by
    unfold pre
    simp only [hdeg]
    rw [hus0, hjl, hmx]
  have hR0 : Rep G e (e.symm u) ps0 us0 := by
    rw [hps0, hus0]
    split_ifs
    · trivial
    · exact hR
  rw [hpre]
  simp only
  rcases ho : op lab jl' t with _ | ⟨b, ρ⟩
  · -- the return to the last recorded node
    have hs1 : soloStep (wDec start op) G lab (e.symm u, (2 * t, (0, 0), ps, (mx, jl))) =
        (Shared.SoloRun.actTo G (e.symm u) (popAct D (2 * t + 1) mx' jl' ps0).2,
          (popAct D (2 * t + 1) mx' jl' ps0).1) := by
      unfold soloStep wDec
      simp only [e0, e1, ite_true]
      rw [← hmx, ← hjl, ← hps0, ho]
    have hs2 : ∀ (m : V) (st : List ℕ),
        soloStep (wDec start op) G lab (m, (2 * t + 1, (0, 0), st, (mx', jl'))) =
          (m, (2 * (t + 1), (0, 0), st, (mx', jl'))) := by
      intro m st
      unfold soloStep wDec
      simp only [o0, o1, ite_false]
      rw [ho]
      rfl
    rw [hs1]
    match ps0, us0, hR0 with
    | [], [], _ =>
      refine ⟨rfl, [], ?_, trivial⟩
      exact hs2 _ _
    | 0 :: qs, w :: ws, h =>
      obtain ⟨h1, h2⟩ := h
      have h1' : e.symm u = e.symm w := h1
      refine ⟨h1', qs, ?_, h2⟩
      exact (hs2 _ _).trans (by rw [h1']; rfl)
    | (p + 1) :: qs, w :: ws, h =>
      obtain ⟨⟨hD, hp, hn⟩, h2⟩ := h
      have hpop : popAct D (2 * t + 1) mx' jl' ((p + 1) :: qs) =
          ((2 * t + 1, (0, 0), qs, mx', jl'), .leave ⟨p, hD⟩) := dite_eq_left hD
      have hto : Shared.SoloRun.actTo G (e.symm u) (.leave ⟨p, hD⟩) = e.symm w :=
        (ite_eq_left hp).trans hn
      rw [hpop]
      simp only
      rw [hto]
      exact ⟨rfl, qs, hs2 _ _, h2⟩
  · -- a transition
    obtain ⟨h1, h2⟩ := mDec_two G compat e (fun _ _ => ρ) lab (e.symm u) t
    obtain ⟨k1, k2⟩ := mDec_link G ρ lab (e.symm u) t
    rw [Equiv.apply_symm_apply] at h1 h2
    obtain ⟨z, hz⟩ : ∃ z, z = Rows.TaShmaDefs.step (mDec fun _ _ => ρ) G lab
        (e.symm u, (2 * t, 0, 0)) := ⟨_, rfl⟩
    rw [← hz] at h1 h2 k1 k2
    obtain ⟨m, k, d, r⟩ := z
    simp only at h1 k1 k2
    subst k1
    have hs1 : soloStep (wDec start op) G lab (e.symm u, (2 * t, (0, 0), ps, (mx, jl))) =
        (m, (2 * t + 1, (d, r), ps0, (mx', jl'))) := by
      unfold soloStep wDec
      simp only [e0, e1, ite_true]
      rw [← hmx, ← hjl, ← hps0, ho]
      simp only
      refine Prod.ext ?_ ?_
      · rw [actTo_eq]; exact (congrArg Prod.fst hz).symm
      · show (_, _, _) = _
        rw [show (mDec (fun _ _ => ρ) lab D (G.degree (e.symm u))
          (Shared.SoloRun.arrivalAt G (e.symm u)) (2 * t, 0, 0)).1.2 = (d, r) from
          (congrArg (fun z => z.2.2) hz).symm]
    have hpu := mDec_pushed G ρ lab (e.symm u) m t d r k2
    have hto : Shared.SoloRun.actTo G m (mDec (fun _ _ => ρ) lab D (G.degree m)
        (Shared.SoloRun.arrivalAt G m) (2 * t + 1, d, r)).2 =
          e.symm (act (codeOf G compat e) ρ u) := by
      rw [actTo_eq]; exact congrArg Prod.fst h2
    rw [hs1]
    refine ⟨h1, if b then pushed (mDec (fun _ _ => ρ) lab D (G.degree m)
        (Shared.SoloRun.arrivalAt G m) (2 * t + 1, d, r)).2 r :: ps0 else [], ?_, ?_⟩
    · unfold soloStep wDec
      simp only [o0, o1, ite_false]
      rw [ho]
      simp only
      rw [hto]
      rfl
    · show Rep G e (e.symm (act (codeOf G compat e) ρ u)) _ (if b then u :: us0 else [])
      cases b
      · trivial
      · exact ⟨hto ▸ hpu, hR0⟩

/-- **The solo run on the graph is the abstract run on the code.** -/
theorem solo_pos (lab : ℕ) (s : V) (r : ℕ) :
    (solo (wDec start op) (0, (0, 0), [], 0, 0) G lab s r).1 =
      e.symm (apos (codeOf G compat e) start op lab (e s) r) := by
  have heven : ∀ t, ∃ ps, solo (wDec start op) (0, (0, 0), [], 0, 0) G lab s (2 * t) =
      (e.symm (ab (codeOf G compat e) start op lab (e s) t).1.1,
        (2 * t, (0, 0), ps, (ab (codeOf G compat e) start op lab (e s) t).2)) ∧
      Rep G e (e.symm (ab (codeOf G compat e) start op lab (e s) t).1.1) ps
        (ab (codeOf G compat e) start op lab (e s) t).1.2 := by
    intro t
    induction t with
    | zero =>
      refine ⟨[], ?_, trivial⟩
      show (s, _) = (e.symm (e s), _)
      rw [Equiv.symm_apply_apply]
      rfl
    | succ t ih =>
      obtain ⟨ps, h1, h2⟩ := ih
      obtain ⟨-, ps', h3, h4⟩ := wDec_two G compat e start op lab _ t ps h2
      refine ⟨ps', ?_, h4⟩
      unfold solo at h1 ⊢
      rw [show 2 * (t + 1) = (2 * t + 1) + 1 by ring, Function.iterate_succ_apply',
        Function.iterate_succ_apply', h1, h3]
      rfl
  unfold apos
  obtain ⟨t, ht | ht⟩ : ∃ t, r = 2 * t ∨ r = 2 * t + 1 := ⟨r / 2, by omega⟩
  · subst ht
    obtain ⟨ps, h1, -⟩ := heven t
    rw [h1, ite_eq_left (by omega), show 2 * t / 2 = t by omega]
  · subst ht
    obtain ⟨ps, h1, h2⟩ := heven t
    rw [ite_eq_right (by omega), show (2 * t + 1) / 2 = t by omega]
    refine Eq.trans ?_ (wDec_two G compat e start op lab _ t ps h2).1
    unfold solo at h1 ⊢
    rw [Function.iterate_succ_apply', h1]

end transport

/-! ## The slots of the algorithm -/

/-- The first slot of stage `i`: a waiting period of `16 be i` slots, then an active period of the
same length. -/
def S : ℕ → ℕ
  | 0 => 0
  | i + 1 => S i + 32 * be i

theorem S_mono {i k : ℕ} (h : i ≤ k) : S i ≤ S k := by
  induction k, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans (Nat.le_add_right _ _)

theorem le_S (i : ℕ) : i ≤ S i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => have := be_pos i; show i + 1 ≤ S i + 32 * be i; omega

/-- The stages before `i` are not longer than the waiting period of stage `i`. -/
theorem S_le (i : ℕ) : S i ≤ 16 * be i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => have := (be_succ i).1; show S i + 32 * be i ≤ _; omega

/-- The stage of slot `t`. -/
def stg (t : ℕ) : ℕ := Nat.findGreatest (fun i => S i ≤ t) t

theorem stg_spec (t : ℕ) : S (stg t) ≤ t ∧ t < S (stg t + 1) := by
  have h1 : S (stg t) ≤ t :=
    Nat.findGreatest_spec (P := fun i => S i ≤ t) (Nat.zero_le t) (Nat.zero_le t)
  refine ⟨h1, ?_⟩
  by_contra h
  push Not at h
  have h2 : stg t + 1 ≤ t := (le_S _).trans h
  exact absurd (Nat.le_findGreatest (P := fun i => S i ≤ t) h2 h) (by unfold stg; omega)

theorem stg_eq {i t : ℕ} (h1 : S i ≤ t) (h2 : t < S (i + 1)) : stg t = i := by
  obtain ⟨h3, h4⟩ := stg_spec t
  rcases Nat.lt_trichotomy (stg t) i with h | h | h
  · have := S_mono (show stg t + 1 ≤ i from h); omega
  · exact h
  · have := S_mono (show i + 1 ≤ stg t from h); omega

/-- An active period starts. -/
def wstart (t : ℕ) : Prop := t = S (stg t) + 16 * be (stg t)

instance : DecidablePred wstart := fun t => inferInstanceAs (Decidable (t = _))

/-- **The instructions of Algorithm Windows**: wait, then the frame of the stage and the degree
bound, for the rows `ρ` and the explorations `e`. -/
def wop (e : ℕ → ℕ → ℕ → Row) (ρ : ℕ → ℕ → ℕ → ℕ → Row) (lab j t : ℕ) : Op :=
  if t < S (stg t) + 16 * be (stg t) then wait
  else frame e j (stg t) (ρ lab (stg t) j) (t - (S (stg t) + 16 * be (stg t)))

section schedule

variable {n : ℕ} (c : Code n) (e : ℕ → ℕ → ℕ → Row) (ρ : ℕ → ℕ → ℕ → ℕ → Row) (lab : ℕ) (s : Fin n)

/-- The abstract run of the algorithm. -/
abbrev wab (t : ℕ) : (Fin n × List (Fin n)) × ℕ × ℕ := ab c wstart (wop e ρ) lab s t

/-- The node of the agent at its own round `r`. -/
abbrev wpos (r : ℕ) : Fin n := apos c wstart (wop e ρ) lab s r

/-- The largest degree of the graph. -/
def maxDeg : ℕ := Finset.univ.sup fun v => (c.1 v).val

theorem wait_step {i t : ℕ} (h1 : S i ≤ t) (h2 : t < S i + 16 * be i) :
    (pre c wstart t (wab c e ρ lab s t)).1.1 = (wab c e ρ lab s t).1.1 ∧
      ∀ j, wop e ρ lab j t = wait := by
  have hs : stg t = i := stg_eq h1 (by show t < S i + 32 * be i; omega)
  refine ⟨rfl, ?_⟩
  · intro j
    unfold wop
    rw [hs]
    exact ite_eq_left h2

theorem wait_ab {i u : ℕ} (hu : u ≤ 16 * be i) :
    (wab c e ρ lab s (S i + u)).1.1 = (wab c e ρ lab s (S i)).1.1 := by
  induction u with
  | zero => rfl
  | succ u ih =>
    obtain ⟨h1, h2⟩ := wait_step c e ρ lab s (i := i) (t := S i + u) (by omega) (by omega)
    show (astep c (wop e ρ lab _ (S i + u))
      (pre c wstart (S i + u) (wab c e ρ lab s (S i + u))).1).1 = _
    rw [h2, astep_wait, h1, ih (by omega)]

/-- **An agent does not move in a waiting period.** -/
theorem wait_pos {i r : ℕ} (h1 : 2 * S i ≤ r) (h2 : r ≤ 2 * S i + 32 * be i) :
    wpos c e ρ lab s r = wpos c e ρ lab s (2 * S i) := by
  have h0 : wpos c e ρ lab s (2 * S i) = (wab c e ρ lab s (S i)).1.1 := by
    show apos _ _ _ _ _ _ = _
    unfold apos
    rw [ite_eq_left (by omega), show 2 * S i / 2 = S i by omega]
  rw [h0]
  show apos _ _ _ _ _ _ = _
  unfold apos
  obtain ⟨u, hu⟩ : ∃ u, r / 2 = S i + u := ⟨r / 2 - S i, by omega⟩
  have hw := wait_ab c e ρ lab s (i := i) (u := u) (by omega)
  split_ifs with h
  · rw [hu, hw]
  · obtain ⟨h3, h4⟩ := wait_step c e ρ lab s (i := i) (t := S i + u) (by omega) (by omega)
    rw [hu, h4]
    exact (mid_stay c _).trans (h3.trans hw)

/-- The degree bound of the active period of stage `i`. -/
def latch (i : ℕ) : ℕ := (pre c wstart (S i + 16 * be i) (wab c e ρ lab s (S i + 16 * be i))).2.2

/-- The node of the agent in stage `i` before its first move. -/
def base (i : ℕ) : Fin n := (wab c e ρ lab s (S i + 16 * be i)).1.1

theorem wab_succ (t : ℕ) : wab c e ρ lab s (t + 1) =
    (astep c (wop e ρ lab (pre c wstart t (wab c e ρ lab s t)).2.2 t)
      (pre c wstart t (wab c e ρ lab s t)).1, (pre c wstart t (wab c e ρ lab s t)).2) := rfl

theorem active_ab {i u : ℕ} (hu : u < 16 * be i) :
    (pre c wstart (S i + 16 * be i + u) (wab c e ρ lab s (S i + 16 * be i + u))).1 =
        run (astep c) (frame e (latch c e ρ lab s i) i (ρ lab i (latch c e ρ lab s i)))
          (base c e ρ lab s i, []) u ∧
      (pre c wstart (S i + 16 * be i + u) (wab c e ρ lab s (S i + 16 * be i + u))).2.2 =
        latch c e ρ lab s i := by
  induction u with
  | zero =>
    have hs : stg (S i + 16 * be i) = i :=
      stg_eq (by omega) (by show _ < S i + 32 * be i; omega)
    refine ⟨?_, rfl⟩
    show ((wab c e ρ lab s (S i + 16 * be i)).1.1, if wstart (S i + 16 * be i) then _ else _) = _
    rw [ite_eq_left (show wstart (S i + 16 * be i) by unfold wstart; rw [hs])]
    rfl
  | succ u ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hs : stg (S i + 16 * be i + u) = i :=
      stg_eq (by omega) (by show _ < S i + 32 * be i; omega)
    have hs' : stg (S i + 16 * be i + (u + 1)) = i :=
      stg_eq (by omega) (by show _ < S i + 32 * be i; omega)
    have hn : ¬ wstart (S i + 16 * be i + (u + 1)) := by unfold wstart; rw [hs']; omega
    have hop : wop e ρ lab (latch c e ρ lab s i) (S i + 16 * be i + u) =
        frame e (latch c e ρ lab s i) i (ρ lab i (latch c e ρ lab s i)) u := by
      unfold wop
      rw [hs, ite_eq_right (by omega), Nat.add_sub_cancel_left]
    have h3 := wab_succ c e ρ lab s (S i + 16 * be i + u)
    rw [h2, hop, h1, Nat.add_assoc _ u 1] at h3
    obtain ⟨h4, h5⟩ := pre_of_not c wstart hn (wab c e ρ lab s (S i + 16 * be i + (u + 1)))
    rw [h4, h5, h3]
    exact ⟨rfl, h2⟩

/-- **In the active period of stage `i` an agent executes the frame.** -/
theorem active_pos {i r : ℕ} (hr : r ≤ 32 * be i) :
    wpos c e ρ lab s (2 * S i + 32 * be i + r) =
      rpos c (frame e (latch c e ρ lab s i) i (ρ lab i (latch c e ρ lab s i)))
        (base c e ρ lab s i, []) r := by
  show apos _ _ _ _ _ _ = _
  unfold apos rpos
  rw [show (2 * S i + 32 * be i + r) % 2 = r % 2 by omega,
    show (2 * S i + 32 * be i + r) / 2 = S i + 16 * be i + r / 2 by omega]
  split_ifs with h
  · generalize hu : r / 2 = u
    rcases u with _ | u
    · rfl
    · have hs : stg (S i + 16 * be i + u) = i :=
        stg_eq (by omega) (by show _ < S i + 32 * be i; omega)
      obtain ⟨h1, h2⟩ := active_ab c e ρ lab s (i := i) (u := u) (by omega)
      have hop : wop e ρ lab (latch c e ρ lab s i) (S i + 16 * be i + u) =
          frame e (latch c e ρ lab s i) i (ρ lab i (latch c e ρ lab s i)) u := by
        unfold wop
        rw [hs, ite_eq_right (by omega), Nat.add_sub_cancel_left]
      have h3 := wab_succ c e ρ lab s (S i + 16 * be i + u)
      rw [h2, hop, h1, Nat.add_assoc _ u 1] at h3
      exact congrArg (fun a => a.1.1) h3
  · obtain ⟨h1, h2⟩ := active_ab c e ρ lab s (i := i) (u := r / 2) (by omega)
    have hs : stg (S i + 16 * be i + r / 2) = i :=
      stg_eq (by omega) (by show _ < S i + 32 * be i; omega)
    rw [h2, h1]
    unfold wop
    rw [hs, ite_eq_right (by omega), Nat.add_sub_cancel_left]

/-! ## The degree bound -/

theorem seen_le (t : ℕ) : (pre c wstart t (wab c e ρ lab s t)).2.1 ≤ maxDeg c := by
  have hd : ∀ v, (c.1 v).val ≤ maxDeg c := fun v =>
    Finset.le_sup (f := fun v => (c.1 v).val) (Finset.mem_univ v)
  induction t with
  | zero => exact max_le (Nat.zero_le _) (hd _)
  | succ t ih => exact max_le ih (hd _)

theorem le_seen {t t' : ℕ} (h : t ≤ t') :
    (c.1 (wab c e ρ lab s t).1.1).val ≤ (pre c wstart t' (wab c e ρ lab s t')).2.1 := by
  induction t', h using Nat.le_induction with
  | base => exact le_max_right _ _
  | succ t' _ ih => exact ih.trans (le_max_left _ _)

theorem latch_eq (i : ℕ) : latch c e ρ lab s i =
    Nat.size (pre c wstart (S i + 16 * be i) (wab c e ρ lab s (S i + 16 * be i))).2.1 := by
  have hs : stg (S i + 16 * be i) = i :=
    stg_eq (by omega) (by have := be_pos i; show _ < S i + 32 * be i; omega)
  exact ite_eq_left (show wstart (S i + 16 * be i) by unfold wstart; rw [hs])

variable {c e} {H : SimpleGraph (Fin n)}

/-- **From stage `g + 1` on the degree bound is right**, if `n ≤ 2^g`: the agent has seen all
nodes in stage `g`. -/
theorem latch_right (hg : Good c H) (he : Explores e) {g i : ℕ} (hn : n ≤ 2 ^ g) (hi : g < i) :
    latch c e ρ lab s i = Nat.size (maxDeg c) := by
  rw [latch_eq]
  congr 1
  refine le_antisymm (seen_le c e ρ lab s _) (Finset.sup_le fun y _ => ?_)
  obtain ⟨t, ht, hy⟩ := he g g n c H hg hn (fun v => (c.1 v).isLt.le.trans hn) (base c e ρ lab s g) y
  have h4 := four_len g
  have hft := ft_le e (latch c e ρ lab s g) g t
  have hb := be_pos g
  have hS : S (g + 1) = S g + 32 * be g := rfl
  have hSi := S_mono (show g + 1 ≤ i from hi)
  have hp := active_pos c e ρ lab s (i := g) (r := 2 * ft e (latch c e ρ lab s g) g t) (by omega)
  have hr : rpos c (frame e (latch c e ρ lab s g) g (ρ lab g (latch c e ρ lab s g)))
      (base c e ρ lab s g, []) (2 * ft e (latch c e ρ lab s g) g t) = y := by
    unfold rpos
    rw [ite_eq_left (by omega), Nat.mul_div_cancel_left _ (by norm_num), frame_run,
      content_explore e c g _ _ _ t ht, hy]
  have hw : wpos c e ρ lab s (2 * S g + 32 * be g + 2 * ft e (latch c e ρ lab s g) g t) =
      (wab c e ρ lab s (S g + 16 * be g + ft e (latch c e ρ lab s g) g t)).1.1 := by
    show apos _ _ _ _ _ _ = _
    unfold apos
    rw [ite_eq_left (by omega)]
    congr 3
    omega
  rw [← hr, ← hp, hw]
  exact le_seen c e ρ lab s (by omega)

/-- **From stage `g + 1` on, every `4 be (g + 1)` rounds of an active period visit all nodes.** -/
theorem active_visits (hg : Good c H) (he : Explores e) {g i : ℕ} (hn : n ≤ 2 ^ g) (hi : g < i)
    (x : ℕ) (hx : x + 4 * be (g + 1) ≤ 32 * be i) (y : Fin n) :
    ∃ r, x ≤ r ∧ r ≤ x + 4 * be (g + 1) ∧ wpos c e ρ lab s (2 * S i + 32 * be i + r) = y := by
  have hd : ∀ v, (c.1 v).val ≤ maxDeg c := fun v =>
    Finset.le_sup (f := fun v => (c.1 v).val) (Finset.mem_univ v)
  have hj : latch c e ρ lab s i ≤ g + 1 := by
    rw [latch_right ρ lab s hg he hn hi]
    refine (Nat.size_le.2 ?_).trans (Nat.le_succ g)
    exact (Finset.sup_lt_iff (Nat.two_pow_pos g)).2 fun v _ => (c.1 v).isLt.trans_le hn
  have hdeg : ∀ v, (c.1 v).val ≤ 2 ^ latch c e ρ lab s i := by
    intro v
    rw [latch_right ρ lab s hg he hn hi]
    exact (hd v).trans (Nat.lt_size_self _).le
  have hb := be_pos (g + 1)
  obtain ⟨b, hb1, hb2⟩ : ∃ b, x ≤ 2 * (b * be (g + 1)) ∧
      2 * ((b + 1) * be (g + 1)) ≤ x + 4 * be (g + 1) := by
    refine ⟨x / (2 * be (g + 1)) + 1, ?_, ?_⟩
    · have := Nat.lt_div_mul_add (a := x) (show 0 < 2 * be (g + 1) by omega)
      have e1 : 2 * ((x / (2 * be (g + 1)) + 1) * be (g + 1)) =
        x / (2 * be (g + 1)) * (2 * be (g + 1)) + 2 * be (g + 1) := by ring
      omega
    · have := Nat.div_mul_le_self x (2 * be (g + 1))
      have e1 : 2 * ((x / (2 * be (g + 1)) + 1 + 1) * be (g + 1)) =
        x / (2 * be (g + 1)) * (2 * be (g + 1)) + 4 * be (g + 1) := by ring
      omega
  obtain ⟨t, h1, h2, h3⟩ := frame_window he hg hj (show g + 1 ≤ i from hi)
    (hn.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ g))) hdeg
    (ρ lab i (latch c e ρ lab s i)) (base c e ρ lab s i, []) b y
  refine ⟨2 * t, by omega, by omega, ?_⟩
  rw [active_pos c e ρ lab s (by omega), ← h3]
  unfold rpos
  rw [ite_eq_left (by omega), Nat.mul_div_cancel_left _ (by norm_num)]

end schedule

/-! ## Long delays -/

/-- **A long delay** ([Pattanayak2026Rendezvous] §5.4, PDF p.30-31): an agent `E` that started
`τ ≥ 64 be g` rounds earlier explores while the later agent `L` waits, or waits while `L`
explores, at a round when both exist. `L` is at most in stage `g + 1`. -/
theorem long_delay {n : ℕ} {PE PL : ℕ → Fin n} {g τ : ℕ}
    (hwE : ∀ i r, 2 * S i ≤ r → r ≤ 2 * S i + 32 * be i → PE r = PE (2 * S i))
    (hwL : ∀ i r, 2 * S i ≤ r → r ≤ 2 * S i + 32 * be i → PL r = PL (2 * S i))
    (hvE : ∀ i, g ≤ i → ∀ x, x + 4 * be g ≤ 32 * be i → ∀ y,
      ∃ r, x ≤ r ∧ r ≤ x + 4 * be g ∧ PE (2 * S i + 32 * be i + r) = y)
    (hvL : ∀ i, g ≤ i → ∀ x, x + 4 * be g ≤ 32 * be i → ∀ y,
      ∃ r, x ≤ r ∧ r ≤ x + 4 * be g ∧ PL (2 * S i + 32 * be i + r) = y)
    (hτ : 64 * be g ≤ τ) : ∃ r ≤ 100 * be g, PE (r + τ) = PL r := by
  have hb := be_pos g
  have hSg := S_le g
  have hS1 : S (g + 1) = S g + 32 * be g := rfl
  have hb1 := (be_succ g).1
  obtain ⟨i, hi⟩ : ∃ i, i = stg ((2 * S g + τ) / 2) := ⟨_, rfl⟩
  obtain ⟨h1, h2⟩ := stg_spec ((2 * S g + τ) / 2)
  rw [← hi] at h1 h2
  have hS2 : S (i + 1) = S i + 32 * be i := rfl
  have hgi : g + 1 ≤ i := by
    by_contra h
    have := S_mono (show i + 1 ≤ g + 1 by omega)
    omega
  have hbi : 16 * be g ≤ be i := hb1.trans (be_mono hgi)
  have hbi1 := (be_succ i).1
  obtain ⟨x, hx⟩ : ∃ x, 2 * S g + τ = 2 * S i + x := ⟨2 * S g + τ - 2 * S i, by omega⟩
  have hx1 : x < 64 * be i := by omega
  by_cases c1 : 32 * be i ≤ x
  · by_cases c2 : x + 4 * be g ≤ 64 * be i
    · obtain ⟨r, r1, r2, r3⟩ := hvE i (by omega) (x - 32 * be i) (by omega) (PL (2 * S g))
      refine ⟨2 * S i + 32 * be i + r - τ, by omega, ?_⟩
      rw [show 2 * S i + 32 * be i + r - τ + τ = 2 * S i + 32 * be i + r by omega, r3]
      exact (hwL g _ (by omega) (by omega)).symm
    · obtain ⟨r, r1, r2, r3⟩ := hvL g le_rfl 0 (by omega) (PE (2 * S (i + 1)))
      refine ⟨2 * S g + 32 * be g + r, by omega, ?_⟩
      rw [r3]
      exact hwE (i + 1) _ (by omega) (by omega)
  · by_cases c2 : x + 36 * be g ≤ 32 * be i
    · obtain ⟨r, r1, r2, r3⟩ := hvL g le_rfl 0 (by omega) (PE (2 * S i))
      refine ⟨2 * S g + 32 * be g + r, by omega, ?_⟩
      rw [r3]
      exact hwE i _ (by omega) (by omega)
    · by_cases c3 : 32 * be i - x + 4 * be g ≤ 32 * be g
      · obtain ⟨r, r1, r2, r3⟩ := hvE i (by omega) 0 (by omega) (PL (2 * S g))
        refine ⟨2 * S i + 32 * be i + r - τ, by omega, ?_⟩
        rw [show 2 * S i + 32 * be i + r - τ + τ = 2 * S i + 32 * be i + r by omega, r3]
        exact (hwL g _ (by omega) (by omega)).symm
      · obtain ⟨r, r1, r2, r3⟩ := hvE i (by omega) (64 * be g - (32 * be i - x)) (by omega)
          (PL (2 * S (g + 1)))
        refine ⟨2 * S i + 32 * be i + r - τ, by omega, ?_⟩
        rw [show 2 * S i + 32 * be i + r - τ + τ = 2 * S i + 32 * be i + r by omega, r3]
        exact (hwL (g + 1) _ (by omega) (by omega)).symm

/-! ## The meeting -/

/-- The table of rows that the algorithm uses: `ρ l` beats every smaller label in the frames. -/
def FrameTable (e : ℕ → ℕ → ℕ → Row) (ρ : ℕ → ℕ → ℕ → ℕ → Row) : Prop :=
  ∀ l m, m < l → ∀ (i j n : ℕ) (c : Code n) (H : SimpleGraph (Fin n)), Good c H →
    Elig n m (be i) → ∀ (a s : Fin n) (τ : ℕ), τ ≤ be i → ∀ o : Bool, ∃ t ≤ be i,
      run (act c) (ρ l i j) a t = rpos c (frame e j i (ρ m i j)) (s, [])
        (if o then 2 * ft e j i (2 * len i i + t) + τ
          else 2 * ft e j i (2 * len i i + be i + t) - τ)

/-- The growth of the stages against the bound of the source. -/
theorem be_le_need {n g l : ℕ} (hg : 2 ^ g ≤ 2 * n) :
    be (g + 1) ≤ 1366 * need n l := by
  have hlg := lt_two_pow_lg n
  have h1 : g < lg n + 1 := by
    refine (Nat.pow_lt_pow_iff_right (show 1 < 2 by norm_num)).1 ?_
    rw [pow_succ]; omega
  have h2 : 2 ^ Nat.size (g + 1) ≤ 4 * lg n := by
    obtain ⟨k, hk⟩ : ∃ k, Nat.size (g + 1) = k + 1 :=
      ⟨Nat.size (g + 1) - 1, by have := Nat.size_pos.2 (show 0 < g + 1 by omega); omega⟩
    have h3 : 2 ^ k ≤ g + 1 := Nat.lt_size.1 (by omega)
    have h4 : 1 ≤ lg n := Nat.succ_le_succ (Nat.zero_le _)
    rw [hk, pow_succ]; omega
  have h5 : be (g + 1) = 2 ^ 16 * ((2 ^ g) ^ 4 * 2 ^ Nat.size (g + 1)) := by
    unfold be
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1; ring
  rw [h5]
  calc 2 ^ 16 * ((2 ^ g) ^ 4 * 2 ^ Nat.size (g + 1))
      ≤ 2 ^ 16 * ((2 * n) ^ 4 * (4 * lg n)) := by gcongr
    _ = 4194304 * (n ^ 4 * lg n) := by ring
    _ ≤ 1366 * (3072 * (n ^ 4 * lg n + n ^ 2 * Nat.size l)) := by omega
    _ = _ := by unfold need; ring

/-- The constant of the time bound. -/
def K : ℕ := 212617656

section meet

variable {e : ℕ → ℕ → ℕ → Row} {ρ : ℕ → ℕ → ℕ → ℕ → Row} (he : Explores e) (hρ : FrameTable e ρ)
  {n : ℕ} {c : Code n} {H : SimpleGraph (Fin n)} (hg : Good c H)

include he hρ hg in
/-- **A short delay** ([Pattanayak2026Rendezvous] §5.4, PDF p.31): in a stage `i` that is
long enough, both agents execute their frames for the same degree bound, and the larger label meets
the smaller one. -/
theorem short_delay {g i : ℕ} (hn : n ≤ 2 ^ g) (hi : g < i) {lE lL : ℕ} (hne : lE ≠ lL)
    (hel : need n (min lE lL) ≤ be i) {τ : ℕ} (hτ : τ ≤ be i) (sE sL : Fin n) :
    ∃ r ≤ 76 * be i, wpos c e ρ lE sE (r + τ) = wpos c e ρ lL sL r := by
  have hS := S_le i
  have h4 := four_len i
  have hb := be_pos i
  have jE := latch_right ρ lE sE hg he hn hi
  have jL := latch_right ρ lL sL hg he hn hi
  obtain ⟨j, hj⟩ : ∃ j, j = Nat.size (maxDeg c) := ⟨_, rfl⟩
  rw [← hj] at jE jL
  -- the walk of an agent in the free slots
  have hwalk : ∀ (lab : ℕ) (s : Fin n), latch c e ρ lab s i = j → ∀ u, ft e j i u ≤ 16 * be i →
      wpos c e ρ lab s (2 * S i + 32 * be i + 2 * ft e j i u) =
        (run (astep c) (content e i (ρ lab i j)) (base c e ρ lab s i, []) u).1 := by
    intro lab s hl u hu
    rw [active_pos c e ρ lab s (by omega), hl]
    unfold rpos
    rw [ite_eq_left (by omega), Nat.mul_div_cancel_left _ (by norm_num), frame_run]
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · -- the later agent has the larger label
    rw [min_eq_left hlt.le] at hel
    obtain ⟨t, ht, hm⟩ := hρ lL lE hlt i j n c H hg hel (base c e ρ lL sL i) (base c e ρ lE sE i)
      τ hτ true
    have hft := ft_le e j i (2 * len i i + t)
    refine ⟨2 * S i + 32 * be i + 2 * ft e j i (2 * len i i + t), by omega, ?_⟩
    rw [hwalk lL sL jL _ (by omega), content_first e c i _ _ t ht,
      show 2 * S i + 32 * be i + 2 * ft e j i (2 * len i i + t) + τ =
        2 * S i + 32 * be i + (2 * ft e j i (2 * len i i + t) + τ) by omega,
      active_pos c e ρ lE sE (by omega), jE]
    exact hm.symm
  · -- the earlier agent has the larger label
    rw [min_eq_right hlt.le] at hel
    obtain ⟨t, ht, hm⟩ := hρ lE lL hlt i j n c H hg hel
      (run (act c) (ρ lE i j) (base c e ρ lE sE i) (be i)) (base c e ρ lL sL i) τ hτ false
    have hft := ft_le e j i (2 * len i i + be i + t)
    have hft' := le_ft e j i (2 * len i i + be i + t)
    refine ⟨2 * S i + 32 * be i + (2 * ft e j i (2 * len i i + be i + t) - τ), by omega, ?_⟩
    rw [active_pos c e ρ lL sL (by omega), jL,
      show 2 * S i + 32 * be i + (2 * ft e j i (2 * len i i + be i + t) - τ) + τ =
        2 * S i + 32 * be i + 2 * ft e j i (2 * len i i + be i + t) by omega,
      hwalk lE sE jE _ (by omega), content_second e c i _ _ t ht]
    exact hm

include he hρ hg in
/-- **The two agents meet after the later start, for every delay `τ`**, within
`K need n λ = O(n^4 log n + n² log λ)` rounds. -/
theorem code_meet_startup {lE lL : ℕ} (hne : lE ≠ lL) (sE sL : Fin n) (τ : ℕ) :
    ∃ r ≤ K * need n (min lE lL), wpos c e ρ lE sE (r + τ) = wpos c e ρ lL sL r := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt sE.pos
  obtain ⟨g, hg1, hg2⟩ := exists_stage hn
  have hB := be_le_need (l := min lE lL) hg2
  have hb := be_pos (g + 1)
  unfold K
  by_cases hτ : 64 * be (g + 1) ≤ τ
  · obtain ⟨r, h1, h2⟩ := long_delay (PE := wpos c e ρ lE sE) (PL := wpos c e ρ lL sL)
      (g := g + 1) (fun i r => wait_pos c e ρ lE sE) (fun i r => wait_pos c e ρ lL sL)
      (fun i hi x hx y => active_visits ρ lE sE hg he hg1 hi x hx y)
      (fun i hi x hx y => active_visits ρ lL sL hg he hg1 hi x hx y) hτ
    exact ⟨r, by omega, h2⟩
  · have hex : ∃ i, 64 * be (g + 1) + need n (min lE lL) ≤ be i :=
      ⟨64 * be (g + 1) + need n (min lE lL), (Nat.lt_two_pow_self).le.trans
        (Nat.pow_le_pow_right (by norm_num) (by omega))⟩
    obtain ⟨i, hi1, hi2⟩ : ∃ i, 64 * be (g + 1) + need n (min lE lL) ≤ be i ∧
        be i ≤ 32 * (64 * be (g + 1) + need n (min lE lL)) := by
      refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
      have h0 : Nat.find hex ≠ 0 := by
        intro h0
        have := Nat.find_spec hex
        rw [h0] at this
        have := be_mono (Nat.zero_le (g + 1))
        omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
      have h1 := Nat.find_min hex (show k < Nat.find hex by omega)
      have h2 := (be_succ k).2
      rw [hk]
      show be (k + 1) ≤ _
      omega
    have hgi : g < i := by
      by_contra h
      have := be_mono (show i ≤ g + 1 by omega)
      omega
    obtain ⟨r, h1, h2⟩ := short_delay he hρ hg hg1 hgi hne (by omega) (τ := τ) (by omega) sE sL
    exact ⟨r, by omega, h2⟩

end meet

/-! ## The row -/

theorem exists_program : ∃ e ρ, Explores e ∧ FrameTable e ρ := by
  obtain ⟨e, he⟩ := exists_explores
  obtain ⟨ρ, hρ⟩ := exists_frames e
  exact ⟨e, ρ, he, hρ⟩

/-- Algorithm Windows for the explorations `e` and the rows `ρ`, as an algorithm of the model. -/
def windowsAlgo (e : ℕ → ℕ → ℕ → Row) (ρ : ℕ → ℕ → ℕ → ℕ → Row) : model_labelled_startup.Algo :=
  ⟨Shared.SoloRun.soloAlgorithm (0, (0, 0), [], 0, 0) (wDec wstart (wop e ρ)),
    fun _ => soloProgram_silent _ _⟩

/-- What an admitted instance gives. -/
theorem admitted_labelled {alg : model_labelled_startup.Algo} {w : GraphAgentInstance}
    (h2 : alg.1.program.agents = 2) (hw : model_labelled_startup.admits alg w) :
    w.team = 2 ∧ Function.Injective w.labels ∧ w.H.Connected ∧ w.goodCount = 2 := by
  obtain ⟨hteam, -, hids, hpos, hgood, -, -, hconn, -⟩ := hw
  have ht : w.team = 2 := hteam.trans h2
  exact ⟨ht, hids, hconn trivial, by rw [hgood.2.2 rfl, ht]⟩

/-- The smaller label of the two agents. -/
theorem min_labels (w : GraphAgentInstance) (hteam : w.team = 2) (i j : Fin w.team) (hij : i ≠ j) :
    min (w.labels i) (w.labels j) = Assemble.GraphAgentsArbitraryLabels.minLabel w := by
  obtain ⟨k, hk⟩ := Assemble.GraphAgentsArbitraryLabels.minLabel_attained w
  have h1 := Assemble.GraphAgentsArbitraryLabels.minLabel_le w i
  have h2 := Assemble.GraphAgentsArbitraryLabels.minLabel_le w j
  have hk2 : k = i ∨ k = j := by
    rcases Shared.SoloRun.two_agents (Fin.cast hteam i) (Fin.cast hteam j) (Fin.cast hteam k)
      (fun he => hij (Fin.cast_injective hteam he)) with h | h
    · exact Or.inl (Fin.cast_injective hteam h)
    · exact Or.inr (Fin.cast_injective hteam h)
  rcases hk2 with rfl | rfl <;> omega

/-- On every admitted instance the program solves the task within `K need n λ` rounds of the later
start. -/
theorem windows_instance {e : ℕ → ℕ → ℕ → Row} {ρ : ℕ → ℕ → ℕ → ℕ → Row} (he : Explores e)
    (hρ : FrameTable e ρ) (w : GraphAgentInstance)
    (hw : model_labelled_startup.admits (windowsAlgo e ρ) w) :
    model_labelled_startup.Solves (windowsAlgo e ρ) w ∧
      model_labelled_startup.time (windowsAlgo e ρ) w ≤
        K * need w.n (Assemble.GraphAgentsArbitraryLabels.minLabel w) ∧
      model_labelled_startup.timeBounded (windowsAlgo e ρ) w := by
  obtain ⟨hteam, hinj, hconn, hgood⟩ := admitted_labelled rfl hw
  let f := Fintype.equivFin (Fin w.n)
  have hg := codeOf_good w.G w.compat f hconn
  obtain ⟨h1, h2⟩ := instance_startup (0, (0, 0), [], 0, 0) (wDec wstart (wop e ρ))
    (axes := axes_labelled) rfl hteam hgood
    (K * need w.n (Assemble.GraphAgentsArbitraryLabels.minLabel w)) fun i j hij wA wB => by
      have hne : w.labels i ≠ w.labels j := fun h => hij (hinj h)
      have hmin := min_labels w hteam i j hij
      rcases le_total wA wB with hle | hle
      · obtain ⟨r, r1, r2⟩ := code_meet_startup he hρ hg hne (f (w.start i)) (f (w.start j))
          (wB - wA)
        rw [Fintype.card_fin, hmin] at r1
        refine ⟨wB + r, by omega, by omega, ?_⟩
        rw [solo_pos w.G w.compat f, solo_pos w.G w.compat f,
          show wB + r - wA = r + (wB - wA) by omega, show wB + r - wB = r by omega]
        exact congrArg _ r2
      · obtain ⟨r, r1, r2⟩ := code_meet_startup he hρ hg hne.symm (f (w.start j)) (f (w.start i))
          (wA - wB)
        rw [Fintype.card_fin, min_comm, hmin] at r1
        refine ⟨wA + r, by omega, by omega, ?_⟩
        rw [solo_pos w.G w.compat f, solo_pos w.G w.compat f,
          show wA + r - wB = r + (wA - wB) by omega, show wA + r - wA = r by omega]
        exact congrArg _ r2.symm
  exact ⟨h1, leastTime_le (B := TimeBoundS parts_labelled (windowsAlgo e ρ).1 w) hteam.symm _ h2,
    ⟨hteam.symm, _, h2⟩⟩

/-- The two-node path with the labels `1, 2` is admitted for every program of two agents. -/
theorem admits_twoPathL {alg : model_labelled_startup.Algo} (h2 : alg.1.program.agents = 2) :
    model_labelled_startup.admits alg DelayRows.twoPathL :=
  ⟨h2.symm, DelayRows.twoPathL_ok axes_labelled rfl rfl rfl rfl rfl rfl rfl⟩

/-- **[Pattanayak2026Rendezvous] Theorem 1.3 (PDF p.4), agents that do not exist before their
start**: rendezvous within `O(n^4 log n + n² log λ)` rounds of the later start, for unknown `n`,
arbitrary distinct positive labels and every delay. -/
theorem obligation_Pattanayak2026Rendezvous_labelled_3_startup :
    Claims.rendezvous.obligation_Pattanayak2026Rendezvous_labelled_3
      model_labelled_startup model_labelled_startup_assumptions := by
  obtain ⟨e, ρ, he, hρ⟩ := exists_program
  refine ⟨windowsAlgo e ρ, 0, ⟨⟨DelayRows.twoPathL, admits_twoPathL rfl, trivial⟩,
    trivial, trivial, ⟨⟨2953023 * 442368, fun w hw => ?_⟩,
      fun w hw => (windows_instance he hρ w hw.1).2.2⟩,
    fun w hw => (windows_instance he hρ w hw.1).1⟩⟩
  refine (windows_instance he hρ w hw.1).2.1.trans ?_
  have h := Nat.mul_le_mul_left 2953023
    (need_le w.n (Assemble.GraphAgentsArbitraryLabels.minLabel w))
  rw [← Nat.mul_assoc] at h
  refine h.trans (le_of_eq ?_)
  show 2953023 * (442368 * (w.n ^ 4 * Nat.log2 w.n + w.n ^ 2 *
    (Nat.log2 (Assemble.GraphAgentsArbitraryLabels.minLabel w) + 1)) + 442368) =
    2953023 * 442368 * (w.n ^ 4 * Nat.log2 w.n + w.n ^ 2 *
    (Nat.log2 (Assemble.GraphAgentsArbitraryLabels.minLabel w) + 1)) + 2953023 * 442368
  ring

/-- **The model has a solver**: an algorithm solves every instance the model admits for it, and the
model admits one. -/
theorem labelled_startup_solver : ∃ alg : model_labelled_startup.Algo,
    (∃ w, model_labelled_startup.admits alg w) ∧
      ∀ w, model_labelled_startup.admits alg w → model_labelled_startup.Solves alg w := by
  obtain ⟨e, ρ, he, hρ⟩ := exists_program
  exact ⟨windowsAlgo e ρ, ⟨_, admits_twoPathL rfl⟩, fun w hw => (windows_instance he hρ w hw).1⟩

/-- **The task is not trivial**: an algorithm fails on an instance the model admits for it. -/
theorem labelled_startup_failing : ∃ (alg : model_labelled_startup.Algo) (w : _),
    model_labelled_startup.admits alg w ∧ ¬ model_labelled_startup.Solves alg w :=
  ⟨⟨Shared.SoloRun.soloAlgorithm 0 idleRule, fun _ => soloProgram_silent _ _⟩,
    DelayRows.twoPathL, admits_twoPathL rfl,
    idle_not_taskS _ _ fun _ _ hij he => hij (Fin.ext (congrArg Fin.val he))⟩


end MobilityMatters.Survey.Rendezvous.LabelledStartup

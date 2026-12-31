module

public import MobilityMatters.Survey.Exploration.IncDFS.Encode
public import MobilityMatters.Assemble.GraphAgents.Core
public import MobilityMatters.Survey.Exploration.TreePolylog.Engine

@[expose] public section

/-!
# The tree explorer as a program of the engine

`dfsProgram`: one agent, one control state, one data value, a register holding the packed state
of the machine (`regL`, decoded by `Function.invFun`, as `regL` is injective).  An activation of
the agent applies the configuration map `Fl` to (position, decoded register) (`stepD_active`);
in every run the agent's abstract configurations are iterates of `Fl` (`confD_iter`), and under a
fair schedule every iterate is reached (`confD_reaches`).
-/

namespace MobilityMatters.Survey.Exploration.IncDFS

open MobilityMatters.Common
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Exploration.TreePolylog

instance : Nonempty DSt := ⟨ds0⟩


/-- **The program.** -/
noncomputable def dfsProgram : GraphAgentProgram where
  agents := 1
  hagents := le_rfl
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun D => ⟨⟨none, 0⟩, none, regD D ds0⟩
  compute := fun D _ snap =>
    let r := dstep snap.degree (rvView D snap.degree snap.arrival) (decD D snap.own.reg)
    (0, { snap.own with reg := regD D r.2 }, actOf D snap.degree r.1)

/-- The algorithm wrapping `dfsProgram`. Its program is `dfsProgram` and its output is the
trivial constant output, assigning `none` in every component, so the algorithm carries no
output information beyond running `dfsProgram`. -/
noncomputable def dfsAlgorithm : GraphAgentAlgorithm where
  program := dfsProgram
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- The program is admissible for every communication model: it is silent. Stated unfolded: the legacy
`GraphAgentProgram.Admissible axes` is by definition `axes.communication = .none → Silent` (task 89,
off the legacy engine). -/
theorem dfs_admissible (axes : GraphAgentAxes) : axes.communication = .none → dfsProgram.Silent :=
  fun _ _ _ _ => rfl

/-! ## One activation -/

/-- The control state. -/
def dzst : Fin dfsProgram.states := ⟨0, by show 0 < 1; decide⟩

/-- The configuration of the lone agent. -/
abbrev DCfg (w : GraphAgentInstance) : Type :=
  ((graphAgentSystem w dfsProgram).Pos × (graphAgentSystem w dfsProgram).Light) ×
    dfsProgram.stateType

/-- The abstract configuration: position and decoded register. -/
noncomputable def absD {w : GraphAgentInstance} (x : DCfg w) : Fin w.n × DSt :=
  (x.1.1, decD w.D x.1.2.reg)

/-- **One activation**, on the agent's configuration. -/
noncomputable def pD (w : GraphAgentInstance) (x : DCfg w) : DCfg w :=
  ((moveAt w.G x.1.1 (dstep (w.G.degree x.1.1) (rvAt w.G x.1.1) (decD w.D x.1.2.reg)).1,
    { x.1.2 with reg := regD w.D (dstep (w.G.degree x.1.1) (rvAt w.G x.1.1) (decD w.D x.1.2.reg)).2 }),
   dzst)

section views

variable (w : GraphAgentInstance) (adv : (graphAgentSystem w dfsProgram).Adv)
  (pos : Fin dfsProgram.agents → Fin w.n × dfsProgram.Mem w.D) (i : Fin dfsProgram.agents)

/-- The `degree` field of the view of agent `i` at the positions `pos`, under the adversary
`adv`, is the degree of the node `(pos i).1` in `w.G`. No hypothesis on `adv`, `pos` or `i`
is needed: this is the definition of `look`. -/
theorem lookD_degree : ((graphAgentSystem w dfsProgram).look adv pos i).degree =
    w.G.degree (pos i).1 := rfl

/-- The `arrival` field of the view of agent `i` at the positions `pos`, under the adversary
`adv`, is `w.G.rev (pos i).1` at the valid ports of the node `(pos i).1` and the identity at the
other ports. No hypothesis on `adv`, `pos` or `i` is needed: this is the definition of `look`. -/
theorem lookD_arrival : ((graphAgentSystem w dfsProgram).look adv pos i).arrival =
    fun p => if p.val < w.G.degree (pos i).1 then w.G.rev (pos i).1 p else p := rfl

/-- The `own` field of the view of agent `i` at the positions `pos`, under the adversary
`adv`, is `(pos i).2`: the memory component of agent `i`'s position-memory pair. No
hypothesis on `adv`, `pos` or `i` is needed: this is the definition of `look`. -/
theorem lookD_own : ((graphAgentSystem w dfsProgram).look adv pos i).own = (pos i).2 := rfl

/-- Moving by the action `.stay` leaves agent `i` at the node `(pos i).1` of its current
position-memory pair `pos i`, under the adversary `adv`. No hypothesis on `adv`, `pos` or
`i` is needed: this is the definition of `move`. -/
theorem moveD_stay : (graphAgentSystem w dfsProgram).move adv pos i .stay = (pos i).1 := rfl

/-- Moving by the action `.leave p`, for a port `p : Fin w.D`, moves agent `i` from the
node `(pos i).1` of its current position-memory pair `pos i` to `w.G.nbr (pos i).1 p`,
the neighbour of `(pos i).1` along port `p` in `w.G`, under the adversary `adv`, when `p` is a
valid port of `(pos i).1` (`hp`). -/
theorem moveD_leave (p : Fin w.D) (hp : p.val < w.G.degree (pos i).1) :
    (graphAgentSystem w dfsProgram).move adv pos i (.leave p) = w.G.nbr (pos i).1 p :=
  if_pos hp

end views

/-- Computing `dfsProgram` in control state `s` on the view of agent `i` at the positions
`pos`, under the adversary `adv`, returns the control state `dzst`, the memory `(pos i).2`
with its register replaced by `regD w.D` of the second component of
`dstep (w.G.degree (pos i).1) (rvView w.D (w.G.degree (pos i).1) (w.G.rev (pos i).1))
(decD w.D (pos i).2.reg)`, and the action `actOf w.D (w.G.degree (pos i).1)` of the first
component of that same `dstep` call. In particular the result does not depend on `s`.
No hypothesis is needed: this is the definition of `compute` together with the view lemmas
`lookD_degree`, `lookD_arrival` and `lookD_own`. -/
theorem computeD_look (w : GraphAgentInstance) (s : dfsProgram.stateType)
    (adv : (graphAgentSystem w dfsProgram).Adv)
    (pos : Fin dfsProgram.agents → Fin w.n × dfsProgram.Mem w.D) (i : Fin dfsProgram.agents) :
    (dfsProgram.toAlgorithm w).compute s ((graphAgentSystem w dfsProgram).look adv pos i) =
      (dzst, { (pos i).2 with reg := regD w.D (dstep (w.G.degree (pos i).1)
        (rvView w.D (w.G.degree (pos i).1) (w.G.rev (pos i).1)) (decD w.D (pos i).2.reg)).2 },
        actOf w.D (w.G.degree (pos i).1) (dstep (w.G.degree (pos i).1)
          (rvView w.D (w.G.degree (pos i).1) (w.G.rev (pos i).1)) (decD w.D (pos i).2.reg)).1) := by
  rw [← rvView_mask w.D (w.G.degree (pos i).1) (w.G.rev (pos i).1)]
  rfl

/-- **An activated agent applies `pD`.** -/
theorem stepD_active (w : GraphAgentInstance) (active : Set (Fin dfsProgram.agents))
    (adv : (graphAgentSystem w dfsProgram).Adv) (c : GraphAgentConf w dfsProgram)
    (i : Fin dfsProgram.agents) (hi : i ∈ active) :
    Common.step (graphAgentSystem w dfsProgram) (dfsProgram.toAlgorithm w) active adv c i =
      pD w (c i) := by
  unfold Common.step
  simp only [hi, ite_true]
  erw [computeD_look w (c i).2 adv (fun j => (c j).1) i]
  simp only
  rw [rvView_eq]
  unfold pD
  generalize (dstep (w.G.degree (c i).1.1) (rvAt w.G (c i).1.1) (decD w.D (c i).1.2.reg)) = r
  obtain ⟨mv, st⟩ := r
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  simp only
  cases mv with
  | none => exact moveD_stay w adv _ i
  | some q =>
    by_cases hq : q < w.G.degree (c i).1.1
    · have hq' : q < w.D := lt_of_lt_of_le hq (w.G.degree_le _)
      have : actOf w.D (w.G.degree (c i).1.1) (some q) = .leave ⟨q, hq'⟩ := by
        simp [actOf, hq, hq']
      rw [this]
      erw [moveD_leave w adv (fun j => (c j).1) i _ hq]
      simp only [moveAt, hq, dite_true]
      rfl
    · have : actOf w.D (w.G.degree (c i).1.1) (some q) = .stay := by simp [actOf, hq]
      rw [this]
      erw [moveD_stay w adv (fun j => (c j).1) i]
      simp [moveAt, hq]

/-- The register is the code of a good state. -/
def RegOKD {w : GraphAgentInstance} (x : DCfg w) : Prop :=
  ∃ S : DSt, Good w.D S ∧ (x.1.2.reg : ℕ) = regD w.D S

/-- A `Good D S` state is `GoodC D S`. The hypothesis `h` gives, among its components,
that every entry `e` of `S.stk` satisfies `e < D`; `GoodC D S` only requires `e < D + 1`
for each such entry, which follows by `Nat.lt_succ_of_lt`. -/
theorem good_goodC {D : ℕ} {S : DSt} (h : Good D S) : GoodC D S :=
  fun e he => Nat.lt_succ_of_lt (h.2.1 e he)

/-- If `S` is `Good w.D S` and the register of `x` encodes `S`, that is
`(x.1.2.reg : ℕ) = regD w.D S`, then the abstract configuration of `x` is `(x.1.1, S)`:
the position `(x.1.1)` together with the decoded state `S`, since decoding inverts
`regD` on good states via `good_goodC` and `decD_regD`. -/
theorem absD_of_ok {w : GraphAgentInstance} (x : DCfg w) (S : DSt) (hS : Good w.D S)
    (hx : (x.1.2.reg : ℕ) = regD w.D S) : absD x = (x.1.1, S) := by
  show (x.1.1, decD w.D x.1.2.reg) = _
  rw [hx, decD_regD _ _ (good_goodC hS)]

/-- **`pD` follows `Fd`** on configurations with a good register. -/
theorem absD_pD (w : GraphAgentInstance) (x : DCfg w) (hx : RegOKD x) :
    absD (pD w x) = Fd w.G (absD x) ∧ RegOKD (pD w x) := by
  obtain ⟨S, hS, hreg⟩ := hx
  have ha := absD_of_ok x S hS hreg
  have hS' : Good w.D (Fd w.G (x.1.1, S)).2 := good_step w.G (x.1.1, S) hS
  have hdec : decD w.D x.1.2.reg = S := by rw [hreg, decD_regD _ _ (good_goodC hS)]
  have hp : pD w x = ((moveAt w.G x.1.1 (dstep (w.G.degree x.1.1) (rvAt w.G x.1.1) S).1,
      { x.1.2 with reg := regD w.D (dstep (w.G.degree x.1.1) (rvAt w.G x.1.1) S).2 }), dzst) := by
    unfold pD; rw [hdec]; rfl
  refine ⟨?_, ⟨_, hS', by rw [hp]; rfl⟩⟩
  rw [ha, hp]
  exact absD_of_ok _ _ hS' rfl

/-- Iterating the one-activation map `pD w` from a configuration `x` whose register is
good (`hx : RegOKD x`) tracks the configuration map `Fd w.G` on abstract configurations:
for every `j`, `absD ((pD w)^[j] x) = (Fd w.G)^[j] (absD x)`, and `RegOKD` still holds
at every iterate `(pD w)^[j] x`. This is the induction on `j` using `absD_pD` at each
step. -/
theorem absD_iter (w : GraphAgentInstance) (x : DCfg w) (hx : RegOKD x) :
    ∀ j, absD ((pD w)^[j] x) = (Fd w.G)^[j] (absD x) ∧ RegOKD ((pD w)^[j] x) := by
  intro j
  induction j with
  | zero => exact ⟨rfl, hx⟩
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    obtain ⟨h3, h4⟩ := absD_pD w _ h2
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply', h3, h1, Function.iterate_succ_apply']
    · rw [Function.iterate_succ_apply']; exact h4

/-- If `hx : RegOKD x`, so the register of `x` encodes some good state `S`, then the
register value `(x.1.2.reg : ℕ)` equals `regD w.D (absD x).2`: the encoding of the
decoded state of `x`, since `absD_of_ok` identifies `absD x` with `(x.1.1, S)`. -/
theorem regD_eq_of_ok {w : GraphAgentInstance} (x : DCfg w) (hx : RegOKD x) :
    (x.1.2.reg : ℕ) = regD w.D (absD x).2 := by
  obtain ⟨S, hS, hreg⟩ := hx
  rw [absD_of_ok x S hS hreg]; exact hreg


/-- The `mem` component of the memory is invariant under iteration of the one-activation
map `pD w`: for every `j`, the `mem` component of `((pD w)^[j] x).1.2` equals that of
`x.1.2`. Each `pD` step leaves `mem` unchanged, only the register (and the position and
control state) changing, so this follows by induction on `j`. No hypothesis on `x` is
needed. -/
theorem memD_iter (w : GraphAgentInstance) (x : DCfg w) (j : ℕ) :
    ((pD w)^[j] x).1.2.mem = x.1.2.mem := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, ih]; rfl

/-! ## Runs -/

section exec

variable {w : GraphAgentInstance}

theorem confD_succ
    (e : Common.RelaxedExecution (graphAgentSystem w dfsProgram) (dfsProgram.toAlgorithm w))
    (i : Fin dfsProgram.agents) (t : ℕ) (hf : e.FollowsStep t i) :
    e.conf (t + 1) i = pD w (e.conf t i) ∨ e.conf (t + 1) i = e.conf t i := by
  by_cases hi : i ∈ e.sched t
  · left; exact hf.trans (stepD_active w _ _ _ i hi)
  · right; exact Common.RelaxedExecution.inactive_unchanged hf hi

theorem confD_iter
    (e : Common.RelaxedExecution (graphAgentSystem w dfsProgram) (dfsProgram.toAlgorithm w))
    (i : Fin dfsProgram.agents) (t : ℕ) (hf : ∀ r < t, e.FollowsStep r i) :
    ∃ j, e.conf t i = (pD w)^[j] (e.conf 0 i) := by
  induction t with
  | zero => exact ⟨0, rfl⟩
  | succ t ih =>
    obtain ⟨j, hj⟩ := ih (fun r hr => hf r (by omega))
    rcases confD_succ e i t (hf t (by omega)) with h | h
    · exact ⟨j + 1, h.trans ((congrArg (pD w) hj).trans
        (Function.iterate_succ_apply' (pD w) j _).symm)⟩
    · exact ⟨j, h.trans hj⟩

theorem confD_reaches
    (e : Common.RelaxedExecution (graphAgentSystem w dfsProgram) (dfsProgram.toAlgorithm w))
    (i : Fin dfsProgram.agents) (hfair : e.sched.Fair) (hf : ∀ t, e.FollowsStep t i) :
    ∀ j, ∃ t, e.conf t i = (pD w)^[j] (e.conf 0 i) := by
  classical
  intro j
  induction j with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    obtain ⟨t, ht⟩ := ih
    have hex : ∃ t', t ≤ t' ∧ i ∈ e.sched t' := by
      obtain ⟨t', h1, h2⟩ := hfair i t; exact ⟨t', h1, h2⟩
    let t' := Nat.find hex
    have hspec : t ≤ t' ∧ i ∈ e.sched t' := Nat.find_spec hex
    have hconst : ∀ r, t ≤ r → r ≤ t' → e.conf r i = e.conf t i := by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base => intro _; rfl
      | succ r hr ih =>
        intro hle
        have hna : i ∉ e.sched r := fun hin => Nat.find_min hex (by omega) ⟨hr, hin⟩
        exact (Common.RelaxedExecution.inactive_unchanged (hf r) hna).trans (ih (by omega))
    refine ⟨t' + 1, ?_⟩
    have h1 : e.conf (t' + 1) i = pD w (e.conf t' i) :=
      (hf t').trans (stepD_active w _ _ _ i hspec.2)
    rw [h1, hconst t' hspec.1 le_rfl, ht]
    exact (Function.iterate_succ_apply' (pD w) j _).symm

theorem confD_after
    (e : Common.RelaxedExecution (graphAgentSystem w dfsProgram) (dfsProgram.toAlgorithm w))
    (i : Fin dfsProgram.agents) (hf : ∀ t, e.FollowsStep t i) (T : ℕ) (x : DCfg w)
    (hT : e.conf T i = x) (hx : pD w x = x) : ∀ t, T ≤ t → e.conf t i = x := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact hT
  | succ t _ ih =>
    rcases confD_succ e i t (hf t) with h | h
    · rw [h, ih, hx]
    · rw [h, ih]

end exec

end MobilityMatters.Survey.Exploration.IncDFS

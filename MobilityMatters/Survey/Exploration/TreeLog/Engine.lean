module

public import MobilityMatters.Survey.Exploration.TreeLog.Bound
public import MobilityMatters.Survey.Exploration.TreePolylog.Engine

@[expose] public section

/-!
# The tree explorer as a program of the engine

`logProgram`: one agent, one control state, one data value, a register holding the packed state
of the machine (`regL`, decoded by `Function.invFun`, as `regL` is injective).  An activation of
the agent applies the configuration map `Fl` to (position, decoded register) (`stepL_active`);
in every run the agent's abstract configurations are iterates of `Fl` (`confL_iter`), and under a
fair schedule every iterate is reached (`confL_reaches`).
-/

namespace MobilityMatters.Survey.Exploration.TreeLog

open MobilityMatters.Common
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Exploration.TreePolylog

instance : Nonempty LSt := ⟨lst0⟩

/-- Decoding the register. -/
noncomputable def decL : ℕ → LSt := Function.invFun regL

/-- Decoding an encoded register returns the original state. `decL` is `Function.invFun regL`, and `regL` is injective (`regL_inj`), so `decL (regL s) = s` for every `s : LSt`. -/
theorem decL_regL (s : LSt) : decL (regL s) = s := Function.leftInverse_invFun regL_inj s

attribute [local irreducible] regL decL lstep vcode Lc

/-- **The program.** -/
noncomputable def logProgram : GraphAgentProgram where
  agents := 1
  hagents := le_rfl
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, regL lst0⟩
  compute := fun D _ snap =>
    let r := lstep snap.degree (rvView D snap.degree snap.arrival) (decL snap.own.reg)
    (0, { snap.own with reg := regL r.2 }, actOf D snap.degree r.1)

/-- The algorithm built from `logProgram`. Its `program` is `logProgram`, and its `output` is the constant function returning `<none, none, none, none>` for every input; no output is produced from the run. -/
noncomputable def logAlgorithm : GraphAgentAlgorithm where
  program := logProgram
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- The program is silent.  (Task 90: the legacy `logProgram.Admissible axes`, unfolded.) -/
theorem log_admissible (axes : GraphAgentAxes) :
    axes.communication = .none → logProgram.Silent :=
  fun _ _ _ _ => rfl

/-! ## One activation -/

/-- The control state. -/
def lzst : Fin logProgram.states := ⟨0, by show 0 < 1; decide⟩

/-- The configuration of the lone agent. -/
abbrev LCfg (w : GraphAgentInstance) : Type :=
  ((graphAgentSystem w logProgram).Pos × (graphAgentSystem w logProgram).Light) ×
    logProgram.stateType

/-- The abstract configuration: position and decoded register. -/
noncomputable def absL {w : GraphAgentInstance} (x : LCfg w) : Fin w.n × LSt :=
  (x.1.1, decL x.1.2.reg)

/-- **One activation**, on the agent's configuration. -/
noncomputable def pL (w : GraphAgentInstance) (x : LCfg w) : LCfg w :=
  ((moveAt w.G x.1.1 (lstep (w.G.degree x.1.1) (rvAt w.G x.1.1) (decL x.1.2.reg)).1,
    { x.1.2 with reg := regL (lstep (w.G.degree x.1.1) (rvAt w.G x.1.1) (decL x.1.2.reg)).2 }),
   lzst)

section views

variable (w : GraphAgentInstance) (adv : (graphAgentSystem w logProgram).Adv)
  (pos : Fin logProgram.agents → Fin w.n × logProgram.Mem w.D) (i : Fin logProgram.agents)

/-- The `degree` field seen by agent `i` in the `look` snapshot under adversary `adv` and positions `pos` is the degree of the vertex `(pos i).1` in `w.G`. -/
theorem lookL_degree : ((graphAgentSystem w logProgram).look adv pos i).degree =
    w.G.degree (pos i).1 := rfl

/-- The `arrival` field seen by agent `i` in the `look` snapshot under adversary `adv` and positions `pos` is `w.G.rev (pos i).1`, the reverse-port datum of the vertex `(pos i).1` in `w.G`, at the valid ports of `(pos i).1`, and the identity at the other ports. -/
theorem lookL_arrival : ((graphAgentSystem w logProgram).look adv pos i).arrival =
    fun p => if p.val < w.G.degree (pos i).1 then w.G.rev (pos i).1 p else p := rfl

/-- The `own` field seen by agent `i` in the `look` snapshot under adversary `adv` and positions `pos` is exactly the light `(pos i).2` at the position of agent `i`. -/
theorem lookL_own : ((graphAgentSystem w logProgram).look adv pos i).own = (pos i).2 := rfl

/-- A `.stay` action moves agent `i` to its current vertex `(pos i).1`: under adversary `adv` and positions `pos`, the `move` result is `(pos i).1`. -/
theorem moveL_stay : (graphAgentSystem w logProgram).move adv pos i .stay = (pos i).1 := rfl

/-- A `.leave p` action through a valid port `p` of the current vertex `(pos i).1` moves agent `i` to the neighbour reached via `p`: the `move` result is `w.G.nbr (pos i).1 p`. -/
theorem moveL_leave (p : Fin w.D) (hp : p.val < w.G.degree (pos i).1) :
    (graphAgentSystem w logProgram).move adv pos i (.leave p) = w.G.nbr (pos i).1 p :=
  ite_eq_left hp

end views

/-- Computing `logProgram` on the `look` snapshot of agent `i` (under adversary `adv` and positions `pos`), from any control state `s`, returns the control state `lzst`, the light `(pos i).2` with its register replaced by `regL` of the second component of `lstep (w.G.degree (pos i).1) (rvView w.D (w.G.degree (pos i).1) (w.G.rev (pos i).1)) (decL (pos i).2.reg)`, and the action `actOf w.D (w.G.degree (pos i).1)` applied to the first component of that same `lstep` call. -/
theorem computeL_look (w : GraphAgentInstance) (s : logProgram.stateType)
    (adv : (graphAgentSystem w logProgram).Adv)
    (pos : Fin logProgram.agents → Fin w.n × logProgram.Mem w.D) (i : Fin logProgram.agents) :
    (logProgram.toAlgorithm w).compute s ((graphAgentSystem w logProgram).look adv pos i) =
      (lzst, { (pos i).2 with reg := regL (lstep (w.G.degree (pos i).1)
        (rvView w.D (w.G.degree (pos i).1) (w.G.rev (pos i).1)) (decL (pos i).2.reg)).2 },
        actOf w.D (w.G.degree (pos i).1) (lstep (w.G.degree (pos i).1)
          (rvView w.D (w.G.degree (pos i).1) (w.G.rev (pos i).1)) (decL (pos i).2.reg)).1) := by
  rw [← rvView_mask w.D (w.G.degree (pos i).1) (w.G.rev (pos i).1)]
  rfl

/-- **An activated agent applies `pL`.** -/
theorem stepL_active (w : GraphAgentInstance) (active : Set (Fin logProgram.agents))
    (adv : (graphAgentSystem w logProgram).Adv) (c : GraphAgentConf w logProgram)
    (i : Fin logProgram.agents) (hi : i ∈ active) :
    Common.step (graphAgentSystem w logProgram) (logProgram.toAlgorithm w) active adv c i =
      pL w (c i) := by
  unfold Common.step
  simp only [hi, ite_true]
  erw [computeL_look w (c i).2 adv (fun j => (c j).1) i]
  simp only
  rw [rvView_eq]
  unfold pL
  generalize (lstep (w.G.degree (c i).1.1) (rvAt w.G (c i).1.1) (decL (c i).1.2.reg)) = r
  obtain ⟨mv, st⟩ := r
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  simp only
  cases mv with
  | none => exact moveL_stay w adv _ i
  | some q =>
    by_cases hq : q < w.G.degree (c i).1.1
    · have hq' : q < w.D := lt_of_lt_of_le hq (w.G.degree_le _)
      have : actOf w.D (w.G.degree (c i).1.1) (some q) = .leave ⟨q, hq'⟩ := by
        simp [actOf, hq, hq']
      rw [this]
      erw [moveL_leave w adv (fun j => (c j).1) i _ hq]
      simp only [moveAt, hq, dite_true]
      rfl
    · have : actOf w.D (w.G.degree (c i).1.1) (some q) = .stay := by simp [actOf, hq]
      rw [this]
      erw [moveL_stay w adv (fun j => (c j).1) i]
      simp [moveAt, hq]

/-- `pL` follows `Fl` on the abstract configurations. -/
theorem absL_pL (w : GraphAgentInstance) (x : LCfg w) : absL (pL w x) = Fl w.G (absL x) := by
  unfold absL pL
  simp only [decL_regL]
  rfl

/-- Abstracting after `j` applications of `pL` is applying `Fl` `j` times to the abstract configuration. That is, `absL ((pL w)^[j] x) = (Fl w.G)^[j] (absL x)`, for every configuration `x : LCfg w` and every `j : Nat`; no hypothesis on `x` is needed. -/
theorem absL_iter (w : GraphAgentInstance) (x : LCfg w) (j : ℕ) :
    absL ((pL w)^[j] x) = (Fl w.G)^[j] (absL x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, absL_pL]

/-- The register is the code of a state. -/
def RegOKL {w : GraphAgentInstance} (x : LCfg w) : Prop := ∃ st : LSt, (x.1.2.reg : ℕ) = regL st

/-- One activation of `pL` leaves the register coded. The register of `pL w x` is `regL` of the second component of `lstep (w.G.degree x.1.1) (rvAt w.G x.1.1) (decL x.1.2.reg)`, so `RegOKL (pL w x)` holds for every `x : LCfg w`, with no hypothesis on `x`. -/
theorem regOKL_pL (w : GraphAgentInstance) (x : LCfg w) : RegOKL (pL w x) := by
  refine ⟨(lstep (w.G.degree x.1.1) (rvAt w.G x.1.1) (decL x.1.2.reg)).2, ?_⟩
  unfold pL
  rfl

/-- A coded register stays coded under any number of activations of `pL`. If `hx : RegOKL x`, then `RegOKL ((pL w)^[j] x)` for every `j : Nat`; the hypothesis `hx` is needed for `j = 0` and is preserved by each application of `pL` (see `regOKL_pL`). -/
theorem regOKL_iter (w : GraphAgentInstance) (x : LCfg w) (hx : RegOKL x) (j : ℕ) :
    RegOKL ((pL w)^[j] x) := by
  cases j with
  | zero => exact hx
  | succ j => rw [Function.iterate_succ_apply']; exact regOKL_pL w _

/-- With a coded register, the register is the code of the abstract state. -/
theorem regL_eq_of_ok {w : GraphAgentInstance} (x : LCfg w) (hx : RegOKL x) :
    (x.1.2.reg : ℕ) = regL (absL x).2 := by
  obtain ⟨st, hst⟩ := hx
  unfold absL
  simp only
  rw [hst, decL_regL]

/-- Activations of `pL` do not change the `mem` component of the light. The `mem` field of `((pL w)^[j] x).1.2` is the same as `x.1.2.mem`, for every configuration `x : LCfg w` and every `j : Nat`; `pL` only replaces the register. -/
theorem memL_iter (w : GraphAgentInstance) (x : LCfg w) (j : ℕ) :
    ((pL w)^[j] x).1.2.mem = x.1.2.mem := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, ih]; rfl

/-! ## Runs -/

section exec

variable {w : GraphAgentInstance}

theorem confL_succ
    (e : Common.RelaxedExecution (graphAgentSystem w logProgram) (logProgram.toAlgorithm w))
    (i : Fin logProgram.agents) (t : ℕ) (hf : e.FollowsStep t i) :
    e.conf (t + 1) i = pL w (e.conf t i) ∨ e.conf (t + 1) i = e.conf t i := by
  by_cases hi : i ∈ e.sched t
  · left; exact hf.trans (stepL_active w _ _ _ i hi)
  · right; exact Common.RelaxedExecution.inactive_unchanged hf hi

theorem confL_iter
    (e : Common.RelaxedExecution (graphAgentSystem w logProgram) (logProgram.toAlgorithm w))
    (i : Fin logProgram.agents) (t : ℕ) (hf : ∀ r < t, e.FollowsStep r i) :
    ∃ j, e.conf t i = (pL w)^[j] (e.conf 0 i) := by
  induction t with
  | zero => exact ⟨0, rfl⟩
  | succ t ih =>
    obtain ⟨j, hj⟩ := ih (fun r hr => hf r (by omega))
    rcases confL_succ e i t (hf t (by omega)) with h | h
    · exact ⟨j + 1, h.trans ((congrArg (pL w) hj).trans
        (Function.iterate_succ_apply' (pL w) j _).symm)⟩
    · exact ⟨j, h.trans hj⟩

theorem confL_reaches
    (e : Common.RelaxedExecution (graphAgentSystem w logProgram) (logProgram.toAlgorithm w))
    (i : Fin logProgram.agents) (hfair : e.sched.Fair) (hf : ∀ t, e.FollowsStep t i) :
    ∀ j, ∃ t, e.conf t i = (pL w)^[j] (e.conf 0 i) := by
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
    have h1 : e.conf (t' + 1) i = pL w (e.conf t' i) :=
      (hf t').trans (stepL_active w _ _ _ i hspec.2)
    rw [h1, hconst t' hspec.1 le_rfl, ht]
    exact (Function.iterate_succ_apply' (pL w) j _).symm

theorem confL_after
    (e : Common.RelaxedExecution (graphAgentSystem w logProgram) (logProgram.toAlgorithm w))
    (i : Fin logProgram.agents) (hf : ∀ t, e.FollowsStep t i) (T : ℕ) (x : LCfg w)
    (hT : e.conf T i = x) (hx : pL w x = x) : ∀ t, T ≤ t → e.conf t i = x := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact hT
  | succ t _ ih =>
    rcases confL_succ e i t (hf t) with h | h
    · rw [h, ih, hx]
    · rw [h, ih]

end exec

end MobilityMatters.Survey.Exploration.TreeLog

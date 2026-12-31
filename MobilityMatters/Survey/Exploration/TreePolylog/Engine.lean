module

public import MobilityMatters.Survey.Exploration.TreePolylog.Run
public import MobilityMatters.Survey.Exploration.TreePolylog.Encode
public import MobilityMatters.Assemble.GraphAgents.Execution
public import MobilityMatters.Formalization.TeamFromInstance

@[expose] public section

/-!
# The tree explorer as a program of the engine

`polyProgram`: one agent, one control state, one data value, a register holding the packed state
of the machine (`regOf`, decoded by `Function.invFun`, as `regOf` is injective).  An activation of
the agent applies the configuration map `Fs` to (position, decoded register) (`step_active`);
in every run the agent's abstract configurations are iterates of `Fs` (`conf_iter`), and under a
fair schedule every iterate is reached (`conf_reaches`).

Migration: `poly_admissible` unfolds the definitionally equal legacy communication guard.
-/

namespace MobilityMatters.Survey.Exploration.TreePolylog

open MobilityMatters.Common
open MobilityMatters.Graphs
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents

instance : Nonempty St := ⟨st0⟩

/-- Decoding the register. -/
noncomputable def decReg : ℕ → St := Function.invFun regOf

/-- `decReg` is a left inverse of `regOf`: for every machine state `s : St`, decoding the register value `regOf s` returns `s` itself. The proof uses injectivity of `regOf` (`regOf_inj`) via `Function.leftInverse_invFun`; no other hypothesis is needed. -/
theorem decReg_regOf (s : St) : decReg (regOf s) = s := Function.leftInverse_invFun regOf_inj s

attribute [local irreducible] regOf decReg mstep

/-- The arrival map of the view, on numbers. -/
def rvView (D deg : ℕ) (arrival : Fin D → Fin D) (q : ℕ) : ℕ :=
  if h : q < deg ∧ q < D then (arrival ⟨q, h.2⟩).val else 0

/-- The action of a move. -/
def actOf (D deg : ℕ) : Option ℕ → AgentAct (Fin D)
  | some q => if h : q < deg ∧ q < D then .leave ⟨q, h.2⟩ else .stay
  | none => .stay

/-- **The program.** -/
noncomputable def polyProgram : GraphAgentProgram where
  agents := 1
  hagents := le_rfl
  states := 1
  hstates := le_rfl
  dataStates := 1
  hdata := le_rfl
  usesReg := true
  init := 0
  initLight := fun _ => ⟨⟨none, 0⟩, none, regOf st0⟩
  compute := fun D _ snap =>
    let r := mstep snap.degree (rvView D snap.degree snap.arrival) (decReg snap.own.reg)
    (0, { snap.own with reg := regOf r.2 }, actOf D snap.degree r.1)

/-- The `GraphAgentAlgorithm` built from `polyProgram`. Its program is `polyProgram`, and its `output` is constantly the quadruple `⟨none, none, none, none⟩`, so the algorithm produces no output and all of its behaviour is in `polyProgram.compute`. -/
noncomputable def polyAlgorithm : GraphAgentAlgorithm where
  program := polyProgram
  output := fun _ => ⟨fun _ _ => ⟨none, none, none, none⟩⟩

/-- For any axes `axes : GraphAgentAxes`, if `axes.communication = .none` then `polyProgram` is `Silent`. The hypothesis is the only premise; the conclusion is `polyProgram.Silent`, and the proof is by definitional equality (`rfl`), so it does not depend on any other field of `axes`. -/
theorem poly_admissible (axes : GraphAgentAxes) : (axes.communication = .none → polyProgram.Silent) :=
  fun _ _ _ _ => rfl

/-! ## One activation -/

/-- The control state. -/
def zst : Fin polyProgram.states := ⟨0, by show 0 < 1; decide⟩

/-- The configuration of the lone agent. -/
abbrev PCfg (w : GraphAgentInstance) : Type :=
  ((graphAgentSystem w polyProgram).Pos × (graphAgentSystem w polyProgram).Light) ×
    polyProgram.stateType

/-- The abstract configuration: position and decoded register. -/
noncomputable def absC {w : GraphAgentInstance} (x : PCfg w) : Fin w.n × St :=
  (x.1.1, decReg x.1.2.reg)

/-- **One activation**, on the agent's configuration. -/
noncomputable def pF (w : GraphAgentInstance) (x : PCfg w) : PCfg w :=
  ((moveAt w.G x.1.1 (mstep (w.G.degree x.1.1) (rvAt w.G x.1.1) (decReg x.1.2.reg)).1,
    { x.1.2 with reg := regOf (mstep (w.G.degree x.1.1) (rvAt w.G x.1.1) (decReg x.1.2.reg)).2 }),
   zst)

/-- For an instance `w` and node `x : Fin w.n`, the view-based arrival function `rvView w.D (w.G.degree x) (w.G.rev x)` agrees with the graph-based arrival function `rvAt w.G x` as functions of the port number `q`. This bridges the arrival data seen in a `polyProgram` activation and the arrival data used by `pF` and `Fs`. -/
theorem rvView_eq (w : GraphAgentInstance) (x : Fin w.n) :
    rvView w.D (w.G.degree x) (w.G.rev x) = rvAt w.G x := by
  funext q
  unfold rvView rvAt
  by_cases hq : q < w.G.degree x
  · rw [dif_pos ⟨hq, lt_of_lt_of_le hq (w.G.degree_le x)⟩, dif_pos hq]
  · rw [dif_neg (fun h => hq h.1), dif_neg hq]

/-- For an instance `w`, node `x : Fin w.n` and requested move `r : Option ℕ`, interpreting `actOf w.D (w.G.degree x) r` as a position (`.stay` gives `x`, `.leave p` gives `w.G.nbr x p`, `.terminate` gives `x`) gives exactly `moveAt w.G x r`. Thus the action computed by `polyProgram` moves the agent to the same node as the abstract move in `pF`. -/
theorem move_actOf (w : GraphAgentInstance) (x : Fin w.n) (r : Option ℕ) :
    (match actOf w.D (w.G.degree x) r with
      | .stay => x
      | .leave p => w.G.nbr x p
      | .terminate => x) = moveAt w.G x r := by
  cases r with
  | none => rfl
  | some q =>
    by_cases hq : q < w.G.degree x
    · have hq' : q < w.D := lt_of_lt_of_le hq (w.G.degree_le x)
      simp [actOf, moveAt, hq, hq']
    · simp [actOf, moveAt, hq]

section views

variable (w : GraphAgentInstance) (adv : (graphAgentSystem w polyProgram).Adv)
  (pos : Fin polyProgram.agents → Fin w.n × polyProgram.Mem w.D) (i : Fin polyProgram.agents)

/-- In the section variables, the `look` of agent `i` in instance `w` under adversary `adv` and placement `pos` has `degree` equal to the degree in the underlying graph `w.G` of the node `(pos i).1` occupied by `i`. The statement is definitional (`rfl`). -/
theorem look_degree : ((graphAgentSystem w polyProgram).look adv pos i).degree =
    w.G.degree (pos i).1 := rfl

/-- In the section variables, the `look` of agent `i` in instance `w` under adversary `adv` and placement `pos` has `arrival` equal to the reverse-port map `w.G.rev (pos i).1` at the valid ports of the node `(pos i).1` occupied by `i` (and the identity at the other ports). The statement is definitional (`rfl`). -/
theorem look_arrival : ((graphAgentSystem w polyProgram).look adv pos i).arrival =
    fun p => if p.val < w.G.degree (pos i).1 then w.G.rev (pos i).1 p else p := rfl

/-- In the section variables, the `look` of agent `i` in instance `w` under adversary `adv` and placement `pos` has `own` equal to `(pos i).2`, the memory component of `i`'s placement. The statement is definitional (`rfl`). -/
theorem look_own : ((graphAgentSystem w polyProgram).look adv pos i).own = (pos i).2 := rfl

/-- In the section variables, moving agent `i` with action `.stay` in instance `w` under adversary `adv` and placement `pos` leaves the agent at `(pos i).1`, its current node. The statement is definitional (`rfl`). -/
theorem move_stay : (graphAgentSystem w polyProgram).move adv pos i .stay = (pos i).1 := rfl

/-- In the section variables, for any valid port `p : Fin w.D` of the current node `(pos i).1`, moving agent `i` with action `.leave p` in instance `w` under adversary `adv` and placement `pos` takes the agent to `w.G.nbr (pos i).1 p`, the neighbour of its current node reached through port `p`. -/
theorem move_leave (p : Fin w.D) (hp : p.val < w.G.degree (pos i).1) :
    (graphAgentSystem w polyProgram).move adv pos i (.leave p) = w.G.nbr (pos i).1 p :=
  if_pos hp

end views

/-- `rvView` reads the arrival map only at the ports below the degree, so masking the arrival
map at the other ports (as the engine does) does not change it. -/
theorem rvView_mask (D deg : ℕ) (rev : Fin D → Fin D) :
    rvView D deg (fun p => if p.val < deg then rev p else p) = rvView D deg rev := by
  funext q
  unfold rvView
  by_cases hq : q < deg ∧ q < D
  · rw [dif_pos hq, dif_pos hq]
    exact congrArg Fin.val (if_pos hq.1)
  · rw [dif_neg hq, dif_neg hq]

/-- Computing `(polyProgram.toAlgorithm w).compute` from control state `s` on the `look` of agent `i` in instance `w` under adversary `adv` and placement `pos` yields `(zst, { (pos i).2 with reg := regOf (mstep ...).2 }, actOf ... (mstep ...).1)`: the control state stays `zst`, the memory of `i` is updated only in its register to the code of the new machine state, and the action is the action of the port requested by `mstep`. The `mstep` arguments are the degree of `(pos i).1`, the view arrival `rvView w.D (w.G.degree (pos i).1) (w.G.rev (pos i).1)`, and the decoded register `decReg (pos i).2.reg`. The statement is definitional (`rfl`). -/
theorem compute_look (w : GraphAgentInstance) (s : polyProgram.stateType)
    (adv : (graphAgentSystem w polyProgram).Adv)
    (pos : Fin polyProgram.agents → Fin w.n × polyProgram.Mem w.D) (i : Fin polyProgram.agents) :
    (polyProgram.toAlgorithm w).compute s ((graphAgentSystem w polyProgram).look adv pos i) =
      (zst, { (pos i).2 with reg := regOf (mstep (w.G.degree (pos i).1)
        (rvView w.D (w.G.degree (pos i).1) (w.G.rev (pos i).1)) (decReg (pos i).2.reg)).2 },
        actOf w.D (w.G.degree (pos i).1) (mstep (w.G.degree (pos i).1)
          (rvView w.D (w.G.degree (pos i).1) (w.G.rev (pos i).1)) (decReg (pos i).2.reg)).1) := by
  rw [← rvView_mask w.D (w.G.degree (pos i).1) (w.G.rev (pos i).1)]
  rfl

/-- **An activated agent applies `pF`.** -/
theorem step_active (w : GraphAgentInstance) (active : Set (Fin polyProgram.agents))
    (adv : (graphAgentSystem w polyProgram).Adv) (c : GraphAgentConf w polyProgram)
    (i : Fin polyProgram.agents) (hi : i ∈ active) :
    Common.step (graphAgentSystem w polyProgram) (polyProgram.toAlgorithm w) active adv c i =
      pF w (c i) := by
  unfold Common.step
  simp only [hi, ite_true]
  erw [compute_look w (c i).2 adv (fun j => (c j).1) i]
  simp only
  rw [rvView_eq]
  unfold pF
  generalize (mstep (w.G.degree (c i).1.1) (rvAt w.G (c i).1.1) (decReg (c i).1.2.reg)) = r
  obtain ⟨mv, st⟩ := r
  refine Prod.ext (Prod.ext ?_ rfl) rfl
  simp only
  cases mv with
  | none => exact move_stay w adv _ i
  | some q =>
    by_cases hq : q < w.G.degree (c i).1.1
    · have hq' : q < w.D := lt_of_lt_of_le hq (w.G.degree_le _)
      have : actOf w.D (w.G.degree (c i).1.1) (some q) = .leave ⟨q, hq'⟩ := by
        simp [actOf, hq, hq']
      rw [this]
      erw [move_leave w adv (fun j => (c j).1) i _ hq]
      simp only [moveAt, hq, dite_true]
      rfl
    · have : actOf w.D (w.G.degree (c i).1.1) (some q) = .stay := by simp [actOf, hq]
      rw [this]
      erw [move_stay w adv (fun j => (c j).1) i]
      simp [moveAt, hq]

/-- `pF` follows `Fs` on the abstract configurations. -/
theorem absC_pF (w : GraphAgentInstance) (x : PCfg w) : absC (pF w x) = Fs w.G (absC x) := by
  unfold absC pF
  simp only [decReg_regOf]
  rfl

/-- For an instance `w`, a configuration `x : PCfg w` and iteration count `j : ℕ`, abstracting `x` with `absC` after `j` applications of the activation map `pF w` gives the same result as applying the abstract step `Fs w.G` `j` times to `absC x`. This follows by induction on `j` from `absC_pF`, with no hypothesis on `x` or `j`. -/
theorem absC_iter (w : GraphAgentInstance) (x : PCfg w) (j : ℕ) :
    absC ((pF w)^[j] x) = (Fs w.G)^[j] (absC x) := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, absC_pF]

/-- The register is the code of a state. -/
def RegOK {w : GraphAgentInstance} (x : PCfg w) : Prop := ∃ st : St, (x.1.2.reg : ℕ) = regOf st

theorem regOK_pF (w : GraphAgentInstance) (x : PCfg w) : RegOK (pF w x) := by
  refine ⟨(mstep (w.G.degree x.1.1) (rvAt w.G x.1.1) (decReg x.1.2.reg)).2, ?_⟩
  unfold pF
  rfl

theorem regOK_iter (w : GraphAgentInstance) (x : PCfg w) (hx : RegOK x) (j : ℕ) :
    RegOK ((pF w)^[j] x) := by
  cases j with
  | zero => exact hx
  | succ j => rw [Function.iterate_succ_apply']; exact regOK_pF w _

/-- With a coded register, the register is the code of the abstract state. -/
theorem reg_eq_of_regOK {w : GraphAgentInstance} (x : PCfg w) (hx : RegOK x) :
    (x.1.2.reg : ℕ) = regOf (absC x).2 := by
  obtain ⟨st, hst⟩ := hx
  unfold absC
  simp only
  rw [hst, decReg_regOf]

theorem mem_iter (w : GraphAgentInstance) (x : PCfg w) (j : ℕ) :
    ((pF w)^[j] x).1.2.mem = x.1.2.mem := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply, ih]; rfl

/-! ## Runs -/

section exec

variable {w : GraphAgentInstance}

theorem conf_succ
    (e : Common.RelaxedExecution (graphAgentSystem w polyProgram) (polyProgram.toAlgorithm w))
    (i : Fin polyProgram.agents) (t : ℕ) (hf : e.FollowsStep t i) :
    e.conf (t + 1) i = pF w (e.conf t i) ∨ e.conf (t + 1) i = e.conf t i := by
  by_cases hi : i ∈ e.sched t
  · left; exact hf.trans (step_active w _ _ _ i hi)
  · right; exact Common.RelaxedExecution.inactive_unchanged hf hi

theorem conf_iter
    (e : Common.RelaxedExecution (graphAgentSystem w polyProgram) (polyProgram.toAlgorithm w))
    (i : Fin polyProgram.agents) (t : ℕ) (hf : ∀ r < t, e.FollowsStep r i) :
    ∃ j, e.conf t i = (pF w)^[j] (e.conf 0 i) := by
  induction t with
  | zero => exact ⟨0, rfl⟩
  | succ t ih =>
    obtain ⟨j, hj⟩ := ih (fun r hr => hf r (by omega))
    rcases conf_succ e i t (hf t (by omega)) with h | h
    · exact ⟨j + 1, h.trans ((congrArg (pF w) hj).trans
        (Function.iterate_succ_apply' (pF w) j _).symm)⟩
    · exact ⟨j, h.trans hj⟩

theorem conf_reaches
    (e : Common.RelaxedExecution (graphAgentSystem w polyProgram) (polyProgram.toAlgorithm w))
    (i : Fin polyProgram.agents) (hfair : e.sched.Fair) (hf : ∀ t, e.FollowsStep t i) :
    ∀ j, ∃ t, e.conf t i = (pF w)^[j] (e.conf 0 i) := by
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
    have h1 : e.conf (t' + 1) i = pF w (e.conf t' i) :=
      (hf t').trans (step_active w _ _ _ i hspec.2)
    rw [h1, hconst t' hspec.1 le_rfl, ht]
    exact (Function.iterate_succ_apply' (pF w) j _).symm

theorem conf_after
    (e : Common.RelaxedExecution (graphAgentSystem w polyProgram) (polyProgram.toAlgorithm w))
    (i : Fin polyProgram.agents) (hf : ∀ t, e.FollowsStep t i) (T : ℕ) (x : PCfg w)
    (hT : e.conf T i = x) (hx : pF w x = x) : ∀ t, T ≤ t → e.conf t i = x := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact hT
  | succ t _ ih =>
    rcases conf_succ e i t (hf t) with h | h
    · rw [h, ih, hx]
    · rw [h, ih]

end exec

end MobilityMatters.Survey.Exploration.TreePolylog

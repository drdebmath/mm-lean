module

public import MobilityMatters.Survey.Dispersion.CrashGridSqrt.Grid

@[expose] public section

/-!
# Crash-tolerant dispersion on unoriented square grids: the rule

Helper file of hub task 6075 (row `obligation_Banerjee2024UnorientedGrids_crash_grid_0` of the
variant `crash_grid`; the row and all declared deviations are in `Rows/CrashGrid.lean`).  The
algorithm is **not** that of the source ([Banerjee2024UnorientedGrids] Alg. 3, pp. 13-14):
it is an own algorithm with the bounds of its Theorem 12 (p. 17), for at most one crash.

| source | Lean name | status |
|---|---|---|
| the memory of a robot (own) | `Dat`, `MS`, `Kd` | definition |
| the decision at the end of a long step (own) | `dec` | definition |
| the rule of one round (own) | `rule` | definition |
| synchronous rounds, at most one crash ([Banerjee2024UnorientedGrids] §2 p. 4, with `f = 1`) | `Run` | definition |

**The algorithm.**  Time is cut into long steps of `2050` rounds.  In a long step the least live
label at a node of degree four is the *marker* and stays; the other robots of the node explore all
walks of length four and so learn the degrees of the neighbours and, from the walks that close at
the marker, which ports are opposite.  At the end of the step every robot takes a decision from
the common view.  The decisions form these phases (`s` is the side, `B` the number of label bits):
1. `dA`: groups walk straight to the border; a robot alone at an inner node stays.
2. `dG`: the groups on the border gather at one corner: twice, for each label bit, the groups with
   bit `1` tour the border and join a group with bit `0`; then all walk to a corner.
3. `dD1`, `dW`: at most `4 (s - 1)` movers take different border nodes, and all is done; otherwise
   three sweepers per column take their places.
4. `dS`: the sweepers cross the grid and collect the robots of the inner nodes.
5. `dG`: second gathering.
6. `dD2`, `dW`, `dF`: the robots take the border nodes and fill the columns.
A crashed robot is recognised by its clock, which stands still.

Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.Dispersion.CrashGridSqrt

open Classical
open MobilityMatters.Graphs.AgentsRound

/-! ## The memory -/

/-- The kind of an agent: idle (`I`), mover (`Mv`), walking to or standing at a border place
(`Pl`), sweeper on the border (`S0`) or in a column (`Sw`), column filler on the border (`F0`) or
in a column (`Fi`), settled in a column (`Dn`). -/
inductive Kd where
  | I | Mv | Pl | S0 | Sw | F0 | Fi | Dn
  deriving DecidableEq

instance : Fintype Kd :=
  ⟨{.I, .Mv, .Pl, .S0, .Sw, .F0, .Fi, .Dn}, fun x => by cases x <;> decide⟩

/-- The state of an agent between two macro-steps: kind, group label, entry port, counter. -/
structure MS where
  kd : Kd
  g : ℕ
  e : Option P4
  c : ℕ

/-- What one probing walk records: the degree of its first node and, when it closes a square at
the marker, the port of the return. -/
structure Obs where
  d1 : Fin 5
  hit : Option P4
  deriving DecidableEq, Fintype

/-- The whole memory (without the label). -/
structure Dat where
  clk : ℕ
  st : MS
  ml : ℕ
  mkr : Bool
  stk : Fin 4 → Option P4
  tr : Fin 256 → Obs

/-- The initial memory. -/
def d0 : Dat := ⟨0, ⟨.I, 0, none, 0⟩, 0, false, fun _ => none, fun _ => ⟨0, none⟩⟩

/-- The port number `i` of the probing walk `j`. -/
def dig (j : Fin 256) (i : ℕ) : P4 := ⟨j.val / 4 ^ i % 4, Nat.mod_lt _ (by norm_num)⟩

/-- The number of the walk that starts through the port `p` and goes on through the ports `0`. -/
def wj (p : P4) : Fin 256 := ⟨p.val, by omega⟩

/-- The parameters of the program: the side of the grid and the number of label bits. -/
structure Par where
  s : ℕ
  B : ℕ

/-! ## The decisions at the end of a macro-step

`d` is the degree, `arr` the arrival ports, `lab` the own label, `me` the own state, `C` the labels
and states of all live agents at the node (the agent included) and `J` the recorded walks. -/

/-- The opposite port of `e` by the recorded squares. -/
noncomputable def oppI (J : Fin 256 → Obs) (e : P4) : P4 :=
  if h : ∃ q : P4, q ≠ e ∧ ∀ j, dig j 0 = e → (J j).hit ≠ some q then h.choose else 0

/-- `p` is the next border port. -/
def NextI (d : ℕ) (J : Fin 256 → Obs) (e : Option P4) (p : P4) : Prop :=
  p.val < d ∧ e ≠ some p ∧ (J (wj p)).d1.val ≤ 3 ∧
    ∀ q : P4, q < p → ¬ (q.val < d ∧ e ≠ some q ∧ (J (wj q)).d1.val ≤ 3)

/-- Leave through `p`, with the state `m`. -/
def goP (arr : P4 → P4) (m : MS) (p : P4) : MS × Option P4 := ({ m with e := some (arr p) }, some p)

/-- One border step, with the state `m`. -/
noncomputable def ringP (d : ℕ) (arr : P4 → P4) (J : Fin 256 → Obs) (m : MS) : MS × Option P4 :=
  if h : ∃ p, NextI d J m.e p then goP arr m h.choose else (m, none)

/-- The step from the border into a column. -/
noncomputable def inwP (d : ℕ) (arr : P4 → P4) (J : Fin 256 → Obs) (m : MS) : MS × Option P4 :=
  if h : ∃ p : P4, p.val < d ∧ (J (wj p)).d1.val = 4 then goP arr m h.choose else (m, none)

/-- The straight step. -/
noncomputable def strP (arr : P4 → P4) (J : Fin 256 → Obs) (m : MS) : MS × Option P4 :=
  match m.e with
  | some e => goP arr m (oppI J e)
  | none => (m, none)

/-- The least label in a set. -/
noncomputable def mn (C : Finset (ℕ × MS)) : ℕ := sInf {l | ∃ m, (l, m) ∈ C}

/-- `x` is alone in its group. -/
def Lone (C : Finset (ℕ × MS)) (x : ℕ × MS) : Prop :=
  ∀ y ∈ C, y.2.kd = .Mv → y.2.g = x.2.g → y = x

/-- `x` waits for company: it is idle or alone in its group. -/
def InZ (C : Finset (ℕ × MS)) (x : ℕ × MS) : Prop :=
  x.2.kd = .I ∨ (x.2.kd = .Mv ∧ Lone C x)

/-- The agents of `C` that wait for company. -/
noncomputable def Zs (C : Finset (ℕ × MS)) : Finset (ℕ × MS) := C.filter (InZ C)

/-- **Phase 1**: groups walk straight to the border. -/
noncomputable def dA (d : ℕ) (arr : P4 → P4) (lab : ℕ) (me : MS) (C : Finset (ℕ × MS))
    (J : Fin 256 → Obs) : MS × Option P4 :=
  if d = 4 then
    if InZ C (lab, me) then
      if ∃ x ∈ Zs C, x ≠ (lab, me) then goP arr ⟨.Mv, mn (Zs C), none, 0⟩ 0
      else (⟨.I, 0, none, 0⟩, none)
    else if me.kd = .Mv then strP arr J me else (me, none)
  else if (d = 2 ∨ d = 3) ∧ me.kd = .I then (⟨.Mv, lab, none, 0⟩, none)
  else (me, none)

/-- The kinds that take part in a gathering. -/
def Gk (k : Kd) : Prop := k = .Mv ∨ k = .S0 ∨ k = .Sw

/-- The gathering tour of the step `u`, label bit `b`. -/
noncomputable def dT (b : ℕ) (d : ℕ) (arr : P4 → P4) (me : MS) (C : Finset (ℕ × MS))
    (J : Fin 256 → Obs) : MS × Option P4 :=
  if me.kd = .Mv ∧ me.g.testBit b = true then
    if h : ∃ x ∈ C, x.2.kd = .Mv ∧ x.2.g.testBit b = false then (h.choose.2, none)
    else ringP d arr J me
  else (me, none)

/-- **Gathering** at one corner, step `u`. -/
noncomputable def dG (pr : Par) (u : ℕ) (d : ℕ) (arr : P4 → P4) (me : MS)
    (C : Finset (ℕ × MS)) (J : Fin 256 → Obs) : MS × Option P4 :=
  if u = 0 then
    if Gk me.kd then (⟨.Mv, mn (C.filter fun x => Gk x.2.kd), none, 0⟩, none) else (me, none)
  else if u ≤ 2 * (pr.B * Nb pr.s) then dT ((u - 1) / Nb pr.s % pr.B) d arr me C J
  else if me.kd = .Mv ∧ d ≠ 2 then ringP d arr J me else (me, none)

/-- The rank of the label `lab` among the movers. -/
noncomputable def rk (C : Finset (ℕ × MS)) (lab : ℕ) : ℕ :=
  (C.filter fun x => x.2.kd = .Mv ∧ x.1 < lab).card

/-- **First decision**: border places, or three sweepers per column. -/
noncomputable def dD1 (pr : Par) (lab : ℕ) (me : MS) (C : Finset (ℕ × MS)) : MS × Option P4 :=
  if me.kd = .Mv then
    if (C.filter fun x => x.2.kd = .Mv).card ≤ Nb pr.s then (⟨.Pl, 0, none, rk C lab⟩, none)
    else if rk C lab < 3 * (pr.s - 2) then (⟨.S0, 0, none, 1 + rk C lab / 3⟩, none)
    else (⟨.Mv, 0, none, 0⟩, none)
  else (me, none)

/-- **Second decision**: border places and columns. -/
noncomputable def dD2 (pr : Par) (lab : ℕ) (me : MS) (C : Finset (ℕ × MS)) : MS × Option P4 :=
  if me.kd = .Mv then
    if rk C lab < Nb pr.s then (⟨.Pl, 0, none, rk C lab⟩, none)
    else (⟨.F0, 0, none, 1 + (rk C lab - Nb pr.s) / (pr.s - 2)⟩, none)
  else (me, none)

/-- **Walk** along the border to the place given by the counter. -/
noncomputable def dW (d : ℕ) (arr : P4 → P4) (me : MS) (J : Fin 256 → Obs) : MS × Option P4 :=
  if (me.kd = .Pl ∨ me.kd = .S0 ∨ me.kd = .F0) ∧ 0 < me.c then
    ringP d arr J { me with c := me.c - 1 }
  else (me, none)

/-- **Sweep** of the columns: every agent met joins. -/
noncomputable def dS (d : ℕ) (arr : P4 → P4) (me : MS) (C : Finset (ℕ × MS))
    (J : Fin 256 → Obs) : MS × Option P4 :=
  if d = 4 then
    if h : ∃ x ∈ C, x.2.kd = .Sw then strP arr J ⟨.Sw, 0, h.choose.2.e, 0⟩ else (me, none)
  else if me.kd = .S0 then inwP d arr J ⟨.Sw, 0, me.e, 0⟩ else (me, none)

/-- **Fill** of the columns: the least label settles, the others go on. -/
noncomputable def dF (d : ℕ) (arr : P4 → P4) (lab : ℕ) (me : MS) (C : Finset (ℕ × MS))
    (J : Fin 256 → Obs) : MS × Option P4 :=
  if d = 4 then
    if me.kd = .Fi then
      if lab = mn (C.filter fun x => x.2.kd = .Fi) then (⟨.Dn, 0, none, 0⟩, none)
      else strP arr J me
    else (me, none)
  else if me.kd = .F0 then inwP d arr J ⟨.Fi, 0, me.e, 0⟩ else (me, none)

/-- Length of a gathering. -/
def Par.gl (pr : Par) : ℕ := 1 + 2 * (pr.B * Nb pr.s) + pr.s
/-- Start of the first gathering. -/
def Par.o0 (pr : Par) : ℕ := 2 * pr.s + 4
/-- First decision. -/
def Par.o1 (pr : Par) : ℕ := pr.o0 + pr.gl
/-- Start of the sweep. -/
def Par.o3 (pr : Par) : ℕ := pr.o1 + 1 + Nb pr.s
/-- Start of the second gathering. -/
def Par.o4 (pr : Par) : ℕ := pr.o3 + pr.s
/-- Second decision. -/
def Par.o5 (pr : Par) : ℕ := pr.o4 + pr.gl
/-- Start of the fill. -/
def Par.o7 (pr : Par) : ℕ := pr.o5 + 1 + Nb pr.s
/-- The end. -/
def Par.o8 (pr : Par) : ℕ := pr.o7 + pr.s

/-- **The decision** at the end of the macro-step `τ`. -/
noncomputable def dec (pr : Par) (τ d : ℕ) (arr : P4 → P4) (lab : ℕ) (me : MS)
    (C : Finset (ℕ × MS)) (J : Fin 256 → Obs) : MS × Option P4 :=
  if τ < pr.o0 then dA d arr lab me C J
  else if τ < pr.o1 then dG pr (τ - pr.o0) d arr me C J
  else if τ < pr.o1 + 1 then dD1 pr lab me C
  else if τ < pr.o3 then dW d arr me J
  else if τ < pr.o4 then dS d arr me C J
  else if τ < pr.o5 then dG pr (τ - pr.o4) d arr me C J
  else if τ < pr.o5 + 1 then dD2 pr lab me C
  else if τ < pr.o7 then dW d arr me J
  else dF d arr lab me C J

/-! ## The round rule -/

/-- The length of a macro-step: one round to choose the marker, `256` walks of `8` rounds, one
round to decide and move. -/
abbrev KK : ℕ := 2050

/-- The end of the program. -/
def Par.tend (pr : Par) : ℕ := KK * pr.o8

/-- Forward step `i` of the walk `j`. -/
noncomputable def fwd (deg : ℕ) (arr : P4 → P4) (j : Fin 256) (i : Fin 4) (me : Dat) :
    Dat × Option P4 :=
  if (dig j i).val < deg then
    ({ me with stk := Function.update me.stk i (some (arr (dig j i))) }, some (dig j i))
  else ({ me with stk := Function.update me.stk i none }, none)

/-- What the walk `j` reports when it has made its four steps; `b`: the marker is here. -/
noncomputable def hitS (stk : Fin 4 → Option P4) (j : Fin 256) (b : Prop) : Option P4 :=
  if stk 0 ≠ none ∧ stk 1 ≠ none ∧ stk 2 ≠ none ∧ stk 0 ≠ some (dig j 1) ∧
      stk 1 ≠ some (dig j 2) ∧ stk 2 ≠ some (dig j 3) ∧ b then stk 3 else none

/-- The round `i` of the walk `j`. -/
noncomputable def wstep (deg : ℕ) (arr : P4 → P4) (me : Dat) (O : Multiset (ℕ × Dat))
    (j : Fin 256) : ℕ → Dat × Option P4
  | 0 => fwd deg arr j 0 me
  | 1 => fwd deg arr j 1
      { me with tr := Function.update me.tr j ⟨Fin.ofNat 5 deg, (me.tr j).hit⟩ }
  | 2 => fwd deg arr j 2 me
  | 3 => fwd deg arr j 3 me
  | 4 => ({ me with tr := Function.update me.tr j ⟨(me.tr j).d1,
      hitS me.stk j (∃ m ∈ O, m.1 = me.ml)⟩ }, me.stk 3)
  | 5 => (me, me.stk 2)
  | 6 => (me, me.stk 1)
  | _ => (me, me.stk 0)

/-- The live agents in the view: their clock is the own clock. -/
noncomputable def cur (me : Dat) (O : Multiset (ℕ × Dat)) : Multiset (ℕ × Dat) :=
  O.filter fun m => m.2.clk = me.clk

/-- The labels and states of the live agents at the node. -/
noncomputable def Cs (lab : ℕ) (me : Dat) (O : Multiset (ℕ × Dat)) : Finset (ℕ × MS) :=
  insert (lab, me.st) ((cur me O).map fun m => (m.1, m.2.st)).toFinset

/-- The first round of a macro-step: at a node of degree four the least live label is the marker. -/
noncomputable def r0 (deg lab : ℕ) (me : Dat) (O : Multiset (ℕ × Dat)) : Dat :=
  { me with
    ml := mn (Cs lab me O)
    mkr := decide (deg = 4 ∧ mn (Cs lab me O) = lab) }

/-- The records the agent decides with: its own, or those of a live agent that walked. -/
noncomputable def Js (me : Dat) (O : Multiset (ℕ × Dat)) : Fin 256 → Obs :=
  if me.mkr = false then me.tr
  else if h : ∃ m ∈ cur me O, m.2.mkr = false then h.choose.2.tr else fun _ => ⟨0, none⟩

/-- **The rule.** -/
noncomputable def core (pr : Par) (deg : ℕ) (arr : P4 → P4) (lab : ℕ) (me : Dat)
    (O : Multiset (ℕ × Dat)) (ρ : ℕ) : Dat × Option P4 :=
  if ρ = 0 then (r0 deg lab me O, none)
  else if ρ = 2049 then
    ({ me with st := (dec pr (me.clk / KK) deg arr lab me.st (Cs lab me O) (Js me O)).1 },
      (dec pr (me.clk / KK) deg arr lab me.st (Cs lab me O) (Js me O)).2)
  else if me.mkr then (me, none)
  else wstep deg arr me O (Fin.ofNat 256 ((ρ - 1) / 8)) ((ρ - 1) % 8)

/-- **The rule with its clock.** -/
noncomputable def rule (pr : Par) (deg : ℕ) (arr : P4 → P4) (lab : ℕ) (me : Dat)
    (O : Multiset (ℕ × Dat)) : Dat × Option P4 :=
  if pr.tend ≤ me.clk then (me, none)
  else ({ (core pr deg arr lab me O (me.clk % KK)).1 with clk := me.clk + 1 },
    (core pr deg arr lab me O (me.clk % KK)).2)

/-! ## The abstract run -/

/-- The node reached from `v` by an action. -/
def mv {s : ℕ} (P : GP s) (v : V s) : Option P4 → V s
  | none => v
  | some p => P.nb v p

/-- **A synchronous run of the rule with at most one crash.**  `al t i`: the agent `i` has made
all its steps before the round `t`; a crashed agent stays, visible, with its memory. -/
structure Run (pr : Par) (k : ℕ) where
  P : GP pr.s
  lab : Fin k → ℕ
  hlab : Function.Injective lab
  pos : ℕ → Fin k → V pr.s
  lt : ℕ → Fin k → Dat
  O : ℕ → Fin k → Multiset (ℕ × Dat)
  hO : ∀ t i m, m ∈ O t i ↔ ∃ a, a ≠ i ∧ pos t a = pos t i ∧ (lab a, lt t a) = m
  al : ℕ → Fin k → Prop
  al0 : ∀ i, al 0 i
  al_anti : ∀ t i, al (t + 1) i → al t i
  one : ∀ t t' i j, ¬ al t i → ¬ al t' j → i = j
  init : ∀ i, lt 0 i = d0
  step : ∀ t i, al (t + 1) i →
    pos (t + 1) i = mv P (pos t i)
      (rule pr (P.dg (pos t i)) (P.rv (pos t i)) (lab i) (lt t i) (O t i)).2 ∧
    lt (t + 1) i = (rule pr (P.dg (pos t i)) (P.rv (pos t i)) (lab i) (lt t i) (O t i)).1
  froz : ∀ t i, ¬ al (t + 1) i → pos (t + 1) i = pos t i ∧ lt (t + 1) i = lt t i

end MobilityMatters.Survey.Dispersion.CrashGridSqrt

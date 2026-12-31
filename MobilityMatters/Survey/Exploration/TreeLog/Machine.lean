module

public import MobilityMatters.Survey.Exploration.TreeLog.Verify

@[expose] public section

/-!
# The physical machine

The state: a mode (`0` start, `1` running the flat code of `VERIFY(q)`, `2` walking a query, `3`
halted), the level `q`, the program counter, the store, and the **query frame** (phase, counter,
port, the query `(k, b, m)`, the answer, a sweep flag).  A query walks `k` steps of the tour
from the start (the port entered by is kept: the next port is the one after it), turns back
if `b = 1`, walks `m` more steps, reads the observation, and walks the same way back (the walk
is reversible: `prevD (next d) = d`).  At the end of the code, if `bad = 0` the agent sweeps
the tour for `q` steps, comes back, and halts; otherwise it goes on with `q + 1`.
-/

namespace MobilityMatters.Survey.Exploration.TreeLog

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Exploration.ChooseNextTree
open MobilityMatters.Survey.Exploration.TreePolylog
open Function

/-! ## Going back along the walk -/

/-- Predecessor of the successor, modulo `e`: for `r < e` (so in particular `e > 0`),
`((r + 1) % e + e - 1) % e = r`. The first `% e` takes `r + 1` modulo `e` and the
second expression, `+ e - 1` followed by `% e`, steps one port back modulo `e`,
undoing the successor step. -/
theorem mod_succ_pred (r e : ℕ) (h : r < e) : ((r + 1) % e + e - 1) % e = r := by
  by_cases hr : r + 1 < e
  · rw [Nat.mod_eq_of_lt hr, show r + 1 + e - 1 = r + e by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt h]
  · rw [show r + 1 = e by omega, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]; omega

/-- Successor of the predecessor, modulo `e`: for `p < e` (so in particular `e > 0`),
`((p + e - 1) % e + 1) % e = p`. The first expression, `p + e - 1` followed by `% e`,
steps one port back modulo `e`, and the final `+ 1` followed by `% e` steps one port
forward again, undoing it. -/
theorem mod_pred_succ (p e : ℕ) (h : p < e) : ((p + e - 1) % e + 1) % e = p := by
  by_cases hp : p = 0
  · subst hp
    have h1 : (e - 1) % e = e - 1 := Nat.mod_eq_of_lt (by omega)
    rw [zero_add, h1, Nat.sub_add_cancel (by omega), Nat.mod_self]
  · have h1 : (p - 1) % e = p - 1 := Nat.mod_eq_of_lt (by omega)
    rw [show p + e - 1 = p - 1 + e by omega, Nat.add_mod_right, h1,
      Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt h]

section darts

variable {V : Type*} {D : ℕ} {G : PortGraph V D}

/-- The previous dart of the walk. -/
def prevD (d : Dart G) : Dart G := revD (adjD d)

/-- The predecessor dart of the `next` dart is the reverse dart. `next G d` is the
dart at the neighbour `G.nbr d.1.1 d.1.2` entered by the reverse port `G.rev d.1.1 d.1.2`,
leaving by the port after it; `adjD` stays at that node and steps one port back, landing
on the reverse port itself, so `adjD (next G d) = revD d`. No hypothesis on `d` beyond
its validity as a dart is needed. -/
theorem adjD_next (d : Dart G) : adjD (next G d) = revD d := by
  apply Subtype.ext
  show (G.nbr d.1.1 d.1.2, _) = (G.nbr d.1.1 d.1.2, G.rev d.1.1 d.1.2)
  refine Prod.ext rfl (Fin.ext ?_)
  show (((G.rev d.1.1 d.1.2).val + 1) % G.degree (G.nbr d.1.1 d.1.2) +
      G.degree (G.nbr d.1.1 d.1.2) - 1) % G.degree (G.nbr d.1.1 d.1.2) = (G.rev d.1.1 d.1.2).val
  exact mod_succ_pred _ _ (G.rev_valid d.1.1 d.1.2 d.2)

/-- `prevD` undoes one `next` step: `prevD (next G d) = d` for every dart `d`. Since
`prevD` is `revD` after `adjD` (see its definition), this follows from `adjD_next` and
`revD_revD`. This is the reversibility of the walk used by the backward phases. -/
theorem prevD_next (d : Dart G) : prevD (next G d) = d := by
  unfold prevD; rw [adjD_next, revD_revD]

/-- Iterated reversibility: `j` steps of `prevD` undo `j` steps of `next G`, so
`prevD^[j] ((next G)^[j] d) = d` for every dart `d` and every `j`. It is proved by
induction on `j`, peeling one `next` step off the inside and one `prevD` step off the
outside at each step, using `prevD_next` for the peeled pair. -/
theorem prevD_iter (d : Dart G) (j : ℕ) : prevD^[j] ((next G)^[j] d) = d := by
  induction j generalizing d with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ_apply, iterate_succ_apply', prevD_next, ih]

/-- The dart of the same node by the port after. -/
def unadjD (d : Dart G) : Dart G :=
  ⟨(d.1.1, ⟨(d.1.2.val + 1) % G.degree d.1.1,
     lt_of_lt_of_le (Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) d.2)) (G.degree_le _)⟩),
   Nat.mod_lt _ (lt_of_le_of_lt (Nat.zero_le _) d.2)⟩

/-- `unadjD` undoes `adjD`: `unadjD (adjD d) = d` for every dart `d`. Both keep the
node `d.1.1` and only move the port, `adjD` one step back modulo `G.degree d.1.1` and
`unadjD` one step forward, so the two steps cancel by `mod_pred_succ` applied to
`d.2`. -/
theorem unadjD_adjD (d : Dart G) : unadjD (adjD d) = d := by
  apply Subtype.ext
  refine Prod.ext rfl (Fin.ext ?_)
  show ((d.1.2.val + G.degree d.1.1 - 1) % G.degree d.1.1 + 1) % G.degree d.1.1 = d.1.2.val
  exact mod_pred_succ _ _ d.2

end darts

/-! ## The state and the step -/

/-- The query frame. -/
structure QF where
  ph : ℕ := 0
  c : ℕ := 0
  r : ℕ := 0
  k : ℕ := 0
  b : ℕ := 0
  m : ℕ := 0
  ad : ℕ := 0
  ap : ℕ := 0
  sw : ℕ := 0
  deriving DecidableEq

/-- The idle frame. -/
def f0 : QF := {}

/-- The state of the machine. -/
structure LSt where
  mode : ℕ
  q : ℕ
  pc : ℕ
  st : Store
  f : QF

/-- The flat code of `VERIFY`. -/
def vcode : List Ins := compile verifyC 0

/-- Its length. -/
def Lc : ℕ := len verifyC

/-- The initial state. -/
def lst0 : LSt := ⟨0, 0, 0, fun _ => 0, f0⟩

/-- The answer of a non-query instruction does not matter. -/
def noAns : Ans := fun _ _ _ => (0, 0)

/-- The steps of the query frame (`dg = max deg 1`: the agent never divides by `0`). -/
def qstep (deg : ℕ) (rv : ℕ → ℕ) (s : LSt) : Option ℕ × LSt :=
  let f := s.f
  let dg := max deg 1
  if f.ph ≤ 1 then
    -- forward: the port kept is the one entered by
    if f.c = 0 then
      if f.ph = 0 then
        let r' := if f.b = 1 then (f.r + dg - 1) % dg else f.r
        (none, { s with f := { f with ph := 1, c := f.m, r := r' } })
      else
        let p := (f.r + 1) % dg
        (none, { s with f := { f with ph := 2, c := f.m, ad := deg, ap := p, r := p } })
    else
      let p := (f.r + 1) % dg
      (some p, { s with f := { f with c := f.c - 1, r := rv p } })
  else
    -- backward: the port kept is the current one
    if f.c = 0 then
      if f.ph = 2 then
        let r' := if f.b = 1 then (f.r + 1) % dg else f.r
        (none, { s with f := { f with ph := 3, c := f.k, r := r' } })
      else if f.sw = 1 then (none, { s with mode := 3, f := f0 })
      else
        match vcode[s.pc]? with
        | some (.qry xd xp _ _ _) =>
          let st' := update (update s.st xd f.ad) xp f.ap
          (none, { s with mode := 1, pc := s.pc + 1, st := st', f := f0 })
        | _ => (none, { s with mode := 1, f := f0 })
    else
      let a := (f.r + dg - 1) % dg
      (some a, { s with f := { f with c := f.c - 1, r := rv a } })

/-- The step of a running machine. -/
def rstep (deg : ℕ) (s : LSt) : Option ℕ × LSt :=
  if s.pc < Lc then
    match vcode[s.pc]? with
    | some (.qry _ _ ke be me) =>
      let K := min (ke s.q s.st) (capq s.q)
      let B := min (be s.q s.st) 1
      let M := min (me s.q s.st) (capq s.q)
      (none, { s with mode := 2, f := { ph := 0, c := K, r := deg - 1, k := K, b := B, m := M } })
    | _ =>
      let c := fstep vcode noAns s.q (s.pc, s.st)
      (none, { s with pc := c.1, st := c.2 })
  else if s.st vBad = 0 then
    (none, { s with mode := 2, f := { ph := 0, c := s.q, r := deg - 1, k := s.q, sw := 1 } })
  else (none, { s with q := s.q + 1, pc := 0 })

/-- **One transition of the machine.** -/
def lstep (deg : ℕ) (rv : ℕ → ℕ) (s : LSt) : Option ℕ × LSt :=
  if s.mode = 0 then
    if deg = 0 then (none, { s with mode := 3 })
    else (none, { s with mode := 1, q := s.q + 1, pc := 0 })
  else if s.mode = 1 then rstep deg s
  else if s.mode = 2 then qstep deg rv s
  else (none, s)

section graph

variable {V : Type*} {D : ℕ} (G : PortGraph V D)

/-- **The configuration map.** -/
def Fl (c : V × LSt) : V × LSt :=
  (moveAt G c.1 (lstep (G.degree c.1) (rvAt G c.1) c.2).1, (lstep (G.degree c.1) (rvAt G c.1) c.2).2)

end graph

/-! ## Walking -/

section walk

variable {V : Type*} {D : ℕ} {G : PortGraph V D}

/-- The agent at `x` keeps the port `r` it entered by: its dart is `d`. -/
def RepE (x : V) (r : ℕ) (d : Dart G) : Prop :=
  d.1.1 = x ∧ d.1.2.val = (r + 1) % G.degree x ∧ r < G.degree x

/-- The agent at `x` keeps the port `r` of its dart `d`. -/
def RepP (x : V) (r : ℕ) (d : Dart G) : Prop := d.1.1 = x ∧ d.1.2.val = r

/-- `moveAt` through a valid port goes to the neighbour: if `hp : p.val < G.degree v`,
then `moveAt G v (some p.val) = G.nbr v p`. The hypothesis is exactly the validity
condition in the definition of `moveAt`, which moves to `G.nbr v ⟨p.val, _⟩` when the
port number is below the degree and stays at `v` otherwise. -/
theorem moveAt_val (v : V) (p : Fin D) (hp : p.val < G.degree v) :
    moveAt G v (some p.val) = G.nbr v p := by
  show (if h : p.val < G.degree v then G.nbr v ⟨p.val, lt_of_lt_of_le h (G.degree_le v)⟩ else v) = _
  rw [dif_pos hp]

/-- The arrival port of a valid port, as a number: if `hp : p.val < G.degree v`, then
`rvAt G v p.val = (G.rev v p).val`. The hypothesis is exactly the validity condition in
the definition of `rvAt`, which returns the value of `G.rev v p` when `p.val` is below
the degree and `0` otherwise. -/
theorem rvAt_val (v : V) (p : Fin D) (hp : p.val < G.degree v) :
    rvAt G v p.val = (G.rev v p).val := by
  unfold rvAt; rw [dif_pos hp]

/-- Unfolding the configuration map `Fl`: one step from `(x, s)` applies
`lstep (G.degree x) (rvAt G x) s`, moves from `x` through its optional output port by
`moveAt G x`, and takes the second component of that step as the new state. The equality
is definitional (`rfl`); `G` is the port graph of the surrounding `section walk`. -/
theorem Fl_def (x : V) (s : LSt) :
    Fl G (x, s) = (moveAt G x (lstep (G.degree x) (rvAt G x) s).1,
      (lstep (G.degree x) (rvAt G x) s).2) := rfl

/-- A forward step. -/
theorem fwd_step (x : V) (s : LSt) (d : Dart G) (j : ℕ) (hm : s.mode = 2) (hph : s.f.ph ≤ 1)
    (hc : s.f.c = j + 1) (hR : RepE x s.f.r d) :
    ∃ x' r', Fl G (x, s) = (x', { s with f := { s.f with c := j, r := r' } }) ∧
      RepE x' r' (next G d) := by
  obtain ⟨rfl, hp, -⟩ := hR
  refine ⟨G.nbr d.1.1 d.1.2, (G.rev d.1.1 d.1.2).val, ?_, rfl, rfl, G.rev_valid _ _ d.2⟩
  have hdg : max (G.degree d.1.1) 1 = G.degree d.1.1 := max_eq_left (by have := d.2; omega)
  rw [Fl_def]
  have hl : lstep (G.degree d.1.1) (rvAt G d.1.1) s = (some ((s.f.r + 1) % G.degree d.1.1),
      { s with f := { s.f with c := s.f.c - 1, r := rvAt G d.1.1 ((s.f.r + 1) % G.degree d.1.1) } }) := by
    unfold lstep qstep
    simp only [hm, hph, hc, hdg, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ite_true,
      ite_false, show j + 1 ≠ 0 by omega]
  rw [hl, ← hp, moveAt_val _ _ d.2, rvAt_val _ _ d.2, hc, Nat.add_sub_cancel]

/-- **Forward walking.** -/
theorem fwd_walk : ∀ (j : ℕ) (x : V) (s : LSt) (d : Dart G), s.mode = 2 → s.f.ph ≤ 1 →
    s.f.c = j → RepE x s.f.r d →
    ∃ x' r', (Fl G)^[j] (x, s) = (x', { s with f := { s.f with c := 0, r := r' } }) ∧
      RepE x' r' ((next G)^[j] d) ∧
      ∀ i ≤ j, ∃ t, ((Fl G)^[t] (x, s)).1 = ((next G)^[i] d).1.1 := by
  intro j
  induction j with
  | zero =>
    intro x s d _ _ hc hR
    refine ⟨x, s.f.r, ?_, hR, fun i hi => ⟨0, ?_⟩⟩
    · show (x, s) = _
      rw [← hc]
    · rw [show i = 0 by omega]; exact hR.1.symm
  | succ j ih =>
    intro x s d hm hph hc hR
    obtain ⟨x1, r1, h1, hR1⟩ := fwd_step x s d j hm hph hc hR
    obtain ⟨x', r', h2, hR2, hv⟩ := ih x1 { s with f := { s.f with c := j, r := r1 } } (next G d)
      hm hph rfl hR1
    refine ⟨x', r', ?_, ?_, fun i hi => ?_⟩
    · rw [iterate_succ_apply, h1, h2]
    · rw [iterate_succ_apply]; exact hR2
    · rcases i with _ | i
      · exact ⟨0, hR.1.symm⟩
      · obtain ⟨t, ht⟩ := hv i (by omega)
        refine ⟨t + 1, ?_⟩
        rw [iterate_succ_apply, h1, ht, iterate_succ_apply]

/-- A backward step. -/
theorem bwd_step (x : V) (s : LSt) (d : Dart G) (j : ℕ) (hm : s.mode = 2) (hph : ¬ s.f.ph ≤ 1)
    (hc : s.f.c = j + 1) (hR : RepP x s.f.r d) :
    ∃ x' r', Fl G (x, s) = (x', { s with f := { s.f with c := j, r := r' } }) ∧
      RepP x' r' (prevD d) := by
  obtain ⟨rfl, hp⟩ := hR
  have hdg : max (G.degree d.1.1) 1 = G.degree d.1.1 := max_eq_left (by have := d.2; omega)
  set a := (adjD d).1.2
  have ha : a.val < G.degree d.1.1 := (adjD d).2
  refine ⟨G.nbr d.1.1 a, (G.rev d.1.1 a).val, ?_, rfl, rfl⟩
  rw [Fl_def]
  set e := (s.f.r + G.degree d.1.1 - 1) % G.degree d.1.1
  have hl : lstep (G.degree d.1.1) (rvAt G d.1.1) s =
      (some e, { s with f := { s.f with c := s.f.c - 1, r := rvAt G d.1.1 e } }) := by
    unfold lstep qstep
    simp only [hm, hph, hc, hdg, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ite_true,
      ite_false, show j + 1 ≠ 0 by omega]
    rfl
  have hav : e = a.val := by
    show (s.f.r + G.degree d.1.1 - 1) % G.degree d.1.1 = a.val
    rw [← hp]; rfl
  rw [hl, hav, moveAt_val _ _ ha, rvAt_val _ _ ha, hc, Nat.add_sub_cancel]

/-- **Backward walking.** -/
theorem bwd_walk : ∀ (j : ℕ) (x : V) (s : LSt) (d : Dart G), s.mode = 2 → ¬ s.f.ph ≤ 1 →
    s.f.c = j → RepP x s.f.r d →
    ∃ x' r', (Fl G)^[j] (x, s) = (x', { s with f := { s.f with c := 0, r := r' } }) ∧
      RepP x' r' (prevD^[j] d) := by
  intro j
  induction j with
  | zero =>
    intro x s d _ _ hc hR
    exact ⟨x, s.f.r, by show (x, s) = _; rw [← hc], hR⟩
  | succ j ih =>
    intro x s d hm hph hc hR
    obtain ⟨x1, r1, h1, hR1⟩ := bwd_step x s d j hm hph hc hR
    obtain ⟨x', r', h2, hR2⟩ := ih x1 { s with f := { s.f with c := j, r := r1 } } (prevD d)
      hm hph rfl hR1
    refine ⟨x', r', ?_, ?_⟩
    · rw [iterate_succ_apply, h1, h2]
    · rw [iterate_succ_apply]; exact hR2

/-- Phase `0 → 1` of a query, at a node of positive degree: under `hm : s.mode = 2`,
`hph : s.f.ph = 0` and `hc : s.f.c = 0`, one `Fl` step stays at `x` and only updates the
query frame, setting `ph := 1` and `c := s.f.m` (the second leg's length) and, when
`s.f.b = 1`, stepping the kept port one back, `r := (s.f.r + G.degree x - 1) % G.degree x`
(the turn), otherwise leaving `r` unchanged. `hd : 0 < G.degree x` is what makes the
modulus nonzero in that update. -/
theorem t01 (x : V) (s : LSt) (hd : 0 < G.degree x) (hm : s.mode = 2) (hph : s.f.ph = 0) (hc : s.f.c = 0) :
    Fl G (x, s) = (x, { s with f := { s.f with ph := 1, c := s.f.m, r := if s.f.b = 1 then (s.f.r + G.degree x - 1) % G.degree x else s.f.r } }) := by
  rw [Fl_def]
  unfold lstep qstep
  simp only [hm, hph, hc, max_eq_left (show 1 ≤ G.degree x from hd), show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
    ite_true, ite_false, show (0 : ℕ) ≤ 1 by omega]
  rfl

/-- Phase `1 → 2` of a query, at a node of positive degree: under `hm : s.mode = 2`,
`hph : s.f.ph = 1` and `hc : s.f.c = 0`, one `Fl` step stays at `x` and only updates the
query frame, setting `ph := 2`, `c := s.f.m`, recording the observation
`ad := G.degree x` and `ap := (s.f.r + 1) % G.degree x`, and setting
`r := (s.f.r + 1) % G.degree x` (the port after the kept one, for the return leg).
`hd : 0 < G.degree x` is what makes the modulus nonzero in those updates. -/
theorem t12 (x : V) (s : LSt) (hd : 0 < G.degree x) (hm : s.mode = 2) (hph : s.f.ph = 1) (hc : s.f.c = 0) :
    Fl G (x, s) = (x, { s with f := { s.f with ph := 2, c := s.f.m, ad := G.degree x, ap := (s.f.r + 1) % G.degree x, r := (s.f.r + 1) % G.degree x } }) := by
  rw [Fl_def]
  unfold lstep qstep
  simp only [hm, hph, hc, max_eq_left (show 1 ≤ G.degree x from hd), show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
    ite_true, ite_false, show (1 : ℕ) ≤ 1 by omega, show (1 : ℕ) ≠ 0 by omega]
  rfl

/-- Phase `2 → 3` of a query, at a node of positive degree: under `hm : s.mode = 2`,
`hph : s.f.ph = 2` and `hc : s.f.c = 0`, one `Fl` step stays at `x` and only updates the
query frame, setting `ph := 3` and `c := s.f.k` (the first leg's length, for the way
back), and, when `s.f.b = 1`, stepping the kept port one forward,
`r := (s.f.r + 1) % G.degree x`, otherwise leaving `r` unchanged. `hd : 0 < G.degree x`
is what makes the modulus nonzero in that update. -/
theorem t23 (x : V) (s : LSt) (hd : 0 < G.degree x) (hm : s.mode = 2) (hph : s.f.ph = 2) (hc : s.f.c = 0) :
    Fl G (x, s) = (x, { s with f := { s.f with ph := 3, c := s.f.k, r := if s.f.b = 1 then (s.f.r + 1) % G.degree x else s.f.r } }) := by
  rw [Fl_def]
  unfold lstep qstep
  simp only [hm, hph, hc, max_eq_left (show 1 ≤ G.degree x from hd), show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
    ite_true, ite_false, show ¬ (2 : ℕ) ≤ 1 by omega]
  rfl

theorem t3_sweep (x : V) (s : LSt) (hm : s.mode = 2) (hph : s.f.ph = 3) (hc : s.f.c = 0)
    (hsw : s.f.sw = 1) : Fl G (x, s) = (x, { s with mode := 3, f := f0 }) := by
  rw [Fl_def]
  unfold lstep qstep
  simp only [hm, hph, hc, hsw, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ite_true,
    ite_false, show ¬ (3 : ℕ) ≤ 1 by omega, show (3 : ℕ) ≠ 2 by omega]
  rfl

theorem t3_ans (x : V) (s : LSt) (hm : s.mode = 2) (hph : s.f.ph = 3) (hc : s.f.c = 0)
    (hsw : s.f.sw = 0) (xd xp : Fin NV) (ke be me : ℕ → Store → ℕ)
    (hcode : vcode[s.pc]? = some (.qry xd xp ke be me)) :
    Fl G (x, s) = (x, { s with mode := 1, pc := s.pc + 1, st := update (update s.st xd s.f.ad) xp s.f.ap, f := f0 }) := by
  rw [Fl_def]
  unfold lstep qstep
  simp only [hm, hph, hc, hsw, hcode, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, ite_true,
    ite_false, show ¬ (3 : ℕ) ≤ 1 by omega, show (3 : ℕ) ≠ 2 by omega, show (0 : ℕ) ≠ 1 by omega]
  rfl

theorem repE_adj (x : V) (r : ℕ) (d : Dart G) (b : ℕ) (h : RepE x r d) :
    RepE x (if b = 1 then (r + G.degree x - 1) % G.degree x else r) (if b = 1 then adjD d else d) := by
  split_ifs
  · obtain ⟨rfl, hp, hr⟩ := h
    refine ⟨rfl, ?_, Nat.mod_lt _ (by omega)⟩
    show (d.1.2.val + G.degree d.1.1 - 1) % G.degree d.1.1 = _
    rw [hp, mod_succ_pred _ _ hr, mod_pred_succ _ _ hr]
  · exact h

theorem repP_unadj (x : V) (r : ℕ) (d : Dart G) (b : ℕ) (h : RepP x r d) :
    RepP x (if b = 1 then (r + 1) % G.degree x else r) (if b = 1 then unadjD d else d) := by
  split_ifs
  · obtain ⟨rfl, hp⟩ := h
    exact ⟨rfl, by show (d.1.2.val + 1) % G.degree d.1.1 = _; rw [hp]⟩
  · exact h

/-- **A query frame, from the start dart to its end at the start.** -/
theorem frame_run (s : V) (h0 : 0 < G.degree s) (S : LSt) (hm : S.mode = 2) (hph : S.f.ph = 0)
    (hc : S.f.c = S.f.k) (hr : S.f.r = G.degree s - 1) (hb : S.f.b ≤ 1) :
    ∃ j r5, (Fl G)^[j] (s, S) = (s, { S with f := { S.f with ph := 3, c := 0, r := r5, ad := (ansG G (dart0 s h0) S.f.k S.f.b S.f.m).1, ap := (ansG G (dart0 s h0) S.f.k S.f.b S.f.m).2 } }) ∧
      ∀ i ≤ S.f.k, ∃ t, ((Fl G)^[t] (s, S)).1 = nd G (dart0 s h0) i := by
  set δ := dart0 s h0
  have hR0 : RepE s S.f.r δ := ⟨rfl, by
    show 0 = _; rw [hr, Nat.sub_add_cancel h0, Nat.mod_self], by omega⟩
  -- F1
  obtain ⟨x1, r1, h1, hR1, hv⟩ := fwd_walk S.f.k s S δ hm (by omega) hc hR0
  -- turn
  set S1 : LSt := { S with f := { S.f with c := 0, r := r1 } }
  have h2 := t01 (G := G) x1 S1 (by have := hR1.2.2; omega) hm hph rfl
  have hR2 := repE_adj x1 r1 (wk G δ S.f.k) S.f.b hR1
  set d1 := if S.f.b = 1 then adjD (wk G δ S.f.k) else wk G δ S.f.k
  set S2 : LSt := { S1 with f := { S1.f with ph := 1, c := S1.f.m, r := if S1.f.b = 1 then (S1.f.r + G.degree x1 - 1) % G.degree x1 else S1.f.r } }
  -- F2
  obtain ⟨x2, r2, h3, hR3, -⟩ := fwd_walk S.f.m x1 S2 d1 hm (by show 1 ≤ 1; omega) rfl hR2
  set S3 : LSt := { S2 with f := { S2.f with c := 0, r := r2 } }
  have h4 := t12 (G := G) x2 S3 (by have := hR3.2.2; omega) hm rfl rfl
  obtain ⟨hx2, hp2, -⟩ := hR3
  have hobs : ansG G δ S.f.k S.f.b S.f.m = (G.degree x2, (r2 + 1) % G.degree x2) := by
    show obs ((next G)^[S.f.m] (if S.f.b = 0 then wk G δ S.f.k else adjD (wk G δ S.f.k))) = _
    have : (if S.f.b = 0 then wk G δ S.f.k else adjD (wk G δ S.f.k)) = d1 := by
      simp only [d1]; split_ifs <;> first | rfl | omega
    rw [this]
    unfold obs; rw [hx2, hp2]
  set S4 : LSt := { S3 with f := { S3.f with ph := 2, c := S3.f.m, ad := G.degree x2, ap := (S3.f.r + 1) % G.degree x2, r := (S3.f.r + 1) % G.degree x2 } }
  have hR4 : RepP x2 S4.f.r ((next G)^[S.f.m] d1) := ⟨hx2, hp2⟩
  -- B2
  obtain ⟨x3, r3, h5, hR5⟩ := bwd_walk S.f.m x2 S4 _ hm (by show ¬ 2 ≤ 1; omega) rfl hR4
  rw [prevD_iter] at hR5
  set S5 : LSt := { S4 with f := { S4.f with c := 0, r := r3 } }
  have h6 := t23 (G := G) x3 S5 (by rw [← hR5.1]; exact d1.2.trans_le' (Nat.zero_le _)) hm rfl rfl
  have hR6 := repP_unadj x3 r3 d1 S.f.b hR5
  have hd1 : (if S.f.b = 1 then unadjD d1 else d1) = wk G δ S.f.k := by
    simp only [d1]; split_ifs <;> first | rfl | exact unadjD_adjD _
  rw [hd1] at hR6
  set S6 : LSt := { S5 with f := { S5.f with ph := 3, c := S5.f.k, r := if S5.f.b = 1 then (S5.f.r + 1) % G.degree x3 else S5.f.r } }
  -- B1
  obtain ⟨x4, r4, h7, hR7⟩ := bwd_walk S.f.k x3 S6 _ hm (by show ¬ 3 ≤ 1; omega) rfl hR6
  have hx4 : x4 = s := by
    have := hR7.1; unfold wk at this; rw [prevD_iter] at this; exact this.symm
  refine ⟨S.f.k + 1 + S.f.m + 1 + S.f.m + 1 + S.f.k, r4, ?_, fun i hi => hv i hi⟩
  rw [show S.f.k + 1 + S.f.m + 1 + S.f.m + 1 + S.f.k = S.f.k + (1 + (S.f.m + (1 + (S.f.m + (1 + S.f.k)))))
    by omega]
  simp only [iterate_add_apply, iterate_one]
  rw [h1, h2, h3, h4, h5, h6, h7, hx4, hobs]

end walk

/-! ## Jump targets stay in the code -/

/-- The jump target of an instruction is at most `B`. -/
def tgtOK (B : ℕ) : Ins → Prop
  | .jz _ t => t ≤ B
  | .jmp t => t ≤ B
  | _ => True

theorem tgtOK_mono {B B' : ℕ} (h : B ≤ B') : ∀ ins, tgtOK B ins → tgtOK B' ins := by
  intro ins hi
  cases ins <;> simp only [tgtOK] at hi ⊢ <;> omega

theorem compile_targets : ∀ (c : Cmd) (b : ℕ), ∀ ins ∈ compile c b, tgtOK (b + len c) ins := by
  intro c
  induction c with
  | asgn => intro b ins h; simp [compile] at h; subst h; trivial
  | qry => intro b ins h; simp [compile] at h; subst h; trivial
  | seq c₁ c₂ ih₁ ih₂ =>
    intro b ins h
    simp only [compile, List.mem_append] at h
    rcases h with h | h
    · exact tgtOK_mono (by simp [len]) _ (ih₁ b ins h)
    · exact tgtOK_mono (by simp [len]; omega) _ (ih₂ _ ins h)
  | ite cd c₁ c₂ ih₁ ih₂ =>
    intro b ins h
    simp only [compile, List.mem_append, List.mem_singleton] at h
    rcases h with ((h | h) | h) | h
    · subst h; simp only [tgtOK, len]; omega
    · exact tgtOK_mono (by simp [len]; omega) _ (ih₁ _ ins h)
    · subst h; simp only [tgtOK, len]; omega
    · exact tgtOK_mono (by simp [len]; omega) _ (ih₂ _ ins h)
  | loop x body ih =>
    intro b ins h
    simp only [compile, List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil,
      or_false] at h
    rcases h with ((h | h) | h) | (h | h)
    · subst h; trivial
    · subst h; simp only [tgtOK, len]; omega
    · exact tgtOK_mono (by simp [len]; omega) _ (ih _ ins h)
    · subst h; trivial
    · subst h; simp only [tgtOK, len]; omega

theorem vcode_length : vcode.length = Lc := compile_length _ _

theorem fstep_pc_le (ans : Ans) (q pc : ℕ) (st : Store) (hpc : pc < Lc) :
    (fstep vcode ans q (pc, st)).1 ≤ Lc := by
  have hl : pc < vcode.length := by rw [vcode_length]; exact hpc
  have hmem : vcode[pc] ∈ vcode := List.getElem_mem hl
  have ht := compile_targets verifyC 0 _ hmem
  rw [Nat.zero_add] at ht
  change tgtOK Lc _ at ht
  unfold fstep
  simp only [List.getElem?_eq_getElem hl]
  generalize vcode[pc] = ins at ht
  cases ins with
  | asgn => simp only; omega
  | qry => simp only; omega
  | jz cd t => simp only [tgtOK] at ht ⊢; split_ifs <;> simp only <;> omega
  | jmp t => simp only [tgtOK] at ht ⊢; exact ht

/-! ## Running the code -/

/-- A running state. -/
def rs (q pc : ℕ) (st : Store) : LSt := ⟨1, q, pc, st, f0⟩

section run

variable {V : Type*} {D : ℕ} {G : PortGraph V D}

theorem Fl_rs (x : V) (q pc : ℕ) (st : Store) :
    Fl G (x, rs q pc st) = (moveAt G x (rstep (G.degree x) (rs q pc st)).1,
      (rstep (G.degree x) (rs q pc st)).2) := by
  rw [Fl_def]; unfold lstep; simp [rs]

/-- **One flat step is simulated.** -/
theorem sim_step (s : V) (h0 : 0 < G.degree s) (q pc : ℕ) (st : Store) :
    ∃ j, (Fl G)^[j] (s, rs q pc st) = (s, rs q (fstep vcode (ansG G (dart0 s h0)) q (pc, st)).1
      (fstep vcode (ansG G (dart0 s h0)) q (pc, st)).2) := by
  by_cases hpc : pc < Lc
  · have hl : pc < vcode.length := by rw [vcode_length]; exact hpc
    have hget : vcode[pc]? = some vcode[pc] := List.getElem?_eq_getElem hl
    generalize hins : vcode[pc] = ins at hget
    cases ins with
    | qry xd xp ke be me =>
      -- the query frame
      set K := min (ke q st) (capq q)
      set B := min (be q st) 1
      set M := min (me q st) (capq q)
      set S1 : LSt := { rs q pc st with mode := 2, f := { ph := 0, c := K, r := G.degree s - 1, k := K, b := B, m := M } }
      have h1 : Fl G (s, rs q pc st) = (s, S1) := by
        rw [Fl_rs]
        unfold rstep
        simp only [rs, hpc, ite_true, hget]
        rfl
      obtain ⟨j, r5, h2, -⟩ := frame_run s h0 S1 rfl rfl rfl rfl (by show B ≤ 1; omega)
      set S2 : LSt := { S1 with f := { S1.f with ph := 3, c := 0, r := r5, ad := (ansG G (dart0 s h0) S1.f.k S1.f.b S1.f.m).1, ap := (ansG G (dart0 s h0) S1.f.k S1.f.b S1.f.m).2 } }
      have h3 := t3_ans (G := G) s S2 rfl rfl rfl rfl xd xp ke be me hget
      refine ⟨(j + 1) + 1, ?_⟩
      rw [iterate_add_apply, iterate_one, h1, iterate_succ_apply', h2, h3]
      unfold fstep
      simp only [hget]
      rfl
    | asgn x e =>
      refine ⟨1, ?_⟩
      show Fl G (s, rs q pc st) = _
      rw [Fl_rs]
      unfold rstep
      simp only [rs, hpc, ite_true, hget]
      unfold fstep
      simp only [hget]
      rfl
    | jz cd t =>
      refine ⟨1, ?_⟩
      show Fl G (s, rs q pc st) = _
      rw [Fl_rs]
      unfold rstep
      simp only [rs, hpc, ite_true, hget]
      unfold fstep
      simp only [hget]
      split_ifs <;> rfl
    | jmp t =>
      refine ⟨1, ?_⟩
      show Fl G (s, rs q pc st) = _
      rw [Fl_rs]
      unfold rstep
      simp only [rs, hpc, ite_true, hget]
      unfold fstep
      simp only [hget]
      rfl
  · refine ⟨0, ?_⟩
    have hn : vcode[pc]? = none := by
      rw [List.getElem?_eq_none_iff, vcode_length]; omega
    show (s, rs q pc st) = _
    unfold fstep
    simp only [hn]

theorem sim_iter (s : V) (h0 : 0 < G.degree s) (q : ℕ) : ∀ (n pc : ℕ) (st : Store),
    ∃ j, (Fl G)^[j] (s, rs q pc st) =
      (s, rs q ((fstep vcode (ansG G (dart0 s h0)) q)^[n] (pc, st)).1
        ((fstep vcode (ansG G (dart0 s h0)) q)^[n] (pc, st)).2) := by
  intro n
  induction n with
  | zero => intro pc st; exact ⟨0, rfl⟩
  | succ n ih =>
    intro pc st
    obtain ⟨j1, h1⟩ := sim_step s h0 q pc st
    obtain ⟨j2, h2⟩ := ih (fstep vcode (ansG G (dart0 s h0)) q (pc, st)).1
      (fstep vcode (ansG G (dart0 s h0)) q (pc, st)).2
    refine ⟨j2 + j1, ?_⟩
    rw [iterate_add_apply, h1, h2, iterate_succ_apply]

theorem wf_verify : wf verifyC = true := by decide

/-- **`VERIFY(q)` runs to the end of its code.** -/
theorem verify_run (s : V) (h0 : 0 < G.degree s) (q : ℕ) (st : Store) :
    ∃ j, (Fl G)^[j] (s, rs q 0 st) = (s, rs q Lc (eval (ansG G (dart0 s h0)) q verifyC st)) := by
  obtain ⟨n, hn⟩ := compile_correct vcode (ansG G (dart0 s h0)) q verifyC 0 st wf_verify
    (fun i _ => by rw [Nat.zero_add]; rfl)
  obtain ⟨j, hj⟩ := sim_iter s h0 q n 0 st
  refine ⟨j, ?_⟩
  rw [hj, hn]
  rfl

/-- After a failed level, the next one. -/
theorem end_fail (x : V) (q : ℕ) (st : Store) (hb : st vBad ≠ 0) :
    Fl G (x, rs q Lc st) = (x, rs (q + 1) 0 st) := by
  rw [Fl_rs]
  unfold rstep
  simp only [rs, lt_irrefl, ite_false, hb]
  rfl

/-- After a passed level: sweep the tour for `q` steps, come back, halt. -/
theorem end_sweep (s : V) (h0 : 0 < G.degree s) (q : ℕ) (st : Store) (hb : st vBad = 0) :
    ∃ j, (Fl G)^[j] (s, rs q Lc st) = (s, ⟨3, q, Lc, st, f0⟩) ∧
      ∀ i ≤ q, ∃ t, ((Fl G)^[t] (s, rs q Lc st)).1 = nd G (dart0 s h0) i := by
  set S1 : LSt := { rs q Lc st with mode := 2, f := { ph := 0, c := q, r := G.degree s - 1, k := q, sw := 1 } }
  have h1 : Fl G (s, rs q Lc st) = (s, S1) := by
    rw [Fl_rs]
    unfold rstep
    simp only [rs, lt_irrefl, ite_false, hb, ite_true]
    rfl
  obtain ⟨j, r5, h2, hv⟩ := frame_run s h0 S1 rfl rfl rfl rfl (by show 0 ≤ 1; omega)
  set S2 : LSt := { S1 with f := { S1.f with ph := 3, c := 0, r := r5, ad := (ansG G (dart0 s h0) S1.f.k S1.f.b S1.f.m).1, ap := (ansG G (dart0 s h0) S1.f.k S1.f.b S1.f.m).2 } }
  have h3 := t3_sweep (G := G) s S2 rfl rfl rfl rfl
  refine ⟨(j + 1) + 1, ?_, fun i hi => ?_⟩
  · rw [iterate_add_apply, iterate_one, h1, iterate_succ_apply', h2, h3]
    rfl
  · obtain ⟨t, ht⟩ := hv i hi
    refine ⟨t + 1, ?_⟩
    rw [iterate_add_apply, iterate_one, h1, ht]

/-- The halted state is fixed. -/
theorem halt_fixed (x : V) (S : LSt) (h : S.mode = 3) : Fl G (x, S) = (x, S) := by
  rw [Fl_def]; unfold lstep; simp [h]

/-- The first activation. -/
theorem init_step (s : V) (h0 : 0 < G.degree s) : Fl G (s, lst0) = (s, rs 1 0 (fun _ => 0)) := by
  rw [Fl_def]; unfold lstep; simp [lst0, show G.degree s ≠ 0 by omega]; try rfl

theorem init_step0 (s : V) (h0 : G.degree s = 0) : Fl G (s, lst0) = (s, { lst0 with mode := 3 }) := by
  rw [Fl_def]; unfold lstep; simp [lst0, h0]; try rfl

end run

end MobilityMatters.Survey.Exploration.TreeLog

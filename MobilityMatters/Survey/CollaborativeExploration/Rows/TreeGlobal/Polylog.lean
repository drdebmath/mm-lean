module

public import MobilityMatters.Formalization.Bound.CollaborativeExploration.TreeGlobal
public import MobilityMatters.Survey.CollaborativeExploration.Models.TreeGlobal
public import MobilityMatters.Assemble.CollaborativeExploration
public import MobilityMatters.Survey.CollaborativeExploration.Shared.OneinstOk
public import MobilityMatters.Survey.CollaborativeExploration.Lemmas.PolylogGame
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Nat.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

@[expose] public section

/-!
# A team explores a tree with overhead `D log² k` ([Cosson2026Polylog] Theorem 1.2)

Row `obligation_Cosson2026Polylog_tree_global_4` of the variant `tree_global` of the family
`collaborative-exploration` (hub task 6293), over the global view (hub task 362): a team of `k`
robots explores every tree with `n` nodes and depth `D` in `2 ⌈n / k⌉ + O(D log² k)` rounds, with
the factor `2` of the source.

**Shared module.** The game, the port tree and the coding of the registers are in
`Lemmas/PolylogGame.lean` (hub task 6302), with a round in which any set `J` of robots moves; here `J`
is the whole team. The names without a definition below are of that module.

**The weighted tree.** The live nodes `A` are the inner nodes and the leaves `L` of the part of the
map in which the team works. The source minimises the power regulariser `∑ d_u y_u ^ (1 + ε)`
([Cosson2026Polylog] (1), (2), p. 5). With `ε = 1 / Q`, `Q = 4 log₂ k + 20`, the minimiser has a
closed form, and no calculus is needed: a live inner node `p` has the value
`c p = (∑ (1 + c u) ^ (-Q)) ^ (-1 / Q)` over its live children `u`, and the share of the child `u`
is `(c p / (1 + c u)) ^ Q` (`VT`, `zz`, `yy`). The value of the root is the energy; it only goes up,
and it is at most `D + 3` (`VT.cnil`).

**The movement.** When the value of one node goes up (`raise`), the fractional team loses on the path
to the root only, and the loss is at most `2 Q² k` times the increase of the value of the root
(`Raised.drop`, `Raised.gn_le`). This is one finite inequality for the growth, the fork and the
deletion of a leaf, in place of the electrical argument and the integrals of the source.

**The team.** Each robot has a target leaf. After each operation the targets minimise the walks plus
a potential (`rebalance`); the repair rule of the source shows that then no leaf is overloaded
(`repair`, `pot_repair`). A leaf with more targets than unfinished children grows (`op_grow`), and at
the value `2` its unfinished children become leaves (`op_expand`); a leaf without unfinished children
is deleted (`op_delete`). A robot walks to its target, and below it explores depth-first, alone in
its child subtree (`act`). The reduction of exploration to tree-mining ([Cosson2026Polylog]
Theorem 2.1, p. 5, which cites it) is thus proved here directly for the synchronous team (`SInv.mv`).

**The shared map in the lights.** The register of a robot holds the child ports every robot saw in
every past round, and its own ports towards the root; each robot recomputes the same state (`stOf`,
`rule_spec`). The lights are one round late: the robots that first reach a target wait there for one
round. This is charged to their walk (`ec`). The history stops when the map is complete, so the
registers are bounded (`regBounded`).

| source | Lean name | status |
|---|---|---|
| [Cosson2026Polylog] Theorem 1.2, p. 2 (row `tree_global_4`) | `obligation_Cosson2026Polylog_tree_global_4_at_model` | PROVED |
| [Cosson2026Polylog] Lemma 3.4, p. 7 (first-order condition), for the closed form | `VT.zstep`, `VT.fo`, `VT.fo'` | PROVED |
| [Cosson2026Polylog] Proposition 3.3, p. 6, with other constants, for the operations of this file | `Raised.drop`, `Raised.gn_le` | PROVED |
| [Cosson2026Polylog] Proposition 3.2, p. 6, with other constants, for the operations of this file | `rebalance`, `op_grow`, `op_expand`, `op_delete` | PROVED |
| every admitted run is the run of the strategy | `engine_inv` | PROVED |
| [Cosson2026Polylog] Theorem 1.1, p. 2 (asynchronous, number of moves) | none in this file | another variant: `Rows/TreeAsyncGlobal/Polylog.lean` |
| [Cosson2026Polylog] Theorem 2.2, p. 5 (the continuous game) | none | NOT STATED |

Readings: the time is the first round by which every node has been visited (`TeamExploresBy`);
`n / k` is rounded up and the logarithm is `Nat.log2 (max 2 k)`, as in the row. The source has
`k ≥ 2`; the row and the proof include `k = 1`. The strategy differs from the source in the
operations (finite steps in place of a continuous growth) and in the choice of the targets (a
minimum in place of successive repairs). The port tree of an instance and the program with the
shared history (now in `Lemmas/PolylogGame.lean`)
repeat `Rows/TreeGlobal/Bfdn.lean`, because a row file does not import another one.
The program does not use the labels of the nodes. The constant `22464000` is not optimised.
Axioms: `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.CollaborativeExploration.Rows.Polylog

open MobilityMatters.Survey.CollaborativeExploration.PolylogGame
open MobilityMatters.Assemble.GraphAgents

/-! ## The program

The register of a robot holds the shared history (for every past round the child ports each robot
saw), the child ports the robot saw in the last round, and its ports towards the root. -/

/-- **The state of the team after a history** (the last round first). -/
noncomputable def stOf : List Rnd → St
  | [] => St.init
  | R :: h => step (R.image Prod.fst) (R.image Prod.fst) (stOf h) (obsOf R)

open Classical in
/-- The history grows until no leaf is left. -/
noncomputable def ext (h : List Rnd) (R : Rnd) : List Rnd := if (stOf h).L = ∅ then h else R :: h

/-- The round of the history that the lights `m` (label, register) describe. -/
noncomputable def rndOf (m : Finset (ℕ × ℕ)) : Rnd := m.image fun x => (x.1, lastObs x.2)

open Classical in
/-- The history a robot knows, from its own register `n` and the lights `m` of the team. -/
noncomputable def histNow (n : ℕ) (m : Finset (ℕ × ℕ)) : List Rnd :=
  if n = 0 then [] else ext (histOf n) (rndOf m)

open Classical in
/-- **The rule of a robot** at a node of degree `deg` and arrival ports `ar`, with the label `l`
and the register `n`, that reads the lights `m` of the team: its new register and its port. -/
noncomputable def rule (deg : ℕ) (ar : ℕ → ℕ) (l n : ℕ) (m : Finset (ℕ × ℕ)) : ℕ × Option ℕ :=
  let h := histNow n m
  let c := chOf deg (upsOf n)
  let K := m.image Prod.fst
  if (stOf h).L = ∅ then (enc (h, c, upsOf n), none)
  else match act K (stOf h) c l with
    | .dn q => (enc (h, c, ar q :: upsOf n), some q)
    | .stay => (enc (h, c, upsOf n), none)
    | .up => (enc (h, c, (upsOf n).tail), (upsOf n).head?)

/-! ## The run of the team on an instance -/

section
variable (w : GraphAgentInstance)

/-- The history of the run. -/
noncomputable def hT : ℕ → List Rnd
  | 0 => []
  | t + 1 => ext (hT t)
      ((Kw w).image fun l => (l, chT w (rt w) ((stOf (hT t)).pos l)))

/-- The state of the team in round `t`. -/
noncomputable def sT (t : ℕ) : St := stOf (hT w t)

/-- The register of the robot `l` in round `t`. -/
noncomputable def regT (l : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => enc (hT w t, chT w (rt w) ((sT w t).pos l), upL w (rt w) ((sT w (t + 1)).pos l))

variable {w}

/-- If the state `sT w t` has no leaf left (`(sT w t).L = ∅`), then the history does not grow in the next round: `hT w (t + 1) = hT w t`. This is the closing case of `ext`, which returns the history unchanged when `L` is empty. -/
theorem sT_closed {t : ℕ} (h : (sT w t).L = ∅) : hT w (t + 1) = hT w t := by
  show ext _ _ = _
  unfold ext; exact ite_eq_left h

/-- The observations of the round `t`. -/
noncomputable def oT (w : GraphAgentInstance) (t : ℕ) : ℕ → Finset ℕ :=
  obsOf ((Kw w).image fun l => (l, chT w (rt w) ((sT w t).pos l)))

/-- The state in round `t + 1` is obtained from the state in round `t` by one step `step` with the whole team `Kw w` in both moving-set positions and the round-`t` observations `oT w t`. The statement holds whether or not a leaf remains in `sT w t`: when none remains, `sT_closed` gives `sT w (t + 1) = sT w t` and the step is stationary. -/
theorem sT_succ (t : ℕ) : sT w (t + 1) = step (Kw w) (Kw w) (sT w t) (oT w t) := by
  by_cases h : (sT w t).L = ∅
  · have : sT w (t + 1) = sT w t := by unfold sT; rw [sT_closed h]
    rw [this]; unfold step; rw [ite_eq_left h]
  · show stOf (ext _ _) = _
    unfold ext
    rw [ite_eq_right (show ¬ (stOf (hT w t)).L = ∅ from h)]
    show step (Finset.image Prod.fst _) _ _ _ = _
    rw [image_fst_pair]; rfl

/-- For every robot `i ∈ Kw w`, the observation `oT w t i` in round `t` is the child-port observation `chT w (rt w) ((sT w t).pos i)`: the ports seen by robot `i` at its current position `(sT w t).pos i`, relative to the root `rt w`. -/
theorem oT_eq (t : ℕ) : ∀ i ∈ Kw w, oT w t i = chT w (rt w) ((sT w t).pos i) :=
  fun _ hi => obsOf_pair _ (fun l => chT w (rt w) ((sT w t).pos l)) hi

/-- In every round `t`, the state `sT w t` is `Good` for the child-port function `chT w (rt w)` and the team `Kw w`. The invariant `Good` is the one from `Lemmas/PolylogGame.lean`; the proof is by induction on `t`, using `sT_succ` and `oT_eq` for the successor step. -/
theorem sT_good (t : ℕ) :
    Good (chT w (rt w)) (Kw w) (sT w t) := by
  induction t with
  | zero => exact Good.init Kw_nonempty
  | succ t ih => rw [sT_succ]; exact ih.step Kw_nonempty subset_rfl (oT_eq t)

/-- If a leaf remains in round `t` (`(sT w t).L ≠ ∅`), then the time counter of the state, `(sT w t).tm`, equals `(Kw w).card * t`: each round with a leaf left advances the counter by the number of robots in the team `Kw w`. -/
theorem sT_tm {t : ℕ} (h : (sT w t).L ≠ ∅) : (sT w t).tm = (Kw w).card * t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h' : (sT w t).L ≠ ∅ := fun he => h (by unfold sT; rw [sT_closed he]; exact he)
    rw [sT_succ]
    unfold step
    rw [ite_eq_right h']
    rw [(nrm_frame _ _).2.2.1]
    show (sT w t).tm + (Kw w).card = _
    rw [ih h']; ring

/-- Every position `p ∈ (sT w t).vis` was actually occupied in some round `t' ≤ t` by some robot `l ∈ Kw w`, i.e. `(sT w t').pos l = p`. The set `vis` is thus witnessed by positions of the team at rounds no later than `t`. -/
theorem sT_visited (t : ℕ) : ∀ p ∈ (sT w t).vis, ∃ t' ≤ t, ∃ l ∈ Kw w, (sT w t').pos l = p := by
  classical
  induction t with
  | zero =>
    intro p hp
    obtain ⟨l, hl⟩ := Kw_nonempty (w := w)
    have : p = [] := by simpa [sT, hT, stOf, St.init] using hp
    exact ⟨0, le_rfl, l, hl, this.symm⟩
  | succ t ih =>
    intro p hp
    have old : p ∈ (sT w t).vis → ∃ t' ≤ t + 1, ∃ l ∈ Kw w, (sT w t').pos l = p := fun h => by
      obtain ⟨t', ht, h⟩ := ih p h
      exact ⟨t', by omega, h⟩
    by_cases h : (sT w t).L = ∅
    · refine old ?_
      have : sT w (t + 1) = sT w t := by unfold sT; rw [sT_closed h]
      rwa [this] at hp
    · rw [sT_succ] at hp
      unfold step at hp
      rw [ite_eq_right h, (nrm_frame _ _).2.1] at hp
      rcases Finset.mem_union.1 hp with h' | h'
      · exact old h'
      · obtain ⟨l, hl, h'⟩ := Finset.mem_image.1 h'
        refine ⟨t + 1, le_rfl, l, hl, ?_⟩
        rw [sT_succ, step_pos h, ite_eq_left hl, ← h']

/-- The bound on the number of rounds. -/
@[irreducible] noncomputable def bnd (w : GraphAgentInstance) : ℕ :=
  2 * ((w.n + w.team - 1) / w.team) + 13000 * (qq w.team ^ 2 *
    (MobilityMatters.Assemble.CollaborativeExploration.depth w + 2)) + 2

/-- While a leaf is left, fewer than `bnd w` rounds have passed. -/
theorem lt_bnd (hw : w.H.IsTree) (hl : Function.Injective w.labels) {t : ℕ}
    (h : (sT w t).L ≠ ∅) : t + 1 ≤ bnd w := by
  have hn : Nor (Kw w) (sT w t) := (sT_good t).main.resolve_right fun h' => h h'.1
  have h1 := hn.inv.tm_le (tree_chT hw) (sT_good t).hcs
  rw [sT_tm h] at h1
  rw [Kw_card hl] at h1
  have hk : 0 < w.team := w.hteam
  have h2 : w.n ≤ w.team * ((w.n + w.team - 1) / w.team) := by
    have h3 := Nat.lt_mul_div_succ (w.n + w.team - 1) hk
    rw [Nat.mul_add, mul_one] at h3
    omega
  have h4 : t ≤ 2 * ((w.n + w.team - 1) / w.team) + 1 + 13000 * (qq w.team ^ 2 *
      (MobilityMatters.Assemble.CollaborativeExploration.depth w + 2)) := by
    refine Nat.le_of_mul_le_mul_left (h1.trans ?_) hk
    linarith
  unfold bnd
  omega

/-- **After `bnd w` rounds no leaf is left.** -/
theorem sT_done (hw : w.H.IsTree) (hl : Function.Injective w.labels) :
    (sT w (bnd w)).L = ∅ := by
  by_contra h
  exact absurd (lt_bnd hw hl h) (Nat.not_succ_le_self _)

/-- Under the hypotheses that `w.H` is a tree and the robot labels `w.labels` are injective, the history of the run stabilises at the round bound `bnd w`: for every offset `j`, `hT w (bnd w + j) = hT w (bnd w)`. Once `sT_done` gives that no leaf remains at round `bnd w`, `sT_closed` keeps the history unchanged thereafter. -/
theorem hT_const (hw : w.H.IsTree) (hl : Function.Injective w.labels) (j : ℕ) :
    hT w (bnd w + j) = hT w (bnd w) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have h : (sT w (bnd w + j)).L = ∅ := by unfold sT; rw [ih]; exact sT_done hw hl
    exact (sT_closed h).trans ih

/-- Abstract form of register stabilisation. If the history is constant after round `B` — `hB : ∀ j, hT w (B + j) = hT w B` — then for every robot `l` and every round `t`, the register `regT w l t` equals the register at some round `t' ≤ B + 1`. For `t ≤ B + 1` one may take `t' = t`; for larger `t`, the constant history makes the register agree with the value at `B + 1`. -/
theorem regT_const_of {B : ℕ} (hB : ∀ j, hT w (B + j) = hT w B) (l t : ℕ) :
    ∃ t' ≤ B + 1, regT w l t = regT w l t' := by
  by_cases h : t ≤ B + 1
  · exact ⟨t, h, rfl⟩
  · refine ⟨B + 1, le_rfl, ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, t = B + j + 1 := ⟨t - B - 1, by omega⟩
    have h1 := hB j
    have h2 := hB (j + 1)
    have h3 := hB 1
    rw [← Nat.add_assoc] at h2
    simp only [regT, sT, h1, h2, h3]

/-- Specialisation of `regT_const_of` to the round bound `bnd w`: if `w.H` is a tree and `w.labels` is injective, then for every robot `l` and every round `t` there is a round `t' ≤ bnd w + 1` with `regT w l t = regT w l t'`. The bound `B` is supplied by `hT_const`. -/
theorem regT_const (hw : w.H.IsTree) (hl : Function.Injective w.labels) (l t : ℕ) :
    ∃ t' ≤ bnd w + 1, regT w l t = regT w l t' :=
  regT_const_of (hT_const hw hl) l t

/-- **The rule follows the run**: with the lights of the round `t`, the robot `l` computes its
register of the round `t + 1` and the port to its next node. -/
theorem rule_spec (t : ℕ) {l : ℕ} (hl : l ∈ Kw w) (ar : ℕ → ℕ)
    (har : ∀ q, ar q = arr w (nodeOf w (rt w) ((sT w t).pos l)) q) :
    let x := nodeOf w (rt w) ((sT w t).pos l)
    let out := rule (w.G.degree x) ar l (regT w l t) ((Kw w).image fun j => (j, regT w j t))
    out.1 = regT w l (t + 1) ∧
      nodeOf w (rt w) ((sT w (t + 1)).pos l) = out.2.elim x (nxt w x) := by
  classical
  intro x out
  have hh : histNow (regT w l t) ((Kw w).image fun j => (j, regT w j t)) = hT w t := by
    cases t with
    | zero => simp [histNow, regT, hT]
    | succ t =>
      unfold histNow
      rw [ite_eq_right (by simp [regT, enc])]
      have h1 : histOf (regT w l (t + 1)) = hT w t := by simp [histOf, regT, dec_enc]
      have h2 : rndOf ((Kw w).image fun j => (j, regT w j (t + 1))) =
          (Kw w).image fun l => (l, chT w (rt w) ((stOf (hT w t)).pos l)) := by
        unfold rndOf
        rw [Finset.image_image]
        refine Finset.image_congr fun j _ => ?_
        simp [lastObs, regT, dec_enc, sT]
      rw [h1, h2]; rfl
  have hu : upsOf (regT w l t) = upL w (rt w) ((sT w t).pos l) := by
    cases t with
    | zero => simp [upsOf, regT, dec_zero, sT, hT, stOf, St.init, upL]
    | succ t => simp [upsOf, regT, dec_enc]
  have hK : ((Kw w).image fun j => (j, regT w j t)).image Prod.fst = Kw w := by
    rw [Finset.image_image]; exact Finset.image_id
  have hout : out = if (sT w t).L = ∅ then
      (enc (hT w t, chT w (rt w) ((sT w t).pos l), upL w (rt w) ((sT w t).pos l)), none)
      else match act (Kw w) (sT w t) (chT w (rt w) ((sT w t).pos l)) l with
        | .dn q => (enc (hT w t, chT w (rt w) ((sT w t).pos l),
            ar q :: upL w (rt w) ((sT w t).pos l)), some q)
        | .stay => (enc (hT w t, chT w (rt w) ((sT w t).pos l),
            upL w (rt w) ((sT w t).pos l)), none)
        | .up => (enc (hT w t, chT w (rt w) ((sT w t).pos l),
            (upL w (rt w) ((sT w t).pos l)).tail), (upL w (rt w) ((sT w t).pos l)).head?) := by
    show rule _ _ _ _ _ = _
    unfold rule
    simp only [hh, hu, hK]
    rfl
  by_cases ho : (sT w t).L = ∅
  · rw [hout, ite_eq_left ho]
    have : sT w (t + 1) = sT w t := by unfold sT; rw [sT_closed ho]
    simp only [regT, this]
    exact ⟨trivial, rfl⟩
  · rw [hout, ite_eq_right ho]
    have hp : (sT w (t + 1)).pos l = npos ((sT w t).pos l)
        (act (Kw w) (sT w t) (chT w (rt w) ((sT w t).pos l)) l) := by
      rw [sT_succ, step_pos ho, ite_eq_left hl, oT_eq t l hl]
    simp only [regT, hp]
    cases ha : act (Kw w) (sT w t) (chT w (rt w) ((sT w t).pos l)) l with
    | dn q => simp only [npos, upL, har]; exact ⟨trivial, rfl⟩
    | stay => exact ⟨rfl, rfl⟩
    | up =>
      have hnd := (sT_good t).nd _ ((sT_good t).posv l hl)
      show enc _ = enc _ ∧ _
      cases hpp : (sT w t).pos l with
      | nil => simp [npos, upL, x, hpp]
      | cons q p =>
        rw [hpp] at hnd
        cases hnd with
        | child hp hq =>
          refine ⟨rfl, ?_⟩
          have := (nxt_arr w _ (mem_chT.1 hq).1).2
          simp only [npos, upL, List.tail_cons, List.head?_cons, Option.elim, x, hpp]
          exact this.symm

end

/-! ## The program in the engine -/

open MobilityMatters.Common MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents.Compose
open MobilityMatters.Survey.CollaborativeExploration.Models
open MobilityMatters.Formalization
open MobilityMatters.Formalization.CollaborativeBounds
open MobilityMatters.Assemble.CollaborativeExploration

/-- **The program**: the tree-mining strategy, with the shared map in the lights. -/
noncomputable abbrev polylog : GraphUniformProgram := prog rule

section
variable {w : GraphAgentInstance}
  {e : RelaxedExecution (graphAgentSystem w (polylog.runProgram w.team))
    ((polylog.runProgram w.team).toAlgorithm w)}

/-- **Every admitted run is the run of the team**: in round `t` each robot is at the node and has
the register that `sT` and `regT` say. -/
theorem engine_inv (hw : parts_tree_global.instanceOk axes_tree_global w)
    (h : (polylog.runProgram w.team).agents = w.team)
    (htime : parts_tree_global.timing.predicate e.sched)
    (h0 : e.conf 0 = parts_tree_global.initialConf w (polylog.runProgram w.team) h)
    (hok : parts_tree_global.execOk axes_tree_global w h e) (t : ℕ) :
    ∀ i, (e.conf t i).1.1 = nodeOf w (rt w) ((sT w t).pos (w.labels (Fin.cast h i))) ∧
      rd (lightE e t i) = (w.labels (Fin.cast h i), regT w (w.labels (Fin.cast h i)) t) := by
  have hnf : NoFaults (e.viewAs true) := hok.1
  have htree : w.H.IsTree := hw.2.2.2.2.2.1
  induction t with
  | zero =>
    intro i
    have h0i := congrFun h0 i
    have hr : parts_tree_global.initial.ok w.start := hw.2.2.2.2.1
    unfold lightE
    rw [h0i]
    exact ⟨hr _ _, rfl⟩
  | succ t ih =>
    intro i
    have ha : i ∈ e.sched t := by rw [show e.sched t = Set.univ from htime t]; trivial
    obtain ⟨s1, s2⟩ := engine_step t i (hnf t i) ha
    obtain ⟨p1, p2⟩ := ih i
    have hlights : (Finset.univ.image fun a => rd (lightE e t a)) =
        (Kw w).image fun j => (j, regT w j t) := by
      ext x
      simp only [Kw, Finset.mem_image, Finset.mem_univ, true_and, exists_exists_eq_and]
      constructor
      · rintro ⟨a, rfl⟩; exact ⟨Fin.cast h a, ((ih a).2).symm⟩
      · rintro ⟨a, rfl⟩; exact ⟨Fin.cast h.symm a, (ih _).2⟩
    have hl : w.labels (Fin.cast h i) ∈ Kw w := Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩
    have hout : outV rule w.D (viewE e t i) =
        rule (w.G.degree (nodeOf w (rt w) ((sT w t).pos (w.labels (Fin.cast h i)))))
          (arr w (nodeOf w (rt w) ((sT w t).pos (w.labels (Fin.cast h i)))))
          (w.labels (Fin.cast h i)) (regT w (w.labels (Fin.cast h i)) t)
          ((Kw w).image fun j => (j, regT w j t)) := by
      unfold outV
      rw [lights_viewE, hlights, ← p1]
      have p2' : rd (viewE e t i).own = _ := p2
      rw [p2']
      rfl
    obtain ⟨r1, r2⟩ := rule_spec t hl _ (fun _ => rfl)
    rw [s1, s2, hout, p1, p2]
    exact ⟨r2.symm, by rw [r1]⟩

/-- **Every admitted run explores within `bnd w` rounds.** -/
theorem explores (hw : parts_tree_global.instanceOk axes_tree_global w)
    (h : (polylog.runProgram w.team).agents = w.team)
    (htime : parts_tree_global.timing.predicate e.sched)
    (h0 : e.conf 0 = parts_tree_global.initialConf w (polylog.runProgram w.team) h)
    (hok : parts_tree_global.execOk axes_tree_global w h e) :
    MobilityMatters.Specs.TeamExploresBy (agentPosition e) (bnd w) := by
  have htree : w.H.IsTree := hw.2.2.2.2.2.1
  intro v
  obtain ⟨p, hp, rfl⟩ := nodeOf_surj (r := rt w) htree v
  have hv := (sT_good (bnd w)).complete Kw_nonempty (sT_done htree hw.2.1) hp
  obtain ⟨t, ht, l, hl, rfl⟩ := sT_visited (bnd w) p hv
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hl
  exact ⟨t, ht, Fin.cast h.symm a, (engine_inv hw h htime h0 hok t _).1⟩

end

/-- **The registers are bounded** on every instance: the history stops when the map is complete. -/
theorem regBounded {w : GraphAgentInstance}
    (hw : parts_tree_global.instanceOk axes_tree_global w) :
    parts_tree_global.RegBoundedOn axes_tree_global w (polylog.runProgram w.team) := by
  refine ⟨(Finset.range (bnd w + 2) ×ˢ Kw w).sup fun x => Nat.size (regT w x.2 x.1), ?_⟩
  rintro _ ⟨r, ⟨h, e, t, i, htime, h0, hok, -, -, rfl⟩, rfl⟩
  have h1 := congrArg Prod.snd (engine_inv hw h htime h0 hok t i).2
  obtain ⟨t', ht', h2⟩ := regT_const hw.2.2.2.2.2.1 hw.2.1 (w.labels (Fin.cast h i)) t
  have h3 : (rd (lightE e t i)).2 = regT w (w.labels (Fin.cast h i)) t' := h1.trans h2
  show Nat.size ((rd (lightE e t i)).2) ≤ _
  rw [h3]
  exact Finset.le_sup (f := fun x : ℕ × ℕ => Nat.size (regT w x.2 x.1))
    (b := (t', w.labels (Fin.cast h i)))
    (Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
      Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩⟩)

/-- The one-node, one-robot instance `oneInst` (from `Lemmas/PortTree.lean`) is an admissible instance of the variant `tree_global`: `parts_tree_global.instanceOk axes_tree_global oneInst`. It is the witness instance used for the row's inhabitedness, and its graph `⊥ : SimpleGraph (Fin 1)` is connected and acyclic. -/
theorem oneInst_ok : parts_tree_global.instanceOk axes_tree_global oneInst :=
  MobilityMatters.Survey.CollaborativeExploration.Shared.oneInst_instanceOk_tree_global

/-- On a tree of depth `0` the only node is visited at the start. -/
theorem explores_zero {w : GraphAgentInstance}
    {e : RelaxedExecution (graphAgentSystem w (polylog.runProgram w.team))
      ((polylog.runProgram w.team).toAlgorithm w)}
    (hw : parts_tree_global.instanceOk axes_tree_global w)
    (h : (polylog.runProgram w.team).agents = w.team)
    (htime : parts_tree_global.timing.predicate e.sched)
    (h0 : e.conf 0 = parts_tree_global.initialConf w (polylog.runProgram w.team) h)
    (hok : parts_tree_global.execOk axes_tree_global w h e) (hd : depth w = 0) :
    MobilityMatters.Specs.TeamExploresBy (agentPosition e) 0 := by
  have htree : w.H.IsTree := hw.2.2.2.2.2.1
  intro v
  obtain ⟨p, hp, rfl⟩ := nodeOf_surj (r := rt w) htree v
  have h1 := (tree_chT htree).depth p hp
  have hp0 : p = [] := List.length_eq_zero_iff.1 (by omega)
  subst hp0
  exact ⟨0, le_rfl, Fin.cast h.symm ⟨0, w.hteam⟩, (engine_inv hw h htime h0 hok 0 _).1⟩

/-- **Row `obligation_Cosson2026Polylog_tree_global_4`** ([Cosson2026Polylog] Theorem 1.2, p. 2): a
team of `k` robots explores every tree with `n` nodes and depth `D` in
`2 ⌈n / k⌉ + O(D log² k)` rounds. -/
theorem obligation_Cosson2026Polylog_tree_global_4_at_model :
    Claims.collaborative_exploration.obligation_Cosson2026Polylog_tree_global_4_at_model := by
  let ua : parts_tree_global.UniformAlgo := ⟨polylog, fun h => absurd h (by decide)⟩
  refine ⟨ua, ⟨oneInst, (composeU_admits _ _ _ _ ua _).2 oneInst_ok⟩, 22464000, ?_⟩
  intro w hadm
  have hw : parts_tree_global.instanceOk axes_tree_global w :=
    (composeU_admits _ _ _ _ ua _).1 hadm
  have hag : (polylog.runProgram w.team).agents = w.team := Nat.max_eq_right w.hteam
  have hTB : parts_tree_global.TimeBound axes_tree_global (polylog.runAlgorithm w.team) w hag
      (if depth w = 0 then 0 else bnd w) := by
    intro e htime h0 hok
    refine ⟨_, Nat.le_add_left _ _, ?_⟩
    split_ifs with hd
    · exact explores_zero hw hag htime h0 hok hd
    · exact explores hw hag htime h0 hok
  refine ⟨⟨hag, ⟨fun h => absurd h (by decide), regBounded hw⟩,
      fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun h e htime h0 hok => ⟨_, explores hw h htime h0 hok⟩⟩, ⟨hag, _, hTB⟩, ?_⟩
  refine (leastTime_le hag _ hTB).trans ?_
  show (if depth w = 0 then 0 else bnd w) ≤ 2 * ((w.n + w.team - 1) / w.team) +
    22464000 * (depth w * Nat.log2 (max 2 w.team) ^ 2) + 22464000
  split_ifs with hd
  · exact Nat.zero_le _
  · unfold bnd
    have h1 : qq w.team ^ 2 * (depth w + 2) ≤
        576 * Nat.log2 (max 2 w.team) ^ 2 * (3 * depth w) :=
      Nat.mul_le_mul (qq_sq_le _) (by omega)
    have h2 : 576 * Nat.log2 (max 2 w.team) ^ 2 * (3 * depth w) =
        1728 * (depth w * Nat.log2 (max 2 w.team) ^ 2) := by ring
    omega

end MobilityMatters.Survey.CollaborativeExploration.Rows.Polylog

module

import all Mathlib.Data.List.Sort
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.Barrier

@[expose] public section

/-!
# Runs of `rootedRule`: a reachable run with many staying owners (hub task 3723, design of #512)

A concrete run of `rootedRule` (the library rule, unchanged) on a graph with self-loops, under the
fully synchronous schedule, in which a barrier after the start phase has an unsettled member,
`7` settled agents and only `3` group members (`k = n = 10`). This refutes the stub
`rootedRule_settled_le_members` (#3545, `settled ≤ members + 3`) and the group-size lemma
`rootedRule_group_large` (#3507, `k ≤ 2·members + 3`) on which `rootedRule_dfsEntries_le` (#3508)
rests.

**The graph** (`cxG`, `n = 10`, `D = 8`): the path `A = 0`, `z = 1`, `y = 2` (`A`'s port `0`
leads to `z`; `z`'s port `0` leads to `A`, its port `1` to `y`; `y`'s port `0` leads to `z`), and
seven pendants `x = 3, …, 9` of `y`: port `0` of `x` is a self-loop, port `1` leads to `y`
(`y`'s port `x - 2` leads to `x`). Distinct ports of a node lead to distinct nodes, so this is a
legal `PortGraph` (self-loops are allowed by the engine; looplessness is not assumed).

**The premise that fails** (precise): at its forward move from `y` the owner of `y` computes
`opn` from the probe-order ports whose far end is entered by its port `0` (`decideDfs`, the `opn`
line); the pendants are entered by their port `1`, so `opn = false`, `ehL = 0` and `y` vacates at
`f`-depth `2` (`1 + depth z`, `z` itself vacated over the occupied root). Each pendant `x` then
learns `loop0 = 1`, so its `f`-neighbour is its parent `y`, now a helper of depth `2`: `vacOK` gives
`1 + 2 + 0 = 3 > 2`, `x` stays at home and no helper is anchored at it. So the per-owner charge
"every staying non-root owner has a helper anchored at it" fails for every pendant, and the group
shrinks to the last unsettled agent and the two helpers `z`, `y`.

| source | Lean name | status |
|---|---|---|
| (witness) the port graph | `cxG`, `cx_conn` | DEFINED / PROVED |
| (witness) the fully synchronous run of `rootedRule` from the root, labels `0..9` | `cxRun` | DEFINED (all `ARun` fields proved) |
| (witness) the start phase ends at round `1` | `cx_init` | PROVED |
| (witness) round `142`: barrier, an unsettled member, `7` settled, `3` members | `cx_barrier`, `cx_unsettled`, `cx_card_settled`, `cx_card_members` | PROVED |
| #3545 stub `rootedRule_settled_le_members` (settled ≤ members + 3) is false | `not_settled_le_members` | PROVED |
| #3507 `rootedRule_group_large` (k ≤ 2·members + 3) is false | `not_group_large` | PROVED |

The rounds `0..142` are replayed by kernel evaluation (`decide +kernel`) of a decoded mirror
`vs` of the run; `rule_eq` proves, for every state, that one step of the mirror is exactly what
`rootedRule` computes on the encoded lights (decoded view, co-located lights sorted by key,
reverse ports), so `cxRun` is a run of the library rule for all rounds, not only the replayed ones.
Also replayed outside Lean (scratch `#eval`, same rule): `k = 20` on the same family (`13`
pendants, `n = 23`) gives `17` settled vs `3` members at round `372`, and a non-synchronous
schedule gives the same counts.

Model: fair SSYNC atomic LCM (finding A1), co-located lights only; the run here is FSYNC, which is
one of the admitted fair schedules.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.ChargeWitness

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

/-! ## The graph -/

/-- The neighbour of node `v` through port `p`. -/
def nbrN (v p : ℕ) : ℕ :=
  if v = 0 then 1 else if v = 1 then (if p = 0 then 0 else 2)
  else if v = 2 then (if p = 0 then 1 else p + 2) else (if p = 0 then v else 2)

/-- The port of `nbrN v p` leading back to `v`. -/
def revN0 (v p : ℕ) : ℕ :=
  if v ≤ 1 then 0 else if v = 2 then 1 else (if p = 0 then 0 else v - 2)

/-- The degree of node `v`. -/
def degN (v : ℕ) : ℕ := if v = 0 then 1 else if v = 1 then 2 else if v = 2 then 8 else 2

/-- **The witness graph**: the path `0 - 1 - 2` and seven pendants `3..9` of `2`, each with a
self-loop at port `0` and port `1` towards `2`. -/
def cxG : PortGraph (Fin 10) 8 where
  degree v := degN v.val
  degree_le := by decide
  nbr v p := ⟨nbrN v.val p.val % 10, Nat.mod_lt _ (by norm_num)⟩
  nbr_inj := by decide
  rev v p := ⟨revN0 v.val p.val % 8, Nat.mod_lt _ (by norm_num)⟩
  rev_valid := by decide
  rev_spec := by decide

theorem cx_adj (a b : Fin 10) (h : ∃ q : Fin 8, q.val < cxG.degree a ∧ cxG.nbr a q = b) :
    PortAdj cxG a b := h

theorem cx_to2 (u : Fin 10) : Relation.ReflTransGen (PortAdj cxG) u 2 := by
  have h12 : PortAdj cxG 1 2 := cx_adj _ _ (by decide)
  fin_cases u
  · exact (Relation.ReflTransGen.single (cx_adj 0 1 (by decide))).tail h12
  · exact Relation.ReflTransGen.single h12
  · exact Relation.ReflTransGen.refl
  all_goals exact Relation.ReflTransGen.single (cx_adj _ _ (by decide))

theorem cx_from2 (u : Fin 10) : Relation.ReflTransGen (PortAdj cxG) 2 u := by
  have h21 : PortAdj cxG 2 1 := cx_adj _ _ (by decide)
  fin_cases u
  · exact (Relation.ReflTransGen.single h21).tail (cx_adj 1 0 (by decide))
  · exact Relation.ReflTransGen.single h21
  · exact Relation.ReflTransGen.refl
  all_goals exact Relation.ReflTransGen.single (cx_adj _ _ (by decide))

/-- The witness graph is connected. -/
theorem cx_conn (u v : Fin 10) : Relation.ReflTransGen (PortAdj cxG) u v :=
  (cx_to2 u).trans (cx_from2 v)

/-! ## A decoded mirror of the run -/

/-- The agents, in order. -/
def agents : List (Fin 10) := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]

/-- The state of the mirror: for each agent its node and its decoded light. -/
abbrev St := List (Fin 10 × View)

def dflt : Fin 10 × View := (0, ⟨0, 0, {}⟩)

/-- The node and decoded light of agent `i`. -/
def at' (s : St) (i : Fin 10) : Fin 10 × View := s.getD i.val dflt

/-- The key by which `rootedRule` orders co-located lights. -/
def keyV (v : View) : ℕ := Nat.pair (Nat.pair v.lab (roleFin v.role).val) (encode v.r)

/-- The co-located lights of agent `i`, in the order of their keys. -/
def osOf (s : St) (i : Fin 10) : List View :=
  List.insertionSort (fun a b => keyV a ≤ keyV b)
    ((agents.filter (fun a => decide (a ≠ i ∧ (at' s a).1 = (at' s i).1))).map
      (fun a => (at' s a).2))

/-- The reverse ports of node `v`, as `rootedRule` reads them. -/
def revOf (v : Fin 10) : ℕ → ℕ := fun q => if h : q < 8 then (cxG.rev v ⟨q, h⟩).val else 0

/-- The step of agent `i` on decoded lights. -/
def outOf (s : St) (i : Fin 10) : Out :=
  step (cxG.degree (at' s i).1) (revOf (at' s i).1) (at' s i).2 (osOf s i)

/-- The new node and decoded light of agent `i`. -/
def agentStep (s : St) (i : Fin 10) : Fin 10 × View :=
  (stepTo cxG (at' s i).1 (toAct 8 (outOf s i).move),
    ⟨(at' s i).2.lab, (roleFin (outOf s i).role).val,
      finish 8 (teamSize (at' s i).2 (osOf s i)) (outOf s i).reg⟩)

/-- One fully synchronous round of the mirror. -/
def vstep (s : St) : St := agents.map (agentStep s)

/-- The start: every agent at the root (node `0`), label `i`, role `0`, empty register. -/
def vs0 : St := agents.map (fun i => ((0 : Fin 10), ⟨i.val, 0, {}⟩))

/-- The mirror state after `t` rounds. -/
def vs : ℕ → St
  | 0 => vs0
  | t + 1 => vstep (vs t)

theorem at'_vstep (s : St) (i : Fin 10) : at' (vstep s) i = agentStep s i := by
  fin_cases i <;> rfl

theorem at'_vs0 (i : Fin 10) : at' vs0 i = ((0 : Fin 10), ⟨i.val, 0, {}⟩) := by
  fin_cases i <;> rfl

/-- The encoded light of a decoded one. -/
def mkMem (v : View) : AMem rootedDs 8 :=
  { mem := { entry := none, data := roleFin v.role }, label := some v.lab, reg := encode v.r }

/-! ## The mirror is `rootedRule` -/

theorem roleFin_val {x : ℕ} (h : x < rootedDs) : (roleFin x).val = x := by
  unfold roleFin; rw [dite_eq_left h]

theorem roleFin_lt (x : ℕ) : (roleFin x).val < rootedDs := (roleFin x).isLt

theorem roleFin_roleFin (x : ℕ) : roleFin (roleFin x).val = roleFin x :=
  Fin.ext (roleFin_val (roleFin_lt x))

theorem viewOf_mkMem (v : View) (h : v.role < rootedDs) : viewOf (mkMem v) = v := by
  obtain ⟨l, r, g⟩ := v
  simp only [viewOf, mkMem, Option.getD_some, decode_encode]
  rw [roleFin_val h]

theorem fromKey_keyV (v : View) (h : v.role < rootedDs) : fromKey (keyV v) = v := by
  obtain ⟨l, r, g⟩ := v
  simp only [fromKey, keyV, Nat.unpair_pair, decode_encode]
  rw [roleFin_val h]

theorem map_orderedInsert {α : Type*} (f : α → ℕ) (x : α) (l : List α) :
    (l.orderedInsert (fun a b => f a ≤ f b) x).map f = (l.map f).orderedInsert (· ≤ ·) (f x) := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [List.orderedInsert_cons, List.map_cons]
    split_ifs <;> simp [ih]

theorem map_insertionSort {α : Type*} (f : α → ℕ) (l : List α) :
    (l.insertionSort (fun a b => f a ≤ f b)).map f = (l.map f).insertionSort (· ≤ ·) := by
  induction l with
  | nil => simp
  | cons b l ih => simp only [List.insertionSort_cons, List.map_cons, map_orderedInsert, ih]

theorem univ_val : (Finset.univ : Finset (Fin 10)).val = (agents : Multiset (Fin 10)) := by
  decide

/-- The co-located lights, as `rootedRule` decodes and orders them, are `osOf`. -/
theorem os_eq (s : St) (hr : ∀ j, (at' s j).2.role < rootedDs) (i : Fin 10) :
    (((coLights (fun j => (at' s j).1) (fun j => mkMem (at' s j).2) i).map toKey).sort
      (· ≤ ·)).map fromKey = osOf s i := by
  have hk : ∀ v : View, toKey (mkMem v) = keyV v := fun v => by
    simp only [toKey, keyV, mkMem, Option.getD_some]
  have hm : (coLights (fun j => (at' s j).1) (fun j => mkMem (at' s j).2) i).map toKey =
      (((agents.filter (fun a => decide (a ≠ i ∧ (at' s a).1 = (at' s i).1))).map
        (fun a => (at' s a).2)).map keyV : List ℕ) := by
    unfold coLights
    rw [Finset.filter_val, univ_val, Multiset.filter_coe, Multiset.map_coe, Multiset.map_coe,
      Multiset.coe_eq_coe, List.map_map, List.map_map]
    exact List.Perm.refl _ |>.trans (by simp only [Function.comp_def, hk]; exact List.Perm.refl _)
  rw [hm, Multiset.coe_sort, List.mergeSort_eq_insertionSort, ← map_insertionSort, List.map_map]
  unfold osOf
  refine (List.map_congr_left ?_).trans (List.map_id _)
  intro v hv
  rw [(List.perm_insertionSort _ _).mem_iff, List.mem_map] at hv
  obtain ⟨a, -, rfl⟩ := hv
  exact fromKey_keyV _ (hr a)

/-- **One step of the mirror is one activation of `rootedRule`.** -/
theorem rule_eq (s : St) (hr : ∀ j, (at' s j).2.role < rootedDs) (i : Fin 10) :
    rootedRule 8 (cxG.degree (at' s i).1) (cxG.rev (at' s i).1) (mkMem (at' s i).2)
      (coLights (fun j => (at' s j).1) (fun j => mkMem (at' s j).2) i) =
    ({ mem := { entry := none, data := roleFin (outOf s i).role },
       label := some (at' s i).2.lab,
       reg := encode (finish 8 (teamSize (at' s i).2 (osOf s i)) (outOf s i).reg) },
     toAct 8 (outOf s i).move) := by
  have hv := viewOf_mkMem (at' s i).2 (hr i)
  have ho := os_eq s hr i
  simp only [rootedRule]
  rw [hv, ho]
  rfl

theorem vs_role (t : ℕ) (j : Fin 10) : (at' (vs t) j).2.role < rootedDs := by
  cases t with
  | zero => rw [vs, at'_vs0]; exact Nat.zero_lt_of_lt (roleFin_lt 0)
  | succ t => rw [vs, at'_vstep]; exact roleFin_lt _

theorem vs_lab (t : ℕ) (j : Fin 10) : (at' (vs t) j).2.lab = j.val := by
  induction t with
  | zero => rw [vs, at'_vs0]
  | succ t ih => rw [vs, at'_vstep]; exact ih

/-! ## The run -/

theorem cx_hact (t : ℕ) (i : Fin 10) :
    (at' (vs (t + 1)) i).1 = stepTo cxG (at' (vs t) i).1
      (rootedRule 8 (cxG.degree (at' (vs t) i).1) (cxG.rev (at' (vs t) i).1)
        (mkMem (at' (vs t) i).2)
        (coLights (fun j => (at' (vs t) j).1) (fun j => mkMem (at' (vs t) j).2) i)).2 ∧
    mkMem (at' (vs (t + 1)) i).2 =
      { (rootedRule 8 (cxG.degree (at' (vs t) i).1) (cxG.rev (at' (vs t) i).1)
        (mkMem (at' (vs t) i).2)
        (coLights (fun j => (at' (vs t) j).1) (fun j => mkMem (at' (vs t) j).2) i)).1 with
        label := (mkMem (at' (vs t) i).2).label } := by
  rw [rule_eq _ (vs_role t) i]
  show (at' (vstep (vs t)) i).1 = _ ∧ mkMem (at' (vstep (vs t)) i).2 = _
  rw [at'_vstep]
  refine ⟨rfl, ?_⟩
  simp only [mkMem, agentStep, roleFin_roleFin]

theorem cx_hlt0 (i : Fin 10) : mkMem (at' vs0 i).2 = { rootedInit 8 with label := some i.val } := by
  rw [at'_vs0]
  have h0 : roleFin 0 = ⟨0, by decide⟩ := Fin.ext (roleFin_val (by decide))
  simp only [mkMem, rootedInit, h0]

/-- **The witness run**: `rootedRule` on `cxG`, all ten agents at node `0`, labels `0..9`,
every agent active in every round (FSYNC). -/
def cxRun : ARun rootedDs rootedRule rootedInit 10 8 10 where
  G := cxG
  pos t i := (at' (vs t) i).1
  lt t i := mkMem (at' (vs t) i).2
  act _ := Set.univ
  hact t i _ := cx_hact t i
  hidle _ i h := absurd (Set.mem_univ i) h
  lab i := i.val
  hlab := Fin.val_injective
  hlabk i := i.isLt
  hlt0 i := cx_hlt0 i
  hfair i t := ⟨t, le_rfl, Set.mem_univ i⟩
  hkn := le_rfl
  hconn := cx_conn

theorem cx_root : ∀ i j, cxRun.pos 0 i = cxRun.pos 0 j := by
  intro i j
  show (at' vs0 i).1 = (at' vs0 j).1
  rw [at'_vs0, at'_vs0]

/-! ## The replayed rounds -/

/-- The fields of a mirror entry that the claims read. -/
def pr (x : Fin 10 × View) : ℕ × ℕ × ℕ × List ℕ := (x.1.val, x.2.lab, x.2.role, x.2.r.toList)

/-- The state after the start phase, as `InitState` states it. -/
def tgt (i : Fin 10) : Fin 10 × View :=
  ((0 : Fin 10), if i.val = 0 then View.mk i.val 1 { kk := 10 }
    else View.mk i.val 2 { kk := 10, gsz := 10 - 1, head := 0 })

set_option maxRecDepth 100000 in
theorem snap1 : (vs 1).map pr = agents.map (fun i => pr (tgt i)) := by
  decide +kernel

/-- Node, role and stage of every agent at round `142` (kernel replay). -/
def tri (x : Fin 10 × View) : ℕ × ℕ × ℕ := (x.1.val, x.2.role, x.2.r.stage)

/-- The replayed round `142`. -/
def L142 : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 0), (8, 3, 0), (8, 3, 0), (3, 1, 0), (4, 1, 0), (5, 1, 0), (6, 1, 0), (7, 1, 0),
    (8, 1, 0), (8, 2, 0)]

set_option maxRecDepth 100000 in
theorem snap142 : (vs 142).map tri = L142 := by
  decide +kernel

theorem getD_map_agents {β : Type*} (s : St) (f : Fin 10 × View → β) (i : Fin 10) :
    f (at' s i) = (s.map f).getD i.val (f dflt) := by
  unfold at'
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases s[i.val]? <;> rfl

theorem reg_ext {r r' : Reg} (h : r.toList = r'.toList) : r = r' := by
  rw [← Reg.ofList_toList r, h, Reg.ofList_toList]

theorem pr_inj {x y : Fin 10 × View} (h : pr x = pr y) : x = y := by
  obtain ⟨p, l, r, g⟩ := x
  obtain ⟨p', l', r', g'⟩ := y
  simp only [pr, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [Fin.ext h1, h2, h3, reg_ext h4]

theorem at'_vs1 (i : Fin 10) : at' (vs 1) i = tgt i := by
  apply pr_inj
  have h : (agents.map (fun i => pr (tgt i))).getD i.val (pr dflt) = pr (tgt i) := by
    fin_cases i <;> rfl
  rw [getD_map_agents (vs 1) pr i, snap1, h]

theorem tri142 (i : Fin 10) : tri (at' (vs 142) i) = L142.getD i.val (0, 0, 0) := by
  rw [getD_map_agents (vs 142) tri i, snap142]; rfl

/-! ## The violation -/

/-- The start phase ends at round `1`. -/
theorem cx_init : InitState cxRun 1 := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · show (at' (vs 1) i).1 = (at' vs0 i).1
    rw [at'_vs1, at'_vs0]; rfl
  · show viewOf (mkMem (at' (vs 1) i).2) = _
    rw [viewOf_mkMem _ (vs_role 1 i), at'_vs1]
    rfl

theorem role_eq (t : ℕ) (i : Fin 10) :
    (cxRun.lt t i).mem.data.val = (at' (vs t) i).2.role :=
  roleFin_val (vs_role t i)

theorem decode_mkMem (v : View) : decode (mkMem v).reg = v.r := by
  simp only [mkMem, decode_encode]

theorem stage_eq (t : ℕ) (i : Fin 10) :
    (decode (cxRun.lt t i).reg).stage = (at' (vs t) i).2.r.stage :=
  congrArg Reg.stage (decode_mkMem (at' (vs t) i).2)

theorem role142 (i : Fin 10) : (cxRun.lt 142 i).mem.data.val = (L142.getD i.val (0, 0, 0)).2.1 := by
  rw [role_eq, ← tri142]; rfl

theorem stage142 (i : Fin 10) :
    (decode (cxRun.lt 142 i).reg).stage = (L142.getD i.val (0, 0, 0)).2.2 := by
  rw [stage_eq, ← tri142]; rfl

theorem pos142 (i : Fin 10) : (cxRun.pos 142 i).val = (L142.getD i.val (0, 0, 0)).1 := by
  rw [← tri142]; rfl

theorem member142 (i : Fin 10) :
    IsMember cxRun 142 i ↔ ((L142.getD i.val (0, 0, 0)).2.1 = 2 ∨ (L142.getD i.val (0, 0, 0)).2.1 = 3) := by
  unfold IsMember; rw [role142]

/-- Round `142` is a barrier. -/
theorem cx_barrier : Barrier cxRun 142 := by
  refine ⟨⟨9, (member142 9).mpr (by decide)⟩, fun i j hi hj => ⟨?_, ?_⟩⟩
  · rw [member142] at hi hj
    apply Fin.ext
    rw [pos142, pos142]
    fin_cases i <;> fin_cases j <;> simp_all [L142]
  · rw [member142] at hi
    rw [stage142]
    fin_cases i <;> simp_all [L142]

/-- At round `142` agent `9` is unsettled. -/
theorem cx_unsettled : ∃ i, (cxRun.lt 142 i).mem.data.val = 2 := ⟨9, by rw [role142]; rfl⟩

open Classical in
theorem cx_card_settled :
    (Finset.univ.filter (fun i => (cxRun.lt 142 i).mem.data.val = 1)).card = 7 := by
  rw [Finset.filter_congr (q := fun i : Fin 10 => (L142.getD i.val (0, 0, 0)).2.1 = 1)
    (fun i _ => by rw [role142])]
  decide

open Classical in
theorem cx_card_members :
    (Finset.univ.filter (fun i => IsMember cxRun 142 i)).card = 3 := by
  rw [Finset.filter_congr (q := fun i : Fin 10 =>
    (L142.getD i.val (0, 0, 0)).2.1 = 2 ∨ (L142.getD i.val (0, 0, 0)).2.1 = 3)
    (fun i _ => member142 i)]
  decide

open Classical in
/-- **The #3545 stub is false**: `settled ≤ members + 3` fails at a reachable barrier. -/
theorem not_settled_le_members :
    ¬ ∀ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k),
      (∀ i j, R.pos 0 i = R.pos 0 j) → ∀ {t0 : ℕ}, InitState R t0 →
      ∀ t, t0 ≤ t → Barrier R t → (∃ i, (R.lt t i).mem.data.val = 2) →
        (Finset.univ.filter (fun i => (R.lt t i).mem.data.val = 1)).card ≤
          (Finset.univ.filter (fun i => IsMember R t i)).card + 3 := by
  intro h
  have := h cxRun cx_root cx_init 142 (by norm_num) cx_barrier cx_unsettled
  rw [cx_card_settled, cx_card_members] at this
  omega

open Classical in
/-- **The #3507 group-size lemma is false**: `k ≤ 2·members + 3` fails at a reachable barrier. -/
theorem not_group_large :
    ¬ ∀ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k),
      (∀ i j, R.pos 0 i = R.pos 0 j) → ∀ {t0 : ℕ}, InitState R t0 →
      ∀ t, t0 ≤ t → Barrier R t → (∃ i, (R.lt t i).mem.data.val = 2) →
        k ≤ 2 * (Finset.univ.filter (fun i => IsMember R t i)).card + 3 := by
  intro h
  have := h cxRun cx_root cx_init 142 (by norm_num) cx_barrier cx_unsettled
  rw [cx_card_members] at this
  omega

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.ChargeWitness

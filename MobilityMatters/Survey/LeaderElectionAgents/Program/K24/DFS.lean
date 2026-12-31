module

public import MobilityMatters.Survey.LeaderElectionAgents.Program.K24.Defs
public import MobilityMatters.Techniques.GraphDFS.IDDFSInv

@[expose] public section

/-!
# The K24 program: the depth-first search of one global walker (hub task 2006, global walk, pure part)

A global walker (status `gwalk`, `Defs.lean`) runs, in every slot-0 round where it reads the
identity `y` of its node, the ID-DFS rule `IDDFS.rule` against one settled agent with label `y`
(`walkStep`).  After the dispersion the identities are the labels of the owners: a fixed injective
map `idf : Fin n → ℕ`.  This file studies that DFS alone, with no run and no other agent:

* `dRule`, `dstep`: one step of the DFS at a node (`dstep` moves the walker as `mv` does);
  `dc G idf x h j` is the `j`-th state from the start `dstart x h` (the record `startWalk` gives:
  explore mode, the label `x = idf h` of the home marked visited);
* `DInv`: the invariant at the explore states, the fields of `IDDFS.IRun.EInv` (stack chain, scan
  counts `sc`, closed nodes) for the pure walk, plus the root of the stack (`root`) and the
  **windows**: every visited node `u` has a first visit `a0` after which the walker stood on every
  scanned neighbour of `u`, and a node off the stack has a last visit `a1` closing the window;
* `DInv.step`: from an explore state that is not finished, the next explore state comes within
  two steps, with `∑ sc` raised by one; `DInv.sum_le`: `∑ sc ≤ ∑_v (deg v + 1)`;
* **`dfs_run`**: on a connected graph the walk is finished at its home `h` after
  `J ≤ 2 (∑_v (deg v + 1) + 1)` steps, not before, and every node `v` has a window
  `a0 ≤ a1 ≤ J` with the walker on `v` at `a0` and `a1` and on every neighbour of `v` in between.
  The race argument of the global walk (`Walk.lean`) uses these windows.

| object | Lean name | status |
|---|---|---|
| one step of the walker's DFS (the rule of `walkStep` against a fixed identity) | `dRule`, `dstep`, `dc` | DEFINED |
| the cases of the step | `dRule_probe`, `dRule_pop`, `dRule_back`, `dRule_new` | PROVED |
| the invariant at the explore states, with windows | `DInv`, `dinit`, `DInv.step`, `DInv.sum_le` | PROVED |
| termination at home within `2 (∑ deg + n + 1)` steps, coverage, windows | `dfs_run` | PROVED |
-/

namespace MobilityMatters.Survey.LeaderElectionAgents.K24

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion
open MobilityMatters.Survey.Dispersion.IDDFS (nb rv mv Chain chain_mono chain_le sum_update_succ
  nb_back rv_rv padj_nb testBit_or_pow)
open MobilityMatters.Survey.Dispersion.UniformRotor (PAdj)

section DFS

variable {n D : ℕ} (G : PortGraph (Fin n) D) (idf : Fin n → ℕ) (x : ℕ)

/-! ## The step -/

/-- The identity `y` of a node, as one settled agent (what `walkStep` passes to the rule). -/
noncomputable def idO (y : ℕ) : Multiset (ℕ × IDDFS.St) :=
  {(y, ({ set := true } : IDDFS.St))}

/-- The rule of the walker with label `x` at the node `v`, of identity `idf v`. -/
noncomputable def dRule (v : Fin n) (d : IDDFS.St) : IDDFS.St × AgentAct ℕ :=
  IDDFS.rule (G.degree v) (rv G v) (x, d) (idO (idf v))

/-- **One step of the DFS**: the walker's node and record after the rule. -/
noncomputable def dstep (c : Fin n × IDDFS.St) : Fin n × IDDFS.St :=
  (mv G c.1 (dRule G idf x c.1 c.2).2, (dRule G idf x c.1 c.2).1)

/-- The start at the home `h`: the record of `startWalk` (explore mode, `x` visited). -/
def dstart (h : Fin n) : Fin n × IDDFS.St := (h, { md := true, vis := 2 ^ x })

/-- The state after `j` steps. -/
noncomputable def dc (h : Fin n) (j : ℕ) : Fin n × IDDFS.St := (dstep G idf x)^[j] (dstart x h)

/-- The DFS is over (`finished`, the test of `walkStep`). -/
def DFin (c : Fin n × IDDFS.St) : Prop := finished (G.degree c.1) c.2 = true

theorem dc_succ (h : Fin n) (j : ℕ) : dc G idf x h (j + 1) = dstep G idf x (dc G idf x h j) :=
  Function.iterate_succ_apply' _ _ _

theorem dstep_eq (v : Fin n) (d : IDDFS.St) :
    dstep G idf x (v, d) = (mv G v (dRule G idf x v d).2, (dRule G idf x v d).1) := rfl

/-- The identity is the label of the one settled agent. -/
theorem sLab_idO (y : ℕ) : IDDFS.sLab (idO y) = some y :=
  IDDFS.sLab_some ⟨(y, ({ set := true } : IDDFS.St)),
    (show (y, ({ set := true } : IDDFS.St)) ∈ idO y from Multiset.mem_singleton_self _), rfl⟩
    (fun a ha => by
      have ha' : a = (y, ({ set := true } : IDDFS.St)) := Multiset.mem_singleton.1 ha
      intro _; rw [ha'])

/-- Explore mode, a port left to scan: probe it. -/
theorem dRule_probe {v : Fin n} {d : IDDFS.St} (hs : d.set = false) (hm : d.md = true)
    (hn : d.nx < G.degree v) :
    dRule G idf x v d =
      ({ IDDFS.flip d with md := false, rp := some (rv G v d.nx), nx := d.nx + 1 },
        .leave d.nx) :=
  IDDFS.rule_probe (me := (x, d)) hs (sLab_idO _) hm hn

/-- Explore mode, the head scanned, a parent port `p`: go up. -/
theorem dRule_pop {v : Fin n} {d : IDDFS.St} {p : ℕ} {ps : List ℕ} (hs : d.set = false)
    (hm : d.md = true) (hn : ¬ d.nx < G.degree v) (hst : d.stk = p :: ps) :
    dRule G idf x v d = ({ IDDFS.flip d with stk := ps, nx := rv G v p + 1 }, .leave p) :=
  IDDFS.rule_pop (me := (x, d)) hs (sLab_idO _) hm hn hst

/-- Probe mode at a visited node: come back. -/
theorem dRule_back {v : Fin n} {d : IDDFS.St} {p : ℕ} (hs : d.set = false) (hm : d.md = false)
    (hv : d.vis.testBit (idf v) = true) (hr : d.rp = some p) :
    dRule G idf x v d = ({ IDDFS.flip d with md := true }, .leave p) :=
  IDDFS.rule_back (me := (x, d)) hs (sLab_idO _) hm hv hr

/-- Probe mode at a new node: push it. -/
theorem dRule_new {v : Fin n} {d : IDDFS.St} (hs : d.set = false) (hm : d.md = false)
    (hv : d.vis.testBit (idf v) = false) :
    dRule G idf x v d = (IDDFS.newRec d (idf v), .stay) :=
  IDDFS.rule_new (me := (x, d)) hs (sLab_idO _) hm hv

/-- A probe state is not finished. -/
theorem not_fin_of_md {c : Fin n × IDDFS.St} (h : c.2.md = false) : ¬ DFin G c := by
  simp [DFin, finished, h]

/-! ## The invariant at the explore states -/

/-- **The invariant of the walk at the explore state `j`** (node `w`, record `s`), with the ghost
stack below the head `rest`, the visited nodes `V` and the scan counts `sc`. -/
structure DInv (h : Fin n) (j : ℕ) (w : Fin n) (s : IDDFS.St) (rest : List (Fin n))
    (V : Finset (Fin n)) (sc : Fin n → ℕ) : Prop where
  hc : dc G idf x h j = (w, s)
  nset : s.set = false
  md : s.md = true
  vis : ∀ v, s.vis.testBit (idf v) = true ↔ v ∈ V
  root : ∃ l, w :: rest = l ++ [h]
  chain : Chain G V sc (w :: rest) s.stk
  nodup : (w :: rest).Nodup
  stV : ∀ v ∈ w :: rest, v ∈ V
  hsc : sc w = s.nx
  hnx : s.nx ≤ G.degree w
  hscan : ∀ q, q < s.nx → nb G w q ∈ V
  closed : ∀ v ∈ V, v ∉ w :: rest →
    sc v = G.degree v + 1 ∧ ∀ q, q < G.degree v → nb G v q ∈ V
  off : ∀ v, v ∉ V → sc v = 0
  wopen : ∀ u ∈ V, ∃ a0, a0 ≤ j ∧ (dc G idf x h a0).1 = u ∧
    ∀ q, q < sc u → q < G.degree u → ∃ c, a0 ≤ c ∧ c ≤ j ∧ (dc G idf x h c).1 = nb G u q
  wclosed : ∀ u ∈ V, u ∉ w :: rest → ∃ a0 a1, a0 ≤ a1 ∧ a1 ≤ j ∧ (dc G idf x h a0).1 = u ∧
    (dc G idf x h a1).1 = u ∧
    ∀ q, q < G.degree u → ∃ c, a0 ≤ c ∧ c ≤ a1 ∧ (dc G idf x h c).1 = nb G u q
  early : ∀ i, i < j → ¬ DFin G (dc G idf x h i)

/-- `∑ sc ≤ ∑_v (deg v + 1)`. -/
theorem DInv.sum_le {h : Fin n} {j : ℕ} {w : Fin n} {s : IDDFS.St} {rest : List (Fin n)}
    {V : Finset (Fin n)} {sc : Fin n → ℕ} (hI : DInv G idf x h j w s rest V sc) :
    ∑ v, sc v ≤ ∑ v, (G.degree v + 1) := by
  have h1 : ∑ v, sc v = ∑ v ∈ V, sc v := by
    rw [← Finset.sum_subset (Finset.subset_univ V)]
    intro v _ hv; exact hI.off v hv
  rw [h1]
  have h2 : ∑ v ∈ V, sc v ≤ ∑ v ∈ V, (G.degree v + 1) := by
    apply Finset.sum_le_sum
    intro v hv
    by_cases hst : v ∈ w :: rest
    · rcases List.mem_cons.1 hst with hvw | hst
      · rw [hvw, hI.hsc]; have := hI.hnx; omega
      · have := chain_le _ _ hI.chain v (by simpa using hst); omega
    · exact (hI.closed v hv hst).1.le
  exact h2.trans (Finset.sum_le_sum_of_subset (Finset.subset_univ V))

/-- **The start**: the invariant holds at step `0`. -/
theorem dinit (hinj : Function.Injective idf) (h : Fin n) (hx : idf h = x) :
    DInv G idf x h 0 h { md := true, vis := 2 ^ x } [] {h} (fun _ => 0) := by
  refine
    { hc := rfl
      nset := rfl
      md := rfl
      vis := ?_
      root := ⟨[], rfl⟩
      chain := trivial
      nodup := by simp
      stV := by intro v hv; simpa using hv
      hsc := rfl
      hnx := Nat.zero_le _
      hscan := fun q hq => absurd hq (Nat.not_lt_zero _)
      closed := fun v hv hvs =>
        absurd (List.mem_singleton.2 (Finset.mem_singleton.1 hv)) hvs
      off := fun _ _ => rfl
      wopen := ?_
      wclosed := fun v hv hvs =>
        absurd (List.mem_singleton.2 (Finset.mem_singleton.1 hv)) hvs
      early := fun i hi => absurd hi (Nat.not_lt_zero _) }
  · intro v
    show (2 ^ x : ℕ).testBit (idf v) = true ↔ v ∈ ({h} : Finset (Fin n))
    rw [show (2 : ℕ) ^ x = 0 ||| 2 ^ x by simp, testBit_or_pow]
    simp only [Nat.zero_testBit, Bool.false_or, decide_eq_true_eq, Finset.mem_singleton]
    exact ⟨fun e => hinj (e.symm.trans hx.symm), fun e => by rw [e, hx]⟩
  · intro u hu
    rw [Finset.mem_singleton.1 hu]
    exact ⟨0, le_rfl, rfl, fun q hq => absurd hq (Nat.not_lt_zero _)⟩

/-- **One step of the walk**: from an explore state that is not finished, the next explore state
comes within two steps, with `∑ sc` raised by one. -/
theorem DInv.step (hinj : Function.Injective idf) {h : Fin n} {j : ℕ} {w : Fin n}
    {s : IDDFS.St} {rest : List (Fin n)} {V : Finset (Fin n)} {sc : Fin n → ℕ}
    (hI : DInv G idf x h j w s rest V sc) (hnf : ¬ DFin G (w, s)) :
    ∃ j' w' s' rest' V' sc', j < j' ∧ j' ≤ j + 2 ∧ DInv G idf x h j' w' s' rest' V' sc' ∧
      ∑ v, sc' v = ∑ v, sc v + 1 := by
  have hc := hI.hc
  have Iset := hI.nset
  have Imd := hI.md
  have hwV : w ∈ V := hI.stV w (by simp)
  have hwr : w ∉ rest := (List.nodup_cons.1 hI.nodup).1
  by_cases hn : s.nx < G.degree w
  · ---------------- probe the port `nx`
    obtain ⟨u, hu⟩ : ∃ u, nb G w s.nx = u := ⟨_, rfl⟩
    have hback := nb_back G w hn
    rw [hu] at hback
    have hrr : rv G u (rv G w s.nx) = s.nx := by rw [← hu]; exact rv_rv G w hn
    obtain ⟨s1, hs1⟩ : ∃ s1 : IDDFS.St,
        s1 = { IDDFS.flip s with md := false, rp := some (rv G w s.nx), nx := s.nx + 1 } :=
      ⟨_, rfl⟩
    have e1 : s1.set = s.set ∧ s1.md = false ∧ s1.rp = some (rv G w s.nx) ∧
        s1.nx = s.nx + 1 ∧ s1.vis = s.vis ∧ s1.stk = s.stk := by
      subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨s1set, s1md, s1rp, s1nx, s1vis, s1stk⟩ := e1
    have s1set' : s1.set = false := s1set.trans Iset
    have hc1 : dc G idf x h (j + 1) = (u, s1) := by
      rw [hs1, dc_succ, hc, dstep_eq, dRule_probe G idf x Iset Imd hn]
      simp only [mv, hu]
    have hj2 : j + 2 = (j + 1) + 1 := rfl
    have early2 : ∀ i, i < j + 2 → ¬ DFin G (dc G idf x h i) := by
      intro i hi
      rcases Nat.lt_or_ge i j with hij | hij
      · exact hI.early i hij
      · by_cases hij2 : i = j
        · rw [hij2, hc]; exact hnf
        · rw [show i = j + 1 by omega, hc1]; exact not_fin_of_md G s1md
    cases hb : s.vis.testBit (idf u)
    case true =>
      ---------------- a visited node: come back
      have huV : u ∈ V := (hI.vis u).1 hb
      obtain ⟨s2, hs2⟩ : ∃ s2 : IDDFS.St, s2 = { IDDFS.flip s1 with md := true } := ⟨_, rfl⟩
      have e2 : s2.set = s.set ∧ s2.md = true ∧ s2.nx = s.nx + 1 ∧ s2.vis = s.vis ∧
          s2.stk = s.stk := by
        subst hs2; exact ⟨s1set, rfl, s1nx, s1vis, s1stk⟩
      have hc2 : dc G idf x h (j + 2) = (w, s2) := by
        rw [hs2, hj2, dc_succ, hc1, dstep_eq,
          dRule_back G idf x s1set' s1md (by rw [s1vis]; exact hb) s1rp]
        simp only [mv, hback.1]
      refine ⟨j + 2, w, s2, rest, V, Function.update sc w (s.nx + 1), by omega, le_rfl, ?_,
        by rw [← hI.hsc]; exact sum_update_succ sc w⟩
      refine
        { hc := hc2
          nset := e2.1.trans Iset
          md := e2.2.1
          vis := by intro v; rw [e2.2.2.2.1]; exact hI.vis v
          root := hI.root
          chain := by
            rw [e2.2.2.2.2]
            refine chain_mono le_rfl _ _ hI.chain (fun v hv => ?_)
            simp only [List.tail_cons] at hv
            rw [Function.update_of_ne (by rintro rfl; exact hwr hv)]
          nodup := hI.nodup
          stV := hI.stV
          hsc := by rw [Function.update_self, e2.2.2.1]
          hnx := by rw [e2.2.2.1]; omega
          hscan := by
            rw [e2.2.2.1]; intro q hq
            rcases Nat.lt_or_ge q s.nx with hq' | hq'
            · exact hI.hscan q hq'
            · rw [show q = s.nx by omega, hu]; exact huV
          closed := by
            intro v hv hvs
            rw [Function.update_of_ne (by rintro rfl; exact hvs (by simp))]
            exact hI.closed v hv hvs
          off := by
            intro v hv
            rw [Function.update_of_ne (by rintro rfl; exact hv hwV)]
            exact hI.off v hv
          wopen := ?_
          wclosed := ?_
          early := early2 }
      · intro u' hu'
        obtain ⟨a0, ha0, hpa0, hq⟩ := hI.wopen u' hu'
        refine ⟨a0, by omega, hpa0, fun q hq1 hq2 => ?_⟩
        by_cases hw' : u' = w
        · rw [hw', Function.update_self] at hq1
          rcases Nat.lt_or_ge q s.nx with hq' | hq'
          · obtain ⟨c, hc1', hc2', hc3'⟩ := hq q (by rw [hw', hI.hsc]; exact hq') hq2
            exact ⟨c, hc1', by omega, hc3'⟩
          · refine ⟨j + 1, by omega, by omega, ?_⟩
            rw [hw', show q = s.nx by omega, hu]
            exact congrArg Prod.fst hc1
        · rw [Function.update_of_ne hw'] at hq1
          obtain ⟨c, hc1', hc2', hc3'⟩ := hq q hq1 hq2
          exact ⟨c, hc1', by omega, hc3'⟩
      · intro v hv hvs
        obtain ⟨a0, a1, h01, h1j, hp0, hp1, hq⟩ := hI.wclosed v hv hvs
        exact ⟨a0, a1, h01, by omega, hp0, hp1, hq⟩
    case false =>
      ---------------- a new node: push it
      have huV : u ∉ V := fun h' => by
        rw [(hI.vis u).2 h'] at hb; exact absurd hb (by decide)
      have hwu : w ≠ u := by rintro rfl; exact huV hwV
      have hust : u ∉ w :: rest := fun h' => huV (hI.stV u h')
      obtain ⟨s2, hs2⟩ : ∃ s2 : IDDFS.St, s2 = IDDFS.newRec s1 (idf u) := ⟨_, rfl⟩
      have e2 : s2.set = s1.set ∧ s2.md = true ∧ s2.nx = 0 ∧ s2.vis = s1.vis ||| 2 ^ idf u ∧
          s2.stk = IDDFS.push s1.rp s1.stk := by
        subst hs2; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      have s2stk : s2.stk = rv G w s.nx :: s.stk := by
        simp only [e2.2.2.2.2, s1rp, s1stk, IDDFS.push]
      have hc2 : dc G idf x h (j + 2) = (u, s2) := by
        rw [hs2, hj2, dc_succ, hc1, dstep_eq,
          dRule_new G idf x s1set' s1md (by rw [s1vis]; exact hb)]
        rfl
      have hscu : Function.update sc w (s.nx + 1) u = 0 := by
        rw [Function.update_of_ne (Ne.symm hwu)]; exact hI.off u huV
      have hrb := hback.2
      refine ⟨j + 2, u, s2, w :: rest, insert u V, Function.update sc w (s.nx + 1), by omega,
        le_rfl, ?_, by rw [← hI.hsc]; exact sum_update_succ sc w⟩
      refine
        { hc := hc2
          nset := e2.1.trans s1set'
          md := e2.2.1
          vis := by
            intro v
            rw [e2.2.2.2.1, testBit_or_pow, s1vis]
            simp only [Bool.or_eq_true, decide_eq_true_eq, Finset.mem_insert]
            rw [hI.vis v]
            constructor
            · rintro (h1 | h1)
              · exact Or.inr h1
              · exact Or.inl (hinj h1).symm
            · rintro (h1 | h1)
              · exact Or.inr (by rw [h1])
              · exact Or.inl h1
          root := by
            obtain ⟨l, hl⟩ := hI.root
            exact ⟨u :: l, by rw [hl, List.cons_append]⟩
          chain := by
            rw [s2stk]
            refine ⟨hrb, hback.1, ?_, ?_, ?_⟩
            · rw [Function.update_self, hrr]
            · intro q hq
              rw [hrr] at hq
              rcases Nat.lt_or_ge q s.nx with hq' | hq'
              · exact Finset.mem_insert_of_mem (hI.hscan q hq')
              · rw [show q = s.nx by omega, hu]; exact Finset.mem_insert_self _ _
            · refine chain_mono (Finset.subset_insert _ _) _ _ hI.chain (fun v hv => ?_)
              simp only [List.tail_cons] at hv
              rw [Function.update_of_ne (by rintro rfl; exact hwr hv)]
          nodup := List.nodup_cons.2 ⟨hust, hI.nodup⟩
          stV := by
            intro v hv
            rcases List.mem_cons.1 hv with hvu | hv
            · rw [hvu]; exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (hI.stV v hv)
          hsc := by rw [e2.2.2.1]; exact hscu
          hnx := by rw [e2.2.2.1]; exact Nat.zero_le _
          hscan := by rw [e2.2.2.1]; intro q hq; exact absurd hq (Nat.not_lt_zero _)
          closed := by
            intro v hv hvs'
            have hvu : v ≠ u := by rintro rfl; exact hvs' (by simp)
            have hvw : v ≠ w := by rintro rfl; exact hvs' (by simp)
            have hvV : v ∈ V := (Finset.mem_insert.1 hv).resolve_left hvu
            have hvst : v ∉ w :: rest := fun h' => hvs' (List.mem_cons_of_mem _ h')
            rw [Function.update_of_ne hvw]
            obtain ⟨c1, c2⟩ := hI.closed v hvV hvst
            exact ⟨c1, fun q hq => Finset.mem_insert_of_mem (c2 q hq)⟩
          off := by
            intro v hv
            have hvV : v ∉ V := fun h' => hv (Finset.mem_insert_of_mem h')
            have hvw : v ≠ w := by rintro rfl; exact hvV hwV
            rw [Function.update_of_ne hvw]; exact hI.off v hvV
          wopen := ?_
          wclosed := ?_
          early := early2 }
      · intro u' hu'
        rcases Finset.mem_insert.1 hu' with hu'u | hu'
        · refine ⟨j + 2, le_rfl, ?_, fun q hq1 _ => ?_⟩
          · rw [hu'u]; exact congrArg Prod.fst hc2
          · rw [hu'u, hscu] at hq1; exact absurd hq1 (Nat.not_lt_zero _)
        obtain ⟨a0, ha0, hpa0, hq⟩ := hI.wopen u' hu'
        refine ⟨a0, by omega, hpa0, fun q hq1 hq2 => ?_⟩
        by_cases hw' : u' = w
        · rw [hw', Function.update_self] at hq1
          rcases Nat.lt_or_ge q s.nx with hq' | hq'
          · obtain ⟨c, hc1', hc2', hc3'⟩ := hq q (by rw [hw', hI.hsc]; exact hq') hq2
            exact ⟨c, hc1', by omega, hc3'⟩
          · refine ⟨j + 1, by omega, by omega, ?_⟩
            rw [hw', show q = s.nx by omega, hu]
            exact congrArg Prod.fst hc1
        · rw [Function.update_of_ne hw'] at hq1
          obtain ⟨c, hc1', hc2', hc3'⟩ := hq q hq1 hq2
          exact ⟨c, hc1', by omega, hc3'⟩
      · intro v hv hvs
        have hvu : v ≠ u := by rintro rfl; exact hvs (by simp)
        have hvV : v ∈ V := (Finset.mem_insert.1 hv).resolve_left hvu
        have hvst : v ∉ w :: rest := fun h' => hvs (List.mem_cons_of_mem _ h')
        obtain ⟨a0, a1, h01, h1j, hp0, hp1, hq⟩ := hI.wclosed v hvV hvst
        exact ⟨a0, a1, h01, by omega, hp0, hp1, hq⟩
  · ---------------- the head is scanned
    have hnxd : s.nx = G.degree w := le_antisymm hI.hnx (not_lt.1 hn)
    rcases hst : s.stk with _ | ⟨p, ps⟩
    · exact absurd (show DFin G (w, s) by simp [DFin, finished, Imd, hn, hst]) hnf
    · -- pop
      have hch := hI.chain
      rw [hst] at hch
      obtain ⟨g, rest', rfl⟩ : ∃ g rest', rest = g :: rest' := by
        cases rest with
        | nil => simp [Chain] at hch
        | cons g rest' => exact ⟨g, rest', rfl⟩
      obtain ⟨c1, c2, c3, c4, c5⟩ := hch
      obtain ⟨s1, hs1⟩ : ∃ s1 : IDDFS.St,
          s1 = { IDDFS.flip s with stk := ps, nx := rv G w p + 1 } := ⟨_, rfl⟩
      have e1 : s1.set = s.set ∧ s1.md = s.md ∧ s1.vis = s.vis ∧ s1.stk = ps ∧
          s1.nx = rv G w p + 1 := by
        subst hs1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      have hc1 : dc G idf x h (j + 1) = (g, s1) := by
        rw [hs1, dc_succ, hc, dstep_eq, dRule_pop G idf x Iset Imd hn hst]
        simp only [mv, c2]
      have hwg : w ∉ g :: rest' := (List.nodup_cons.1 hI.nodup).1
      have hgw : g ≠ w := by rintro rfl; exact hwg (by simp)
      have hrv : rv G w p < G.degree g := by
        have := (nb_back G w c1).2; rw [c2] at this; exact this
      refine ⟨j + 1, g, s1, rest', V, Function.update sc w (G.degree w + 1), by omega, by omega,
        ?_, by rw [← hnxd, ← hI.hsc]; exact sum_update_succ sc w⟩
      refine
        { hc := hc1
          nset := e1.1.trans Iset
          md := e1.2.1.trans Imd
          vis := by intro v; rw [e1.2.2.1]; exact hI.vis v
          root := by
            obtain ⟨l, hl⟩ := hI.root
            cases l with
            | nil => simp at hl
            | cons a l' =>
              rw [List.cons_append] at hl
              exact ⟨l', (List.cons.inj hl).2⟩
          chain := by
            rw [e1.2.2.2.1]
            refine chain_mono le_rfl _ _ c5 (fun v hv => ?_)
            simp only [List.tail_cons] at hv
            rw [Function.update_of_ne (by rintro rfl; exact hwg (by simp [hv]))]
          nodup := (List.nodup_cons.1 hI.nodup).2
          stV := fun v hv => hI.stV v (List.mem_cons_of_mem _ hv)
          hsc := by rw [Function.update_of_ne hgw, c3, e1.2.2.2.2]
          hnx := by rw [e1.2.2.2.2]; omega
          hscan := by
            rw [e1.2.2.2.2]; intro q hq; exact c4 q (by omega)
          closed := by
            intro v hv hvs'
            by_cases hvw : v = w
            · rw [hvw, Function.update_self]
              exact ⟨rfl, fun q hq => hI.hscan q (by omega)⟩
            · rw [Function.update_of_ne hvw]
              exact hI.closed v hv (by simpa [hvw] using hvs')
          off := by
            intro v hv
            rw [Function.update_of_ne (by rintro rfl; exact hv hwV)]; exact hI.off v hv
          wopen := ?_
          wclosed := ?_
          early := ?_ }
      · intro u' hu'
        obtain ⟨a0, ha0, hpa0, hq⟩ := hI.wopen u' hu'
        refine ⟨a0, by omega, hpa0, fun q hq1 hq2 => ?_⟩
        have hq1' : q < sc u' := by
          by_cases hw' : u' = w
          · rw [hw', hI.hsc, hnxd]; rw [hw'] at hq2; exact hq2
          · rwa [Function.update_of_ne hw'] at hq1
        obtain ⟨c, hc1', hc2', hc3'⟩ := hq q hq1' hq2
        exact ⟨c, hc1', by omega, hc3'⟩
      · intro v hv hvs'
        by_cases hvw : v = w
        · obtain ⟨a0, ha0, hpa0, hq⟩ := hI.wopen v hv
          refine ⟨a0, j, ha0, by omega, hpa0, by rw [hvw]; exact congrArg Prod.fst hc,
            fun q hq2 => ?_⟩
          exact hq q (by rw [hvw, hI.hsc, hnxd]; rw [hvw] at hq2; exact hq2) hq2
        · obtain ⟨a0, a1, h01, h1j, hp0, hp1, hq⟩ :=
            hI.wclosed v hv (by simpa [hvw] using hvs')
          exact ⟨a0, a1, h01, by omega, hp0, hp1, hq⟩
      · intro i hi
        rcases Nat.lt_or_ge i j with hij | hij
        · exact hI.early i hij
        · rw [show i = j by omega, hc]; exact hnf

/-- Either the walk is finished at an explore state within `2 N` steps, or the invariant holds at
some step `j ≤ 2 N` with `∑ sc ≥ N`. -/
theorem dreach (hinj : Function.Injective idf) (h : Fin n) (hx : idf h = x) : ∀ N : ℕ,
    (∃ J w s rest V sc, J ≤ 2 * N ∧ DInv G idf x h J w s rest V sc ∧ DFin G (w, s)) ∨
    (∃ j w s rest V sc, j ≤ 2 * N ∧ DInv G idf x h j w s rest V sc ∧ N ≤ ∑ v, sc v) := by
  intro N
  induction N with
  | zero =>
    by_cases hf : DFin G (h, ({ md := true, vis := 2 ^ x } : IDDFS.St))
    · exact Or.inl ⟨0, _, _, _, _, _, Nat.zero_le _, dinit G idf x hinj h hx, hf⟩
    · exact Or.inr ⟨0, _, _, _, _, _, Nat.zero_le _, dinit G idf x hinj h hx, Nat.zero_le _⟩
  | succ N ih =>
    rcases ih with ⟨J, w, s, rest, V, sc, hJ, hI, hf⟩ | ⟨j, w, s, rest, V, sc, hj, hI, hN⟩
    · exact Or.inl ⟨J, w, s, rest, V, sc, by omega, hI, hf⟩
    · by_cases hf : DFin G (w, s)
      · exact Or.inl ⟨j, w, s, rest, V, sc, by omega, hI, hf⟩
      · obtain ⟨j', w', s', rest', V', sc', h1, h2, hI', hsum⟩ := DInv.step G idf x hinj hI hf
        exact Or.inr ⟨j', w', s', rest', V', sc', by omega, hI', by omega⟩

/-- **The DFS of one walker on a connected graph**: it is finished at its home `h` after
`J ≤ 2 (∑_v (deg v + 1) + 1)` steps and not before, and every node `v` has a window
`a0 ≤ a1 ≤ J`: the walker is on `v` at `a0` and at `a1`, and on every neighbour of `v` at some
step in between. -/
theorem dfs_run (hinj : Function.Injective idf)
    (hconn : ∀ u v, Relation.ReflTransGen (PAdj G) u v) (h : Fin n) (hx : idf h = x) :
    ∃ J, J ≤ 2 * (∑ v, (G.degree v + 1) + 1) ∧ DFin G (dc G idf x h J) ∧
      (dc G idf x h J).1 = h ∧ (∀ i, i < J → ¬ DFin G (dc G idf x h i)) ∧
      ∀ v, ∃ a0 a1, a0 ≤ a1 ∧ a1 ≤ J ∧ (dc G idf x h a0).1 = v ∧ (dc G idf x h a1).1 = v ∧
        ∀ q, q < G.degree v → ∃ c, a0 ≤ c ∧ c ≤ a1 ∧ (dc G idf x h c).1 = nb G v q := by
  rcases dreach G idf x hinj h hx (∑ v, (G.degree v + 1) + 1) with
    ⟨J, w, s, rest, V, sc, hJ, hI, hf⟩ | ⟨j, w, s, rest, V, sc, -, hI, hN⟩
  swap
  · have := DInv.sum_le G idf x hI; omega
  have hstk : s.stk = [] := by
    cases hs : s.stk with
    | nil => rfl
    | cons p ps => exfalso; simp [DFin, finished, hs] at hf
  have hnx : ¬ s.nx < G.degree w := by
    intro hlt; simp [DFin, finished, hlt] at hf
  have hrest : rest = [] := by
    have hch := hI.chain
    rw [hstk] at hch
    cases rest with
    | nil => rfl
    | cons g r => simp [Chain] at hch
  subst hrest
  have hwh : w = h := by
    obtain ⟨l, hl⟩ := hI.root
    cases l with
    | nil => simpa using hl
    | cons a l' =>
      have := congrArg List.length hl
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      omega
  have hcl : ∀ v ∈ V, ∀ q, q < G.degree v → nb G v q ∈ V := by
    intro v hv q hq
    by_cases hvw : v = w
    · rw [hvw] at hq ⊢; exact hI.hscan q (by omega)
    · exact (hI.closed v hv (by simpa using hvw)).2 q hq
  have hall : ∀ z, z ∈ V := by
    intro z
    have hr := hconn w z
    induction hr with
    | refl => exact hI.stV w (by simp)
    | tail _ hbc ih =>
      obtain ⟨q, hq, hqe⟩ := padj_nb hbc
      rw [← hqe]; exact hcl _ ih q hq
  refine ⟨J, by omega, ?_, ?_, hI.early, fun v => ?_⟩
  · rw [hI.hc]; exact hf
  · rw [hI.hc]; exact hwh
  · by_cases hvw : v = w
    · obtain ⟨a0, ha0, hpa0, hq⟩ := hI.wopen v (hall v)
      refine ⟨a0, J, ha0, le_rfl, hpa0, by rw [hvw]; exact congrArg Prod.fst hI.hc,
        fun q hq2 => ?_⟩
      exact hq q (by rw [hvw, hI.hsc]; rw [hvw] at hq2; omega) hq2
    · exact hI.wclosed v (hall v) (by simpa using hvw)

end DFS

end MobilityMatters.Survey.LeaderElectionAgents.K24

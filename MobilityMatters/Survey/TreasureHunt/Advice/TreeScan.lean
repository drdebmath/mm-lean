module

public import MobilityMatters.Survey.TreasureHunt.Advice.TreeRetain

@[expose] public section

/-!
# A bounded depth-first walk through the retained tree

Part of the shared coloring proof for hub task #3180.

The walk `scanWalker D test` replays the program `scanGo` (`AdviceDfs.progWalker`).  At a node
of depth `k < D` it tries, in increasing order, every port `p` below the degree with
`test k p = true` other than the port it arrived by, runs the same search one level deeper at the
neighbour, and comes back by the reverse port (`AdviceDfs.back`).  In a tree every such neighbour
is a child (`IsTree.dist_eq_dist_add_one_of_adj` and `Coordinates.onlyParent`), and a child's
address extends its parent's by the port (`Coordinates.step`).  Writing `F_v` for the retained
nodes strictly below `v` whose address extends `v`'s (`below`), the children's sets plus the
children themselves are disjoint pieces of `F_v`, told apart by the coordinate `depth v`
(`anc_child`, built from `Coordinates.parent` and `Coordinates.unique`).  So the tour from `v`
returns to `v` after at most `2 |F_v|` moves and enters every node of `F_v` (`go_spec`, with the
port loop `loop_spec`).  From the hunter, the treasure is in `F_root` (or is the root), and
`F_root` lies in any set containing the retained nodes; `AdviceDfs.progWalker_run` turns the
finite trace into `Hits`.

| Source | Lean | Status |
|---|---|---|
| [Miller2015Tradeoffs] Thm 4.1 p.14, alternative argument | `scan_tree` | PROVED |
| the port loop and the recursive tour | `loop_spec`, `go_spec` | PROVED |
| the child of `v` towards a node below it | `anc_child` | PROVED |
-/

namespace MobilityMatters.Survey.TreasureHunt.AdviceTreeCore

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.TreasureHunt.Models
open MobilityMatters.Survey.TreasureHunt.AdviceWalk

/-- The port loop: for each listed port, go there, run `child` (given the reverse port), and
come back. -/
def scanLoop {D : ℕ} (child : ℕ → AdviceDfs.Obs → AdviceDfs.Prog D AdviceDfs.Dat)
    (o : AdviceDfs.Obs) : List ℕ → AdviceDfs.Prog D AdviceDfs.Dat
  | [] => .ret ([], [])
  | p :: ps =>
    if h : p < D then
      .move ⟨p, h⟩ fun o' => (child (o.2.2.getD p 0) o').bind fun _ =>
        AdviceDfs.back (o.2.2.getD p 0) (scanLoop child o ps)
    else scanLoop child o ps

/-- The search with `f` levels left, at depth `k`, arrived by the port `r` (`none` at the
hunter's node). -/
def scanGo (D : ℕ) (test : ℕ → ℕ → Bool) :
    ℕ → ℕ → Option ℕ → AdviceDfs.Obs → AdviceDfs.Prog D AdviceDfs.Dat
  | 0, _, _, _ => .ret ([], [])
  | f + 1, k, r, o =>
    scanLoop (fun r' o' => scanGo D test f (k + 1) (some r') o') o
      ((List.range o.2.1).filter fun p => test k p && decide (r ≠ some p))

/-- The walker: the search of `D` levels from the hunter. -/
def scanWalker (D : ℕ) (test : ℕ → ℕ → Bool) : Walker :=
  AdviceDfs.progWalker fun D' o => scanGo D' test D 0 none o

/-- The node `x` lies strictly below `v` (its address extends `v`'s) and is retained. -/
noncomputable def below (w : GraphAgentInstance) (a : Coordinates w) (D : ℕ)
    (test : ℕ → ℕ → Bool) (v : Fin w.n) : Finset (Fin w.n) := by
  classical
  exact Finset.univ.filter fun x => Retained w a D test x ∧ depth w v < depth w x ∧
    ∀ i < depth w v, a.port x i = a.port v i

/-- Characterisation of `below w a D test v`: a node `x` of the instance lies strictly below the
retained node `v` exactly when `x` is itself retained at budget `D`, its depth is greater than the
depth of `v`, and its address agrees with the address of `v` on the first `depth w v` coordinates,
that is `v` is an ancestor of `x` and the address of `x` extends the address of `v`
(`Coordinates.parent`, `Coordinates.step`). No hypothesis is needed beyond the definition: `below`
filters the whole node set, the strict depth condition keeps `v` out of its own set, and the
prefix condition is vacuous at the hunter node (`depth w v = 0`). Role: the only way this file
unfolds `below`. `go_spec` reads retention, depth and the agreeing prefix off a member with `.1`
and builds members with `.2` out of the pieces `T p` of the children of `v` (retained, deeper by
`step`); `scan_tree` uses `.1` to put `below (src w)` inside any set of retained nodes and `.2`
for the treasure, whose address agrees with the root address trivially. -/
theorem mem_below {w : GraphAgentInstance} {a : Coordinates w} {D : ℕ} {test : ℕ → ℕ → Bool}
    {v x : Fin w.n} : x ∈ below w a D test v ↔ Retained w a D test x ∧ depth w v < depth w x ∧
    ∀ i < depth w v, a.port x i = a.port v i := by
  classical
  unfold below
  simp

/-- An ancestor at every smaller depth, agreeing with the address. -/
theorem anc_exists {w : GraphAgentInstance} (a : Coordinates w) (j : ℕ) :
    ∀ m (x : Fin w.n), depth w x = j + m →
      ∃ c, depth w c = j ∧ ∀ i < j, a.port c i = a.port x i := by
  intro m
  induction m with
  | zero => intro x hx; exact ⟨x, hx, fun _ _ => rfl⟩
  | succ m ih =>
    intro x hx
    obtain ⟨u, p, hp, hnb, hd⟩ := a.parent x (by omega)
    have hst := (a.step u p hp (by rw [hnb]; exact hd)).1
    rw [hnb] at hst
    obtain ⟨c, hc, hcp⟩ := ih u (by omega)
    exact ⟨c, hc, fun i hi => (hcp i hi).trans (hst i (by omega)).symm⟩

/-- The child of `v` towards a node `x` below it: the port `port x (depth v)`. -/
theorem anc_child {w : GraphAgentInstance} (a : Coordinates w) (v x : Fin w.n)
    (hx : depth w v < depth w x) (hpre : ∀ i < depth w v, a.port x i = a.port v i) :
    ∃ p : Fin w.D, p.val < w.G.degree v ∧ depth w (w.G.nbr v p) = depth w v + 1 ∧
      a.port x (depth w v) = p.val ∧
      ∀ i < depth w v + 1, a.port (w.G.nbr v p) i = a.port x i := by
  obtain ⟨c, hc, hcp⟩ := anc_exists a (depth w v + 1) (depth w x - (depth w v + 1)) x (by omega)
  obtain ⟨u, p, hp, hnb, hd⟩ := a.parent c (by omega)
  have hst := a.step u p hp (by rw [hnb]; exact hd)
  rw [hnb] at hst
  have huv : u = v := a.unique u v (by omega) fun i hi => by
    rw [← hst.1 i hi, hcp i (by omega), hpre i (by omega)]
  subst huv
  refine ⟨p, hp, by rw [hnb]; omega, ?_, by rw [hnb]; exact hcp⟩
  rw [← hcp (depth w u) (by omega)]
  exact hst.2

/-- The port loop: it returns to `v`, costs twice the size of the pieces, and enters every
node of the pieces of its ports. -/
theorem loop_spec {w : GraphAgentInstance} (v : Fin w.n)
    (child : ℕ → AdviceDfs.Obs → AdviceDfs.Prog w.D AdviceDfs.Dat) (T : ℕ → Finset (Fin w.n))
    (hT : ∀ p q, p ≠ q → Disjoint (T p) (T q)) :
    ∀ ps : List ℕ, ps.Nodup → (∀ p ∈ ps, p < w.G.degree v) →
    (∀ p ∈ ps, ∀ hp : p < w.D, ∃ dd π,
      AdviceDfs.exec w (child (w.G.rev v ⟨p, hp⟩).val (AdviceDfs.obsAt w (w.G.nbr v ⟨p, hp⟩)))
        (w.G.nbr v ⟨p, hp⟩) = (dd, w.G.nbr v ⟨p, hp⟩, π) ∧
      π.length + 2 ≤ 2 * (T p).card ∧ ∀ x ∈ T p, x = w.G.nbr v ⟨p, hp⟩ ∨ x ∈ π) →
    ∃ dd π, AdviceDfs.exec w (scanLoop child (AdviceDfs.obsAt w v) ps) v = (dd, v, π) ∧
      π.length ≤ 2 * (ps.toFinset.biUnion T).card ∧ ∀ p ∈ ps, ∀ x ∈ T p, x ∈ π := by
  classical
  intro ps
  induction ps with
  | nil =>
    intro _ _ _
    exact ⟨_, [], rfl, by simp, by simp⟩
  | cons p ps ih =>
    intro hnd hdeg hch
    rw [List.nodup_cons] at hnd
    have hpdeg := hdeg p List.mem_cons_self
    have hpD : p < w.D := lt_of_lt_of_le hpdeg (w.G.degree_le v)
    obtain ⟨dd2, π2, hex2, hl2, hc2⟩ := ih hnd.2 (fun q hq => hdeg q (List.mem_cons_of_mem _ hq))
      (fun q hq => hch q (List.mem_cons_of_mem _ hq))
    obtain ⟨dd1, π1, hex1, hl1, hc1⟩ := hch p List.mem_cons_self hpD
    have hback := AdviceDfs.exec_back w v ⟨p, hpD⟩ hpdeg _ hex2
    have hbind := AdviceDfs.exec_bind
      (g := fun _ => AdviceDfs.back (w.G.rev v ⟨p, hpD⟩).val
        (scanLoop child (AdviceDfs.obsAt w v) ps)) hex1 hback
    have hw : walkTo w v (some ⟨p, hpD⟩) = w.G.nbr v ⟨p, hpD⟩ := by
      simp only [walkTo]
      exact ite_eq_left hpdeg
    have hex : AdviceDfs.exec w (scanLoop child (AdviceDfs.obsAt w v) (p :: ps)) v =
        (dd2, v, w.G.nbr v ⟨p, hpD⟩ :: (π1 ++ v :: π2)) := by
      unfold scanLoop
      rw [dite_eq_left hpD, AdviceDfs.exec_move, hw, AdviceDfs.getD_rev w v p hpD hpdeg, hbind]
    refine ⟨dd2, _, hex, ?_, ?_⟩
    · have hdis : Disjoint (T p) (ps.toFinset.biUnion T) := by
        rw [Finset.disjoint_biUnion_right]
        intro q hq
        exact hT p q fun h => hnd.1 (h ▸ List.mem_toFinset.1 hq)
      rw [List.toFinset_cons, Finset.biUnion_insert, Finset.card_union_of_disjoint hdis]
      simp only [List.length_cons, List.length_append]
      omega
    · intro q hq x hx
      rcases List.mem_cons.1 hq with rfl | hq
      · rcases hc1 x hx with h | h
        · rw [h]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_append_left _ h)
      · exact List.mem_cons_of_mem _ (List.mem_append_right _
          (List.mem_cons_of_mem _ (hc2 q hq x hx)))

/-- How the search arrived at `v`: from no port at the hunter's node, else by a port leading to
the parent. -/
def ParentOk (w : GraphAgentInstance) (v : Fin w.n) (r : Option ℕ) : Prop :=
  (depth w v = 0 ∧ r = none) ∨
    ∃ q : Fin w.D, q.val < w.G.degree v ∧ r = some q.val ∧ depth w (w.G.nbr v q) + 1 = depth w v

/-- **The tour** from a retained node `v` of depth `k` with `f = D - k` levels left returns to
`v` after at most `2 |below v|` moves and enters every node below `v`. -/
theorem go_spec {w : GraphAgentInstance} (a : Coordinates w) (ht : w.H.IsTree) (D : ℕ)
    (test : ℕ → ℕ → Bool) :
    ∀ f (v : Fin w.n) (k : ℕ) (r : Option ℕ), depth w v = k → k + f = D →
      Retained w a D test v → ParentOk w v r →
      ∃ dd π, AdviceDfs.exec w (scanGo w.D test f k r (AdviceDfs.obsAt w v)) v = (dd, v, π) ∧
        π.length ≤ 2 * (below w a D test v).card ∧ ∀ x ∈ below w a D test v, x ∈ π := by
  classical
  intro f
  induction f with
  | zero =>
    intro v k r hk hkD _ _
    refine ⟨_, [], rfl, by simp, fun x hx => ?_⟩
    obtain ⟨⟨hxD, _⟩, hx2, _⟩ := mem_below.1 hx
    omega
  | succ f ih =>
    intro v k r hk hkD hret hpar
    let ps := (List.range (AdviceDfs.obsAt w v).2.1).filter
      fun p => test k p && decide (r ≠ some p)
    let T : ℕ → Finset (Fin w.n) := fun p => Finset.univ.filter fun x =>
      Retained w a D test x ∧ k < depth w x ∧ (∀ i < k, a.port x i = a.port v i) ∧
        a.port x k = p
    have hdegv : (AdviceDfs.obsAt w v).2.1 = w.G.degree v := rfl
    have hmemps : ∀ p, p ∈ ps ↔ p < w.G.degree v ∧ test k p = true ∧ r ≠ some p := by
      intro p
      simp [ps, hdegv]
    have hT : ∀ p q, p ≠ q → Disjoint (T p) (T q) := by
      intro p q hpq
      rw [Finset.disjoint_left]
      intro x hxp hxq
      simp only [T, Finset.mem_filter] at hxp hxq
      exact hpq (hxp.2.2.2.2.symm.trans hxq.2.2.2.2)
    -- a listed port leads to a child
    have hchild : ∀ p ∈ ps, ∀ hp : p < w.D, depth w (w.G.nbr v ⟨p, hp⟩) = k + 1 := by
      intro p hps hp
      obtain ⟨hpd, _, hrp⟩ := (hmemps p).1 hps
      have hadj : w.H.Adj v (w.G.nbr v ⟨p, hp⟩) := (w.compat _ _).2 ⟨_, hpd, rfl⟩
      rcases ht.dist_eq_dist_add_one_of_adj (AdviceDfs.src w) hadj with h | h
      · exfalso
        have h' : depth w v = depth w (w.G.nbr v ⟨p, hp⟩) + 1 := h
        rcases hpar with ⟨h0, _⟩ | ⟨q, hq, hrq, hdq⟩
        · omega
        · have hadj2 : w.H.Adj (w.G.nbr v q) v :=
            ((w.compat _ _).2 ⟨q, hq, rfl⟩).symm
          have heq := a.onlyParent _ _ _ hadj.symm hadj2 h' hdq.symm
          have hpq : (⟨p, hp⟩ : Fin w.D) = q := by
            by_contra hne
            exact w.G.nbr_inj v _ _ hpd hq hne heq
          exact hrp (hrq.trans (by rw [← hpq]))
      · have h' : depth w (w.G.nbr v ⟨p, hp⟩) = depth w v + 1 := h
        omega
    have hloop := loop_spec v (fun r' o' => scanGo w.D test f (k + 1) (some r') o') T hT ps
      (List.nodup_range.filter _) (fun p hp => ((hmemps p).1 hp).1) (by
        intro p hps hp
        obtain ⟨hpd, htp, _⟩ := (hmemps p).1 hps
        have hdu := hchild p hps hp
        set u := w.G.nbr v ⟨p, hp⟩ with hu
        have hst := a.step v ⟨p, hp⟩ hpd (by rw [← hu, hdu, hk])
        rw [← hu, hk] at hst
        have hretu : Retained w a D test u := by
          refine ⟨by omega, fun i hi => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 (show i < k + 1 by omega) with hi' | rfl
          · rw [hst.1 i hi']
            exact hret.2 i (by omega)
          · rw [hst.2]; exact htp
        have hparu : ParentOk w u (some (w.G.rev v ⟨p, hp⟩).val) := by
          refine Or.inr ⟨w.G.rev v ⟨p, hp⟩, w.G.rev_valid v _ hpd, rfl, ?_⟩
          rw [w.G.rev_spec v _ hpd]
          omega
        obtain ⟨dd, π, hex, hl, hc⟩ := ih u (k + 1) _ hdu (by omega) hretu hparu
        refine ⟨dd, π, hex, ?_, ?_⟩
        · have hsub : insert u (below w a D test u) ⊆ T p := by
            intro x hx
            simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
            rcases Finset.mem_insert.1 hx with rfl | hx
            · exact ⟨hretu, by omega, hst.1, hst.2⟩
            · obtain ⟨hrx, hdx, hpx⟩ := mem_below.1 hx
              rw [hdu] at hdx hpx
              exact ⟨hrx, by omega, fun i hi => (hpx i (by omega)).trans (hst.1 i hi),
                (hpx k (by omega)).trans hst.2⟩
          have hnot : u ∉ below w a D test u := fun h => by
            have := (mem_below.1 h).2.1; omega
          have := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem hnot] at this
          omega
        · intro x hx
          simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx
          obtain ⟨hrx, hkx, hpx, hpk⟩ := hx
          obtain ⟨p', hp'd, hp'u, hxp', hpre'⟩ := anc_child a v x (by omega) (by rw [hk]; exact hpx)
          rw [hk] at hxp' hpre' hp'u
          have hpp : p' = ⟨p, hp⟩ := Fin.ext (hxp'.symm.trans hpk)
          subst hpp
          by_cases hdx : depth w x = k + 1
          · left
            exact a.unique x u (by omega) fun i hi => (hpre' i (by omega)).symm
          · right
            exact hc x (mem_below.2 ⟨hrx, by omega, fun i hi => (hpre' i (by omega)).symm⟩))
    obtain ⟨dd, π, hex, hl, hc⟩ := hloop
    refine ⟨dd, π, hex, ?_, ?_⟩
    · refine hl.trans (Nat.mul_le_mul_left _ (Finset.card_le_card ?_))
      intro x hx
      obtain ⟨p, _, hxp⟩ := Finset.mem_biUnion.1 hx
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hxp
      exact mem_below.2 ⟨hxp.1, by omega, by rw [hk]; exact hxp.2.2.1⟩
    · intro x hx
      obtain ⟨hrx, hdx, hpx⟩ := mem_below.1 hx
      obtain ⟨p', hp'd, hp'u, hxp', _⟩ := anc_child a v x hdx hpx
      rw [hk] at hxp' hp'u hpx hdx
      have hps : p'.val ∈ ps := by
        refine (hmemps _).2 ⟨hp'd, ?_, ?_⟩
        · rw [← hxp']; exact hrx.2 k hdx
        · intro hr
          rcases hpar with ⟨_, h0⟩ | ⟨q, hq, hrq, hdq⟩
          · rw [h0] at hr; simp at hr
          · have hqp : q = p' := Fin.ext (Option.some.inj (hrq.symm.trans hr))
            subst hqp
            omega
      exact hc p'.val hps x (by
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hrx, hdx, hpx, hxp'⟩)

/-- One walk for each depth and local port test. The address system and containing
set occur only in its specification. -/
theorem scan_tree :
    ∃ scan : ℕ → (ℕ → ℕ → Bool) → Walker,
      ∀ (D : ℕ) (test : ℕ → ℕ → Bool) (w : GraphAgentInstance) (a : Coordinates w),
      w.H.IsTree → Retained w a D test w.treasure →
      ∀ F : Finset (Fin w.n), (∀ v, Retained w a D test v → v ∈ F) →
      (scan D test).Hits w (2 * F.card) := by
  classical
  refine ⟨scanWalker, ?_⟩
  intro D test w a ht htr F hF
  have hd0 : depth w (AdviceDfs.src w) = 0 := SimpleGraph.dist_self
  obtain ⟨dd, π, hex, hl, hc⟩ := go_spec a ht D test D (AdviceDfs.src w) 0 none hd0
    (by omega) ⟨by omega, fun i hi => by omega⟩ (Or.inl ⟨hd0, rfl⟩)
  obtain ⟨hpos, hconst⟩ := AdviceDfs.progWalker_run (fun D' o => scanGo D' test D 0 none o) w
  have hex' : (AdviceDfs.exec w ((fun D' o => scanGo D' test D 0 none o) w.D
      (AdviceDfs.obsAt w (AdviceDfs.src w))) (AdviceDfs.src w)).2.2 = π := by
    show (AdviceDfs.exec w (scanGo w.D test D 0 none (AdviceDfs.obsAt w (AdviceDfs.src w)))
      (AdviceDfs.src w)).2.2 = π
    rw [hex]
  rw [hex'] at hpos hconst
  have hcard : (below w a D test (AdviceDfs.src w)).card ≤ F.card :=
    Finset.card_le_card fun x hx => hF x (mem_below.1 hx).1
  show (AdviceDfs.progWalker fun D' o => scanGo D' test D 0 none o).Hits w (2 * F.card)
  refine ⟨⟨(Finset.range (π.length + 1)).sup fun s =>
      ((AdviceDfs.progWalker fun D' o => scanGo D' test D 0 none o).run w s).2, fun j => ?_⟩, ?_⟩
  · by_cases hj : j ≤ π.length
    · exact Finset.le_sup (f := fun s =>
        ((AdviceDfs.progWalker fun D' o => scanGo D' test D 0 none o).run w s).2)
        (Finset.mem_range.2 (by omega))
    · have := hconst (j - π.length)
      rw [show π.length + (j - π.length) = j by omega] at this
      rw [this]
      exact Finset.le_sup (f := fun s =>
        ((AdviceDfs.progWalker fun D' o => scanGo D' test D 0 none o).run w s).2)
        (Finset.mem_range.2 (by omega))
  · by_cases ht0 : depth w w.treasure = 0
    · have hreach : w.H.Reachable (AdviceDfs.src w) w.treasure :=
        ht.connected.preconnected _ _
      have heq : AdviceDfs.src w = w.treasure := hreach.dist_eq_zero_iff.1 ht0
      refine ⟨0, ?_, by simp [MoveCost]⟩
      show AdviceDfs.src w = w.treasure
      exact heq
    · have hmem : w.treasure ∈ π := hc _ (mem_below.2 ⟨htr, by omega, fun i hi => by omega⟩)
      obtain ⟨s, hs, hsx⟩ := List.getElem_of_mem hmem
      have hs' : π[s]? = some w.treasure := by rw [List.getElem?_eq_getElem hs, hsx]
      refine ⟨s + 1, hpos s _ hs', ?_⟩
      refine (AdviceDfs.moveCost_le _ _).trans ?_
      omega

end MobilityMatters.Survey.TreasureHunt.AdviceTreeCore

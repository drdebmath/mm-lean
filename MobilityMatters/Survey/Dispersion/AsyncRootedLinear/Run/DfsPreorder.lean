module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.ChildOrd
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TCModeHead

@[expose] public section

/-!
# Runs of `rootedRule`: the DFS preorder of the discovery stamps (hub task 3633)

[Pattanayak2025OptimalAsync] Alg. 2-5, Thm 2 p. 19, Lemma 8: the reverse traversal of the Retrace
phase visits the DFS tree in reverse discovery order.  This needs, next to the child order
`TC.ChildOrd` (#3703), the **preorder** of the stamps: for every tree agent `c` on the path from the
root to the most recently discovered tree agent (the *spine*), every tree agent discovered after `c`
lies in the subtree of `c`.  The child order alone does not give it (counter-model on #3633: root `a`
with children `x` (stamp 1), `i` (stamp 2) and `m` (stamp 3) under `x`).

The preorder is carried along the run with the **head invariant** `DPO.HeadSp`: the owner of the head
of every DFS-mode member is on the spine.  One round: a fresh tree agent `x` (at most one, the
designated forward member, `TC.tree_fresh`) is a child of the owner of its head, which was a DFS-mode
member's head one round earlier (`TC.mh_run`), hence on the spine; the spine of round `t + 1` is then
`x` and the old spine above the parent of `x`.  The head invariant at round `t + 1`: at a fresh step
every head is the parent of `x` or `x` itself (`TC.GroupOk`, I10 of `TC.OwnMode` at `t + 1`); otherwise
by the five outcomes of `TC.mh_run` (kept head, vacating owner via `TC.st_vrun`, quiet or scout step,
arrival).  The arrival of a DFS record (kind `2`/`3`) moves the head to the record's `dhead`; that
this agent is on the spine is the arrival invariant `DPO.Arr`, proved from the record invariant
`DPO.Rec` (kind `3`: `dhead` is the parent of the head's owner; kind `2`: `dhead` names the tree agent
of the largest stamp), carried along the run jointly with the preorder and the head invariant.

| source | Lean name | status |
|---|---|---|
| (definitions) tree parent, subtree, latest stamp, spine, preorder, head invariant, arrival invariant | `DPO.Par`, `DPO.Under`, `DPO.Top`, `DPO.Spine`, `DPO.PreOrd`, `DPO.HeadSp`, `DPO.Arr` | DEFINED |
| (helpers) subtrees and the spine across one round | `DPO.under_tree`, `DPO.under_succ`, `DPO.under_back`, `DPO.spine_keep`, `DPO.spine_back`, `DPO.top_x`, `DPO.top_fresh`, `DPO.fresh_head` | PROVED |
| [Pattanayak2025OptimalAsync] Alg. 2-5 (DFS preorder), one round | `DPO.po_succ` | PROVED (from `TC.Cert`, `DPO.PreOrd`, `DPO.HeadSp` at round `t`) |
| the head invariant, one round | `DPO.hs_succ` | PROVED (from `DPO.Arr R t disc`, itself proved by `DPO.arr_of`) |
| (definition) record invariant | `DPO.Rec` | DEFINED |
| (helpers) origin of a `DEC` record; largest stamp of a designee; stamps kept | `DPO.src`, `DPO.des_top`, `DPO.top_keep` | PROVED |
| the record invariant, one round / after the start phase | `DPO.rec_succ` / `DPO.rec_init` | PROVED (from `TC.Cert`, `TC.ChildOrd`) |
| the arrival invariant | `DPO.arr_of` | PROVED (from `DPO.HeadSp`, `DPO.Rec`, `TC.ChildOrd`) |
| both after the start phase | `DPO.init` | PROVED |
| preorder, head and record invariants on every round after the start phase | `DPO.run` | PROVED (along `TC.coSeq`, unconditional) |

Closure: above 60 files, since `Run/TraversalCertificate.lean` alone has 60 (as for #3453 and
#3703).  Model: fair SSYNC atomic LCM (engine finding A1), co-located lights only.
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- `c` is a tree agent recording `a` as its parent. -/
def DPO.Par {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (c a : Fin k) :
    Prop :=
  TC.TreeAg R t c ∧ (decode (R.lt t c).reg).par = R.lab a + 1

/-- `c` lies in the subtree of `a` (`c = a` or a strict descendant). -/
def DPO.Under {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) (c a : Fin k) :
    Prop :=
  Relation.ReflTransGen (DPO.Par R t) c a

/-- `m` is a tree agent with the largest stamp. -/
def DPO.Top {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (disc : Fin k → ℕ) (m : Fin k) : Prop :=
  TC.TreeAg R t m ∧ ∀ z, TC.TreeAg R t z → disc z ≤ disc m

/-- `a` is on the spine: every tree agent with the largest stamp lies in the subtree of `a`. -/
def DPO.Spine {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (disc : Fin k → ℕ) (a : Fin k) : Prop :=
  ∀ m, DPO.Top R t disc m → DPO.Under R t m a

/-- **The DFS preorder**: a tree agent discovered after a spine agent `c` lies in the subtree of `c`. -/
def DPO.PreOrd {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (disc : Fin k → ℕ) : Prop :=
  ∀ c y, TC.TreeAg R t c → DPO.Spine R t disc c → TC.TreeAg R t y → disc c < disc y →
    DPO.Under R t y c

/-- **The head invariant**: the owner of the head of a DFS-mode member is on the spine. -/
def DPO.HeadSp {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (disc : Fin k → ℕ) : Prop :=
  ∀ i o, IsMember R t i → (decode (R.lt t i).reg).mode = 0 →
    R.lab o = (decode (R.lt t i).reg).head → TC.TreeAg R t o → DPO.Spine R t disc o

/-- **The arrival invariant** (open): the `dhead` agent of an acknowledged DFS record of kind `2`
(forward) or `3` (backtrack) that keeps DFS mode is on the spine. -/
def DPO.Arr {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (disc : Fin k → ℕ) : Prop :=
  ∀ i a, IsMember R t i → (decode (R.lt t i).reg).stage = 4 → (decode (R.lt t i).reg).mode = 0 →
    ((decode (R.lt t i).reg).dkind = 2 ∨ (decode (R.lt t i).reg).dkind = 3) →
    (decode (R.lt t i).reg).dmode = 0 → TC.Acked R t i →
    R.lab a = (decode (R.lt t i).reg).dhead → TC.TreeAg R t a → DPO.Spine R t disc a

/-- **The record invariant**: for a DFS-mode member in stage `DEC`, a backtrack record (kind `3`)
names the parent of the owner of the head (`par = dhead + 1`), and a forward record (kind `2`) that
keeps DFS mode names a tree agent of the largest stamp. -/
def DPO.Rec {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (disc : Fin k → ℕ) : Prop :=
  (∀ i o, IsMember R t i → (decode (R.lt t i).reg).stage = 4 → (decode (R.lt t i).reg).mode = 0 →
    (decode (R.lt t i).reg).dkind = 3 → R.lab o = (decode (R.lt t i).reg).head →
    TC.TreeAg R t o → (decode (R.lt t o).reg).par = (decode (R.lt t i).reg).dhead + 1) ∧
  (∀ i a, IsMember R t i → (decode (R.lt t i).reg).stage = 4 → (decode (R.lt t i).reg).mode = 0 →
    (decode (R.lt t i).reg).dkind = 2 → (decode (R.lt t i).reg).dmode = 0 →
    R.lab a = (decode (R.lt t i).reg).dhead → TC.TreeAg R t a → DPO.Top R t disc a)

/-! ## The DFS decision of kinds `2` and `3`

The one proof of these two facts; `DSC.dd_k2` / `DSC.dd_k3` (Run/DfsStepCases.lean) apply them. -/

theorem DPO.dd_k2 (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ)
    (hk : (decideDfs deg revN o ms G).kind = 2) :
    (decideDfs deg revN o ms G).oreg.loop0 = o.r.loop0 ∧
      (∃ m ∈ ms, 0 < m.r.job ∧ (decideDfs deg revN o ms G).oreg.ptr = m.r.job) ∧
      (decideDfs deg revN o ms G).new = (decideDfs deg revN o ms G).head' + 1 ∧
      ((decideDfs deg revN o ms G).mode' = 0 →
        ∃ m ∈ ms, m.role = 2 ∧ m.lab = (decideDfs deg revN o ms G).head') := by
  generalize hd : decideDfs deg revN o ms G = d at hk ⊢
  unfold decideDfs at hd
  dsimp only at hd
  split at hd
  · subst d; simp at hk
  · split at hd
    · split at hd
      · split at hd <;> subst d <;> simp at hk
      · subst d; simp at hk
    · rename_i i0 rest hunv
      subst d
      refine ⟨rfl, ?_, rfl, ?_⟩
      · have hm : rest.foldl min i0 ∈ i0 :: rest := by
          rcases TC.foldl_min_mem rest i0 with h | h
          · rw [h]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ h
        rw [← hunv] at hm
        obtain ⟨⟨j, target⟩, ht, hji⟩ := List.mem_map.mp hm
        obtain ⟨ht, -⟩ := List.mem_filter.mp ht
        obtain ⟨m, hms, heq⟩ := List.mem_filterMap.mp ht
        split at heq
        · rename_i hjob
          cases heq
          refine ⟨m, hms, hjob, ?_⟩
          simp only at hji
          show rest.foldl min i0 + 1 = m.r.job
          rw [← hji]; omega
        · contradiction
      · intro hm
        simp only at hm ⊢
        split at hm
        · simp at hm
        · rename_i hlen
          generalize hU : ms.filter (fun m : View => m.role == 2) = U at hlen ⊢
          rcases U with _ | ⟨u0, us⟩
          · simp at hlen
          · have hmin := TC.foldl_min_mem ((u0 :: us).map (·.lab)) u0.lab
            have hmemU : ∀ v ∈ u0 :: us, v ∈ ms ∧ v.role = 2 := by
              intro v hv
              rw [← hU, List.mem_filter, beq_iff_eq] at hv
              exact hv
            simp only [List.headD_cons]
            rcases hmin with h | h
            · exact ⟨u0, (hmemU u0 List.mem_cons_self).1, (hmemU u0 List.mem_cons_self).2, h.symm⟩
            · obtain ⟨v, hv, hvl⟩ := List.mem_map.mp h
              exact ⟨v, (hmemU v hv).1, (hmemU v hv).2, hvl⟩

theorem DPO.dd_k3 (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ)
    (hk : (decideDfs deg revN o ms G).kind = 3) :
    (decideDfs deg revN o ms G).new = 0 ∧ (decideDfs deg revN o ms G).head' + 1 = o.r.par ∧
      (decideDfs deg revN o ms G).oreg.ptr = o.r.ptr ∧
      (decideDfs deg revN o ms G).oreg.loop0 = o.r.loop0 := by
  generalize hd : decideDfs deg revN o ms G = d at hk ⊢
  unfold decideDfs at hd
  dsimp only at hd
  split at hd
  · subst d; simp at hk
  · split at hd
    · split at hd
      · split at hd
        · rename_i hp
          subst d
          simp only [decide_eq_true_eq] at hp
          exact ⟨rfl, by simp only; omega, rfl, rfl⟩
        · subst d; simp at hk
      · subst d; simp at hk
    · subst d; simp at hk

/-! ## Stamps and subtrees across one round -/

theorem DPO.nd_old {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {disc : Fin k → ℕ} {c : Fin k} (hc : TC.TreeAg R t c) : TC.nextDisc R t disc c = disc c := by
  unfold TC.nextDisc
  rw [ite_eq_left hc]

theorem DPO.nd_new {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {disc : Fin k → ℕ} {c : Fin k} (hc : ¬ TC.TreeAg R t c) : TC.nextDisc R t disc c = t + 1 := by
  unfold TC.nextDisc
  rw [ite_eq_right hc]

/-- The top of a subtree of a tree agent is a tree agent (parents are owners). -/
theorem DPO.under_tree {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) {y c : Fin k}
    (hu : DPO.Under R t y c) (hy : TC.TreeAg R t y) : TC.TreeAg R t c := by
  induction hu with
  | refl => exact hy
  | tail _ hp _ =>
    obtain ⟨hb, hpar⟩ := hp
    exact TC.co_ownTree (TC.co_parOwn R h _ _ hb hpar)

/-- Subtrees persist for one round (`TC.tree_keep`). -/
theorem DPO.under_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) {y c : Fin k}
    (hu : DPO.Under R t y c) : DPO.Under R (t + 1) y c := by
  induction hu with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hab ih =>
    obtain ⟨ha, hpar⟩ := hab
    obtain ⟨k1, -, k3, -⟩ := TC.tree_keep R hroot hinit ht h _ ha
    exact Relation.ReflTransGen.tail ih ⟨k1, by rw [k3]; exact hpar⟩

/-- A subtree relation at `t + 1` starting from an old tree agent held at `t`. -/
theorem DPO.under_back {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) {y c : Fin k}
    (hu : DPO.Under R (t + 1) y c) (hy : TC.TreeAg R t y) : DPO.Under R t y c := by
  revert hy
  induction hu using Relation.ReflTransGen.head_induction_on with
  | refl => intro _; exact Relation.ReflTransGen.refl
  | head hp _ ih =>
    intro hy
    obtain ⟨-, hpar⟩ := hp
    obtain ⟨-, -, k3, -⟩ := TC.tree_keep R hroot hinit ht h _ hy
    rw [k3] at hpar
    have hb := TC.co_ownTree (TC.co_parOwn R h _ _ hy hpar)
    exact Relation.ReflTransGen.head ⟨hy, hpar⟩ (ih hb)

/-- Without a fresh tree agent the spine is kept. -/
theorem DPO.spine_keep {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hnf : ∀ c, TC.TreeAg R (t + 1) c → TC.TreeAg R t c) {a : Fin k}
    (hs : DPO.Spine R t disc a) : DPO.Spine R (t + 1) (TC.nextDisc R t disc) a := by
  rintro m ⟨hm, hmax⟩
  have hm0 := hnf m hm
  apply DPO.under_succ R hroot hinit ht h
  refine hs m ⟨hm0, fun z hz => ?_⟩
  have := hmax z (TC.tree_keep R hroot hinit ht h z hz).1
  rwa [DPO.nd_old hz, DPO.nd_old hm0] at this

/-- Without a fresh tree agent the spine of `t + 1` was the spine of `t`. -/
theorem DPO.spine_back {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hnf : ∀ c, TC.TreeAg R (t + 1) c → TC.TreeAg R t c) {a : Fin k}
    (hs : DPO.Spine R (t + 1) (TC.nextDisc R t disc) a) : DPO.Spine R t disc a := by
  rintro m ⟨hm, hmax⟩
  have hm1 := (TC.tree_keep R hroot hinit ht h m hm).1
  refine DPO.under_back R hroot hinit ht h (hs m ⟨hm1, fun z hz => ?_⟩) hm
  have hz0 := hnf z hz
  rw [DPO.nd_old hz0, DPO.nd_old hm]
  exact hmax z hz0

/-- A fresh tree agent has the largest stamp at `t + 1`. -/
theorem DPO.top_x {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) {x : Fin k}
    (hx1 : TC.TreeAg R (t + 1) x) (hx0 : ¬ TC.TreeAg R t x) :
    DPO.Top R (t + 1) (TC.nextDisc R t disc) x := by
  refine ⟨hx1, fun z _ => ?_⟩
  rw [DPO.nd_new hx0]
  by_cases hz0 : TC.TreeAg R t z
  · rw [DPO.nd_old hz0]
    have := h.disc.1 z hz0
    omega
  · rw [DPO.nd_new hz0]

/-- With a fresh tree agent `x`, `x` is the only tree agent with the largest stamp at `t + 1`. -/
theorem DPO.top_fresh {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) {x m : Fin k}
    (hx1 : TC.TreeAg R (t + 1) x) (hx0 : ¬ TC.TreeAg R t x)
    (hm : DPO.Top R (t + 1) (TC.nextDisc R t disc) m) : m = x := by
  obtain ⟨hm1, hmax⟩ := hm
  have hle := hmax x hx1
  rw [DPO.nd_new hx0] at hle
  by_cases hm0 : TC.TreeAg R t m
  · rw [DPO.nd_old hm0] at hle
    have := h.disc.1 m hm0
    omega
  · exact TC.co_uniq R (TC.cert_succ R hroot hinit ht h) m x
      (TC.tree_fresh R hroot hinit ht h m hm1 hm0).1 (TC.tree_fresh R hroot hinit ht h x hx1 hx0).1

/-- A fresh tree agent was a DFS-mode member one round earlier, with the same head. -/
theorem DPO.fresh_head {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) {x : Fin k}
    (hx1 : TC.TreeAg R (t + 1) x) (hx0 : ¬ TC.TreeAg R t x) :
    IsMember R t x ∧ (decode (R.lt t x).reg).mode = 0 ∧
      (decode (R.lt t x).reg).head = (decode (R.lt (t + 1) x).reg).head := by
  have h' := TC.cert_succ R hroot hinit ht h
  obtain ⟨hmem, hs4, hk2, hdn⟩ := (TC.tree_fresh R hroot hinit ht h x hx1 hx0).1
  have hmo1 : (decode (R.lt (t + 1) x).reg).mode = 0 := by
    by_contra hne
    have := (h'.deck x hmem hs4).2.1 hne
    omega
  rcases TC.mh_run R h x hmem with ⟨hreg, hrl, -⟩ | ⟨hr1, -⟩ | ⟨hmt, -, hh, hmo, -⟩ |
    ⟨-, -, -, -, h4, -⟩ | ⟨-, -, -, -, h0, -⟩
  · exfalso
    apply hx0
    have hmt : IsMember R t x := by unfold IsMember; rw [← hrl]; exact hmem
    refine Or.inr (Or.inr ⟨hmt, ?_, ?_, ?_⟩)
    · rw [← hreg]; exact hs4
    · rw [← hreg]; exact hk2
    · rw [← hreg]; exact hdn
  · exact absurd (Or.inl hr1) hx0
  · exact ⟨hmt, by rw [← hmo]; exact hmo1, hh.symm⟩
  · exact absurd hs4 h4
  · omega

/-! ## One round -/

/-- **One round of the DFS preorder.** -/
theorem DPO.po_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hpo : DPO.PreOrd R t disc) (hhs : DPO.HeadSp R t disc) :
    DPO.PreOrd R (t + 1) (TC.nextDisc R t disc) := by
  intro c y hc hsp hy hlt
  by_cases hfr : ∃ x, TC.TreeAg R (t + 1) x ∧ ¬ TC.TreeAg R t x
  · obtain ⟨x, hx1, hx0⟩ := hfr
    obtain ⟨hxD, -, o, hlo, ho, -, hpo', -⟩ := TC.tree_fresh R hroot hinit ht h x hx1 hx0
    have hoT : TC.TreeAg R t o := by
      rcases ho with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    obtain ⟨hxm, hxmo, hxh⟩ := DPO.fresh_head R hroot hinit ht h hx1 hx0
    have hso : DPO.Spine R t disc o := hhs x o hxm hxmo (by rw [hxh]; exact hlo) hoT
    have hxc : DPO.Under R (t + 1) x c := hsp x (DPO.top_x h hx1 hx0)
    have hpx : DPO.Par R (t + 1) x o := ⟨hx1, hpo'⟩
    have hyle : TC.nextDisc R t disc y ≤ t + 1 := by
      by_cases hy0 : TC.TreeAg R t y
      · rw [DPO.nd_old hy0]
        have := h.disc.1 y hy0
        omega
      · rw [DPO.nd_new hy0]
    rcases Relation.ReflTransGen.cases_head hxc with e | ⟨a, hxa, hac⟩
    · rw [← e, DPO.nd_new hx0] at hlt
      omega
    · have hao : a = o := R.hlab (by have := hxa.2; omega)
      rw [hao] at hac
      have hoc : DPO.Under R t o c := DPO.under_back R hroot hinit ht h hac hoT
      have hc0 : TC.TreeAg R t c := DPO.under_tree h hoc hoT
      by_cases hy0 : TC.TreeAg R t y
      · rw [DPO.nd_old hc0, DPO.nd_old hy0] at hlt
        have hsc : DPO.Spine R t disc c := fun m hm => Relation.ReflTransGen.trans (hso m hm) hoc
        exact DPO.under_succ R hroot hinit ht h (hpo c y hc0 hsc hy0 hlt)
      · have hyx : y = x := TC.co_uniq R (TC.cert_succ R hroot hinit ht h) y x
          (TC.tree_fresh R hroot hinit ht h y hy hy0).1 hxD
        rw [hyx]
        exact Relation.ReflTransGen.head hpx (DPO.under_succ R hroot hinit ht h hoc)
  · have hnf : ∀ z, TC.TreeAg R (t + 1) z → TC.TreeAg R t z := fun z hz => by
      by_contra hn
      exact hfr ⟨z, hz, hn⟩
    have hc0 := hnf c hc
    have hy0 := hnf y hy
    rw [DPO.nd_old hc0, DPO.nd_old hy0] at hlt
    exact DPO.under_succ R hroot hinit ht h
      (hpo c y hc0 (DPO.spine_back R hroot hinit ht h hnf hsp) hy0 hlt)

/-- **One round of the head invariant** (CONDITIONAL on the arrival invariant `DPO.Arr` at `t`). -/
theorem DPO.hs_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hhs : DPO.HeadSp R t disc) (harr : DPO.Arr R t disc) :
    DPO.HeadSp R (t + 1) (TC.nextDisc R t disc) := by
  have h' := TC.cert_succ R hroot hinit ht h
  intro i o hm hmode hlo ho
  by_cases hfr : ∃ x, TC.TreeAg R (t + 1) x ∧ ¬ TC.TreeAg R t x
  · obtain ⟨x, hx1, hx0⟩ := hfr
    obtain ⟨hxD, -, ox, hlox, -, -, hpox, -⟩ := TC.tree_fresh R hroot hinit ht h x hx1 hx0
    obtain ⟨hxm, hxs4, hxk2, hxdn⟩ := hxD
    have hxmo : (decode (R.lt (t + 1) x).reg).mode = 0 := by
      by_contra hne
      have := (h'.deck x hxm hxs4).2.1 hne
      omega
    obtain ⟨a, hla, hdn, -⟩ := h'.mode.2.2.1 x hxm hxmo hxs4 (Or.inl hxk2)
    have hax : a = x := R.hlab (by have := hdn hxk2; omega)
    rw [hax] at hla
    have hhead : (decode (R.lt (t + 1) i).reg).head = R.lab ox ∨
        (decode (R.lt (t + 1) i).reg).head = R.lab x := by
      by_cases hi4 : (decode (R.lt (t + 1) i).reg).stage = 4
      · left
        rw [(h'.group.2.1 i x hm hxm hi4 hxs4).2.2.1, hlox]
      · rcases h'.group.2.2.1 x i hxm hm hxs4 hi4 (by omega) with ⟨-, -, e, -⟩ | ⟨-, -, -, e, -⟩
        · left
          rw [e, hlox]
        · right
          rw [e hmode, hla]
    rcases hhead with e | e
    · have hoo : o = ox := R.hlab (hlo.trans e)
      rw [hoo]
      intro m hm'
      obtain rfl := DPO.top_fresh R hroot hinit ht h hx1 hx0 hm'
      exact Relation.ReflTransGen.single ⟨hx1, hpox⟩
    · have hoo : o = x := R.hlab (hlo.trans e)
      rw [hoo]
      intro m hm'
      obtain rfl := DPO.top_fresh R hroot hinit ht h hx1 hx0 hm'
      exact Relation.ReflTransGen.refl
  · have hnf : ∀ z, TC.TreeAg R (t + 1) z → TC.TreeAg R t z := fun z hz => by
      by_contra hn
      exact hfr ⟨z, hz, hn⟩
    have ho0 := hnf o ho
    apply DPO.spine_keep R hroot hinit ht h hnf
    rcases TC.mh_run R h i hm with ⟨hreg, hrl, -⟩ | ⟨hr1, hr3, -, hh, -⟩ |
      ⟨hmt, -, hh, hmo, -⟩ | ⟨hmt, hh, hmo, -⟩ |
      ⟨hmt, hs4, hk1, hk6, -, hh, hmo', -, hack⟩
    · have hmt : IsMember R t i := by unfold IsMember; rw [← hrl]; exact hm
      exact hhs i o hmt (by rw [← hreg]; exact hmode) (by rw [hlo, hreg]) ho0
    · have hoi : o = i := R.hlab (hlo.trans hh)
      rw [hoi]
      obtain ⟨g, hg, -, hgmo, hgh, -⟩ := TC.st_vrun R h i hr1 hr3
      exact hhs g i hg hgmo hgh.symm (Or.inl hr1)
    · exact hhs i o hmt (by rw [← hmo]; exact hmode) (by rw [hlo, hh]) ho0
    · exact hhs i o hmt (by rw [← hmo]; exact hmode) (by rw [hlo, hh]) ho0
    · have hdm : (decode (R.lt t i).reg).dmode = 0 := hmo' hmode
      have hk := h.deck i hmt hs4
      have hmo0 : (decode (R.lt t i).reg).mode = 0 := by
        by_contra hne
        have h45 := hk.2.1 hne
        exact hk.2.2 (by omega) hdm
      have hk23 : (decode (R.lt t i).reg).dkind = 2 ∨ (decode (R.lt t i).reg).dkind = 3 := by
        have := hk.1 hmo0
        omega
      exact harr i o hmt hs4 hmo0 hk23 hdm (hack hmo0) (by rw [hlo, hh]) ho0

/-! ## The record invariant -/

/-- A designated forward member has the largest stamp (`TC.ChildOrd` clause 6). -/
theorem DPO.des_top {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hco : TC.ChildOrd R t disc) {c : Fin k} (hc : TC.DesigF R t c) : DPO.Top R t disc c := by
  have hm := (h.recd.1 c hc).1
  obtain ⟨a, ha, hao, -⟩ := h.tree.2.2.1 c (TC.co_desTree hc) (by omega)
  exact ⟨TC.co_desTree hc, (hco.2.2.2.2.2 c a hc hao ha.symm).2⟩

/-- Without a fresh tree agent a tree agent of the largest stamp keeps it. -/
theorem DPO.top_keep {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hnf : ∀ c, TC.TreeAg R (t + 1) c → TC.TreeAg R t c) {a : Fin k}
    (ha : DPO.Top R t disc a) : DPO.Top R (t + 1) (TC.nextDisc R t disc) a :=
  ⟨(TC.tree_keep R hroot hinit ht h a ha.1).1, fun z hz => by
    rw [DPO.nd_old (hnf z hz), DPO.nd_old ha.1]
    exact ha.2 z (hnf z hz)⟩

/-- **Where a DFS-mode `DEC` record at `t + 1` comes from**: a `DEC` record of round `t` (kept, or
written by a vacating owner, `TC.st_vrec`) with the same head, or a fresh decision of a member in
stage `3` (`TC.st_orig4`). -/
theorem DPO.src {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (i : Fin k)
    (hm : IsMember R (t + 1) i) (h4 : (decode (R.lt (t + 1) i).reg).stage = 4)
    (hmo : (decode (R.lt (t + 1) i).reg).mode = 0) :
    (∃ j, IsMember R t j ∧ (decode (R.lt t j).reg).stage = 4 ∧ (decode (R.lt t j).reg).mode = 0 ∧
      decRec (decode (R.lt (t + 1) i).reg) = decRec (decode (R.lt t j).reg) ∧
      (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t j).reg).head) ∨
    (IsMember R t i ∧ (decode (R.lt t i).reg).mode = 0 ∧ (decode (R.lt t i).reg).stage = 3 ∧
      (decode (R.lt (t + 1) i).reg).head = (decode (R.lt t i).reg).head) := by
  rcases TC.mh_run R h i hm with ⟨hreg, hrl, -⟩ | ⟨hr1, hr3, -, hh, -⟩ |
    ⟨hmt, -, hh, hmo', -⟩ | ⟨-, -, -, -, h4', -⟩ | ⟨-, -, -, -, h0, -⟩
  · left
    have hmt : IsMember R t i := by unfold IsMember; rw [← hrl]; exact hm
    exact ⟨i, hmt, by rw [← hreg]; exact h4, by rw [← hreg]; exact hmo, by rw [hreg],
      by rw [hreg]⟩
  · left
    obtain ⟨g, hg, -, hg0, hgh, hg4, -⟩ := TC.st_vrun R h i hr1 hr3
    exact ⟨g, hg, hg4, hg0, TC.st_vrec R h i hr1 hr3 g hg hg4, hh.trans hgh.symm⟩
  · by_cases hs4 : (decode (R.lt t i).reg).stage = 4
    · left
      exact ⟨i, hmt, hs4, by rw [← hmo']; exact hmo, TC.st_rec R h i hmt hs4 hm h4, hh⟩
    · right
      have hmt' : (R.lt t i).mem.data.val = 2 ∨ (R.lt t i).mem.data.val = 3 := hmt
      rcases TC.st_orig4 R h i hm h4 with ⟨hr1, -⟩ | ⟨-, h4', -⟩ | ⟨-, h0, h3⟩ | ⟨-, h0, -⟩
      · exfalso; omega
      · exact absurd h4' hs4
      · exact ⟨hmt, h0, h3, hh⟩
      · exact absurd (hmo'.symm.trans hmo) h0
  · exact absurd h4 h4'
  · omega

/-- **One round of the record invariant.** -/
theorem DPO.rec_succ {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hco : TC.ChildOrd R t disc) (hrec : DPO.Rec R t disc) :
    DPO.Rec R (t + 1) (TC.nextDisc R t disc) := by
  have h' := TC.cert_succ R hroot hinit ht h
  refine ⟨?_, ?_⟩
  · intro i o hm hs4 hmo hk3 hlo ho
    have hnf : ∀ c, TC.TreeAg R (t + 1) c → TC.TreeAg R t c := by
      intro c hc
      by_contra hc0
      obtain ⟨hxD, -⟩ := TC.tree_fresh R hroot hinit ht h c hc hc0
      have e := h'.sync.1 i c hm hs4 hxD.1 hxD.2.1
      simp only [decRec, List.cons.injEq, and_true] at e
      have e1 := e.1
      have := hxD.2.2.1
      omega
    have ho0 := hnf o ho
    rw [(TC.tree_keep R hroot hinit ht h o ho0).2.2.1]
    rcases DPO.src R h i hm hs4 hmo with ⟨j, hj, hj4, hj0, e, hhd⟩ | ⟨hmt, hm0, hs3, hhd⟩
    · simp only [decRec, List.cons.injEq, and_true] at e
      obtain ⟨e1, -, -, -, -, e6, -, -⟩ := e
      rw [e6]
      exact hrec.1 j o hj hj4 hj0 (by rw [← e1]; exact hk3) (hlo.trans hhd) ho0
    · obtain ⟨ow, -, hlw, -, -, e⟩ := TC.st_frec R h i hmt hm0 hs3 hs4
      have k3 := fun hk => DPO.dd_k3 (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        (viewOf (R.lt t ow)) (TC.msAt R t i) (decode (R.lt t i).reg).gsz hk
      generalize decideDfs (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
        (viewOf (R.lt t ow)) (TC.msAt R t i) (decode (R.lt t i).reg).gsz = d at e k3
      simp only [decRec, TC.dpj, List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
      obtain ⟨e1, -, -, -, -, e6, -, -⟩ := e
      obtain ⟨-, hp, -⟩ := k3 (by omega)
      have hv : (viewOf (R.lt t ow)).r = decode (R.lt t ow).reg := by simp [viewOf]
      rw [hv] at hp
      have hoo : o = ow := R.hlab (hlo.trans (hhd.trans hlw.symm))
      rw [hoo]
      have hbd : (decode (R.lt t ow).reg).par ≤ k + D + 8 :=
        TC.rm_bd R h.basic ow _ (by simp [Reg.toList])
      omega
  · intro i a hm hs4 hmo hk2 hdm hla ha
    by_cases hfr : ∃ x, TC.TreeAg R (t + 1) x ∧ ¬ TC.TreeAg R t x
    · obtain ⟨x, hx1, hx0⟩ := hfr
      obtain ⟨hxD, -⟩ := TC.tree_fresh R hroot hinit ht h x hx1 hx0
      have e := h'.sync.1 i x hm hs4 hxD.1 hxD.2.1
      simp only [decRec, List.cons.injEq, and_true] at e
      obtain ⟨a0, hla0, hdn, -⟩ := h'.mode.2.2.1 i hm hmo hs4 (Or.inl hk2)
      have h1 := hdn hk2
      have h2 := hxD.2.2.2
      have h3 := e.2.2.1
      have hl : R.lab a = R.lab x := by omega
      have hax : a = x := R.hlab hl
      rw [hax]
      exact DPO.top_x h hx1 hx0
    · have hnf : ∀ z, TC.TreeAg R (t + 1) z → TC.TreeAg R t z := fun z hz => by
        by_contra hn
        exact hfr ⟨z, hz, hn⟩
      have ha0 := hnf a ha
      apply DPO.top_keep R hroot hinit ht h hnf
      rcases TC.co_treeCases ha0 with hown | hdes
      swap
      · exact DPO.des_top h hco hdes
      rcases DPO.src R h i hm hs4 hmo with ⟨j, hj, hj4, hj0, e, hhd⟩ | ⟨hmt, hm0, hs3, hhd⟩
      · simp only [decRec, List.cons.injEq, and_true] at e
        obtain ⟨e1, -, -, -, -, e6, e7, -⟩ := e
        exact hrec.2 j a hj hj4 hj0 (by rw [← e1]; exact hk2) (by rw [← e7]; exact hdm)
          (hla.trans e6) ha0
      · obtain ⟨ow, -, -, -, -, e⟩ := TC.st_frec R h i hmt hm0 hs3 hs4
        have k2 := fun hk => DPO.dd_k2 (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
          (viewOf (R.lt t ow)) (TC.msAt R t i) (decode (R.lt t i).reg).gsz hk
        generalize decideDfs (R.G.degree (R.pos t i)) (sh_revOf (R.G.rev (R.pos t i)))
          (viewOf (R.lt t ow)) (TC.msAt R t i) (decode (R.lt t i).reg).gsz = d at e k2
        simp only [decRec, TC.dpj, List.map_cons, List.map_nil, List.cons.injEq, and_true] at e
        obtain ⟨e1, -, -, -, -, e6, e7, -⟩ := e
        obtain ⟨-, -, -, hm2⟩ := k2 (by omega)
        obtain ⟨m, hmm, hr2, hml⟩ := hm2 (by omega)
        obtain ⟨j, hjv⟩ : ∃ j, m = viewOf (R.lt t j) := by
          unfold TC.msAt at hmm
          rcases List.mem_cons.mp (List.mem_filter.mp hmm).1 with e | e
          · exact ⟨i, e⟩
          · obtain ⟨j, -, -, e'⟩ := TC.tk_os_mem R t i m e
            exact ⟨j, e'⟩
        subst hjv
        have hjr : (R.lt t j).mem.data.val = 2 := hr2
        have hjl : (viewOf (R.lt t j)).lab = R.lab j := by simp [viewOf, ARun.label_eq R t j]
        have hlk := R.hlabk j
        have hh' : d.head' = R.lab j := hml.symm.trans hjl
        have hjB : R.lab j ≤ k + D + 8 := Nat.le_trans hlk.le
          (Nat.le_trans (Nat.le_add_right k D) (Nat.le_add_right (k + D) 8))
        have hl : R.lab a = R.lab j := by rw [hla, e6, hh', min_eq_left hjB]
        have haj : a = j := R.hlab hl
        rw [haj] at hown
        exfalso
        rcases hown with h1 | h1 <;> (rw [hjr] at h1; exact absurd h1 (by decide))

/-- The record invariant after the start phase (nobody in stage `DEC`). -/
theorem DPO.rec_init {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t1 : ℕ}
    (hinit : InitState R t1) : DPO.Rec R t1 (fun _ => 0) := by
  have hc := TC.init_cases R hinit
  have hst : ∀ i, (decode (R.lt t1 i).reg).stage = 0 := by
    intro i
    rcases hc i with ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e]
  refine ⟨fun i _ _ hs4 => absurd hs4 (by rw [hst i]; decide),
    fun i _ _ hs4 => absurd hs4 (by rw [hst i]; decide)⟩

/-- **The arrival invariant from the head and record invariants**: a kind-`3` record names the
parent of a spine agent; a kind-`2` record names the unique tree agent of the largest stamp
(`TC.ChildOrd` clause 1). -/
theorem DPO.arr_of {n D k : ℕ} {R : ARun rootedDs rootedRule rootedInit n D k} {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc)
    (hco : TC.ChildOrd R t disc) (hhs : DPO.HeadSp R t disc) (hrec : DPO.Rec R t disc) :
    DPO.Arr R t disc := by
  intro i a hm hs4 hmo hk hdm _ hla ha
  rcases hk with hk2 | hk3
  · have htop := hrec.2 i a hm hs4 hmo hk2 hdm hla ha
    intro m hm'
    have e : m = a := hco.1 m a hm'.1 ha (le_antisymm (htop.2 m hm'.1) (hm'.2 a ha))
    rw [e]
    exact Relation.ReflTransGen.refl
  · obtain ⟨o, hlo, ho, -⟩ := h.mode.1 i hm hmo
    have hpar := hrec.1 i o hm hs4 hmo hk3 hlo ho
    intro m hm'
    exact Relation.ReflTransGen.tail (hhs i o hm hmo hlo ho m hm') ⟨ho, by rw [hpar, hla]⟩

/-! ## Along the run -/

/-- After the start phase the only tree agent is the root: both invariants hold. -/
theorem DPO.init {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t1 : ℕ}
    (hinit : InitState R t1) :
    DPO.PreOrd R t1 (fun _ => 0) ∧ DPO.HeadSp R t1 (fun _ => 0) := by
  have hc := TC.init_cases R hinit
  have hst : ∀ i, (decode (R.lt t1 i).reg).stage = 0 := by
    intro i
    rcases hc i with ⟨-, -, e⟩ | ⟨-, -, e⟩ <;> rw [e]
  have lab0 : ∀ c, TC.TreeAg R t1 c → R.lab c = 0 := by
    intro c hc'
    rcases hc' with h1 | h3 | hD
    · rcases hc c with ⟨e, -⟩ | ⟨-, e, -⟩
      · exact e
      · omega
    · rcases hc c with ⟨-, e, -⟩ | ⟨-, e, -⟩ <;> omega
    · have := hD.2.1
      have := hst c
      omega
  refine ⟨fun c y _ _ _ hlt => absurd hlt (lt_irrefl 0), fun i o _ _ _ ho m hm => ?_⟩
  have hmo : m = o := R.hlab ((lab0 m hm.1).trans (lab0 o ho).symm)
  rw [hmo]
  exact Relation.ReflTransGen.refl

/-- **The DFS preorder, the head invariant and the record invariant on every round** after the
start phase, along the ghost stamps `TC.coSeq` of `TC.co_run`. -/
theorem DPO.run {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t1 : ℕ} (hpre : ∀ s ≤ t1, Inv R s)
    (hinit : InitState R t1) (m : ℕ) :
    DPO.PreOrd R (t1 + m) (TC.coSeq R t1 m).2 ∧ DPO.HeadSp R (t1 + m) (TC.coSeq R t1 m).2 ∧
      DPO.Rec R (t1 + m) (TC.coSeq R t1 m).2 := by
  induction m with
  | zero => exact ⟨(DPO.init R hinit).1, (DPO.init R hinit).2, DPO.rec_init R hinit⟩
  | succ m ih =>
    obtain ⟨h, hco, -⟩ := TC.co_run R hroot hpre hinit m
    exact ⟨DPO.po_succ R hroot hinit (Nat.le_add_right t1 m) h ih.1 ih.2.1,
      DPO.hs_succ R hroot hinit (Nat.le_add_right t1 m) h ih.2.1 (DPO.arr_of h hco ih.2.1 ih.2.2),
      DPO.rec_succ R hroot hinit (Nat.le_add_right t1 m) h hco ih.2.2⟩

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

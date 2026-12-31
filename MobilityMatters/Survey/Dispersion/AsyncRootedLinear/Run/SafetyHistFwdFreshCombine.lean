module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistFwdFreshDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificate

@[expose] public section

/-!
# Runs of `rootedRule`: probe soundness from the fact bundles (hub task 3549 split)

Piece of `fwd_fresh` (hub task 3549, `Run/SafetyHistFwdFresh.lean`): a fresh forward decision targets an
unvisited node (P25 Lemma 8, probe soundness).  `fwd_fresh` is assembled (compiled) from
`FF.fwd_fresh_source`, `FF.dfs_fresh_target` and the four fact lemmas `FF.locFacts`, `FF.anchorFacts`,
`FF.groupFacts`, `FF.scoutFacts`; definitions in `Run/SafetyHistFwdFreshDefs.lean`.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Lemma 8 (probe soundness), combination: owners, anchors, group and scout records give that the port of a kind-`2` decision leads to an unvisited node | `FF.dfs_fresh_target` | PROVED (from the four fact bundles given as hypotheses: `FFC.dfs_kind2` picks the member whose unresolved probe is the minimum, `FFC.resolve_ne` shows a scout record of an owned node resolves, by the seven cases of the static walk `FF.swalk`: settled owner; helper anchored at depth one or two through port `0`, or through port `1` after a port-`0` loop; a mutual port-`0` edge is excluded; anchor records are unique, `FFC.rec_unique`) |

Checked before the split by a scratch simulator of `rootedRule` (1590 runs, graphs up to 12 nodes
with self-loops, synchronous / random-subset / one-at-a-time schedules, rooted starts;
`ownscratch/lane3/3549/SimG.lean`): the facts were never violated (201k full barriers, 465k scout
records, 44k depth-2 anchor chains).  Model: fair SSYNC atomic LCM (finding A1).
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-! ## Helpers (local to this file) -/

theorem FFC.foldl_min_mem (l : List ℕ) : ∀ a, l.foldl min a = a ∨ l.foldl min a ∈ l := by
  induction l with
  | nil => intro a; exact Or.inl rfl
  | cons b l ih =>
    intro a
    simp only [List.foldl_cons, List.mem_cons]
    rcases ih (min a b) with h | h
    · rw [h]
      rcases min_choice a b with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h)

theorem FFC.cons_case (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (i0 : ℕ) (is : List ℕ)
    (heq : List.map (fun x => x.1) (List.filter (fun e => e.2.isNone)
      (List.filterMap (fun m => if 0 < m.r.job then some (m.r.job - 1, resolve ms m) else none) ms))
      = i0 :: is) :
    ∃ v ∈ ms, 0 < v.r.job ∧ resolve ms v = none ∧
      (probeOrder deg revN o.r).getD (is.foldl min i0) 0 =
        (probeOrder deg revN o.r).getD (v.r.job - 1) 0 := by
  have hmem : is.foldl min i0 ∈ i0 :: is := by
    rcases FFC.foldl_min_mem is i0 with e | e
    · rw [e]; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ e
  rw [← heq] at hmem
  obtain ⟨e, he, he1⟩ := List.mem_map.1 hmem
  obtain ⟨he, he2⟩ := List.mem_filter.1 he
  obtain ⟨v, hv, hve⟩ := List.mem_filterMap.1 he
  split_ifs at hve with hj
  cases hve
  refine ⟨v, hv, hj, ?_, ?_⟩
  · simpa using he2
  · rw [← he1]

/-- A kind-`2` DFS decision leaves through the probe port of a member whose probe is unresolved. -/
theorem FFC.dfs_kind2 (deg : ℕ) (revN : ℕ → ℕ) (o : View) (ms : List View) (G : ℕ)
    (h : (decideDfs deg revN o ms G).kind = 2) :
    ∃ v ∈ ms, 0 < v.r.job ∧ resolve ms v = none ∧
      (decideDfs deg revN o ms G).port = (probeOrder deg revN o.r).getD (v.r.job - 1) 0 := by
  generalize hd : decideDfs deg revN o ms G = d at h ⊢
  revert hd
  unfold decideDfs
  dsimp only
  split_ifs <;> (try split) <;> (try split_ifs) <;> intro hd <;> subst hd <;> (try (simp at h; done))
  all_goals (dsimp only; apply FFC.cons_case; assumption)

theorem FFC.nbrN_eq {n D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D)
    (v : Fin n) (p : ℕ) (hp : p < G.degree v) :
    FF.nbrN G v p = G.nbr v ⟨p, lt_of_lt_of_le hp (G.degree_le v)⟩ := by
  have hpD : p < D := lt_of_lt_of_le hp (G.degree_le v)
  simp [FF.nbrN, toAct, hpD, stepTo]

theorem FFC.revP_eq {n D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D)
    (v : Fin n) (p : ℕ) (hp : p < G.degree v) :
    FF.revP G v p = (G.rev v ⟨p, lt_of_lt_of_le hp (G.degree_le v)⟩).val := by
  have hpD : p < D := lt_of_lt_of_le hp (G.degree_le v)
  simp [FF.revP, sh_revOf, hpD]

theorem FFC.revP_lt {n D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D)
    (v : Fin n) (p : ℕ) (hp : p < G.degree v) : FF.revP G v p < G.degree (FF.nbrN G v p) := by
  rw [FFC.revP_eq G v p hp, FFC.nbrN_eq G v p hp]
  exact G.rev_valid v _ hp

theorem FFC.back {n D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D)
    (v : Fin n) (p : ℕ) (hp : p < G.degree v) :
    FF.nbrN G (FF.nbrN G v p) (FF.revP G v p) = v := by
  have hr := FFC.revP_lt G v p hp
  rw [FFC.nbrN_eq G _ _ hr]
  have e1 := FFC.revP_eq G v p hp
  have e2 := FFC.nbrN_eq G v p hp
  have : (⟨FF.revP G v p, lt_of_lt_of_le hr (G.degree_le _)⟩ : Fin D) =
      G.rev v ⟨p, lt_of_lt_of_le hp (G.degree_le v)⟩ := Fin.ext e1
  rw [this]
  simp only [e2]
  exact G.rev_spec v _ hp

theorem FFC.inj {n D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D)
    (v : Fin n) (p q : ℕ) (hp : p < G.degree v) (hq : q < G.degree v)
    (h : FF.nbrN G v p = FF.nbrN G v q) : p = q := by
  rw [FFC.nbrN_eq G v p hp, FFC.nbrN_eq G v q hq] at h
  by_contra hne
  exact G.nbr_inj v _ _ hp hq (fun e => hne (congrArg Fin.val e)) h

/-- A loop at port `0` is entered by port `0` (ports are injective). -/
theorem FFC.loop_rev {n D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D)
    (v : Fin n) (h0 : 0 < G.degree v) (hl : FF.nbrN G v 0 = v) : FF.revP G v 0 = 0 := by
  have hb := FFC.back G v 0 h0
  have hlt := FFC.revP_lt G v 0 h0
  rw [hl] at hb hlt
  exact FFC.inj G v _ 0 hlt h0 (hb.trans hl.symm)

theorem FFC.same_target {n D : ℕ} (G : MobilityMatters.Graphs.AgentsRound.PortGraph (Fin n) D)
    (u v : Fin n) (p q : ℕ) (hp : p < G.degree u) (hq : q < G.degree v)
    (e : FF.nbrN G u p = FF.nbrN G v q) (er : FF.revP G u p = FF.revP G v q) : u = v :=
  calc u = FF.nbrN G (FF.nbrN G u p) (FF.revP G u p) := (FFC.back G u p hp).symm
    _ = FF.nbrN G (FF.nbrN G v q) (FF.revP G v q) := by rw [e, er]
    _ = v := FFC.back G v q hq

theorem FFC.home_unique {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (a : Fin k) (x y : Fin n) (hx : FF.HomeAt R t a x) (hy : FF.HomeAt R t a y) : x = y := by
  obtain ⟨-, s, hs, ⟨h1, hsx⟩, hnx⟩ := hx
  obtain ⟨-, s', hs', ⟨h1', hsy⟩, hny⟩ := hy
  rcases lt_trichotomy s s' with h | h | h
  · exact absurd h1' (hnx s' h (by omega))
  · subst h; exact hsx.symm.trans hsy
  · exact absurd h1 (hny s h (by omega))

theorem FFC.occ_some {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (y : Fin n) (l : ℕ) (h : FF.occAt R t y = some l) :
    ∃ c, FF.SettledAt R t c y ∧ R.lab c = l := by
  unfold FF.occAt at h
  split_ifs at h with hc
  exact ⟨_, Classical.choose_spec hc, Option.some.inj h⟩

theorem FFC.occ_none {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (y : Fin n) (h : FF.occAt R t y = none) (c : Fin k) : ¬ FF.SettledAt R t c y := by
  intro hc
  unfold FF.occAt at h
  split_ifs at h with hc'
  exact hc' ⟨c, hc⟩

theorem FFC.occ_of_settled {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (hloc : FF.LocFacts R t) (c : Fin k) (y : Fin n) (hc : FF.SettledAt R t c y) :
    FF.occAt R t y = some (R.lab c) := by
  cases ho : FF.occAt R t y with
  | none => exact absurd hc (FFC.occ_none R t y ho c)
  | some l =>
    obtain ⟨c', hc', hl⟩ := FFC.occ_some R t y l ho
    rw [← hl, hloc.2.1 c' c y (Or.inl hc') (Or.inl hc)]

theorem FFC.occ_none_of_home {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (t : ℕ) (hloc : FF.LocFacts R t) (a : Fin k) (y : Fin n) (ha : FF.HomeAt R t a y) :
    FF.occAt R t y = none := by
  cases ho : FF.occAt R t y with
  | none => rfl
  | some l =>
    obtain ⟨c, hc, -⟩ := FFC.occ_some R t y l ho
    have e := hloc.2.1 c a y (Or.inl hc) (Or.inr ha)
    subst e
    have h1 := hc.1
    have h3 := ha.1
    omega

theorem FFC.loc_settled {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (a : Fin k) (y : Fin n) (h : FF.Loc R t a y) (h1 : (R.lt t a).mem.data.val = 1) :
    FF.SettledAt R t a y := by
  rcases h with h | h
  · exact h
  · have := h.1; omega

theorem FFC.loc_home {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (a : Fin k) (y : Fin n) (h : FF.Loc R t a y) (h3 : (R.lt t a).mem.data.val = 3) :
    FF.HomeAt R t a y := by
  rcases h with h | h
  · have := h.1; omega
  · exact h

theorem FFC.ms_agent {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (w : Fin k) (v : View) (hv : v ∈ FF.msOf R t w) :
    ∃ j, viewOf (R.lt t j) = v ∧ R.pos t j = R.pos t w := by
  unfold FF.msOf FF.viewsAt at hv
  obtain ⟨hv, -⟩ := List.mem_filter.1 hv
  rcases List.mem_cons.1 hv with h | h
  · exact ⟨w, h.symm, rfl⟩
  · obtain ⟨m, hm, hmv⟩ := mem_os.1 h
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hm
    rw [Finset.mem_val, Finset.mem_filter] at hj
    obtain ⟨-, -, hpos⟩ := hj
    exact ⟨j, hmv, hpos⟩

theorem FFC.ms_mem {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (w j : Fin k) (hpos : R.pos t j = R.pos t w) (hm : isMem (viewOf (R.lt t j)) = true) :
    viewOf (R.lt t j) ∈ FF.msOf R t w := by
  unfold FF.msOf FF.viewsAt
  refine List.mem_filter.2 ⟨?_, hm⟩
  by_cases hj : j = w
  · subst hj; exact List.mem_cons_self ..
  · have hj' : j ∈ (Finset.univ.filter fun a => a ≠ w ∧ R.pos t a = R.pos t w).val := by
      rw [Finset.mem_val, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hj, hpos⟩
    exact List.mem_cons_of_mem _ (mem_os.2 ⟨R.lt t j, Multiset.mem_map.2 ⟨j, hj', rfl⟩, rfl⟩)

theorem FFC.view_lab {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (j : Fin k) : (viewOf (R.lt t j)).lab = R.lab j := by
  simp [viewOf, ARun.label_eq R t j]

/-- A helper is among the helpers `w` reads at a full barrier. -/
theorem FFC.helper_mem {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (w : Fin k) (hgrp : FF.GroupFacts R t w) (j : Fin k) (h3 : (R.lt t j).mem.data.val = 3) :
    viewOf (R.lt t j) ∈ (FF.msOf R t w).filter (fun h => h.role == 3) := by
  have hr : (viewOf (R.lt t j)).role = 3 := h3
  refine List.mem_filter.2 ⟨FFC.ms_mem R t w j (hgrp.1 j (Or.inr h3)).1 ?_, ?_⟩
  · simp only [isMem, hr]; rfl
  · simp only [hr]; rfl

theorem FFC.findRec_ne (l : List View) (a q : ℕ) (v : View) (hv : v ∈ l)
    (hf : v.r.fLab = a + 2) (hq : v.r.aPort = q) : findRec l a q ≠ none := by
  unfold findRec
  intro h
  rw [Option.map_eq_none_iff, List.find?_eq_none] at h
  exact h v hv (by simp [hf, hq])

theorem FFC.findRec_eq (l : List View) (a q L : ℕ) (v : View) (hv : v ∈ l)
    (hf : v.r.fLab = a + 2) (hq : v.r.aPort = q)
    (hu : ∀ u ∈ l, u.r.fLab = a + 2 → u.r.aPort = q → u.lab = L) : findRec l a q = some L := by
  unfold findRec
  cases hfd : l.find? (fun h => h.r.fLab == a + 2 && h.r.aPort == q) with
  | none =>
    rw [List.find?_eq_none] at hfd
    exact absurd (by simp [hf, hq]) (hfd v hv)
  | some u =>
    have hp := List.find?_some hfd
    have hm := List.mem_of_find?_eq_some hfd
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    simp only [Option.map_some, Option.some.injEq]
    exact hu u hm hp.1 hp.2

theorem FFC.resolve_rk1 (ms : List View) (v : View) (h : v.r.rk = 1) :
    resolve ms v = some v.r.rLab := by
  unfold resolve; simp only [h]

theorem FFC.resolve_rk2 (ms : List View) (v : View) (h : v.r.rk = 2) :
    resolve ms v = findRec (ms.filter (fun h => h.role == 3)) v.r.rLab v.r.rQA := by
  unfold resolve; simp only [h]

theorem FFC.resolve_rk3 (ms : List View) (v : View) (h : v.r.rk = 3) :
    resolve ms v = (findRec (ms.filter (fun h => h.role == 3)) v.r.rLab v.r.rQA).bind
      (fun c => findRec (ms.filter (fun h => h.role == 3)) c v.r.rQM) := by
  unfold resolve; simp only [h]

/-- Anchor records are unique: a helper read by `w` with the anchor record of `a` is `a`. -/
theorem FFC.rec_unique {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (w : Fin k) (hloc : FF.LocFacts R t) (hanc : FF.AnchorFacts R t) (a b : Fin k) (y : Fin n)
    (ha : FF.HomeAt R t a y) (hab : FF.AnchorOk R t a y b) (hb1 : (R.lt t b).mem.data.val = 1)
    (v : View) (hv : v ∈ (FF.msOf R t w).filter (fun h => h.role == 3))
    (hf : v.r.fLab = R.lab b + 2) (hq : v.r.aPort = (decode (R.lt t a).reg).aPort) :
    v.lab = R.lab a := by
  obtain ⟨hv, hv3⟩ := List.mem_filter.1 hv
  obtain ⟨h', rfl, -⟩ := FFC.ms_agent R t w v hv
  have h3 : (R.lt t h').mem.data.val = 3 := by
    have : (viewOf (R.lt t h')).role = 3 := by simpa using hv3
    exact this
  have hf' : (decode (R.lt t h').reg).fLab = R.lab b + 2 := hf
  have hq' : (decode (R.lt t h').reg).aPort = (decode (R.lt t a).reg).aPort := hq
  obtain ⟨xh, hxh⟩ := hloc.2.2 h' h3
  obtain ⟨-, a', ha', -⟩ := hanc h' xh hxh
  have hlab : R.lab a' = R.lab b := by have := ha'.1; omega
  have e := R.hlab hlab
  subst e
  have p1 := (FFC.loc_settled R t a' _ ha'.2.2.2 hb1).2
  have p2 := (FFC.loc_settled R t a' _ hab.2.2.2 hb1).2
  have hxy : xh = y := FFC.same_target R.G xh y _ _ ha'.2.1 hab.2.1 (p1.symm.trans p2)
    (by rw [← ha'.2.2.1, ← hab.2.2.1]; exact hq')
  subst hxy
  have e2 := hloc.2.1 h' a xh (Or.inr hxh) (Or.inr ha)
  subst e2
  exact FFC.view_lab R t h'

/-- A depth-one record `(2, lab a, aPort j)` resolves. -/
theorem FFC.fin2 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (w : Fin k) (hgrp : FF.GroupFacts R t w) (x : Fin n) (v : View) (hv : FF.ScoutOk R t x v.r)
    (L q : ℕ) (hS : FF.swalk R.G (FF.occAt R t) x = (2, L, q, 0)) (j : Fin k)
    (h3 : (R.lt t j).mem.data.val = 3) (hf : (decode (R.lt t j).reg).fLab = L + 2)
    (hq : (decode (R.lt t j).reg).aPort = q) : resolve (FF.msOf R t w) v ≠ none := by
  obtain ⟨-, h2⟩ := hv
  rw [hS] at h2
  obtain ⟨hrk, hlab, hqa, -⟩ := h2 (by simp)
  have hrk' : v.r.rk = 2 := hrk
  have hlab' : v.r.rLab = L := hlab
  have hqa' : v.r.rQA = q := hqa (by simp)
  rw [FFC.resolve_rk2 _ _ hrk', hlab', hqa']
  exact FFC.findRec_ne _ _ _ _ (FFC.helper_mem R t w hgrp j h3) hf hq

/-- A depth-two record `(3, lab b, aPort a, aPort j)` resolves. -/
theorem FFC.fin3 {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (w : Fin k) (hloc : FF.LocFacts R t) (hanc : FF.AnchorFacts R t) (hgrp : FF.GroupFacts R t w)
    (x : Fin n) (v : View) (hv : FF.ScoutOk R t x v.r) (a b j : Fin k) (y : Fin n)
    (ha : FF.HomeAt R t a y) (hab : FF.AnchorOk R t a y b) (hb1 : (R.lt t b).mem.data.val = 1)
    (q1 q2 : ℕ) (hS : FF.swalk R.G (FF.occAt R t) x = (3, R.lab b, q1, q2))
    (hq1 : (decode (R.lt t a).reg).aPort = q1)
    (h3 : (R.lt t j).mem.data.val = 3) (hf : (decode (R.lt t j).reg).fLab = R.lab a + 2)
    (hq : (decode (R.lt t j).reg).aPort = q2) : resolve (FF.msOf R t w) v ≠ none := by
  obtain ⟨-, h2⟩ := hv
  rw [hS] at h2
  obtain ⟨hrk, hlab, hqa, hqm⟩ := h2 (by simp)
  have hrk' : v.r.rk = 3 := hrk
  have hlab' : v.r.rLab = R.lab b := hlab
  have hqa' : v.r.rQA = q1 := hqa (by simp)
  have hqm' : v.r.rQM = q2 := hqm rfl
  have hfa : (viewOf (R.lt t a)).r.fLab = R.lab b + 2 := hab.1.symm
  have hfe : findRec ((FF.msOf R t w).filter (fun h => h.role == 3)) (R.lab b) q1 =
      some (R.lab a) :=
    FFC.findRec_eq _ _ _ _ _ (FFC.helper_mem R t w hgrp a ha.1) hfa hq1
      (fun u hu hf' hq' => FFC.rec_unique R t w hloc hanc a b y ha hab hb1 u hu hf'
        (hq'.trans hq1.symm))
  rw [FFC.resolve_rk3 _ _ hrk', hlab', hqa', hqm', hfe]
  exact FFC.findRec_ne _ _ _ _ (FFC.helper_mem R t w hgrp j h3) hf hq

/-- **Probe records of visited nodes resolve**: at a full barrier, a scout record that agrees with
the static walk from an owned node `x` names an owner (cases: settled on `x`; a helper on `x`
anchored at depth one or two, through port `0`, or through port `1` after a port-`0` loop). -/
theorem FFC.resolve_ne {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (w : Fin k) (hloc : FF.LocFacts R t) (hanc : FF.AnchorFacts R t) (hgrp : FF.GroupFacts R t w)
    (x : Fin n) (hx : ∃ j, FF.Loc R t j x) (v : View) (hv : FF.ScoutOk R t x v.r) :
    resolve (FF.msOf R t w) v ≠ none := by
  cases hox : FF.occAt R t x with
  | some l =>
    have hS : FF.swalk R.G (FF.occAt R t) x = (1, l, 0, 0) := by
      simp only [FF.swalk, hox]
    obtain ⟨-, h2⟩ := hv
    rw [hS] at h2
    have hrk : v.r.rk = 1 := (h2 (by simp)).1
    rw [FFC.resolve_rk1 _ _ hrk]
    simp
  | none =>
    obtain ⟨j, hj⟩ := hx
    have hjh : FF.HomeAt R t j x := by
      rcases hj with hj | hj
      · exact absurd hj (FFC.occ_none R t x hox j)
      · exact hj
    have hj3 : (R.lt t j).mem.data.val = 3 := hjh.1
    obtain ⟨hlj, a, haj, ha⟩ := hanc j x hjh
    obtain ⟨hfa, hfd, hfq, hfl⟩ := haj
    by_cases hl : (decode (R.lt t j).reg).loop0 = 1
    · -- port `0` of `x` is a loop: the `f`-port is `1`
      have hf : FF.fPort (decode (R.lt t j).reg) = 1 := by simp [FF.fPort, hl]
      rw [hf] at hfd hfq hfl
      obtain ⟨h0, hlx⟩ := hlj hl
      have hrx := FFC.loop_rev R.G x h0 hlx
      have hd1 : ¬ R.G.degree x < 1 := by omega
      have hd2 : ¬ R.G.degree x < 2 := by omega
      rcases ha with ha1 | ⟨xa, b, hxa, hab, hb1⟩
      · have hoy := FFC.occ_of_settled R t hloc a _ (FFC.loc_settled R t a _ hfl ha1)
        have hS : FF.swalk R.G (FF.occAt R t) x = (2, R.lab a, FF.revP R.G x 1, 0) := by
          simp only [FF.swalk, hox, hd1, hlx, hrx, hd2, hoy, ↓reduceIte]
        exact FFC.fin2 R t w hgrp x v hv _ _ hS j hj3 hfa.symm hfq
      · have hay := FFC.loc_home R t a _ hfl hxa.1
        have e := FFC.home_unique R t a _ _ hxa hay
        subst e
        have hoy := FFC.occ_none_of_home R t hloc a _ hay
        have hab' := hab
        obtain ⟨-, hbd, hbq, hbl⟩ := hab
        have hbs := FFC.loc_settled R t b _ hbl hb1
        have hd1y : ¬ R.G.degree (FF.nbrN R.G x 1) < 1 := by omega
        by_cases hla : (decode (R.lt t a).reg).loop0 = 1
        · have hfa' : FF.fPort (decode (R.lt t a).reg) = 1 := by simp [FF.fPort, hla]
          rw [hfa'] at hbd hbq hbs
          obtain ⟨h0y, hly⟩ := (hanc a _ hay).1 hla
          have hry := FFC.loop_rev R.G _ h0y hly
          have hd2y : ¬ R.G.degree (FF.nbrN R.G x 1) < 2 := by omega
          have hob := FFC.occ_of_settled R t hloc b _ hbs
          have hS : FF.swalk R.G (FF.occAt R t) x = (3, R.lab b,
              FF.revP R.G (FF.nbrN R.G x 1) 1, FF.revP R.G x 1) := by
            simp only [FF.swalk, hox, hd1, hlx, hrx, hd2, hoy, hd1y, hly, hry, hd2y, hob,
              ↓reduceIte]
          exact FFC.fin3 R t w hloc hanc hgrp x v hv a b j _ hay hab' hb1 _ _ hS hbq hj3
            hfa.symm hfq
        · have hfa' : FF.fPort (decode (R.lt t a).reg) = 0 := by simp [FF.fPort, hla]
          rw [hfa'] at hbd hbq hbs
          have hob := FFC.occ_of_settled R t hloc b _ hbs
          have hS : FF.swalk R.G (FF.occAt R t) x = (3, R.lab b,
              FF.revP R.G (FF.nbrN R.G x 1) 0, FF.revP R.G x 1) := by
            simp only [FF.swalk, hox, hd1, hlx, hrx, hd2, hoy, hd1y, hob, ↓reduceIte]
          exact FFC.fin3 R t w hloc hanc hgrp x v hv a b j _ hay hab' hb1 _ _ hS hbq hj3
            hfa.symm hfq
    · -- the `f`-port is `0`
      have hf : FF.fPort (decode (R.lt t j).reg) = 0 := by simp [FF.fPort, hl]
      rw [hf] at hfd hfq hfl
      have hd1 : ¬ R.G.degree x < 1 := by omega
      rcases ha with ha1 | ⟨xa, b, hxa, hab, hb1⟩
      · have hoy := FFC.occ_of_settled R t hloc a _ (FFC.loc_settled R t a _ hfl ha1)
        have hS : FF.swalk R.G (FF.occAt R t) x = (2, R.lab a, FF.revP R.G x 0, 0) := by
          simp only [FF.swalk, hox, hd1, hoy, ↓reduceIte]
        exact FFC.fin2 R t w hgrp x v hv _ _ hS j hj3 hfa.symm hfq
      · have hay := FFC.loc_home R t a _ hfl hxa.1
        have e := FFC.home_unique R t a _ _ hxa hay
        subst e
        have hoy := FFC.occ_none_of_home R t hloc a _ hay
        have hab' := hab
        obtain ⟨-, hbd, hbq, hbl⟩ := hab
        have hbs := FFC.loc_settled R t b _ hbl hb1
        have hd1y : ¬ R.G.degree (FF.nbrN R.G x 0) < 1 := by omega
        by_cases hr : FF.revP R.G x 0 = 0
        · -- a mutual port-`0` edge: the anchor of the helper at `y` would be `x` itself
          exfalso
          have hyx : FF.nbrN R.G (FF.nbrN R.G x 0) 0 = x := by
            have := FFC.back R.G x 0 (by omega)
            rwa [hr] at this
          by_cases hla : (decode (R.lt t a).reg).loop0 = 1
          · obtain ⟨-, hly⟩ := (hanc a _ hay).1 hla
            have hxy : FF.nbrN R.G x 0 = x := hly.symm.trans hyx
            rw [hxy] at hay
            have e2 := hloc.2.1 a j x (Or.inr hay) (Or.inr hjh)
            subst e2
            exact hl hla
          · have hfa' : FF.fPort (decode (R.lt t a).reg) = 0 := by simp [FF.fPort, hla]
            rw [hfa', hyx] at hbs
            exact FFC.occ_none R t x hox b hbs
        · by_cases hla : (decode (R.lt t a).reg).loop0 = 1
          · have hfa' : FF.fPort (decode (R.lt t a).reg) = 1 := by simp [FF.fPort, hla]
            rw [hfa'] at hbd hbq hbs
            obtain ⟨h0y, hly⟩ := (hanc a _ hay).1 hla
            have hry := FFC.loop_rev R.G _ h0y hly
            have hd2y : ¬ R.G.degree (FF.nbrN R.G x 0) < 2 := by omega
            have hob := FFC.occ_of_settled R t hloc b _ hbs
            have hS : FF.swalk R.G (FF.occAt R t) x = (3, R.lab b,
                FF.revP R.G (FF.nbrN R.G x 0) 1, FF.revP R.G x 0) := by
              simp only [FF.swalk, hox, hd1, hoy, hr, hd1y, hly, hry, hd2y, hob, ↓reduceIte]
            exact FFC.fin3 R t w hloc hanc hgrp x v hv a b j _ hay hab' hb1 _ _ hS hbq hj3
              hfa.symm hfq
          · have hfa' : FF.fPort (decode (R.lt t a).reg) = 0 := by simp [FF.fPort, hla]
            rw [hfa'] at hbd hbq hbs
            have hob := FFC.occ_of_settled R t hloc b _ hbs
            have hS : FF.swalk R.G (FF.occAt R t) x = (3, R.lab b,
                FF.revP R.G (FF.nbrN R.G x 0) 0, FF.revP R.G x 0) := by
              simp only [FF.swalk, hox, hd1, hoy, hr, hd1y, hob, ↓reduceIte]
            exact FFC.fin3 R t w hloc hanc hgrp x v hv a b j _ hay hab' hb1 _ _ hS hbq hj3
              hfa.symm hfq

/-- **Probe soundness** (Lemma 8, combination): at a full barrier with exact owners, anchors, group
and scout records, the port of a kind-`2` decision leads to a node not visited by round `t + 1`. -/
theorem FF.dfs_fresh_target {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ)
    (w : Fin k) (hw : FF.FullBarrier R t w) (hloc : FF.LocFacts R t) (hanc : FF.AnchorFacts R t)
    (hgrp : FF.GroupFacts R t w) (hsc : FF.ScoutFacts R t w) (o : View)
    (ho : FF.ownerOf R t w = some o) (hkind : (FF.decOf R t w o).kind = 2) :
    ¬ FF.Visited R (t + 1) (FF.nbrN R.G (R.pos t w) (FF.decOf R t w o).port) := by
  have _hw := hw
  intro hvis
  have hk : (decideDfs (R.G.degree (R.pos t w)) (sh_revOf (R.G.rev (R.pos t w))) o
      (FF.msOf R t w) (decode (R.lt t w).reg).gsz).kind = 2 := by
    unfold FF.decOf at hkind; exact hkind
  obtain ⟨v, hv, hjob, hres, hport⟩ := FFC.dfs_kind2 _ _ _ _ _ hk
  obtain ⟨m, rfl, -⟩ := FFC.ms_agent R t w v hv
  have hrole : (R.lt t m).mem.data.val = 2 ∨ (R.lt t m).mem.data.val = 3 := by
    have h := (List.mem_filter.1 hv).2
    have hr : (viewOf (R.lt t m)).role = (R.lt t m).mem.data.val := rfl
    simp only [isMem, Bool.or_eq_true, beq_iff_eq, hr] at h
    exact h
  obtain ⟨hpo, -, hsok⟩ := hsc o ho m hrole hjob
  have hx : (FF.decOf R t w o).port = (decode (R.lt t m).reg).jport := by
    unfold FF.decOf; rw [hport]; exact hpo
  rw [hx] at hvis
  exact FFC.resolve_ne R t w hloc hanc hgrp
    (FF.nbrN R.G (R.pos t w) (decode (R.lt t m).reg).jport) (hloc.1 _ (hgrp.2 _ hvis))
    (viewOf (R.lt t m)) hsok hres

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

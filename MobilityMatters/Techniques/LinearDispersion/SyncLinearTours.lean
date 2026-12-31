module

public import MobilityMatters.Techniques.LinearDispersion.SyncLinearCover
public import MobilityMatters.Techniques.LinearDispersion.SyncLinearUnify

@[expose] public section

/-!
# The staged rule of `SyncLinearDesign`: the base case of phase G, and the UNCOVER tour (hub task 7725)

The growth phase (phase G) of the rule `slRule`, **our own completion of [Kshemkalyani2025Almost] §8.1
p. 21 (Theorem 8.1; merging idea p. 20), never the printed algorithm**.  The file has three parts.

* **The base case.**  The joint invariant `GrowInv` holds at slot 0, the end of phase U.  `Unified` alone
  does not give it; the three clauses that are missing are the structure `Clean`, and snapshots show that
  each of them is needed (the parent pointer of the flagged root is no longer one: `Forest.top`).
  In a run, `Clean` follows from `StageInv` at the start of the stage.
* **The tours.**  `CoverOk` and `UncoverOk` follow from `GrowInvOk`.  For UNCOVER, each slot is one step
  of the depth-first tour, which has `2m - 1` entries in a tree of `m` nodes.
* **The end of phase G.**  A leader that has stopped keeps its event through the last round of the phase,
  and nobody becomes a leader.

## Status

| source | Lean name | hypotheses | status |
|---|---|---|---|
| our completion: the tree of a leader at the end of phase U | `tree_zero` | `Unified`; different identifiers; `Clean`; the robot leads | PROVED |
| our completion: `GrowInv` at `j = 0` from snapshots | `growInv_zero` | `Unified`; different identifiers; `Clean` | PROVED |
| `Clean` at the end of phase U | `clean_of_fate` | `Forest` at the start of the stage, no leader there; same graph; `SyncLinearUnify.Fate` for every robot | PROVED |
| the base case in a run: `GrowInv` and `WaitOk` at `j = 0` | `growInv_base` | `Unified`; `Clean` at slot 0 | PROVED |
| the same from the start of the stage | `growInv_start` | `Sync R`; `StageInv` at the start of the stage | PROVED |
| the same for the first stage | `growInv_first` | `Sync R` | PROVED |
| `StageInv` and `Unified` do not give `GrowInv` at `j = 0`: sibling pointer at the root, sibling entry for a link, event of the leader | `gap_flat` | none (two robots, `N = 2`) | PROVED (counterexample on snapshots) |
| the same for `StageInv` and `Unified` without the clause `Forest.top`: parent pointer at the root | `gap_low` | none (three robots, `N = 2`) | PROVED (counterexample on snapshots) |
| the pointers determine the tree | `rep_unique`, `moved_tree` | `Rep` for both trees, sites on different nodes; `Moved`, `TreeInv` for both | PROVED |
| one slot of UNCOVER is one step of the tour | `unc_step` | `SlotRun`, `TreeOk`, `LeadInv`; `carry`; mode UNCOVER, or RET at the root; different sites on different nodes after the slot; `AtLeft` | PROVED |
| the UNCOVER tour takes at most `2m - 1` slots; then the next iteration, or the leader stops for good | `uncover_stage` | `Sync R`, `Unified`, `UncoverAt`, `j + (2m + 2) ≤ growSlots s`; **`GrowInv` at all slots of the phase** | PROVED (CONDITIONAL: `GrowInv` at these slots) |
| a stopped leader, and a robot that does not lead, to the end of phase G | `idle_end`; `nonlead_end` | `Sync R`, `j < growSlots s`; `IdleReg`, `0 < j`; `Good` for every robot at slot `j` | PROVED |
| L1 of the design: `CoverOk` | `coverOk_of_grow` | `GrowInvOk` | PROVED (CONDITIONAL: `GrowInvOk`, now proved in `SyncLinearClaim`) |
| the UNCOVER bound of the design: `UncoverOk` | `uncoverOk_of_grow` | `GrowInvOk` | PROVED (CONDITIONAL: `GrowInvOk`, now proved in `SyncLinearClaim`) |

No survey row follows from this file.

## Which clause of `GrowInv` at `j = 0` comes from where

* `labels`: `Forest.label`, different identifiers, `ActiveAt.only`.
* `paths`, `home`, `rest`, `answer`, `carry`: `PhaseReg`.  `apart`, `neutralApart`: `Forest.apart`.
* `neutral`, `keep`, `frozen`, `oldSite`, `oldNeutral`, `leads`: trivial, the snapshot is compared with
  itself.  `taken`, `done`: empty.
* `lead`: the node and the root from `ActiveAt.root`, the tree from `Forest`, no links from
  `ActiveAt.link`, no doors from `Unified.doors`, the numbers from `Unified.count` and `iterAt_zero`.
* `lead`, the flagged root has no parent: `Forest.top` (a clause of `Forest` since hub task 7729).
* **From none of `StageInv`, `Unified`, `PhaseReg`**: the flagged root has no sibling, no settled robot of
  the tree has a sibling entry for a link, and the leader has no event.  The structure `Clean` says this.
  The flagged root has no parent by `Forest.top`, a clause of `Forest` since hub task 7729; `Clean.top`
  still states it, together with the sibling clause.

## Proof and computation

All statements for general `n`, `D`, `k` are proofs.  `decide` is used only for equations of finite types
and, in `gap_flat` and `gap_low`, for two fixed snapshots on two nodes.  Nothing was tested by simulation.

## What is not covered

* `StageInv` at the start of a stage `s > 0`; it is a hypothesis of `growInv_start` and of `GrowInvOk`.
* EXPAND: the slots with claimed and foreign nodes are proved in `SyncLinearClaim`; `ExpandOk` and `GrowEndOk` are proved in `SyncLinearSettle` (`expandOk`, `growEndOk`).
* Phase L and the end of a stage.
* The snapshots of `gap_flat` and `gap_low` are not claimed to occur in a run.
* The printed Theorem 8.1 and its algorithm.

Moved from `Survey/Dispersion/SyncLinearTours.lean` (hub task 445), names and namespace unchanged: dispersion and
leader election both use it.
-/

set_option linter.unusedSimpArgs false

namespace MobilityMatters.Survey.Dispersion.SyncLinearTours

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Dispersion.SyncLinearDesign
open MobilityMatters.Survey.Dispersion.SyncLinearPhases
open MobilityMatters.Survey.Dispersion.SyncLinearGrow
open MobilityMatters.Survey.Dispersion.SyncLinearCover

variable {n D k : ℕ}

/-! ## What `Unified` does not say -/

/-- **The clauses that `GrowInv` needs at `j = 0` and `Unified` lacks**: no leader has an event, and in
the tree of a leader no node has a sibling pointer for a link, and the flagged root has no sibling.
(The flagged root has no parent by `Forest.top`, since hub task 7729; `top` below states both.) -/
structure Clean (S : Snap n D k) : Prop where
  ev : ∀ ld, S.role ld = .lead → (S.reg ld).ev = .no
  lsib : ∀ ld i, S.role ld = .lead → S.Same ld i → S.role i = .stl → (S.reg i).rec0.lsib = none
  top : ∀ ld i, S.role ld = .lead → S.Same ld i → S.role i = .stl → (S.reg i).rec0.root = true →
    (S.reg i).rec0.par = none ∧ (S.reg i).rec0.sib = none

/-! ## The base case -/

section Base
open SyncLinearUnify (Tr RepE el Ends exists_kl exists_depth same_neu points_unique)

variable {S₀ S : Snap n D k} {N T : ℕ}

theorem phase_stl {a : Reg} (h : PhaseReg N T a) (hr : a.role = .stl) :
    a.two = false ∧ a.rec0.minIn = none ∧ a.here = 1 ∧ a.plen = 0 ∧ a.trip = 0 := by
  rcases h with h | ⟨lab, r, h, hm⟩ | ⟨lab, h⟩ | ⟨lab, s, t, e, h⟩ <;> rw [h] at hr ⊢
  · cases hr
  · exact ⟨rfl, hm, rfl, rfl, rfl⟩
  · cases hr
  · cases hr

theorem phase_rest {a : Reg} (h : PhaseReg N T a) (hr : a.role ≠ .neu) :
    a.N = N ∧ a.T = T ∧ a.fresh = false ∧ a.walk = false ∧ a.transit = false ∧
      a.mv = none ∧ a.cmd = .no ∧ a.got = false := by
  rcases h with h | ⟨lab, r, h, hm⟩ | ⟨lab, h⟩ | ⟨lab, s, t, e, h⟩ <;> rw [h] at hr ⊢
  · exact absurd rfl hr
  all_goals exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem phase_free {a : Reg} (h : PhaseReg N T a) (hr : a.role = .free) :
    a.probe ≠ 2 ∧ a.claim = 0 := by
  rcases h with h | ⟨lab, r, h, hm⟩ | ⟨lab, h⟩ | ⟨lab, s, t, e, h⟩ <;> rw [h] at hr ⊢
  · cases hr
  · cases hr
  · exact ⟨by simp [freeReg], rfl⟩
  · cases hr

theorem phase_lead {a : Reg} (h : PhaseReg N T a) (hr : a.role = .lead) :
    a.mode = .idle ∧ a.dep = 0 ∧ a.probe = 0 ∧ a.claim = 0 ∧ a.ok = 0 := by
  rcases h with h | ⟨lab, r, h, hm⟩ | ⟨lab, h⟩ | ⟨lab, s, t, e, h⟩ <;> rw [h] at hr ⊢
  · cases hr
  · cases hr
  · cases hr
  · exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The component of a leader after phase U. -/
theorem active_lead (hU : Unified S₀ S N) {i : Fin k} (hi : S.role i = .lead) : ActiveAt S N i := by
  rcases hU.comp i (by rw [hi]; decide) with ⟨-, h1⟩ | ⟨ld, h1, h2⟩
  · exact absurd hi (h1 i (Snap.Same.refl i))
  · rw [h2.only i h1.symm hi]; exact h2

/-- Robots with the same label are in the same component. -/
theorem same_of_lab (hF : S.Forest) (hid : ∀ i j, (S.reg i).id = (S.reg j).id → i = j) {i j : Fin k}
    (hi : S.role i ≠ .neu) (hj : S.role j ≠ .neu) (h : (S.reg i).lab = (S.reg j).lab) : S.Same i j := by
  obtain ⟨a, h1, h2⟩ := hF.label i hi
  obtain ⟨b, h3, h4⟩ := hF.label j hj
  obtain rfl := hid a b (h2.trans (h.trans h4.symm))
  exact h1.trans h3.symm

/-- A site after phase U is a first home. -/
theorem site_first (hR : ∀ i, PhaseReg N T (S.reg i)) {x : Site k} (h : IsSite S x) :
    x = (x.1, false) ∧ S.role x.1 = .stl := by
  refine ⟨Prod.ext rfl ?_, h.1⟩
  cases hx : x.2 with
  | false => rfl
  | true => have := (phase_stl (hR x.1) h.1).1; rw [h.2 hx] at this; cases this

/-- The depth-first tree of `SyncLinearUnify`, read off the registers. -/
theorem rep_of_repE {w : Fin k} {kl : Fin k → List (Fin k × Bool)} {d : Fin k → ℕ} {pa : Fin k → Fin k}
    {ue : Fin k → Fin k × Bool} (hT : Tr S w kl d pa ue)
    (hlink : ∀ i, S.Same w i → (S.reg i).rec0.link = none) (τ : Kids (Fin k)) :
    ∀ v o l, S.Same w v → RepE S kl v l τ → (∀ x ∈ l, S.Points x.1 x.2 v) → S.Chained o l →
      Rep S none (v, false) o (kmap (fun i => ((i, false) : Site k)) τ) := by
  induction τ with
  | nil =>
    intro v o l _ h1 _ h3
    have h1 : l = [] := h1
    subst h1; exact h3
  | node c a b iha ihb =>
    rintro v o l hv ⟨e, l', rfl, he, ⟨X, Y, hel, hra⟩, hrb⟩ hp hch
    have hvc := hT.ne hv he
    have hF := hT.forest
    have hc : S.Same w c := hv.trans he.same
    have hcs := he.stl.2
    obtain ⟨i, x⟩ := e
    have hpt : S.Points i x v := hp (i, x) List.mem_cons_self
    obtain rfl : i = c := by
      rcases he with ⟨h1, h2⟩ | ⟨h1, -⟩
      · dsimp only at h1 h2; subst h1
        exact absurd (points_unique hF hpt h2) hvc
      · exact h1
    obtain rfl : x = true := by
      cases x with
      | true => rfl
      | false =>
        obtain ⟨-, -, p, h1, -⟩ := hpt
        have := hlink i hc
        rw [show upPort (S.reg i) false = (S.reg i).rec0.link from rfl, this] at h1; cases h1
    obtain ⟨h1, h2⟩ := hch
    obtain ⟨-, -, p, h3, h4⟩ := id hpt
    obtain ⟨h5, h6⟩ := SyncLinearUnify.hop_rev h4
    have h3 : (S.reg i).rec0.par = some p := h3
    have hel' : el S kl i = kl i ++ (i, true) :: [] := by
      unfold el
      rw [ite_eq_right (by rw [h3]; simp), ite_eq_left (hlink i hc)]; rfl
    obtain ⟨rfl, rfl⟩ := SyncLinearUnify.Tr.nodup_split (by rw [← hel']; exact hT.nodup_el hc hcs) (hel'.symm.trans hel)
    obtain ⟨-, k2, k3⟩ := hT.kids i hcs
    refine ⟨revN (S.G.rev (S.pos i)) p, S.pos v, S.pos i, ?_, rfl, h5, rfl, ?_, ?_, ?_⟩
    · rw [h1]; dsimp only
      rw [show upPort (S.reg i) true = (S.reg i).rec0.par from rfl, h3]; rfl
    · rw [h6]; exact h3
    · exact iha i _ (kl i) hc hra (fun x hx => (k2 x).1 hx) k3
    · exact ihb v _ l' hv hrb (fun x hx => hp x (List.mem_cons_of_mem _ hx)) h2

/-- **The tree of a leader at the end of phase U.** -/
theorem tree_zero (hU : Unified S₀ S N) (hid : ∀ i j, (S.reg i).id = (S.reg j).id → i = j)
    (hC : Clean S) {ld : Fin k} (hl : S.role ld = .lead) :
    ∃ w τ, S.pos ld = S.pos w ∧ OwnSite S (S.reg ld).lab (w, false) ∧
      (∀ i, S.Same ld i → S.role i ≠ .stl → S.pos i = S.pos w) ∧
      TreeInv S (S.reg ld).lab none ((S.reg ld).ev = .meet) (w, false) τ ∧
      τ.sites.length = (S.reg ld).t ∧ covered τ = 0 := by
  classical
  have hF := hU.forest
  have hA := active_lead hU hl
  obtain ⟨w, hw, hws, hwr, hat⟩ := hA.root
  obtain ⟨kl, hkl⟩ := exists_kl hF
  obtain ⟨d, pa, ue, hd⟩ := exists_depth hF hws
  have hT : Tr S w kl d pa ue := ⟨hF, hws, hkl, hd⟩
  obtain ⟨τ, h1, h2, h3, h4⟩ := hT.exists_tour
  obtain ⟨hpar, hsib⟩ := hC.top ld w hl hw hws hwr
  have hlink : ∀ i, S.Same w i → (S.reg i).rec0.link = none := fun i hi => hA.link i (hw.trans hi)
  have hel : el S kl w = kl w := by
    unfold el
    rw [ite_eq_left hpar, ite_eq_left (hlink w (Snap.Same.refl w))]; simp
  rw [hel] at h1
  obtain ⟨-, k2, k3⟩ := hkl w hws
  have hrep := rep_of_repE hT hlink τ w _ _ (Snap.Same.refl w) h1 (fun x hx => (k2 x).1 hx) k3
  let f : Fin k → Site k := fun i => (i, false)
  have hf : Function.Injective f := fun a b h => congrArg Prod.fst h
  have hown : ∀ x, OwnSite S (S.reg ld).lab x ↔ x.2 = false ∧ S.Same w x.1 ∧ S.role x.1 = .stl := by
    intro x
    constructor
    · rintro ⟨g1, g2⟩
      obtain ⟨g3, g4⟩ := site_first hU.regs g1
      exact ⟨by rw [g3], hw.symm.trans (same_of_lab hF hid (by rw [hl]; decide) (by rw [g4]; decide) g2.symm), g4⟩
    · rintro ⟨g1, g2, g3⟩
      exact ⟨⟨g3, fun g => by rw [g1] at g; cases g⟩, hA.lab _ (hw.trans g2)⟩
  have hev := hC.ev ld hl
  have hs : (Kids.node (f w) (kmap f τ) .nil).sites = f w :: τ.sites.map f := by
    simp [Kids.sites, sites_kmap]
  have hsr : ∀ x : Site k, x.2 = false → siteRec S x = (S.reg x.1).rec0 := by
    intro x hx; unfold siteRec; rw [hx]; rfl
  refine ⟨w, .node (f w) (kmap f τ) .nil, hat ld (Snap.Same.refl ld) (by rw [hl]; decide),
    (hown _).2 ⟨rfl, Snap.Same.refl w, hws⟩, hat, ⟨⟨_, rfl, hrep⟩, ⟨hwr, hpar, hsib⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx hr
    obtain ⟨g1, g2, g3⟩ := (hown x).1 hx
    rw [hsr x g1] at hr
    obtain ⟨y, -, hy⟩ := hF.root w (by rw [hws]; decide)
    have e1 := hy x.1 ⟨g2, g3, hr⟩
    have e2 := hy w ⟨Snap.Same.refl w, hws, hwr⟩
    exact Prod.ext (e1.trans e2.symm) g1
  · intro x
    rw [hs, hown, List.mem_cons, List.mem_map]
    constructor
    · rintro (rfl | ⟨y, hy, rfl⟩)
      · exact ⟨rfl, (h4 w).2 (Or.inl rfl)⟩
      · exact ⟨rfl, (h4 y).2 (Or.inr hy)⟩
    · rintro ⟨g1, g2⟩
      rcases (h4 x.1).1 g2 with g | g
      · exact Or.inl (Prod.ext g g1)
      · exact Or.inr ⟨x.1, g, Prod.ext rfl g1.symm⟩
  · rw [hs, List.nodup_cons]
    refine ⟨fun g => ?_, h2.map hf⟩
    obtain ⟨y, hy, e⟩ := List.mem_map.1 g
    exact h3 (hf e ▸ hy)
  · intro x hx
    obtain ⟨g1, g2, g3⟩ := (hown x).1 hx
    rw [hsr x g1]
    exact ⟨hlink _ g2, hC.lsib ld _ hl (hw.trans g2) g3, (phase_stl (hU.regs x.1) g3).2.1⟩
  · intro g; rw [hev] at g; cases g
  · intro _ x hx
    obtain ⟨g1, g2, g3⟩ := (hown x).1 hx
    rw [hsr x g1]; exact hU.doors _ g3
  · rw [hs, (hU.count ld hl).2]
    have e : S.settled ld = (w :: τ.sites).toFinset := by
      ext x
      simp only [Snap.settled, Finset.mem_filter, S.mem_team, List.mem_toFinset, List.mem_cons]
      rw [← h4 x]
      exact ⟨fun g => ⟨hw.symm.trans g.1, g.2⟩, fun g => ⟨hw.trans g.1, g.2⟩⟩
    rw [e, List.toFinset_card_of_nodup (List.nodup_cons.2 ⟨h3, h2⟩)]
    simp
  · unfold covered
    rw [hs, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · simp [f]
    · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; simp [f]

/-- **The base case**: at the end of phase U the joint invariant holds, from `Unified`, different
identifiers and `Clean`. -/
theorem growInv_zero (hU : Unified S₀ S N) (hid : ∀ i j, (S.reg i).id = (S.reg j).id → i = j)
    (hC : Clean S) : GrowInv S S N 0 := by
  classical
  have hF := hU.forest
  have hne : ∀ {i}, S.role i = .lead → S.role i ≠ .neu := fun h => by rw [h]; decide
  have hR := hU.regs
  refine ⟨?_, ?_, ?_, ?_, fun i h => ⟨h, rfl, rfl⟩, ?_, ?_, fun i h => ⟨h, rfl⟩, fun i h h' => absurd h h',
    fun i _ _ => ⟨rfl, rfl⟩, fun i h => ⟨(i, false), ⟨⟨h, fun g => by cases g⟩, rfl⟩, rfl⟩,
    fun i h => Or.inl ⟨i, h, rfl⟩, fun i h => h, ?_, ?_, ?_, ?_⟩
  · intro i i' h h' hl
    exact ((active_lead hU h).only i' (same_of_lab hF hid (hne h) (hne h') hl) h').symm
  · intro i h
    have := (site_first hR h).1; cases this
  · intro x y v hx hy h1 h2
    obtain ⟨gx, hx⟩ := site_first hR hx
    obtain ⟨gy, hy⟩ := site_first hR hy
    rw [gx] at h1 ⊢; rw [gy] at h2 ⊢
    by_contra g
    have h1 : S.pos x.1 = v := Option.some.inj h1
    have h2 : S.pos y.1 = v := Option.some.inj h2
    exact hF.apart x.1 y.1 (fun e => g (by rw [e])) (Or.inl hx) (Or.inl hy) (h1.trans h2.symm)
  · intro i hi
    refine ⟨fun x hx g => ?_, fun j hj hp => ?_⟩
    · obtain ⟨gx, hx⟩ := site_first hR hx
      rw [gx] at g
      have g : S.pos x.1 = S.pos i := Option.some.inj g
      exact hF.apart x.1 i (fun e => by rw [e, hi] at hx; cases hx) (Or.inl hx) (Or.inr hi) g
    · by_contra g; exact hF.apart i j g (Or.inr hi) (Or.inr hj) hp
  · intro i h; exact phase_rest (hR i) h
  · intro i h
    obtain ⟨g1, -, g3, g4, g5⟩ := phase_stl (hR i) h
    exact ⟨g3, by rw [g4]; omega, by rw [g5, g1]; rfl⟩
  · -- the tree of a leader
    intro ld hl
    obtain ⟨w, τ, h1, h2, h3, h4, h5, h6⟩ := tree_zero hU hid hC hl
    have hA := active_lead hU hl
    obtain ⟨p1, p2, p3, p4, p5⟩ := phase_lead (hR ld) hl
    have hI := iterAt_zero hU hl
    have hev := hC.ev ld hl
    unfold LeadInv
    dsimp only
    refine ⟨S.pos w, (w, false), (w, false), τ, h2, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ite_eq_right (by simp [p3, p4])]; exact h1
    · rw [ite_eq_right (by simp [p4])]; exact h4
    · rw [ite_eq_right (by simp [p4])]; exact h5
    · rw [ite_eq_right (by simp [p4]), (hU.count ld hl).1, Nat.add_zero]
      refine congrArg Finset.card (Finset.ext fun i => ?_)
      rw [S.mem_team, Finset.mem_filter]
      constructor
      · rintro ⟨-, g1, g2⟩; exact same_of_lab hF hid (hne hl) g1 g2.symm
      · intro g
        refine ⟨Finset.mem_univ _, fun e => ?_, hA.lab i g⟩
        obtain rfl := same_neu g (Or.inr e)
        rw [hl] at e; cases e
    · unfold EventOk; rw [hev]; exact ⟨hI.lt, hI.small⟩
    · rw [p1]
      refine ⟨rfl, fun i hi => ?_, h6, p2, p3, p4, Or.inl ⟨rfl, hev⟩⟩
      unfold Mate mate at hi
      simp only [Bool.and_eq_true, beq_iff_eq] at hi
      have hi1 : S.role i = .free := hi.1.1
      obtain ⟨q1, q2⟩ := phase_free (hR i) hi1
      exact ⟨h3 i (same_of_lab hF hid (hne hl) (by rw [hi1]; decide) hi.1.2.symm) (by rw [hi1]; decide), q1, q2⟩
  · intro i h; exact Or.inl ⟨(phase_lead (hR i) h).1, rfl⟩
  · intro i h _; exact (phase_lead (hR i) h).2.2.2.2
  · rintro l ⟨i, hi, hl⟩ hno; exact absurd hl (hno i hi)

end Base

/-! ## The base case in a run -/

section Start

/-- **The end of phase U is clean**: from the robot-by-robot result of `SyncLinearUnify`. -/
theorem clean_of_fate {S S' : Snap n D k} {N : ℕ} (hF : S.Forest) (hG : S'.G = S.G)
    (hN : ∀ i, S.role i = .neu ∨ S.role i = .stl ∨ S.role i = .free)
    (hA : ∀ i, SyncLinearUnify.Fate S S' N i) : Clean S' := by
  have key : ∀ ld, S'.role ld = .lead → ∃ w d rc τ, S.Same w ld ∧ S.role w = .stl ∧
      SyncLinearUnify.Act S S' N w d rc τ ld := by
    intro ld hl
    rcases hA ld with ⟨h, -⟩ | ⟨w, h1, h2, -, h | ⟨d, rc, τ, ld', h⟩⟩
    · rw [hl] at h; cases h
    · have := (h.rob ld h1).2.1
      rw [hl] at this
      rcases hN ld with g | g | g <;> rw [g] at this <;> cases this
    · rcases SyncLinearUnify.roles_of hN h2 h1 with g | g
      · have := (h.stl ld h1 g).2.1; rw [hl] at this; cases this
      · have := (h.free ld h1 g).2.1
        rw [hl] at this
        split at this
        · rename_i e; subst e; exact ⟨w, d, rc, τ, h1, h2, h⟩
        · cases this
  have hrec : ∀ ld i, S'.role ld = .lead → S'.Same ld i → S'.role i = .stl →
      (S'.reg i).rec0.lsib = none ∧
        ((S'.reg i).rec0.root = true → (S'.reg i).rec0.par = none ∧ (S'.reg i).rec0.sib = none) := by
    intro ld i hl hs hi
    obtain ⟨w, d, rc, τ, h1, h2, h⟩ := key ld hl
    have hwi := h1.trans (SyncLinearUnify.same_sub hF hG hN hA hs)
    rcases SyncLinearUnify.roles_of hN h2 hwi with g | g
    · have e := (h.stl i hwi g).2.2.2.2
      rw [e]
      refine ⟨rfl, fun hr => ?_⟩
      obtain rfl : i = w := of_decide_eq_true hr
      exact ⟨h.top, h.topSib⟩
    · rcases h.free_role hwi g with g' | g' <;> rw [hi] at g' <;> cases g'
  exact ⟨fun ld hl => (key ld hl).elim fun _ ⟨_, _, _, _, _, h⟩ => h.leadEv,
    fun ld i h1 h2 h3 => (hrec ld i h1 h2 h3).1, fun ld i h1 h2 h3 => (hrec ld i h1 h2 h3).2⟩

/-- In a run different robots have different identifiers. -/
theorem snap_ids (R : Run n D k) (t : ℕ) (i j : Fin k)
    (h : ((snap R t).reg i).id = ((snap R t).reg j).id) : i = j := by
  have h1 : ∀ i, ((snap R t).reg i).id = R.lab i := fun i => by
    unfold snap; rw [view_id, R.label_eq]; rfl
  exact R.hlab ((h1 i).symm.trans (h.trans (h1 j)))

/-- **The base case in a run**, from `Unified` and `Clean` at the end of phase U. -/
theorem growInv_base (R : Run n D k) (s : ℕ)
    (hU : Unified (snap R (start s)) (snap R (slotT s 0)) (2 ^ s)) (hC : Clean (snap R (slotT s 0))) :
    GrowInv (snap R (slotT s 0)) (snap R (slotT s 0)) (2 ^ s) 0 ∧ WaitOk (snap R (slotT s 0)) :=
  ⟨growInv_zero hU (snap_ids R _) hC, waitOk_start hU.regs⟩

/-- **The base case for a stage that begins with `StageInv`.** -/
theorem growInv_start (R : Run n D k) (hs : Sync R) (s : ℕ)
    (hI : StageInv (snap R (start s)) (2 ^ s)) :
    GrowInv (snap R (slotT s 0)) (snap R (slotT s 0)) (2 ^ s) 0 ∧ WaitOk (snap R (slotT s 0)) := by
  refine growInv_base R s (SyncLinearUnify.unifyOk n D k R hs s hI) ?_
  have h := SyncLinearUnify.phaseU_fate hI (snap_ids R _) (SyncLinearUnify.crun_of_run R hs (start s)) ⟨rfl, rfl⟩
  exact clean_of_fate (S' := snap R (slotT s 0)) hI.forest rfl
    (fun i => SyncLinearUnify.stageReg_role (hI.regs i)) fun i => (h i).1

/-- **The base case of the first stage**, without any hypothesis on a snapshot. -/
theorem growInv_first (R : Run n D k) (hs : Sync R) :
    GrowInv (snap R (slotT 0 0)) (snap R (slotT 0 0)) (2 ^ 0) 0 ∧ WaitOk (snap R (slotT 0 0)) :=
  growInv_start R hs 0 (startOk n D k R hs)

end Start

/-! ## The three gaps: none of these follows from `StageInv` and `Unified` -/

section Gap
open SyncLinearUnify (edge)

/-- Two robots on one node of `twoNodes`; `a` and `b` are their registers. -/
def pair (a b : Reg) : Snap 2 1 2 where
  G := twoNodes
  pos := fun _ => 0
  reg := ![a, b]

/-- Records of a root without pointers, but possibly with sibling entries. -/
def Bare (r : NodeRec) : Prop :=
  r.par = none ∧ r.link = none ∧ r.kid = none ∧ r.root = true ∧ r.door = none ∧ r.minIn = none

theorem pair_flat {r : NodeRec} (h : Bare r) {T : ℕ} {b : Reg} (hb : b.role = .free ∨ b.role = .lead)
    (hl : b.lab = 0) : Flat (pair (stlReg 0 0 2 T r) b) := by
  obtain ⟨h1, h2, h3, h4, -, -⟩ := h
  have hr : ∀ i, (pair (stlReg 0 0 2 T r) b).role i = .stl → i = 0 := by
    intro i hi
    fin_cases i
    · rfl
    · have hi : b.role = .stl := hi
      rw [hi] at hb; rcases hb with hb | hb <;> cases hb
  refine ⟨fun i => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_,
    fun i => ⟨0, rfl, rfl, ?_⟩, fun i j hi hj _ => (hr i hi).trans (hr j hj).symm⟩
  · fin_cases i
    · exact Or.inl rfl
    · exact Or.inr hb
  · rw [hr i hi]; exact h1
  · rw [hr i hi]; exact h2
  · rw [hr i hi]; exact h3
  · rw [hr i hi]; exact h4
  · fin_cases i
    · rfl
    · exact hl.symm

theorem pair_same {a b : Reg} (h : Flat (pair a b)) (i j : Fin 2) : (pair a b).Same i j :=
  (h.same_iff i j).2 rfl

theorem pair_team {a b : Reg} (h : Flat (pair a b)) (i : Fin 2) : ((pair a b).team i).card = 2 := by
  have e : (pair a b).team i = Finset.univ := by
    ext j; simp [Snap.mem_team, pair_same h]
  rw [e]; rfl

/-- **`StageInv` and `Unified` allow any sibling entries at the root and any event of the leader.** -/
theorem gap_unified {r : NodeRec} (h : Bare r) (e : Ev) :
    StageInv (pair (stlReg 0 0 2 0 r) (freeReg 1 0 2 0)) 2 ∧
    Unified (pair (stlReg 0 0 2 0 r) (freeReg 1 0 2 0))
      (pair (stlReg 0 0 2 (G0 2) r) (leadReg 1 0 2 (G0 2) 2 1 e)) 2 := by
  have f₀ := pair_flat h (T := 0) (b := freeReg 1 0 2 0) (Or.inl rfl) rfl
  have f := pair_flat h (T := G0 2) (b := leadReg 1 0 2 (G0 2) 2 1 e) (Or.inr rfl) rfl
  refine ⟨⟨f₀.forest, fun i => ?_, fun i _ => (pair_team f₀ i).ge⟩,
    f.forest, fun i => ?_, fun i j _ => ⟨fun _ => pair_same f₀ i j, fun _ => pair_same f i j⟩, fun i hi => ?_,
    fun i _ => Or.inr ⟨1, pair_same f i 1, ⟨rfl, fun i _ hi => ?_, fun i _ => ?_, fun i _ => ?_,
      ⟨0, pair_same f 1 0, rfl, h.2.2.2.1, fun _ _ _ => rfl⟩, by rw [pair_team f]; decide⟩⟩, fun i hi => ?_, fun i hi => ?_⟩
  · fin_cases i
    · exact Or.inr (Or.inl ⟨0, r, rfl, h.2.2.2.2⟩)
    · exact Or.inr (Or.inr ⟨0, rfl⟩)
  · fin_cases i
    · exact Or.inr (Or.inl ⟨0, r, rfl, h.2.2.2.2.2⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨0, 2, 1, e, rfl⟩))
  · fin_cases i
    · cases hi
    · rfl
  · fin_cases i
    · cases hi
    · rfl
  · fin_cases i <;> rfl
  · fin_cases i
    · exact h.2.1
    · rfl
  · fin_cases i
    · cases hi
    · refine ⟨(pair_team f 1).symm, ?_⟩
      have e : (pair (stlReg 0 0 2 (G0 2) r) (leadReg 1 0 2 (G0 2) 2 1 e)).settled 1 = {0} := by
        ext j
        simp only [Snap.settled, Finset.mem_filter, Snap.mem_team, pair_same f, true_and, Finset.mem_singleton]
        fin_cases j
        · exact ⟨fun _ => rfl, fun _ => rfl⟩
        · exact ⟨fun g => (by cases g), fun g => (by cases g)⟩
      exact (congrArg Finset.card e).symm
  · fin_cases i
    · exact h.2.2.2.2.1
    · cases hi

/-- `GrowInv` at `j = 0` gives `Clean` for the root and the leader. -/
theorem clean_of_growInv {S : Snap n D k} {N : ℕ} (h : GrowInv S S N 0) (hR : ∀ i, PhaseReg N (G0 N) (S.reg i))
    {ld : Fin k} (hl : S.role ld = .lead) : (S.reg ld).ev = .no ∧
      ∀ i, S.role i = .stl → (S.reg i).lab = (S.reg ld).lab → (S.reg i).rec0.lsib = none ∧
        ((S.reg i).rec0.root = true → (S.reg i).rec0.par = none ∧ (S.reg i).rec0.sib = none) := by
  have hL : (S.reg ld).mode = .idle ∧ (S.reg ld).probe = 0 ∧ (S.reg ld).claim = 0 := by
    have hl : (S.reg ld).role = .lead := hl
    rcases hR ld with g | ⟨lab, r, g, -⟩ | ⟨lab, g⟩ | ⟨lab, s, t, e, g⟩ <;> rw [g] at hl ⊢
    · cases hl
    · cases hl
    · cases hl
    · exact ⟨rfl, rfl, rfl⟩
  obtain ⟨b, w, r, τ, -, -, -, h4, -, -, -, h8⟩ := leadInv_data (h.lead ld hl) hL.2.1 hL.2.2
  unfold ModeInv at h8
  rw [hL.1] at h8
  refine ⟨?_, fun i hi hlab => ?_⟩
  · rcases h8.2.2.2.2.2.2 with g | g
    · exact g.2
    · exact absurd g.1 (by omega)
  · have ho : OwnSite S (S.reg ld).lab (i, false) := ⟨⟨hi, fun g => by cases g⟩, hlab⟩
    refine ⟨(h4.plain _ ho).2.1, fun hr => ?_⟩
    have e := h4.oneRoot _ ho hr
    have h9 := h4.rootRec
    rw [← e] at h9; exact h9.2

/-- **The base case does not follow from `StageInv` and `Unified`**: the root may have a sibling entry
(1), or one for a link (2), or the leader an event (3).  These are snapshots, not claimed to occur in a
run. -/
theorem gap_flat :
    (∃ S₀ S : Snap 2 1 2, StageInv S₀ 2 ∧ Unified S₀ S 2 ∧ ¬ GrowInv S S 2 0 ∧
      (S.reg 0).rec0.sib ≠ none) ∧
    (∃ S₀ S : Snap 2 1 2, StageInv S₀ 2 ∧ Unified S₀ S 2 ∧ ¬ GrowInv S S 2 0 ∧
      (S.reg 0).rec0.lsib ≠ none) ∧
    ∃ S₀ S : Snap 2 1 2, StageInv S₀ 2 ∧ Unified S₀ S 2 ∧ ¬ GrowInv S S 2 0 ∧
      (S.reg 1).ev ≠ .no := by
  have key : ∀ (r : NodeRec) (e : Ev), Bare r → (r.sib ≠ none ∨ r.lsib ≠ none ∨ e ≠ .no) →
      ¬ GrowInv (pair (stlReg 0 0 2 (G0 2) r) (leadReg 1 0 2 (G0 2) 2 1 e))
        (pair (stlReg 0 0 2 (G0 2) r) (leadReg 1 0 2 (G0 2) 2 1 e)) 2 0 := by
    intro r e hr hn h
    obtain ⟨h1, h2⟩ := clean_of_growInv h (gap_unified hr e).2.regs (ld := 1) rfl
    obtain ⟨h3, h4⟩ := h2 0 rfl rfl
    rcases hn with g | g | g
    · exact g (h4 hr.2.2.2.1).2
    · exact g h3
    · exact g h1
  have b1 : Bare { root := true, sib := some 0 } := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have b2 : Bare { root := true, lsib := some 0 } := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have b3 : Bare { root := true } := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨⟨_, _, (gap_unified b1 .no).1, (gap_unified b1 .no).2,
      key _ _ b1 (Or.inl (by simp)), ?_⟩,
    ⟨_, _, (gap_unified b2 .no).1, (gap_unified b2 .no).2,
      key _ _ b2 (Or.inr (Or.inl (by simp))), ?_⟩,
    ⟨_, _, (gap_unified b3 .big).1, (gap_unified b3 .big).2,
      key _ _ b3 (Or.inr (Or.inr (by simp))), ?_⟩⟩
  · exact fun g => by cases g
  · exact fun g => by cases g
  · exact fun g => by cases g

/-- A tree of two nodes whose flagged root, robot `0`, has a parent pointer to robot `1`; robot `2` with
the register `b` stands on the node of robot `0`. -/
def low (T : ℕ) (b : Reg) : Snap 2 1 3 where
  G := edge
  pos := ![0, 1, 0]
  reg := ![stlReg 0 0 2 T { root := true, par := some 0 }, stlReg 1 0 2 T { kid := some 0 }, b]

variable {T : ℕ} {b : Reg}

theorem low_stl (hb : b.role = .free ∨ b.role = .lead) (i : Fin 3) :
    (low T b).role i = .stl ↔ i ≠ 2 := by
  fin_cases i
  · exact ⟨fun _ => by decide, fun _ => rfl⟩
  · exact ⟨fun _ => by decide, fun _ => rfl⟩
  · refine ⟨fun h => ?_, fun h => absurd rfl h⟩
    have h : b.role = .stl := h
    rw [h] at hb; rcases hb with hb | hb <;> cases hb

theorem low_points (hb : b.role = .free ∨ b.role = .lead) (i : Fin 3) (c : Bool) (j : Fin 3) :
    (low T b).Points i c j ↔ i = 0 ∧ c = true ∧ j = 1 := by
  constructor
  · rintro ⟨h0, h0', p, h1, h2⟩
    have h0 := (low_stl hb i).1 h0
    have h0' := (low_stl hb j).1 h0'
    fin_cases i
    · cases c
      · cases h1
      · cases h1
        refine ⟨rfl, rfl, ?_⟩
        fin_cases j
        · exact absurd h2 (by decide : ¬ (low 0 (freeReg 2 0 2 0)).hop 0 0 = some 0)
        · rfl
        · exact absurd rfl h0'
    · cases c <;> cases h1
    · exact absurd rfl h0
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨rfl, rfl, 0, rfl, (by decide : (low 0 (freeReg 2 0 2 0)).hop 0 0 = some 1)⟩

theorem low_same (hb : b.role = .free ∨ b.role = .lead) (i j : Fin 3) : (low T b).Same i j := by
  have h1 : (low T b).Same 0 1 := .rel _ _ (Or.inl ⟨true, (low_points hb 0 true 1).2 ⟨rfl, rfl, rfl⟩⟩)
  have h2 : (low T b).Same 2 0 := .rel _ _ (Or.inr ⟨hb, rfl, rfl⟩)
  have h : ∀ i, (low T b).Same i 0 := by
    intro i
    fin_cases i
    exacts [Snap.Same.refl _, h1.symm, h2]
  exact (h i).trans (h j).symm

theorem low_neu (hb : b.role = .free ∨ b.role = .lead) (i : Fin 3) : (low T b).role i ≠ .neu := by
  fin_cases i
  · exact fun h => by cases h
  · exact fun h => by cases h
  · intro h
    have h : b.role = .neu := h
    rw [h] at hb; rcases hb with hb | hb <;> cases hb

theorem low_forest (hb : b.role = .free ∨ b.role = .lead) (hl : b.lab = 0) : (low T b).ForestButTop := by
  classical
  have hs := low_stl (T := T) hb
  have hn := low_neu (T := T) hb
  have hp := low_points (T := T) hb
  refine ⟨fun i j h h1 h2 => ?_, fun i h => ?_, fun i c hi h => ?_, fun j hj => ?_, fun i _ => ?_, fun i _ => ?_,
    fun i _ => ⟨0, low_same hb _ _, ?_⟩⟩
  · have g1 := (hs i).1 (h1.resolve_right (hn i))
    have g2 := (hs j).1 (h2.resolve_right (hn j))
    fin_cases i <;> fin_cases j <;> first
      | exact absurd rfl h
      | exact absurd rfl g1
      | exact absurd rfl g2
      | exact (by decide : ¬ (0 : Fin 2) = 1)
      | exact (by decide : ¬ (1 : Fin 2) = 0)
  · fin_cases i
    · rcases h with h | h <;> cases h
    · rcases h with h | h <;> cases h
    · exact ⟨0, rfl, rfl⟩
  · refine ⟨1, (hp i c 1).2 ?_⟩
    have g := (hs i).1 hi
    fin_cases i
    · cases c
      · exact absurd rfl h
      · exact ⟨rfl, rfl, rfl⟩
    · cases c <;> exact absurd rfl h
    · exact absurd rfl g
  · have g := (hs j).1 hj
    fin_cases j
    · exact ⟨[], List.nodup_nil, fun x => by simp [hp], rfl⟩
    · refine ⟨[(0, true)], by simp, fun x => ?_, ?_⟩
      · rw [hp]; obtain ⟨x, c⟩ := x; simp
      · exact ⟨rfl, rfl⟩
    · exact absurd rfl g
  · have h1 : (low T b).edges i = {(0, true)} := by
      ext ⟨x, c⟩
      simp only [Snap.edges, Finset.mem_filter, Finset.mem_univ, true_and, low_same hb, Finset.mem_singleton]
      constructor
      · rintro ⟨g1, g2⟩
        have g1 := (hs x).1 g1
        fin_cases x
        · cases c
          · exact absurd rfl g2
          · rfl
        · cases c <;> exact absurd rfl g2
        · exact absurd rfl g1
      · intro g; cases g; exact ⟨rfl, fun g => by cases g⟩
    have h2 : (low T b).settled i = {0, 1} := by
      ext x
      simp only [Snap.settled, Finset.mem_filter, Snap.mem_team, low_same hb, true_and, hs]
      revert x; decide
    rw [h1, h2]; rfl
  · refine ⟨0, ⟨low_same hb _ _, rfl, rfl⟩, ?_⟩
    rintro y ⟨-, g, h⟩
    have g := (hs y).1 g
    fin_cases y
    · rfl
    · cases h
    · exact absurd rfl g
  · fin_cases i
    · rfl
    · rfl
    · exact hl.symm

/-- **Without the clause `Forest.top` the parent pointer of the flagged root is a further gap.**  The first
conjunct lists the other clauses of `StageInv S₀ 2` (`ForestButTop`, `regs`, `size`), the third the other
clauses of `Unified S₀ S 2` (`ForestButTop`, `regs`, `same`, `lead0`, `comp`, `count`, `doors`).  `GrowInv` at
`j = 0` fails, because the flagged root of `S` has a parent pointer. -/
theorem gap_low : ∃ S₀ S : Snap 2 1 3,
    (S₀.ForestButTop ∧ (∀ i, StageReg 2 (S₀.reg i)) ∧ ∀ i, S₀.role i = .free → 2 ≤ (S₀.team i).card) ∧
    ¬ S₀.RootTop ∧
    (S.ForestButTop ∧ (∀ i, PhaseReg 2 (G0 2) (S.reg i)) ∧
      (∀ i j, S.role i ≠ .neu → (S.Same i j ↔ S₀.Same i j)) ∧
      (∀ i, S.role i = .lead → S₀.role i = .free) ∧
      (∀ i, S.role i ≠ .neu → (2 * 2 ≤ (S.team i).card ∧ ∀ j, S.Same i j → S.role j ≠ .lead) ∨
        ∃ ld, S.Same i ld ∧ ActiveAt S 2 ld) ∧
      (∀ i, S.role i = .lead → (S.reg i).s = (S.team i).card ∧ (S.reg i).t = (S.settled i).card) ∧
      ∀ i, S.role i = .stl → (S.reg i).rec0.door = none) ∧
    ¬ GrowInv S S 2 0 ∧ (S.reg 0).rec0.root = true ∧ (S.reg 0).rec0.par ≠ none := by
  classical
  have c₀ : (freeReg 2 0 2 0).role = .free ∨ (freeReg 2 0 2 0).role = .lead := Or.inl rfl
  have c : (leadReg 2 0 2 (G0 2) 3 2 .no).role = .free ∨ (leadReg 2 0 2 (G0 2) 3 2 .no).role = .lead :=
    Or.inr rfl
  have ht : ∀ {T b}, (b.role = .free ∨ b.role = .lead) → ∀ i, ((low T b).team i).card = 3 := by
    intro T b hb i
    have e : (low T b).team i = Finset.univ := by ext j; simp [Snap.mem_team, low_same hb]
    rw [e]; rfl
  have hP : ∀ i, PhaseReg 2 (G0 2) ((low (G0 2) (leadReg 2 0 2 (G0 2) 3 2 .no)).reg i) := by
    intro i
    fin_cases i
    · exact Or.inr (Or.inl ⟨0, _, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨0, _, rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨0, 3, 2, .no, rfl⟩))
  refine ⟨low 0 (freeReg 2 0 2 0), low (G0 2) (leadReg 2 0 2 (G0 2) 3 2 .no),
    ⟨low_forest c₀ rfl, fun i => ?_, fun i _ => by rw [ht c₀]; decide⟩, fun h => ?_, ?_, fun h => ?_,
    rfl, fun g => by cases g⟩
  rotate_left 2
  · refine ⟨low_forest c rfl, hP, fun i j _ => ⟨fun _ => low_same c₀ i j, fun _ => low_same c i j⟩,
      fun i hi => ?_, fun i _ => Or.inr ⟨2, low_same c i 2, ⟨rfl, fun i _ hi => ?_, fun i _ => ?_, fun i _ => ?_,
        ⟨0, low_same c 2 0, rfl, rfl, fun i _ hi => ?_⟩, by rw [ht c]; decide⟩⟩, fun i hi => ?_, fun i hi => ?_⟩
    · fin_cases i
      · cases hi
      · cases hi
      · rfl
    · fin_cases i
      · cases hi
      · cases hi
      · rfl
    · fin_cases i <;> rfl
    · fin_cases i <;> rfl
    · fin_cases i
      · exact absurd rfl hi
      · exact absurd rfl hi
      · rfl
    · fin_cases i
      · cases hi
      · cases hi
      · refine ⟨(ht c 2).symm, ?_⟩
        have e : (low (G0 2) (leadReg 2 0 2 (G0 2) 3 2 .no)).settled 2 = {0, 1} := by
          ext x
          simp only [Snap.settled, Finset.mem_filter, Snap.mem_team, low_same c, true_and, low_stl c]
          revert x; decide
        exact (congrArg Finset.card e).symm
    · fin_cases i
      · rfl
      · rfl
      · cases hi
  · have := (((clean_of_growInv h hP (ld := 2) rfl).2 0 rfl rfl).2 rfl).1; cases this
  · fin_cases i
    · exact Or.inr (Or.inl ⟨0, _, rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨0, _, rfl, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨0, rfl⟩)
  · have := (h 0 rfl rfl).1; cases this

end Gap

/-! ## The UNCOVER tour -/

section Uncover
variable {S S' : Snap n D k} {N T₀ l : ℕ} {ld : Fin k} {b : Fin n} {sn : ℕ → Snap n D k}

/-- **The pointers determine the tree**, if different sites are on different nodes. -/
theorem rep_unique (hap : ∀ x y v, IsSite S x → IsSite S y → sitePos S x = some v → sitePos S y = some v → x = y)
    (F : Kids (Site k)) : ∀ y o F', (∀ x ∈ F.sites, IsSite S x) → (∀ x ∈ F'.sites, IsSite S x) →
      Rep S none y o F → Rep S none y o F' → F' = F := by
  induction F with
  | nil =>
    intro y o F' _ _ h h'
    cases F' with
    | nil => rfl
    | node x a b => obtain ⟨p, v, u, g, -⟩ := h'; rw [show o = none from h] at g; cases g
  | node x a b iha ihb =>
    intro y o F' hs hs' h h'
    obtain ⟨p, v, u, h1, h2, h3, h4, h5, h6, h7⟩ := h
    cases F' with
    | nil => rw [show o = none from h'] at h1; cases h1
    | node x' a' b' =>
      obtain ⟨p', v', u', g1, g2, g3, g4, g5, g6, g7⟩ := h'
      rw [h1] at g1; cases g1
      rw [h2] at g2; cases g2
      rw [h3] at g3; cases g3
      simp only [Kids.sites, List.mem_cons, List.mem_append] at hs hs'
      obtain rfl := hap x' x u (hs' _ (Or.inl rfl)) (hs _ (Or.inl rfl)) g4 h4
      rw [iha _ _ a' (fun z hz => hs z (Or.inr (Or.inl hz))) (fun z hz => hs' z (Or.inr (Or.inl hz))) h6 g6,
        ihb _ _ b' (fun z hz => hs z (Or.inr (Or.inr hz))) (fun z hz => hs' z (Or.inr (Or.inr hz))) h7 g7]

/-- **The tree of the next slot is the old one with its sites renamed.** -/
theorem moved_tree {σ : Site k → Site k} {d d' : Prop} {r r' : Site k} {τ τ' : Kids (Site k)}
    (hG : S'.G = S.G) (hM : Moved S S' l σ) (hT : TreeInv S l none d r τ) (hT' : TreeInv S' l none d' r' τ')
    (hap : ∀ x y v, IsSite S' x → IsSite S' y → sitePos S' x = some v → sitePos S' y = some v → x = y) :
    τ' = kmap σ τ := by
  obtain ⟨a, ha, hrep⟩ := hT.shape
  obtain ⟨a', ha', hrep'⟩ := hT'.shape
  have hs : ∀ x, x = r ∨ x ∈ a.sites → OwnSite S l x := by
    intro x hx; refine (hT.all x).1 ?_; rw [ha]; simpa [Kids.sites] using hx
  have hs' : ∀ x ∈ a'.sites, IsSite S' x := by
    intro x hx; refine ((hT'.all x).1 ?_).1; rw [ha']; simp [Kids.sites, hx]
  obtain ⟨o1, o2, -⟩ := hM.own r (hs r (Or.inl rfl))
  obtain rfl : σ r = r' := hT'.oneRoot _ o1 (by rw [o2]; exact hT.rootRec.1)
  have h1 : Rep S' none (σ r) (kidOf S' none (σ r)) (kmap σ a) := by
    refine Eq.mp ?_ (rep_kmap hG σ a r _ (fun x hx => (hM.own x (hs x hx)).2) hrep)
    unfold kidOf; dsimp only; rw [o2]
  rw [ha, ha', rep_unique hap (kmap σ a) _ _ a' (fun x hx => ?_) hs' h1 hrep']
  · rfl
  · rw [sites_kmap] at hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
    exact (hM.own z (hs z (Or.inr hz))).1.1

/-- **The leader with the register `L` is at the node `b`, and `c` entries of the tour are left**, for
every tree that the snapshot has for the label `l`. -/
def AtLeft (S : Snap n D k) (l : ℕ) (b : Fin n) (L : Reg) (c : ℕ) : Prop :=
  ∀ (d : Prop) (r : Site k) (τ : Kids (Site k)), TreeInv S l none d r τ →
    ∃ pre v post, τ.tour = pre ++ v :: post ∧ sitePos S v.site = some b ∧ AtVisit S L v ∧ post.length = c

/-- What a slot of UNCOVER leaves: `L` and `L'` are the registers of the leader before and after it. -/
def UncStep (S' : Snap n D k) (l : ℕ) (ld : Fin k) (L : Reg) (c : ℕ) : Prop :=
  (S'.role ld ≠ .lead ∧ L.ev ≠ .quota) ∨
  (S'.role ld = .lead ∧ (S'.reg ld).t = L.t ∧ (S'.reg ld).lab = l ∧ (S'.reg ld).probe = 0 ∧
    (S'.reg ld).claim = 0 ∧
    (((S'.reg ld).mode = .uncover ∧ (S'.reg ld).ev = L.ev ∧
        ∃ c' < c, AtLeft S' l (S'.pos ld) (S'.reg ld) c') ∨
      (L.ev = .quota ∧ (S'.reg ld).mode = .cover ∧ (S'.reg ld).ev = .no ∧ (S'.reg ld).dep = 0 ∧
        (S'.reg ld).down = true ∧ (S'.reg ld).pend = false ∧ (S'.reg ld).wait = false) ∨
      (L.ev ≠ .quota ∧ (S'.reg ld).mode = .idle ∧ (S'.reg ld).ev = L.ev)))

/-- **One slot of UNCOVER is one step of the tour.** -/
theorem unc_step {j : ℕ} (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ l ld b)
    (hcar : ((sn 0).reg ld).carry = true) (hI : LeadInv (sn 0) N j ld)
    (hm : ((sn 0).reg ld).mode = .uncover ∨ (((sn 0).reg ld).mode = .ret ∧ ((sn 0).reg ld).dep = 0))
    (hap : ∀ x y v, IsSite (sn 8) x → IsSite (sn 8) y → sitePos (sn 8) x = some v → sitePos (sn 8) y = some v →
      x = y) {c : ℕ} (hA : AtLeft (sn 0) l b (unStart ((sn 0).reg ld)) c) :
    UncStep (sn 8) l ld ((sn 0).reg ld) c := by
  obtain ⟨hp, hc, -⟩ := leadInv_zero hI (hm.elim (fun g => Or.inr (Or.inl g)) fun g => Or.inl g.1)
  obtain ⟨b', w₀, r, τ, -, -, -, h4, h5, h6, h7, -⟩ := leadInv_data hI hp hc
  obtain rfl : ((sn 0).reg ld).lab = l := h.lab
  obtain ⟨hmv, hgot⟩ := h.rest2 ld (by rw [h.lead]; decide)
  obtain ⟨pre, v, post, t1, h2, t3, t5⟩ := hA _ r τ h4
  have hvt : v ∈ τ.tour := by rw [t1]; simp
  obtain ⟨h1, -⟩ := tour_own h4 hvt
  obtain ⟨z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14, z15, -⟩ :=
    unStart_spec ((sn 0).reg ld) hm hgot hmv
  rcases unc_slot hsn h hcar hgot hmv hp hc hm h1 h2 with ⟨σ, a, u1, hR, -, -⟩ | ⟨i₀, hS⟩
  swap
  · refine Or.inl ⟨by unfold Snap.role; rw [hS.lead.1]; exact (by decide : Role.stl ≠ Role.lead), fun g => ?_⟩
    have c1 := crew_le h4 h.only hS.nofree {i₀} (by simpa using hS.own)
    rw [Finset.card_singleton, h5, h6] at c1
    unfold EventOk at h7; rw [g] at h7; dsimp only at h7; omega
  obtain ⟨⟨y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11⟩, hcase⟩ :=
    visit_spec (unStart ((sn 0).reg ld)) a z1 z2
  rw [u1] at hcase
  have hG := hsn.graph 8 le_rfl
  generalize visitRes (unStart ((sn 0).reg ld)) a = Y at *
  generalize unStart ((sn 0).reg ld) = Z at *
  have hq : nextQ Z (siteRec (sn 0) v.site) = nxt (sn 0) v := by
    unfold nextQ
    obtain ⟨-, q2, q3⟩ := t3
    unfold nxt at q3 ⊢
    cases hca : v.came with
    | none => rw [q2, hca]; rfl
    | some x => rw [q2, hca, ite_eq_right (by simp), q3 (by rw [hca]; simp), hca]
  rw [hq] at hcase
  have hnx := tour_next h4 t1
  obtain ⟨hL, hP⟩ := hR.lead
  refine Or.inr ⟨by unfold Snap.role; rw [hL]; exact y1.trans (z3.trans h.lead), by rw [hL]; exact y10.trans z12,
    by rw [hL]; exact y5.trans z7, by rw [hL]; exact y3.trans (z5.trans hp),
    by rw [hL]; exact y4.trans (z6.trans hc), ?_⟩
  have hgoon : ∀ w' post' v', post = w' :: post' → sitePos (sn 0) w'.site = some v' →
      goTo (sn 0) b Y.mv = v' → Y.mode = .uncover → Y.ev = Z.ev → AtVisit (sn 0) (endLead Y) w' →
      ((sn 8).reg ld).mode = .uncover ∧ ((sn 8).reg ld).ev = ((sn 0).reg ld).ev ∧
        ∃ c' < c, AtLeft (sn 8) ((sn 0).reg ld).lab ((sn 8).pos ld) ((sn 8).reg ld) c' := by
    intro w' post' v' q1 q2 q3 q4 q5 q6
    obtain ⟨o1, o2⟩ := tour_own h4 (show w' ∈ τ.tour by rw [t1, q1]; simp)
    refine ⟨by rw [hL]; exact q4, by rw [hL]; exact q5.trans z14, post'.length, by rw [← t5, q1]; simp, ?_⟩
    intro d r' τ' hT'
    rw [moved_tree hG hR.moved h4 hT' hap]
    refine ⟨(pre ++ [v]).map (vmap σ), vmap σ w', post'.map (vmap σ), ?_, ?_, ?_, by simp⟩
    · rw [tour_kmap, t1, q1]; simp
    · rw [hP, q3]; exact (hR.moved.own _ o1).2.2.trans q2
    · have := atVisit_vmap hR.moved o1 o2 q6
      rw [hL]; exact this
  rcases hcase with ⟨p, q1, q2, q3, q4, q5, q6⟩ | ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ | ⟨q1, q2, q3, q4, q5⟩
  · left
    rcases hnx with ⟨-, g, -⟩ | ⟨w', post', g1, g⟩
    · rw [q1] at g; cases g
    rcases g with ⟨p', x, u, g2, g3, g4, g5, g6, g7⟩ | ⟨g, -⟩
    swap
    · rw [q1] at g; cases g
    rw [q1] at g2; cases g2
    rw [h2] at g5; cases g5
    refine hgoon w' post' u g1 g7 (by rw [q4]; exact goTo_hop g6) q2 q3 ⟨?_, ?_, fun g => absurd g3 g⟩
    · change newDep Y = _; rw [q5, g4, t3.1]
    · rw [g3]; exact q6
  · left
    rcases hnx with ⟨-, -, g⟩ | ⟨w', post', g1, g⟩
    · exact absurd (t3.1.trans g) q2
    rcases g with ⟨p', x, u, g2, -⟩ | ⟨-, g2, g3, p, u, v', g4, g5, g6, g7⟩
    · rw [q1] at g2; cases g2
    rw [h2] at g5; cases g5
    refine hgoon w' post' v' g1 g6 (by rw [q5, g4]; exact goTo_hop g7) q3 q4 ⟨?_, ?_, fun _ => ?_⟩
    · change newDep Y = _
      rw [q6 (by rw [q5, g4]; simp), t3.1, g2]; rfl
    · rw [g3]; exact q7
    · unfold nxt; rw [g3]; exact q8
  · right
    rcases q5 with ⟨e1, e2, e3, e4, e5, e6⟩ | ⟨e1, e2, e3⟩
    · exact Or.inl ⟨z14.symm.trans e1, by rw [hL]; exact e2, by rw [hL]; exact e3, by rw [hL]; exact q4,
        by rw [hL]; exact e4, by rw [hL]; exact e5, by rw [hL]; exact e6⟩
    · exact Or.inr ⟨by rw [← z14]; exact e1, by rw [hL]; exact e2, by rw [hL]; exact e3.trans z14⟩

theorem unStart_unc {Y : Reg} (h : Y.mode = .uncover) : unStart Y = Y := by
  unfold unStart; exact ite_eq_right fun g => by rw [h] at g; cases g.1

/-- **The beginning of the tour**: `2m - 2` entries are left. -/
theorem atLeft_start {j m : ℕ} {e : Ev} (hI : LeadInv S N j ld) (hU : UncoverAt S ld m e)
    (hap : ∀ x y v, IsSite S x → IsSite S y → sitePos S x = some v → sitePos S y = some v → x = y) :
    0 < m ∧ AtLeft S (S.reg ld).lab (S.pos ld) (unStart (S.reg ld)) (2 * m - 2) := by
  obtain ⟨hd, hm⟩ := hU.mode
  obtain ⟨hp, hc, -⟩ := leadInv_zero hI (hm.elim Or.inl fun g => Or.inr (Or.inl g.1))
  obtain ⟨b, w, r, τ, h1, h2, h3, h4, h5, -, -, h8⟩ := leadInv_data hI hp hc
  have hw : w = r := by
    unfold ModeInv at h8
    rcases hm with hm | ⟨hm, -⟩
    · rw [hm] at h8
      obtain ⟨-, -, -, -, -, v, m3, m4, m5⟩ := h8
      exact m4.symm.trans (tour_root h4 m3 (m5.symm.trans hd))
    · rw [hm] at h8
      obtain ⟨-, -, -, -, pre, v, post, m2, m3, m4, -⟩ := h8
      exact m3.symm.trans (tour_root h4 (by rw [m2]; simp) (m4.1.symm.trans hd))
  have hM : Moved S S (S.reg ld).lab id :=
    ⟨fun x h => ⟨h, rfl, rfl⟩, fun y h => ⟨y, h, rfl⟩, fun x y _ _ h => h⟩
  have hs : ∀ {d r' τ'}, TreeInv S (S.reg ld).lab none d r' τ' → τ'.sites.length = m := by
    intro d r' τ' hT'
    rw [moved_tree rfl hM h4 hT' hap, sites_kmap, List.length_map, h5, hU.t]
  refine ⟨?_, fun d r' τ' hT' => ?_⟩
  · have := hs h4
    obtain ⟨a, ha, -⟩ := h4.shape
    rw [ha] at this; simp [Kids.sites] at this; omega
  · have h9 := tour_length hT'
    rw [hs hT'] at h9
    obtain rfl : r = r' := hT'.oneRoot _ (by rw [← hw]; exact h1) h4.rootRec.1
    obtain ⟨a, ha, -⟩ := hT'.shape
    refine ⟨[], ⟨r, 0, none⟩, Kids.walk r 0 a, by rw [ha]; rfl, by rw [← hw, h3]; exact h2, ?_, ?_⟩
    · unfold unStart
      split
      · exact ⟨hd, rfl, fun g => absurd rfl g⟩
      · rename_i g
        rcases hm with hm | ⟨-, hm, -⟩
        · exact absurd ⟨hm, hd⟩ g
        · exact ⟨hd, hm, fun g => absurd rfl g⟩
    · rw [ha] at h9
      simp only [Kids.tour, List.length_cons] at h9
      omega

/-- **The UNCOVER tour in a run**, with `c` entries left: it ends within `c + 1` slots. -/
theorem unc_tour (R : Run n D k) (hs : Sync R) (s : ℕ)
    (hU : Unified (snap R (start s)) (snap R (slotT s 0)) (2 ^ s))
    (h : ∀ j' < growSlots s, GrowInv (snap R (slotT s 0)) (snap R (slotT s j')) (2 ^ s) j')
    (i : Fin k) (e : Ev) (m : ℕ) : ∀ c j, j + (c + 1) < growSlots s →
      (snap R (slotT s j)).role i = .lead → ((snap R (slotT s j)).reg i).t = m →
      ((snap R (slotT s j)).reg i).ev = e →
      (((snap R (slotT s j)).reg i).mode = .uncover ∨
        (((snap R (slotT s j)).reg i).mode = .ret ∧ ((snap R (slotT s j)).reg i).dep = 0)) →
      AtLeft (snap R (slotT s j)) ((snap R (slotT s j)).reg i).lab ((snap R (slotT s j)).pos i)
        (unStart ((snap R (slotT s j)).reg i)) c →
      ∃ j', j < j' ∧ j' ≤ j + (c + 1) ∧
        (((snap R (slotT s j')).role i ≠ .lead ∧ e ≠ .quota) ∨
          ((snap R (slotT s j')).role i = .lead ∧ ((snap R (slotT s j')).reg i).t = m ∧
            ((snap R (slotT s j')).reg i).probe = 0 ∧ ((snap R (slotT s j')).reg i).claim = 0 ∧
            ((e = .quota ∧ ((snap R (slotT s j')).reg i).mode = .cover ∧
                ((snap R (slotT s j')).reg i).ev = .no ∧ ((snap R (slotT s j')).reg i).dep = 0 ∧
                ((snap R (slotT s j')).reg i).down = true ∧ ((snap R (slotT s j')).reg i).pend = false ∧
                ((snap R (slotT s j')).reg i).wait = false) ∨
              (e ≠ .quota ∧ ((snap R (slotT s j')).reg i).mode = .idle ∧
                ((snap R (slotT s j')).reg i).ev = e)))) := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro j hj h1 h2 h3 h4 h5
    have hg := h j (by omega)
    obtain ⟨hsn, hid⟩ := slotRun_run R hs s j hU (by omega) hg
    have hI := hg.lead i h1
    obtain ⟨hp, hc, hr⟩ := leadInv_zero hI (h4.elim (fun g => Or.inr (Or.inl g)) fun g => Or.inl g.1)
    have hcar : ((snap R (slotT s j)).reg i).carry = true := by
      rcases hg.carry i h1 with ⟨g, -⟩ | g
      · rcases h4 with h4 | ⟨h4, -⟩ <;> rw [h4] at g <;> cases g
      · exact g
    have e8 : slotT s (j + 1) = slotT s j + 8 := by unfold slotT; omega
    have hg' := h (j + 1) (by omega)
    have hap := hg'.apart
    rw [e8] at hap
    have hst := unc_step hsn (growInv_treeOk hg hid h1 hr) hcar hI h4 hap h5
    unfold UncStep at hst
    rw [← e8] at hst
    change (_ ∧ ((snap R (slotT s j)).reg i).ev ≠ .quota) ∨ (_ ∧ _ = ((snap R (slotT s j)).reg i).t ∧ _) at hst
    rcases hst with ⟨g1, g2⟩ | ⟨g1, g2, g3, g4, g5, g6⟩
    · exact ⟨j + 1, by omega, by omega, Or.inl ⟨g1, by rw [← h3]; exact g2⟩⟩
    · rcases g6 with ⟨q1, q2, c', q3, q4⟩ | ⟨q1, q2⟩ | ⟨q1, q2, q3⟩
      · obtain ⟨j', k1, k2, k3⟩ := ih c' q3 (j + 1) (by omega) g1 (g2.trans h2) (q2.trans h3) (Or.inl q1)
          (by rw [unStart_unc q1, g3]; exact q4)
        exact ⟨j', by omega, by omega, k3⟩
      · exact ⟨j + 1, by omega, by omega, Or.inr ⟨g1, g2.trans h2, g4, g5, Or.inl ⟨h3.symm.trans q1, q2⟩⟩⟩
      · exact ⟨j + 1, by omega, by omega, Or.inr ⟨g1, g2.trans h2, g4, g5,
          Or.inr ⟨by rw [← h3]; exact q1, q2, q3.trans h3⟩⟩⟩

end Uncover

/-! ## From the end of the last tour to the end of the phase -/

section Late
variable {S₀ : Snap n D k} {N T l : ℕ} {e : Ev} {a : Reg} {co : List Reg} {deg : ℕ} {rv : ℕ → ℕ}

/-- The register of a leader that has stopped with the event `e`. -/
def IdleReg (N T : ℕ) (e : Ev) (a : Reg) : Prop :=
  a.role = .lead ∧ a.mode = .idle ∧ a.ev = e ∧ a.probe = 0 ∧ a.claim = 0 ∧ a.mv = none ∧ a.N = N ∧
    a.T = T ∧ a.fresh = false

theorem idle_leader (h : IdleReg N T e a) (h1 : G0 N < T) (h2 : T < L0 N) (r : ℕ) :
    IdleReg N T e (leader deg rv a co r).1 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h
  have hs : leadStart a = a := by
    unfold leadStart
    rw [ite_eq_right (by simp [a7, a8]; omega), ite_eq_right (by simp [a7, a8]; omega)]
  unfold leader
  rw [ite_eq_right (by simp [a4])]
  split
  · rw [ite_eq_right (by simp [a4])]
    simp only [a6, a5]
    exact ⟨a1, a2, a3, a4, rfl, rfl, a7, a8, a9⟩
  · dsimp only
    rw [hs, ite_eq_right (by simp [a5]), ite_eq_right (by simp [a5]), a2]
    dsimp only
    unfold linkStep
    rw [a2]
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩

/-- A tick of the clock in phase G, its last one included. -/
theorem tick_phase (hN : a.N = N) (hT : a.T = T) (h1 : G0 N ≤ T) (h2 : T < L0 N) :
    tick a = if T + 1 = L0 N then SyncLinearDesign.norm { a with T := T + 1 } else { a with T := T + 1 } := by
  have h3 : L0 N < SyncLinearDesign.LE N := by unfold SyncLinearDesign.LE L2 L1; omega
  subst hN hT
  unfold tick
  dsimp only
  rw [ite_eq_right (by simp; omega)]
  by_cases h : a.T + 1 = L0 a.N
  · rw [ite_eq_left (by simp [h]), ite_eq_left h]
  · rw [ite_eq_right (by simp [h]; omega), ite_eq_right h]

theorem idle_core (h : IdleReg N T e a) (h1 : G0 N < T) (h2 : T < L0 N) (i : ℕ) :
    IdleReg N (T + 1) e { (core deg rv a co).1 with id := i } := by
  have h3 := idle_leader (deg := deg) (rv := rv) (co := co) h h1 h2 (T % 8)
  have hc : core deg rv a co = (tick (leader deg rv a co (T % 8)).1, (leader deg rv a co (T % 8)).2) := by
    unfold core
    simp only [h.1, h.2.2.2.2.2.2.2.2, h.2.2.2.2.2.2.2.1, Bool.false_eq_true, ite_false, reduceCtorEq, beq_iff_eq,
      Bool.and_false, Bool.false_and, decide_false, show (Role.lead == Role.stl) = false from rfl]
    exact ite_eq_right (by rw [h3.1]; decide)
  rw [hc]
  dsimp only
  generalize (leader deg rv a co (T % 8)).1 = x at h3
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h3
  rw [tick_phase a7 a8 (by omega) h2]
  split
  · unfold SyncLinearDesign.norm
    dsimp only
    rw [a1]
    exact ⟨rfl, rfl, a3, rfl, rfl, rfl, a7, rfl, rfl⟩
  · exact ⟨a1, a2, a3, a4, a5, a6, a7, rfl, a9⟩

theorem norm_role (a : Reg) : (SyncLinearDesign.norm a).role = a.role := by
  unfold SyncLinearDesign.norm; cases h : a.role <;> first | exact h | rfl

/-- Nobody becomes a leader in phase G, its last round included. -/
theorem core_nonlead (h : Good N T a) (hr : a.role ≠ .lead) (hco : ∀ b ∈ co, Good N T b)
    (h1 : G0 N ≤ T) (h2 : T < L0 N) : (core deg rv a co).1.role ≠ .lead := by
  have key : ∀ x : Reg, x.role ≠ .lead → x.N = N → x.T = T → (tick x).role ≠ .lead := by
    intro x g1 g2 g3
    rw [tick_phase g2 g3 h1 h2]
    split
    · rw [norm_role]; exact g1
    · exact g1
  have h5 := G0_pos N
  have h6 : ¬ T = 0 := by omega
  cases hh : a.role with
  | lead => exact absurd hh hr
  | neu =>
    have e : core deg rv a co = (neutralStep a co, none) := by rw [h.neu hh]; rfl
    rw [e]
    unfold neutralStep
    split
    · rw [hh]; decide
    · rename_i b hb
      have h3 := List.find?_some hb
      have h4 := hco b (List.mem_of_find?_eq_some hb)
      simp only [Bool.and_eq_true, beq_iff_eq] at h3
      have h7 : b.N = N ∧ b.T = T := by
        rcases h4.lead h3.1 with g | ⟨-, -, -, g⟩
        · exact ⟨g.2.1, g.2.2.1⟩
        · exact ⟨g.2.1, g.2.2.1⟩
      exact key _ (fun g => by cases g) h7.1 h7.2
  | stl =>
    have h3 := settler_ok (r := T % 8) (h.stl hh) hco
    have g := h.stl hh
    unfold core
    simp only [g.2.2.2.1, g.2.2.2.2.2.1, g.2.2.1, g.2.2.2.2.1, h6, Bool.false_eq_true, ite_false,
      reduceCtorEq, beq_iff_eq, Bool.false_and, decide_false, beq_eq_false_iff_ne.2 h6]
    have h4 : ∀ x : Reg, (LS a.lab N T x ∨ LF a.lab N T x) → (tick x).role ≠ .lead ∧ x.role ≠ .neu := by
      rintro x (g | g)
      · exact ⟨key x (by rw [g.2.2.2.2.2.1]; decide) g.2.1 g.2.2.1, by rw [g.2.2.2.2.2.1]; decide⟩
      · exact ⟨key x (by rw [g.2.2.2.2.2.1]; decide) g.2.1 g.2.2.1, by rw [g.2.2.2.2.2.1]; decide⟩
    rw [ite_eq_right (h4 _ h3).2]
    exact (h4 _ h3).1
  | free =>
    have h3 := freeStep_ok (deg := deg) (rv := rv) (r := T % 8) (h.free hh) hco
    have g := h.free hh
    unfold core
    simp only [g.2.2.2.1, g.2.2.2.2.2.1, g.2.2.1, Bool.false_eq_true, ite_false, reduceCtorEq,
      beq_iff_eq, Bool.and_false, Bool.false_and, decide_false, show (Role.free == Role.stl) = false from rfl]
    have h4 : ∀ x : Reg, (LS a.lab N T x ∨ LF a.lab N T x) → (tick x).role ≠ .lead ∧ x.role ≠ .neu := by
      rintro x (g | g)
      · exact ⟨key x (by rw [g.2.2.2.2.2.1]; decide) g.2.1 g.2.2.1, by rw [g.2.2.2.2.2.1]; decide⟩
      · exact ⟨key x (by rw [g.2.2.2.2.2.1]; decide) g.2.1 g.2.2.1, by rw [g.2.2.2.2.2.1]; decide⟩
    rw [ite_eq_right (h4 _ h3).2]
    exact (h4 _ h3).1

theorem slotT_end (s : ℕ) : slotT s (growSlots s) = start s + L0 (2 ^ s) := by
  unfold slotT growSlots L0; omega

/-- The register invariant of phase G up to its last round. -/
theorem good_late (R : Run n D k) (hs : Sync R) (s j : ℕ)
    (hg : ∀ i, Good (2 ^ s) (G0 (2 ^ s) + 8 * j) ((snap R (slotT s j)).reg i)) :
    ∀ d, G0 (2 ^ s) + 8 * j + d < L0 (2 ^ s) →
      ∀ i, Good (2 ^ s) (G0 (2 ^ s) + 8 * j + d) ((snap R (slotT s j + d)).reg i) := by
  intro d
  induction d with
  | zero => exact fun _ => hg
  | succ d ih =>
    intro hd i
    exact (round_good (snap_round R hs (slotT s j + d)) (ih (by omega)) (by omega) (by omega) i).1

/-- A robot that does not lead at a slot boundary does not lead at the end of the phase. -/
theorem nonlead_end (R : Run n D k) (hs : Sync R) (s j : ℕ) (hj : j < growSlots s)
    (hg : ∀ i, Good (2 ^ s) (G0 (2 ^ s) + 8 * j) ((snap R (slotT s j)).reg i)) (i : Fin k)
    (hi : (snap R (slotT s j)).role i ≠ .lead) : (snap R (slotT s (growSlots s))).role i ≠ .lead := by
  have key : ∀ d, G0 (2 ^ s) + 8 * j + d ≤ L0 (2 ^ s) → (snap R (slotT s j + d)).role i ≠ .lead := by
    intro d
    induction d with
    | zero => exact fun _ => hi
    | succ d ih =>
      intro hd
      have h1 := good_late R hs s j hg d (by omega)
      obtain ⟨co, h2, h3, -⟩ := (snap_round R hs (slotT s j + d)).step i
      unfold Snap.role
      rw [show slotT s j + (d + 1) = slotT s j + d + 1 from rfl, h3]
      dsimp only
      unfold outOf
      exact core_nonlead (N := 2 ^ s) (T := G0 (2 ^ s) + 8 * j + d) (h1 i) (ih (by omega)) (h2.good h1)
        (by omega) (by omega)
  have h := key (L0 (2 ^ s) - (G0 (2 ^ s) + 8 * j)) (by unfold L0 growSlots at *; omega)
  have h4 : slotT s j + (L0 (2 ^ s) - (G0 (2 ^ s) + 8 * j)) = slotT s (growSlots s) := by
    rw [slotT_end]; unfold slotT; unfold L0; unfold growSlots at hj; omega
  rw [h4] at h; exact h

/-- A leader that has stopped keeps its event to the end of the phase. -/
theorem idle_end (R : Run n D k) (hs : Sync R) (s j : ℕ) (hj : j < growSlots s) (h0 : 0 < j) (i : Fin k)
    (hi : IdleReg (2 ^ s) (G0 (2 ^ s) + 8 * j) e ((snap R (slotT s j)).reg i)) :
    IdleReg (2 ^ s) (L0 (2 ^ s)) e ((snap R (slotT s (growSlots s))).reg i) := by
  have key : ∀ d, G0 (2 ^ s) + 8 * j + d ≤ L0 (2 ^ s) →
      IdleReg (2 ^ s) (G0 (2 ^ s) + 8 * j + d) e ((snap R (slotT s j + d)).reg i) := by
    intro d
    induction d with
    | zero => exact fun _ => hi
    | succ d ih =>
      intro hd
      obtain ⟨co, -, h3, -⟩ := (snap_round R hs (slotT s j + d)).step i
      rw [show slotT s j + (d + 1) = slotT s j + d + 1 from rfl, h3]
      unfold outOf
      exact idle_core (N := 2 ^ s) (T := G0 (2 ^ s) + 8 * j + d) (ih (by omega)) (by omega) (by omega) _
  have h := key (L0 (2 ^ s) - (G0 (2 ^ s) + 8 * j)) (by unfold L0 growSlots at *; omega)
  have h4 : slotT s j + (L0 (2 ^ s) - (G0 (2 ^ s) + 8 * j)) = slotT s (growSlots s) := by
    rw [slotT_end]; unfold slotT; unfold L0; unfold growSlots at hj; omega
  have h5 : G0 (2 ^ s) + 8 * j + (L0 (2 ^ s) - (G0 (2 ^ s) + 8 * j)) = L0 (2 ^ s) := by
    unfold L0; unfold growSlots at hj; omega
  rw [h4, h5] at h; exact h

end Late

/-! ## The two obligations -/

/-- **`CoverOk` follows from the joint invariant** (`SyncLinearCover.cover_of_grow`). -/
theorem coverOk_of_grow (hGrow : GrowInvOk) : CoverOk :=
  fun _ _ _ R hs s hS hU j i m hI hj => cover_of_grow hGrow R hs s hS hU j i m hI hj

section Ends
variable {S₀ S : Snap n D k} {N j m : ℕ} {i : Fin k} {e : Ev}

/-- The end of the tour after the event `quota` is the beginning of an iteration. -/
theorem iterAt_of_inv (h : LeadInv S N j i) (hm : 0 < m) (g1 : S.role i = .lead) (g2 : (S.reg i).t = m)
    (g3 : (S.reg i).probe = 0) (g4 : (S.reg i).claim = 0) (q1 : (S.reg i).mode = .cover)
    (q2 : (S.reg i).ev = .no) (q3 : (S.reg i).dep = 0) (q4 : (S.reg i).down = true)
    (q5 : (S.reg i).pend = false) (q6 : (S.reg i).wait = false) : IterAt S N j i m := by
  obtain ⟨b, w, r, τ, -, -, -, -, -, -, h7, -⟩ := leadInv_data h g3 g4
  unfold EventOk at h7
  rw [q2] at h7
  dsimp only at h7
  exact ⟨g1, g2, hm, by rw [← g2]; exact h7.1, h7.2, Or.inr ⟨q1, q3, q4, q5, q6⟩⟩

/-- The end of the tour after another event. -/
theorem idleReg_of_inv (h : GrowInv S₀ S N j) (hj : 0 < j) (g1 : S.role i = .lead)
    (g3 : (S.reg i).probe = 0) (g4 : (S.reg i).claim = 0) (q1 : (S.reg i).mode = .idle)
    (q2 : (S.reg i).ev = e) : IdleReg N (G0 N + 8 * j) e (S.reg i) ∧ (e = .big ∨ e = .meet) := by
  obtain ⟨b, w, r, τ, -, -, -, -, -, -, -, h8⟩ := leadInv_data (h.lead i g1) g3 g4
  unfold ModeInv at h8
  rw [q1] at h8
  obtain ⟨a1, a2, a3, -, -, a6, -, -⟩ := h.rest i (by rw [g1]; decide)
  refine ⟨⟨g1, q1, q2, g3, g4, a6, a1, a2, a3⟩, ?_⟩
  rcases h8.2.2.2.2.2.2 with g | g
  · exact absurd g.1 (by omega)
  · rw [q2] at g; exact g.2

end Ends

/-- **UNCOVER in one stage**, if the joint invariant holds at the slots of its phase G: the tour takes at
most `2m - 1` slots.  After the event `quota` the next iteration begins, after another one the leader has
settled, or it rests to the end of the phase. -/
theorem uncover_stage (R : Run n D k) (hs : Sync R) (s : ℕ)
    (hU : Unified (snap R (start s)) (snap R (slotT s 0)) (2 ^ s))
    (h : ∀ j' < growSlots s, GrowInv (snap R (slotT s 0)) (snap R (slotT s j')) (2 ^ s) j')
    (j : ℕ) (i : Fin k) (m : ℕ) (e : Ev) (hI : UncoverAt (snap R (slotT s j)) i m e)
    (hj : j + (2 * m + 2) ≤ growSlots s) :
    (e = .quota → ∃ j' ≤ j + (2 * m - 1), IterAt (snap R (slotT s j')) (2 ^ s) j' i m) ∧
      (e ≠ .quota → Stopped (snap R (slotT s (growSlots s))) i) := by
  have hg := h j (by omega)
  obtain ⟨hm, hA⟩ := atLeft_start (hg.lead i hI.lead) hI hg.apart
  obtain ⟨j', h1, h2, h3⟩ := unc_tour R hs s hU h i e m (2 * m - 2) j (by omega) hI.lead hI.t hI.ev
    (hI.mode.2.elim (fun g => Or.inr ⟨g, hI.mode.1⟩) fun g => Or.inl g.1) hA
  have hg' := h j' (by omega)
  have hgood := growInv_good hg' hU.regs
  refine ⟨fun he => ⟨j', by omega, ?_⟩, fun he => ?_⟩
  · rcases h3 with ⟨-, g⟩ | ⟨g1, g2, g3, g4, ⟨-, q1, q2, q3, q4, q5, q6⟩ | ⟨g, -⟩⟩
    · exact absurd he g
    · exact iterAt_of_inv (hg'.lead i g1) hm g1 g2 g3 g4 q1 q2 q3 q4 q5 q6
    · exact absurd he g
  · rcases h3 with ⟨g, -⟩ | ⟨g1, -, g3, g4, ⟨g, -⟩ | ⟨-, q1, q2⟩⟩
    · intro hl
      exact absurd hl (nonlead_end R hs s j' (by omega) hgood i g)
    · exact absurd g he
    · obtain ⟨g5, hev⟩ := idleReg_of_inv hg' (by omega) g1 g3 g4 q1 q2
      have g6 := idle_end R hs s j' (by omega) (by omega) i g5
      intro _
      exact ⟨g6.2.1, by rw [g6.2.2.1]; exact hev⟩

/-- **`UncoverOk` follows from the joint invariant.** -/
theorem uncoverOk_of_grow (hGrow : GrowInvOk) : UncoverOk := by
  intro n D k R hs s hS hU j i m e hI hj
  obtain ⟨h1, h2⟩ := uncover_stage R hs s hU (hGrow n D k R hs s hS hU) j i m e hI hj
  refine ⟨fun he => ?_, h2⟩
  obtain ⟨j', h3, h4⟩ := h1 he
  exact ⟨j', by omega, h4⟩

end MobilityMatters.Survey.Dispersion.SyncLinearTours

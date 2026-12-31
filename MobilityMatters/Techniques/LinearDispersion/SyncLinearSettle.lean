module

public import MobilityMatters.Techniques.LinearDispersion.SyncLinearClaim
public import MobilityMatters.Techniques.LinearDispersion.SyncLinearEnd
public import MobilityMatters.Techniques.LinearDispersion.SyncLinearLink
public import MobilityMatters.Techniques.LinearDispersion.SyncLinearRegs
public import MobilityMatters.Techniques.LinearDispersion.SyncLinearUnify

@[expose] public section

/-!
# The staged rule of `SyncLinearDesign`: the EXPAND tour ends in time, and the certificate (hub task 7734)

The tour EXPAND of the growth phase (phase G) of the rule `slRule`, **our own completion of
[Kshemkalyani2025Almost] §8.1 p. 21 (Theorem 8.1; merging idea p. 20), never the printed algorithm**, whose
proof there is a sketch.  This file proves `SyncLinearEnd.ExpandBy`, the last open obligation, and puts the
obligations together.

**Result.**  A leader that begins EXPAND with `m` nodes has settled, or is at the root after an event, within
`9 m + 13 ⌈m/4⌉ - 1` slots (`settle_by`).  This is less than `expandCost m = 15 (m + ⌈m/4⌉) + 4 ⌈m/4⌉ + 6`
(`settleCost_lt`), so the constants of `SyncLinearDesign` stay as they are.  With it `SyncLinearCert` holds
for some rule, initial light and constant, without a condition (`exists_syncLinearCert_unconditional`).

## Status

"Run" below means: `Sync R`, `StageInv` at the start of the stage and `Unified` at the end of phase U.

| source | Lean name | hypotheses | status |
|---|---|---|---|
| our completion: the weight of a tour, 8 for each site less 1 | `settleWt_walk`, `settleWt_tour` | `settleWt_tour`: `TreeInv` | PROVED |
| the depth of an entry; the closed ports of a node; the number of unsettled robots | `tour_dep_lt`, `closed_le`, `crew_mates` | `TreeInv`; `ClosedTo` for `closed_le`; `TreeAt` for `crew_mates` | PROVED |
| the place on the tour when the leader stays, and when it goes on | `SettleAt.stay`, `SettleAt.step` | `SettleAt`, `Moved`, `TreeInv`, sites on different nodes; `stay`: a first visit; `step`: the leader's new register is that of one tour step | PROVED |
| the tour does not end before an event | `settle_goes` | connected graph, `k ≤ n`, `Exp`, `t < s`, the node of the leader closed, no next entry | PROVED |
| the leader after one slot: first visit, later visit, probers back, own nodes only | `fresh_reg`, `later_reg`, `back_reg`, `own_reg` | `SlotRun`; `TreeOk` (`back_reg`: `TreeAt`); the register at the start of the slot | PROVED |
| the same: back from a won claim, another tree seen, back from a lost claim, going to a new node | `won_reg`, `foreign_reg`, `lost_reg`, `claim_reg` | the same | PROVED |
| (1) the measure at the start is `8 m - 1 + 12 ⌈m/4⌉` | `settle_start` | `LeadInv`, `ExpandAt`, sites on different nodes | PROVED |
| (1) **every slot lowers the measure or ends the tour** | `settle_tour_slot` | `SlotRun`; `GrowInv` before and after the slot; `WaitOk`, `StepOk`, `PhaseReg`; different identifiers; connected graph; `k ≤ n`; `SettleBusy` | PROVED |
| `GrowInv`, `WaitOk`, `StepOk` at every slot boundary before the last one | `settle_joint` | run | PROVED |
| (2) the tour ends, with the numbers of the event | `settle_tour` | run; `SettleBusy` with measure `c` at slot `j`; `j + c + 1 < growSlots s` | PROVED |
| (2) the way to the root | `ret_reg`, `settle_ret`, `out_dep` | `ret_reg`: `SlotRun`, `GrowInv`, different identifiers, mode `ret` below the root; `settle_ret`: run, `SettleOut`, enough slots; `out_dep`: `LeadInv`, `SettleOut` | PROVED |
| (2) both together, with the smaller constant | `settle_by` | run; `ExpandAt` at slot `j`; `j + settleCost m < growSlots s` | PROVED |
| (3) **`ExpandBy`** | `expandBy` | none | PROVED |
| (4) obligations 4, 6 and 8 | `expandOk`, `growEndOk`, `regOk` | none | PROVED |
| (4) **dispersion within `6752 k + 6752` rounds, labels any natural numbers** | `disperse_wide` | synchronous run | PROVED |
| (4) **the certificate `SyncLinearCert`** | `exists_syncLinearCert_unconditional` | none | PROVED |

No survey row is booked here: whether the certificate is what the row `base_6` asks for is for the
coordinator to compare.  The statement is that of the open stub `LinearTimeRun.exists_syncLinearCert`, which
this file does not import.

## The measure

Let `a = added`, `q = quota = ⌈m/4⌉`, `m = t - a` (the number of nodes at the start), and let `p` be the weight
of the entries of the tour after the present one: 7 for a first visit, 1 for a later one.  Let
`B = (m + q - off) / (m/2 + 1)`.  The measure `settleVal` is `p + 12 (q - a)` plus

| state of the leader | value |
|---|---|
| at a first visit, nothing done yet | 7 |
| at a later visit | 1 |
| away with the probers (`probe = 2`) | 2 B + 2 |
| back with the probers (`probe = 3`) | 2 B + 1 |
| away with a claim (`claim = 3`) | 2 B |
| back from a won claim (`claim = 4`, `ok ≠ 0`) | 2 B + 3, with `12 (q - a - 1)` for `12 (q - a)` |

and it is 0 when the leader is back from a lost claim.

* *Batches.*  The second homes cover `m/2` nodes, and `t < s`, so the leader and its team are at least
  `m/2 + 1` robots.  Each batch of probes that finds own nodes only closes as many ports, or all.  Closed ports
  lead to different nodes of the tree, so `off ≤ t ≤ m + q`; hence `B` falls with every batch, and `B ≤ 2` at the
  start.
* *New nodes.*  A won node adds a leaf to the tree, behind the present entry; this adds 8 to `p`, and `a` grows
  by 1.  The 12 pays for both.
* *Position.*  `SettleAt` says that every tree of the snapshot has the leader at an entry with weight `p` after
  it.  `ExpandInv` has the entry behind an existential quantifier and so cannot be used to count.
* *Ways.*  After the event the leader is at depth less than `t ≤ m + q` and goes up one level in a slot.

## Proof and computation

Everything stated as PROVED is a proof for general `n`, `D`, `k`.  `decide` is used only for equations of finite
types and of numerals.  Nothing was tested by simulation.  Import closure: 48 files (`scripts/check_closure.py --file`), within the budget of 60.

## What is not covered

* The best constants: `9 m + 13 ⌈m/4⌉ - 1` is an upper bound, and no run that needs as many slots is given.
* `ExpandBy` when `j + expandCost m > growSlots s`; `settle_by` needs `j + settleCost m < growSlots s`.
* A value of the constant `C` of the certificate: it is existential.
* Runs that are not synchronous, and the asynchronous row.
* The printed Theorem 8.1 and its algorithm; the comparison of the certificate with the survey row.

Moved from `Survey/Dispersion/SyncLinearSettle.lean` (hub task 445), names and namespace unchanged: dispersion and
leader election both use it.
-/

set_option linter.unusedSimpArgs false

namespace MobilityMatters.Survey.Dispersion.SyncLinearSettle

open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.LinearTimeSpec
open MobilityMatters.Survey.Dispersion.SyncLinearDesign
open MobilityMatters.Survey.Dispersion.SyncLinearPhases
open MobilityMatters.Survey.Dispersion.SyncLinearGrow
open MobilityMatters.Survey.Dispersion.SyncLinearExpand
open MobilityMatters.Survey.Dispersion.SyncLinearClaim
open MobilityMatters.Survey.Dispersion.SyncLinearTours (rep_unique moved_tree)

variable {n D k : ℕ}

section Count
/-! ## The weight of the rest of a tour -/

/-- The weight of a list of tour entries: 7 slots for a first visit, 1 for a later one. -/
def settleWt (m : List (Visit (Site k))) : ℕ := (m.map fun v => if v.came.isNone then 7 else 1).sum

theorem settleWt_cons (v : Visit (Site k)) (m : List (Visit (Site k))) :
    settleWt (v :: m) = (if v.came.isNone then 7 else 1) + settleWt m := by simp [settleWt]

theorem settleWt_append (m m' : List (Visit (Site k))) : settleWt (m ++ m') = settleWt m + settleWt m' := by
  simp [settleWt]

theorem settleWt_vmap (σ : Site k → Site k) (m : List (Visit (Site k))) :
    settleWt (m.map (vmap σ)) = settleWt m := by
  induction m with
  | nil => rfl
  | cons v m ih =>
    rw [List.map_cons, settleWt_cons, settleWt_cons, ih]
    congr 1
    unfold vmap; cases v.came <;> rfl

/-- A walk has weight 8 for each site. -/
theorem settleWt_walk (F : Kids (Site k)) : ∀ y d, settleWt (F.walk y d) = 8 * F.sites.length := by
  induction F with
  | nil => intro y d; rfl
  | node x a b iha ihb =>
    intro y d
    simp only [Kids.walk, Kids.sites, settleWt_cons, settleWt_append, iha, ihb, List.length_cons, List.length_append]
    simp
    omega

variable {S S' : Snap n D k} {l : ℕ} {fix : Option (Site k × Option ℕ)} {d : Prop} {r : Site k}
  {τ : Kids (Site k)} {b : Fin n}

theorem settleWt_tour (hT : TreeInv S l fix d r τ) : settleWt τ.tour + 1 = 8 * τ.sites.length := by
  obtain ⟨a, ha, -⟩ := hT.shape
  rw [ha]
  simp only [Kids.tour, Kids.sites, settleWt_cons, settleWt_walk, List.length_cons, List.append_nil]
  simp
  omega

/-- The depth of an entry is less than the number of sites. -/
theorem walk_dep_lt (F : Kids (Site k)) : ∀ y d, ∀ v ∈ F.walk y d, v.dep ≤ d + F.sites.length := by
  induction F with
  | nil => intro y d v hv; cases hv
  | node x a b iha ihb =>
    intro y d v hv
    simp only [Kids.walk, List.mem_cons, List.mem_append] at hv
    simp only [Kids.sites, List.length_cons, List.length_append]
    rcases hv with rfl | hv | rfl | hv
    · dsimp only; omega
    · have := iha x (d + 1) v hv; omega
    · dsimp only; omega
    · have := ihb y d v hv; omega

theorem tour_dep_lt (hT : TreeInv S l fix d r τ) {v : Visit (Site k)} (hv : v ∈ τ.tour) :
    v.dep + 1 ≤ τ.sites.length := by
  obtain ⟨a, ha, -⟩ := hT.shape
  rw [ha] at hv ⊢
  simp only [Kids.tour, List.mem_cons] at hv
  simp only [Kids.sites, List.length_cons, List.append_nil]
  rcases hv with rfl | hv
  · dsimp only; omega
  · have := walk_dep_lt a r 0 v hv; omega

theorem settle_hop_inj {v u : Fin n} {p q : ℕ} (h1 : S.hop v p = some u) (h2 : S.hop v q = some u) : p = q := by
  unfold Snap.hop at h1 h2
  split at h1
  · rename_i a1
    split at h1
    · rename_i a2
      split at h2
      · rename_i b1
        split at h2
        · rename_i b2
          by_contra hne
          exact S.G.nbr_inj v ⟨p, a1⟩ ⟨q, b1⟩ a2 b2 (fun e => hne (congrArg Fin.val e))
            ((Option.some.inj h1).trans (Option.some.inj h2).symm)
        · cases h2
      · cases h2
    · cases h1
  · cases h1

/-- **Closed ports lead to different own nodes**, so there are at most as many as sites. -/
theorem closed_le (hT : TreeInv S l fix d r τ) {x : ℕ} (h : ClosedTo S l b x) : x ≤ τ.sites.length := by
  classical
  have h' : ∀ p : Fin x, ∃ z : Site k, z ∈ τ.sites ∧ ∃ u, S.hop b p = some u ∧ sitePos S z = some u := by
    intro p
    obtain ⟨u, g1, z, g2, g3⟩ := h p p.2
    exact ⟨z, (hT.all z).2 g2, u, g1, g3⟩
  choose f hf u hu hz using h'
  have hinj : Function.Injective f := by
    intro p q e
    have : u p = u q := Option.some.inj ((hz p).symm.trans ((congrArg _ e).trans (hz q)))
    exact Fin.ext (settle_hop_inj (hu p) (this ▸ hu q))
  calc x = (Finset.univ.image f).card := by rw [Finset.card_image_of_injective _ hinj]; simp
    _ ≤ τ.sites.toFinset.card := Finset.card_le_card fun z hz => by
        obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hz
        exact List.mem_toFinset.2 (hf p)
    _ ≤ τ.sites.length := List.toFinset_card_le _

/-- **The number of unsettled robots.**  A tree with `t` nodes, `c` of them second homes, has `t - c`
settled robots; the others are the leader and its mates. -/
theorem crew_mates {N T : ℕ} {ld : Fin k} (hA : TreeAt S N T l ld) (hT : TreeInv S l fix d r τ) :
    crew S l + covered τ ≤
      τ.sites.length + (Finset.univ.filter fun i => mate (S.reg ld) (S.reg i) = true).card + 1 := by
  classical
  have key : (Finset.univ.filter fun i => S.role i ≠ .neu ∧ (S.reg i).lab = l) ⊆
      insert ld (((τ.sites.filter fun x => !x.2).map Prod.fst).toFinset ∪
        Finset.univ.filter fun i => mate (S.reg ld) (S.reg i) = true) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    simp only [Finset.mem_insert, Finset.mem_union, List.mem_toFinset, List.mem_map, List.mem_filter,
      Finset.mem_filter, Finset.mem_univ, true_and]
    cases g : S.role i with
    | neu => exact absurd g hi.1
    | lead => exact Or.inl (hA.only i g hi.2)
    | free => exact Or.inr (Or.inr ((mate_def hA i).2 ⟨g, hi.2⟩))
    | stl => exact Or.inr (Or.inl ⟨(i, false), ⟨(hT.all _).2 ⟨⟨g, fun q => by cases q⟩, hi.2⟩, rfl⟩, rfl⟩)
  have h1 := Finset.card_le_card key
  have h2 := Finset.card_insert_le ld (((τ.sites.filter fun x => !x.2).map Prod.fst).toFinset ∪
        Finset.univ.filter fun i => mate (S.reg ld) (S.reg i) = true)
  have h3 := Finset.card_union_le ((τ.sites.filter fun x => !x.2).map Prod.fst).toFinset
    (Finset.univ.filter fun i => mate (S.reg ld) (S.reg i) = true)
  have h4 := List.toFinset_card_le ((τ.sites.filter fun x => !x.2).map Prod.fst)
  rw [List.length_map] at h4
  have h5 : (τ.sites.filter fun x => !x.2).length + (τ.sites.filter fun x => x.2).length = τ.sites.length := by
    generalize τ.sites = m
    induction m with
    | nil => rfl
    | cons x m ih => cases hx : x.2 <;> simp [hx] <;> omega
  unfold crew covered
  omega
end Count

section Place
/-! ## The entry of the tour at which the leader is -/

variable {S S' : Snap n D k} {l p : ℕ} {fix : Option (Site k × Option ℕ)} {d : Prop} {r : Site k}
  {τ : Kids (Site k)} {b : Fin n} {L L' : Reg}

/-- **The leader with the register `L` works at the node `b`, and the entries of the tour after its own
have weight `p`**, for every tree that the snapshot has for the label `l`. -/
def SettleAt (S : Snap n D k) (l : ℕ) (fix : Option (Site k × Option ℕ)) (b : Fin n) (L : Reg) (p : ℕ) : Prop :=
  ∀ (d : Prop) (r : Site k) (τ : Kids (Site k)), TreeInv S l fix d r τ →
    ∃ pre v post, τ.tour = pre ++ v :: post ∧ sitePos S v.site = some b ∧ AtVisit S L v ∧ settleWt post = p

/-- The node at which the leader works: its own, or the one behind it while it is away. -/
def SettleBase (S : Snap n D k) (ld : Fin k) (b : Fin n) : Prop :=
  if (S.reg ld).probe = 2 ∨ (S.reg ld).claim = 3 then
    ∃ q, (S.reg ld).retp = some q ∧ S.hop (S.pos ld) q = some b
  else S.pos ld = b

theorem SettleBase.eq {ld : Fin k} {b' : Fin n} (h : SettleBase S ld b) (h' : SettleBase S ld b') : b = b' := by
  unfold SettleBase at h h'
  split at h
  · rename_i g
    rw [ite_eq_left g] at h'
    obtain ⟨q, h1, h2⟩ := h
    obtain ⟨q', h3, h4⟩ := h'
    rw [h1] at h3; cases h3
    rw [h2] at h4; exact Option.some.inj h4
  · rename_i g
    rw [ite_eq_right g] at h'
    exact h.symm.trans h'

/-- At a first visit `AtVisit` reads only the depth and the direction. -/
theorem atVisit_first {v : Visit (Site k)} (h : AtVisit S L v) (hd : L.down = true) (h1 : L'.dep = L.dep)
    (h2 : L'.down = L.down) : v.came = none ∧ AtVisit S' L' v := by
  have hv : v.came = none := by
    have := h.2.1; rw [hd] at this
    cases g : v.came with
    | none => rfl
    | some c => rw [g] at this; cases this
  exact ⟨hv, h1.trans h.1, h2.trans h.2.1, fun g => absurd hv g⟩

/-- The leader stays at a first visit, and the tree has its sites renamed. -/
theorem SettleAt.stay {σ : Site k → Site k} (hA : SettleAt S l none b L p) (hG : S'.G = S.G) (hM : Moved S S' l σ)
    (hT : TreeInv S l none d r τ)
    (hap : ∀ x y v, IsSite S' x → IsSite S' y → sitePos S' x = some v → sitePos S' y = some v → x = y)
    (hd : L.down = true) (h1 : L'.dep = L.dep) (h2 : L'.down = L.down) : SettleAt S' l none b L' p := by
  intro d' r' τ' hT'
  rw [moved_tree hG hM hT hT' hap]
  obtain ⟨pre, v, post, t1, t2, t3, t4⟩ := hA _ _ _ hT
  obtain ⟨o1, o2⟩ := tour_own hT (show v ∈ τ.tour by rw [t1]; simp)
  refine ⟨pre.map (vmap σ), vmap σ v, post.map (vmap σ), by rw [tour_kmap, t1]; simp, (hM.own _ o1).2.2.trans t2, ?_,
    (settleWt_vmap σ post).trans t4⟩
  exact (atVisit_first (atVisit_vmap hM o1 o2 t3) hd h1 h2).2

/-- **One step of the tour**: the next entry has its weight, and the rest of the tour has the rest. -/
theorem SettleAt.step {σ : Site k → Site k} {ld : Fin k} {w : Site k} {q : Option ℕ} {T' : ℕ}
    (hA : SettleAt S l none b L p) (hG : S'.G = S.G) (hM : Moved S S' l σ) (hT : TreeInv S l none d r τ)
    (hap : ∀ x y v, IsSite S' x → IsSite S' y → sitePos S' x = some v → sitePos S' y = some v → x = y)
    (hap0 : ∀ x y v, IsSite S x → IsSite S y → sitePos S x = some v → sitePos S y = some v → x = y)
    (hw : OwnSite S l w) (hp : sitePos S w = some b)
    (hq : q = if L.down then (siteRec S w).kid else L.nx) (hne : q = none → L.dep ≠ 0)
    (h1 : L'.dep = L.dep)
    (hR : S'.reg ld = { endLead (tourRes L' q (siteRec S w)) with T := T' })
    (hP : S'.pos ld = goTo S b (tourRes L' q (siteRec S w)).mv) :
    ∃ p', SettleAt S' l none (S'.pos ld) (S'.reg ld) p' ∧ p = p' + if (S'.reg ld).down then 7 else 1 := by
  obtain ⟨pre, v, post, t1, t2, t3, t4⟩ := hA _ _ _ hT
  have hvt : v ∈ τ.tour := by rw [t1]; simp
  obtain ⟨o1, -⟩ := tour_own hT hvt
  have hvw : v.site = w := hap0 _ _ b o1.1 hw.1 t2 hp
  have hqn : q = nxt S v := by
    rw [hq, t3.2.1]
    unfold nxt
    cases hc : v.came with
    | none => rw [hvw]; rfl
    | some c => rw [ite_eq_right (by simp), t3.2.2 (by rw [hc]; simp)]; unfold nxt; rw [hc]
  have fin : ∀ w' post', post = w' :: post' → sitePos S w'.site = some (S'.pos ld) → AtVisit S (S'.reg ld) w' →
      ∃ p', SettleAt S' l none (S'.pos ld) (S'.reg ld) p' ∧ p = p' + if (S'.reg ld).down then 7 else 1 := by
    intro w' post' q1 q2 q3
    obtain ⟨o3, o4⟩ := tour_own hT (show w' ∈ τ.tour by rw [t1, q1]; simp)
    refine ⟨settleWt post', fun d' r' τ' hT' => ?_, by rw [← t4, q1, settleWt_cons, q3.2.1]; omega⟩
    rw [moved_tree hG hM hT hT' hap]
    exact ⟨(pre ++ [v]).map (vmap σ), vmap σ w', post'.map (vmap σ), by rw [tour_kmap, t1, q1]; simp,
      (hM.own _ o3).2.2.trans q2, atVisit_vmap hM o3 o4 q3, settleWt_vmap σ post'⟩
  have hnx := tour_next hT t1
  cases hc : q with
  | some x =>
    rw [hc] at hR hP hqn
    rcases hnx with ⟨-, g, -⟩ | ⟨w', post', g1, g⟩
    · rw [← hqn] at g; cases g
    rcases g with ⟨x', y, u, g2, g3, g4, g5, g6, g7⟩ | ⟨g, -⟩
    swap
    · rw [← hqn] at g; cases g
    rw [← hqn] at g2; cases g2
    rw [t2] at g5; cases g5
    refine fin w' post' g1 ?_ ⟨?_, ?_, fun g => absurd g3 g⟩
    · rw [hP]; exact g7.trans (congrArg some (goTo_hop g6).symm)
    · rw [hR]; change L'.dep + 1 = _; rw [g4, h1, t3.1]
    · rw [hR, g3]; rfl
  | none =>
    have hd := hne hc
    rw [hc] at hR hP hqn
    have e : tourRes L' none (siteRec S w) = goUp L' (siteRec S w) := by
      unfold tourRes; dsimp only; rw [ite_eq_right (by rw [h1]; simpa using hd)]
    rw [e] at hR hP
    rcases hnx with ⟨-, -, g⟩ | ⟨w', post', g1, g⟩
    · exact absurd (t3.1.trans g) hd
    rcases g with ⟨x', y, u, g2, -⟩ | ⟨-, g2, g3, x, u, v', g4, g5, g6, g7⟩
    · rw [← hqn] at g2; cases g2
    rw [t2] at g5; cases g5
    rw [hvw] at g4
    refine fin w' post' g1 ?_ ⟨?_, ?_, fun _ => ?_⟩
    · rw [hP]
      change _ = some (goTo S b (siteRec S w).par)
      rw [g4, goTo_hop g7]; exact g6
    · rw [hR]
      change newDep (goUp L' (siteRec S w)) = _
      unfold newDep goUp
      dsimp only
      rw [g4]
      simp only [Option.isNone_some, Bool.false_eq_true, ite_false]
      change L'.dep - 1 = _
      rw [h1, t3.1, g2]; rfl
    · rw [hR, g3]; rfl
    · rw [hR]; unfold nxt; rw [g3]; dsimp only; rw [hvw]; rfl

/-- The tour does not end in EXPAND: if there is no next entry, all nodes are closed. -/
theorem settle_goes {S : Snap n D k} {L : Reg} {w : Site k} {pre post : List (Visit (Site k))} {v : Visit (Site k)}
    (hc : ∀ u v, Relation.ReflTransGen (PortAdj S.G) u v) (hk : k ≤ n)
    (hE : Exp S L b w r τ pre v post) (hlt : L.t < L.s) (hcl : ClosedTo S L.lab b (S.G.degree b))
    (hn : nxt S v = none) : L.dep ≠ 0 := by
  intro hd
  have hcl' : ∀ z ∈ pre ++ [v], z.came = none →
      ∃ x, sitePos S z.site = some x ∧ ClosedTo S L.lab x (S.G.degree x) := by
    intro z hz hz'
    rcases List.mem_append.1 hz with hz | hz
    · exact hE.closed z hz hz'
    · rw [List.mem_singleton.1 hz, hE.vsite]; exact ⟨b, hE.node, hcl⟩
  have hpost : post = [] := by
    rcases tour_next hE.tree hE.tour with ⟨g, -⟩ | ⟨w', post', -, ⟨x, y, u, g, -⟩ | ⟨-, g, -⟩⟩
    · exact g
    · rw [hn] at g; cases g
    · rw [← hE.dep, hd] at g; omega
  refine not_closed hc hk hE.tree (by rw [hE.len, hE.crew]; exact hlt) ⟨w, hE.site, hE.node⟩ ?_
  intro x u hx hu
  obtain ⟨z, g1, g2, g3⟩ := tour_enters hE.tree hx
  rw [hE.tour, hpost] at g1
  obtain ⟨x', g4, g5⟩ := hcl' z g1 g3
  rw [g2, hu] at g4; cases g4
  exact g5
end Place

section Seven
/-! ## Round 7, seen in the register of the leader -/

variable {sn : ℕ → Snap n D k} {N T₀ l : ℕ} {ld : Fin k} {b : Fin n} {Y : Reg} {B : Fin k → Reg} {P : Fin k → Fin n}

/-- The leader makes the move that it has written down, or none. -/
theorem seven_move (hsn : SlotRun sn N T₀) (h7 : St (sn 0) (sn 7) l ld B P b (T₀ + 7) 7 Y) (hrole : Y.role = .lead)
    (hp : Y.probe = 0) (hc : Y.claim = 0) (hm : Y.mode ≠ .cover) :
    (sn 8).reg ld = { endLead Y with T := T₀ + 8 } ∧ (sn 8).pos ld = goTo (sn 0) b Y.mv := by
  have h1 := hsn.lo
  have h2 := hsn.hi
  have h3 := hsn.div
  have hg := hsn.goods 7 (by omega)
  have hr' : (T₀ + 7) % 8 = 7 := by omega
  have hrole7 : (sn 7).role ld = .lead := by unfold Snap.role; rw [h7.reg]; exact hrole
  obtain ⟨co, -, hreg, hpos⟩ := (hsn.round 7 (by omega)).step ld
  unfold outOf at hreg hpos
  rw [core_lead ((hg ld).lead hrole7) (by omega) (by omega), hr', h7.reg,
    leader_move (Y := { Y with T := T₀ + 7 }) hp hc hm] at hreg hpos
  exact ⟨hreg, by rw [hpos, h7.pos, goTo_congr (hsn.graph 7 (by omega))]⟩

/-- The leader leaves for the port `off`. -/
theorem seven_probe (hsn : SlotRun sn N T₀) (h7 : St (sn 0) (sn 7) l ld B P b (T₀ + 7) 7 Y) (hrole : Y.role = .lead)
    (hp : Y.probe = 1) (hoff : Y.off < (sn 0).G.degree b) :
    (sn 8).reg ld = { Y with
      cmd := .no, got := false, res := 0, probe := 2, resp := some Y.off,
      retp := some (revN ((sn 0).G.rev b) Y.off), T := T₀ + 8 } ∧ SettleBase (sn 8) ld b := by
  have h1 := hsn.lo
  have h2 := hsn.hi
  have h3 := hsn.div
  have hg := hsn.goods 7 (by omega)
  have hG7 := hsn.graph 7 (by omega)
  have hr' : (T₀ + 7) % 8 = 7 := by omega
  have hrole7 : (sn 7).role ld = .lead := by unfold Snap.role; rw [h7.reg]; exact hrole
  obtain ⟨co, -, hreg, hpos⟩ := (hsn.round 7 (by omega)).step ld
  unfold outOf at hreg hpos
  have e : leader ((sn 0).G.degree b) (revN ((sn 0).G.rev b)) { Y with T := T₀ + 7 } co 7 =
      startProbe ((sn 0).G.degree b) (revN ((sn 0).G.rev b)) { Y with T := T₀ + 7, cmd := .no, got := false } Y.off := by
    unfold leader
    rw [ite_eq_right (by simp [hp]), ite_eq_left (by rfl), ite_eq_left (by simp [hp])]
  rw [core_lead ((hg ld).lead hrole7) (by omega) (by omega), hr', h7.reg, h7.pos, hG7, e, startProbe_lt hoff] at hreg hpos
  have hreg' : (sn 8).reg ld = { Y with
      cmd := .no, got := false, res := 0, probe := 2, resp := some Y.off,
      retp := some (revN ((sn 0).G.rev b) Y.off), T := T₀ + 8 } := hreg
  refine ⟨hreg', ?_⟩
  obtain ⟨u, hu⟩ := hop_valid hoff
  unfold SettleBase
  rw [ite_eq_left (Or.inl (by rw [hreg'])), hreg', hpos, goTo_congr hG7, goTo_hop hu]
  exact ⟨_, rfl, (hop_congr (hsn.graph 8 le_rfl) u _).trans (hop_rev hu)⟩
end Seven

section Regs
/-! ## The register of the leader after each kind of slot -/

variable {sn : ℕ → Snap n D k} {N T₀ : ℕ} {ld : Fin k} {b : Fin n} {w : Site k}

/-- What the leader keeps while it works at one node. -/
structure SettleKeep (L L' : Reg) : Prop where
  role : L'.role = .lead
  lab : L'.lab = L.lab
  mode : L'.mode = .expand
  dep : L'.dep = L.dep
  down : L'.down = L.down
  quota : L'.quota = L.quota

/-- **A first visit**: the record is read and the robots leave for the first ports. -/
theorem fresh_reg (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ ((sn 0).reg ld).lab ld b)
    (hw : OwnSite (sn 0) ((sn 0).reg ld).lab w) (hb : sitePos (sn 0) w = some b)
    (hm : ((sn 0).reg ld).mode = .expand) (hcl : ((sn 0).reg ld).claim = 0)
    (hp : ((sn 0).reg ld).probe = 0) (hsc : ((sn 0).reg ld).scan = 0) (hdn : ((sn 0).reg ld).down = true)
    (hdeg : 0 < (sn 0).G.degree b) :
    SettleKeep ((sn 0).reg ld) ((sn 8).reg ld) ∧ SettleBase (sn 8) ld b ∧ ((sn 8).reg ld).claim = 0 ∧
      ((sn 8).reg ld).probe = 2 ∧ ((sn 8).reg ld).off = 0 ∧ ((sn 8).reg ld).t = ((sn 0).reg ld).t ∧
      ((sn 8).reg ld).added = ((sn 0).reg ld).added := by
  have a2 := hsn.hi
  have hN := (h.rest ld (by rw [h.lead]; decide)).1
  have hgot := (h.rest2 ld (by rw [h.lead]; decide)).2
  have h7 := reach7 hsn h hw hb (Z := (sn 0).reg ld) (Y := { (sn 0).reg ld with
      got := true, off := 0, vf := (siteRec (sn 0) w).kid, probe := 1 }) Kept.rfl' hgot
    ⟨by omega, fun g => by omega, Or.inl hcl, Or.inl hm⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
    ⟨le_rfl, fun _ => ⟨hm, hcl, by exact hsc.le.trans (by decide)⟩, Or.inl hcl, Or.inl hm⟩
    (Or.inl rfl) (fun co c _ g1 g2 => by
      rw [leader_expand (T := T₀) (by exact hN) rfl (by omega) (by exact hm) (by decide)
        (by change ((sn 0).reg ld).probe ≠ 2; omega) (by exact hcl),
        expand_new (Y := { (sn 0).reg ld with T := T₀ }) hp hsc hdn g1, g2])
    (fun co _ g1 => by
      rw [leader_expand (T := T₀) (by exact hN) rfl (by omega) (by exact hm) (by decide)
        (by change ((sn 0).reg ld).probe ≠ 2; omega) (by exact hcl),
        expand_none (Y := { (sn 0).reg ld with T := T₀ }) hp g1])
    (fun co c T g0 g1 g2 => by
      rw [leader_expand (T := T) (by exact hN) rfl g0 (by exact hm) (by decide)
        (by change ((sn 0).reg ld).probe ≠ 2; omega) (by exact hcl),
        expand_new (Y := { (sn 0).reg ld with T := T }) hp hsc hdn g1, g2])
  obtain ⟨g1, g2⟩ := seven_probe hsn h7 h.lead rfl hdeg
  refine ⟨?_, g2, ?_⟩
  · rw [g1]; exact ⟨h.lead, rfl, hm, rfl, rfl, rfl⟩
  · rw [g1]; exact ⟨hcl, rfl, rfl, rfl, rfl⟩

/-- **A later visit**: one step of the tour. -/
theorem later_reg (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ ((sn 0).reg ld).lab ld b)
    (hw : OwnSite (sn 0) ((sn 0).reg ld).lab w) (hb : sitePos (sn 0) w = some b)
    (hm : ((sn 0).reg ld).mode = .expand) (hcl : ((sn 0).reg ld).claim = 0)
    (hp : ((sn 0).reg ld).probe = 0) (hsc : ((sn 0).reg ld).scan = 0) (hdn : ((sn 0).reg ld).down = false) :
    (sn 8).reg ld = { endLead (tourRes { (sn 0).reg ld with got := true } ((sn 0).reg ld).nx (siteRec (sn 0) w)) with
        T := T₀ + 8 } ∧
      (sn 8).pos ld = goTo (sn 0) b
        (tourRes { (sn 0).reg ld with got := true } ((sn 0).reg ld).nx (siteRec (sn 0) w)).mv := by
  have a2 := hsn.hi
  have hN := (h.rest ld (by rw [h.lead]; decide)).1
  have hgot := (h.rest2 ld (by rw [h.lead]; decide)).2
  obtain ⟨k1, k2, k3, k4, k5⟩ := tourRes_kept { (sn 0).reg ld with got := true } ((sn 0).reg ld).nx
    (siteRec (sn 0) w)
  have h7 := reach7 hsn h hw hb (Z := (sn 0).reg ld) Kept.rfl' hgot
    ⟨by omega, fun g => by omega, Or.inl hcl, Or.inl hm⟩ k1
    ⟨by rw [k2]; exact hp.le.trans (by decide), fun g => absurd (k2.symm.trans g) (by
      change ((sn 0).reg ld).probe ≠ 1; omega), Or.inl (k3.trans hcl), Or.inl (k4.trans hm)⟩
    (Or.inr k5) (fun co c _ g1 g2 => by
      rw [leader_expand (T := T₀) (by exact hN) rfl (by omega) (by exact hm) (by decide)
        (by change ((sn 0).reg ld).probe ≠ 2; omega) (by exact hcl),
        expand_tour (Y := { (sn 0).reg ld with T := T₀ }) hp hsc hdn g1, g2, tourRes_T])
    (fun co _ g1 => by
      rw [leader_expand (T := T₀) (by exact hN) rfl (by omega) (by exact hm) (by decide)
        (by change ((sn 0).reg ld).probe ≠ 2; omega) (by exact hcl),
        expand_none (Y := { (sn 0).reg ld with T := T₀ }) hp g1])
    (fun co c T g0 g1 g2 => by
      rw [leader_expand (T := T) (by exact hN) rfl g0 (by exact hm) (by decide)
        (by change ((sn 0).reg ld).probe ≠ 2; omega) (by exact hcl),
        expand_tour (Y := { (sn 0).reg ld with T := T }) hp hsc hdn g1, g2, tourRes_T])
  exact seven_move hsn h7 (k1.2.2.1.trans h.lead) (k2.trans hp) (k3.trans hcl)
    (by rw [k4]; change ((sn 0).reg ld).mode ≠ _; rw [hm]; decide)

/-- **The probers come back.** -/
theorem back_reg (hsn : SlotRun sn N T₀) (hA : TreeAt (sn 0) N T₀ ((sn 0).reg ld).lab ld)
    (hm : ((sn 0).reg ld).mode = .expand) (hcl : ((sn 0).reg ld).claim = 0) (hp : ((sn 0).reg ld).probe = 2)
    (hma : ∀ i, Mate (sn 0) ld i → ((sn 0).reg i).claim = 0) (hB : SettleBase (sn 0) ld b) :
    SettleKeep ((sn 0).reg ld) ((sn 8).reg ld) ∧ SettleBase (sn 8) ld b ∧ ((sn 8).reg ld).claim = 0 ∧
      ((sn 8).reg ld).probe = 3 ∧ ((sn 8).reg ld).off = ((sn 0).reg ld).off ∧
      ((sn 8).reg ld).t = ((sn 0).reg ld).t ∧ ((sn 8).reg ld).added = ((sn 0).reg ld).added := by
  have st : ∀ r ≤ 7, Away sn T₀ ((sn 0).reg ld).lab ld r := by
    intro r
    induction r with
    | zero => exact fun _ => away_zero hA
    | succ r ih => exact fun hr => away_step hsn hA hp hcl hma (by omega) (ih (by omega))
  have h7 := st 7 le_rfl
  obtain ⟨co, hco, hreg, hpos⟩ := (hsn.round 7 (by omega)).step ld
  obtain ⟨g1, ρ, g2, -⟩ := h7.out ld (Or.inl rfl)
  unfold outOf at hreg hpos
  rw [away_core hsn hA hp hcl hma (by omega) h7 ld (Or.inl rfl) hco, ite_eq_left hp] at hreg hpos
  have e : prober ((sn 7).reg ld) co 7 = ({ (sn 7).reg ld with probe := 3 }, ((sn 7).reg ld).retp) := rfl
  rw [e, g2] at hreg hpos
  have hreg' : (sn 8).reg ld = { (sn 0).reg ld with T := T₀ + 8, res := ρ, probe := 3 } := hreg
  unfold SettleBase at hB ⊢
  rw [ite_eq_left (Or.inl hp)] at hB
  obtain ⟨q, q1, q2⟩ := hB
  refine ⟨by rw [hreg']; exact ⟨hA.lead, rfl, hm, rfl, rfl, rfl⟩, ?_, by rw [hreg']; exact ⟨hcl, rfl, rfl, rfl, rfl⟩⟩
  rw [ite_eq_right (by rw [hreg']; change ¬ ((3 : ℕ) = 2 ∨ ((sn 0).reg ld).claim = 3); omega), hpos, g1,
    goTo_congr (hsn.graph 7 (by omega))]
  change goTo _ _ ((sn 0).reg ld).retp = b
  rw [q1]; exact goTo_hop q2

/-- **The probers are back and have seen own nodes only**: the next ports, or one step of the tour from a node
that is closed. -/
theorem own_reg (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ ((sn 0).reg ld).lab ld b)
    (hw : OwnSite (sn 0) ((sn 0).reg ld).lab w) (hb : sitePos (sn 0) w = some b)
    (hm : ((sn 0).reg ld).mode = .expand) (hL0 : ((sn 0).reg ld).claim = 0)
    (hp : ((sn 0).reg ld).probe = 3) (hsc : ((sn 0).reg ld).scan ≤ 1)
    (hcl : ClosedTo (sn 0) ((sn 0).reg ld).lab b ((sn 0).reg ld).off) (hP : ProbeInv (sn 0) ld b w)
    (hown : ∀ i, i = ld ∨ Mate (sn 0) ld i → ((sn 0).reg i).resp ≠ none → ((sn 0).reg i).res = 2) :
    (SettleKeep ((sn 0).reg ld) ((sn 8).reg ld) ∧ SettleBase (sn 8) ld b ∧ ((sn 8).reg ld).claim = 0 ∧
      ((sn 8).reg ld).probe = 2 ∧ ((sn 8).reg ld).off = ((sn 0).reg ld).off +
        (Finset.univ.filter fun i => mate ((sn 0).reg ld) ((sn 0).reg i) = true).card + 1 ∧
      ((sn 8).reg ld).t = ((sn 0).reg ld).t ∧ ((sn 8).reg ld).added = ((sn 0).reg ld).added) ∨
    (ClosedTo (sn 0) ((sn 0).reg ld).lab b ((sn 0).G.degree b) ∧ ∃ L', L'.dep = ((sn 0).reg ld).dep ∧
      L'.lab = ((sn 0).reg ld).lab ∧ L'.role = .lead ∧ L'.claim = 0 ∧ L'.probe = 0 ∧ L'.mode = .expand ∧
      L'.t = ((sn 0).reg ld).t ∧ L'.added = ((sn 0).reg ld).added ∧ L'.quota = ((sn 0).reg ld).quota ∧
      (sn 8).reg ld = { endLead (tourRes L' (siteRec (sn 0) w).kid (siteRec (sn 0) w)) with T := T₀ + 8 } ∧
      (sn 8).pos ld = goTo (sn 0) b (tourRes L' (siteRec (sn 0) w).kid (siteRec (sn 0) w)).mv) := by
  have a2 := hsn.hi
  have hN := (h.rest ld (by rw [h.lead]; decide)).1
  have hgot := (h.rest2 ld (by rw [h.lead]; decide)).2
  obtain ⟨-, hvf, -, hex, hall⟩ := hP
  obtain ⟨m, hm'⟩ : ∃ m, m = (Finset.univ.filter fun i => mate ((sn 0).reg ld) ((sn 0).reg i) = true).card :=
    ⟨_, rfl⟩
  have hnf : ∀ co t, CoOf (sn 0) ld co → nfree { (sn 0).reg ld with T := t } co = m := fun co t g => by
    rw [hm']; exact nfree_all h g t
  have hob : ∀ co t, CoOf (sn 0) ld co → OwnBatch { (sn 0).reg ld with T := t } co := by
    rintro co t g a (rfl | ⟨g1, g2, g3⟩) g4
    · exact hown ld (Or.inl rfl) g4
    · obtain ⟨i, -, -, rfl⟩ := g.mem.1 g1
      exact hown i (Or.inr ((mate_def (treeAt_of_ok h) i).2 ⟨g2, g3⟩)) g4
  by_cases hd : ((sn 0).reg ld).off + m + 1 < (sn 0).G.degree b
  · left
    have key : ∀ co, CoOf (sn 0) ld co →
        leader ((sn 0).G.degree b) (revN ((sn 0).G.rev b)) { (sn 0).reg ld with T := T₀ } co 0 =
        ({ (sn 0).reg ld with probe := 1, off := ((sn 0).reg ld).off + m + 1, T := T₀ }, none) := by
      intro co g
      rw [leader_expand (T := T₀) (by exact hN) rfl (by omega) (by exact hm) (by decide)
        (by change ((sn 0).reg ld).probe ≠ 2; omega) (by exact hL0),
        expand_more (Y := { (sn 0).reg ld with T := T₀ }) hp hsc (hob co T₀ g) (by rw [hnf co T₀ g]; exact hd), hnf co T₀ g]
    have hcalm : Calm { (sn 0).reg ld with probe := 1, off := ((sn 0).reg ld).off + m + 1 } :=
      ⟨le_rfl, fun _ => ⟨hm, hL0, hsc⟩, Or.inl hL0, Or.inl hm⟩
    have h7 := reach7 hsn h hw hb
      (Z := { (sn 0).reg ld with probe := 1, off := ((sn 0).reg ld).off + m + 1 })
      (Y := { (sn 0).reg ld with probe := 1, off := ((sn 0).reg ld).off + m + 1 }) ⟨rfl, rfl, rfl, rfl, rfl⟩
      hgot hcalm ⟨rfl, rfl, rfl, rfl, rfl⟩ hcalm (Or.inl rfl) (fun co _ g _ _ => key co g)
      (fun co g _ => key co g) (fun co c T g0 _ _ =>
        leader_calm (T := T) (by exact hN) rfl g0 (by decide) (by decide)
          ⟨le_rfl, fun _ => ⟨hm, hL0, hsc⟩, Or.inl hL0, Or.inl hm⟩ (Or.inl rfl))
    obtain ⟨g1, g2⟩ := seven_probe hsn h7 h.lead rfl hd
    refine ⟨by rw [g1]; exact ⟨h.lead, rfl, hm, rfl, rfl, rfl⟩, g2, ?_⟩
    rw [g1, ← hm']; exact ⟨hL0, rfl, rfl, rfl, rfl⟩
  · right
    refine ⟨fun p hpd => ?_, { (sn 0).reg ld with
      probe := 0, off := ((sn 0).reg ld).off + m + 1, scan := 0, got := true }, rfl, rfl, h.lead, hL0, rfl, hm, rfl, rfl,
      rfl, ?_⟩
    · by_cases g : p < ((sn 0).reg ld).off
      · exact hcl p g
      · obtain ⟨i, ⟨g1, g2⟩, -⟩ := hex p (by omega) (by omega) (by omega)
        rcases hall i g1 with ⟨g3, -⟩ | ⟨p', u, g3, -, -, g4, -, -, -, g5⟩
        · rw [g2] at g3; cases g3
        · obtain rfl : p = p' := Option.some.inj (g2.symm.trans g3)
          have g6 := hown i g1 (by rw [g2]; simp)
          rcases (g5 hp).2 with g7 | g7 | g7
          · exact ⟨u, g4, g7.2⟩
          · omega
          · omega
    · obtain ⟨k1, k2, k3, k4, k5⟩ := tourRes_kept { (sn 0).reg ld with
        probe := 0, off := ((sn 0).reg ld).off + m + 1, scan := 0, got := true } (siteRec (sn 0) w).kid
        (siteRec (sn 0) w)
      have h7 := reach7 hsn h hw hb (Z := { (sn 0).reg ld with
          probe := 0, off := ((sn 0).reg ld).off + m + 1, scan := 3 }) ⟨rfl, rfl, rfl, rfl, rfl⟩ hgot
        ⟨Nat.zero_le 1, fun g => absurd (show (0 : ℕ) = 1 from g) (by decide), Or.inl hL0, Or.inl hm⟩ k1
        ⟨by rw [k2]; exact Nat.zero_le 1, fun g => absurd (show (0 : ℕ) = 1 from k2.symm.trans g) (by decide),
          Or.inl (k3.trans hL0), Or.inl (k4.trans hm)⟩ (Or.inr k5) (fun co c g g1 g2 => by
          rw [leader_expand (T := T₀) (by exact hN) rfl (by omega) (by exact hm) (by decide)
            (by change ((sn 0).reg ld).probe ≠ 2; omega) (by exact hL0),
            expand_end (Y := { (sn 0).reg ld with T := T₀ }) hp (hob co T₀ g) (by rw [hnf co T₀ g]; exact hd), hnf co T₀ g,
            expand_scan3 (Y := { (sn 0).reg ld with T := T₀, probe := 0, off := ((sn 0).reg ld).off + m + 1, scan := 3 })
              rfl rfl g1, g2, tourRes_T, ← hvf])
        (fun co g g1 => by
          rw [leader_expand (T := T₀) (by exact hN) rfl (by omega) (by exact hm) (by decide)
            (by change ((sn 0).reg ld).probe ≠ 2; omega) (by exact hL0),
            expand_end (Y := { (sn 0).reg ld with T := T₀ }) hp (hob co T₀ g) (by rw [hnf co T₀ g]; exact hd), hnf co T₀ g,
            expand_none (Y := { (sn 0).reg ld with T := T₀, probe := 0, off := ((sn 0).reg ld).off + m + 1, scan := 3 })
              rfl g1])
        (fun co c T g0 g1 g2 => by
          rw [leader_expand (T := T) (by exact hN) rfl g0 (by exact hm) (by decide)
            (by change (0 : ℕ) ≠ 2; decide) (by exact hL0), expand_scan3 rfl rfl g1, g2, tourRes_T, ← hvf])
      exact seven_move hsn h7 (k1.2.2.1.trans h.lead) k2 (k3.trans hL0)
        (by rw [k4]; change ((sn 0).reg ld).mode ≠ _; rw [hm]; decide)

/-- **After an event** the leader is on the way to the root, or at the root and begins UNCOVER. -/
def SettleOut (S : Snap n D k) (ld : Fin k) (M : ℕ) : Prop :=
  S.role ld ≠ .lead ∨ (S.role ld = .lead ∧ (S.reg ld).ev ≠ .no ∧ (S.reg ld).t ≤ M ∧
    ((S.reg ld).ev = .quota → M ≤ (S.reg ld).t) ∧
    ((S.reg ld).mode = .ret ∨ ((S.reg ld).mode = .uncover ∧ (S.reg ld).dep = 0 ∧ (S.reg ld).down = true ∧
      (S.reg ld).nx = none)))

theorem event_out {S : Snap n D k} {M T' : ℕ} {A : Reg} {e : Ev} (hR : S.reg ld = { endLead (event A e) with T := T' })
    (hr : A.role = .lead) (hmv : A.mv = none) (he : e ≠ .no) (h1 : A.t ≤ M) (h2 : e = .quota → M ≤ A.t) :
    SettleOut S ld M := by
  right
  unfold Snap.role
  rw [hR]
  unfold event
  by_cases hd : A.dep = 0
  · rw [ite_eq_left (by simp [hd])]
    refine ⟨hr, he, h1, h2, Or.inr ⟨rfl, ?_, rfl, rfl⟩⟩
    exact (newDep_none (Y := startTour { A with ev := e, scan := 0 } .uncover) hmv).trans hd
  · rw [ite_eq_right (by simp [hd])]
    exact ⟨hr, he, h1, h2, Or.inl rfl⟩

/-- **Back from a won claim**: an event, or the ports of the same node again. -/
theorem won_reg (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ ((sn 0).reg ld).lab ld b)
    (hw : OwnSite (sn 0) ((sn 0).reg ld).lab w) (hb : sitePos (sn 0) w = some b)
    (hmode : ((sn 0).reg ld).mode = .expand) (hp : ((sn 0).reg ld).probe = 0) (hcl4 : ((sn 0).reg ld).claim = 4)
    (hok : ((sn 0).reg ld).ok ≠ 0) (hsc : ((sn 0).reg ld).scan ≤ 1) (hoff : ((sn 0).reg ld).off < (sn 0).G.degree b)
    (hadd : ((sn 0).reg ld).added < ((sn 0).reg ld).quota) (hat : ((sn 0).reg ld).added ≤ ((sn 0).reg ld).t) :
    SettleOut (sn 8) ld (((sn 0).reg ld).t - ((sn 0).reg ld).added + ((sn 0).reg ld).quota) ∨
    (SettleKeep ((sn 0).reg ld) ((sn 8).reg ld) ∧ SettleBase (sn 8) ld b ∧ ((sn 8).reg ld).claim = 0 ∧
      ((sn 8).reg ld).probe = 2 ∧ ((sn 8).reg ld).off = ((sn 0).reg ld).off ∧
      ((sn 8).reg ld).t = ((sn 0).reg ld).t + 1 ∧ ((sn 8).reg ld).added = ((sn 0).reg ld).added + 1) := by
  have a2 := hsn.hi
  obtain ⟨hN, -, htr, -, hcmd⟩ := h.rest ld (by rw [h.lead]; decide)
  obtain ⟨hmv, hgot⟩ := h.rest2 ld (by rw [h.lead]; decide)
  have hgo : ∀ Y, Kept ((sn 0).reg ld) Y → Calm Y → (Y.probe = 1 ∨ Y.got = true) →
      claimBack { (sn 0).reg ld with got := true } = Y →
      St (sn 0) (sn 7) ((sn 0).reg ld).lab ld (sn 0).reg (sn 0).pos b (T₀ + 7) 7 Y := by
    intro Y g1 g2 g3 g4
    refine reach7 hsn h hw hb (Z := (sn 0).reg ld) Kept.rfl' hgot
      ⟨by omega, fun g => by omega, Or.inr hcl4, Or.inl hmode⟩ g1 g2 g3 ?_ ?_ ?_
    · intro co c _ g5 _
      rw [leader_claim4 (T := T₀) (by exact hN) rfl (by omega) (by exact hmode) (by decide) (by exact hp)
        (by exact hcl4), g5, ← g4]
      exact Prod.ext (claimBack_T hok T₀) rfl
    · intro co _ g5
      rw [leader_claim4 (T := T₀) (by exact hN) rfl (by omega) (by exact hmode) (by decide) (by exact hp)
        (by exact hcl4), g5]
    · intro co c T g0 g5 _
      rw [leader_claim4 (T := T) (by exact hN) rfl g0 (by exact hmode) (by decide) (by exact hp)
        (by exact hcl4), g5, ← g4]
      exact Prod.ext (claimBack_T hok T) rfl
  have hev : ∀ e, e ≠ .no → (e = .quota → ((sn 0).reg ld).quota ≤ ((sn 0).reg ld).added + 1) →
      claimBack { (sn 0).reg ld with got := true } = event (wonReg ((sn 0).reg ld)) e →
      SettleOut (sn 8) ld (((sn 0).reg ld).t - ((sn 0).reg ld).added + ((sn 0).reg ld).quota) := by
    intro e g1 g2 g4
    obtain ⟨k1, k2, k3, k4, k5⟩ := event_kept (wonReg ((sn 0).reg ld)) e
    have h7 := hgo _ k1 ⟨by rw [k2]; exact hp.le.trans (by decide),
      fun g => absurd ((k2.symm.trans g).symm.trans hp) (by decide), Or.inl k3, Or.inr k4⟩ (Or.inr k5) g4
    have := (seven_move hsn h7 (k1.2.2.1.trans h.lead) (k2.trans hp) k3
      (by rcases k4 with g | g <;> rw [g] <;> decide)).1
    refine event_out this h.lead hmv g1 ?_ fun g => ?_
    · change ((sn 0).reg ld).t + 1 ≤ _; omega
    · have := g2 g; change _ ≤ ((sn 0).reg ld).t + 1; omega
  have hwn := claimBack_won hok
  by_cases c1 : (wonReg ((sn 0).reg ld)).t = (wonReg ((sn 0).reg ld)).s
  · rw [ite_eq_left c1] at hwn
    exact Or.inl (hev .full (by decide) (fun g => by cases g) hwn)
  rw [ite_eq_right c1] at hwn
  by_cases c2 : 2 * ((sn 0).reg ld).N ≤ (wonReg ((sn 0).reg ld)).s
  · rw [ite_eq_left c2] at hwn
    exact Or.inl (hev .big (by decide) (fun g => by cases g) hwn)
  rw [ite_eq_right c2] at hwn
  by_cases c3 : ((sn 0).reg ld).quota ≤ ((sn 0).reg ld).added + 1
  · rw [ite_eq_left c3] at hwn
    exact Or.inl (hev .quota (by decide) (fun _ => c3) hwn)
  rw [ite_eq_right c3] at hwn
  right
  have h7 := (fun a1 a2 a3 => hgo _ a1 a2 a3 hwn) ⟨rfl, rfl, rfl, rfl, rfl⟩
    ⟨le_rfl, fun _ => ⟨hmode, rfl, hsc⟩, Or.inl rfl, Or.inl hmode⟩ (Or.inl rfl)
  obtain ⟨g1, g2⟩ := seven_probe hsn h7 h.lead rfl hoff
  refine ⟨by rw [g1]; exact ⟨h.lead, rfl, hmode, rfl, rfl, rfl⟩, g2, ?_⟩
  rw [g1]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
end Regs

section ClaimRegs
/-! ## The slots in which the leader acts on a node of nobody or of another tree -/

variable {sn : ℕ → Snap n D k} {N T₀ : ℕ} {ld : Fin k} {b u : Fin n} {w r : Site k} {τ : Kids (Site k)} {p : ℕ}
  {pre post : List (Visit (Site k))} {v : Visit (Site k)}

/-- **A prober has seen another tree**: the event `meet`. -/
theorem foreign_reg (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ ((sn 0).reg ld).lab ld b)
    (hE : Exp (sn 0) ((sn 0).reg ld) b w r τ pre v post) (hL : Free ((sn 0).reg ld))
    (hpr : ((sn 0).reg ld).probe = 3) (hf : ∃ p, Answer (sn 0) ld (· = 3) p) {M : ℕ}
    (hM : ((sn 0).reg ld).t ≤ M) : SettleOut (sn 8) ld M := by
  have a2 := hsn.hi
  have hN := (h.rest ld (by rw [h.lead]; decide)).1
  have hgot := (h.rest2 ld (by rw [h.lead]; decide)).2
  obtain ⟨p, ⟨i, hi, g1, g2, g3⟩, hmin⟩ := answer_least hf
  have hdec : ∀ co, CoOf (sn 0) ld co → ∀ deg rv, leader deg rv { (sn 0).reg ld with T := T₀ } co 0 =
      (expTail { doorReg ((sn 0).reg ld) p with T := T₀ } co 0, none) := by
    intro co hco deg rv
    rw [leader_expand (T := T₀) (by exact hN) rfl (by omega) (by exact hE.mode) (by decide)
      (by change ((sn 0).reg ld).probe ≠ 2; omega) (by exact hL.claim), expandStep_eq,
      ite_eq_right (by simp), ite_eq_left (by simp [hpr]), decide_door (p := p)]
    · rfl
    · exact (asked_answer (q := (· = 3)) h hco).2 ⟨i, hi, g1, g2, g3⟩
    · intro c x q1 q2 q3 q4
      exact hmin x ((asked_answer (q := (· = 3)) h hco).1 ⟨c, q1, q2, q3, q4⟩)
  have htail : ∀ (co : List Reg) (r t : ℕ) (c : Reg), rd { doorReg ((sn 0).reg ld) p with T := t } co r = some c →
      expTail { doorReg ((sn 0).reg ld) p with T := t } co r =
        { event { doorReg ((sn 0).reg ld) p with got := true } .meet with T := t } := by
    intro co r t c q
    unfold expTail
    rw [ite_eq_right (by simp [doorReg]), ite_eq_right (by simp [doorReg]), q]
    dsimp only
    rw [ite_eq_left (by simp [doorReg]), event_T]
  have hrd : ∀ co, rd { doorReg ((sn 0).reg ld) p with T := T₀ } co 0 = rd { (sn 0).reg ld with T := T₀ } co 0 :=
    fun co => rd_congr (a := { doorReg ((sn 0).reg ld) p with T := T₀ }) (a' := { (sn 0).reg ld with T := T₀ })
      rfl hgot.symm co 0
  have hgA : Gives (doorRec ((sn 0).reg ld).vf p) { doorReg ((sn 0).reg ld) p with got := true } := ⟨Or.inr rfl, rfl⟩
  have hgZ : Gives (doorRec ((sn 0).reg ld).vf p) (doorReg ((sn 0).reg ld) p) := ⟨Or.inr rfl, rfl⟩
  obtain ⟨⟨k1, k2, k3, -, k5⟩, k6, k7, k8, k9⟩ := event_kept { doorReg ((sn 0).reg ld) p with got := true } .meet
  have hcalm : Calm (event { doorReg ((sn 0).reg ld) p with got := true } .meet) :=
    ⟨by rw [k6]; exact Nat.zero_le _, fun g => (by rw [k6] at g; cases g), Or.inl (k7.trans hL.claim), Or.inr k8⟩
  have hcalmZ : Calm (doorReg ((sn 0).reg ld) p) :=
    ⟨Nat.zero_le _, fun g => (by cases g), Or.inl hL.claim, Or.inl hE.mode⟩
  have h7 := reach_put (f := doorRec ((sn 0).reg ld).vf p) (Z := doorReg ((sn 0).reg ld) p)
    (Y := event { doorReg ((sn 0).reg ld) p with got := true } .meet) hsn h hE.site hE.node rfl rfl hL.role rfl
    (Or.inr hgZ) k1 k2 (k3.trans hL.role) (event_gives hgA .meet)
    (fun r co q1 q2 => leader_calm (Y := { doorReg ((sn 0).reg ld) p with T := T₀ + r }) (N := N) (T := T₀ + r)
      hN rfl (by omega) (by omega) q1 ⟨hcalmZ.1, hcalmZ.2, hcalmZ.3, hcalmZ.4⟩
      (Or.inr (rd_got (Or.inr ⟨by omega, by omega⟩))))
    (fun r co q1 q2 => leader_calm (N := N) (T := T₀ + r)
      (Y := { event { doorReg ((sn 0).reg ld) p with got := true } .meet with T := T₀ + r })
      (k5.trans hN) rfl (by omega) q2 q1 ⟨hcalm.1, hcalm.2, hcalm.3, hcalm.4⟩ (Or.inr (rd_got (Or.inl k9))))
    (fun co c hco q1 _ => by
      rw [hdec co hco]
      refine Prod.ext (htail co 0 T₀ c ?_) rfl
      rw [← q1]; exact hrd co)
    (fun co hco q1 => by
      rw [hdec co hco]
      refine Prod.ext ?_ rfl
      unfold expTail
      rw [ite_eq_right (by simp [doorReg]), ite_eq_right (by simp [doorReg]),
        show rd { doorReg ((sn 0).reg ld) p with T := T₀ } co 0 = none from by
          rw [← q1]; exact hrd co])
    (fun co c q1 _ => by
      rw [leader_expand (T := T₀ + 4) (by exact hN) rfl (by omega) (by exact hE.mode) (by decide)
        (by change (0 : ℕ) ≠ 2; decide) (by exact hL.claim), expandStep_eq, ite_eq_right (by simp [doorReg]),
        ite_eq_right (by simp [doorReg])]
      exact Prod.ext (htail co 4 (T₀ + 4) c q1) rfl)
  have := (seven_move hsn h7 (k3.trans hL.role) k6 (k7.trans hL.claim)
    (by rcases k8 with g | g <;> rw [g] <;> decide)).1
  exact event_out this hL.role hL.mv (by decide) hM (fun g => by cases g)

/-- **Back from a lost claim**: the event `meet`. -/
theorem lost_reg (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ ((sn 0).reg ld).lab ld b)
    (hw : OwnSite (sn 0) ((sn 0).reg ld).lab w) (hp : sitePos (sn 0) w = some b)
    (hm : ((sn 0).reg ld).mode = .expand) (hpr : ((sn 0).reg ld).probe = 0) (hcl : ((sn 0).reg ld).claim = 4)
    (hok : ((sn 0).reg ld).ok = 0) (hclp : ((sn 0).reg ld).clp = some p) {M : ℕ}
    (hM : ((sn 0).reg ld).t ≤ M) : SettleOut (sn 8) ld M := by
  have a2 := hsn.hi
  obtain ⟨hN, -, htr, -, hcmd⟩ := h.rest ld (by rw [h.lead]; decide)
  obtain ⟨hmv, hgot⟩ := h.rest2 ld (by rw [h.lead]; decide)
  obtain ⟨A, hA⟩ : ∃ A : Reg, A = issue { (sn 0).reg ld with got := true, claim := 0 } .door
    ((sn 0).reg ld).vf (some p) none := ⟨_, rfl⟩
  have hg : Gives (doorRec ((sn 0).reg ld).vf p) A := by rw [hA]; exact ⟨Or.inr rfl, rfl⟩
  have hback : ∀ t, claimBack { (sn 0).reg ld with T := t, got := true } = { event A .meet with T := t } := by
    intro t
    unfold claimBack
    rw [ite_eq_left (by simp [hok]), hA, event_T, ← hclp]; rfl
  have hA2 : A.probe = 0 ∧ A.claim = 0 ∧ A.N = N ∧ A.got = true ∧ A.role = .lead ∧ A.id = ((sn 0).reg ld).id ∧
      A.lab = ((sn 0).reg ld).lab ∧ A.mv = none ∧ A.t = ((sn 0).reg ld).t := by
    rw [hA]; exact ⟨hpr, rfl, hN, rfl, h.lead, rfl, rfl, hmv, rfl⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := hA2
  obtain ⟨⟨k1, k2, k3, -, k5⟩, k6, k7, k8, k9⟩ := event_kept A .meet
  have hcalm : Calm (event A .meet) :=
    ⟨by rw [k6, b1]; exact Nat.zero_le _, fun g => (by rw [k6, b1] at g; cases g), Or.inl (k7.trans b2), Or.inr k8⟩
  have h7 := reach_put (f := doorRec ((sn 0).reg ld).vf p) (Z := (sn 0).reg ld)
    (Y := event A .meet) hsn h hw hp rfl rfl h.lead hgot
    (Or.inl hcmd) (k1.trans b6) (k2.trans b7) (k3.trans b5) (event_gives hg .meet)
    (fun r co q1 q2 => leader_calm (Y := { (sn 0).reg ld with T := T₀ + r }) (N := N) (T := T₀ + r)
      hN rfl (by omega) (by omega) q1 ⟨by change ((sn 0).reg ld).probe ≤ 1; omega,
        fun g => (by have : ((sn 0).reg ld).probe = 1 := g; omega), Or.inr hcl, Or.inl hm⟩
      (Or.inr (rd_got (Or.inr ⟨by omega, by omega⟩))))
    (fun r co q1 q2 => leader_calm (N := N) (T := T₀ + r) (Y := { event A .meet with T := T₀ + r })
      (k5.trans b3) rfl (by omega) q2 q1 ⟨hcalm.1, hcalm.2, hcalm.3, hcalm.4⟩ (Or.inr (rd_got (Or.inl (k9.trans b4)))))
    (fun co c hco q1 _ => by
      rw [leader_claim4 (T := T₀) (by exact hN) rfl (by omega) (by exact hm) (by decide) (by exact hpr)
        (by exact hcl), q1]
      exact Prod.ext (hback T₀) rfl)
    (fun co hco q1 => by
      rw [leader_claim4 (T := T₀) (by exact hN) rfl (by omega) (by exact hm) (by decide) (by exact hpr)
        (by exact hcl), q1])
    (fun co c q1 _ => by
      rw [leader_claim4 (T := T₀ + 4) (by exact hN) rfl (by omega) (by exact hm) (by decide) (by exact hpr)
        (by exact hcl), q1]
      exact Prod.ext (hback (T₀ + 4)) rfl)
  have := (seven_move hsn h7 (k3.trans b5) (k6.trans b1) (k7.trans b2)
    (by rcases k8 with g | g <;> rw [g] <;> decide)).1
  exact event_out this b5 b8 (by decide) (b9.le.trans hM) (fun g => by cases g)

/-- **The leader goes to a node that it wants to take**: its register, and the records of its tree. -/
theorem claim_reg (hsn : SlotRun sn N T₀) (h : TreeOk (sn 0) N T₀ ((sn 0).reg ld).lab ld b)
    (hE : Exp (sn 0) ((sn 0).reg ld) b w r τ pre v post) (hL : Free ((sn 0).reg ld))
    (hpr : ((sn 0).reg ld).probe = 3) (hdmv : ((sn 0).reg ld).dmv = 0) (hP : ProbeInv (sn 0) ld b w)
    (hres : ∀ i, i = ld ∨ Mate (sn 0) ld i → ((sn 0).reg i).resp ≠ none → ((sn 0).reg i).res ≠ 3)
    (hg : ∃ p, Answer (sn 0) ld (· ≤ 1) p) :
    (SettleKeep ((sn 0).reg ld) ((sn 8).reg ld) ∧ SettleBase (sn 8) ld b ∧ ((sn 8).reg ld).claim = 3 ∧
      ((sn 8).reg ld).off = ((sn 0).reg ld).off ∧ ((sn 8).reg ld).t = ((sn 0).reg ld).t ∧
      ((sn 8).reg ld).added = ((sn 0).reg ld).added ∧ ((sn 8).reg ld).vf = (siteRec (sn 0) w).kid) ∧
    ∃ p, ∀ x, OwnSite (sn 0) ((sn 0).reg ld).lab x → OwnSite (sn 8) ((sn 0).reg ld).lab x ∧
      sitePos (sn 8) x = sitePos (sn 0) x ∧
      siteRec (sn 8) x = if x = w then kidRec (some p) (siteRec (sn 0) w) else siteRec (sn 0) x := by
  classical
  have a1 := hsn.lo
  have a2 := hsn.hi
  have a3 := hsn.div
  have hG := hsn.graph 8 le_rfl
  have hN := (h.rest ld (by rw [h.lead]; decide)).1
  obtain ⟨p, ⟨i, hi, g1, g2, g3⟩, hmin⟩ := answer_least hg
  obtain ⟨-, hvf, -, -, hall⟩ := hP
  have hu : ∃ u, (sn 0).hop b p = some u := by
    rcases hall i hi with ⟨q, -⟩ | ⟨p', u, q1, -, -, q2, -⟩
    · rw [g3] at q; cases q
    · obtain rfl : p = p' := Option.some.inj (g3.symm.trans q1)
      exact ⟨u, q2⟩
  obtain ⟨u, hu⟩ := hu
  obtain ⟨Y, hY⟩ : ∃ Y, Y = goReg ((sn 0).reg ld) p (revN ((sn 0).G.rev b) p) := ⟨_, rfl⟩
  have hgY : Gives (kidRec (some p)) Y := by rw [hY]; exact ⟨Or.inl rfl, rfl⟩
  have b1 : Y.id = ((sn 0).reg ld).id ∧ Y.lab = ((sn 0).reg ld).lab ∧ Y.role = .lead ∧ Y.N = N ∧ Y.mode = .expand ∧
      Y.probe = 0 ∧ Y.claim = 1 ∧ Y.scan = 1 ∧ Y.mv = some p ∧ Y.cmd = .setf ∧ Y.dmv = 0 ∧ Y.got = true := by
    rw [hY]; exact ⟨rfl, rfl, hL.role, hN, hE.mode, rfl, rfl, rfl, rfl, rfl, hdmv, rfl⟩
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12⟩ := b1
  have s1 := lead_round (Y' := Y) (r := 0) hsn (by omega) h.st h.cast h.lead hL.cmd b2 b1 fun co hco => by
    change leader _ _ { (sn 0).reg ld with T := T₀ } co 0 = ({ Y with T := T₀ }, none)
    rw [leader_expand (T := T₀) (by exact hN) rfl (by omega) (by exact hE.mode) (by decide)
      (by change ((sn 0).reg ld).probe ≠ 2; omega) (by exact hL.claim), expandStep_eq,
      ite_eq_right (by simp), ite_eq_left (by simp [hpr]), decide_go (p := p)]
    · unfold expTail
      rw [ite_eq_left (by simp [goReg]), hY]; rfl
    · intro c q1 q2 q3
      rcases (asked_iff h hco c).1 q1 with rfl | ⟨m, q4, rfl⟩
      · exact hres ld (Or.inl rfl) q2 q3
      · exact hres m (Or.inr q4) q2 q3
    · exact (asked_answer (q := (· ≤ 1)) h hco).2 ⟨i, hi, g1, g2, g3⟩
    · intro c x q1 q2 q3 q4
      exact hmin x ((asked_answer (q := (· ≤ 1)) h hco).1 ⟨c, q1, q2, q3, q4⟩)
  have h7 : St (sn 0) (sn 7) ((sn 0).reg ld).lab ld (put (sn 0) w (kidRec (some p))).reg (sn 0).pos b (T₀ + 7) 7 Y := by
    obtain ⟨q, g1, -, g3⟩ := trace_run (f := kidRec (some p)) hsn h hE.site hE.node b3 hgY.cmds.1 hgY.cmds.2 hgY.2
      (fun r co q1 q2 => leader_go (Y := { Y with T := T₀ + r }) (N := N) (T := T₀ + r) b4 rfl (by omega) b5 q2 b6 b7 b8)
      6 1 false (by omega) le_rfl s1
    obtain ⟨t1, t2⟩ := hit_some (sn 0) w
    have : q = true := by
      cases hc : w.2 with
      | false => exact g3 1 le_rfl (by omega) (t1 hc)
      | true => exact g3 4 (by omega) (by omega) (t2 hc).1
    subst this; exact g1
  have hg7 := hsn.goods 7 (by omega)
  have hr' : (T₀ + 7) % 8 = 7 := by omega
  have hR := hsn.round 7 (by omega)
  have hG7 := hsn.graph 7 (by omega)
  have hrole7 : (sn 7).role ld = .lead := by unfold Snap.role; rw [h7.reg]; exact b3
  obtain ⟨hstl, -⟩ := trace_stl hsn h hE.site hE.node h7 b3 hgY.cmds.1 hgY.cmds.2 hgY.2
  have hlead : (sn 8).reg ld = { Y with claim := 3, mv := none, cmd := .no, dmv := 0, got := false, T := T₀ + 8 } ∧
      (sn 8).pos ld = u := by
    obtain ⟨co, hco, hreg, hpos⟩ := hR.step ld
    unfold outOf at hreg hpos
    have e : leader ((sn 0).G.degree b) (revN ((sn 0).G.rev b)) { Y with T := T₀ + 7 } co 7 =
        ({ Y with claim := 3, mv := none, cmd := .no, dmv := 0, got := false, T := T₀ + 7 }, some p) := by
      unfold leader
      rw [ite_eq_right (by simp [b6]), ite_eq_left (by rfl), ite_eq_right (by simp [b6])]
      have : newDep { Y with T := T₀ + 7 } = Y.dep := by unfold newDep; simp [b9, b11]
      dsimp only
      rw [this]
      simp only [b9, b5, b7]
      rfl
    rw [core_lead ((hg7 ld).lead hrole7) (by omega) (by omega), hr', h7.reg, h7.pos, hG7, e] at hreg hpos
    exact ⟨hreg, by rw [hpos, goTo_congr hG7]; exact goTo_hop hu⟩
  refine ⟨⟨?_, ?_, ?_⟩, p, fun x hx => ?_⟩
  · rw [hlead.1, hY]; exact ⟨hL.role, rfl, hE.mode, rfl, rfl, rfl⟩
  · unfold SettleBase
    rw [ite_eq_left (Or.inr (by rw [hlead.1])), hlead.1, hlead.2, hY]
    exact ⟨_, rfl, (hop_congr hG u _).trans (hop_rev hu)⟩
  · rw [hlead.1, hY]; exact ⟨rfl, rfl, rfl, rfl, hvf⟩
  · obtain ⟨i, c⟩ := x
    obtain ⟨q1, q2⟩ := hstl i hx.1.1 hx.2
    obtain ⟨q3, q4, q5⟩ := site_same (S := put (sn 0) w (kidRec (some p))) (l := ((sn 0).reg ld).lab) hG q1 q2 c
    exact ⟨q3.2 ((put_ownSite _).2 hx), q5.trans (put_sitePos _), q4.trans (put_siteRec _)⟩
end ClaimRegs

section Measure
/-! ## The measure -/

/-- **The progress measure.**  `L` is the register of the leader, and `p` is the weight of the entries of the
tour after its own.  With `m = t - added` nodes at the start of the tour, the ports from `off` on need at most
`(m + quota - off) / (m / 2 + 1)` further batches. -/
def settleVal (L : Reg) (p : ℕ) : ℕ :=
  if L.claim = 4 ∧ L.ok = 0 then 0
  else if L.claim = 4 then
    p + 12 * (L.quota - L.added - 1) + 2 * ((L.t - L.added + L.quota - L.off) / ((L.t - L.added) / 2 + 1)) + 3
  else p + 12 * (L.quota - L.added) +
    if L.claim = 3 then 2 * ((L.t - L.added + L.quota - L.off) / ((L.t - L.added) / 2 + 1))
    else if L.probe = 2 then 2 * ((L.t - L.added + L.quota - L.off) / ((L.t - L.added) / 2 + 1)) + 2
    else if L.probe = 3 then 2 * ((L.t - L.added + L.quota - L.off) / ((L.t - L.added) / 2 + 1)) + 1
    else if L.down then 7 else 1

/-- **The leader `ld` is on its EXPAND tour with the measure `c`**; `M` is the number of nodes at which the
quota is reached. -/
structure SettleBusy (S : Snap n D k) (ld : Fin k) (M c : ℕ) : Prop where
  lead : S.role ld = .lead
  mode : (S.reg ld).mode = .expand
  cap : (S.reg ld).t - (S.reg ld).added + (S.reg ld).quota = M
  work : ∃ b p, SettleBase S ld b ∧ (¬ ((S.reg ld).claim = 4 ∧ (S.reg ld).ok = 0) →
    ∀ w, OwnSite S (S.reg ld).lab w → sitePos S w = some b →
      SettleAt S (S.reg ld).lab (if (S.reg ld).claim = 3 then some (w, (S.reg ld).vf) else none) b (S.reg ld) p) ∧
    settleVal (S.reg ld) p = c

theorem batches_two {m q a : ℕ} (hq : q = (m + 3) / 4) (ha : a < q) : (m + q - 0) / (m / 2 + 1) ≤ 2 := by
  refine Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 ?_)
  omega

theorem batches_less {M g x y : ℕ} (hg : 0 < g) (h1 : x + g ≤ y) (h2 : y ≤ M) : (M - y) / g + 1 ≤ (M - x) / g := by
  rw [← Nat.add_div_right _ hg]
  exact Nat.div_le_div_right (by omega)

variable {S S₀ : Snap n D k} {N T j : ℕ} {ld : Fin k}

/-- What the joint invariant says about a leader in EXPAND that is not away with a claim or back from one. -/
theorem expand_data (hI : LeadInv S N j ld) (hm : (S.reg ld).mode = .expand) (c0 : (S.reg ld).claim = 0) :
    ∃ b w r τ pre v post, SettleBase S ld b ∧ Exp S (S.reg ld) b w r τ pre v post ∧
      (S.reg ld).added < (S.reg ld).quota ∧ (S.reg ld).t < (S.reg ld).s ∧ (S.reg ld).s < 2 * N ∧
      (v.came ≠ none → (S.reg ld).probe = 0 ∧ ClosedTo S (S.reg ld).lab b (S.G.degree b) ∧ (S.reg ld).nx = nxt S v) ∧
      (((S.reg ld).probe = 0 ∧ (S.reg ld).scan = 0 ∧ Resting S ld b) ∨
        ((S.reg ld).off < S.G.degree b ∧ (S.reg ld).scan ≤ 1 ∧ ClosedTo S (S.reg ld).lab b (S.reg ld).off ∧
          ProbeInv S ld b w)) := by
  unfold LeadInv at hI
  dsimp only at hI
  obtain ⟨b, w, r, τ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hI
  rw [hm] at h8
  dsimp only at h8
  unfold ExpandInv at h8
  dsimp only at h8
  obtain ⟨e1, e2, e3, e4, ⟨pre, v, post, e5, e6, e7, e8, e9⟩, e10⟩ := h8
  have hev : ((S.reg ld).ev = .meet) = False := by rw [e1]; simp
  rw [hev, ite_eq_right (by omega)] at h4
  have h7 : (S.reg ld).t < (S.reg ld).s ∧ (S.reg ld).s < 2 * N := by
    unfold EventOk at h7; rw [e1] at h7; exact h7
  rw [ite_eq_right (by omega)] at h5 h6
  refine ⟨b, w, r, τ, pre, v, post, h3, ⟨h1, h2, h4, h5, h6, hm, e1, e2, e3, e5, e6, e7.1, e7.2.1, e8⟩, e4, h7.1, h7.2,
    fun g => ⟨(e9 g).1, (e9 g).2.2, e7.2.2 g⟩, ?_⟩
  rcases e10 with ⟨p0, -, sc, hrs⟩ | ⟨off, sc, clo, ⟨-, hP⟩ | ⟨-, p, u, -, -, -, -, g | g⟩⟩
  · exact Or.inl ⟨p0, sc, hrs⟩
  · exact Or.inr ⟨off, sc, clo, hP⟩
  · exact absurd g.1 (by omega)
  · exact absurd g.1 (by omega)

/-- The same for a leader that is back from a won claim. -/
theorem won_data (hI : LeadInv S N j ld) (hm : (S.reg ld).mode = .expand) (c4 : (S.reg ld).claim = 4)
    (cok : (S.reg ld).ok ≠ 0) :
    ∃ b w r τ, S.pos ld = b ∧ OwnSite S (S.reg ld).lab w ∧ sitePos S w = some b ∧
      TreeInv S (S.reg ld).lab none False r τ ∧ (S.reg ld).added < (S.reg ld).quota ∧
      (S.reg ld).quota = ((S.reg ld).t - (S.reg ld).added + 3) / 4 ∧ (S.reg ld).down = true ∧
      (S.reg ld).off < S.G.degree b ∧ (S.reg ld).scan ≤ 1 ∧ (S.reg ld).probe = 0 ∧ Resting S ld b := by
  unfold LeadInv at hI
  dsimp only at hI
  obtain ⟨b, w, r, τ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hI
  rw [hm] at h8
  dsimp only at h8
  unfold ExpandInv at h8
  dsimp only at h8
  obtain ⟨e1, e2, e3, e4, ⟨pre, v, post, e5, e6, e7, e8, e9⟩, e10⟩ := h8
  have hev : ((S.reg ld).ev = .meet) = False := by rw [e1]; simp
  rw [hev, ite_eq_right (by omega)] at h4
  have hv : v.came = none := by by_contra g; have := (e9 g).2.1; omega
  rcases e10 with ⟨-, g, -⟩ | ⟨off, sc, clo, ⟨g, -⟩ | ⟨p0, p, u, -, -, -, -, g | g⟩⟩
  · omega
  · omega
  · exact absurd g.1 (by omega)
  · rw [ite_eq_right (by omega)] at h3
    exact ⟨b, w, r, τ, h3, h1, h2, h4, e4, e3, by rw [e7.2.1, hv]; rfl, off, sc, p0, g.2.1⟩

/-- The first port that is not closed is at most the number of nodes. -/
theorem settle_off_le (hI : LeadInv S N j ld) (hm : (S.reg ld).mode = .expand) (c0 : (S.reg ld).claim = 0)
    (p2 : (S.reg ld).probe = 2) : (S.reg ld).off ≤ (S.reg ld).t := by
  obtain ⟨b, w, r, τ, pre, v, post, -, hE, -, -, -, -, g | ⟨-, -, g, -⟩⟩ := expand_data hI hm c0
  · omega
  · exact (closed_le hE.tree g).trans hE.len.le

/-- A way to state that the leader is still on its tour, with no claim. -/
theorem settleBusy_of {S' : Snap n D k} {L : Reg} {b : Fin n} {p M : ℕ} (hk : SettleKeep L (S'.reg ld))
    (hB : SettleBase S' ld b) (h3 : (S'.reg ld).claim = 0) (hA : SettleAt S' L.lab none b (S'.reg ld) p)
    (hM : (S'.reg ld).t - (S'.reg ld).added + L.quota = M) :
    SettleBusy S' ld M (settleVal (S'.reg ld) p) := by
  refine ⟨hk.role, hk.mode, by rw [hk.quota]; exact hM, b, p, hB, fun _ w _ _ => ?_, rfl⟩
  rw [h3, hk.lab]; exact hA
end Measure

section Slot
/-! ## One slot of the EXPAND tour -/

variable {S₀ : Snap n D k} {sn : ℕ → Snap n D k} {N j M c : ℕ} {ld : Fin k}

theorem two_le_nodes {S : Snap n D k} {l : ℕ} {fix : Option (Site k × Option ℕ)} {d : Prop} {r : Site k}
    {τ : Kids (Site k)} (hk : k ≤ n) (hT : TreeInv S l fix d r τ) (h : τ.sites.length < crew S l) : 2 ≤ n := by
  have h1 : crew S l ≤ k := (Finset.card_le_univ _).trans (by simp)
  have h2 : 0 < τ.sites.length := by
    obtain ⟨⟨a, g, -⟩, -⟩ := hT
    rw [g]; simp [Kids.sites]
  omega

/-- **Every slot lowers the measure**, or it ends the tour. -/
theorem settle_tour_slot (hsn : SlotRun sn N (G0 N + 8 * j)) (h : GrowInv S₀ (sn 0) N j) (h' : GrowInv S₀ (sn 8) N (j + 1))
    (hW : SyncLinearCover.WaitOk (sn 0)) (hO : StepOk (sn 0)) (hP : ∀ i, PhaseReg N (G0 N) (S₀.reg i))
    (hid : ∀ i i', ((sn 0).reg i).id = ((sn 0).reg i').id → i = i')
    (hc : ∀ u v, Relation.ReflTransGen (PortAdj (sn 0).G) u v) (hk : k ≤ n) (hB : SettleBusy (sn 0) ld M c) :
    SettleOut (sn 8) ld M ∨ ∃ c' < c, SettleBusy (sn 8) ld M c' := by
  classical
  obtain ⟨hl, hm, hcap, b, p, hbase, hat, hval⟩ := hB
  have hG := hsn.graph 8 le_rfl
  have hA := growInv_treeAt h hid hl
  have hI := h.lead ld hl
  have hcar := growInv_carry h hl (Or.inl (by rw [hm]; decide))
  obtain ⟨-, hgot⟩ := hA.rest2 ld (by rw [hl]; decide)
  rcases expand_cases hA hcar (h.answer ld hl) hO hI hm with
    g | ⟨b', w, r, τ, pre, v, post, hT, hE, hL, p3, hadd, hlt, hsm, hv, hoff, hcl, hPr, g⟩ |
    ⟨c4, b', u, w, r, τ, v, q, hT, q1, q2, q3, p0, o0, q4, q5, q6, q7, q8, q9, q10, q11, q12, q13, q14⟩ |
    ⟨c3, b', u, q, w, r, τ, pre, v, post, p', hC, hCT⟩
  · -- no foreign node is concerned
    have hGH := guests_show (l := ((sn 0).reg ld).lab) fun l' _ => all_show hsn h hW hO hP hid l'
    obtain ⟨σ, hMv⟩ :=
      (expand_next hsn hA hcar (h.answer ld hl) hc hk hI g (fun _ => hGH.1) fun _ => hGH.2).sites
    rcases g.2 with ⟨c0, hown⟩ | ⟨c4, cok⟩
    · obtain ⟨b', w, r, τ, pre, v, post, hb', hE, hadd, hlt, hsm, hlater, hst⟩ := expand_data hI hm c0
      obtain rfl := hbase.eq hb'
      have hA0 := hat (by omega) w hE.site hE.node
      rw [ite_eq_right (by omega)] at hA0
      have hq := hE.quota
      rcases hst with ⟨p0, sc, hrs⟩ | ⟨off, sc, clo, hPr⟩
      · have hpos : (sn 0).pos ld = b := by
          unfold SettleBase at hbase; rwa [ite_eq_right (by omega)] at hbase
        have hT := hA.ok hpos hrs
        cases hd : ((sn 0).reg ld).down with
        | true =>
          have hn := two_le_nodes hk hE.tree (by rw [hE.len, hE.crew]; exact hlt)
          obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := fresh_reg hsn hT hE.site hE.node hm c0 p0 sc hd (degree_pos hc hn b)
          refine Or.inr ⟨_, ?_, settleBusy_of k1 k2 k3 (hA0.stay hG hMv hE.tree h'.apart hd k1.dep k1.down)
            (by rw [k6, k7]; exact hcap)⟩
          have := batches_two hq hadd
          rw [← hval]
          unfold settleVal
          rw [k3, k4, k5, k6, k7, k1.quota, c0, p0, hd]
          simp only [show ¬ ((0 : ℕ) = 4) by decide, show ¬ ((0 : ℕ) = 3) by decide, show ¬ ((0 : ℕ) = 2) by decide,
            false_and, ite_false, ite_true]
          omega
        | false =>
          have hvc : v.came ≠ none := by intro e; have := hE.down; rw [hd, e] at this; cases this
          obtain ⟨-, l2, l3⟩ := hlater hvc
          obtain ⟨k1, k2⟩ := later_reg hsn hT hE.site hE.node hm c0 p0 sc hd
          obtain ⟨p', k3, k4⟩ := hA0.step hG hMv hE.tree h'.apart h.apart hE.site hE.node (q := ((sn 0).reg ld).nx)
            (L' := { (sn 0).reg ld with got := true })
            (by rw [hd]; rfl) (fun e => settle_goes hc hk hE hlt l2 (l3.symm.trans e)) rfl k1 k2
          obtain ⟨⟨-, m2, m3, -, -⟩, m6, m7, m8, -⟩ := tourRes_kept { (sn 0).reg ld with got := true }
            ((sn 0).reg ld).nx (siteRec (sn 0) w)
          have m9 : ∀ (A : Reg) o R, (tourRes A o R).t = A.t ∧ (tourRes A o R).added = A.added ∧
              (tourRes A o R).quota = A.quota := by
            intro A o R; unfold tourRes; split
            · exact ⟨rfl, rfl, rfl⟩
            · split <;> exact ⟨rfl, rfl, rfl⟩
          obtain ⟨n1, n2, n3⟩ := m9 { (sn 0).reg ld with got := true } ((sn 0).reg ld).nx (siteRec (sn 0) w)
          have e1 : ((sn 8).reg ld).claim = 0 := by rw [k1]; exact m7.trans c0
          have e2 : ((sn 8).reg ld).probe = 0 := by rw [k1]; exact m6.trans p0
          have e3 : ((sn 8).reg ld).t = ((sn 0).reg ld).t := by rw [k1]; exact n1
          have e4 : ((sn 8).reg ld).added = ((sn 0).reg ld).added := by rw [k1]; exact n2
          have e5 : ((sn 8).reg ld).quota = ((sn 0).reg ld).quota := by rw [k1]; exact n3
          have e6 : ((sn 8).reg ld).lab = ((sn 0).reg ld).lab := by rw [k1]; exact m2
          refine Or.inr ⟨settleVal ((sn 8).reg ld) p', ?_, by unfold Snap.role; rw [k1]; exact m3.trans hl,
            by rw [k1]; exact m8.trans hm, by rw [e3, e4, e5]; exact hcap, (sn 8).pos ld, p', ?_, fun _ w _ _ => ?_, rfl⟩
          · rw [← hval, k4]
            unfold settleVal
            rw [e1, e2, e4, e5, c0, p0, hd]
            simp only [show ¬ ((0 : ℕ) = 4) by decide, show ¬ ((0 : ℕ) = 3) by decide, show ¬ ((0 : ℕ) = 2) by decide,
              false_and, ite_false, Bool.false_eq_true]
            omega
          · unfold SettleBase; rw [ite_eq_right (by omega)]
          · rw [e1, e6]; exact k3
      · have hdn : ((sn 0).reg ld).down = true := by
          rw [hE.down]
          cases e : v.came with
          | none => rfl
          | some x => have := (hlater (by rw [e]; simp)).1; rcases hPr.1 with g1 | g1 <;> omega
        rcases hPr.1 with p2 | p3
        · obtain ⟨k1, k2, k3, k4, k5, k6, k7⟩ := back_reg hsn hA hm c0 p2 hPr.2.2.1 hbase
          refine Or.inr ⟨_, ?_, settleBusy_of k1 k2 k3 (hA0.stay hG hMv hE.tree h'.apart hdn k1.dep k1.down)
            (by rw [k6, k7]; exact hcap)⟩
          rw [← hval]
          unfold settleVal
          rw [k3, k4, k5, k6, k7, k1.quota, c0, p2]
          simp
        · have hpos : (sn 0).pos ld = b := by
            unfold SettleBase at hbase; rwa [ite_eq_right (by omega)] at hbase
          have hrs : Resting (sn 0) ld b := by
            intro i hi
            rcases hPr.2.2.2.2 i (Or.inr hi) with ⟨-, g2, g3⟩ | ⟨p, u, -, -, -, -, -, g2, -, g3⟩
            · exact ⟨g3, by omega, hPr.2.2.1 i hi⟩
            · exact ⟨(g3 p3).1, by omega, hPr.2.2.1 i hi⟩
          have hT := hA.ok hpos hrs
          rcases own_reg hsn hT hE.site hE.node hm c0 p3 sc clo hPr (hown p3) with
            ⟨k1, k2, k3, k4, k5, k6, k7⟩ | ⟨l2, L', f1, f2, f3, f4, f5, f6, f7, f8, f9, k1, k2⟩
          · refine Or.inr ⟨_, ?_, settleBusy_of k1 k2 k3 (hA0.stay hG hMv hE.tree h'.apart hdn k1.dep k1.down)
              (by rw [k6, k7]; exact hcap)⟩
            have o1 := settle_off_le (h'.lead ld k1.role) k1.mode k3 k4
            have o2 := crew_mates hA hE.tree
            rw [hE.crew, hE.cov, hE.len] at o2
            have o3 := batches_less (M := ((sn 0).reg ld).t - ((sn 0).reg ld).added + ((sn 0).reg ld).quota)
              (g := (((sn 0).reg ld).t - ((sn 0).reg ld).added) / 2 + 1) (x := ((sn 0).reg ld).off)
              (y := ((sn 8).reg ld).off) (by omega) (by omega) (by omega)
            rw [← hval]
            unfold settleVal
            rw [k3, k4, k6, k7, k1.quota, c0, p3]
            simp only [show ¬ ((0 : ℕ) = 4) by decide, show ¬ ((0 : ℕ) = 3) by decide, show ¬ ((3 : ℕ) = 2) by decide,
              false_and, ite_false, ite_true]
            omega
          · obtain ⟨p', k3, k4⟩ := hA0.step hG hMv hE.tree h'.apart h.apart hE.site hE.node
              (q := (siteRec (sn 0) w).kid) (by rw [hdn]; rfl) (fun e => settle_goes hc hk hE hlt l2 (by
                have : v.came = none := by
                  have := hE.down; rw [hdn] at this
                  cases e : v.came with
                  | none => rfl
                  | some x => rw [e] at this; cases this
                unfold nxt; rw [this]; dsimp only; rw [hE.vsite]; exact e)) f1 k1 k2
            obtain ⟨⟨-, m2, m3, -, -⟩, m6, m7, m8, -⟩ := tourRes_kept L' (siteRec (sn 0) w).kid (siteRec (sn 0) w)
            have m9 : ∀ (A : Reg) o R, (tourRes A o R).t = A.t ∧ (tourRes A o R).added = A.added ∧
                (tourRes A o R).quota = A.quota := by
              intro A o R; unfold tourRes; split
              · exact ⟨rfl, rfl, rfl⟩
              · split <;> exact ⟨rfl, rfl, rfl⟩
            obtain ⟨n1, n2, n3⟩ := m9 L' (siteRec (sn 0) w).kid (siteRec (sn 0) w)
            have e1 : ((sn 8).reg ld).claim = 0 := by rw [k1]; exact m7.trans f4
            have e2 : ((sn 8).reg ld).probe = 0 := by rw [k1]; exact m6.trans f5
            have e3 : ((sn 8).reg ld).t = ((sn 0).reg ld).t := by rw [k1]; exact n1.trans f7
            have e4 : ((sn 8).reg ld).added = ((sn 0).reg ld).added := by rw [k1]; exact n2.trans f8
            have e5 : ((sn 8).reg ld).quota = ((sn 0).reg ld).quota := by rw [k1]; exact n3.trans f9
            have e6 : ((sn 8).reg ld).lab = ((sn 0).reg ld).lab := by rw [k1]; exact m2.trans f2
            refine Or.inr ⟨settleVal ((sn 8).reg ld) p', ?_, by unfold Snap.role; rw [k1]; exact m3.trans f3,
              by rw [k1]; exact m8.trans f6, by rw [e3, e4, e5]; exact hcap, (sn 8).pos ld, p', ?_, fun _ w _ _ => ?_, rfl⟩
            · rw [← hval, k4]
              unfold settleVal
              rw [e1, e2, e4, e5, c0, p3]
              simp only [show ¬ ((0 : ℕ) = 4) by decide, show ¬ ((0 : ℕ) = 3) by decide, show ¬ ((0 : ℕ) = 2) by decide,
                show ¬ ((3 : ℕ) = 2) by decide, false_and, ite_false, ite_true]
              omega
            · unfold SettleBase; rw [ite_eq_right (by omega)]
            · rw [e1, e6]; exact k3
    · -- back from a won claim
      obtain ⟨b', w, r, τ, h1, h2, h3, h4, hadd, hq, hdn, off, sc, p0, hrs⟩ := won_data hI hm c4 cok
      have hb' : SettleBase (sn 0) ld b' := by unfold SettleBase; rw [ite_eq_right (by omega)]; exact h1
      obtain rfl := hbase.eq hb'
      have hA0 := hat (by omega) w h2 h3
      rw [ite_eq_right (by omega)] at hA0
      rcases won_reg hsn (hA.ok h1 hrs) h2 h3 hm p0 c4 cok sc off hadd (by omega) with g | ⟨k1, k2, k3, k4, k5, k6, k7⟩
      · left; rwa [hcap] at g
      · refine Or.inr ⟨_, ?_, settleBusy_of k1 k2 k3 (hA0.stay hG hMv h4 h'.apart hdn k1.dep k1.down)
          (by rw [k6, k7]; omega)⟩
        rw [← hval]
        unfold settleVal
        rw [k3, k4, k5, k6, k7, k1.quota, c4]
        simp only [show ¬ ((0 : ℕ) = 4) by decide, show ¬ ((0 : ℕ) = 3) by decide, cok, and_false,
          false_and, ite_false, ite_true]
        rw [show ((sn 0).reg ld).t + 1 - (((sn 0).reg ld).added + 1) = ((sn 0).reg ld).t - ((sn 0).reg ld).added by omega]
        omega
  · -- a prober has seen a node that is not in the tree
    have hq := hE.quota
    rcases g with g | ⟨-, g1, g2⟩
    · exact Or.inl (foreign_reg hsn hT hE hL p3 g (by omega))
    right
    have c0 := hL.claim
    have hb' : SettleBase (sn 0) ld b' := by unfold SettleBase; rw [ite_eq_right (by omega)]; exact hT.pos
    obtain rfl := hbase.eq hb'
    have hA0 := hat (by omega) w hE.site hE.node
    rw [ite_eq_right (by omega)] at hA0
    obtain ⟨⟨k1, k2, k3, k5, k6, k7, k8⟩, x, hx⟩ := claim_reg hsn hT hE hL p3 (hO.dmv hl hgot) hPr g2 g1
    have hdn : ((sn 0).reg ld).down = true := by rw [hE.down, hv]; rfl
    -- the tree has the same sites
    have hsame : ∀ y, OwnSite (sn 8) ((sn 0).reg ld).lab y ↔ OwnSite (sn 0) ((sn 0).reg ld).lab y := by
      have h8 := h'.lead ld k1.role
      unfold LeadInv at h8
      dsimp only at h8
      obtain ⟨_, _, r', τ', -, -, -, d4, d5, -⟩ := h8
      rw [ite_eq_right (by omega), k6, Nat.add_zero, ← hE.len] at d5
      rw [k1.lab] at d4
      have e : τ.sites.toFinset = τ'.sites.toFinset := by
        refine Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_
        · exact List.mem_toFinset.2 ((d4.all y).2 (hx y ((hE.tree.all y).1 (List.mem_toFinset.1 hy))).1)
        · rw [List.toFinset_card_of_nodup d4.nodup, List.toFinset_card_of_nodup hE.tree.nodup, d5]
      intro y
      rw [← d4.all, ← hE.tree.all, ← List.mem_toFinset, ← List.mem_toFinset (a := y) (l := τ.sites), e]
    refine ⟨settleVal ((sn 8).reg ld) p, ?_, k1.role, k1.mode, by rw [k6, k7, k1.quota]; exact hcap, b, p, k2,
      fun _ w' hw' hp' => ?_, rfl⟩
    · rw [← hval]
      unfold settleVal
      rw [k3, k5, k6, k7, k1.quota, c0, p3]
      simp
    · rw [k1.lab] at hw' ⊢
      rw [ite_eq_left k3]
      have hw0 := (hsame w').1 hw'
      obtain rfl : w' = w := h.apart _ _ b hw0.1 hE.site.1 ((hx w' hw0).2.1.symm.trans hp') hE.node
      intro d r' τ' hT'
      have hback : TreeInv (sn 0) ((sn 0).reg ld).lab none False r' τ' := by
        refine treeInv_congr (S := sn 8) hG.symm (fun y => (hsame y).symm) (fun y hy => ?_) (fun g => by cases g)
          (fun _ y hy => hE.tree.noDoors id y hy) hT'
        obtain ⟨-, e1, e2⟩ := hx y ((hsame y).1 hy)
        unfold kidOf
        dsimp only
        rw [e1, e2, k8]
        by_cases e : y = w'
        · rw [ite_eq_left e, e, ite_eq_left rfl]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨pre', v', post', t1, t2, t3, t4⟩ := hA0 _ _ _ hback
      exact ⟨pre', v', post', t1,
        ((hx _ (tour_own hback (show v' ∈ τ'.tour by rw [t1]; simp)).1).2.1).trans t2,
        (atVisit_first t3 hdn k1.dep k1.down).2, t4⟩
  · -- back from a lost claim
    have : ((sn 0).reg ld).t ≤ M := by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hh⟩ := (by
        have h8 := hI; unfold LeadInv at h8; dsimp only at h8; exact h8)
      rw [hm] at hh; dsimp only at hh; unfold ExpandInv at hh; dsimp only at hh
      obtain ⟨-, -, e3, e4, -⟩ := hh
      omega
    exact Or.inl (lost_reg hsn hT q1 q2 hm p0 c4 o0 q4 this)
  · -- away with a claim
    have hb' : SettleBase (sn 0) ld b' := by
      unfold SettleBase; rw [ite_eq_left (Or.inr c3), hC.pos]; exact ⟨q, hC.retp, hC.hop⟩
    obtain rfl := hbase.eq hb'
    have hadd := hCT.add
    have hA0 := hat (by omega) w hCT.site hCT.node
    rw [ite_eq_left c3] at hA0
    by_cases hLo : Lost (sn 0) (sn 4) ld
    · right
      obtain ⟨-, g2, g3, -⟩ := lost_end hsn hC hLo
      have e4 : ((sn 8).reg ld).claim = 4 := by rw [g2]; rfl
      have e0 : ((sn 8).reg ld).ok = 0 := by rw [g2]; rfl
      refine ⟨0, ?_, by unfold Snap.role; rw [g2]; exact hl, by rw [g2]; exact hm, by rw [g2]; exact hcap, b, 0, ?_,
        fun g => absurd ⟨e4, e0⟩ g, ?_⟩
      · rw [← hval]
        unfold settleVal
        rw [ite_eq_right (by omega), ite_eq_right (by omega)]
        omega
      · unfold SettleBase
        rw [ite_eq_right (by rw [e4, show ((sn 8).reg ld).probe = 0 by rw [g2]; exact hC.probe]; decide)]; exact g3
      · unfold settleVal; rw [ite_eq_left ⟨e4, e0⟩]
    · obtain ⟨y, hWE⟩ := won_end hsn (growInv_calm0 h hO) hC
        (fun i i' a1 a2 a3 => (h.neutralApart i a1).2 i' a2 a3) hLo
      rcases hWE.lead with ⟨e, -⟩ | ⟨-, x, hreg, hpos, hz⟩
      · left; left
        unfold Snap.role; rw [← e, hWE.new]; change Role.stl ≠ Role.lead; decide
      right
      have hT' := hWE.tree hC hG hCT
      have e4 : ((sn 8).reg ld).claim = 4 := by rw [hreg]; rfl
      have e0 : ((sn 8).reg ld).ok = x := by rw [hreg]; rfl
      have e1 : ((sn 8).reg ld).lab = ((sn 0).reg ld).lab := by rw [hreg]; rfl
      have ed : ((sn 8).reg ld).dep = ((sn 0).reg ld).dep := by rw [hreg]; rfl
      have edn : ((sn 8).reg ld).down = ((sn 0).reg ld).down := by rw [hreg]; rfl
      have ep : ((sn 8).reg ld).probe = 0 := by rw [hreg]; exact hC.probe
      have ea : ((sn 8).reg ld).added = ((sn 0).reg ld).added := by rw [hreg]; rfl
      have et : ((sn 8).reg ld).t = ((sn 0).reg ld).t := by rw [hreg]; rfl
      have eq' : ((sn 8).reg ld).quota = ((sn 0).reg ld).quota := by rw [hreg]; rfl
      have eo : ((sn 8).reg ld).off = ((sn 0).reg ld).off := by rw [hreg]; rfl
      have hdn : ((sn 0).reg ld).down = true := by rw [hCT.down, hCT.first]; rfl
      refine ⟨settleVal ((sn 8).reg ld) (p + 8), ?_, by unfold Snap.role; rw [hreg]; exact hl, by rw [hreg]; exact hm,
        by rw [et, ea, eq']; exact hcap, b, p + 8, ?_, fun _ w' _ _ => ?_, rfl⟩
      · rw [← hval]
        unfold settleVal
        rw [e4, e0, ea, et, eq', eo, c3]
        simp only [show x ≠ 0 by omega, show ¬ ((3 : ℕ) = 4) by decide, and_false, false_and, ite_false, ite_true]
        omega
      · unfold SettleBase
        rw [ite_eq_right (by rw [e4, ep]; decide)]; exact hpos
      · rw [e4, e1]
        intro d r' τ' hT''
        have hMid : Moved (sn 8) (sn 8) ((sn 0).reg ld).lab id :=
          ⟨fun x h => ⟨h, rfl, rfl⟩, fun y h => ⟨y, h, rfl⟩, fun x y _ _ h => h⟩
        rw [moved_tree rfl hMid hT' hT'' h'.apart, kmap_id]
        obtain ⟨pre', v', post', t1, t2, t3, t4⟩ := hA0 _ _ _ hCT.tree
        have hvo := (tour_own' hCT.tree (show v' ∈ τ.tour by rw [t1]; simp)).1
        obtain ⟨f1, f2⟩ := atVisit_first (S' := sn 8) t3 hdn ed edn
        have hvw : v'.site = w := h.apart _ _ b hvo.1 hCT.site.1 t2 hCT.node
        obtain ⟨post'', t5⟩ := graft_tour (w := w) (c := ((y, false) : Site k)) τ hCT.tree.nodup t1 hvw f1
        refine ⟨pre', v', post'', t5, (hWE.site hG hvo).2.1.trans t2, f2, ?_⟩
        have s1 := settleWt_tour hCT.tree
        have s2 := settleWt_tour hT'
        rw [(graft_perm τ hCT.tree.nodup ((hCT.tree.all w).2 hCT.site)).length_eq, List.length_cons, t5,
          settleWt_append, settleWt_cons] at s2
        rw [t1, settleWt_append, settleWt_cons] at s1
        omega
end Slot

section Run
/-! ## The whole tour in a run -/

variable {S S₀ : Snap n D k} {N j m : ℕ} {ld : Fin k}

/-- **The measure at the beginning of the tour.** -/
theorem settle_start (hI : LeadInv S N j ld) (hE : ExpandAt S N ld m)
    (hap : ∀ x y v, IsSite S x → IsSite S y → sitePos S x = some v → sitePos S y = some v → x = y) :
    SettleBusy S ld (m + (m + 3) / 4) (8 * m - 1 + 12 * ((m + 3) / 4)) := by
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := hE.mode
  have ht := hE.t
  have hpos := hE.pos
  obtain ⟨b, w, r, τ, pre, v, post, hb, hX, -⟩ := expand_data hI m1 m6
  have hw : w = r := hX.vsite.symm.trans (tour_root hX.tree (by rw [hX.tour]; simp) (hX.dep.symm.trans m2))
  have hM : Moved S S (S.reg ld).lab id :=
    ⟨fun x h => ⟨h, rfl, rfl⟩, fun y h => ⟨y, h, rfl⟩, fun x y _ _ h => h⟩
  refine ⟨hE.lead, m1, by rw [m7, m8, ht]; omega, b, 8 * m - 8, hb, fun _ w' _ _ => ?_, ?_⟩
  · rw [m6]
    intro d r' τ' hT'
    have h9 := settleWt_tour hT'
    have h10 : τ'.sites.length = m := by
      rw [moved_tree rfl hM hX.tree hT' hap, sites_kmap, List.length_map, hX.len, ht]
    obtain rfl : r = r' := hT'.oneRoot _ (by rw [← hw]; exact hX.site) hX.tree.rootRec.1
    obtain ⟨a, ha, -⟩ := hT'.shape
    refine ⟨[], ⟨r, 0, none⟩, Kids.walk r 0 a, by rw [ha]; rfl, by rw [← hw]; exact hX.node,
      ⟨m2, m3, fun g => absurd rfl g⟩, ?_⟩
    rw [h10, ha] at h9
    simp only [Kids.tour, settleWt_cons] at h9
    simp at h9
    omega
  · unfold settleVal
    rw [m3, m4, m6, m7, m8]
    simp
    omega

/-- The joint invariant with its two companions, at every slot boundary before the last one. -/
theorem settle_joint (R : Run n D k) (hs : Sync R) (s : ℕ) (hI : StageInv (snap R (start s)) (2 ^ s))
    (hU : Unified (snap R (start s)) (snap R (slotT s 0)) (2 ^ s)) : ∀ j, j < growSlots s →
    GrowInv (snap R (slotT s 0)) (snap R (slotT s j)) (2 ^ s) j ∧
      SyncLinearCover.WaitOk (snap R (slotT s j)) ∧ StepOk (snap R (slotT s j)) := by
  intro j
  induction j with
  | zero => exact fun _ => ⟨(SyncLinearTours.growInv_start R hs s hI).1, (SyncLinearTours.growInv_start R hs s hI).2,
      stepOk_start hU.regs⟩
  | succ j ih =>
    intro hj
    obtain ⟨g1, g2, g3⟩ := ih (by omega)
    exact growInv_next_run R hs s j hU hj g1 g2 g3

/-- **The EXPAND tour in a run**, with the measure `c`: it ends within `c + 1` slots. -/
theorem settle_tour (R : Run n D k) (hs : Sync R) (s : ℕ) (hI : StageInv (snap R (start s)) (2 ^ s))
    (hU : Unified (snap R (start s)) (snap R (slotT s 0)) (2 ^ s)) (i : Fin k) (M : ℕ) :
    ∀ c j, j + (c + 1) < growSlots s → SettleBusy (snap R (slotT s j)) i M c →
      ∃ j' ≤ j + (c + 1), SettleOut (snap R (slotT s j')) i M := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro j hj hB
    obtain ⟨g1, g2, g3⟩ := settle_joint R hs s hI hU j (by omega)
    obtain ⟨hsn, hid⟩ := SyncLinearCover.slotRun_run R hs s j hU (by omega) g1
    have e8 : slotT s (j + 1) = slotT s j + 8 := by unfold slotT; omega
    have g1' := (settle_joint R hs s hI hU (j + 1) (by omega)).1
    rw [e8] at g1'
    have := settle_tour_slot hsn g1 g1' g2 g3 hU.regs hid R.hconn R.hkn hB
    rw [← e8] at this
    rcases this with g | ⟨c', g, g'⟩
    · exact ⟨j + 1, by omega, g⟩
    · obtain ⟨j', k1, k2⟩ := ih c' g (j + 1) (by omega) g'
      exact ⟨j', by omega, k2⟩

/-- **One slot on the way to the root.** -/
theorem ret_reg {sn : ℕ → Snap n D k} (hsn : SlotRun sn N (G0 N + 8 * j)) (h : GrowInv S₀ (sn 0) N j)
    (hid : ∀ i i', ((sn 0).reg i).id = ((sn 0).reg i').id → i = i') (hl : (sn 0).role ld = .lead)
    (hm : ((sn 0).reg ld).mode = .ret) (hd : ((sn 0).reg ld).dep ≠ 0) :
    (sn 8).role ld = .lead ∧ ((sn 8).reg ld).mode = .ret ∧ ((sn 8).reg ld).ev = ((sn 0).reg ld).ev ∧
      ((sn 8).reg ld).t = ((sn 0).reg ld).t ∧ ((sn 8).reg ld).dep + 1 = ((sn 0).reg ld).dep := by
  have hI := h.lead ld hl
  obtain ⟨hp, hc, hr⟩ := leadInv_zero hI (Or.inl hm)
  have hT := growInv_treeOk h hid hl hr
  obtain ⟨b', w, r, τ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := leadInv_data hI hp hc
  unfold ModeInv at h8
  rw [hm] at h8
  obtain ⟨-, -, -, m1, m2, v, m3, rfl, m4⟩ := h8
  obtain ⟨w', t1, t2, p, u, v', t3, t4, t5, t6⟩ := tour_parent h4 m3 (by rw [← m4]; exact hd)
  have hR := (ret_slot hsn hT (growInv_carry h hl (Or.inl (by rw [hm]; decide)))
    (hT.rest2 ld (by rw [hl]; decide)).2 hp hc hm hd h1 (h2.trans (congrArg some h3.symm))).lead.1
  refine ⟨by unfold Snap.role; rw [hR]; exact hl, by rw [hR]; exact hm, by rw [hR]; rfl, by rw [hR]; rfl, ?_⟩
  rw [hR]
  change newDep _ + 1 = _
  unfold newDep
  simp only [t3, Option.isNone_some, Bool.false_eq_true, ite_false]
  change ((sn 0).reg ld).dep - 1 + 1 = _
  omega

/-- **From the event to the root**: `d` slots suffice from the depth `d`. -/
theorem settle_ret (R : Run n D k) (hs : Sync R) (s : ℕ) (hI : StageInv (snap R (start s)) (2 ^ s))
    (hU : Unified (snap R (start s)) (snap R (slotT s 0)) (2 ^ s)) (i : Fin k) (M : ℕ) :
    ∀ d j, j + d < growSlots s → SettleOut (snap R (slotT s j)) i M → ((snap R (slotT s j)).reg i).dep ≤ d ∨
        (snap R (slotT s j)).role i ≠ .lead →
      ∃ j' ≤ j + d, (snap R (slotT s j')).role i ≠ .lead ∨
        ∃ m' e, UncoverAt (snap R (slotT s j')) i m' e ∧ m' ≤ M ∧ (e = .quota → M ≤ m') := by
  intro d
  induction d with
  | zero =>
    intro j hj hO hd
    rcases hO with g | ⟨g1, g2, g3, g4, g5⟩
    · exact ⟨j, le_rfl, Or.inl g⟩
    · have hd := hd.resolve_right fun g => g g1
      exact ⟨j, le_rfl, Or.inr ⟨_, _, ⟨g1, rfl, rfl, g2, by omega, g5.imp id fun g => ⟨g.1, g.2.2⟩⟩, g3, g4⟩⟩
  | succ d ih =>
    intro j hj hO hd
    rcases hO with g | ⟨g1, g2, g3, g4, g5⟩
    · exact ⟨j, by omega, Or.inl g⟩
    have hd := hd.resolve_right fun g => g g1
    by_cases h0 : ((snap R (slotT s j)).reg i).dep = 0
    · exact ⟨j, by omega, Or.inr ⟨_, _, ⟨g1, rfl, rfl, g2, h0, g5.imp id fun g => ⟨g.1, g.2.2⟩⟩, g3, g4⟩⟩
    have hm := g5.resolve_right fun g => h0 g.2.1
    obtain ⟨k1, -, -⟩ := settle_joint R hs s hI hU j (by omega)
    obtain ⟨hsn, hid⟩ := SyncLinearCover.slotRun_run R hs s j hU (by omega) k1
    have e8 : slotT s (j + 1) = slotT s j + 8 := by unfold slotT; omega
    have := ret_reg hsn k1 hid g1 hm h0
    rw [← e8] at this
    obtain ⟨q1, q2, q3, q4, q5⟩ := this
    change _ = ((snap R (slotT s j)).reg i).ev at q3
    change _ = ((snap R (slotT s j)).reg i).t at q4
    change _ = ((snap R (slotT s j)).reg i).dep at q5
    obtain ⟨j', k2, k3⟩ := ih (j + 1) (by omega)
      (Or.inr ⟨q1, by rw [q3]; exact g2, by rw [q4]; exact g3, by rw [q3, q4]; exact g4, Or.inl q2⟩) (Or.inl (by omega))
    exact ⟨j', by omega, k3⟩

/-- The depth of a leader after an event is less than the number of its nodes. -/
theorem out_dep {M : ℕ} (hI : S.role ld = .lead → LeadInv S N j ld) (hO : SettleOut S ld M) :
    (S.reg ld).dep ≤ M - 1 ∨ S.role ld ≠ .lead := by
  rcases hO with g | ⟨g1, -, g3, -, g5⟩
  · exact Or.inr g
  left
  rcases g5 with hm | g
  · obtain ⟨hp, hc, -⟩ := leadInv_zero (hI g1) (Or.inl hm)
    obtain ⟨b', w, r, τ, h1, h2, h3, h4, h5, h6, h7, h8⟩ := leadInv_data (hI g1) hp hc
    unfold ModeInv at h8
    rw [hm] at h8
    obtain ⟨-, -, -, -, -, v, m3, -, m4⟩ := h8
    have := tour_dep_lt h4 m3
    omega
  · omega

/-- The number of slots that the proof gives for the EXPAND tour of a tree with `m` nodes. -/
def settleCost (m : ℕ) : ℕ := 9 * m + 13 * ((m + 3) / 4) - 1

theorem settleCost_lt (m : ℕ) : settleCost m < expandCost m := by unfold settleCost expandCost; omega

/-- **EXPAND within `9 m + 13 ⌈m/4⌉ - 1` slots.** -/
theorem settle_by (R : Run n D k) (hs : Sync R) (s : ℕ) (hI : StageInv (snap R (start s)) (2 ^ s))
    (hU : Unified (snap R (start s)) (snap R (slotT s 0)) (2 ^ s)) {j : ℕ} {i : Fin k} {m : ℕ}
    (h : ExpandAt (snap R (slotT s j)) (2 ^ s) i m) (hj : j + settleCost m < growSlots s) :
    ∃ j' ≤ j + settleCost m, (snap R (slotT s j')).role i ≠ .lead ∨
      ∃ m' e, UncoverAt (snap R (slotT s j')) i m' e ∧
        m' ≤ m + (m + 3) / 4 ∧ (e = .quota → m + (m + 3) / 4 ≤ m') := by
  have hpos := h.pos
  unfold settleCost at hj ⊢
  obtain ⟨g1, -, -⟩ := settle_joint R hs s hI hU j (by omega)
  obtain ⟨j₁, k1, k2⟩ := settle_tour R hs s hI hU i _ _ j (by omega) (settle_start (g1.lead i h.lead) h g1.apart)
  obtain ⟨g2, -, -⟩ := settle_joint R hs s hI hU j₁ (by omega)
  obtain ⟨j', k3, k4⟩ := settle_ret R hs s hI hU i _ (m + (m + 3) / 4 - 1) j₁ (by omega) k2
    (out_dep (fun g => g2.lead i g) k2)
  exact ⟨j', by omega, k4⟩

/-- **The last obligation**: `SyncLinearEnd.ExpandBy`, without a condition. -/
theorem expandBy : SyncLinearEnd.ExpandBy := by
  intro n D k R hs s hI hU j i m h hj
  have := settleCost_lt m
  obtain ⟨j', h1, h2⟩ := settle_by R hs s hI hU h (by omega)
  exact ⟨j', by omega, h2⟩
end Run

section Assembly
/-! ## The obligations and the certificate, without a condition -/

/-- Obligation 4 of `SyncLinearDesign`, without a condition. -/
theorem expandOk : ExpandOk := SyncLinearEnd.expandOk_of_by growInvOk expandBy

/-- Obligation 6 of `SyncLinearDesign`, without a condition. -/
theorem growEndOk : GrowEndOk := SyncLinearEnd.growEndOk_of_expand growInvOk expandBy

/-- Obligation 8 of `SyncLinearDesign`, without a condition. -/
theorem regOk : RegOk 1792 :=
  SyncLinearRegs.regOk_of_obligations SyncLinearUnify.unifyOk coverOk expandOk uncoverOk growEndOk SyncLinearLink.linkOk

/-- **The certificate of the synchronous algorithm, without a condition**: the statement that
`SyncLinearRegs.exists_syncLinearCert_of_six` gives under six hypotheses. -/
theorem exists_syncLinearCert_unconditional : ∃ (ds : ℕ) (_ : 1 ≤ ds) (rule : ARule ds) (init : ∀ D, AMem ds D) (C : ℕ),
    SyncLinearCert ds rule init C :=
  SyncLinearRegs.exists_syncLinearCert_of_six SyncLinearUnify.unifyOk coverOk expandOk uncoverOk growEndOk
    SyncLinearLink.linkOk

/-- **Dispersion for all labels, without a condition**: every synchronous run of `slRule` with unique
labels (any natural numbers) is dispersed and at rest from some round `≤ 6752 k + 6752` on. -/
theorem disperse_wide (n D k : ℕ) (R : Run n D k) (hs : Sync R) :
    ∃ r ≤ 6752 * k + 6752, (∀ i j, i ≠ j → R.pos r i ≠ R.pos r j) ∧
      ∀ t, r ≤ t → ∀ i, R.pos t i = R.pos r i :=
  disperse_of_obligations SyncLinearPhases.startOk SyncLinearUnify.unifyOk coverOk expandOk
    uncoverOk growEndOk SyncLinearLink.linkOk n D k R hs
end Assembly

end MobilityMatters.Survey.Dispersion.SyncLinearSettle

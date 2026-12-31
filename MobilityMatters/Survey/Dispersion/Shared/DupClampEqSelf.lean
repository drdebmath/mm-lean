module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

@[expose] public section

/-!
# Shared helpers of the `AsyncRootedLinear/Run` files

One proof of each helper that two files used to prove separately. The first five
come from the start-phase files `Run/Fresh.lean` and `Run/Init.lean` (hub task 7743,
found at 10c5c5082); `rank_surj` comes from `Run/MacroMoveDfsStopClosedInv.lean` and
`Run/MacroMoveDfsStopProbe.lean` (hub task 7758, found at 194c5c66b). These files import
this module and keep their old public names as thin applications, statements unchanged.

| source | Lean name | status |
|---|---|---|
| (helper) `Reg.clamp` is the identity on registers bounded by `B` | `clamp_eq_self` | PROVED |
| (helper) settled owner with no stage-4 member waits | `stepSettled_wait` | PROVED |
| (helper) member waits in stage `ARR` (owner absent or count `< k - 1`) | `stepMember_wait` | PROVED |
| (helper) one `rootedRule` step from a `step` result | `rootedRule_of_step` | PROVED |
| (helper) some agent has label `0` | `exists_lab_zero` | PROVED |
| (helper) the ranks by an injective label of a set of agents are `0, ..., card - 1` | `rank_surj` | PROVED |
-/

namespace MobilityMatters.Survey.Dispersion.Shared

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

theorem clamp_eq_self {B : ℕ} {r : Reg} (h : ∀ x ∈ r.toList, x ≤ B) : Reg.clamp B r = r := by
  have hm : r.toList.map (fun x => min x B) = r.toList := by
    have key : ∀ l : List ℕ, (∀ x ∈ l, x ≤ B) → l.map (fun x => min x B) = l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons a l ih =>
        simp only [List.map_cons, min_eq_left (hl a (by simp)),
          ih (fun x hx => hl x (by simp [hx]))]
    exact key _ h
  unfold Reg.clamp; rw [hm, Reg.ofList_toList]


theorem stepSettled_wait (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hst : ∀ v ∈ os, v.r.stage = 0) : stepSettled deg revN me os = ⟨1, me.r, none⟩ := by
  unfold stepSettled
  simp only
  split
  · rfl
  · rename_i g0 hg
    have hmem : g0 ∈ os := (List.mem_filter.mp (List.mem_of_mem_head? hg)).1
    simp [hst g0 hmem]


theorem stepMember_wait (deg : ℕ) (revN : ℕ → ℕ) (l k : ℕ) (os : List View)
    (hst : ∀ v ∈ os, v.r.stage = 0)
    (hwait : (∀ v ∈ os, v.lab = 0 → v.role ≠ 1 ∧ isMem v = false) ∨
      (os.filter isMem).length + 1 ≠ k - 1) (hl : l ≠ 0) :
    stepMember deg revN ⟨l, 2, { kk := k, gsz := k - 1, head := 0 }⟩ os =
      ⟨2, { kk := k, gsz := k - 1, head := 0 }, none⟩ := by
  have hms : ((View.mk l 2 { kk := k, gsz := k - 1, head := 0 } :: os).filter isMem).filter
      (fun v => [0, 1].contains v.r.stage) =
      View.mk l 2 { kk := k, gsz := k - 1, head := 0 } :: os.filter isMem := by
    rw [List.filter_cons_of_pos (by rfl), List.filter_eq_self.mpr]
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · rfl
    · simp [hst v (List.mem_filter.mp hv).1]
  unfold stepMember
  simp only [hms]
  simp only [show ((0:ℕ) == 2) = false from rfl, show ((0:ℕ) == 0) = true from rfl,
    Bool.false_eq_true, ↓reduceIte]
  rcases hwait with h | h
  · rw [List.find?_eq_none.mpr ?_]
    · rfl
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · simp [hl]
    · by_cases h0 : v.lab = 0
      · obtain ⟨h1, h2⟩ := h v hv h0; simp [h0, h1, h2]
      · simp [h0]
  · split
    · simp only [List.length_cons]
      split
      · rename_i hc; exact absurd (by simpa using hc) h
      · rfl
    all_goals first | rfl | omega


theorem rootedRule_of_step {D deg : ℕ} {rv : Fin D → Fin D} {own : AMem rootedDs D}
    {others : Multiset (AMem rootedDs D)} (k : ℕ) (V : View)
    (hstep : ∀ revN, step deg revN (viewOf own)
      (((others.map toKey).sort (· ≤ ·)).map fromKey) = ⟨V.role, V.r, none⟩)
    (hteam : teamSize (viewOf own) (((others.map toKey).sort (· ≤ ·)).map fromKey) = k)
    (hfin : finish D k V.r = V.r) (hrole : V.role < rootedDs) (hlab : own.label.getD 0 = V.lab) :
    viewOf { (rootedRule D deg rv own others).1 with label := own.label } = V ∧
      (rootedRule D deg rv own others).2 = .stay := by
  simp only [rootedRule, hstep, hteam, hfin]
  refine ⟨?_, rfl⟩
  obtain ⟨l, ro, rg⟩ := V
  simp only at hrole hlab
  simp only [viewOf, decode_encode, roleFin, hrole, ↓reduceDIte, hlab]


theorem exists_lab_zero {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (hk : 0 < k) :
    ∃ z, R.lab z = 0 := by
  classical
  have hsub : Finset.univ.image R.lab ⊆ Finset.range k := by
    intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_range.mpr (R.hlabk a)
  have hcard : (Finset.range k).card ≤ (Finset.univ.image R.lab).card := by
    rw [Finset.card_image_of_injective _ R.hlab, Finset.card_range, Finset.card_univ,
      Fintype.card_fin]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have h0 : 0 ∈ Finset.univ.image R.lab := by rw [heq]; exact Finset.mem_range.mpr hk
  obtain ⟨z, -, hz⟩ := Finset.mem_image.mp h0
  exact ⟨z, hz⟩

/-- For an injective label `f`, the ranks (number of smaller labels in `S`) of the agents of `S`
are exactly `0, ..., S.card - 1`. -/
theorem rank_surj {k : ℕ} (S : Finset (Fin k)) (f : Fin k → ℕ) (hf : Function.Injective f) :
    ∀ r < S.card, ∃ m ∈ S, (S.filter (fun j => f j < f m)).card = r := by
  have hlt : ∀ m ∈ S, (S.filter (fun j => f j < f m)).card < S.card := fun m hm =>
    Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨m, hm, lt_irrefl _⟩)
  have hmono : ∀ m ∈ S, ∀ m' ∈ S, f m < f m' →
      (S.filter (fun j => f j < f m)).card < (S.filter (fun j => f j < f m')).card := by
    intro m hm m' hm' hlt'
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset (fun j hj => by
      simp only [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.trans hlt'⟩)]
    exact ⟨m, Finset.mem_filter.mpr ⟨hm, hlt'⟩, fun h => lt_irrefl _ (Finset.mem_filter.mp h).2⟩
  have hinj : Set.InjOn (fun m => (S.filter (fun j => f j < f m)).card) S := by
    intro m hm m' hm' he
    by_contra hne
    rcases lt_or_gt_of_ne (hf.ne hne) with h | h
    · exact absurd he (hmono m hm m' hm' h).ne
    · exact absurd he (hmono m' hm' m hm h).ne'
  have himg : S.image (fun m => (S.filter (fun j => f j < f m)).card) = Finset.range S.card := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr
      exact Finset.mem_range.mpr (hlt m hm)
    · rw [Finset.card_range, Finset.card_image_of_injOn hinj]
  intro r hr
  have : r ∈ S.image (fun m => (S.filter (fun j => f j < f m)).card) := by
    rw [himg]; exact Finset.mem_range.mpr hr
  obtain ⟨m, hm, he⟩ := Finset.mem_image.mp this
  exact ⟨m, hm, he⟩


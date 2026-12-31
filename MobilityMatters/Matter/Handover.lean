module

public import MobilityMatters.Matter.LCM

@[expose] public section

/-!
# Paired geometric handover

This file supplies only the geometric state update for a paired handover. It is
not an algorithm, scheduler, or implementation of either the 2014 turn protocol
or the canonical message-driven protocol.
-/

namespace MobilityMatters.Matter.Handover

open MobilityMatters.Matter

/-- The node retained by an expanded donor. -/
def retained (a : Amp) (keepHead : Bool) : Node :=
  if keepHead then a.head else a.tailNode

/-- The node vacated by an expanded donor. -/
def vacated (a : Amp) (keepHead : Bool) : Node :=
  if keepHead then a.tailNode else a.head

/-- Geometric preconditions for transferring the donor's vacated node to a
contracted recipient. -/
def Enabled {ι : Type*} (c : ι → Amp) (donor recipient : ι)
    (keepHead : Bool) : Prop :=
  donor ≠ recipient ∧ (c donor).expanded ∧ (c recipient).contracted ∧
    lattice.Adj (c recipient).head (vacated (c donor) keepHead)

/-- The paired physical update: the donor contracts into its retained node and
the recipient expands into the vacated node. The equality test is internal to
the geometry; it does not require particles to have or observe identifiers. -/
noncomputable def transfer {ι : Type*} (c : ι → Amp) (donor recipient : ι)
    (keepHead : Bool) : ι → Amp := by
  classical
  exact fun i =>
    if i = donor then
      { head := retained (c donor) keepHead, tail := none }
    else if i = recipient then
      { head := vacated (c donor) keepHead, tail := some (c recipient).head }
    else c i

theorem transfer_donor {ι : Type*} (c : ι → Amp) (d r : ι) (k : Bool)
    (h : d ≠ r) :
    transfer c d r k d = { head := retained (c d) k, tail := none } := by
  simp [transfer]

theorem transfer_recipient {ι : Type*} (c : ι → Amp) (d r : ι) (k : Bool)
    (h : d ≠ r) :
    transfer c d r k r = { head := vacated (c d) k, tail := some (c r).head } := by
  simp [transfer, Ne.symm h]

theorem transfer_other {ι : Type*} (c : ι → Amp) (d r i : ι) (k : Bool)
    (hid : i ≠ d) (hir : i ≠ r) : transfer c d r k i = c i := by
  simp [transfer, hid, hir]

/-- The retained node was occupied by the donor. -/
theorem retained_mem_occupied (a : Amp) (k : Bool) (ha : a.expanded) :
    retained a k ∈ a.occupied := by
  cases k
  · exact Amp.mem_occupied_tailNode a ha
  · exact Amp.mem_occupied_head a

/-- The vacated node was occupied by the donor. -/
theorem vacated_mem_occupied (a : Amp) (k : Bool) (ha : a.expanded) :
    vacated a k ∈ a.occupied := by
  cases k
  · exact Amp.mem_occupied_head a
  · exact Amp.mem_occupied_tailNode a ha

/-- The retained and vacated nodes partition the expanded donor's shape. -/
theorem occupied_partition (a : Amp) (k : Bool) (ha : a.expanded) :
    a.occupied = {retained a k, vacated a k} := by
  obtain ⟨t, ht⟩ := ha
  cases k <;> simp [retained, vacated, Amp.tailNode, Amp.occupied, ht,
    Finset.pair_comm]

/-- A well-formed expanded donor retains and vacates distinct nodes. -/
theorem retained_ne_vacated (a : Amp) (k : Bool) (ha : a.expanded)
    (hwf : a.WellFormed) : retained a k ≠ vacated a k := by
  obtain ⟨t, ht⟩ := ha
  have hadj : lattice.Adj a.head t := by
    simpa only [Amp.WellFormed, ht] using hwf
  cases k
  · simpa [retained, vacated, Amp.tailNode, ht] using hadj.ne'
  · simpa [retained, vacated, Amp.tailNode, ht] using hadj.ne

/-- The donor occupies just its retained node after the transfer. -/
theorem transfer_donor_occupied {ι : Type*} (c : ι → Amp) (d r : ι)
    (k : Bool) (h : d ≠ r) :
    (transfer c d r k d).occupied = {retained (c d) k} := by
  rw [transfer_donor c d r k h]
  rfl

/-- The recipient occupies the vacated node and its own former head. -/
theorem transfer_recipient_occupied {ι : Type*} (c : ι → Amp) (d r : ι)
    (k : Bool) (h : d ≠ r) :
    (transfer c d r k r).occupied = {vacated (c d) k, (c r).head} := by
  rw [transfer_recipient c d r k h]
  rfl

/-- The contracted donor's nodes are a subset of its former nodes. -/
theorem transfer_donor_occupied_subset {ι : Type*} (c : ι → Amp) (d r : ι)
    (k : Bool) (h : d ≠ r) (hd : (c d).expanded) :
    (transfer c d r k d).occupied ⊆ (c d).occupied := by
  rw [transfer_donor_occupied c d r k h]
  intro x hx
  have hx' : x = retained (c d) k := Finset.mem_singleton.mp hx
  rw [hx']
  exact retained_mem_occupied (c d) k hd

/-- The recipient's nodes come from the old donor-recipient pair. -/
theorem transfer_recipient_occupied_subset {ι : Type*} (c : ι → Amp) (d r : ι)
    (k : Bool) (h : d ≠ r) (hd : (c d).expanded) :
    (transfer c d r k r).occupied ⊆ (c d).occupied ∪ (c r).occupied := by
  rw [transfer_recipient_occupied c d r k h]
  intro x hx
  rcases Finset.mem_insert.mp hx with hx | hx
  · rw [hx]
    exact Finset.mem_union.mpr (Or.inl (vacated_mem_occupied (c d) k hd))
  · have hx' : x = (c r).head := Finset.mem_singleton.mp hx
    rw [hx']
    exact Finset.mem_union.mpr (Or.inr (Amp.mem_occupied_head (c r)))

/-- The pair occupies exactly the same union before and after handover. -/
theorem transfer_pair_occupied {ι : Type*} (c : ι → Amp) (d r : ι)
    (k : Bool) (h : d ≠ r) (hd : (c d).expanded) (hr : (c r).contracted) :
    (transfer c d r k d).occupied ∪ (transfer c d r k r).occupied =
      (c d).occupied ∪ (c r).occupied := by
  rw [transfer_donor_occupied c d r k h, transfer_recipient_occupied c d r k h,
    occupied_partition (c d) k hd, Amp.occupied_of_contracted (c r) hr]
  ext x
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

/-- A transfer preserves the set of occupied nodes exactly. -/
theorem occupiedNodes_transfer {ι : Type*} [DecidableEq ι]
    (c : ι → Amp) (d r : ι) (k : Bool) (h : Enabled c d r k) :
    occupiedNodes (transfer c d r k) = occupiedNodes c := by
  classical
  rcases h with ⟨hdr, hd, hr, _⟩
  have hp := transfer_pair_occupied c d r k hdr hd hr
  apply Set.ext
  intro x
  change (∃ i, x ∈ (transfer c d r k i).occupied) ↔ ∃ i, x ∈ (c i).occupied
  constructor
  · rintro ⟨i, hi⟩
    by_cases hid : i = d
    · subst i
      have hx : x ∈ (c d).occupied := transfer_donor_occupied_subset c d r k hdr hd hi
      exact ⟨d, hx⟩
    · by_cases hir : i = r
      · subst i
        rcases Finset.mem_union.mp
          (transfer_recipient_occupied_subset c d r k hdr hd hi) with hx | hx
        · exact ⟨d, hx⟩
        · exact ⟨r, hx⟩
      · rw [transfer_other c d r i k hid hir] at hi
        exact ⟨i, hi⟩
  · rintro ⟨i, hi⟩
    have hpair : x ∈ (c d).occupied ∪ (c r).occupied →
        ∃ j, x ∈ (transfer c d r k j).occupied := by
      intro hx
      rw [← hp] at hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact ⟨d, hx⟩
      · exact ⟨r, hx⟩
    by_cases hid : i = d
    · subst i
      exact hpair (Finset.mem_union.mpr (Or.inl hi))
    · by_cases hir : i = r
      · subst i
        exact hpair (Finset.mem_union.mpr (Or.inr hi))
      · refine ⟨i, ?_⟩
        rw [transfer_other c d r i k hid hir]
        exact hi

/-- Every particle remains well formed after an enabled paired transfer, from
well-formed input shapes. -/
theorem transfer_wellFormed {ι : Type*} (c : ι → Amp) (d r : ι) (k : Bool)
    (h : Enabled c d r k) (hwf : ∀ i, (c i).WellFormed) :
    ∀ i, (transfer c d r k i).WellFormed := by
  intro i
  rcases h with ⟨hdr, _, _, hadj⟩
  by_cases hid : i = d
  · subst i
    rw [transfer_donor c d r k hdr]
    trivial
  · by_cases hir : i = r
    · subst i
      rw [transfer_recipient c d r k hdr]
      exact hadj.symm
    · rw [transfer_other c d r i k hid hir]
      exact hwf i

/-- The two new shapes are disjoint: the retained node differs from the vacated
node and from the old recipient's head. -/
theorem transfer_pair_disjoint {ι : Type*} [DecidableEq ι]
    (c : ι → Amp) (d r : ι) (k : Bool) (h : Enabled c d r k)
    (hwf : ∀ i, (c i).WellFormed) (hex : Exclusive c) :
    Disjoint (transfer c d r k d).occupied (transfer c d r k r).occupied := by
  rcases h with ⟨hdr, hd, _, _⟩
  rw [transfer_donor_occupied c d r k hdr, transfer_recipient_occupied c d r k hdr]
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have hx' : x = retained (c d) k := Finset.mem_singleton.mp hx
  subst x
  rcases Finset.mem_insert.mp hy with hy | hy
  · exact retained_ne_vacated (c d) k hd (hwf d) hy
  · have hmem : retained (c d) k ∈ (c r).occupied := by
      rw [Finset.mem_singleton.mp hy]
      exact Amp.mem_occupied_head (c r)
    exact Finset.disjoint_left.mp (hex d r hdr)
      (retained_mem_occupied (c d) k hd) hmem

private theorem transfer_disjoint_other {ι : Type*} [DecidableEq ι]
    (c : ι → Amp) (d r i j : ι) (k : Bool) (h : Enabled c d r k)
    (hex : Exclusive c) (hi : i = d ∨ i = r) (hjd : j ≠ d) (hjr : j ≠ r) :
    Disjoint (transfer c d r k i).occupied (transfer c d r k j).occupied := by
  rcases h with ⟨hdr, hd, _, _⟩
  rw [transfer_other c d r j k hjd hjr]
  have hsub : (transfer c d r k i).occupied ⊆ (c d).occupied ∪ (c r).occupied := by
    rcases hi with hi | hi
    · subst i
      intro x hx
      exact Finset.mem_union.mpr
        (Or.inl (transfer_donor_occupied_subset c d r k hdr hd hx))
    · subst i
      exact transfer_recipient_occupied_subset c d r k hdr hd
  apply Finset.disjoint_left.mpr
  intro x hx hy
  rcases Finset.mem_union.mp (hsub hx) with hx | hx
  · exact Finset.disjoint_left.mp (hex d j (Ne.symm hjd)) hx hy
  · exact Finset.disjoint_left.mp (hex r j (Ne.symm hjr)) hx hy

/-- Exclusivity is preserved by the paired transfer, assuming well-formed,
exclusive input. -/
theorem transfer_exclusive {ι : Type*} [DecidableEq ι]
    (c : ι → Amp) (d r : ι) (k : Bool) (h : Enabled c d r k)
    (hwf : ∀ i, (c i).WellFormed) (hex : Exclusive c) :
    Exclusive (transfer c d r k) := by
  classical
  intro i j hij
  by_cases hid : i = d
  · subst i
    by_cases hjr : j = r
    · subst j
      exact transfer_pair_disjoint c d r k h hwf hex
    · exact transfer_disjoint_other c d r d j k h hex (Or.inl rfl)
        (Ne.symm hij) hjr
  · by_cases hir : i = r
    · subst i
      by_cases hjd : j = d
      · subst j
        exact (transfer_pair_disjoint c d r k h hwf hex).symm
      · exact transfer_disjoint_other c d r r j k h hex (Or.inr rfl)
          hjd (Ne.symm hij)
    · by_cases hjd : j = d
      · subst j
        exact (transfer_disjoint_other c d r d i k h hex (Or.inl rfl) hid hir).symm
      · by_cases hjr : j = r
        · subst j
          exact (transfer_disjoint_other c d r r i k h hex (Or.inr rfl) hid hir).symm
        · rw [transfer_other c d r i k hid hir, transfer_other c d r j k hjd hjr]
          exact hex i j hij

end MobilityMatters.Matter.Handover

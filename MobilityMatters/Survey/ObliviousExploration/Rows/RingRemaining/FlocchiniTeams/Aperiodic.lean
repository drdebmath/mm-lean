module

public import MobilityMatters.Assemble.GraphRobots.Assumptions.Model.Topology.RingWholeView.Base

@[expose] public section

/-!
# A ring configuration of `k` robots on `n` nodes with `gcd(n, k) = 1` is aperiodic

Part of hub task 1894 (part B of hub task 905); proved in hub task 2383.  [Flocchini2013Ring]
Algorithmica 65(3) 2013, §2.2 p.8: "if gcd(n, k) = 1, the configuration is aperiodic and either
asymmetric or it is symmetric with respect to a single axis of symmetry".  Program-independent;
`cnt x` is the number of robots on node `x` (towers allowed), `k` the total.

Proof: a rotation `r` fixing `cnt` fixes it on every coset of `H = zmultiples r`; every coset has
`|H|` elements, so `|H|` divides `k = ∑ cnt` (sum over the fibres of `ZMod n → ZMod n ⧸ H`), and
`|H|` divides `n` (Lagrange); `gcd(n, k) = 1` gives `H = ⊥`, so `r = 0`.  Two reflections `a - x`,
`b - x` compose to the rotation by `b - a`.

| Item | Lean | Status |
|---|---|---|
| no non-trivial rotation fixes the configuration | `rotation_eq_zero` | PROVED |
| at most one axis of symmetry | `reflection_unique` | PROVED |

`#print axioms` (both theorems): `propext`, `Classical.choice`, `Quot.sound`.
-/

namespace MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

/-- **Aperiodicity**: a rotation fixing a configuration of `k` robots with `gcd(n, k) = 1` is the
identity. -/
theorem rotation_eq_zero {n k : ℕ} [NeZero n] (hc : Nat.Coprime n k) (cnt : ZMod n → ℕ)
    (hsum : ∑ x, cnt x = k) (r : ZMod n) (hr : ∀ x, cnt (x + r) = cnt x) : r = 0 := by
  classical
  set H : AddSubgroup (ZMod n) := AddSubgroup.zmultiples r with hH
  have hnat : ∀ j : ℕ, ∀ z, cnt (z + j • r) = cnt z := by
    intro j
    induction j with
    | zero => intro z; simp
    | succ j ih => intro z; rw [succ_nsmul, ← add_assoc, hr, ih]
  have hint : ∀ m : ℤ, ∀ z, cnt (z + m • r) = cnt z := by
    intro m z
    rcases Int.eq_nat_or_neg m with ⟨j, rfl | rfl⟩
    · rw [natCast_zsmul]; exact hnat j z
    · rw [neg_zsmul, natCast_zsmul, ← sub_eq_add_neg]
      have := hnat j (z - j • r)
      rw [sub_add_cancel] at this
      exact this.symm
  have hmem : ∀ y ∈ H, ∀ z, cnt (z + y) = cnt z := by
    intro y hy z
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
    exact hint m z
  have hcoset : ∀ x y : ZMod n, (QuotientAddGroup.mk x : ZMod n ⧸ H) = QuotientAddGroup.mk y →
      cnt y = cnt x := by
    intro x y hxy
    have h := (QuotientAddGroup.eq).mp hxy
    have := hmem _ h x
    rwa [add_neg_cancel_left] at this
  have hfib : ∀ q : ZMod n ⧸ H,
      (Finset.univ.filter fun x : ZMod n => (QuotientAddGroup.mk x : ZMod n ⧸ H) = q).card
        = Nat.card H := by
    intro q
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
    symm
    refine Finset.card_bij (fun h _ => q.out + (h : ZMod n)) ?_ ?_ ?_
    · intro h _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      conv_rhs => rw [← QuotientAddGroup.out_eq' q]
      symm
      apply (QuotientAddGroup.eq).mpr
      simp
    · intro a _ b _ hab
      exact Subtype.ext (add_left_cancel hab)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      have hx' : (QuotientAddGroup.mk q.out : ZMod n ⧸ H) = QuotientAddGroup.mk x := by
        rw [QuotientAddGroup.out_eq', hx]
      refine ⟨⟨-q.out + x, (QuotientAddGroup.eq).mp hx'⟩, Finset.mem_univ _, ?_⟩
      simp
  have hk : Nat.card H ∣ k := by
    rw [← hsum, ← Finset.sum_fiberwise Finset.univ
      (fun x : ZMod n => (QuotientAddGroup.mk x : ZMod n ⧸ H)) cnt]
    apply Finset.dvd_sum
    intro q _
    have : ∀ x ∈ Finset.univ.filter fun x : ZMod n => (QuotientAddGroup.mk x : ZMod n ⧸ H) = q,
        cnt x = cnt q.out := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      apply hcoset
      rw [hx, QuotientAddGroup.out_eq']
    rw [Finset.sum_congr rfl this, Finset.sum_const, hfib q, smul_eq_mul]
    exact Dvd.intro _ rfl
  have hn : Nat.card H ∣ n := by
    have := AddSubgroup.card_addSubgroup_dvd_card H
    rwa [Nat.card_zmod] at this
  have h1 : Nat.card H = 1 := Nat.eq_one_of_dvd_coprimes hc hn hk
  have hbot : H = ⊥ := AddSubgroup.card_eq_one.mp h1
  have hrH : r ∈ H := AddSubgroup.mem_zmultiples r
  rw [hbot] at hrH
  exact (AddSubgroup.mem_bot).mp hrH

/-- **At most one axis**: two reflections fixing such a configuration are equal. -/
theorem reflection_unique {n k : ℕ} [NeZero n] (hc : Nat.Coprime n k) (cnt : ZMod n → ℕ)
    (hsum : ∑ x, cnt x = k) (a b : ZMod n) (ha : ∀ x, cnt (a - x) = cnt x)
    (hb : ∀ x, cnt (b - x) = cnt x) : a = b := by
  have hrot : ∀ x, cnt (x + (b - a)) = cnt x := by
    intro x
    have h := hb (a - x)
    rw [ha x] at h
    rw [← h]
    congr 1
    abel
  exact (sub_eq_zero.mp (rotation_eq_zero hc cnt hsum (b - a) hrot)).symm

end MobilityMatters.Survey.ObliviousExploration.RingRemaining.FlocchiniTeams

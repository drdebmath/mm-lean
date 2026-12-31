module

public import MobilityMatters.Techniques.GraphWalks.TourWalk

@[expose] public section

/-!
# The tour walker on a ring: every agent is settled after `k` rounds

On a ring every node has two ports, so a walker leaves by the port it did not enter by: its walk
never turns back (`x (s + 2) ≠ x s`).  A walk on a connected `2`-regular graph that never turns
back visits `n` distinct nodes in its first `n` positions (`ring_nodup`: a first repetition
`x m = x i` with `i > 0` would give the node `x i` three neighbours, and with `i = 0` the
positions `x 0, …, x (m - 1)` would be closed under adjacency, hence all the `n` nodes).  A walker
that is not settled after `k` rounds has passed `k` distinct nodes, each holding another settled
agent (`Run.card_passed_le`): impossible with `k` agents (`Run.all_settled_ring`).
-/

namespace MobilityMatters.Survey.Dispersion.TourWalkRing

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Dispersion.TourWalk

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- In a `2`-regular graph, two distinct neighbours of a node are all its neighbours. -/
theorem two_nbrs {H : SimpleGraph V} [DecidableRel H.Adj] (hreg : H.IsRegularOfDegree 2)
    {v a b z : V} (hab : a ≠ b) (ha : H.Adj v a) (hb : H.Adj v b) (hz : H.Adj v z) :
    z = a ∨ z = b := by
  have hsub : ({a, b} : Finset V) ⊆ H.neighborFinset v := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simpa
  have hcard : (H.neighborFinset v).card ≤ ({a, b} : Finset V).card := by
    rw [Finset.card_pair hab, SimpleGraph.card_neighborFinset_eq_degree, hreg v]
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  have hz' : z ∈ H.neighborFinset v := by simpa
  rw [← heq] at hz'
  simpa using hz'

/-- A set of nodes closed under adjacency, in a connected graph, holds every node. -/
theorem mem_of_closed {H : SimpleGraph V} (hconn : H.Connected) (S : Finset V) {v : V}
    (hv : v ∈ S) (hcl : ∀ y ∈ S, ∀ z, H.Adj y z → z ∈ S) (z : V) : z ∈ S := by
  obtain ⟨p⟩ := hconn.preconnected v z
  revert hv
  induction p with
  | nil => exact id
  | cons h _ ih => exact fun hv => ih (hcl _ hv _ h)

/-- **A walk that never turns back, on a connected `2`-regular graph, has distinct positions
for its first `n` steps.** -/
theorem ring_nodup {H : SimpleGraph V} [DecidableRel H.Adj] (hreg : H.IsRegularOfDegree 2)
    (hconn : H.Connected) (x : ℕ → V) :
    ∀ m, m < Fintype.card V → (∀ s, s < m → H.Adj (x s) (x (s + 1))) →
      (∀ s, s + 2 ≤ m → x (s + 2) ≠ x s) →
      ∀ a b, a ≤ m → b ≤ m → x a = x b → a = b := by
  intro m
  induction m with
  | zero => intro _ _ _ a b ha hb _; omega
  | succ m ih =>
    intro hm hadj hnb
    have ih' := ih (by omega) (fun s hs => hadj s (by omega)) (fun s hs => hnb s (by omega))
    -- the new position differs from the earlier ones
    have key : ∀ i, i ≤ m → x (m + 1) ≠ x i := by
      intro i hi heq
      by_cases him : i = m
      · subst him
        exact (hadj i (by omega)).ne heq.symm
      by_cases him1 : i + 1 = m
      · exact hnb i (by omega) (by rw [show i + 2 = m + 1 by omega]; exact heq)
      cases i with
      | succ j =>
        -- the node `x (j + 1)` would have three neighbours
        have h1 : H.Adj (x (j + 1)) (x j) := (hadj j (by omega)).symm
        have h2 : H.Adj (x (j + 1)) (x (j + 2)) := hadj (j + 1) (by omega)
        have h12 : x j ≠ x (j + 2) := fun h => hnb j (by omega) h.symm
        have h3 : H.Adj (x (j + 1)) (x m) := by rw [← heq]; exact (hadj m (by omega)).symm
        rcases two_nbrs hreg h12 h1 h2 h3 with h | h
        · have := ih' m j le_rfl (by omega) h; omega
        · have := ih' m (j + 2) le_rfl (by omega) h; omega
      | zero =>
        -- the positions `x 0, …, x m` are closed under adjacency
        have hm2 : 2 ≤ m := by omega
        let S := (Finset.range (m + 1)).image x
        have hxS : ∀ j, j ≤ m → x j ∈ S := fun j hj =>
          Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), rfl⟩
        have hcl : ∀ y ∈ S, ∀ z, H.Adj y z → z ∈ S := by
          intro y hy z hz
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hy
          rw [Finset.mem_range] at hj
          cases j with
          | zero =>
            have h1 : H.Adj (x 0) (x 1) := hadj 0 (by omega)
            have h2 : H.Adj (x 0) (x m) := by rw [← heq]; exact (hadj m (by omega)).symm
            have h12 : x 1 ≠ x m := fun h => by have := ih' 1 m (by omega) le_rfl h; omega
            rcases two_nbrs hreg h12 h1 h2 hz with rfl | rfl
            · exact hxS 1 (by omega)
            · exact hxS m le_rfl
          | succ l =>
            have h1 : H.Adj (x (l + 1)) (x l) := (hadj l (by omega)).symm
            have h2 : H.Adj (x (l + 1)) (x (l + 2)) := hadj (l + 1) (by omega)
            have h12 : x l ≠ x (l + 2) := fun h => hnb l (by omega) h.symm
            rcases two_nbrs hreg h12 h1 h2 hz with rfl | rfl
            · exact hxS l (by omega)
            · by_cases hl : l + 2 ≤ m
              · exact hxS _ hl
              · rw [show l + 2 = m + 1 by omega, heq]; exact hxS 0 (by omega)
        have hall : (Finset.univ : Finset V) ⊆ S :=
          fun z _ => mem_of_closed hconn S (hxS 0 (by omega)) hcl z
        have h1 := Finset.card_le_card hall
        have h2 : S.card ≤ m + 1 := Finset.card_image_le.trans (by simp)
        rw [Finset.card_univ] at h1
        omega
    intro a b ha hb hab
    by_cases ha' : a ≤ m <;> by_cases hb' : b ≤ m
    · exact ih' a b ha' hb' hab
    · exact absurd hab.symm (by rw [show b = m + 1 by omega]; exact key a ha')
    · exact absurd hab (by rw [show a = m + 1 by omega]; exact key b hb')
    · omega

/-- **On a ring, every agent is settled after `k` rounds** (`k ≤ n`). -/
theorem Run.all_settled_ring {n D k : ℕ} (R : Run n D k) (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj]
    (hcompat : ∀ v u, H.Adj v u ↔ ∃ p : Fin D, p.val < R.G.degree v ∧ R.G.nbr v p = u)
    (hreg : H.IsRegularOfDegree 2) (hconn : H.Connected) (hdeg : ∀ v, R.G.degree v = 2)
    (hkn : k ≤ n) : ∀ i, R.IsSet k i := by
  intro i
  by_contra hw
  have hk := i.pos
  let x : ℕ → Fin n := fun s => R.pos s i
  have hmv : ∀ s, s < k → ∃ p : Fin D,
      p.val = nextIdx (R.G.degree (R.pos s i)) (ent (R.lt s i)) ∧
      p.val < R.G.degree (R.pos s i) ∧
      R.pos (s + 1) i = R.G.nbr (R.pos s i) p ∧
      ent (R.lt (s + 1) i) = some (R.G.rev (R.pos s i) p) :=
    fun s hs => R.moves (R.walker_le hw (by omega)) (by rw [hdeg]; norm_num)
  have hadj : ∀ s, s < k → H.Adj (x s) (x (s + 1)) := by
    intro s hs
    obtain ⟨p, -, hp, hn, -⟩ := hmv s hs
    exact (hcompat _ _).2 ⟨p, hp, hn.symm⟩
  have hnb : ∀ s, s + 2 ≤ k → x (s + 2) ≠ x s := by
    intro s hs heq
    obtain ⟨p, -, hp, hn, he⟩ := hmv s (by omega)
    obtain ⟨p', hp'i, hp', hn', -⟩ := hmv (s + 1) (by omega)
    set r := R.G.rev (R.pos s i) p with hr
    have hrv : r.val < R.G.degree (R.pos (s + 1) i) := by
      rw [hn]; exact R.G.rev_valid _ _ hp
    have hback : R.G.nbr (R.pos (s + 1) i) r = R.pos s i := by
      rw [hn]; exact R.G.rev_spec _ _ hp
    have hpr : p' = r := by
      by_contra hne
      apply R.G.nbr_inj _ _ _ hp' hrv hne
      rw [hback, ← hn']
      exact heq
    rw [he] at hp'i
    have hd2 := hdeg (R.pos (s + 1) i)
    simp only [nextIdx] at hp'i
    rw [hpr, hd2] at hp'i
    rw [hd2] at hrv
    omega
  have hnodup := ring_nodup hreg hconn x (k - 1) (by rw [Fintype.card_fin]; omega)
    (fun s hs => hadj s (by omega)) (fun s hs => hnb s (by omega))
  have hcard : ((Finset.range k).image (fun s => R.pos s i)).card = k := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    exact hnodup a b (by omega) (by omega) hab
  have := R.card_passed_le hw
  omega

end MobilityMatters.Survey.Dispersion.TourWalkRing

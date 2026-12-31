module

public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventCore
public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventLineInner

@[expose] public section

/-!
# Reduce an initially collinear S run to two points

| Source | Lean name | Status |
| --- | --- | --- |
| Nakai et al. (2021), Algorithm 5, p. 23; Lemma 15, p. 25 | `event_line_initial` | PROVED |

One or two occupied points: the start is already `GatheredAtRest` or `CleanTwoS`. Otherwise the
ends `A`, `B` are two occupied points at maximal distance (`eli_choose_ends`). Invariant
(`EiInv`, preserved by every event while the configuration does not have exactly two points):
every robot is S, every position and every stop lies on the segment `A B`, a robot at an end
stays there (its stop and the destination of its held Look are its position), a held Look
snapshots the robot's position and keeps S, and `A`, `B` stay occupied. Under it the legal
outcome of every Look is LUMI's all-S line case (`ei_out`): an end stays, an inner robot heads
for a nearest end (midpoint ties included, either end). Termination: only an idle Look changes a
stop, and it moves the stop to an end or at least `1` closer to its nearest end
(`stopPoint_reaches_or_far`, `δ = 1`, any non-rigid stop); fairness gives an idle Look between
two arrivals, so every stop and then every robot reaches an end (`ei_robot_done`). Hence some
state has exactly the two points `A`, `B`; at the first one the invariant makes every residual
move or held Look stationary and S (`ei_clean`), i.e. `CleanTwoS`. The theorem holds for every
team `n ≥ 3`.
-/

namespace MobilityMatters.Survey.Gathering.NakaiN

open Classical MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Gathering.Models
open Nakai (cS cM cE)

/-- The distance of a point to the nearer of the two ends. -/
noncomputable def eiH (A B x : P) : ℝ := min (dist x A) (dist x B)

theorem eiH_zero {A B x : P} (h : eiH A B x ≤ 0) : x = A ∨ x = B := by
  unfold eiH at h
  rcases min_le_iff.1 h with h1 | h1
  · exact Or.inl (dist_le_zero.1 h1)
  · exact Or.inr (dist_le_zero.1 h1)

theorem eiH_end {A B x : P} (h : x = A ∨ x = B) : eiH A B x = 0 := by
  unfold eiH
  rcases h with h | h
  · rw [h, dist_self]; exact min_eq_left dist_nonneg
  · rw [h, dist_self]; exact min_eq_right dist_nonneg

/-- The per-robot part of the invariant. -/
abbrev EiRI {n : ℕ} (A B : P) (g : NState n) (i : Fin n) : Prop :=
  g.lt i = cS ∧ g.pos i ∈ segment ℝ A B ∧ eventStop g i ∈ segment ℝ A B ∧
  ((g.pos i = A ∨ g.pos i = B) → eventStop g i = g.pos i) ∧
  ∀ τ cf r, g.ph i = .looked τ cf r →
    (cf i).1 = g.pos i ∧ r.1 = cS ∧ ((g.pos i = A ∨ g.pos i = B) → r.2 = g.pos i)

/-- The invariant of the initial all-S line phase. -/
abbrev EiInv {n : ℕ} (A B : P) (g : NState n) : Prop :=
  (∀ i, EiRI A B g i) ∧ (∃ a, g.pos a = A) ∧ ∃ b, g.pos b = B

/-- A legal idle Look of robot `i`: it keeps S; an end stays, an inner robot heads for a
nearest end. -/
abbrev EiOut {n : ℕ} (A B : P) (g : NState n) (out : Fin n → Fin 3 × P) (e : Ev n P)
    (i : Fin n) : Prop :=
  e = .look i → g.ph i = .idle →
    (out i).1 = cS ∧ ((g.pos i = A ∨ g.pos i = B) → (out i).2 = g.pos i) ∧
    (¬(g.pos i = A ∨ g.pos i = B) → ((out i).2 = A ∨ (out i).2 = B) ∧
      dist (g.pos i) (out i).2 ≤ dist (g.pos i) A ∧ dist (g.pos i) (out i).2 ≤ dist (g.pos i) B)

theorem ei_ri_step {n : ℕ} {A B : P} (hAB : A ≠ B) {g g' : NState n}
    {tr : Fin n → ℝ} {out : Fin n → Fin 3 × P} {e : Ev n P} {i : Fin n}
    (hR : ElgR g g' tr out e i) (hI : EiRI A B g i) (ho : EiOut A B g out e i) :
    EiRI A B g' i := by
  obtain ⟨hl, hp, hs, hend, hlk⟩ := hI
  rcases hR with ⟨hp', hl', hph'⟩ | ⟨he, hidle, hp', hl', cf, hcf, hph'⟩ |
    ⟨τ, cf, r, hold, hp', hl', hph'⟩ | ⟨y, hold, hq, hl', hph'⟩ | ⟨y, hold, hp', hl', hph'⟩
  · have hs' : eventStop g' i = eventStop g i := elg_es_congr hp' hph'
    refine ⟨by rw [hl']; exact hl, by rw [hp']; exact hp, by rw [hs']; exact hs, ?_, ?_⟩
    · intro h
      rw [hp'] at h ⊢
      rw [hs']
      exact hend h
    · intro τ cf r h
      rw [hph'] at h
      rw [hp']
      exact hlk τ cf r h
  · obtain ⟨ho1, ho2, ho3⟩ := ho he hidle
    have hes : eventStop g' i = stopPoint (g.pos i) (out i).2 (tr i) 1 := by
      rw [elg_es_looked hph', hcf]
    have hd : (out i).2 ∈ segment ℝ A B := by
      by_cases hx : g.pos i = A ∨ g.pos i = B
      · rw [ho2 hx]; exact hp
      · rcases (ho3 hx).1 with h | h <;> rw [h]
        · exact left_mem_segment ℝ A B
        · exact right_mem_segment ℝ A B
    refine ⟨by rw [hl']; exact hl, by rw [hp']; exact hp, ?_, ?_, ?_⟩
    · rw [hes]
      exact (convex_segment A B).segment_subset hp hd (stopPoint_mem_segment _ _ _ _)
    · intro h
      rw [hp'] at h ⊢
      rw [hes, ho2 h, elg_stop_self]
    · intro τ cf' r h
      rw [hph'] at h
      cases h
      rw [hp']
      exact ⟨hcf, ho1, ho2⟩
  · obtain ⟨-, hr1, -⟩ := hlk τ cf r hold
    have hs' : eventStop g' i = eventStop g i := by
      rw [elg_es_moving hph', elg_es_looked hold]
    refine ⟨by rw [hl', hr1], by rw [hp']; exact hp, by rw [hs']; exact hs, ?_, ?_⟩
    · intro h
      rw [hp'] at h ⊢
      rw [hs']
      exact hend h
    · intro τ' cf' r' h
      rw [hph'] at h
      cases h
  · have hy : eventStop g i = y := elg_es_moving hold
    have hs' : eventStop g' i = y := elg_es_moving hph'
    have hyAB : y ∈ segment ℝ A B := hy ▸ hs
    refine ⟨by rw [hl']; exact hl, (convex_segment A B).segment_subset hp hyAB hq,
      by rw [hs']; exact hyAB, ?_, ?_⟩
    · intro h
      rw [hs']
      rcases h with h | h
      · have hq' : A ∈ segment ℝ (g.pos i) y := h ▸ hq
        rcases eli_ext hAB hp hyAB hq' with h1 | h1
        · have h3 := hend (Or.inl h1)
          rw [hy, h1] at h3
          rw [h, h3]
        · rw [h, h1]
      · have hq' : B ∈ segment ℝ (g.pos i) y := h ▸ hq
        rcases eli_extB hAB hp hyAB hq' with h1 | h1
        · have h3 := hend (Or.inr h1)
          rw [hy, h1] at h3
          rw [h, h3]
        · rw [h, h1]
    · intro τ cf r h
      rw [hph'] at h
      cases h
  · have hy : eventStop g i = y := elg_es_moving hold
    have hs' : eventStop g' i = g'.pos i := elg_es_idle hph'
    refine ⟨by rw [hl']; exact hl, by rw [hp', ← hy]; exact hs,
      by rw [hs', hp', ← hy]; exact hs, fun _ => hs', ?_⟩
    intro τ cf r h
    rw [hph'] at h
    cases h

/-- A robot at an end stays there under every event. -/
theorem ei_end_stay {n : ℕ} {A B : P} {g g' : NState n} {tr : Fin n → ℝ}
    {out : Fin n → Fin 3 × P} {e : Ev n P} {i : Fin n} (hR : ElgR g g' tr out e i)
    (hI : EiRI A B g i) (h : g.pos i = A ∨ g.pos i = B) : g'.pos i = g.pos i := by
  rcases hR with ⟨hp', -, -⟩ | ⟨-, -, hp', -, -⟩ | ⟨τ, cf, r, -, hp', -, -⟩ |
    ⟨y, hold, hq, -, -⟩ | ⟨y, hold, hp', -, -⟩
  · exact hp'
  · exact hp'
  · exact hp'
  · have hy : y = g.pos i := by rw [← elg_es_moving hold]; exact hI.2.2.2.1 h
    rw [hy, segment_same] at hq
    exact hq
  · rw [hp', ← elg_es_moving hold]; exact hI.2.2.2.1 h

theorem ei_pts {n : ℕ} (g : NState n) : pts (eventSupport g) = eventPoints g := by
  ext x
  rw [elg_mem_pts]
  simp only [eventPoints, Finset.mem_image, Finset.mem_univ, true_and]

/-- The ends of a support lying on a segment through two of its points are those two points. -/
theorem ei_ends_of {A B : P} (hAB : A ≠ B) {S : Sp} (hApts : A ∈ pts S) (hBpts : B ∈ pts S)
    (hseg : ∀ z ∈ pts S, z ∈ segment ℝ A B) : ends S = {A, B} := by
  ext x
  simp only [ends, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hno⟩
    by_contra hne
    exact hno ⟨A, hApts, B, hBpts, (⟨mem_segment_iff_wbtw.1 (hseg x hx),
      fun h => hne (Or.inl h), fun h => hne (Or.inr h)⟩ : Wbtw ℝ A x B ∧ x ≠ A ∧ x ≠ B)⟩
  · rintro (h | h)
    · rw [h]
      refine ⟨hApts, ?_⟩
      rintro ⟨y, hy, z, hz, hs⟩
      rcases eli_ext hAB (hseg y hy) (hseg z hz) (mem_segment_iff_wbtw.2 hs.1) with h1 | h1
      · exact hs.2.1 h1.symm
      · exact hs.2.2 h1.symm
    · rw [h]
      refine ⟨hBpts, ?_⟩
      rintro ⟨y, hy, z, hz, hs⟩
      rcases eli_extB hAB (hseg y hy) (hseg z hz) (mem_segment_iff_wbtw.2 hs.1) with h1 | h1
      · exact hs.2.1 h1.symm
      · exact hs.2.2 h1.symm

/-- Reflecting a point of a subset of `{A, B}` through its centre stays in the subset. -/
theorem ei_reflect {A B c : P} (hAB : A ≠ B) {N : Finset P} (hN : N ⊆ {A, B}) (hc : c ∈ N) :
    (2 : ℝ) • MobilityMatters.Variants.Gathering.ThreeColourWitness.centre N - c ∈ N := by
  have hc2 : c = A ∨ c = B := by
    have := hN hc
    rw [Finset.mem_insert, Finset.mem_singleton] at this
    exact this
  by_cases hboth : A ∈ N ∧ B ∈ N
  · have hNe : N = {A, B} := Finset.Subset.antisymm hN (by
      intro z hz
      rw [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h
      · rw [h]; exact hboth.1
      · rw [h]; exact hboth.2)
    have hcen : MobilityMatters.Variants.Gathering.ThreeColourWitness.centre N =
        (2 : ℝ)⁻¹ • (A + B) := by
      rw [hNe]
      simp [MobilityMatters.Variants.Gathering.ThreeColourWitness.centre, Finset.card_pair hAB,
        Finset.sum_pair hAB]
    rw [hcen, smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
    rcases hc2 with h | h
    · rw [h, add_sub_cancel_left]; exact hboth.2
    · rw [h, add_sub_cancel_right]; exact hboth.1
  · have hNe : N = {c} := by
      ext z
      rw [Finset.mem_singleton]
      constructor
      · intro hz
        have hz2 := hN hz
        rw [Finset.mem_insert, Finset.mem_singleton] at hz2
        rcases hz2 with h1 | h1 <;> rcases hc2 with h2 | h2
        · rw [h1, h2]
        · exact absurd ⟨h1 ▸ hz, h2 ▸ hc⟩ hboth
        · exact absurd ⟨h2 ▸ hc, h1 ▸ hz⟩ hboth
        · rw [h1, h2]
      · rintro rfl; exact hc
    rw [hNe, MobilityMatters.Variants.Gathering.ThreeColourWitness.centre_singleton, two_smul,
      add_sub_cancel_right]
    exact Finset.mem_singleton_self _

/-- On a support with ends `A`, `B`, the nearest end chosen by LUMI (either tie bit) is a
nearest end. -/
theorem ei_pn_mem {A B : P} (hAB : A ≠ B) {S : Sp} (hends : ends S = {A, B}) (x : P)
    (tb : Bool) : pn S x tb ∈ nearSet S x := by
  have hne : (nearSet S x).Nonempty := by
    obtain ⟨e, he, hmin⟩ := Finset.exists_min_image (ends S) (fun e => dist x e)
      (by rw [hends]; exact Finset.insert_nonempty _ _)
    exact ⟨e, Finset.mem_filter.2 ⟨he, hmin⟩⟩
  unfold pn
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  cases tb
  · rw [ite_eq_right_of_eq_false _ _ (eq_false Bool.false_ne_true)]
    refine ei_reflect hAB ?_ hne.choose_spec
    intro z hz
    rw [← hends]
    exact Finset.filter_subset _ _ hz
  · rw [ite_eq_left_of_eq_true _ _ (eq_true rfl)]
    exact hne.choose_spec

/-- Under the invariant, while there are not exactly two points, every legal Look is LUMI's
all-S line case. -/
theorem ei_out {n : ℕ} {A B : P} (hAB : A ≠ B) {g : NState n} (hI : EiInv A B g)
    (h2 : (eventPoints g).card ≠ 2) (i : Fin n) (b : Bool) (r : Fin 3 × P)
    (hb : Out4 (eventSupport g) (g.pos i) (g.lt i) b r) :
    r.1 = cS ∧ ((g.pos i = A ∨ g.pos i = B) → r.2 = g.pos i) ∧
    (¬(g.pos i = A ∨ g.pos i = B) → (r.2 = A ∨ r.2 = B) ∧
      dist (g.pos i) r.2 ≤ dist (g.pos i) A ∧ dist (g.pos i) r.2 ≤ dist (g.pos i) B) := by
  obtain ⟨hR, ⟨a, ha⟩, ⟨c, hc⟩⟩ := hI
  have hApts : A ∈ pts (eventSupport g) := (elg_mem_pts g A).2 ⟨a, ha⟩
  have hBpts : B ∈ pts (eventSupport g) := (elg_mem_pts g B).2 ⟨c, hc⟩
  have hseg : ∀ z ∈ pts (eventSupport g), z ∈ segment ℝ A B := fun z hz => by
    obtain ⟨k, rfl⟩ := (elg_mem_pts g z).1 hz
    exact (hR k).2.1
  have hcol : Col (pts (eventSupport g)) := elg_col_seg hseg
  have hcs : colset (eventSupport g) = {cS} := by
    ext c'
    rw [elg_colset, Finset.mem_singleton]
    constructor
    · rintro ⟨k, hk⟩; rw [← hk]; exact (hR k).1
    · rintro rfl; exact ⟨a, (hR a).1⟩
  have hk1 : ¬ (pts (eventSupport g)).card = 1 := by
    intro h
    obtain ⟨q, hq⟩ := Finset.card_eq_one.1 h
    rw [hq, Finset.mem_singleton] at hApts hBpts
    exact hAB (hApts.trans hBpts.symm)
  have hk2 : ¬ (pts (eventSupport g)).card = 2 := by rw [ei_pts]; exact h2
  have hends : ends (eventSupport g) = {A, B} := ei_ends_of hAB hApts hBpts hseg
  have hxe : g.pos i ∈ ends (eventSupport g) ↔ (g.pos i = A ∨ g.pos i = B) := by
    rw [hends, Finset.mem_insert, Finset.mem_singleton]
  rw [Out4, ite_eq_left_of_eq_true _ _ (eq_true hcol), (hR i).1] at hb
  by_cases hx : g.pos i = A ∨ g.pos i = B
  · have hx' := hxe.2 hx
    have hr : r = (cS, g.pos i) := by
      rw [hb]; unfold lumiN; simp only [hcs, hk1, hk2, hx', ↓reduceIte]
    subst hr
    exact ⟨rfl, fun _ => rfl, fun h => absurd hx h⟩
  · have hx' : g.pos i ∉ ends (eventSupport g) := fun h => hx (hxe.1 h)
    have hr : r = (cS, pn (eventSupport g) (g.pos i) b) := by
      rw [hb]; unfold lumiN; simp only [hcs, hk1, hk2, hx', ↓reduceIte]
    subst hr
    have hmem := ei_pn_mem hAB hends (g.pos i) b
    obtain ⟨hm1, hm2⟩ := Finset.mem_filter.1 hmem
    rw [hends] at hm1 hm2
    refine ⟨rfl, fun h => absurd h hx, fun _ => ⟨?_, hm2 A (Finset.mem_insert_self _ _),
      hm2 B (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩⟩
    rcases Finset.mem_insert.1 hm1 with h | h
    · exact Or.inl h
    · exact Or.inr (Finset.mem_singleton.1 h)

theorem ei_inv_step {n : ℕ} {A B : P} (hAB : A ≠ B) {g : NState n} {tr : Fin n → ℝ}
    {out : Fin n → Fin 3 × P} {e : Ev n P} (hI : EiInv A B g) (h2 : (eventPoints g).card ≠ 2)
    (hleg : ∀ i, e = .look i → g.ph i = .idle →
      ∃ b, Out4 (eventSupport g) (g.pos i) (g.lt i) b (out i)) :
    EiInv A B (eventStep g tr out e) := by
  obtain ⟨hR, ⟨a, ha⟩, ⟨c, hc⟩⟩ := hI
  have ho : ∀ i, EiOut A B g out e i := fun i he hidle => by
    obtain ⟨b, hb⟩ := hleg i he hidle
    exact ei_out hAB ⟨hR, ⟨a, ha⟩, ⟨c, hc⟩⟩ h2 i b _ hb
  refine ⟨fun i => ei_ri_step hAB (elg_r_step g tr out e i) (hR i) (ho i), ⟨a, ?_⟩, ⟨c, ?_⟩⟩
  · rw [ei_end_stay (elg_r_step g tr out e a) (hR a) (Or.inl ha)]; exact ha
  · rw [ei_end_stay (elg_r_step g tr out e c) (hR c) (Or.inr hc)]; exact hc

/-- At exactly two points the invariant gives a clean midpoint cycle. -/
theorem ei_clean {n : ℕ} {A B : P} (hAB : A ≠ B) {g : NState n} (hI : EiInv A B g)
    (h2 : (eventPoints g).card = 2) : CleanTwoS g := by
  obtain ⟨hR, ⟨a, ha⟩, ⟨c, hc⟩⟩ := hI
  have hsub : ({A, B} : Finset P) ⊆ eventPoints g := by
    intro x hx
    rw [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h
    · rw [h]; exact Finset.mem_image.2 ⟨a, Finset.mem_univ _, ha⟩
    · rw [h]; exact Finset.mem_image.2 ⟨c, Finset.mem_univ _, hc⟩
  have hEq : eventPoints g = {A, B} :=
    (Finset.eq_of_subset_of_card_le hsub (le_of_eq (by rw [h2, Finset.card_pair hAB]))).symm
  have hend : ∀ i, g.pos i = A ∨ g.pos i = B := fun i => by
    have : g.pos i ∈ eventPoints g := Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
    rw [hEq, Finset.mem_insert, Finset.mem_singleton] at this
    exact this
  unfold CleanTwoS Quiet
  refine ⟨h2, ?_⟩
  intro i
  refine ⟨(hR i).1, ?_, fun τ cf r h => ((hR i).2.2.2.2 τ cf r h).2.1⟩
  rcases h : g.ph i with _ | ⟨τ, cf, r⟩ | y
  · simp only [Stationary, h]
  · obtain ⟨h1, -, h3⟩ := (hR i).2.2.2.2 τ cf r h
    simp only [Stationary, h]
    exact ⟨h1, h3 (hend i)⟩
  · have := (hR i).2.2.2.1 (hend i)
    rw [elg_es_moving h] at this
    simp only [Stationary, h]
    exact this

/-- The potential: a Look moves its stop to an end or at least `1` closer to its nearest end. -/
theorem ei_look_dist {A B : P} (x d : P) (τ : ℝ)
    (h1 : (x = A ∨ x = B) → d = x)
    (h2 : ¬(x = A ∨ x = B) → (d = A ∨ d = B) ∧ dist x d ≤ dist x A ∧ dist x d ≤ dist x B) :
    eiH A B (stopPoint x d τ 1) ≤ eiH A B x ∧
    (¬(x = A ∨ x = B) → (stopPoint x d τ 1 = A ∨ stopPoint x d τ 1 = B) ∨
      eiH A B (stopPoint x d τ 1) + 1 ≤ eiH A B x) := by
  by_cases hx : x = A ∨ x = B
  · rw [h1 hx, elg_stop_self]
    exact ⟨le_refl _, fun h => absurd hx h⟩
  · obtain ⟨hdAB, hdA, hdB⟩ := h2 hx
    have hHx : eiH A B x = dist x d := by
      refine le_antisymm ?_ (le_min hdA hdB)
      rcases hdAB with h | h <;> rw [h]
      · exact min_le_left _ _
      · exact min_le_right _ _
    have hsd : eiH A B (stopPoint x d τ 1) ≤ dist (stopPoint x d τ 1) d := by
      rcases hdAB with h | h <;> rw [h]
      · exact min_le_left _ _
      · exact min_le_right _ _
    have hsum := dist_add_dist_of_mem_segment (stopPoint_mem_segment x d τ 1)
    have hxs := dist_nonneg (x := x) (y := stopPoint x d τ 1)
    refine ⟨by rw [hHx]; linarith, fun _ => ?_⟩
    rcases stopPoint_reaches_or_far x d τ 1 with h | h
    · left; rw [h]; exact hdAB
    · right; rw [hHx]; linarith

theorem ei_dist_step {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A B : P}
    (hAB : A ≠ B) (t : ℕ) (hI : EiInv A B (g t)) (h2 : (eventPoints (g t)).card ≠ 2)
    (i : Fin n) :
    eiH A B (eventStop (g (t + 1)) i) ≤ eiH A B (eventStop (g t) i) ∧
    (ev t = .look i → (g t).ph i = .idle →
      ¬(eventStop (g t) i = A ∨ eventStop (g t) i = B) →
      (eventStop (g (t + 1)) i = A ∨ eventStop (g (t + 1)) i = B) ∨
        eiH A B (eventStop (g (t + 1)) i) + 1 ≤ eiH A B (eventStop (g t) i)) := by
  by_cases hl : ev t = .look i ∧ (g t).ph i = .idle
  · obtain ⟨he, hidle⟩ := hl
    have h1 : eventStop (g (t + 1)) i = stopPoint ((g t).pos i) (out t i).2 (tr t i) 1 := by
      rw [hr.step t, he]; exact elg_look_ph _ _ _ i hidle
    have h0 : eventStop (g t) i = (g t).pos i := elg_es_idle hidle
    obtain ⟨b, hb⟩ := hr.legalLook t i he hidle
    obtain ⟨-, ho2, ho3⟩ := ei_out hAB hI h2 i b _ hb
    have := ei_look_dist (A := A) (B := B) ((g t).pos i) (out t i).2 (tr t i) ho2 ho3
    rw [h1, h0]
    exact ⟨this.1, fun _ _ hx => this.2 hx⟩
  · rcases elg_stop_cases (elg_R hr t i) with h | ⟨he, hidle, -⟩
    · rw [h]
      exact ⟨le_refl _, fun he hidle _ => absurd ⟨he, hidle⟩ hl⟩
    · exact absurd ⟨he, hidle⟩ hl

theorem ei_mono {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A B : P}
    (hAB : A ≠ B) (T : ℕ)
    (hgood : ∀ t, T ≤ t → EiInv A B (g t) ∧ (eventPoints (g t)).card ≠ 2) (i : Fin n)
    (t : ℕ) (ht : T ≤ t) :
    ∀ k, eiH A B (eventStop (g (t + k)) i) ≤ eiH A B (eventStop (g t) i) := by
  intro k
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    have hg := hgood (t + k) (by omega)
    exact (ei_dist_step hr hAB (t + k) hg.1 hg.2 i).1.trans ih

theorem ei_reach {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A B : P}
    (hAB : A ≠ B) (T : ℕ)
    (hgood : ∀ t, T ≤ t → EiInv A B (g t) ∧ (eventPoints (g t)).card ≠ 2) (i : Fin n) :
    ∀ N : ℕ, ∀ t, T ≤ t → eiH A B (eventStop (g t) i) ≤ N →
      ∃ t' ≥ t, eventStop (g t') i = A ∨ eventStop (g t') i = B := by
  intro N
  induction N with
  | zero =>
    intro t _ hN
    exact ⟨t, le_refl _, eiH_zero (by exact_mod_cast hN)⟩
  | succ N ih =>
    intro t ht hN
    by_cases hd : eventStop (g t) i = A ∨ eventStop (g t) i = B
    · exact ⟨t, le_refl _, hd⟩
    obtain ⟨s, hs, he, hidle⟩ := elg_idle_look hr i t
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
    have hm := ei_mono hr hAB T hgood i t ht k
    by_cases hd' : eventStop (g (t + k)) i = A ∨ eventStop (g (t + k)) i = B
    · exact ⟨t + k, hs, hd'⟩
    have hg := hgood (t + k) (by omega)
    rcases (ei_dist_step hr hAB (t + k) hg.1 hg.2 i).2 he hidle hd' with h | h
    · exact ⟨t + k + 1, by omega, h⟩
    · push_cast at hN
      obtain ⟨t', ht', h'⟩ := ih (t + k + 1) (by omega) (by linarith)
      exact ⟨t', by omega, h'⟩

theorem ei_robot_done {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A B : P}
    (hAB : A ≠ B) (T : ℕ)
    (hgood : ∀ t, T ≤ t → EiInv A B (g t) ∧ (eventPoints (g t)).card ≠ 2) (i : Fin n) :
    ∃ u, ∀ t, u ≤ t → (g t).pos i = A ∨ (g t).pos i = B := by
  obtain ⟨t0, ht0, h0⟩ := ei_reach hr hAB T hgood i
    ⌈eiH A B (eventStop (g T) i)⌉₊ T le_rfl (Nat.le_ceil _)
  obtain ⟨t1, ht1, ha1, y, hy⟩ := hr.fair i t0
  have hpos : (g (t1 + 1)).pos i = y := by
    rw [hr.step t1, ha1]
    simp only [eventStep, hy]
    exact Function.update_self _ _ _
  have hy' : y = A ∨ y = B := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht1
    have hm := ei_mono hr hAB T hgood i t0 (by omega) k
    have hz : eiH A B (eventStop (g t0) i) = 0 := eiH_end h0
    rw [elg_es_moving hy] at hm
    exact eiH_zero (by linarith)
  have hkeep : ∀ k, (g (t1 + 1 + k)).pos i = A ∨ (g (t1 + 1 + k)).pos i = B := by
    intro k
    induction k with
    | zero => rw [Nat.add_zero, hpos]; exact hy'
    | succ k ih =>
      have hg := hgood (t1 + 1 + k) (by omega)
      have hst := ei_end_stay (elg_R hr (t1 + 1 + k) i) (hg.1.1 i) ih
      show (g (t1 + 1 + k + 1)).pos i = A ∨ (g (t1 + 1 + k + 1)).pos i = B
      rw [hst]
      exact ih
  refine ⟨t1 + 1, fun t ht => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact hkeep k

/-- The initial configuration satisfies the invariant. -/
theorem ei_init {n : ℕ} {g : NState n} {A B : P} (hinit : EventInitial g)
    (hA : A ∈ eventPoints g) (hB : B ∈ eventPoints g)
    (hseg : ∀ x ∈ eventPoints g, x ∈ segment ℝ A B) : EiInv A B g := by
  have hmem : ∀ i, g.pos i ∈ eventPoints g := fun i =>
    Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
  obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hA
  obtain ⟨c, -, hc⟩ := Finset.mem_image.1 hB
  refine ⟨fun i => ?_, ⟨a, ha⟩, ⟨c, hc⟩⟩
  have hs : eventStop g i = g.pos i := elg_es_idle (hinit i).2
  refine ⟨(hinit i).1, hseg _ (hmem i), ?_, fun _ => hs, fun τ cf r h => ?_⟩
  · rw [hs]; exact hseg _ (hmem i)
  · rw [(hinit i).2] at h; cases h

theorem event_line_initial {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P}
    (hr : NRun g tr out ev) (hn : 3 ≤ n) (T : ℕ)
    (hinit : EventInitial (g T)) (hc : Col (eventPoints (g T))) :
    ∃ U ≥ T, GatheredAtRest (g U) ∨ CleanTwoS (g U) := by
  by_cases h3 : 3 ≤ (eventPoints (g T)).card
  swap
  · have hne : (eventPoints (g T)).Nonempty :=
      ⟨(g T).pos ⟨0, by omega⟩, Finset.mem_image.2 ⟨_, Finset.mem_univ _, rfl⟩⟩
    have hpos := hne.card_pos
    have hidle : ∀ i, eventStop (g T) i = (g T).pos i := fun i => elg_es_idle (hinit i).2
    rcases (show (eventPoints (g T)).card = 1 ∨ (eventPoints (g T)).card = 2 by omega)
      with h1 | h2
    · obtain ⟨q, hq⟩ := Finset.card_eq_one.1 h1
      refine ⟨T, le_rfl, Or.inl ?_⟩
      unfold GatheredAtRest
      refine ⟨q, fun i => ?_⟩
      have : (g T).pos i ∈ eventPoints (g T) := Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩
      rw [hq, Finset.mem_singleton] at this
      exact ⟨this, (hidle i).trans this⟩
    · refine ⟨T, le_rfl, Or.inr ?_⟩
      unfold CleanTwoS Quiet
      refine ⟨h2, ?_⟩
      intro i
      refine ⟨(hinit i).1, ?_, fun τ cf r h => ?_⟩
      · simp only [Stationary, (hinit i).2]
      · rw [(hinit i).2] at h; cases h
  obtain ⟨A, B, hAB, hA, hB, hseg⟩ := eli_choose_ends hc h3
  have h0 : EiInv A B (g T) := ei_init hinit hA hB hseg
  by_contra hcon
  have hrun : ∀ k, EiInv A B (g (T + k)) ∧ (eventPoints (g (T + k))).card ≠ 2 := by
    intro k
    induction k with
    | zero =>
      refine ⟨h0, ?_⟩
      show (eventPoints (g T)).card ≠ 2
      omega
    | succ k ih =>
      have hI' : EiInv A B (g (T + k + 1)) := by
        rw [hr.step (T + k)]
        exact ei_inv_step hAB ih.1 ih.2 (fun i he hidle => hr.legalLook _ i he hidle)
      refine ⟨hI', fun h => ?_⟩
      exact hcon ⟨T + k + 1, by omega, Or.inr (ei_clean hAB hI' h)⟩
  have hgood : ∀ t, T ≤ t → EiInv A B (g t) ∧ (eventPoints (g t)).card ≠ 2 := by
    intro t ht
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact hrun k
  choose u hu using fun i => ei_robot_done hr hAB T hgood i
  obtain ⟨t, ht⟩ : ∃ t, t = T + Finset.univ.sup u := ⟨_, rfl⟩
  have hTt : T ≤ t := by rw [ht]; exact Nat.le_add_right _ _
  obtain ⟨hI, hne2⟩ := hgood t hTt
  apply hne2
  obtain ⟨-, ⟨a, ha⟩, ⟨c, hc'⟩⟩ := hI
  have hEq : eventPoints (g t) = {A, B} := by
    ext x
    simp only [eventPoints, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨j, rfl⟩
      exact hu j t (le_trans (Finset.le_sup (f := u) (Finset.mem_univ j))
        (by rw [ht]; exact Nat.le_add_left _ _))
    · rintro (h | h)
      · exact ⟨a, ha.trans h.symm⟩
      · exact ⟨c, hc'.trans h.symm⟩
  rw [hEq, Finset.card_pair hAB]

end MobilityMatters.Survey.Gathering.NakaiN

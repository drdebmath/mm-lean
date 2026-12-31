module

public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventCore
public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventLineGather
public import MobilityMatters.Survey.Gathering.Shared.DupCyoExt

@[expose] public section

/-!
# Move the inner robots of a settled E line to the midpoint

| Source | Lean name | Status |
| --- | --- | --- |
| Nakai et al. (2021), Lemmas 18–19, pp. 28–29 | `event_line_inner_mid` | PROVED |

The ends `A`, `B` are two occupied points at maximal distance (`eli_choose_ends`); `m` is their
midpoint. Invariant (`EliInv`, preserved by every event while some robot is off `{A, B, m}`):
all robots are E, every position lies on `A B`, every stop lies on the segment from the position
to `m`, a robot at an end has stop = position, a held Look snapshots the position with outcome
`(E, m)` or `(E, position)` (the latter at an end), `A` and `B` stay occupied, and some robot is
off the ends (an inner robot never reaches an end, `eli_noend`). Then the ends of the support are
`{A, B}` (`eli_ends`), its midpoint is `m`, and the colset-`{E}` branch of `lumiN` gives
`(E, x)` at an end and `(E, m)` elsewhere (`eli_out`). Termination: as in `EventLineGather`, the
distance from the stop to `m` never grows and drops by `1` (or to `0`) at every idle Look off the
ends (`eli_dist_step`), so every robot ends at an end or at `m` (`eli_robot_done`). The first such
time `U` (`Nat.find`) is a settled E state on `{A, m, B}` (`eli_final`). The machinery `ElgR`,
`elg_r_step`, `elg_idle_look` etc. is imported from `EventLineGather`.
-/

namespace MobilityMatters.Survey.Gathering.NakaiN

open Classical MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Gathering.Models
open Nakai (cS cM cE)

/-! ## Segment geometry -/

/-- An end `A` of a segment lies between two of its points only if it is one of them. -/
theorem eli_ext {A B p q : P} (hAB : A ≠ B) (hp : p ∈ segment ℝ A B) (hq : q ∈ segment ℝ A B)
    (h : A ∈ segment ℝ p q) : p = A ∨ q = A := dup_cyo_ext hAB hp hq h

theorem eli_extB {A B p q : P} (hAB : A ≠ B) (hp : p ∈ segment ℝ A B) (hq : q ∈ segment ℝ A B)
    (h : B ∈ segment ℝ p q) : p = B ∨ q = B := by
  rw [segment_symm] at hp hq
  exact eli_ext hAB.symm hp hq h

/-- A point between an inner point and the midpoint is not an end. -/
theorem eli_noend {A B m p x : P} (hAB : A ≠ B) (hmAB : m ∈ segment ℝ A B) (hmA : m ≠ A)
    (hmB : m ≠ B) (hp : p ∈ segment ℝ A B) (hpe : ¬ (p = A ∨ p = B))
    (hx : x ∈ segment ℝ p m) : ¬ (x = A ∨ x = B) := by
  rintro (h | h)
  · rw [h] at hx
    rcases eli_ext hAB hp hmAB hx with h1 | h1
    · exact hpe (Or.inl h1)
    · exact hmA h1
  · rw [h] at hx
    rcases eli_extB hAB hp hmAB hx with h1 | h1
    · exact hpe (Or.inr h1)
    · exact hmB h1

theorem eli_mid_ne {A B : P} (hAB : A ≠ B) :
    (2 : ℝ)⁻¹ • (A + B) ≠ A ∧ (2 : ℝ)⁻¹ • (A + B) ≠ B := by
  constructor
  · intro h
    apply hAB
    have h2 : A - B = (2 : ℝ) • (A - (2 : ℝ)⁻¹ • (A + B)) := by module
    rw [h, sub_self, smul_zero] at h2
    exact sub_eq_zero.1 h2
  · intro h
    apply hAB
    have h2 : A - B = (2 : ℝ) • ((2 : ℝ)⁻¹ • (A + B) - B) := by module
    rw [h, sub_self, smul_zero] at h2
    exact sub_eq_zero.1 h2

/-- A finite collinear set with at least three points lies on the segment between two of its
points at maximal distance. -/
theorem eli_choose_ends {F : Finset P} (hcol : Col F) (h3 : 3 ≤ F.card) :
    ∃ A B, A ≠ B ∧ A ∈ F ∧ B ∈ F ∧ ∀ x ∈ F, x ∈ segment ℝ A B := by
  obtain ⟨x0, hx0, y0, hy0, _, _, hxy, _, _⟩ := Finset.two_lt_card.1 (show 2 < F.card by omega)
  have hne : (F ×ˢ F).Nonempty := ⟨(x0, y0), Finset.mem_product.2 ⟨hx0, hy0⟩⟩
  obtain ⟨⟨A, B⟩, hABF, hmax⟩ := (F ×ˢ F).exists_max_image (fun q => dist q.1 q.2) hne
  obtain ⟨hA, hB⟩ := Finset.mem_product.1 hABF
  have hmax' : ∀ x ∈ F, ∀ y ∈ F, dist x y ≤ dist A B := fun x hx y hy =>
    hmax (x, y) (Finset.mem_product.2 ⟨hx, hy⟩)
  have hAB : A ≠ B := by
    intro h
    have h1 := hmax' x0 hx0 y0 hy0
    rw [h, dist_self] at h1
    exact hxy (dist_le_zero.1 h1)
  refine ⟨A, B, hAB, hA, hB, fun x hx => ?_⟩
  have hc : Collinear ℝ ({A, B, x} : Set P) := ru_col3 hAB (hcol A hA B hB x hx)
  rcases hc.wbtw_or_wbtw_or_wbtw with h | h | h
  · have h1 := dist_add_dist_of_mem_segment (mem_segment_iff_wbtw.2 h)
    have h2 := hmax' A hA x hx
    have h0 : 0 ≤ dist B x := dist_nonneg
    have h4 : dist B x = 0 := by linarith
    rw [← dist_eq_zero.1 h4]
    exact right_mem_segment ℝ A B
  · rw [segment_symm]; exact mem_segment_iff_wbtw.2 h
  · have h1 := dist_add_dist_of_mem_segment (mem_segment_iff_wbtw.2 h)
    have h2 := hmax' x hx B hB
    have h0 : 0 ≤ dist x A := dist_nonneg
    have h4 : dist x A = 0 := by linarith
    rw [dist_eq_zero.1 h4]
    exact left_mem_segment ℝ A B

/-! ## The invariant and its preservation -/

/-- The per-robot part of the invariant. -/
abbrev EliRI {n : ℕ} (A B m : P) (g : NState n) (i : Fin n) : Prop :=
  g.lt i = cE ∧ g.pos i ∈ segment ℝ A B ∧ eventStop g i ∈ segment ℝ (g.pos i) m ∧
  ((g.pos i = A ∨ g.pos i = B) → eventStop g i = g.pos i) ∧
  ∀ τ cf r, g.ph i = .looked τ cf r →
    (cf i).1 = g.pos i ∧ r.1 = cE ∧ (r.2 = m ∨ r.2 = g.pos i) ∧
      ((g.pos i = A ∨ g.pos i = B) → r.2 = g.pos i)

/-- The invariant of the inner-to-midpoint phase. -/
abbrev EliInv {n : ℕ} (A B m : P) (g : NState n) : Prop :=
  (∀ i, EliRI A B m g i) ∧ (∃ a, g.pos a = A) ∧ (∃ b, g.pos b = B) ∧
    ∃ c, ¬ (g.pos c = A ∨ g.pos c = B)

/-- Every robot is at an end or at the midpoint. -/
def EliDone {n : ℕ} (A B m : P) (g : NState n) : Prop :=
  ∀ i, g.pos i = A ∨ g.pos i = B ∨ g.pos i = m

/-- A legal idle Look keeps E, stays at an end, and heads for `m` elsewhere. -/
abbrev EliOut {n : ℕ} (A B m : P) (g : NState n) (out : Fin n → Fin 3 × P) (e : Ev n P)
    (i : Fin n) : Prop :=
  e = .look i → g.ph i = .idle →
    (out i).1 = cE ∧ ((g.pos i = A ∨ g.pos i = B) → (out i).2 = g.pos i) ∧
      (¬ (g.pos i = A ∨ g.pos i = B) → (out i).2 = m)

theorem eli_ri_step {n : ℕ} {A B m : P} (hAB : A ≠ B) (hmAB : m ∈ segment ℝ A B)
    (hmA : m ≠ A) (hmB : m ≠ B) {g g' : NState n}
    {tr : Fin n → ℝ} {out : Fin n → Fin 3 × P} {e : Ev n P} {i : Fin n}
    (hR : ElgR g g' tr out e i) (hI : EliRI A B m g i) (ho : EliOut A B m g out e i) :
    EliRI A B m g' i := by
  obtain ⟨hlt, hseg, hstop, hend, hheld⟩ := hI
  rcases hR with ⟨hp, hl, hph⟩ | ⟨he, hidle, hp, hl, cf, hcf, hph⟩ |
    ⟨τ, cf, r, hold, hp, hl, hph⟩ | ⟨y, hold, hp, hl, hph⟩ | ⟨y, hold, hp, hl, hph⟩
  · refine ⟨by rw [hl]; exact hlt, by rw [hp]; exact hseg, ?_, ?_, ?_⟩
    · rw [elg_es_congr hp hph, hp]; exact hstop
    · intro h
      rw [hp] at h
      rw [elg_es_congr hp hph, hp]
      exact hend h
    · intro τ cf r h
      rw [hph] at h
      rw [hp]
      exact hheld τ cf r h
  · obtain ⟨ho1, ho2, ho3⟩ := ho he hidle
    refine ⟨by rw [hl]; exact hlt, by rw [hp]; exact hseg, ?_, ?_, ?_⟩
    · rw [elg_es_looked hph, hcf, hp]
      by_cases h : g.pos i = A ∨ g.pos i = B
      · rw [ho2 h, elg_stop_self]; exact left_mem_segment ℝ _ _
      · rw [ho3 h]; exact stopPoint_mem_segment _ _ _ _
    · intro h
      rw [hp] at h
      rw [elg_es_looked hph, hcf, hp, ho2 h, elg_stop_self]
    · intro τ' cf' r' h
      rw [hph] at h
      simp only [NPhase.looked.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      rw [hp]
      refine ⟨hcf, ho1, ?_, ho2⟩
      by_cases h : g.pos i = A ∨ g.pos i = B
      · exact Or.inr (ho2 h)
      · exact Or.inl (ho3 h)
  · obtain ⟨-, hr1, -, -⟩ := hheld τ cf r hold
    have hst : eventStop g' i = eventStop g i := by
      rw [elg_es_moving hph, elg_es_looked hold]
    refine ⟨by rw [hl]; exact hr1, by rw [hp]; exact hseg, ?_, ?_, ?_⟩
    · rw [hst, hp]; exact hstop
    · intro h
      rw [hp] at h
      rw [hst, hp]
      exact hend h
    · intro τ' cf' r' h
      rw [hph] at h
      cases h
  · have hy : y ∈ segment ℝ (g.pos i) m := by
      have h := hstop
      rwa [elg_es_moving hold] at h
    have hyAB : y ∈ segment ℝ A B :=
      (convex_segment (𝕜 := ℝ) A B).segment_subset hseg hmAB hy
    refine ⟨by rw [hl]; exact hlt,
      (convex_segment (𝕜 := ℝ) A B).segment_subset hseg hyAB hp, ?_, ?_, ?_⟩
    · rw [elg_es_moving hph]
      rw [mem_segment_iff_wbtw] at hy hp ⊢
      exact hy.trans_left_right hp
    · intro h
      rw [elg_es_moving hph]
      by_cases hpe : g.pos i = A ∨ g.pos i = B
      · have hyp : y = g.pos i := by
          have h2 := hend hpe
          rwa [elg_es_moving hold] at h2
        rw [hyp, segment_same] at hp
        rw [hyp, Set.mem_singleton_iff.1 hp]
      · exact absurd h (eli_noend hAB hmAB hmA hmB hseg hpe
          ((convex_segment (𝕜 := ℝ) (g.pos i) m).segment_subset
            (left_mem_segment ℝ _ _) hy hp))
    · intro τ' cf' r' h
      rw [hph] at h
      cases h
  · have hy : y ∈ segment ℝ (g.pos i) m := by
      have h := hstop
      rwa [elg_es_moving hold] at h
    have hyAB : y ∈ segment ℝ A B :=
      (convex_segment (𝕜 := ℝ) A B).segment_subset hseg hmAB hy
    refine ⟨by rw [hl]; exact hlt, by rw [hp]; exact hyAB, ?_, ?_, ?_⟩
    · rw [elg_es_idle hph]; exact left_mem_segment ℝ _ _
    · intro _
      exact elg_es_idle hph
    · intro τ' cf' r' h
      rw [hph] at h
      cases h

/-- A robot at an end stays there. -/
theorem eli_end_stay {n : ℕ} {A B m : P} {g g' : NState n}
    {tr : Fin n → ℝ} {out : Fin n → Fin 3 × P} {e : Ev n P} {i : Fin n}
    (hR : ElgR g g' tr out e i) (hI : EliRI A B m g i) (he : g.pos i = A ∨ g.pos i = B) :
    g'.pos i = g.pos i := by
  have hs := hI.2.2.2.1 he
  rcases hR with ⟨hp, _, _⟩ | ⟨_, _, hp, _⟩ | ⟨_, _, _, _, hp, _⟩ | ⟨y, hold, hp, _⟩ |
    ⟨y, hold, hp, _⟩
  · exact hp
  · exact hp
  · exact hp
  · rw [elg_es_moving hold] at hs
    rw [hs, segment_same] at hp
    exact Set.mem_singleton_iff.1 hp
  · rw [elg_es_moving hold] at hs
    rw [hp, hs]

/-- A robot off the ends never reaches an end. -/
theorem eli_inner_stay {n : ℕ} {A B m : P} (hAB : A ≠ B) (hmAB : m ∈ segment ℝ A B)
    (hmA : m ≠ A) (hmB : m ≠ B) {g g' : NState n}
    {tr : Fin n → ℝ} {out : Fin n → Fin 3 × P} {e : Ev n P} {i : Fin n}
    (hR : ElgR g g' tr out e i) (hI : EliRI A B m g i) (he : ¬ (g.pos i = A ∨ g.pos i = B)) :
    ¬ (g'.pos i = A ∨ g'.pos i = B) := by
  have hseg := hI.2.1
  have hstop := hI.2.2.1
  rcases hR with ⟨hp, _, _⟩ | ⟨_, _, hp, _⟩ | ⟨_, _, _, _, hp, _⟩ | ⟨y, hold, hp, _⟩ |
    ⟨y, hold, hp, _⟩
  · rw [hp]; exact he
  · rw [hp]; exact he
  · rw [hp]; exact he
  · rw [elg_es_moving hold] at hstop
    exact eli_noend hAB hmAB hmA hmB hseg he
      ((convex_segment (𝕜 := ℝ) (g.pos i) m).segment_subset (left_mem_segment ℝ _ _) hstop hp)
  · rw [elg_es_moving hold] at hstop
    rw [hp]
    exact eli_noend hAB hmAB hmA hmB hseg he hstop

theorem eli_inv_step {n : ℕ} {A B m : P} (hAB : A ≠ B) (hmAB : m ∈ segment ℝ A B)
    (hmA : m ≠ A) (hmB : m ≠ B) {g : NState n}
    {tr : Fin n → ℝ} {out : Fin n → Fin 3 × P} {e : Ev n P}
    (hI : EliInv A B m g) (ho : ∀ i, EliOut A B m g out e i) :
    EliInv A B m (eventStep g tr out e) := by
  obtain ⟨hR, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := hI
  refine ⟨fun i => eli_ri_step hAB hmAB hmA hmB (elg_r_step g tr out e i) (hR i) (ho i),
    ⟨a, ?_⟩, ⟨b, ?_⟩,
    ⟨c, eli_inner_stay hAB hmAB hmA hmB (elg_r_step g tr out e c) (hR c) hc⟩⟩
  · rw [eli_end_stay (elg_r_step g tr out e a) (hR a) (Or.inl ha), ha]
  · rw [eli_end_stay (elg_r_step g tr out e b) (hR b) (Or.inr hb), hb]

/-! ## The legal Look outcomes under the invariant -/

theorem eli_ns (S : Sp) (h : colset S = {cE}) :
    ¬ colset S = {cS} ∧ ¬ colset S = {cS, cM} ∧ ¬ colset S = {cS, cE} ∧
      ¬ colset S = {cM} ∧ ¬ colset S = {cM, cE} := by
  have key : ∀ c, c ∈ colset S → c = cE := fun c hc => by
    rw [h] at hc; exact Finset.mem_singleton.1 hc
  refine ⟨fun h' => ?_, fun h' => ?_, fun h' => ?_, fun h' => ?_, fun h' => ?_⟩
  · exact absurd (key cS (by rw [h']; simp)) (by decide)
  · exact absurd (key cS (by rw [h']; simp)) (by decide)
  · exact absurd (key cS (by rw [h']; simp)) (by decide)
  · exact absurd (key cM (by rw [h']; simp)) (by decide)
  · exact absurd (key cM (by rw [h']; simp)) (by decide)

theorem eli_lumi_end (S : Sp) (x : P) (o : Fin 3) (tb : Bool) (h : colset S = {cE})
    (hk : 3 ≤ (pts S).card) (hin : ¬ ∀ y ∈ innerPts S, y = mid S) (hx : x ∈ ends S) :
    lumiN S x o tb = (o, x) := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := eli_ns S h
  have hk1 : ¬ (pts S).card = 1 := by omega
  have hk2 : ¬ (pts S).card = 2 := by omega
  unfold lumiN
  dsimp only
  simp only [n1, n2, n3, n4, n5, ↓reduceIte]
  simp only [h, hk1, hk2, hin, hx, eq_self, ↓reduceIte]

theorem eli_lumi_in (S : Sp) (x : P) (o : Fin 3) (tb : Bool) (h : colset S = {cE})
    (hk : 3 ≤ (pts S).card) (hin : ¬ ∀ y ∈ innerPts S, y = mid S) (hx : x ∉ ends S) :
    lumiN S x o tb = (o, mid S) := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := eli_ns S h
  have hk1 : ¬ (pts S).card = 1 := by omega
  have hk2 : ¬ (pts S).card = 2 := by omega
  unfold lumiN
  dsimp only
  simp only [n1, n2, n3, n4, n5, ↓reduceIte]
  simp only [h, hk1, hk2, hin, hx, eq_self, ↓reduceIte]

/-- Under the invariant the ends of the support are `A` and `B`. -/
theorem eli_ends {n : ℕ} {A B m : P} (hAB : A ≠ B) {g : NState n} (hI : EliInv A B m g) :
    ends (eventSupport g) = {A, B} := by
  obtain ⟨hR, ⟨a, ha⟩, ⟨b, hb⟩, -⟩ := hI
  have hApts : A ∈ pts (eventSupport g) := (elg_mem_pts g A).2 ⟨a, ha⟩
  have hBpts : B ∈ pts (eventSupport g) := (elg_mem_pts g B).2 ⟨b, hb⟩
  have hseg : ∀ z ∈ pts (eventSupport g), z ∈ segment ℝ A B := fun z hz => by
    obtain ⟨k, rfl⟩ := (elg_mem_pts g z).1 hz
    exact (hR k).2.1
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

theorem eli_mid {n : ℕ} {A B m : P} (hAB : A ≠ B) {g : NState n} (hI : EliInv A B m g) :
    mid (eventSupport g) = (2 : ℝ)⁻¹ • (A + B) := by
  unfold mid
  rw [eli_ends hAB hI]
  simp [MobilityMatters.Variants.Gathering.ThreeColourWitness.centre, Finset.card_pair hAB,
    Finset.sum_pair hAB]

theorem eli_out {n : ℕ} {A B m : P} (hAB : A ≠ B) (hm : m = (2 : ℝ)⁻¹ • (A + B))
    {g : NState n} (hI : EliInv A B m g) (hnd : ¬ EliDone A B m g) (i : Fin n) (b : Bool)
    (r : Fin 3 × P) (h : Out4 (eventSupport g) (g.pos i) (g.lt i) b r) :
    r.1 = cE ∧ ((g.pos i = A ∨ g.pos i = B) → r.2 = g.pos i) ∧
      (¬ (g.pos i = A ∨ g.pos i = B) → r.2 = m) := by
  have hends := eli_ends hAB hI
  have hmid : mid (eventSupport g) = m := by rw [eli_mid hAB hI, hm]
  obtain ⟨hR, ⟨a, ha⟩, ⟨b', hb⟩, -⟩ := hI
  have hApts : A ∈ pts (eventSupport g) := (elg_mem_pts g A).2 ⟨a, ha⟩
  have hBpts : B ∈ pts (eventSupport g) := (elg_mem_pts g B).2 ⟨b', hb⟩
  have hcol : Col (pts (eventSupport g)) := by
    apply elg_col_seg (A := A) (B := B)
    intro z hz
    obtain ⟨k, rfl⟩ := (elg_mem_pts g z).1 hz
    exact (hR k).2.1
  have hcs : colset (eventSupport g) = {cE} := by
    ext c
    rw [Finset.mem_singleton, elg_colset]
    constructor
    · rintro ⟨k, rfl⟩; exact (hR k).1
    · rintro rfl; exact ⟨a, (hR a).1⟩
  obtain ⟨j, hj⟩ : ∃ j, ¬ (g.pos j = A ∨ g.pos j = B ∨ g.pos j = m) := by
    by_contra hc
    exact hnd (fun k => by by_contra hk; exact hc ⟨k, hk⟩)
  have hjpts : g.pos j ∈ pts (eventSupport g) := (elg_mem_pts g _).2 ⟨j, rfl⟩
  have hk : 3 ≤ (pts (eventSupport g)).card := by
    have := Finset.two_lt_card.2 ⟨A, hApts, B, hBpts, g.pos j, hjpts, hAB,
      fun h' => hj (Or.inl h'.symm), fun h' => hj (Or.inr (Or.inl h'.symm))⟩
    omega
  have hin : ¬ ∀ y ∈ innerPts (eventSupport g), y = mid (eventSupport g) := by
    intro hall
    apply hj
    right; right
    rw [← hmid]
    apply hall
    simp only [innerPts, Finset.mem_sdiff, hends, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨hjpts, fun h' => hj ?_⟩
    rcases h' with h' | h'
    · exact Or.inl h'
    · exact Or.inr (Or.inl h')
  unfold Out4 at h
  simp only [hcol, ↓reduceIte] at h
  rw [h]
  by_cases hx : g.pos i ∈ ends (eventSupport g)
  · rw [eli_lumi_end _ _ _ _ hcs hk hin hx]
    have hx' : g.pos i = A ∨ g.pos i = B := by
      rw [hends, Finset.mem_insert, Finset.mem_singleton] at hx; exact hx
    exact ⟨(hR i).1, fun _ => rfl, fun h' => absurd hx' h'⟩
  · rw [eli_lumi_in _ _ _ _ hcs hk hin hx, hmid]
    have hx' : ¬ (g.pos i = A ∨ g.pos i = B) := by
      rw [hends, Finset.mem_insert, Finset.mem_singleton] at hx; exact hx
    exact ⟨(hR i).1, fun h' => absurd h' hx', fun _ => rfl⟩

/-! ## Along the run -/

theorem eli_hout {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A B m : P}
    (hAB : A ≠ B) (hm : m = (2 : ℝ)⁻¹ • (A + B))
    (t : ℕ) (hI : EliInv A B m (g t)) (hnd : ¬ EliDone A B m (g t)) (i : Fin n) :
    EliOut A B m (g t) (out t) (ev t) i := by
  intro he hidle
  obtain ⟨b, hb⟩ := hr.legalLook t i he hidle
  exact eli_out hAB hm hI hnd i b _ hb

theorem eli_dist_step {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A B m : P}
    (hAB : A ≠ B) (hm : m = (2 : ℝ)⁻¹ • (A + B))
    (t : ℕ) (hI : EliInv A B m (g t)) (hnd : ¬ EliDone A B m (g t)) (i : Fin n) :
    dist (eventStop (g (t + 1)) i) m ≤ dist (eventStop (g t) i) m ∧
    (ev t = .look i → (g t).ph i = .idle → ¬ ((g t).pos i = A ∨ (g t).pos i = B) →
      eventStop (g (t + 1)) i = m ∨
        dist (eventStop (g (t + 1)) i) m + 1 ≤ dist (eventStop (g t) i) m) := by
  by_cases hl : ev t = .look i ∧ (g t).ph i = .idle
  · obtain ⟨he, hidle⟩ := hl
    have h1 : eventStop (g (t + 1)) i = stopPoint ((g t).pos i) (out t i).2 (tr t i) 1 := by
      rw [hr.step t, he]; exact elg_look_ph _ _ _ i hidle
    have ho := eli_hout hr hAB hm t hI hnd i he hidle
    rw [h1, elg_es_idle hidle]
    by_cases hpe : (g t).pos i = A ∨ (g t).pos i = B
    · rw [ho.2.1 hpe, elg_stop_self]
      exact ⟨le_refl _, fun _ _ h => absurd hpe h⟩
    · rw [ho.2.2 hpe]
      have hseg :=
        dist_add_dist_of_mem_segment (stopPoint_mem_segment ((g t).pos i) m (tr t i) 1)
      have hnn : 0 ≤ dist ((g t).pos i) (stopPoint ((g t).pos i) m (tr t i) 1) := dist_nonneg
      refine ⟨by linarith, fun _ _ _ => ?_⟩
      rcases stopPoint_reaches_or_far ((g t).pos i) m (tr t i) 1 with h2 | h2
      · exact Or.inl h2
      · right; linarith
  · rcases elg_stop_cases (elg_R hr t i) with h | ⟨he, hidle, _⟩
    · exact ⟨le_of_eq (by rw [h]), fun he hidle _ => (hl ⟨he, hidle⟩).elim⟩
    · exact (hl ⟨he, hidle⟩).elim

theorem eli_mono {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A B m : P}
    (hAB : A ≠ B) (hm : m = (2 : ℝ)⁻¹ • (A + B)) (T : ℕ)
    (hInv : ∀ t, T ≤ t → EliInv A B m (g t)) (hnd : ∀ t, T ≤ t → ¬ EliDone A B m (g t))
    (i : Fin n) (t : ℕ) (ht : T ≤ t) :
    ∀ k, dist (eventStop (g (t + k)) i) m ≤ dist (eventStop (g t) i) m := by
  intro k
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    exact le_trans (eli_dist_step hr hAB hm (t + k) (hInv (t + k) (by omega))
      (hnd (t + k) (by omega)) i).1 ih

theorem eli_reach {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A B m : P}
    (hAB : A ≠ B) (hm : m = (2 : ℝ)⁻¹ • (A + B)) (T : ℕ)
    (hInv : ∀ t, T ≤ t → EliInv A B m (g t)) (hnd : ∀ t, T ≤ t → ¬ EliDone A B m (g t))
    (i : Fin n) :
    ∀ N : ℕ, ∀ t, T ≤ t → dist (eventStop (g t) i) m ≤ N →
      ∃ t' ≥ t, eventStop (g t') i = m ∨ ((g t').pos i = A ∨ (g t').pos i = B) := by
  intro N
  induction N with
  | zero =>
    intro t _ hd
    exact ⟨t, le_refl t, Or.inl (dist_le_zero.1 (by exact_mod_cast hd))⟩
  | succ N ih =>
    intro t ht hd
    by_cases h0 : eventStop (g t) i = m
    · exact ⟨t, le_refl t, Or.inl h0⟩
    obtain ⟨t1, ht1, he, hidle⟩ := elg_idle_look hr i t
    have hmono : dist (eventStop (g t1) i) m ≤ dist (eventStop (g t) i) m := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht1
      exact eli_mono hr hAB hm T hInv hnd i t ht k
    by_cases h1 : eventStop (g t1) i = m
    · exact ⟨t1, ht1, Or.inl h1⟩
    by_cases hpe : (g t1).pos i = A ∨ (g t1).pos i = B
    · exact ⟨t1, ht1, Or.inr hpe⟩
    rcases (eli_dist_step hr hAB hm t1 (hInv t1 (by omega)) (hnd t1 (by omega)) i).2
      he hidle hpe with h2 | h2
    · exact ⟨t1 + 1, by omega, Or.inl h2⟩
    · obtain ⟨t', ht', h'⟩ := ih (t1 + 1) (by omega) (by push_cast at hd; linarith)
      exact ⟨t', by omega, h'⟩

theorem eli_pos_keep {n : ℕ} {g g' : NState n} {tr : Fin n → ℝ} {out : Fin n → Fin 3 × P}
    {e : Ev n P} {i : Fin n} {m : P} (hR : ElgR g g' tr out e i) (hp : g.pos i = m)
    (hs : eventStop g i = m) : g'.pos i = m := by
  rcases hR with ⟨hp', _, _⟩ | ⟨_, _, hp', _⟩ | ⟨_, _, _, _, hp', _⟩ |
    ⟨y, hold, hp', _⟩ | ⟨y, hold, hp', _⟩
  · rw [hp', hp]
  · rw [hp', hp]
  · rw [hp', hp]
  · rw [elg_es_moving hold] at hs
    rw [hp, hs, segment_same] at hp'
    exact Set.mem_singleton_iff.1 hp'
  · rw [elg_es_moving hold] at hs
    rw [hp', hs]

/-- Under a never-ending phase every robot ends at an end or at the midpoint. -/
theorem eli_robot_done {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A B m : P}
    (hAB : A ≠ B) (hm : m = (2 : ℝ)⁻¹ • (A + B)) (T : ℕ)
    (hInv : ∀ t, T ≤ t → EliInv A B m (g t)) (hnd : ∀ t, T ≤ t → ¬ EliDone A B m (g t))
    (i : Fin n) :
    ∃ u, ∀ t, u ≤ t → (g t).pos i = A ∨ (g t).pos i = B ∨ (g t).pos i = m := by
  obtain ⟨t0, ht0, h0⟩ :=
    eli_reach hr hAB hm T hInv hnd i ⌈dist (eventStop (g T) i) m⌉₊ T (le_refl T) (Nat.le_ceil _)
  rcases h0 with h0 | h0
  · have hst : ∀ t, t0 ≤ t → eventStop (g t) i = m := fun t ht => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      have h := eli_mono hr hAB hm T hInv hnd i t0 ht0 k
      rw [h0, dist_self] at h
      exact dist_le_zero.1 h
    obtain ⟨t1, ht1, ha, y, hy⟩ := hr.fair i t0
    have hpos : (g (t1 + 1)).pos i = m := by
      have hs := hst t1 ht1
      rw [elg_es_moving hy] at hs
      rw [hr.step t1, ha]
      simp only [eventStep, hy]
      exact (Function.update_self _ _ _).trans hs
    have hkeep : ∀ k, (g (t1 + 1 + k)).pos i = m := by
      intro k
      induction k with
      | zero => exact hpos
      | succ k ih => exact eli_pos_keep (elg_R hr (t1 + 1 + k) i) ih (hst _ (by omega))
    refine ⟨t1 + 1, fun t ht => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact Or.inr (Or.inr (hkeep k))
  · have hkeep : ∀ k, (g (t0 + k)).pos i = (g t0).pos i := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        exact (eli_end_stay (elg_R hr (t0 + k) i) ((hInv (t0 + k) (by omega)).1 i)
          (by rw [ih]; exact h0)).trans ih
    refine ⟨t0, fun t ht => ?_⟩
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [hkeep k]
    rcases h0 with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)

/-! ## Start and end of the phase -/

/-- The settled E line satisfies the invariant. -/
theorem eli_init {n : ℕ} {A B m : P} {g : NState n} (hE : CleanE g)
    (hA : A ∈ eventPoints g) (hB : B ∈ eventPoints g)
    (hseg : ∀ x ∈ eventPoints g, x ∈ segment ℝ A B) (h3 : 3 ≤ (eventPoints g).card) :
    EliInv A B m g := by
  obtain ⟨-, hQ⟩ := hE
  have hpos : ∀ i, g.pos i ∈ eventPoints g := fun i =>
    Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hstat : ∀ i, eventStop g i = g.pos i := fun i => by
    have hst := (hQ i).2.1
    unfold Stationary at hst
    rcases hph : g.ph i with _ | ⟨τ, cf, r⟩ | y
    · exact elg_es_idle hph
    · simp only [hph] at hst
      rw [elg_es_looked hph, hst.1, hst.2, elg_stop_self]
    · simp only [hph] at hst
      rw [elg_es_moving hph, hst]
  refine ⟨fun i => ⟨(hQ i).1, hseg _ (hpos i), ?_, fun _ => hstat i, ?_⟩, ?_, ?_, ?_⟩
  · rw [hstat i]; exact left_mem_segment ℝ _ _
  · intro τ cf r hph
    have hst := (hQ i).2.1
    unfold Stationary at hst
    simp only [hph] at hst
    exact ⟨hst.1, (hQ i).2.2 τ cf r hph, Or.inr hst.2, fun _ => hst.2⟩
  · have hA' : A ∈ Finset.univ.image g.pos := hA
    obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hA'
    exact ⟨a, ha⟩
  · have hB' : B ∈ Finset.univ.image g.pos := hB
    obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hB'
    exact ⟨b, hb⟩
  · by_contra hc
    have hsub : eventPoints g ⊆ {A, B} := by
      intro x hx
      have hx' : x ∈ Finset.univ.image g.pos := hx
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hx'
      rw [Finset.mem_insert, Finset.mem_singleton]
      by_contra hn
      exact hc ⟨c, hn⟩
    have h1 := Finset.card_le_card hsub
    have h2 : ({A, B} : Finset P).card ≤ 2 := Finset.card_le_two
    omega

theorem eli_stat {n : ℕ} {g : NState n} {i : Fin n}
    (hheld : ∀ τ cf r, g.ph i = .looked τ cf r → (cf i).1 = g.pos i ∧ r.2 = g.pos i)
    (hstop : eventStop g i = g.pos i) : Stationary g i := by
  unfold Stationary
  rcases hph : g.ph i with _ | ⟨τ, cf, r⟩ | y
  · trivial
  · exact hheld τ cf r hph
  · rw [elg_es_moving hph] at hstop
    exact hstop

/-- At the first time every robot is at an end or at `m`, the line is settled on `{A, m, B}`. -/
theorem eli_final {n : ℕ} {A B m : P} {g : NState n}
    (hI : EliInv A B m g) (hD : EliDone A B m g) :
    CleanE g ∧ eventPoints g = {A, m, B} := by
  obtain ⟨hR, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := hI
  have hstop : ∀ i, eventStop g i = g.pos i := fun i => by
    rcases hD i with h | h | h
    · exact (hR i).2.2.2.1 (Or.inl h)
    · exact (hR i).2.2.2.1 (Or.inr h)
    · have hs := (hR i).2.2.1
      rw [h, segment_same] at hs
      rw [h]; exact Set.mem_singleton_iff.1 hs
  have hcol : Col (eventPoints g) := by
    apply elg_col_seg (A := A) (B := B)
    intro z hz
    simp only [eventPoints, Finset.mem_image, Finset.mem_univ, true_and] at hz
    obtain ⟨k, rfl⟩ := hz
    exact (hR k).2.1
  have hQ : Quiet g cE := by
    unfold Quiet
    intro i
    refine ⟨(hR i).1, ?_, fun τ cf r h => ((hR i).2.2.2.2 τ cf r h).2.1⟩
    have hheld : ∀ τ cf r, g.ph i = .looked τ cf r → (cf i).1 = g.pos i ∧ r.2 = g.pos i := by
      intro τ cf r h
      obtain ⟨h1, -, h3, h4⟩ := (hR i).2.2.2.2 τ cf r h
      refine ⟨h1, ?_⟩
      rcases hD i with he | he | he
      · exact h4 (Or.inl he)
      · exact h4 (Or.inr he)
      · rcases h3 with h3 | h3
        · rw [h3, he]
        · exact h3
    exact eli_stat hheld (hstop i)
  refine ⟨And.intro hcol hQ, ?_⟩
  ext x
  simp only [eventPoints, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    rcases hD i with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · rintro (h | h | h)
    · exact ⟨a, ha.trans h.symm⟩
    · refine ⟨c, ?_⟩
      rcases hD c with h' | h' | h'
      · exact absurd (Or.inl h') hc
      · exact absurd (Or.inr h') hc
      · exact h'.trans h.symm
    · exact ⟨b, hb.trans h.symm⟩

theorem event_line_inner_mid {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P}
    (hr : NRun g tr out ev) (T : ℕ)
    (hE : CleanE (g T)) (h3 : 3 ≤ (eventPoints (g T)).card) :
    ∃ U ≥ T, CleanE (g U) ∧ ∃ A B : P, A ≠ B ∧
      eventPoints (g U) = {A, (2 : ℝ)⁻¹ • (A + B), B} := by
  have hcolT : Col (eventPoints (g T)) := by
    obtain ⟨h, -⟩ := hE
    exact h
  obtain ⟨A, B, hAB, hApts, hBpts, hseg⟩ := eli_choose_ends hcolT h3
  obtain ⟨m, hm⟩ : ∃ m : P, m = (2 : ℝ)⁻¹ • (A + B) := ⟨_, rfl⟩
  have hmAB : m ∈ segment ℝ A B := by
    rw [hm]
    refine ⟨(2 : ℝ)⁻¹, (2 : ℝ)⁻¹, by norm_num, by norm_num, by norm_num, ?_⟩
    rw [smul_add]
  have hmA : m ≠ A := by rw [hm]; exact (eli_mid_ne hAB).1
  have hmB : m ≠ B := by rw [hm]; exact (eli_mid_ne hAB).2
  have h0 : EliInv A B m (g T) := eli_init hE hApts hBpts hseg h3
  have hstep : ∀ t, EliInv A B m (g t) → ¬ EliDone A B m (g t) →
      EliInv A B m (g (t + 1)) := by
    intro t hI hnd
    rw [hr.step t]
    exact eli_inv_step hAB hmAB hmA hmB hI (eli_hout hr hAB hm t hI hnd)
  have hex : ∃ k, EliDone A B m (g (T + k)) := by
    by_contra hno
    have hnd : ∀ t, T ≤ t → ¬ EliDone A B m (g t) := fun t ht hd => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      exact hno ⟨k, hd⟩
    have hInv' : ∀ k, EliInv A B m (g (T + k)) := by
      intro k
      induction k with
      | zero => exact h0
      | succ k ih => exact hstep (T + k) ih (hnd (T + k) (by omega))
    have hInv : ∀ t, T ≤ t → EliInv A B m (g t) := by
      intro t ht
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      exact hInv' k
    choose u hu using fun i => eli_robot_done hr hAB hm T hInv hnd i
    apply hnd (T + Finset.univ.sup u) (by omega)
    unfold EliDone
    intro i
    exact hu i _ (by have := Finset.le_sup (f := u) (Finset.mem_univ i); omega)
  have hInvU : ∀ k, k ≤ Nat.find hex → EliInv A B m (g (T + k)) := by
    intro k
    induction k with
    | zero => intro _; exact h0
    | succ k ih =>
      intro hk
      exact hstep (T + k) (ih (by omega)) (Nat.find_min hex (by omega))
  have hfin := eli_final (hInvU (Nat.find hex) le_rfl) (Nat.find_spec hex)
  refine ⟨T + Nat.find hex, by omega, hfin.1, A, B, hAB, ?_⟩
  rw [← hm]
  exact hfin.2

end MobilityMatters.Survey.Gathering.NakaiN

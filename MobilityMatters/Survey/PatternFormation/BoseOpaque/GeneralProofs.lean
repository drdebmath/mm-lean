module

public import MobilityMatters.Survey.PatternFormation.BoseOpaque.GeneralContracts
public import Mathlib.Analysis.Normed.Affine.Convex

@[expose] public section

/-!
| Source | Lean declarations | Status |
| --- | --- | --- |
| Bose2021Opaque, Algorithm 2 and Lemma 3 | `generalSightFacts`, `generalRules`, `generalStep`, `generalReach`, `generalLayout_exists`, `generalFinished_boundary` | PROVED |

Independent proof obligations for the leftmost extremes, held events, and the candidate boundary.
-/

namespace MobilityMatters.Survey.PatternFormation.BoseOpaque

open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.OpaqueEventAbs

theorem gs_pext {x y : P} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext k; fin_cases k
  · exact h0
  · exact h1

theorem gs_pt0 (x y : ℝ) : (pt x y) 0 = x := by simp [pt]
theorem gs_pt1 (x y : ℝ) : (pt x y) 1 = y := by simp [pt]

theorem gs_seg {x y z : P} (h : y ∈ segment ℝ x z) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ k, y k = x k + t * (z k - x k) := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := h
  refine ⟨v, hv, by linarith, fun k => ?_⟩
  obtain rfl : u = 1 - v := by linarith
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem gs_oseg {x y z : P} (h : y ∈ openSegment ℝ x z) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧ ∀ k, y k = x k + t * (z k - x k) := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := h
  refine ⟨v, hv, by linarith, fun k => ?_⟩
  obtain rfl : u = 1 - v := by linarith
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The robot nearest to `i` on the closed segment to `j` is visible from `i`. -/
theorem gs_visSeg {n : ℕ} {q : Fin n → P} (hq : Function.Injective q) {i j : Fin n}
    (hij : j ≠ i) :
    ∃ m, m ≠ i ∧ SeesOpaque q i m ∧
      ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ ∀ k, q m k = q i k + t * (q j k - q i k) := by
  classical
  obtain ⟨m, hmS, hmin⟩ := Finset.exists_min_image
    (Finset.univ.filter (fun m => m ≠ i ∧ q m ∈ segment ℝ (q i) (q j)))
    (fun m => dist (q i) (q m)) ⟨j, by simp [hij, right_mem_segment]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmS
  refine ⟨m, hmS.1, fun l hli hlm hl => ?_, ?_⟩
  · have hlseg : q l ∈ segment ℝ (q i) (q j) :=
      (convex_segment (q i) (q j)).segment_subset (left_mem_segment ℝ (q i) (q j)) hmS.2
        (openSegment_subset_segment ℝ _ _ hl)
    have h1 := hmin l (by simp [hli, hlseg])
    have h2 := dist_add_dist_of_mem_segment (openSegment_subset_segment ℝ _ _ hl)
    have h3 : 0 < dist (q l) (q m) := dist_pos.2 (fun h => hlm (hq h))
    linarith
  · obtain ⟨t, h0, h1, hk⟩ := gs_seg hmS.2
    rcases eq_or_lt_of_le h0 with h | ht
    · subst h
      exact absurd (hq (gs_pext (by rw [hk 0]; ring) (by rw [hk 1]; ring))) hmS.1
    · exact ⟨t, ht, h1, hk⟩

/-- A robot weakly left of a strictly-left robot `o` cannot be the only visible strictly-left
robot: the nearest robot towards `o` would be it, hence equal to `o`. -/
theorem gs_noBetween {n : ℕ} {q : Fin n → P} (hq : Function.Injective q) {i j o : Fin n}
    (hjo : j ≠ o) (hoi : o ≠ i) (hlo : q o 1 < q i 1) (hjle : q j 1 ≤ q o 1)
    (hu : ∀ k, k ≠ i → SeesOpaque q i k → q k 1 < q i 1 → k = j) : False := by
  obtain ⟨m, hmi, hmv, t, ht0, ht1, hk⟩ := gs_visSeg hq hoi
  have hm1 : q m 1 < q i 1 := by
    rw [hk 1]; nlinarith [mul_pos ht0 (sub_pos.2 hlo)]
  have hmj := hu m hmi hmv hm1
  rw [hmj] at hk
  have ht : t = 1 := by
    by_contra hne
    have hlt : t < 1 := lt_of_le_of_ne ht1 hne
    have := hk 1
    nlinarith [mul_pos (sub_pos.2 hlt) (sub_pos.2 hlo)]
  rw [ht] at hk
  exact hjo (hq (gs_pext (by rw [hk 0]; ring) (by rw [hk 1]; ring)))

theorem generalSightFacts {n : ℕ} {p : Config n} {a b : Fin n} {r : ℝ}
    {g : GS n (Fin 6)} (hl : GeneralLayout p a b r) (hs : GeneralShape p a b r g)
    (hf : ¬ GeneralFinished a b g) : GeneralSightFacts p a b r g := by
  classical
  have hab := hl.distinct
  have hgap := hl.gap
  have hext := hl.extremes
  have hpb1 : p b 1 = p a 1 := hl.sameColumn
  have hxa : GeneralExtreme a b a := Or.inl rfl
  have hxb : GeneralExtreme a b b := Or.inr rfl
  have hO : ∀ j, j ≠ a → j ≠ b → g.pos j = p j ∧ g.lt j = off := hs.others
  have hO1 : ∀ j, j ≠ a → j ≠ b → p a 1 ≤ g.pos j 1 := fun j h1 h2 => by
    rw [(hO j h1 h2).1]; exact hl.leftmost j
  have hX0 : ∀ x, GeneralExtreme a b x → g.pos x 0 = p x 0 := fun x h => (hs.track x h).1
  have hXD : ∀ x, GeneralExtreme a b x → 2 * p a 1 - r ≤ g.pos x 1 :=
    fun x h => (hs.track x h).2.1
  have hX1 : ∀ x, GeneralExtreme a b x → g.pos x 1 ≤ p a 1 := fun x h => (hs.track x h).2.2
  have hXoff : ∀ x, GeneralExtreme a b x → g.lt x = off → g.pos x = p x := by
    intro x hx ho
    rcases hs.lights x hx with ⟨-, h⟩ | h | ⟨h, -⟩
    · exact h
    · rw [ho] at h; exact absurd h (by decide)
    · rw [ho] at h; exact absurd h (by decide)
  have hXc : ∀ x, GeneralExtreme a b x → g.lt x = candidate →
      g.pos x 1 = 2 * p a 1 - r := by
    intro x hx hc
    rcases hs.lights x hx with ⟨h, -⟩ | h | ⟨-, h⟩
    · rw [hc] at h; exact absurd h (by decide)
    · rw [hc] at h; exact absurd h (by decide)
    · rw [h]; simp [generalDest, gs_pt1]
  have hcX : ∀ j, g.lt j = candidate → GeneralExtreme a b j := by
    intro j hc
    by_contra h
    simp only [GeneralExtreme, not_or] at h
    rw [(hO j h.1 h.2).2] at hc
    exact absurd hc (by decide)
  have hInt : ∀ j, j ≠ a → j ≠ b → g.pos j 1 = p a 1 →
      p a 0 < g.pos j 0 ∧ g.pos j 0 < p b 0 := by
    intro j h1 h2 h
    rw [(hO j h1 h2).1] at h ⊢
    exact hl.interior j h1 h2 h
  have hinj : Function.Injective g.pos := by
    intro i j hij
    have h0 : g.pos i 0 = g.pos j 0 := by rw [hij]
    have h1 : g.pos i 1 = g.pos j 1 := by rw [hij]
    by_cases hi : GeneralExtreme a b i <;> by_cases hj : GeneralExtreme a b j
    · rw [hX0 i hi, hX0 j hj] at h0
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · rfl
      · exact absurd h0 (ne_of_lt hext)
      · exact absurd h0.symm (ne_of_lt hext)
      · rfl
    · simp only [GeneralExtreme, not_or] at hj
      have hc : g.pos j 1 = p a 1 :=
        le_antisymm (by rw [← h1]; exact hX1 i hi) (hO1 j hj.1 hj.2)
      have := hInt j hj.1 hj.2 hc
      rw [hX0 i hi] at h0
      rcases hi with rfl | rfl <;> linarith [this.1, this.2]
    · simp only [GeneralExtreme, not_or] at hi
      have hc : g.pos i 1 = p a 1 :=
        le_antisymm (by rw [h1]; exact hX1 j hj) (hO1 i hi.1 hi.2)
      have := hInt i hi.1 hi.2 hc
      rw [hX0 j hj] at h0
      rcases hj with rfl | rfl <;> linarith [this.1, this.2]
    · simp only [GeneralExtreme, not_or] at hi hj
      apply hl.injective
      rw [← (hO i hi.1 hi.2).1, ← (hO j hj.1 hj.2).1, hij]
  -- an off extreme `a`
  have caseA : g.lt a = off → (GeneralTerminal g a ↔ GeneralReady p a b g a) := by
    intro hoff
    have hpa : g.pos a = p a := hXoff a hxa hoff
    have hpa1 : g.pos a 1 = p a 1 := by rw [hpa]
    have hpa0 : g.pos a 0 = p a 0 := by rw [hpa]
    have hR : GeneralReady p a b g a ↔ (g.pos b 1 = p a 1 ∨ g.lt b = candidate) := by
      simp [GeneralReady, hab]
    rw [hR]
    by_cases hb1 : g.pos b 1 = p a 1
    · refine iff_of_true ?_ (Or.inl hb1)
      unfold GeneralTerminal
      left
      refine ⟨fun m hm => ?_, Or.inr fun m hm hm1 => ?_⟩
      · rw [hpa1]
        by_cases hma : m = a
        · exact absurd hma hm.1
        by_cases hmb : m = b
        · rw [hmb, hb1]
        · exact hO1 m hma hmb
      · rw [hpa0]
        by_cases hma : m = a
        · exact absurd hma hm.1
        by_cases hmb : m = b
        · rw [hmb, hX0 b hxb]; exact hext.le
        · exact (hInt m hma hmb (by rw [hm1, hpa1])).1.le
    · have hblt : g.pos b 1 < p a 1 := lt_of_le_of_ne (hX1 b hxb) hb1
      have hbv : GeneralVisible g a b := by
        refine ⟨Ne.symm hab, fun l hla hlb hl => ?_⟩
        obtain ⟨t, ht0, ht1, hk⟩ := gs_oseg hl
        have h := hO1 l hla hlb
        rw [hk 1, hpa1] at h
        nlinarith [mul_pos ht0 (sub_pos.2 hblt)]
      have honly : ∀ k, GeneralVisible g a k → g.pos k 1 < g.pos a 1 → k = b := by
        intro k hk hk1
        by_contra hkb
        have := hO1 k hk.1 hkb
        rw [hpa1] at hk1
        linarith
      rw [or_iff_right hb1]
      constructor
      · rintro (⟨hA1, -⟩ | ⟨j, hjv, hjl, hjc, -, -⟩)
        · have := hA1 b hbv; rw [hpa1] at this; linarith
        · rw [← honly j hjv hjl]; exact hjc
      · intro hbc
        unfold GeneralTerminal
        right
        refine ⟨b, hbv, by rw [hpa1]; exact hblt, hbc, honly, Or.inl ⟨?_, fun m hm hm1 => ?_⟩⟩
        · rw [hpa0, hX0 b hxb]; exact hext
        · rw [hpa0]
          have hmb : m ≠ b := by
            intro h; rw [h, hpa1] at hm1; linarith
          exact (hInt m hm.1 hmb (by rw [hm1, hpa1])).1.le
  -- an off extreme `b`
  have caseB : g.lt b = off → (GeneralTerminal g b ↔ GeneralReady p a b g b) := by
    intro hoff
    have hpb : g.pos b = p b := hXoff b hxb hoff
    have hpb1' : g.pos b 1 = p a 1 := by rw [hpb, hpb1]
    have hpb0 : g.pos b 0 = p b 0 := by rw [hpb]
    have hR : GeneralReady p a b g b ↔ (g.pos a 1 = p a 1 ∨ g.lt a = candidate) := by
      simp [GeneralReady, Ne.symm hab]
    rw [hR]
    by_cases ha1 : g.pos a 1 = p a 1
    · refine iff_of_true ?_ (Or.inl ha1)
      unfold GeneralTerminal
      left
      refine ⟨fun m hm => ?_, Or.inl fun m hm hm1 => ?_⟩
      · rw [hpb1']
        by_cases hmb : m = b
        · exact absurd hmb hm.1
        by_cases hma : m = a
        · rw [hma, ha1]
        · exact hO1 m hma hmb
      · rw [hpb0]
        by_cases hmb : m = b
        · exact absurd hmb hm.1
        by_cases hma : m = a
        · rw [hma, hX0 a hxa]; exact hext.le
        · exact (hInt m hma hmb (by rw [hm1, hpb1'])).2.le
    · have halt : g.pos a 1 < p a 1 := lt_of_le_of_ne (hX1 a hxa) ha1
      have hav : GeneralVisible g b a := by
        refine ⟨hab, fun l hlb hla hl => ?_⟩
        obtain ⟨t, ht0, ht1, hk⟩ := gs_oseg hl
        have h := hO1 l hla hlb
        rw [hk 1, hpb1'] at h
        nlinarith [mul_pos ht0 (sub_pos.2 halt)]
      have honly : ∀ k, GeneralVisible g b k → g.pos k 1 < g.pos b 1 → k = a := by
        intro k hk hk1
        by_contra hka
        have := hO1 k hka hk.1
        rw [hpb1'] at hk1
        linarith
      rw [or_iff_right ha1]
      constructor
      · rintro (⟨hA1, -⟩ | ⟨j, hjv, hjl, hjc, -, -⟩)
        · have := hA1 a hav; rw [hpb1'] at this; linarith
        · rw [← honly j hjv hjl]; exact hjc
      · intro hac
        unfold GeneralTerminal
        right
        refine ⟨a, hav, by rw [hpb1']; exact halt, hac, honly, Or.inr ⟨?_, fun m hm hm1 => ?_⟩⟩
        · rw [hpb0, hX0 a hxa]; exact hext
        · rw [hpb0]
          have hma : m ≠ a := by
            intro h; rw [h, hpb1'] at hm1; linarith
          exact (hInt m hma hm.1 (by rw [hm1, hpb1'])).2.le
  -- an off robot that is not an extreme is never terminal
  have caseO : ∀ i, i ≠ a → i ≠ b → ¬ GeneralTerminal g i := by
    intro i hia hib
    have hi1 : p a 1 ≤ g.pos i 1 := hO1 i hia hib
    rintro (⟨hA1, hA2⟩ | ⟨j, hjv, hjl, hjc, hju, hside⟩)
    · have hleft : ∀ x, x ≠ i → g.pos x 1 < g.pos i 1 → False := by
        intro x hxi hx
        obtain ⟨m, hmi, hmv, t, ht0, ht1, hk⟩ := gs_visSeg hinj hxi
        have := hA1 m ⟨hmi, hmv⟩
        rw [hk 1] at this
        nlinarith [mul_pos ht0 (sub_pos.2 hx)]
      have ha1 : g.pos i 1 ≤ g.pos a 1 := not_lt.1 (fun h => hleft a (fun h' => hia h'.symm) h)
      have hb1 : g.pos i 1 ≤ g.pos b 1 := not_lt.1 (fun h => hleft b (fun h' => hib h'.symm) h)
      have hic : g.pos i 1 = p a 1 := le_antisymm (le_trans ha1 (hX1 a hxa)) hi1
      have hint := hInt i hia hib hic
      have hpa1 : g.pos a 1 = g.pos i 1 := le_antisymm (by linarith [hX1 a hxa]) ha1
      have hpb1' : g.pos b 1 = g.pos i 1 := le_antisymm (by linarith [hX1 b hxb]) hb1
      rcases hA2 with habv | hbel
      · obtain ⟨m, hmi, hmv, t, ht0, ht1, hk⟩ := gs_visSeg hinj (fun h : b = i => hib h.symm)
        have h0 := habv m ⟨hmi, hmv⟩ (by rw [hk 1, hpb1']; ring)
        rw [hk 0, hX0 b hxb] at h0
        nlinarith [mul_pos ht0 (sub_pos.2 hint.2)]
      · obtain ⟨m, hmi, hmv, t, ht0, ht1, hk⟩ := gs_visSeg hinj (fun h : a = i => hia h.symm)
        have h0 := hbel m ⟨hmi, hmv⟩ (by rw [hk 1, hpa1]; ring)
        rw [hk 0, hX0 a hxa] at h0
        nlinarith [mul_pos ht0 (sub_pos.2 hint.1)]
    · have hjx := hcX j hjc
      have hj1 : g.pos j 1 = 2 * p a 1 - r := hXc j hjx hjc
      have hu' : ∀ k, k ≠ i → SeesOpaque g.pos i k → g.pos k 1 < g.pos i 1 → k = j :=
        fun k hki hkv hk1 => hju k ⟨hki, hkv⟩ hk1
      rcases hjx with hja | hjb
      · rw [hja] at hj1 hu' hside
        by_cases hlo : g.pos b 1 < g.pos i 1
        · exact gs_noBetween hinj hab (fun h => hib h.symm) hlo
            (by rw [hj1]; exact hXD b hxb) hu'
        · have hic : g.pos i 1 = p a 1 := le_antisymm (by linarith [hX1 b hxb]) hi1
          have hb1 : g.pos b 1 = p a 1 := le_antisymm (hX1 b hxb) (by linarith)
          have hint := hInt i hia hib hic
          rcases hside with ⟨h0, -⟩ | ⟨-, habv⟩
          · rw [hX0 _ hxa] at h0; linarith [hint.1]
          · obtain ⟨m, hmi, hmv, t, ht0, ht1, hk⟩ :=
              gs_visSeg hinj (fun h : b = i => hib h.symm)
            have h0 := habv m ⟨hmi, hmv⟩ (by rw [hk 1, hb1, hic]; ring)
            rw [hk 0, hX0 _ hxb] at h0
            nlinarith [mul_pos ht0 (sub_pos.2 hint.2)]
      · rw [hjb] at hj1 hu' hside
        by_cases hlo : g.pos a 1 < g.pos i 1
        · exact gs_noBetween hinj (Ne.symm hab) (fun h => hia h.symm) hlo
            (by rw [hj1]; exact hXD a hxa) hu'
        · have hic : g.pos i 1 = p a 1 := le_antisymm (by linarith [hX1 a hxa]) hi1
          have ha1 : g.pos a 1 = p a 1 := le_antisymm (hX1 a hxa) (by linarith)
          have hint := hInt i hia hib hic
          rcases hside with ⟨-, hbel⟩ | ⟨h0, -⟩
          · obtain ⟨m, hmi, hmv, t, ht0, ht1, hk⟩ :=
              gs_visSeg hinj (fun h : a = i => hia h.symm)
            have h0 := hbel m ⟨hmi, hmv⟩ (by rw [hk 1, ha1, hic]; ring)
            rw [hk 0, hX0 _ hxa] at h0
            nlinarith [mul_pos ht0 (sub_pos.2 hint.1)]
          · rw [hX0 _ hxb] at h0; linarith [hint.2]
  refine ⟨hinj, ?_, ?_, ?_⟩
  · intro i hoff
    have hlow : ∃ j, j ≠ i ∧ g.pos j 1 ≤ g.pos i 1 := by
      by_cases hia : i = a
      · refine ⟨b, fun h => hab (by rw [← hia, h]), ?_⟩
        rw [hia] at hoff ⊢
        rw [hXoff a hxa hoff]; exact hX1 b hxb
      by_cases hib : i = b
      · refine ⟨a, fun h => hab (h.trans hib), ?_⟩
        rw [hib] at hoff ⊢
        rw [hXoff b hxb hoff, hpb1]; exact hX1 a hxa
      exact ⟨a, fun h => hia h.symm, le_trans (hX1 a hxa) (hO1 i hia hib)⟩
    obtain ⟨j, hji, hj⟩ := hlow
    obtain ⟨m, hmi, hmv, t, ht0, ht1, hk⟩ := gs_visSeg hinj hji
    refine ⟨m, ⟨hmi, hmv⟩, ?_⟩
    rw [hk 1]
    nlinarith [mul_nonneg ht0.le (sub_nonneg.2 hj)]
  · intro i hoff
    by_cases hia : i = a
    · rw [hia] at hoff ⊢; exact caseA hoff
    by_cases hib : i = b
    · rw [hib] at hoff ⊢; exact caseB hoff
    refine iff_of_false (caseO i hia hib) ?_
    simp [GeneralReady, hia, hib]
  · intro i hoff hix
    have hpi : g.pos i = p i := hXoff i hix hoff
    have hi1 : g.pos i 1 = p a 1 := by
      rw [hpi]
      rcases hix with h | h
      · rw [h]
      · rw [h, hpb1]
    refine ⟨?_, fun j hj hj1 => ?_⟩
    · obtain ⟨k, hk⟩ := hl.nextExists
      have hka : k ≠ a := by intro h; rw [h] at hk; linarith
      have hkb : k ≠ b := by intro h; rw [h, hpb1] at hk; linarith
      have hqk : g.pos k 1 = r := by rw [(hO k hka hkb).1, hk]
      have hki : k ≠ i := by intro h; rw [h, hi1] at hqk; linarith
      obtain ⟨m, hmi, hmv, t, ht0, ht1, htk⟩ := gs_visSeg hinj hki
      have hm1 : p a 1 < g.pos m 1 := by
        rw [htk 1, hi1, hqk]; nlinarith [mul_pos ht0 (sub_pos.2 hgap)]
      have hm2 : g.pos m 1 ≤ r := by
        rw [htk 1, hi1, hqk]; nlinarith [mul_nonneg (sub_nonneg.2 ht1) (sub_pos.2 hgap).le]
      have hma : m ≠ a := by intro h; rw [h] at hm1; linarith [hX1 a hxa]
      have hmb : m ≠ b := by intro h; rw [h] at hm1; linarith [hX1 b hxb]
      refine ⟨m, ⟨hmi, hmv⟩, le_antisymm hm2 ?_⟩
      rw [(hO m hma hmb).1] at hm1 ⊢
      exact hl.nextMin m hm1
    · have hja : j ≠ a := by intro h; rw [h, hi1] at hj1; linarith [hX1 a hxa]
      have hjb : j ≠ b := by intro h; rw [h, hi1] at hj1; linarith [hX1 b hxb]
      rw [hi1, (hO j hja hjb).1] at hj1
      rw [(hO j hja hjb).1]
      exact hl.nextMin j hj1

/-! ### Frames keeping the agreed axis -/

theorem generalRules_R10 {Fr : Frame} (h1 : Fr.R 0 1 = 0) (h2 : Fr.R 1 1 = 1) :
    Fr.R 1 0 = 0 := by
  have := congrFun (congrFun Fr.orthogonal 0) 1
  simpa [Matrix.mul_apply, Fin.sum_univ_two, h1, h2] using this

theorem generalRules_sign {Fr : Frame} (h1 : Fr.R 0 1 = 0) (h2 : Fr.R 1 1 = 1) :
    Fr.R 0 0 = 1 ∨ Fr.R 0 0 = -1 := by
  have := congrFun (congrFun Fr.orthogonal 0) 0
  have h : Fr.R 0 0 * Fr.R 0 0 = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, generalRules_R10 h1 h2] using this
  exact mul_self_eq_one_iff.1 h

theorem generalRules_loc0 {Fr : Frame} (h1 : Fr.R 0 1 = 0) (x : P) :
    (Fr.toLocal x) 0 = Fr.scale * (Fr.R 0 0 * (x 0 - Fr.origin 0)) := by
  simp [Frame.toLocal, h1]

theorem generalRules_loc1 {Fr : Frame} (h1 : Fr.R 0 1 = 0) (h2 : Fr.R 1 1 = 1) (x : P) :
    (Fr.toLocal x) 1 = Fr.scale * (x 1 - Fr.origin 1) := by
  simp [Frame.toLocal, h2, generalRules_R10 h1 h2]

theorem generalRules_glob0 {Fr : Frame} (h1 : Fr.R 0 1 = 0) (h2 : Fr.R 1 1 = 1) (u : P) :
    (Fr.toGlobal u) 0 = Fr.origin 0 + Fr.scale⁻¹ * (Fr.R 0 0 * u 0) := by
  simp [Frame.toGlobal, generalRules_R10 h1 h2]

theorem generalRules_glob1 {Fr : Frame} (h1 : Fr.R 0 1 = 0) (h2 : Fr.R 1 1 = 1) (u : P) :
    (Fr.toGlobal u) 1 = Fr.origin 1 + Fr.scale⁻¹ * u 1 := by
  simp [Frame.toGlobal, h1, h2]

theorem generalRules_toLocal_inj (Fr : Frame) {x y : P} (h : Fr.toLocal x = Fr.toLocal y) :
    x = y := by
  rw [← Fr.toGlobal_toLocal x, h, Fr.toGlobal_toLocal]

theorem generalRules_lt1 {Fr : Frame} (h1 : Fr.R 0 1 = 0) (h2 : Fr.R 1 1 = 1) (x y : P) :
    (Fr.toLocal x) 1 < (Fr.toLocal y) 1 ↔ x 1 < y 1 := by
  rw [generalRules_loc1 h1 h2, generalRules_loc1 h1 h2]
  constructor
  · intro h
    have := lt_of_mul_lt_mul_left h Fr.scale_pos.le
    linarith
  · intro h
    exact mul_lt_mul_of_pos_left (by linarith) Fr.scale_pos

theorem generalRules_target {Fr : Frame} (h1 : Fr.R 0 1 = 0) (h2 : Fr.R 1 1 = 1) (x : P)
    (d : ℝ) :
    Fr.toGlobal !₂[(Fr.toLocal x) 0, (Fr.toLocal x) 1 - Fr.scale * d] = pt (x 0) (x 1 - d) := by
  have hs := Fr.scale_pos.ne'
  ext k
  fin_cases k
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [generalRules_glob0 h1 h2]
    rw [generalRules_loc0 h1]
    simp [pt]
    rcases generalRules_sign h1 h2 with hσ | hσ <;> rw [hσ] <;> field_simp <;> ring
  · simp only [Fin.mk_one, Fin.isValue]
    rw [generalRules_glob1 h1 h2]
    rw [generalRules_loc1 h1 h2]
    simp [pt]
    field_simp
    ring

/-! ### The terminal guard on robot indices, in any monotone coordinates -/

def generalRules_T {n : ℕ} (vis : Fin n → Prop) (lt : Fin n → Fin 6) (u0 u1 : Fin n → ℝ)
    (i : Fin n) : Prop :=
  ((∀ j, vis j → u1 i ≤ u1 j) ∧
    ((∀ j, vis j → u1 j = u1 i → u0 j ≤ u0 i) ∨ (∀ j, vis j → u1 j = u1 i → u0 i ≤ u0 j))) ∨
  ∃ j, vis j ∧ u1 j < u1 i ∧ lt j = candidate ∧
    (∀ k, vis k → u1 k < u1 i → k = j) ∧
    ((u0 i < u0 j ∧ (∀ k, vis k → u1 k = u1 i → u0 i ≤ u0 k)) ∨
      (u0 j < u0 i ∧ (∀ k, vis k → u1 k = u1 i → u0 k ≤ u0 i)))

theorem generalRules_T_iff {n : ℕ} (g : GS n (Fin 6)) (i : Fin n) :
    GeneralTerminal g i ↔
      generalRules_T (GeneralVisible g i) g.lt (fun j => g.pos j 0) (fun j => g.pos j 1) i :=
  Iff.rfl

theorem generalRules_T_mono {n : ℕ} {vis : Fin n → Prop} {lt : Fin n → Fin 6}
    {u0 u1 : Fin n → ℝ} {i : Fin n} {f h : ℝ → ℝ} (hf : StrictMono f) (hh : StrictMono h) :
    generalRules_T vis lt (fun j => f (u0 j)) (fun j => h (u1 j)) i ↔
      generalRules_T vis lt u0 u1 i := by
  simp only [generalRules_T, hf.le_iff_le, hf.lt_iff_lt, hh.le_iff_le, hh.lt_iff_lt,
    hh.injective.eq_iff]

theorem generalRules_T_anti {n : ℕ} {vis : Fin n → Prop} {lt : Fin n → Fin 6}
    {u0 u1 : Fin n → ℝ} {i : Fin n} {f h : ℝ → ℝ} (hf : StrictAnti f) (hh : StrictMono h) :
    generalRules_T vis lt (fun j => f (u0 j)) (fun j => h (u1 j)) i ↔
      generalRules_T vis lt u0 u1 i := by
  simp only [generalRules_T, hf.le_iff_ge, hf.lt_iff_gt, hh.le_iff_le, hh.lt_iff_lt,
    hh.injective.eq_iff]
  constructor
  · rintro (⟨hA, hB | hB⟩ | ⟨j, hj, h1, h2, h3, ⟨h4, h5⟩ | ⟨h4, h5⟩⟩)
    · exact Or.inl ⟨hA, Or.inr hB⟩
    · exact Or.inl ⟨hA, Or.inl hB⟩
    · exact Or.inr ⟨j, hj, h1, h2, h3, Or.inr ⟨h4, h5⟩⟩
    · exact Or.inr ⟨j, hj, h1, h2, h3, Or.inl ⟨h4, h5⟩⟩
  · rintro (⟨hA, hB | hB⟩ | ⟨j, hj, h1, h2, h3, ⟨h4, h5⟩ | ⟨h4, h5⟩⟩)
    · exact Or.inl ⟨hA, Or.inr hB⟩
    · exact Or.inl ⟨hA, Or.inl hB⟩
    · exact Or.inr ⟨j, hj, h1, h2, h3, Or.inr ⟨h4, h5⟩⟩
    · exact Or.inr ⟨j, hj, h1, h2, h3, Or.inl ⟨h4, h5⟩⟩

theorem generalRules_T_local {n : ℕ} {Fr : Frame} (h1 : Fr.R 0 1 = 0) (h2 : Fr.R 1 1 = 1)
    (vis : Fin n → Prop) (lt : Fin n → Fin 6) (c : Fin n → P) (i : Fin n) :
    generalRules_T vis lt (fun j => (Fr.toLocal (c j)) 0) (fun j => (Fr.toLocal (c j)) 1) i ↔
      generalRules_T vis lt (fun j => c j 0) (fun j => c j 1) i := by
  have e1 : (fun j => (Fr.toLocal (c j)) 1) =
      fun j => (fun t => Fr.scale * (t - Fr.origin 1)) (c j 1) :=
    funext fun j => generalRules_loc1 h1 h2 (c j)
  have e0 : (fun j => (Fr.toLocal (c j)) 0) =
      fun j => (fun t => Fr.scale * (Fr.R 0 0 * (t - Fr.origin 0))) (c j 0) :=
    funext fun j => generalRules_loc0 h1 (c j)
  have hh : StrictMono (fun t : ℝ => Fr.scale * (t - Fr.origin 1)) :=
    fun x y hxy => mul_lt_mul_of_pos_left (by linarith) Fr.scale_pos
  rw [e0, e1]
  rcases generalRules_sign h1 h2 with hσ | hσ
  · refine generalRules_T_mono (u0 := fun j => c j 0) (u1 := fun j => c j 1)
      (f := fun t => Fr.scale * (Fr.R 0 0 * (t - Fr.origin 0))) ?_ hh
    intro x y hxy
    simp only [hσ]
    exact mul_lt_mul_of_pos_left (by linarith) Fr.scale_pos
  · refine generalRules_T_anti (u0 := fun j => c j 0) (u1 := fun j => c j 1)
      (f := fun t => Fr.scale * (Fr.R 0 0 * (t - Fr.origin 0))) ?_ hh
    intro x y hxy
    simp only [hσ]
    exact mul_lt_mul_of_pos_left (by linarith) Fr.scale_pos

/-! ### The view -/

noncomputable def generalRules_r0 {m : ℕ} (v : OView m) : OView 0 :=
  ⟨v.own, v.seen, v.ownLight, v.othersLights⟩

theorem generalRules_runRule {n : ℕ} (phaseTwo form : PatternRule) (F : Multiset P)
    (v : OView n) : runRule phaseTwo form F v = dispatch phaseTwo form F (generalRules_r0 v) :=
  rfl

structure generalRules_W {n : ℕ} (w : OView 0) (Fr : Frame) (g : GS n (Fin 6)) (i : Fin n) :
    Prop where
  inj : Function.Injective g.pos
  own : w.own = Fr.toLocal (g.pos i)
  ownLight : w.ownLight = some (g.lt i)
  ol : ∀ q, q ∈ (show Finset (P × Fin 6) from w.othersLights) ↔
    ∃ j, (j = i ∨ GeneralVisible g i j) ∧ q = (Fr.toLocal (g.pos j), g.lt j)
  op : ∀ q, q ∈ otherPositions w ↔ ∃ j, GeneralVisible g i j ∧ q = Fr.toLocal (g.pos j)

theorem generalRules_vis {n : ℕ} {g : GS n (Fin 6)} {i j : Fin n} :
    j ∈ inSight .unlimited (opaqueSight n) (cur g) i ↔ GeneralVisible g i j :=
  mem_inSight_unlimited _ _ _

theorem generalRules_view {n : ℕ} (g : GS n (Fin 6)) (Fr : Frame) (i : Fin n)
    (hinj : Function.Injective g.pos) :
    generalRules_W (generalRules_r0 (oview .unlimited (opaqueSight n) Fr (cur g) i)) Fr g i where
  inj := hinj
  own := rfl
  ownLight := rfl
  ol := by
    intro q
    show q ∈ (oview .unlimited (opaqueSight n) Fr (cur g) i).othersLights ↔ _
    rw [mem_othersLights]
    constructor
    · rintro (h | ⟨j, hj, h⟩)
      · exact ⟨i, Or.inl rfl, h⟩
      · exact ⟨j, Or.inr (generalRules_vis.1 hj), h⟩
    · rintro ⟨j, rfl | hj, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨j, generalRules_vis.2 hj, h⟩
  op := by
    intro q
    show q ∈ (show Finset P from (oview .unlimited (opaqueSight n) Fr (cur g) i).seen).erase
      (Fr.toLocal (g.pos i)) ↔ _
    rw [Finset.mem_erase, mem_seen]
    constructor
    · rintro ⟨hne, h | ⟨j, hj, h⟩⟩
      · exact absurd h hne
      · exact ⟨j, generalRules_vis.1 hj, h⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨fun h => hj.1 (hinj (generalRules_toLocal_inj Fr h)),
        Or.inr ⟨j, generalRules_vis.2 hj, rfl⟩⟩

/-! ### The terminal guard in the view -/

theorem generalRules_LT {n : ℕ} {w : OView 0} {Fr : Frame} {g : GS n (Fin 6)} {i : Fin n}
    (hw : generalRules_W w Fr g i) (h1 : Fr.R 0 1 = 0) (h2 : Fr.R 1 1 = 1)
    (hns : ∃ j, GeneralVisible g i j ∧ g.pos j 1 ≤ g.pos i 1) :
    leftmostTerminal w ↔ generalRules_T (GeneralVisible g i) g.lt
      (fun j => (Fr.toLocal (g.pos j)) 0) (fun j => (Fr.toLocal (g.pos j)) 1) i := by
  have hleft : ∀ q, q ∈ (show Finset (P × Fin 6) from w.othersLights).filter
      (fun p => p.1 1 < w.own 1) ↔
      ∃ j, GeneralVisible g i j ∧ (Fr.toLocal (g.pos j)) 1 < (Fr.toLocal (g.pos i)) 1 ∧
        q = (Fr.toLocal (g.pos j), g.lt j) := by
    intro q
    rw [Finset.mem_filter, hw.ol, hw.own]
    constructor
    · rintro ⟨⟨j, rfl | hj, rfl⟩, hlt⟩
      · exact absurd hlt (lt_irrefl _)
      · exact ⟨j, hj, hlt, rfl⟩
    · rintro ⟨j, hj, hlt, rfl⟩
      exact ⟨⟨j, Or.inr hj, rfl⟩, hlt⟩
  have hcol : ∀ q, q ∈ (otherPositions w).filter (fun p => p 1 = w.own 1) ↔
      ∃ j, GeneralVisible g i j ∧ (Fr.toLocal (g.pos j)) 1 = (Fr.toLocal (g.pos i)) 1 ∧
        q = Fr.toLocal (g.pos j) := by
    intro q
    rw [Finset.mem_filter, hw.op, hw.own]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, he⟩
      exact ⟨j, hj, he, rfl⟩
    · rintro ⟨j, hj, he, rfl⟩
      exact ⟨⟨j, hj, rfl⟩, he⟩
  have hEA : (∀ q ∈ (otherPositions w).filter (fun p => p 1 = w.own 1), q 0 ≤ w.own 0) ↔
      ∀ j, GeneralVisible g i j → (Fr.toLocal (g.pos j)) 1 = (Fr.toLocal (g.pos i)) 1 →
        (Fr.toLocal (g.pos j)) 0 ≤ (Fr.toLocal (g.pos i)) 0 := by
    constructor
    · intro h j hj he
      have := h _ ((hcol _).2 ⟨j, hj, he, rfl⟩)
      rwa [hw.own] at this
    · intro h q hq
      obtain ⟨j, hj, he, rfl⟩ := (hcol q).1 hq
      rw [hw.own]
      exact h j hj he
  have hEB : (∀ q ∈ (otherPositions w).filter (fun p => p 1 = w.own 1), w.own 0 ≤ q 0) ↔
      ∀ j, GeneralVisible g i j → (Fr.toLocal (g.pos j)) 1 = (Fr.toLocal (g.pos i)) 1 →
        (Fr.toLocal (g.pos i)) 0 ≤ (Fr.toLocal (g.pos j)) 0 := by
    constructor
    · intro h j hj he
      have := h _ ((hcol _).2 ⟨j, hj, he, rfl⟩)
      rwa [hw.own] at this
    · intro h q hq
      obtain ⟨j, hj, he, rfl⟩ := (hcol q).1 hq
      rw [hw.own]
      exact h j hj he
  have hreset : ¬ ((∀ p ∈ otherPositions w, w.own 1 < p 1) ∧ hasColour w candidate) := by
    rintro ⟨h, -⟩
    obtain ⟨j, hj, hle⟩ := hns
    have := h _ ((hw.op _).2 ⟨j, hj, rfl⟩)
    rw [hw.own, generalRules_lt1 h1 h2] at this
    linarith
  have hempty : (show Finset (P × Fin 6) from w.othersLights).filter
      (fun p => p.1 1 < w.own 1) = ∅ ↔
      ∀ j, GeneralVisible g i j → (Fr.toLocal (g.pos i)) 1 ≤ (Fr.toLocal (g.pos j)) 1 := by
    rw [Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro h j hj
      by_contra hc
      exact h _ ((hleft _).2 ⟨j, hj, lt_of_not_ge hc, rfl⟩)
    · intro h q hq
      obtain ⟨j, hj, hlt, rfl⟩ := (hleft q).1 hq
      exact absurd (h j hj) (not_le.2 hlt)
  unfold leftmostTerminal generalRules_T
  constructor
  · rintro (⟨hl, hab, -⟩ | ⟨q, hq, hql, hqc, hside⟩)
    · exact Or.inl ⟨hempty.1 hl, hab.imp hEA.1 hEB.1⟩
    · right
      obtain ⟨j, hj, hlt, rfl⟩ := (hleft q).1 hq
      refine ⟨j, hj, hlt, hqc, ?_, ?_⟩
      · intro k hk hklt
        have hmem := (hleft _).2 ⟨k, hk, hklt, rfl⟩
        rw [hql, Finset.mem_singleton] at hmem
        exact hw.inj (generalRules_toLocal_inj Fr (congrArg Prod.fst hmem))
      · rcases hside with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [hw.own] at ha
          exact Or.inl ⟨ha, hEB.1 hb⟩
        · rw [hw.own] at ha
          exact Or.inr ⟨ha, hEA.1 hb⟩
  · rintro (⟨hl, hab⟩ | ⟨j, hj, hlt, hjc, huniq, hside⟩)
    · exact Or.inl ⟨hempty.2 hl, hab.imp hEA.2 hEB.2, hreset⟩
    · right
      refine ⟨(Fr.toLocal (g.pos j), g.lt j), (hleft _).2 ⟨j, hj, hlt, rfl⟩, ?_, hjc, ?_⟩
      · ext q
        rw [Finset.mem_singleton]
        constructor
        · intro hq
          obtain ⟨k, hk, hklt, rfl⟩ := (hleft q).1 hq
          rw [huniq k hk hklt]
        · rintro rfl
          exact (hleft _).2 ⟨j, hj, hlt, rfl⟩
      · rcases hside with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · refine Or.inl ⟨?_, hEB.2 hb⟩
          rw [hw.own]
          exact ha
        · refine Or.inr ⟨?_, hEA.2 hb⟩
          rw [hw.own]
          exact ha

/-! ### The gap to the nearest column on the right -/

theorem generalRules_gap {n : ℕ} {w : OView 0} {Fr : Frame} {g : GS n (Fin 6)} {i : Fin n}
    (hw : generalRules_W w Fr g i) (h1 : Fr.R 0 1 = 0) (h2 : Fr.R 1 1 = 1) {r : ℝ}
    (hlt : g.pos i 1 < r) (hex : ∃ j, GeneralVisible g i j ∧ g.pos j 1 = r)
    (hmin : ∀ j, GeneralVisible g i j → g.pos i 1 < g.pos j 1 → r ≤ g.pos j 1) :
    rightGap w = Fr.scale * (r - g.pos i 1) := by
  obtain ⟨j0, hj0, hr⟩ := hex
  have hs := Fr.scale_pos
  have hright : ∀ q, q ∈ (otherPositions w).filter (fun p => w.own 1 < p 1) →
      Fr.scale * (r - Fr.origin 1) ≤ q 1 := by
    intro q hq
    rw [Finset.mem_filter] at hq
    obtain ⟨hqo, hqr⟩ := hq
    obtain ⟨k, hk, rfl⟩ := (hw.op q).1 hqo
    rw [hw.own, generalRules_lt1 h1 h2] at hqr
    rw [generalRules_loc1 h1 h2]
    exact mul_le_mul_of_nonneg_left (by linarith [hmin k hk hqr]) hs.le
  have hj0mem : Fr.toLocal (g.pos j0) ∈ nearestRight w := by
    simp only [nearestRight, Finset.mem_filter]
    refine ⟨⟨(hw.op _).2 ⟨j0, hj0, rfl⟩, ?_⟩, ?_⟩
    · rw [hw.own, generalRules_lt1 h1 h2, hr]
      exact hlt
    · intro q hq
      rw [generalRules_loc1 h1 h2, hr]
      exact hright q (Finset.mem_filter.2 hq)
  have hcolumn : ∀ q ∈ nearestRight w, q 1 = Fr.scale * (r - Fr.origin 1) := by
    intro q hq
    simp only [nearestRight, Finset.mem_filter] at hq
    obtain ⟨hqr, hqmin⟩ := hq
    have := hqmin _ (Finset.mem_filter.1 (Finset.mem_filter.1 hj0mem).1)
    rw [generalRules_loc1 h1 h2 (g.pos j0), hr] at this
    exact le_antisymm this (hright q (Finset.mem_filter.2 hqr))
  have hne : (nearestRight w).Nonempty := ⟨_, hj0mem⟩
  have hinf : (nearestRight w).inf' hne (fun p => p 1) = Fr.scale * (r - Fr.origin 1) :=
    le_antisymm ((Finset.inf'_le _ hj0mem).trans_eq (hcolumn _ hj0mem))
      (Finset.le_inf' _ _ fun q hq => (hcolumn q hq).ge)
  unfold rightGap
  simp only [hne, dite_true, hinf, hw.own, generalRules_loc1 h1 h2]
  ring

/-! ### The shape -/

theorem generalRules_lights {n : ℕ} {p : Config n} {a b : Fin n} {r : ℝ} {g : GS n (Fin 6)}
    (hs : GeneralShape p a b r g) (j : Fin n) :
    g.lt j = off ∨ g.lt j = terminal ∨ g.lt j = candidate := by
  by_cases hj : GeneralExtreme a b j
  · rcases hs.lights j hj with h | h | h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h.1)
  · exact Or.inl (hs.others j (fun h => hj (Or.inl h)) (fun h => hj (Or.inr h))).2

theorem generalRules_ext {n : ℕ} {p : Config n} {a b : Fin n} {r : ℝ} {g : GS n (Fin 6)}
    (hs : GeneralShape p a b r g) {j : Fin n} (h : g.lt j ≠ off) : GeneralExtreme a b j := by
  by_contra hj
  exact h (hs.others j (fun h => hj (Or.inl h)) (fun h => hj (Or.inr h))).2

theorem generalRules_two {n : ℕ} {p : Config n} {a b : Fin n} {r : ℝ} {g : GS n (Fin 6)}
    (hs : GeneralShape p a b r g) (hnf : ¬ GeneralFinished a b g) {j k : Fin n} (hjk : j ≠ k)
    (hj : g.lt j = candidate) (hk : g.lt k = candidate) : False := by
  have ej := generalRules_ext hs (j := j) (by rw [hj]; decide)
  have ek := generalRules_ext hs (j := k) (by rw [hk]; decide)
  rcases ej with rfl | rfl <;> rcases ek with rfl | rfl
  · exact hjk rfl
  · exact hnf ⟨hj, hk⟩
  · exact hnf ⟨hk, hj⟩
  · exact hjk rfl

theorem generalRules_low {n : ℕ} {p : Config n} {a b : Fin n} {r : ℝ} {g : GS n (Fin 6)}
    (hl : GeneralLayout p a b r) (hs : GeneralShape p a b r g) (j : Fin n) :
    2 * p a 1 - r ≤ g.pos j 1 := by
  by_cases hj : GeneralExtreme a b j
  · exact (hs.track j hj).2.1
  · rw [(hs.others j (fun h => hj (Or.inl h)) (fun h => hj (Or.inr h))).1]
    linarith [hl.leftmost j, hl.gap]

theorem generalRules_dispatch {n : ℕ} {p : Config n} {a b : Fin n} {r : ℝ} {g : GS n (Fin 6)}
    (phaseTwo form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    {w : OView 0} {Fr : Frame} {i : Fin n} (hw : generalRules_W w Fr g i)
    (hs : GeneralShape p a b r g) (hnf : ¬ GeneralFinished a b g) :
    dispatch phaseTwo form F w = phaseOne w := by
  have hcol : ∀ q ∈ (show Finset (P × Fin 6) from w.othersLights),
      q.2 = off ∨ q.2 = terminal ∨ q.2 = candidate := by
    intro q hq
    obtain ⟨j, -, rfl⟩ := (hw.ol q).1 hq
    exact generalRules_lights hs j
  have hc : ∀ c : Fin 6, c ≠ off → c ≠ terminal → c ≠ candidate → ¬ hasColour w c := by
    rintro c c1 c2 c3 ⟨q, hq, rfl⟩
    rcases hcol q hq with h | h | h
    · exact c1 h
    · exact c2 h
    · exact c3 h
  have h1 : ¬ (F.card ≤ 2 ∨ w.ownLight = some done) := by
    rintro (h | h)
    · omega
    · rw [hw.ownLight] at h
      have := Option.some_injective _ h
      rcases generalRules_lights hs i with h' | h' | h' <;> rw [h'] at this <;>
        exact absurd this (by decide)
  have h3 : ¬ usePhaseTwo w := by
    rintro (hsym | ⟨q, hq, q', hq', hc1, hc2, hne, -⟩)
    · exact hc symmetry (by decide) (by decide) (by decide) hsym
    · obtain ⟨j, -, rfl⟩ := (hw.ol q).1 hq
      obtain ⟨k, -, rfl⟩ := (hw.ol q').1 hq'
      exact generalRules_two hs hnf (fun h => hne (by rw [h])) hc1 hc2
  unfold dispatch
  rw [if_neg h1, if_neg (hc leader (by decide) (by decide) (by decide)), if_neg h3]

/-! ### Phase 1 by colour -/

open Classical in
theorem generalRules_phaseOne_off (w : OView 0) (hown : w.ownLight = some off)
    (hnl : ¬ ∀ p ∈ otherPositions w, w.own 1 < p 1) :
    phaseOne w = if leftmostTerminal w then (terminal, !₂[w.own 0, w.own 1 - rightGap w])
      else (off, w.own) := by
  unfold phaseOne
  simp only [hown, Option.getD_some, ↓reduceIte]
  rw [if_neg (fun h => hnl h.1)]
  simp [stay, hown]

theorem generalRules_phaseOne_term (w : OView 0) (hown : w.ownLight = some terminal) :
    phaseOne w = (candidate, w.own) := by
  unfold phaseOne
  simp [hown]

theorem generalRules_phaseOne_cand (w : OView 0) (hown : w.ownLight = some candidate)
    (hno : ¬ ∃ q ∈ (show Finset (P × Fin 6) from w.othersLights),
      (q.2 = candidate ∧ w.own 1 < q.1 1) ∨ (q.2 = off ∧ q.1 1 < w.own 1)) :
    phaseOne w = (candidate, w.own) := by
  unfold phaseOne
  simp only [hown, Option.getD_some]
  rw [if_neg (by decide), if_neg (by decide), if_pos trivial]
  split_ifs with h
  · exact absurd h hno
  · simp [stay, hown]

/-! ### The output by colour -/

theorem generalRules_out {n : ℕ} {p : Config n} {a b : Fin n} {r : ℝ} {g : GS n (Fin 6)}
    (phaseTwo form : PatternRule) (F : Multiset P) (hF : 2 < F.card)
    (hs : GeneralShape p a b r g) (hnf : ¬ GeneralFinished a b g)
    (hinj : Function.Injective g.pos) (Fr : Frame) (i : Fin n) :
    generalOut (runRule phaseTwo form F) Fr (cur g) i =
      ((phaseOne (generalRules_r0 (oview .unlimited (opaqueSight n) Fr (cur g) i))).1,
        Fr.toGlobal (phaseOne (generalRules_r0
          (oview .unlimited (opaqueSight n) Fr (cur g) i))).2) := by
  unfold generalOut
  rw [generalRules_runRule, generalRules_dispatch phaseTwo form F hF
    (generalRules_view g Fr i hinj) hs hnf]

theorem generalRules_caseOff {n : ℕ} {p : Config n} {a b : Fin n} {r : ℝ} {g : GS n (Fin 6)}
    (hl : GeneralLayout p a b r) (phaseTwo form : PatternRule) (F : Multiset P)
    (hF : 2 < F.card) (S : GeneralSightFacts p a b r g) (hs : GeneralShape p a b r g)
    (hnf : ¬ GeneralFinished a b g) {Fr : Frame} (h1 : Fr.R 0 1 = 0) (h2 : Fr.R 1 1 = 1)
    {i : Fin n} (hoff : g.lt i = off) :
    (GeneralTerminal g i → GeneralExtreme a b i ∧
      generalOut (runRule phaseTwo form F) Fr (cur g) i = (terminal, generalDest p a r i)) ∧
    (¬ GeneralTerminal g i →
      generalOut (runRule phaseTwo form F) Fr (cur g) i = (off, g.pos i)) := by
  have hw := generalRules_view g Fr i S.injective
  rw [generalRules_out phaseTwo form F hF hs hnf S.injective]
  obtain ⟨j, hj, hle⟩ := S.notStrictlyLeftmost i hoff
  have hnl : ¬ ∀ q ∈ otherPositions
      (generalRules_r0 (oview .unlimited (opaqueSight n) Fr (cur g) i)),
      (generalRules_r0 (oview .unlimited (opaqueSight n) Fr (cur g) i)).own 1 < q 1 := by
    intro h
    have := h _ ((hw.op _).2 ⟨j, hj, rfl⟩)
    rw [hw.own, generalRules_lt1 h1 h2] at this
    linarith
  have hLT : leftmostTerminal (generalRules_r0 (oview .unlimited (opaqueSight n) Fr (cur g) i))
      ↔ GeneralTerminal g i :=
    (generalRules_LT hw h1 h2 ⟨j, hj, hle⟩).trans (generalRules_T_local h1 h2 _ _ g.pos i)
  rw [generalRules_phaseOne_off _ (by rw [hw.ownLight, hoff]) hnl]
  constructor
  · intro hT
    have hext : GeneralExtreme a b i := by
      rcases (S.terminalReady i hoff).1 hT with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    have hpos : g.pos i = p i := by
      rcases hs.lights i hext with h | h | h
      · exact h.2
      · rw [hoff] at h
        exact absurd h (by decide)
      · rw [hoff] at h
        exact absurd h.1 (by decide)
    have hcol : p i 1 = p a 1 := by
      rcases hext with rfl | rfl
      · rfl
      · exact hl.sameColumn
    obtain ⟨hex, hmin⟩ := S.nearestRight i hoff hext
    have hgap := generalRules_gap hw h1 h2 (by rw [hpos, hcol]; exact hl.gap) hex hmin
    refine ⟨hext, ?_⟩
    rw [if_pos (hLT.2 hT)]
    simp only
    rw [hgap, hw.own, generalRules_target h1 h2, hpos, hcol, generalDest,
      show p a 1 - (r - p a 1) = 2 * p a 1 - r by ring]
  · intro hT
    rw [if_neg (mt hLT.1 hT)]
    simp only [hw.own, Frame.toGlobal_toLocal]

theorem generalRules_caseTerm {n : ℕ} {p : Config n} {a b : Fin n} {r : ℝ} {g : GS n (Fin 6)}
    (phaseTwo form : PatternRule) (F : Multiset P)
    (hF : 2 < F.card) (S : GeneralSightFacts p a b r g) (hs : GeneralShape p a b r g)
    (hnf : ¬ GeneralFinished a b g) (Fr : Frame) {i : Fin n} (ht : g.lt i = terminal) :
    generalOut (runRule phaseTwo form F) Fr (cur g) i = (candidate, g.pos i) := by
  have hw := generalRules_view g Fr i S.injective
  rw [generalRules_out phaseTwo form F hF hs hnf S.injective,
    generalRules_phaseOne_term _ (by rw [hw.ownLight, ht])]
  simp only [hw.own, Frame.toGlobal_toLocal]

theorem generalRules_caseCand {n : ℕ} {p : Config n} {a b : Fin n} {r : ℝ} {g : GS n (Fin 6)}
    (hl : GeneralLayout p a b r) (phaseTwo form : PatternRule) (F : Multiset P)
    (hF : 2 < F.card) (S : GeneralSightFacts p a b r g) (hs : GeneralShape p a b r g)
    (hnf : ¬ GeneralFinished a b g) {Fr : Frame} (h1 : Fr.R 0 1 = 0) (h2 : Fr.R 1 1 = 1)
    {i : Fin n} (hc : g.lt i = candidate) :
    generalOut (runRule phaseTwo form F) Fr (cur g) i = (candidate, g.pos i) := by
  have hw := generalRules_view g Fr i S.injective
  have hext := generalRules_ext hs (j := i) (by rw [hc]; decide)
  have hpos : g.pos i 1 = 2 * p a 1 - r := by
    rcases hs.lights i hext with h | h | h
    · rw [hc] at h
      exact absurd h.1 (by decide)
    · rw [hc] at h
      exact absurd h (by decide)
    · rw [h.2]
      simp [generalDest, pt]
  have hno : ¬ ∃ q ∈ (show Finset (P × Fin 6) from
      (generalRules_r0 (oview .unlimited (opaqueSight n) Fr (cur g) i)).othersLights),
      (q.2 = candidate ∧ (generalRules_r0 (oview .unlimited (opaqueSight n) Fr (cur g) i)).own 1
        < q.1 1) ∨
      (q.2 = off ∧
        q.1 1 < (generalRules_r0 (oview .unlimited (opaqueSight n) Fr (cur g) i)).own 1) := by
    rintro ⟨q, hq, h⟩
    obtain ⟨j, hj, rfl⟩ := (hw.ol q).1 hq
    rw [hw.own] at h
    rcases h with ⟨hjc, hlt⟩ | ⟨hjo, hlt⟩
    · rcases hj with rfl | hj
      · exact lt_irrefl _ hlt
      · exact generalRules_two hs hnf hj.1 hjc hc
    · rw [generalRules_lt1 h1 h2] at hlt
      linarith [generalRules_low hl hs j]
  rw [generalRules_out phaseTwo form F hF hs hnf S.injective,
    generalRules_phaseOne_cand _ (by rw [hw.ownLight, hc]) hno]
  simp only [hw.own, Frame.toGlobal_toLocal]

theorem generalRules {n : ℕ} {p : Config n} {a b : Fin n} {r : ℝ}
    (hl : GeneralLayout p a b r) (phaseTwo form : PatternRule) (F : Multiset P)
    (hF : 2 < F.card)
    (hv : ∀ (g : GS n (Fin 6)), GeneralShape p a b r g →
      ¬ GeneralFinished a b g → GeneralSightFacts p a b r g) :
    GeneralRules p a b r (runRule phaseTwo form F) := by
  refine ⟨?_, ?_, ?_⟩
  · intro g Fr i hs hnf h1 h2
    have S := hv g hs hnf
    rcases generalRules_lights hs i with h | h | h
    · by_cases hT : GeneralTerminal g i
      · obtain ⟨hext, hout⟩ := (generalRules_caseOff hl phaseTwo form F hF S hs hnf h1 h2 h).1 hT
        exact Or.inr (Or.inl ⟨hext, h, hout⟩)
      · left
        rw [(generalRules_caseOff hl phaseTwo form F hF S hs hnf h1 h2 h).2 hT, h]
    · exact Or.inr (Or.inr ⟨generalRules_ext hs (by rw [h]; decide), h,
        generalRules_caseTerm phaseTwo form F hF S hs hnf Fr h⟩)
    · left
      rw [generalRules_caseCand hl phaseTwo form F hF S hs hnf h1 h2 h, h]
  · intro g Fr i hs hnf h1 h2 ht
    rw [generalRules_caseTerm phaseTwo form F hF (hv g hs hnf) hs hnf Fr ht]
  · intro g Fr i hs hnf h1 h2 hoff hR
    have S := hv g hs hnf
    rw [((generalRules_caseOff hl phaseTwo form F hF S hs hnf h1 h2 hoff).1
      ((S.terminalReady i hoff).2 hR)).2]

/-- The per-robot content of `GeneralInvariant`. -/
def GeneralRGood {n : ℕ} (p : Config n) (a b : Fin n) (r : ℝ) (rule : Rule n) (j : Fin n)
    (x : P) (c : Fin 6) (ph : GPh n (Fin 6)) : Prop :=
  (j ≠ a → j ≠ b → x = p j ∧ c = off) ∧
  (GeneralExtreme a b j → x 0 = p j 0 ∧ 2 * p a 1 - r ≤ x 1 ∧ x 1 ≤ p a 1) ∧
  (GeneralExtreme a b j →
    (c = off ∧ x = p j) ∨ c = terminal ∨ (c = candidate ∧ x = generalDest p a r j)) ∧
  (match ph with
    | .idle => c = terminal → x = generalDest p a r j
    | .looked Fr _ cf =>
        (c = terminal → x = generalDest p a r j) ∧
        GeneralAction p a b r j c x (generalOut rule Fr cf j)
    | .moving y =>
        (y = x ∧ (c = terminal → x = generalDest p a r j)) ∨
        (GeneralExtreme a b j ∧ c = terminal ∧ y = generalDest p a r j))

theorem generalInvariant_iff_rgood {n : ℕ} {p : Config n} {a b : Fin n} {r : ℝ}
    {rule : Rule n} {g : GS n (Fin 6)} :
    GeneralInvariant p a b r rule g ↔ ∀ j, GeneralRGood p a b r rule j (g.pos j) (g.lt j) (g.ph j) := by
  constructor
  · intro hi j
    exact ⟨hi.shape.others j, hi.shape.track j, hi.shape.lights j, hi.phase j⟩
  · intro h
    exact ⟨⟨fun j => (h j).1, fun j => (h j).2.1, fun j => (h j).2.2.1⟩, fun j => (h j).2.2.2⟩

theorem generalDest_coord0 {n : ℕ} (p : Config n) (a : Fin n) (r : ℝ) (j : Fin n) :
    generalDest p a r j 0 = p j 0 := by
  simp [generalDest, pt]

theorem generalDest_coord1 {n : ℕ} (p : Config n) (a : Fin n) (r : ℝ) (j : Fin n) :
    generalDest p a r j 1 = 2 * p a 1 - r := by
  simp [generalDest, pt]

theorem rgood_look {n : ℕ} {p : Config n} {a b : Fin n} {r : ℝ} {rule : Rule n} {j : Fin n}
    {x : P} {c : Fin 6} {Fr : Frame} {τ : ℝ} {cf : OSnap n (Fin 6)}
    (h : GeneralRGood p a b r rule j x c .idle)
    (hact : GeneralAction p a b r j c x (generalOut rule Fr cf j)) :
    GeneralRGood p a b r rule j x c (.looked Fr τ cf) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, hact⟩

theorem rgood_compute {n : ℕ} {p : Config n} {a b : Fin n} {r : ℝ} {rule : Rule n} {j : Fin n}
    {x : P} {c : Fin 6} {Fr : Frame} {τ : ℝ} {cf : OSnap n (Fin 6)}
    (h : GeneralRGood p a b r rule j x c (.looked Fr τ cf)) :
    GeneralRGood p a b r rule j x (generalOut rule Fr cf j).1
        (.moving (generalOut rule Fr cf j).2) ∧
      c.val ≤ (generalOut rule Fr cf j).1.val := by
  obtain ⟨h1, h2, h3, hterm, hact⟩ := h
  generalize generalOut rule Fr cf j = o at hact ⊢
  rcases hact with rfl | ⟨hx, rfl, rfl⟩ | ⟨hx, rfl, rfl⟩
  · exact ⟨⟨h1, h2, h3, Or.inl ⟨rfl, hterm⟩⟩, le_rfl⟩
  · refine ⟨⟨fun ha hb => (hx.elim ha hb).elim, h2, fun _ => Or.inr (Or.inl rfl),
      Or.inr ⟨hx, rfl, rfl⟩⟩, show (off : Fin 6).val ≤ (terminal : Fin 6).val by decide⟩
  · refine ⟨⟨fun ha hb => (hx.elim ha hb).elim, h2,
      fun _ => Or.inr (Or.inr ⟨rfl, hterm rfl⟩), Or.inl ⟨rfl, fun h => ((by decide : (candidate : Fin 6) ≠ terminal) h).elim⟩⟩,
      show (terminal : Fin 6).val ≤ (candidate : Fin 6).val by decide⟩

theorem rgood_progress {n : ℕ} {p : Config n} {a b : Fin n} {r : ℝ} {rule : Rule n} {j : Fin n}
    {x q y : P} {c : Fin 6}
    (h : GeneralRGood p a b r rule j x c (.moving y)) (hq : q ∈ segment ℝ x y) :
    GeneralRGood p a b r rule j q c (.moving y) := by
  obtain ⟨h1, h2, h3, hph⟩ := h
  rcases hph with ⟨rfl, hterm⟩ | ⟨hx, rfl, rfl⟩
  · rw [segment_same, Set.mem_singleton_iff] at hq
    subst hq
    exact ⟨h1, h2, h3, Or.inl ⟨rfl, hterm⟩⟩
  · obtain ⟨t0, t1, ht0, ht1, hs, rfl⟩ := hq
    have hc : ∀ k : Fin 2, (t0 • x + t1 • generalDest p a r j) k =
        t0 * x k + t1 * generalDest p a r j k := by
      intro k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    obtain ⟨hx0, hlo, hhi⟩ := h2 hx
    refine ⟨fun ha hb => (hx.elim ha hb).elim, fun _ => ?_, fun _ => Or.inr (Or.inl rfl),
      Or.inr ⟨hx, rfl, rfl⟩⟩
    rw [hc, hc, generalDest_coord0, generalDest_coord1, hx0]
    obtain rfl : t1 = 1 - t0 := by linarith
    refine ⟨by ring, by nlinarith [mul_nonneg ht0 (sub_nonneg.2 hlo)],
      by nlinarith [mul_nonneg ht1 (sub_nonneg.2 hlo)]⟩

theorem rgood_arrive {n : ℕ} {p : Config n} {a b : Fin n} {r : ℝ} {rule : Rule n} {j : Fin n}
    {x y : P} {c : Fin 6} (hl : GeneralLayout p a b r)
    (h : GeneralRGood p a b r rule j x c (.moving y)) :
    GeneralRGood p a b r rule j y c .idle := by
  obtain ⟨h1, h2, h3, hph⟩ := h
  rcases hph with ⟨rfl, hterm⟩ | ⟨hx, rfl, rfl⟩
  · exact ⟨h1, h2, h3, hterm⟩
  · refine ⟨fun ha hb => (hx.elim ha hb).elim, fun _ => ?_, fun _ => Or.inr (Or.inl rfl),
      fun _ => rfl⟩
    rw [generalDest_coord0, generalDest_coord1]
    have := hl.gap
    exact ⟨rfl, le_rfl, by linarith⟩

theorem generalStep {n : ℕ} {p : Config n} {a b : Fin n} {r : ℝ} {rule : Rule n}
    (hl : GeneralLayout p a b r) (hr : GeneralRules p a b r rule)
    (g : GS n (Fin 6)) (fr : Fin n → Frame) (tr : Fin n → ℝ) (e : Ev n P)
    (hax : ∀ i, (fr i).R 0 1 = 0 ∧ (fr i).R 1 1 = 1)
    (hi : GeneralInvariant p a b r rule g) (hf : ¬ GeneralFinished a b g) :
    let g' := gstep .unlimited (opaqueSight n) .rigid rule g fr tr e
    GeneralInvariant p a b r rule g' ∧ ∀ i, (g.lt i).val ≤ (g'.lt i).val := by
  intro g'
  have hg := generalInvariant_iff_rgood.1 hi
  suffices h : ∀ j, GeneralRGood p a b r rule j (g'.pos j) (g'.lt j) (g'.ph j) ∧
      (g.lt j).val ≤ (g'.lt j).val from
    ⟨generalInvariant_iff_rgood.2 (fun j => (h j).1), fun j => (h j).2⟩
  intro j
  rcases e with _ | i | i | ⟨i, q⟩ | i
  · exact ⟨hg j, le_rfl⟩
  · cases hp : g.ph i with
    | idle =>
      by_cases hj : j = i
      · subst hj
        have h0 := hg j
        rw [hp] at h0
        simp only [g', gstep, hp, Function.update_self]
        exact ⟨rgood_look h0 (hr.action g (fr j) j hi.shape hf (hax j).1 (hax j).2), le_rfl⟩
      · simp only [g', gstep, hp, Function.update_of_ne hj]
        exact ⟨hg j, le_rfl⟩
    | looked Fr τ cf => simp only [g', gstep, hp]; exact ⟨hg j, le_rfl⟩
    | moving y => simp only [g', gstep, hp]; exact ⟨hg j, le_rfl⟩
  · cases hp : g.ph i with
    | idle => simp only [g', gstep, hp]; exact ⟨hg j, le_rfl⟩
    | looked Fr τ cf =>
      by_cases hj : j = i
      · subst hj
        have h0 := hg j
        rw [hp] at h0
        simp only [g', gstep, hp, Function.update_self]
        exact rgood_compute h0
      · simp only [g', gstep, hp, Function.update_of_ne hj]
        exact ⟨hg j, le_rfl⟩
    | moving y => simp only [g', gstep, hp]; exact ⟨hg j, le_rfl⟩
  · cases hp : g.ph i with
    | idle => simp only [g', gstep, hp]; exact ⟨hg j, le_rfl⟩
    | looked Fr τ cf => simp only [g', gstep, hp]; exact ⟨hg j, le_rfl⟩
    | moving y =>
      by_cases hq : q ∈ segment ℝ (g.pos i) y
      · by_cases hj : j = i
        · subst hj
          have h0 := hg j
          rw [hp] at h0
          simp only [g', gstep, hp, hq, ite_true, Function.update_self]
          exact ⟨rgood_progress h0 hq, le_rfl⟩
        · simp only [g', gstep, hp, hq, ite_true, Function.update_of_ne hj]
          exact ⟨hg j, le_rfl⟩
      · simp only [g', gstep, hp, hq, ite_false]
        exact ⟨hg j, le_rfl⟩
  · cases hp : g.ph i with
    | idle => simp only [g', gstep, hp]; exact ⟨hg j, le_rfl⟩
    | looked Fr τ cf => simp only [g', gstep, hp]; exact ⟨hg j, le_rfl⟩
    | moving y =>
      by_cases hj : j = i
      · subst hj
        have h0 := hg j
        rw [hp] at h0
        simp only [g', gstep, hp, Function.update_self]
        exact ⟨rgood_arrive hl h0, le_rfl⟩
      · simp only [g', gstep, hp, Function.update_of_ne hj]
        exact ⟨hg j, le_rfl⟩

theorem generalReach {n : ℕ} {p : Config n} {a b : Fin n} {r : ℝ} {rule : Rule n}
    (hl : GeneralLayout p a b r) (hr : GeneralRules p a b r rule)
    (g : ℕ → GS n (Fin 6)) (fr : ℕ → Fin n → Frame) (tr : ℕ → Fin n → ℝ) (ev : ℕ → Ev n P)
    (hrun : OpaqueRun rule g fr tr ev) (hax : OneAxis fr)
    (hi : ∀ t, GeneralInvariant p a b r rule (g t))
    (hm : ∀ t i, ((g t).lt i).val ≤ ((g (t + 1)).lt i).val) :
    ∃ t, GeneralFinished a b (g t) := by
  by_contra hno
  push Not at hno
  have hno' : ∀ t, ¬ GeneralFinished a b (g t) := hno
  -- monotonicity
  have mono : ∀ i s k, ((g s).lt i).val ≤ ((g (s + k)).lt i).val := by
    intro i s k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact ih.trans (hm (s + k) i)
  have mono' : ∀ i s t, s ≤ t → ((g s).lt i).val ≤ ((g t).lt i).val := by
    intro i s t hst
    have := mono i s (t - s)
    rwa [Nat.add_sub_cancel' hst] at this
  have le2 : ∀ t i, GeneralExtreme a b i → ((g t).lt i).val ≤ 2 := by
    intro t i hx
    rcases (hi t).shape.lights i hx with ⟨h, -⟩ | h | ⟨h, -⟩ <;> rw [h] <;> decide
  have persist : ∀ i s t, GeneralExtreme a b i → s ≤ t → (g s).lt i = candidate →
      (g t).lt i = candidate := by
    intro i s t hx hst hs
    have h1 := mono' i s t hst
    have h2 := le2 t i hx
    rw [hs] at h1
    apply Fin.ext
    have : (candidate : Fin 6).val = 2 := rfl
    omega
  have step3 : ∀ t i, GeneralExtreme a b i → 1 ≤ ((g t).lt i).val →
      ∃ t', (g t').lt i = candidate := by
    intro t i hx h1
    obtain ⟨l, c, htl, hlc, hc1, hc2⟩ := activity hrun i t
    have hl1 := h1.trans (mono' i t l htl)
    have hl2 := le2 l i hx
    by_cases h2 : ((g l).lt i).val = 2
    · exact ⟨l, Fin.ext h2⟩
    · have hterm : (g l).lt i = terminal := Fin.ext (by
        have : (terminal : Fin 6).val = 1 := rfl
        omega)
      refine ⟨c + 1, ?_⟩
      have hla := light_after hrun hc1 hc2
      have := hr.terminalNext (g l) (fr l i) i (hi l).shape (hno' l) (hax l i).1 (hax l i).2 hterm
      rw [hla]
      exact this
  have key : ∀ x y, ((x = a ∧ y = b) ∨ (x = b ∧ y = a)) →
      (∀ t, (g t).lt y ≠ candidate) → False := by
    intro x y hxy hy
    have hxe : GeneralExtreme a b x := by
      rcases hxy with ⟨h, -⟩ | ⟨h, -⟩
      · exact Or.inl h
      · exact Or.inr h
    have hye : GeneralExtreme a b y := by
      rcases hxy with ⟨-, h⟩ | ⟨-, h⟩
      · exact Or.inr h
      · exact Or.inl h
    have hoff : ∀ i, GeneralExtreme a b i → (∀ t, (g t).lt i ≠ candidate) →
        ∀ t, (g t).lt i = off := by
      intro i hi' hc t
      by_contra hne
      have : 1 ≤ ((g t).lt i).val := by
        rcases Nat.eq_zero_or_pos ((g t).lt i).val with h | h
        · exact absurd (Fin.ext h) hne
        · exact h
      obtain ⟨t', ht'⟩ := step3 t i hi' this
      exact hc t' ht'
    have hyoff := hoff y hye hy
    have ready : ∀ G : GS n (Fin 6), (G.pos x 1 = p a 1 ∨ G.lt x = candidate) →
        GeneralReady p a b G y := by
      intro G hG
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, hG⟩
      · exact Or.inl ⟨rfl, hG⟩
    have finish : ∀ l c, (g c).ph y = .looked (fr l y) (tr l y) (cur (g l)) →
        ev c = .compute y → (g l).pos x 1 = p a 1 ∨ (g l).lt x = candidate → False := by
      intro l c hc1 hc2 hG
      have hla := light_after hrun hc1 hc2
      have := hr.readyNext (g l) (fr l y) y (hi l).shape (hno' l) (hax l y).1 (hax l y).2
        (hyoff l) (ready _ hG)
      have h3 := hyoff (c + 1)
      rw [hla] at h3
      have h4 : (generalOut rule (fr l y) (cur (g l)) y).1 = off := h3
      rw [this] at h4
      exact absurd h4 (by decide)
    by_cases hx : ∃ t0, (g t0).lt x = candidate
    · obtain ⟨t0, ht0⟩ := hx
      obtain ⟨l, c, htl, -, hc1, hc2⟩ := activity hrun y t0
      exact finish l c hc1 hc2 (Or.inr (persist x t0 l hxe htl ht0))
    · push Not at hx
      have hxoff := hoff x hxe hx
      obtain ⟨l, c, -, -, hc1, hc2⟩ := activity hrun y 0
      refine finish l c hc1 hc2 (Or.inl ?_)
      rcases (hi l).shape.lights x hxe with ⟨-, hp⟩ | h | ⟨h, -⟩
      · rw [hp]
        rcases hxy with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · rfl
        · exact hl.sameColumn
      · exact absurd (hxoff l ▸ h) (by decide)
      · exact absurd h (hx l)
  by_cases ha : ∃ t, (g t).lt a = candidate
  · by_cases hb : ∃ t, (g t).lt b = candidate
    · obtain ⟨t1, h1⟩ := ha
      obtain ⟨t2, h2⟩ := hb
      exact hno' (max t1 t2)
        ⟨persist a t1 _ (Or.inl rfl) (le_max_left _ _) h1,
         persist b t2 _ (Or.inr rfl) (le_max_right _ _) h2⟩
    · push Not at hb
      exact key a b (Or.inl ⟨rfl, rfl⟩) hb
  · push Not at ha
    exact key b a (Or.inr ⟨rfl, rfl⟩) ha

theorem generalLayout_exists {n : ℕ} (p : Config n) (hp : Function.Injective p)
    (hu : ¬ UniqueLeftmost p) (hc : ¬ SameColumn p) :
    ∃ a b r, GeneralLayout p a b r := by
  classical
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
    by_contra h
    apply hc
    intro i
    exact absurd ⟨i, Finset.mem_univ i⟩ h
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ (fun i => p i 1) hne
  set C := Finset.univ.filter (fun i => p i 1 = p i₀ 1) with hC
  have hCne : C.Nonempty := ⟨i₀, by simp [hC]⟩
  obtain ⟨a, haC, ha⟩ := Finset.exists_min_image C (fun i => p i 0) hCne
  obtain ⟨b, hbC, hb⟩ := Finset.exists_max_image C (fun i => p i 0) hCne
  have hmem : ∀ {i}, i ∈ C ↔ p i 1 = p i₀ 1 := by intro i; simp [hC]
  have ha1 : p a 1 = p i₀ 1 := hmem.1 haC
  have hb1 : p b 1 = p i₀ 1 := hmem.1 hbC
  have hstrict : ∀ i j, p i 1 = p j 1 → i ≠ j → p i 0 ≠ p j 0 := by
    intro i j h1 hij h0
    exact hij (hp (gs_pext h0 h1))
  -- a second member of the column
  have hsecond : ∃ j, j ≠ a ∧ j ∈ C := by
    by_contra h
    push Not at h
    apply hu
    refine ⟨a, fun j hj => ?_⟩
    rcases lt_or_eq_of_le (hi₀ j (Finset.mem_univ j)) with hlt | heq
    · rw [ha1]; exact hlt
    · exact absurd (hmem.2 heq.symm) (h j hj)
  obtain ⟨j, hja, hjC⟩ := hsecond
  have hext : p a 0 < p b 0 := by
    have h1 : p a 0 ≤ p j 0 := ha j hjC
    have h2 : p j 0 ≤ p b 0 := hb j hjC
    have h3 : p a 0 ≠ p j 0 :=
      hstrict a j (by rw [ha1, hmem.1 hjC]) (Ne.symm hja)
    exact lt_of_lt_of_le (lt_of_le_of_ne h1 h3) h2
  have hab : a ≠ b := by
    intro h; rw [h] at hext; exact lt_irrefl _ hext
  -- the next column
  set R := Finset.univ.filter (fun i => p i₀ 1 < p i 1) with hR
  have hRne : R.Nonempty := by
    by_contra h
    apply hc
    have hall : ∀ i, p i 1 = p i₀ 1 := by
      intro i
      rcases lt_or_eq_of_le (hi₀ i (Finset.mem_univ i)) with hlt | heq
      · exact absurd ⟨i, by simp [hR, hlt]⟩ h
      · exact heq.symm
    intro i k; rw [hall i, hall k]
  obtain ⟨k, hkR, hk⟩ := Finset.exists_min_image R (fun i => p i 1) hRne
  have hk1 : p i₀ 1 < p k 1 := by simpa [hR] using hkR
  refine ⟨a, b, p k 1, ⟨hp, hab, by rw [ha1, hb1], ?_, hext, ?_, ?_, ⟨k, rfl⟩, ?_⟩⟩
  · intro i; rw [ha1]; exact hi₀ i (Finset.mem_univ i)
  · intro i hia hib hi1
    have hiC : i ∈ C := hmem.2 (by rw [hi1, ha1])
    refine ⟨lt_of_le_of_ne (ha i hiC) (hstrict a i (by rw [hi1]) (Ne.symm hia)), ?_⟩
    exact lt_of_le_of_ne (hb i hiC) (hstrict i b (by rw [hi1, ha1, hb1]) hib)
  · rw [ha1]; exact hk1
  · intro i hi
    exact hk i (by simp [hR]; rw [← ha1]; exact hi)

theorem generalBoundary_mirror0 (c : ℝ) (x : P) : (Symmetry.northMirror c x) 0 = 2 * c - x 0 := by
  simp [Symmetry.northMirror]
theorem generalBoundary_mirror1 (c : ℝ) (x : P) : (Symmetry.northMirror c x) 1 = x 1 := by
  simp [Symmetry.northMirror]

theorem generalFinished_boundary {n : ℕ} {p : Config n} {a b : Fin n} {r : ℝ}
    {rule : Rule n} {g : GS n (Fin 6)} (hl : GeneralLayout p a b r)
    (hm : ¬ MirrorPaired p) (hi : GeneralInvariant p a b r rule g)
    (hf : GeneralFinished a b g) : Boundary rule g := by
  obtain ⟨hca, hcb⟩ := hf
  have hcand : ∀ i, GeneralExtreme a b i → g.lt i = candidate := by
    rintro i (rfl | rfl)
    · exact hca
    · exact hcb
  have hdest : ∀ i, GeneralExtreme a b i → g.pos i = generalDest p a r i := by
    intro i hi'
    rcases hi.shape.lights i hi' with ⟨h, -⟩ | h | ⟨-, h⟩
    · rw [hcand i hi'] at h; exact absurd h (by decide)
    · rw [hcand i hi'] at h; exact absurd h (by decide)
    · exact h
  have hpa : g.pos a = generalDest p a r a := hdest a (Or.inl rfl)
  have hpb : g.pos b = generalDest p a r b := hdest b (Or.inr rfl)
  have hoth : ∀ i, i ≠ a → i ≠ b → g.pos i = p i ∧ g.lt i = off := hi.shape.others
  have hgap := hl.gap
  have hpa1 : g.pos a 1 = 2 * p a 1 - r := by rw [hpa]; simp [generalDest, gs_pt1]
  have hpb1 : g.pos b 1 = 2 * p a 1 - r := by rw [hpb]; simp [generalDest, gs_pt1]
  have hpa0 : g.pos a 0 = p a 0 := by rw [hpa]; simp [generalDest, gs_pt0]
  have hpb0 : g.pos b 0 = p b 0 := by rw [hpb]; simp [generalDest, gs_pt0]
  have hright : ∀ i, i ≠ a → i ≠ b → g.pos a 1 < g.pos i 1 := by
    intro i h1 h2
    rw [hpa1, (hoth i h1 h2).1]
    linarith [hl.leftmost i]
  have hcol : ∀ i, g.pos i 1 = 2 * p a 1 - r → i = a ∨ i = b := by
    intro i h
    by_contra hc
    push Not at hc
    have := hright i hc.1 hc.2
    rw [hpa1, h] at this
    exact lt_irrefl _ this
  have hpos0 : ∀ i, g.pos i 0 = p i 0 := by
    intro i
    by_cases h1 : i = a
    · subst h1; exact hpa0
    by_cases h2 : i = b
    · subst h2; exact hpb0
    rw [(hoth i h1 h2).1]
  have hinj : Function.Injective g.pos := by
    intro i j hij
    by_cases hi1 : i = a ∨ i = b
    · by_cases hj1 : j = a ∨ j = b
      · have h0 : p i 0 = p j 0 := by rw [← hpos0 i, ← hpos0 j, hij]
        rcases hi1 with rfl | rfl <;> rcases hj1 with rfl | rfl
        · rfl
        · exact absurd h0 (ne_of_lt hl.extremes)
        · exact absurd h0.symm (ne_of_lt hl.extremes)
        · rfl
      · push Not at hj1
        have := hright j hj1.1 hj1.2
        have h1 : g.pos i 1 = g.pos a 1 := by
          rcases hi1 with rfl | rfl
          · rfl
          · rw [hpb1, hpa1]
        rw [← hij, h1] at this
        exact absurd this (lt_irrefl _)
    · push Not at hi1
      by_cases hj1 : j = a ∨ j = b
      · have := hright i hi1.1 hi1.2
        have h1 : g.pos j 1 = g.pos a 1 := by
          rcases hj1 with rfl | rfl
          · rfl
          · rw [hpb1, hpa1]
        rw [hij, h1] at this
        exact absurd this (lt_irrefl _)
      · push Not at hj1
        apply hl.injective
        rw [← (hoth i hi1.1 hi1.2).1, ← (hoth j hj1.1 hj1.2).1, hij]
  refine ⟨Or.inr ⟨⟨hinj, a, b, hl.distinct, by rw [hpa1, hpb1], hca, hcb,
    fun i h1 h2 => ⟨hright i h1 h2, (hoth i h1 h2).2⟩⟩, ?_⟩, ?_⟩
  · rintro ⟨c, σ, hfix, hinv, hc, hσ⟩
    have hσ0 : ∀ i, g.pos (σ i) 0 = 2 * c - g.pos i 0 := by
      intro i; rw [hσ i, generalBoundary_mirror0]
    have hσ1 : ∀ i, g.pos (σ i) 1 = g.pos i 1 := by
      intro i; rw [hσ i, generalBoundary_mirror1]
    have hσa : σ a = b := by
      rcases hcol (σ a) (by rw [hσ1, hpa1]) with h | h
      · exact absurd h (hfix a)
      · exact h
    have hσb : σ b = a := by rw [← hσa, hinv]
    have hσo : ∀ i, i ≠ a → i ≠ b → σ i ≠ a ∧ σ i ≠ b := by
      intro i h1 h2
      constructor
      · intro h; apply h2; rw [← hinv i, h, hσa]
      · intro h; apply h1; rw [← hinv i, h, hσb]
    apply hm
    refine ⟨c, σ, hfix, hinv, fun i => by rw [← hpos0 i]; exact hc i, fun i => ?_⟩
    apply gs_pext
    · rw [generalBoundary_mirror0, ← hpos0, ← hpos0, hσ0]
    · rw [generalBoundary_mirror1]
      by_cases h1 : i = a
      · subst h1; rw [hσa, hl.sameColumn]
      by_cases h2 : i = b
      · subst h2; rw [hσb, hl.sameColumn]
      obtain ⟨h3, h4⟩ := hσo i h1 h2
      rw [← (hoth i h1 h2).1, ← (hoth (σ i) h3 h4).1, hσ1]
  · intro i
    have hph := hi.phase i
    have hnotx : GeneralExtreme a b i → g.lt i ≠ off ∧ g.lt i ≠ terminal := by
      intro hx; rw [hcand i hx]; exact ⟨by decide, by decide⟩
    revert hph
    cases g.ph i with
    | idle => intro _; trivial
    | moving y =>
      intro hph
      rcases hph with ⟨h, -⟩ | ⟨hx, ht, -⟩
      · exact h
      · exact absurd ht (hnotx hx).2
    | looked Fr τ cf =>
      intro hph
      rcases hph.2 with h | ⟨hx, ho, -⟩ | ⟨hx, ht, -⟩
      · simp only [generalOut, Prod.mk.injEq] at h
        exact h
      · exact absurd ho (hnotx hx).1
      · exact absurd ht (hnotx hx).2

end MobilityMatters.Survey.PatternFormation.BoseOpaque

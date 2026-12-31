module

public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventCore
public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.Exit

@[expose] public section

/-!
# Preserve the line and clear S

| Source | Lean name | Status |
| --- | --- | --- |
| Nakai et al. (2021), Lemmas 22–24, pp. 29–31 | `dirty_line_step_hull`, `dirty_line_step` | PROVED |
| Nakai et al. (2021), Lemmas 22–24, pp. 29–31 | `dirty_line_clear_s` | PROVED |

The one-event hull includes both current positions and held or active stops.
Before the first state without S, an M robot keeps M, a robot with S or E
keeps its position, and a held S-to-E Look certifies that these colours share
one position. Two fair arrivals per robot suffice to rule out a persistent S.
-/

namespace MobilityMatters.Survey.Gathering.NakaiN

open Classical MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Gathering.Models
open Nakai (cS cM cE)

private theorem dirty_points {n : ℕ} (g : NState n) :
    pts (eventSupport g) = eventPoints g := by
  simp [pts, eventSupport, eventPoints, eventSnap, Finset.image_image, Function.comp_def]

private theorem dirty_point_mem {n : ℕ} (g : NState n) (i : Fin n) :
    g.pos i ∈ eventPoints g :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

private theorem dirty_col_mem {n : ℕ} (g : NState n) {c : Fin 3} :
    c ∈ colset (eventSupport g) ↔ ∃ i, g.lt i = c := by
  simp [colset, eventSupport, eventSnap, Finset.image_image, Function.comp_def]

private theorem dirty_at {n : ℕ} (g : NState n) {x : P} {c : Fin 3} :
    c ∈ colsAt (eventSupport g) x ↔ ∃ i, g.pos i = x ∧ g.lt i = c := by
  constructor
  · intro hc
    obtain ⟨p, hp, hc⟩ := Finset.mem_image.mp hc
    obtain ⟨hp, hx⟩ := Finset.mem_filter.mp hp
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨i, hx, hc⟩
  · rintro ⟨i, rfl, rfl⟩
    exact Finset.mem_image.mpr ⟨eventSnap g i,
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, rfl⟩, rfl⟩

private theorem dirty_out_lumi {n : ℕ} {g : NState n} {i : Fin n} {b : Bool}
    {r : Fin 3 × P} (hline : OnOneLine g)
    (hr : Out4 (eventSupport g) (g.pos i) (g.lt i) b r) :
    r = lumiN (eventSupport g) (g.pos i) (g.lt i) b := by
  have hc : Col (pts (eventSupport g)) := by
    rw [dirty_points]
    intro a ha b hb c hc
    exact hline a (Finset.mem_union_left _ ha) b (Finset.mem_union_left _ hb)
      c (Finset.mem_union_left _ hc)
  simpa [Out4, hc] using hr

private theorem dirty_not_single {S : Sp} {a b : Fin 3} (ha : a ∈ colset S) (hab : a ≠ b) :
    colset S ≠ {b} := by
  intro h
  exact hab (Finset.mem_singleton.mp (h ▸ ha))

private theorem dirty_not_pair {S : Sp} {a b c : Fin 3} (ha : a ∈ colset S)
    (hab : a ≠ b) (hac : a ≠ c) : colset S ≠ {b, c} := by
  intro h
  rcases Finset.mem_insert.mp (h ▸ ha) with he | he
  · exact hab he
  · exact hac (Finset.mem_singleton.mp he)

private theorem dirty_look_dest_hull {n : ℕ} {g : NState n} {i : Fin n} {b : Bool}
    {r : Fin 3 × P} (hline : OnOneLine g) (hM : ∃ j, g.lt j = cM)
    (hr : Out4 (eventSupport g) (g.pos i) (g.lt i) b r) :
    r.2 ∈ convexHull ℝ (↑(eventPoints g) : Set P) := by
  let S := eventSupport g
  have hm : cM ∈ colset S := (dirty_col_mem g).2 hM
  have hpts : pts S = eventPoints g := dirty_points g
  have hx : g.pos i ∈ pts S := hpts.symm ▸ dirty_point_mem g i
  have hp : g.pos i ∈ convexHull ℝ (↑(eventPoints g) : Set P) :=
    subset_convexHull ℝ _ (dirty_point_mem g i)
  have hmid : mid S ∈ convexHull ℝ (↑(eventPoints g) : Set P) := by
    rw [← hpts]
    exact convexHull_mono (fun x hx => (Finset.mem_filter.mp hx).1)
      (ThreeColourGeometry.centre_mem_hull (ru_ends_nonempty ⟨g.pos i, hx⟩))
  have hE (he : num S cE = 1) : pE S ∈ convexHull ℝ (↑(eventPoints g) : Set P) := by
    rw [← hpts]
    have hne : ((pts S).filter fun x => cE ∈ colsAt S x).Nonempty :=
      Finset.card_pos.mp (show 0 < num S cE by omega)
    exact convexHull_mono (fun x hx => (Finset.mem_filter.mp hx).1)
      (ThreeColourGeometry.centre_mem_hull hne)
  rw [dirty_out_lumi hline hr]
  change (lumiN S (g.pos i) (g.lt i) b).2 ∈ _
  unfold lumiN
  dsimp only
  simp only [ite_eq_right (dirty_not_single hm (by decide : cM ≠ cS)),
    ite_eq_right (dirty_not_pair hm (by decide : cM ≠ cS) (by decide : cM ≠ cE)),
    ite_eq_right (dirty_not_single hm (by decide : cM ≠ cE))]
  split_ifs <;> first | exact hp | exact hmid | exact hE (by tauto)

private theorem dirty_hull_of_look {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P}
    (hr : NRun g tr out ev) (t : ℕ)
    (hdest : ∀ i b r, Out4 (eventSupport (g t)) ((g t).pos i) ((g t).lt i) b r →
      r.2 ∈ convexHull ℝ (↑(eventPoints (g t)) : Set P)) :
    let C := convexHull ℝ (↑(eventPoints (g t) ∪ Finset.univ.image (eventStop (g t))) : Set P)
    ∀ i, (g (t + 1)).pos i ∈ C ∧ eventStop (g (t + 1)) i ∈ C := by
  classical
  let C := convexHull ℝ (↑(eventPoints (g t) ∪ Finset.univ.image (eventStop (g t))) : Set P)
  have hpos (i : Fin n) : (g t).pos i ∈ C :=
    subset_convexHull ℝ _ (Finset.mem_union_left _ (dirty_point_mem (g t) i))
  have hstop (i : Fin n) : eventStop (g t) i ∈ C :=
    subset_convexHull ℝ _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))
  have hseg : ∀ {x y}, x ∈ C → y ∈ C → segment ℝ x y ⊆ C :=
    fun hx hy => (convex_convexHull ℝ _).segment_subset hx hy
  change ∀ i, (g (t + 1)).pos i ∈ C ∧ eventStop (g (t + 1)) i ∈ C
  rw [hr.step t]
  cases he : ev t with
  | idle => exact fun i => ⟨hpos i, hstop i⟩
  | look j =>
    rcases hp : (g t).ph j with _ | ⟨τ, cf, r⟩ | y <;> simp only [eventStep, hp]
    · intro i
      refine ⟨hpos i, ?_⟩
      by_cases hij : i = j
      · subst i
        obtain ⟨b, hbr⟩ := hr.legalLook t j he hp
        have hd : (out t j).2 ∈ C := convexHull_mono
          (fun _ hx => Finset.mem_union_left _ hx) (hdest j b _ hbr)
        simpa [eventStop, eventSnap] using
          hseg (hpos j) hd (stopPoint_mem_segment ((g t).pos j) (out t j).2 (tr t j) 1)
      · simpa [eventStop, Function.update_of_ne hij] using hstop i
    · exact fun i => ⟨hpos i, hstop i⟩
    · exact fun i => ⟨hpos i, hstop i⟩
  | compute j =>
    rcases hp : (g t).ph j with _ | ⟨τ, cf, r⟩ | y <;> simp only [eventStep, hp]
    · exact fun i => ⟨hpos i, hstop i⟩
    · intro i
      refine ⟨hpos i, ?_⟩
      by_cases hij : i = j
      · subst i
        simpa [eventStop, hp] using hstop j
      · simpa [eventStop, Function.update_of_ne hij] using hstop i
    · exact fun i => ⟨hpos i, hstop i⟩
  | progress j q =>
    rcases hp : (g t).ph j with _ | ⟨τ, cf, r⟩ | y <;> simp only [eventStep, hp]
    · exact fun i => ⟨hpos i, hstop i⟩
    · exact fun i => ⟨hpos i, hstop i⟩
    · split_ifs with hq
      · intro i
        by_cases hij : i = j
        · subst i
          have hy : y ∈ C := by simpa [eventStop, hp] using hstop j
          simpa [eventStop, hp] using And.intro (hseg (hpos j) hy hq) hy
        · simpa [eventStop, Function.update_of_ne hij] using And.intro (hpos i) (hstop i)
      · exact fun i => ⟨hpos i, hstop i⟩
  | arrive j =>
    rcases hp : (g t).ph j with _ | ⟨τ, cf, r⟩ | y <;> simp only [eventStep, hp]
    · exact fun i => ⟨hpos i, hstop i⟩
    · exact fun i => ⟨hpos i, hstop i⟩
    · intro i
      by_cases hij : i = j
      · subst i
        have hy : y ∈ C := by simpa [eventStop, hp] using hstop j
        simpa [eventStop] using And.intro hy hy
      · simpa [eventStop, Function.update_of_ne hij] using And.intro (hpos i) (hstop i)

private theorem dirty_col_hull_subset {A B : Finset P} (hA : Col A)
    (hB : (B : Set P) ⊆ convexHull ℝ (A : Set P)) : Col B := by
  obtain ⟨u, hu, k, hk⟩ := exit_col_line hA
  have hconv : Convex ℝ {z | Nakai.cross u z = k} := by
    rw [convex_iff_segment_subset]
    intro x hx y hy z hz
    obtain ⟨a, b, -, -, hab, hz⟩ := exit_cross_seg u hz
    change Nakai.cross u x = k at hx
    change Nakai.cross u y = k at hy
    change Nakai.cross u z = k
    rw [hz, hx, hy, ← add_mul, hab, one_mul]
  exact exit_line_col hu (fun z hz => convexHull_min hk hconv (hB hz))


private theorem dirty_in_se {c : Fin 3} (h : c = cS ∨ c = cE) : c ≠ cM := by
  rcases h with rfl | rfl <;> decide

private theorem dirty_s_look_rule {n : ℕ} {g : NState n} {i : Fin n} {b : Bool}
    {r : Fin 3 × P} (hline : OnOneLine g) (hM : ∃ j, g.lt j = cM)
    (hS : ∃ j, g.lt j = cS)
    (hE : (∃ j, g.lt j = cE) → ∃ q, ∀ j, g.lt j = cS ∨ g.lt j = cE → g.pos j = q)
    (hr : Out4 (eventSupport g) (g.pos i) (g.lt i) b r) :
    (g.lt i = cS ∧ r.1 = cM ∧ (r.2 = g.pos i ∨ r.2 = mid (eventSupport g))) ∨
    (g.lt i = cS ∧ r.1 = cE ∧ r.2 = g.pos i ∧
      ∀ j, g.lt j = cS ∨ g.lt j = cE → g.pos j = g.pos i) ∨
    (g.lt i ≠ cS ∧ r = (g.lt i, g.pos i)) := by
  classical
  let S := eventSupport g
  have hsm : cS ∈ colset S := (dirty_col_mem g).2 hS
  have hmm : cM ∈ colset S := (dirty_col_mem g).2 hM
  have hpt (j : Fin n) : g.pos j ∈ pts S := by
    rw [dirty_points]
    exact dirty_point_mem g j
  have hat (j : Fin n) {c : Fin 3} (hj : g.lt j = c) : c ∈ colsAt S (g.pos j) :=
    (dirty_at g).2 ⟨j, rfl, hj⟩
  have heq := dirty_out_lumi hline hr
  change r = lumiN S (g.pos i) (g.lt i) b at heq
  unfold lumiN at heq
  dsimp only at heq
  rw [ite_eq_right (dirty_not_single hmm (by decide : cM ≠ cS))] at heq
  by_cases he : ∃ j, g.lt j = cE
  · have hem : cE ∈ colset S := (dirty_col_mem g).2 he
    simp only [ite_eq_right (dirty_not_pair hem (by decide : cE ≠ cS) (by decide : cE ≠ cM)),
      ite_eq_right (dirty_not_pair hmm (by decide : cM ≠ cS) (by decide : cM ≠ cE)),
      ite_eq_right (dirty_not_single hsm (by decide : cS ≠ cM)),
      ite_eq_right (dirty_not_pair hsm (by decide : cS ≠ cM) (by decide : cS ≠ cE)),
      ite_eq_right (dirty_not_single hsm (by decide : cS ≠ cE))] at heq
    obtain ⟨q, hq⟩ := hE he
    have hsingle : ((pts S).filter fun x => cS ∈ colsAt S x ∨ cE ∈ colsAt S x) = {q} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨-, hc | hc⟩
        · obtain ⟨j, rfl, hj⟩ := (dirty_at g).1 hc
          exact hq j (Or.inl hj)
        · obtain ⟨j, rfl, hj⟩ := (dirty_at g).1 hc
          exact hq j (Or.inr hj)
      · rintro rfl
        obtain ⟨j, hj⟩ := hS
        rw [← hq j (Or.inl hj)]
        exact ⟨hpt j, Or.inl (hat j hj)⟩
    by_cases hi : g.lt i = cS
    · simp [hsingle, hi] at heq
      exact Or.inr (Or.inl ⟨hi, congrArg Prod.fst heq, congrArg Prod.snd heq,
        fun j hj => (hq j hj).trans (hq i (Or.inl hi)).symm⟩)
    · exact Or.inr (Or.inr ⟨hi, by simpa [hi] using heq⟩)
  · have hcols : colset S = {cS, cM} := by
      ext c
      have ht : c = cS ∨ c = cM ∨ c = cE := by fin_cases c <;> decide
      rcases ht with rfl | rfl | rfl
      · exact iff_of_true hsm (Finset.mem_insert_self _ _)
      · exact iff_of_true hmm (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact iff_of_false (fun hc => he ((dirty_col_mem g).1 hc)) (by decide)
    rw [ite_eq_left hcols] at heq
    by_cases hi : g.lt i = cS
    · let A := (pts S).filter fun x => cS ∈ colsAt S x
      have hmem (j : Fin n) (hj : g.lt j = cS) : g.pos j ∈ A :=
        Finset.mem_filter.mpr ⟨hpt j, hat j hj⟩
      have hpos : 0 < num S cS := Finset.card_pos.mpr ⟨_, hmem i hi⟩
      by_cases hnum : num S cS = 1
      · have hr' : r = (cE, g.pos i) := by simpa [hnum, hi] using heq
        refine Or.inr (Or.inl ⟨hi, congrArg Prod.fst hr', congrArg Prod.snd hr', ?_⟩)
        intro j hj
        rcases hj with hj | hj
        · have hs : A.card ≤ 1 := by change num S cS ≤ 1; omega
          exact Finset.card_le_one.mp hs _ (hmem j hj) _ (hmem i hi)
        · exact (he ⟨j, hj⟩).elim
      · have htwo : 2 ≤ num S cS := by omega
        simp only [ite_eq_right hnum, hi, and_true, htwo, ite_true] at heq
        split at heq
        · exact Or.inl ⟨hi, congrArg Prod.fst heq, Or.inr (congrArg Prod.snd heq)⟩
        · exact Or.inl ⟨hi, congrArg Prod.fst heq, Or.inl (congrArg Prod.snd heq)⟩
    · refine Or.inr (Or.inr ⟨hi, ?_⟩)
      simpa [hi] using heq


/-- The invariants while S is present and immediately after the last S changes. -/
structure DirtySStage {n : ℕ} (g : NState n) : Prop where
  someM : ∃ i, g.lt i = cM
  coincident : (∃ i, g.lt i = cS) → (∃ i, g.lt i = cE) →
    ∃ q, ∀ i, g.lt i = cS ∨ g.lt i = cE → g.pos i = q
  moving : ∀ i y, g.ph i = .moving y → g.lt i = cM ∨ y = g.pos i
  looked : ∀ i τ cf r, g.ph i = .looked τ cf r →
    cf i = (g.pos i, g.lt i) ∧
      (r = (g.lt i, g.pos i) ∨
       (g.lt i = cS ∧ r.1 = cM) ∨
       (g.lt i = cS ∧ r.1 = cE ∧ r.2 = g.pos i ∧
        ∀ j, g.lt j = cS ∨ g.lt j = cE → g.pos j = g.pos i))

private theorem dirty_stop_self (x : P) (τ : ℝ) : stopPoint x x τ 1 = x := by
  simpa using stopPoint_mem_segment x x τ 1

private theorem dirty_s_compute {n : ℕ} {g : NState n} (h : DirtySStage g)
    {i : Fin n} {τ : ℝ} {cf : Fin n → P × Fin 3} {r : Fin 3 × P}
    (hi : g.ph i = .looked τ cf r) :
    let g' : NState n :=
      { g with lt := Function.update g.lt i r.1
               ph := Function.update g.ph i (.moving (stopPoint (cf i).1 r.2 τ 1)) }
    DirtySStage g' ∧ ∀ j, g'.lt j = cS → g.lt j = cS := by
  classical
  let g' : NState n :=
    { g with lt := Function.update g.lt i r.1
             ph := Function.update g.ph i (.moving (stopPoint (cf i).1 r.2 τ 1)) }
  change DirtySStage g' ∧ ∀ j, g'.lt j = cS → g.lt j = cS
  obtain ⟨hsnap, hres⟩ := h.looked i τ cf r hi
  have hold (c : Fin 3) (j : Fin n) (hj : g.lt j = c) (hns : c ≠ cS) :
      g'.lt j = c := by
    by_cases hji : j = i
    · subst j
      rcases hres with hr | hr | hr
      · simpa [g'] using (congrArg Prod.fst hr).trans hj
      · exact (hns (hj.symm.trans hr.1)).elim
      · exact (hns (hj.symm.trans hr.1)).elim
    · simpa [g', Function.update_of_ne hji] using hj
  have hmono (j : Fin n) (hj : g'.lt j = cS) : g.lt j = cS := by
    by_cases hji : j = i
    · subst j
      have hr : r.1 = cS := by simpa [g'] using hj
      rcases hres with heq | hc | hc
      · exact (congrArg Prod.fst heq).symm.trans hr
      · exact hc.1
      · exact hc.1
    · simpa [g', Function.update_of_ne hji] using hj
  have hE (j : Fin n) (hj : g'.lt j = cE) :
      g.lt j = cE ∨ (g.lt j = cS ∧ ∀ k, g.lt k = cS ∨ g.lt k = cE → g.pos k = g.pos j) := by
    by_cases hji : j = i
    · subst j
      have hr : r.1 = cE := by simpa [g'] using hj
      rcases hres with heq | hc | hc
      · exact Or.inl ((congrArg Prod.fst heq).symm.trans hr)
      · exact False.elim ((by decide : cM ≠ cE) (hc.2.symm.trans hr))
      · exact Or.inr ⟨hc.1, hc.2.2.2⟩
    · exact Or.inl (by simpa [g', Function.update_of_ne hji] using hj)
  have hse (j : Fin n) (hj : g'.lt j = cS ∨ g'.lt j = cE) : g.lt j = cS ∨ g.lt j = cE := by
    rcases hj with hj | hj
    · exact Or.inl (hmono j hj)
    · rcases hE j hj with he | hs
      · exact Or.inr he
      · exact Or.inl hs.1
  have hstop : r.1 = cM ∨ stopPoint (cf i).1 r.2 τ 1 = g.pos i := by
    rcases hres with heq | hm | he
    · right
      rw [congrArg Prod.fst hsnap, congrArg Prod.snd heq, dirty_stop_self]
    · exact Or.inl hm.2
    · right
      rw [congrArg Prod.fst hsnap, he.2.2.1, dirty_stop_self]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, hmono⟩
  · obtain ⟨j, hj⟩ := h.someM
    exact ⟨j, hold cM j hj (by decide)⟩
  · rintro ⟨j, hj⟩ ⟨k, hk⟩
    rcases hE k hk with he | ⟨-, hgroup⟩
    · obtain ⟨q, hq⟩ := h.coincident ⟨j, hmono j hj⟩ ⟨k, he⟩
      exact ⟨q, fun a ha => hq a (hse a ha)⟩
    · exact ⟨g.pos k, fun a ha => hgroup a (hse a ha)⟩
  · intro j y hy
    by_cases hji : j = i
    · subst j
      have hy' : stopPoint (cf i).1 r.2 τ 1 = y := by simpa [g'] using hy
      simpa [g', hy'] using hstop
    · have hy' : g.ph j = .moving y := by simpa [g', Function.update_of_ne hji] using hy
      simpa [g', Function.update_of_ne hji] using h.moving j y hy'
  · intro j τ' cf' r' hj
    have hji : j ≠ i := by
      intro he
      subst j
      simp [g'] at hj
    have hj' : g.ph j = .looked τ' cf' r' := by
      simpa [g', Function.update_of_ne hji] using hj
    obtain ⟨hp, he | hm | hs⟩ := h.looked j τ' cf' r' hj'
    · exact ⟨by simpa [g', Function.update_of_ne hji] using hp,
        Or.inl (by simpa [g', Function.update_of_ne hji] using he)⟩
    · exact ⟨by simpa [g', Function.update_of_ne hji] using hp,
        Or.inr (Or.inl ⟨by simpa [g', Function.update_of_ne hji] using hm.1, hm.2⟩)⟩
    · exact ⟨by simpa [g', Function.update_of_ne hji] using hp, Or.inr (Or.inr
        ⟨by simpa [g', Function.update_of_ne hji] using hs.1, hs.2.1, hs.2.2.1,
          fun k hk => hs.2.2.2 k (hse k hk)⟩)⟩

private theorem dirty_s_motion {n : ℕ} {g g' : NState n} (h : DirtySStage g)
    {i : Fin n} {y q : P} (hi : g.ph i = .moving y) (hq : q ∈ segment ℝ (g.pos i) y)
    (hlt : g'.lt = g.lt) (hpos : g'.pos = Function.update g.pos i q)
    (hph : ∀ j, j ≠ i → g'.ph j = g.ph j)
    (hactor : g'.ph i = .moving y ∨ g'.ph i = .idle) :
    DirtySStage g' := by
  have hstill (j : Fin n) (hj : g.lt j ≠ cM) : g'.pos j = g.pos j := by
    by_cases hji : j = i
    · subst j
      have hy := (h.moving i y hi).resolve_left hj
      rw [hy] at hq
      simpa [hpos] using hq
    · simp [hpos, Function.update_of_ne hji]
  refine ⟨by rw [hlt]; exact h.someM, ?_, ?_, ?_⟩
  · rw [hlt]
    intro hs he
    obtain ⟨p, hp⟩ := h.coincident hs he
    exact ⟨p, fun j hj => (hstill j (dirty_in_se hj)).trans (hp j hj)⟩
  · intro j z hj
    rw [hlt]
    by_cases hji : j = i
    · subst j
      have hz : z = y := by
        rcases hactor with hm | ha
        · exact NPhase.moving.inj (hj.symm.trans hm)
        · cases hj.symm.trans ha
      subst z
      rcases h.moving i y hi with hm | hy
      · exact Or.inl hm
      · right
        have hq' : q = g.pos i := by simpa [hy] using hq
        simpa [hpos, hq'] using hy
    · have hm := h.moving j z ((hph j hji).symm.trans hj)
      simpa [hpos, Function.update_of_ne hji] using hm
  · intro j τ cf r hj
    have hji : j ≠ i := by
      intro he
      subst j
      rcases hactor with hm | ha
      · cases hj.symm.trans hm
      · cases hj.symm.trans ha
    have hpj : g'.pos j = g.pos j := by simp [hpos, Function.update_of_ne hji]
    rw [hlt, hpj]
    obtain ⟨hs, hres⟩ := h.looked j τ cf r ((hph j hji).symm.trans hj)
    refine ⟨hs, ?_⟩
    rcases hres with he | hm | he
    · exact Or.inl he
    · exact Or.inr (Or.inl hm)
    · exact Or.inr (Or.inr ⟨he.1, he.2.1, he.2.2.1,
        fun k hk => (hstill k (dirty_in_se hk)).trans (he.2.2.2 k hk)⟩)

private theorem dirty_s_stage_step {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev)
    (t : ℕ) (h : DirtySStage (g t))
    (hlook : ∀ i b r, Out4 (eventSupport (g t)) ((g t).pos i) ((g t).lt i) b r →
      (((g t).lt i = cS ∧ r.1 = cM ∧ (r.2 = (g t).pos i ∨ r.2 = mid (eventSupport (g t)))) ∨
       ((g t).lt i = cS ∧ r.1 = cE ∧ r.2 = (g t).pos i ∧
        ∀ j, (g t).lt j = cS ∨ (g t).lt j = cE → (g t).pos j = (g t).pos i) ∨
       ((g t).lt i ≠ cS ∧ r = ((g t).lt i, (g t).pos i)))) :
    DirtySStage (g (t + 1)) ∧ ∀ i, (g (t + 1)).lt i = cS → (g t).lt i = cS := by
  classical
  have same : DirtySStage (g t) ∧ ∀ i, (g t).lt i = cS → (g t).lt i = cS :=
    ⟨h, fun _ hi => hi⟩
  rw [hr.step t]
  cases he : ev t with
  | idle => exact same
  | look i =>
    rcases hp : (g t).ph i with _ | ⟨τ, cf, r⟩ | y <;> simp only [eventStep, hp]
    · obtain ⟨b, hb⟩ := hr.legalLook t i he hp
      refine ⟨⟨h.someM, h.coincident, ?_, ?_⟩, same.2⟩
      · intro j y hj
        by_cases hji : j = i
        · subst j
          simp at hj
        · exact h.moving j y (by simpa [Function.update_of_ne hji] using hj)
      · intro j τ cf r hj
        by_cases hji : j = i
        · subst j
          simp only [Function.update_self, NPhase.looked.injEq] at hj
          rcases hj with ⟨rfl, rfl, rfl⟩
          refine ⟨rfl, ?_⟩
          rcases hlook i b _ hb with hs | he | hn
          · exact Or.inr (Or.inl ⟨hs.1, hs.2.1⟩)
          · exact Or.inr (Or.inr he)
          · exact Or.inl hn.2
        · exact h.looked j τ cf r (by simpa [Function.update_of_ne hji] using hj)
    · exact same
    · exact same
  | compute i =>
    rcases hp : (g t).ph i with _ | ⟨τ, cf, r⟩ | y <;> simp only [eventStep, hp]
    · exact same
    · exact dirty_s_compute h hp
    · exact same
  | progress i q =>
    rcases hp : (g t).ph i with _ | ⟨τ, cf, r⟩ | y <;> simp only [eventStep, hp]
    · exact same
    · exact same
    · split_ifs with hq
      · exact ⟨dirty_s_motion h hp hq rfl rfl (fun _ _ => rfl) (Or.inl hp), same.2⟩
      · exact same
  | arrive i =>
    rcases hp : (g t).ph i with _ | ⟨τ, cf, r⟩ | y <;> simp only [eventStep, hp]
    · exact same
    · exact same
    · exact ⟨dirty_s_motion h hp (right_mem_segment ℝ _ _) rfl rfl
        (fun j hj => by simp [Function.update_of_ne hj]) (Or.inr (Function.update_self _ _ _)), same.2⟩


/-- After an arrival, a robot retaining S is idle or has a fresh Look that will clear S. -/
def DirtyFresh {n : ℕ} (g : NState n) (i : Fin n) : Prop :=
  match g.ph i with
  | .idle => True
  | .looked _ _ r => r.1 ≠ cS
  | .moving _ => False

private theorem dirty_fresh_step {n : ℕ} {g : NState n} {tr : Fin n → ℝ}
    {out : Fin n → Fin 3 × P} {ev : Ev n P} {i : Fin n}
    (h : DirtyFresh g i) (hs : (eventStep g tr out ev).lt i = cS)
    (hf : ev = .look i → g.ph i = .idle → (out i).1 ≠ cS) :
    DirtyFresh (eventStep g tr out ev) i := by
  classical
  cases ev with
  | idle => exact h
  | look j =>
    by_cases hij : i = j
    · subst j
      rcases hp : g.ph i with _ | ⟨τ, cf, r⟩ | y <;> simp [DirtyFresh, eventStep, hp] at h ⊢
      · exact hf rfl hp
      · exact h
    · rcases hp : g.ph j with _ | ⟨τ, cf, r⟩ | y <;>
        simpa [DirtyFresh, eventStep, hp, Function.update_of_ne hij] using h
  | compute j =>
    by_cases hij : i = j
    · subst j
      rcases hp : g.ph i with _ | ⟨τ, cf, r⟩ | y <;> simp [DirtyFresh, eventStep, hp] at h hs ⊢
      exact h hs
    · rcases hp : g.ph j with _ | ⟨τ, cf, r⟩ | y <;>
        simpa [DirtyFresh, eventStep, hp, Function.update_of_ne hij] using h
  | progress j q =>
    rcases hp : g.ph j with _ | ⟨τ, cf, r⟩ | y <;> simp only [eventStep, hp]
    · exact h
    · exact h
    · split_ifs <;> exact h
  | arrive j =>
    by_cases hij : i = j
    · subst j
      rcases hp : g.ph i with _ | ⟨τ, cf, r⟩ | y <;> simp [DirtyFresh, eventStep, hp] at h ⊢
      exact h
    · rcases hp : g.ph j with _ | ⟨τ, cf, r⟩ | y <;>
        simpa [DirtyFresh, eventStep, hp, Function.update_of_ne hij] using h

private theorem dirty_s_fair_clear {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) (T : ℕ)
    (hmono : ∀ t ≥ T, ∀ i, (g (t + 1)).lt i = cS → (g t).lt i = cS)
    (hfresh : ∀ t ≥ T, ∀ i, ev t = .look i → (g t).ph i = .idle →
      (g t).lt i = cS → (out t i).1 ≠ cS) :
    ∃ U ≥ T, ∀ i, (g U).lt i ≠ cS := by
  classical
  have leaves (i : Fin n) : ∃ u ≥ T, (g u).lt i ≠ cS := by
    obtain ⟨a, ha, hEa, y, hy⟩ := hr.fair i T
    let s := a + 1
    have hs : T ≤ s := by omega
    have hidle : (g s).ph i = .idle := by
      dsimp [s]
      rw [hr.step a, hEa]
      simp [eventStep, hy]
    have hready (k : ℕ) : (g (s + k)).lt i = cS → DirtyFresh (g (s + k)) i := by
      induction k with
      | zero =>
        intro _
        simp [DirtyFresh, hidle]
      | succ k ih =>
        intro hn
        have htk : T ≤ s + k := by omega
        have hc := hmono (s + k) htk i hn
        change (g (s + k + 1)).lt i = cS at hn
        change DirtyFresh (g (s + k + 1)) i
        rw [hr.step (s + k)] at hn ⊢
        exact dirty_fresh_step (ih hc) hn (fun he hp => hfresh (s + k) htk i he hp hc)
    obtain ⟨b, hb, -, z, hz⟩ := hr.fair i s
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hb
    exact ⟨s + k, by omega, fun hc => by simpa [DirtyFresh, hz] using hready k hc⟩
  choose deadline htime hclear using leaves
  let U := max T (Finset.univ.sup deadline)
  refine ⟨U, le_max_left _ _, ?_⟩
  intro i hu
  have hle : deadline i ≤ U :=
    (Finset.le_sup (s := Finset.univ) (f := deadline) (Finset.mem_univ i)).trans (le_max_right _ _)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  have hback (j : ℕ) : (g (deadline i + j)).lt i = cS → (g (deadline i)).lt i = cS := by
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      exact ih (hmono (deadline i + j) (by have := htime i; omega) i hj)
  exact hclear i (hback k (hk ▸ hu))


theorem dirty_line_step_hull {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P}
    (hr : NRun g tr out ev) (t : ℕ)
    (hline : OnOneLine (g t)) (hM : ∃ i, (g t).lt i = cM) :
    let C := convexHull ℝ (↑(eventPoints (g t) ∪ Finset.univ.image (eventStop (g t))) : Set P)
    ∀ i, (g (t + 1)).pos i ∈ C ∧ eventStop (g (t + 1)) i ∈ C := by
  exact dirty_hull_of_look hr t (fun _ _ _ => dirty_look_dest_hull hline hM)

theorem dirty_line_step {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P}
    (hr : NRun g tr out ev) (t : ℕ)
    (hline : OnOneLine (g t)) (hM : ∃ i, (g t).lt i = cM) :
    OnOneLine (g (t + 1)) := by
  apply dirty_col_hull_subset hline
  intro x hx
  rcases Finset.mem_union.mp hx with hp | hs
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
    exact (dirty_line_step_hull hr t hline hM i).1
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hs
    exact (dirty_line_step_hull hr t hline hM i).2

theorem dirty_line_clear_s {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P}
    (hr : NRun g tr out ev) (T : ℕ) (hline : OnOneLine (g T))
    (hdirty : DirtyColours (g T))
    (lineStep : ∀ t, OnOneLine (g t) → (∃ i, (g t).lt i = cM) →
      OnOneLine (g (t + 1))) :
    ∃ U ≥ T, OnOneLine (g U) ∧ DirtyColours (g U) ∧ (∀ i, (g U).lt i ≠ cS) := by
  classical
  by_cases hfirst : ∃ i, (g T).lt i = cS
  · have initial : DirtySStage (g T) := by
      refine ⟨hdirty.someM, ?_, hdirty.moving, ?_⟩
      · rintro ⟨i, hi⟩ ⟨j, hj⟩
        exact (hdirty.noMixedSE.elim (fun he => he j hj) (fun hs => hs i hi)).elim
      · intro i τ cf r hp
        obtain ⟨hc, he | hm⟩ := hdirty.looked i τ cf r hp
        · rcases he.2 with heq | hclear
          · exact ⟨hc, Or.inl (Prod.ext heq he.1)⟩
          · obtain ⟨j, hj⟩ := hfirst
            exact (hclear.2.2 j hj).elim
        · exact ⟨hc, Or.inr (Or.inl hm)⟩
    have advance (k : ℕ) (hs : ∀ j < k, ∃ i, (g (T + j)).lt i = cS) :
        OnOneLine (g (T + k)) ∧ DirtySStage (g (T + k)) := by
      induction k with
      | zero => exact ⟨hline, initial⟩
      | succ k ih =>
        obtain ⟨hl, hd⟩ := ih (fun j hj => hs j (Nat.lt_trans hj (Nat.lt_succ_self k)))
        have hk := hs k (Nat.lt_succ_self k)
        exact ⟨lineStep (T + k) hl hd.someM,
          (dirty_s_stage_step hr (T + k) hd
            (fun _ _ _ => dirty_s_look_rule hl hd.someM hk (hd.coincident hk))).1⟩
    have finish : ∃ k : ℕ, ∀ i, (g (T + k)).lt i ≠ cS := by
      by_contra hn
      have always (k : ℕ) : ∃ i, (g (T + k)).lt i = cS := by
        by_contra hs
        exact hn ⟨k, fun i hi => hs ⟨i, hi⟩⟩
      have current (t : ℕ) (ht : T ≤ t) :
          OnOneLine (g t) ∧ DirtySStage (g t) ∧ ∃ i, (g t).lt i = cS := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
        obtain ⟨hl, hd⟩ := advance k (fun j _ => always j)
        exact ⟨hl, hd, always k⟩
      have classify (t : ℕ) (ht : T ≤ t) (i : Fin n) (b : Bool) (r : Fin 3 × P)
          (hlook : Out4 (eventSupport (g t)) ((g t).pos i) ((g t).lt i) b r) :=
        let ⟨hl, hd, hs⟩ := current t ht
        dirty_s_look_rule hl hd.someM hs (hd.coincident hs) hlook
      obtain ⟨U, hU, hno⟩ := dirty_s_fair_clear hr T
        (fun t ht => (dirty_s_stage_step hr t (current t ht).2.1 (classify t ht)).2)
        (by
          intro t ht i he hp hi
          obtain ⟨b, hb⟩ := hr.legalLook t i he hp
          rcases classify t ht i b (out t i) hb with hm | he | hne
          · rw [hm.2.1]; decide
          · rw [he.2.1]; decide
          · exact (hne.1 hi).elim)
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hU
      exact hn ⟨k, hno⟩
    let k := Nat.find finish
    have hprior (j : ℕ) (hj : j < k) : ∃ i, (g (T + j)).lt i = cS := by
      by_contra hn
      exact (Nat.not_lt_of_ge (Nat.find_min' finish (fun i hi => hn ⟨i, hi⟩))) hj
    obtain ⟨hl, hd⟩ := advance k hprior
    have hno : ∀ i, (g (T + k)).lt i ≠ cS := Nat.find_spec finish
    refine ⟨T + k, by omega, hl, ⟨hd.someM, Or.inr hno, hd.moving, ?_⟩, hno⟩
    intro i τ cf r hp
    obtain ⟨hc, he | hm | hs⟩ := hd.looked i τ cf r hp
    · exact ⟨hc, Or.inl ⟨congrArg Prod.snd he, Or.inl (congrArg Prod.fst he)⟩⟩
    · exact (hno i hm.1).elim
    · exact (hno i hs.1).elim
  · exact ⟨T, le_rfl, hline, hdirty, fun i hi => hfirst ⟨i, hi⟩⟩

end MobilityMatters.Survey.Gathering.NakaiN

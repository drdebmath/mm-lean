module

public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventCore
public import MobilityMatters.Survey.Gathering.Shared.DupDmeLookedUntil

@[expose] public section

/-!
# Resolve M/E and capture its common target

| Source | Lean name | Status |
| --- | --- | --- |
| Nakai et al. (2021), Lemmas 22–24, pp. 29–31 | `dirty_line_me_tail` | PROVED |
| Nakai et al. (2021), Lemmas 22–24, pp. 29–31 | `dirty_line_capture` | PROVED |

`dirty_line_me_tail`: while some robot shows M, the run keeps the per-robot trace invariant
`dmeMEI` (no S, only M robots travel, a held Look keeps or turns E in place, an E robot stays
E). The E robots are frozen; their set is monotone, so it stabilises at a maximal set. After
that, a fresh M Look that turns E would add a new E robot (fairness forces its Compute), so it
cannot happen; this forces exactly one E point `q`, and every successful Look targets `q`.

`dirty_line_capture`: the queued stop `eventStop` changes only at a successful Look, and from
`T` on each such Look moves it at least one unit toward `q` (cutoff one) or onto `q`. Fairness
gives infinitely many Looks, so the stop reaches `q`; after the next arrival the robot rests at
`q` and stays there. The maximum over robots gives the gathered time.
-/

namespace MobilityMatters.Survey.Gathering.NakaiN

open Classical MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Gathering.Models
open Nakai (cS cM cE)

theorem dme_stop_self (p : P) (τ : ℝ) : stopPoint p p τ 1 = p := by
  unfold stopPoint; split_ifs <;> simp

theorem dme_seg_dist {p g s : P} (h : s ∈ segment ℝ p g) :
    dist p s + dist s g = dist p g := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := h
  have e1 : p - (a • p + b • g) = b • (p - g) := by
    rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]; abel
  have e2 : (a • p + b • g) - g = a • (p - g) := by
    rw [show b = 1 - a by linarith, sub_smul, one_smul, smul_sub]; abel
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, e1, e2, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb, ← add_mul,
    add_comm b a, hab, one_mul]

theorem dme_stop_dist (p g : P) (τ : ℝ) :
    stopPoint p g τ 1 = g ∨ dist (stopPoint p g τ 1) g + 1 ≤ dist p g := by
  rcases stopPoint_reaches_or_far p g τ 1 with h | h
  · exact Or.inl h
  · right
    have := dme_seg_dist (stopPoint_mem_segment p g τ 1)
    linarith

theorem dme_col3 (c : Fin 3) (h1 : c ≠ cS) (h2 : c ≠ cM) : c = cE := by
  revert h1 h2; revert c; decide

theorem dme_col3' (c : Fin 3) (h1 : c ≠ cS) (h2 : c ≠ cE) : c = cM := by
  revert h1 h2; revert c; decide

theorem dme_ME : cM ≠ cE := by decide
theorem dme_SE : cS ≠ cE := by decide

theorem dme_col_of_line {n : ℕ} {g : NState n} (h : OnOneLine g) : Col (eventPoints g) :=
  fun a ha b hb c hc => h a (Finset.mem_union_left _ ha) b (Finset.mem_union_left _ hb) c
    (Finset.mem_union_left _ hc)

theorem dme_pts {n : ℕ} (g : NState n) : pts (eventSupport g) = eventPoints g := by
  ext x; simp [pts, eventSupport, eventPoints, eventSnap]

theorem dme_colset {n : ℕ} (g : NState n) : colset (eventSupport g) = Finset.univ.image g.lt := by
  ext c; simp [colset, eventSupport, eventSnap]

theorem dme_mem_colsAt {n : ℕ} (g : NState n) (x : P) (c : Fin 3) :
    c ∈ colsAt (eventSupport g) x ↔ ∃ i, g.pos i = x ∧ g.lt i = c := by
  simp [colsAt, eventSupport, eventSnap]

/-- The points occupied by E robots. -/
noncomputable def dmeEPts {n : ℕ} (g : NState n) : Finset P :=
  (Finset.univ.filter fun i => g.lt i = cE).image g.pos

theorem dme_Efilter {n : ℕ} (g : NState n) :
    (pts (eventSupport g)).filter (fun x => cE ∈ colsAt (eventSupport g) x) = dmeEPts g := by
  ext x
  simp only [Finset.mem_filter, dme_pts, dme_mem_colsAt, eventPoints, dmeEPts, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨_, i, hi, hc⟩; exact ⟨i, hc, hi⟩
  · rintro ⟨i, hc, hi⟩; exact ⟨⟨i, hi⟩, i, hi, hc⟩

/-- A successful Look while every light is M or E, some M, on a line. -/
theorem dme_look_out {n : ℕ} (g : NState n) (i : Fin n) (b : Bool) (r : Fin 3 × P)
    (hcol : Col (eventPoints g)) (hnoS : ∀ j, g.lt j ≠ cS) (hM : ∃ j, g.lt j = cM)
    (h : Out4 (eventSupport g) (g.pos i) (g.lt i) b r) :
    r.1 ≠ cS ∧ (r.1 = cE → r.2 = g.pos i) ∧ (g.lt i = cE → r.1 = cE) ∧
      (g.lt i = cM → r.1 ≠ cE → ∃ q, dmeEPts g = {q} ∧ r.2 = q) := by
  have hc' : Col (pts (eventSupport g)) := by rw [dme_pts]; exact hcol
  simp only [Out4, hc', ↓reduceIte] at h
  subst h
  have hoi : g.lt i = cM ∨ g.lt i = cE := by
    by_cases h : g.lt i = cM
    · exact Or.inl h
    · exact Or.inr (dme_col3 _ (hnoS i) h)
  by_cases hE : ∃ j, g.lt j = cE
  · have hcs : colset (eventSupport g) = {cM, cE} := by
      rw [dme_colset]; ext c
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨j, rfl⟩
        by_cases h : g.lt j = cM
        · exact Or.inl h
        · exact Or.inr (dme_col3 _ (hnoS j) h)
      · rintro (rfl | rfl)
        · exact hM
        · exact hE
    have hnum : num (eventSupport g) cE = (dmeEPts g).card := by unfold num; rw [dme_Efilter]
    have hpE : pE (eventSupport g) = MobilityMatters.Variants.Gathering.ThreeColourWitness.centre
        (dmeEPts g) := by unfold pE; rw [dme_Efilter]
    have n1 : ({cM, cE} : Finset (Fin 3)) ≠ {cS} := by decide
    have n2 : ({cM, cE} : Finset (Fin 3)) ≠ {cS, cM} := by decide
    have n3 : ({cM, cE} : Finset (Fin 3)) ≠ {cS, cE} := by decide
    have n4 : ({cM, cE} : Finset (Fin 3)) ≠ {cM} := by decide
    simp only [lumiN]
    rw [hcs]
    simp only [n1, n2, n3, n4, ↓reduceIte]
    rw [hnum, hpE]
    split_ifs with h1 h2 h3
    · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h1.1
      rw [hq, MobilityMatters.Variants.Gathering.ThreeColourWitness.centre_singleton]
      refine ⟨hnoS i, fun hE' => ?_, id, fun _ _ => ⟨q, rfl, rfl⟩⟩
      have : g.pos i ∈ dmeEPts g := Finset.mem_image.mpr ⟨i, by simpa using hE', rfl⟩
      rw [hq] at this
      exact (Finset.mem_singleton.mp this).symm
    · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h1.1
      rw [hq, MobilityMatters.Variants.Gathering.ThreeColourWitness.centre_singleton] at h2
      push Not at h2
      refine ⟨hnoS i, fun _ => rfl, id, fun _ _ => ⟨q, hq, h2⟩⟩
    · exact ⟨dme_SE.symm, fun _ => rfl, fun _ => rfl, fun _ h => absurd rfl h⟩
    · refine ⟨hnoS i, fun _ => rfl, id, fun h => absurd h h3⟩
  · push Not at hE
    have hcs : colset (eventSupport g) = {cM} := by
      rw [dme_colset]; ext c
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨j, rfl⟩
        exact dme_col3' _ (hnoS j) (hE j)
      · rintro rfl
        exact hM
    have n1 : ({cM} : Finset (Fin 3)) ≠ {cS} := by decide
    have n2 : ({cM} : Finset (Fin 3)) ≠ {cS, cM} := by decide
    have n3 : ({cM} : Finset (Fin 3)) ≠ {cS, cE} := by decide
    simp only [lumiN]
    rw [hcs]
    simp only [n1, n2, n3, ↓reduceIte]
    exact ⟨dme_SE.symm, fun _ => trivial, fun _ => trivial, fun _ h => absurd rfl h⟩

/-- The event concerns robot `i`. -/
def dmeEvAbout {n : ℕ} (e : Ev n P) (i : Fin n) : Prop :=
  dupEvAbout e i

theorem dme_other {n : ℕ} {G : NState n} {τs : Fin n → ℝ} {o : Fin n → Fin 3 × P} {e : Ev n P}
    {i : Fin n} (h : ¬ dmeEvAbout e i) :
    (eventStep G τs o e).pos i = G.pos i ∧ (eventStep G τs o e).lt i = G.lt i ∧
      (eventStep G τs o e).ph i = G.ph i :=
  dup_other h

theorem dme_idle_step {n : ℕ} {G : NState n} {τs : Fin n → ℝ} {o : Fin n → Fin 3 × P} {e : Ev n P}
    {i : Fin n} (h : G.ph i = .idle) (hne : e ≠ .look i) : (eventStep G τs o e).ph i = .idle :=
  dup_idle_step h hne

theorem dme_looked_step {n : ℕ} {G : NState n} {τs : Fin n → ℝ} {o : Fin n → Fin 3 × P} {e : Ev n P}
    {i : Fin n} {τ : ℝ} {cf : Fin n → P × Fin 3} {r : Fin 3 × P}
    (h : G.ph i = .looked τ cf r) (hne : e ≠ .compute i) :
    (eventStep G τs o e).ph i = .looked τ cf r :=
  dup_looked_step h hne

theorem dme_looked_until {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) (i : Fin n)
    (a : ℕ) {τ : ℝ} {cf : Fin n → P × Fin 3} {r : Fin 3 × P}
    (ha : (g a).ph i = .looked τ cf r) :
    ∃ s ≥ a, ev s = .compute i ∧ (g s).ph i = .looked τ cf r :=
  dup_looked_until hr i a ha

theorem dme_exists_look {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) (i : Fin n)
    (a : ℕ) : ∃ s ≥ a, ev s = .look i ∧ (g s).ph i = .idle :=
  dup_exists_look hr i a

/-- The per-robot trace invariant of the M/E phase. -/
def dmeMEI {n : ℕ} (g : NState n) (i : Fin n) : Prop :=
  g.lt i ≠ cS ∧ (∀ y, g.ph i = .moving y → g.lt i = cM ∨ y = g.pos i) ∧
    (∀ τ cf r, g.ph i = .looked τ cf r → (cf i).1 = g.pos i ∧ r.1 ≠ cS ∧
      (r.1 = cE → r.2 = g.pos i) ∧ (g.lt i = cE → r.1 = cE))

theorem dme_MEI_congr {n : ℕ} {g g' : NState n} {i : Fin n} (hp : g'.pos i = g.pos i)
    (hl : g'.lt i = g.lt i) (hph : g'.ph i = g.ph i) (h : dmeMEI g i) : dmeMEI g' i := by
  unfold dmeMEI; rw [hp, hl, hph]; exact h

theorem dme_init {n : ℕ} {g : NState n} (hdirty : DirtyColours g) (hnoS : ∀ i, g.lt i ≠ cS)
    (i : Fin n) : dmeMEI g i := by
  refine ⟨hnoS i, hdirty.moving i, fun τ cf r h => ?_⟩
  obtain ⟨hcf, hr⟩ := hdirty.looked i τ cf r h
  rw [hcf]
  rcases hr with ⟨hr2, hr1 | ⟨_, hr1, _⟩⟩ | ⟨hS, _⟩
  · exact ⟨rfl, by rw [hr1]; exact hnoS i, fun _ => hr2, fun h => hr1.trans h⟩
  · exact ⟨rfl, by rw [hr1]; exact dme_SE.symm, fun _ => hr2, fun _ => hr1⟩
  · exact absurd hS (hnoS i)

theorem dme_step {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ} {out : ℕ → Fin n → Fin 3 × P}
    {ev : ℕ → Ev n P} (hr : NRun g tr out ev) (t : ℕ) (hI : ∀ i, dmeMEI (g t) i)
    (hM : ∃ j, (g t).lt j = cM) (hL : OnOneLine (g t)) (i : Fin n) :
    dmeMEI (g (t + 1)) i ∧
      ((g t).lt i = cE → (g (t + 1)).lt i = cE ∧ (g (t + 1)).pos i = (g t).pos i) := by
  have hnoS : ∀ j, (g t).lt j ≠ cS := fun j => (hI j).1
  by_cases hab : dmeEvAbout (ev t) i
  swap
  · have ho := dme_other (G := g t) (τs := tr t) (o := out t) hab
    rw [hr.step t]
    exact ⟨dme_MEI_congr ho.1 ho.2.1 ho.2.2 (hI i), fun h => ⟨ho.2.1.trans h, ho.1⟩⟩
  obtain ⟨hlt, hmov, hlk⟩ := hI i
  rw [hr.step t]
  rcases hab with he | he | ⟨q, he⟩ | he <;> rw [he] <;>
    rcases hph : (g t).ph i with _ | ⟨τ, cf, r⟩ | y <;> simp only [eventStep, hph]
  all_goals first | exact ⟨⟨hlt, hmov, hlk⟩, fun h => ⟨h, rfl⟩⟩ |
    exact ⟨⟨hlt, hmov, hlk⟩, fun h => ⟨h, trivial⟩⟩ | skip
  · obtain ⟨b, hb⟩ := hr.legalLook t i he hph
    have hO := dme_look_out (g t) i b (out t i) (dme_col_of_line hL) hnoS hM hb
    refine ⟨⟨hlt, ?_, ?_⟩, fun h => ⟨h, trivial⟩⟩
    · intro y hy; simp at hy
    · intro τ' cf' r' hy
      simp only [Function.update_self, NPhase.looked.injEq] at hy
      obtain ⟨-, rfl, rfl⟩ := hy
      exact ⟨rfl, hO.1, hO.2.1, hO.2.2.1⟩
  · obtain ⟨hcf, hrS, hrE, hEr⟩ := hlk τ cf r hph
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · simpa using hrS
    · intro y hy
      simp only [Function.update_self, NPhase.moving.injEq] at hy
      show Function.update (g t).lt i r.1 i = cM ∨ y = (g t).pos i
      rw [Function.update_self]
      by_cases h1 : r.1 = cE
      · right; rw [← hy, hcf, hrE h1]; exact dme_stop_self _ _
      · left; exact dme_col3' _ hrS h1
    · intro τ' cf' r' hy; simp at hy
    · intro h
      refine ⟨?_, trivial⟩
      simpa using hEr h
  · split_ifs with hq
    · rcases hmov y hph with hm | hm
      · refine ⟨⟨hlt, fun y' _ => Or.inl hm, fun τ' cf' r' hy' => ?_⟩,
          fun h => absurd (hm.symm.trans h) dme_ME⟩
        simp [hph] at hy'
      · have hqy : q = y := by rw [hm, segment_same] at hq; rw [hm]; exact hq
        refine ⟨⟨hlt, fun y' hy' => ?_, fun τ' cf' r' hy' => ?_⟩, fun h => ⟨h, ?_⟩⟩
        · right
          have h2 : (g t).ph i = .moving y' := hy'
          rw [hph] at h2; cases h2
          show y = Function.update (g t).pos i q i
          rw [Function.update_self, hqy]
        · simp [hph] at hy'
        · show Function.update (g t).pos i q i = (g t).pos i
          rw [Function.update_self, hqy, hm]
    · exact ⟨⟨hlt, hmov, hlk⟩, fun h => ⟨h, rfl⟩⟩
  · refine ⟨⟨hlt, fun y' hy' => ?_, fun τ' cf' r' hy' => ?_⟩, fun h => ⟨h, ?_⟩⟩
    · simp at hy'
    · simp at hy'
    · show Function.update (g t).pos i y i = (g t).pos i
      rw [Function.update_self]
      rcases hmov y hph with hm | hm
      · exact absurd (hm.symm.trans h) dme_ME
      · exact hm

theorem dme_stop_look {n : ℕ} (G : NState n) (τs : Fin n → ℝ) (o : Fin n → Fin 3 × P) (i : Fin n)
    (h : G.ph i = .idle) :
    eventStop G i = G.pos i ∧
      eventStop (eventStep G τs o (.look i)) i = stopPoint (G.pos i) (o i).2 (τs i) 1 := by
  constructor
  · simp [eventStop, h]
  · simp [eventStop, eventStep, h, eventSnap]

theorem dme_stop_same {n : ℕ} (G : NState n) (τs : Fin n → ℝ) (o : Fin n → Fin 3 × P) (e : Ev n P)
    (i : Fin n) (h : ¬ (e = .look i ∧ G.ph i = .idle)) :
    eventStop (eventStep G τs o e) i = eventStop G i := by
  by_cases hab : dmeEvAbout e i
  · rcases hab with rfl | rfl | ⟨q, rfl⟩ | rfl <;>
      rcases hph : G.ph i with _ | ⟨τ, cf, r⟩ | y
    · exact absurd ⟨rfl, hph⟩ h
    all_goals (simp only [eventStep, hph] <;> (try split_ifs) <;> simp [eventStop, hph])
  · obtain ⟨h1, -, h3⟩ := dme_other (G := G) (τs := τs) (o := o) hab
    unfold eventStop; rw [h1, h3]

/-- Robot `i` rests at `q` and every pending cycle stops at `q`. -/
def dmeCapGood {n : ℕ} (q : P) (g : NState n) (i : Fin n) : Prop :=
  g.pos i = q ∧ (∀ τ cf r, g.ph i = .looked τ cf r → (cf i).1 = q ∧ r.2 = q) ∧
    (∀ y, g.ph i = .moving y → y = q)

theorem dme_good_stop {n : ℕ} {q : P} {g : NState n} {i : Fin n} (h : dmeCapGood q g i) :
    eventStop g i = q := by
  unfold eventStop
  rcases hph : g.ph i with _ | ⟨τ, cf, r⟩ | y
  · exact h.1
  · obtain ⟨h1, h2⟩ := h.2.1 τ cf r hph
    show stopPoint (cf i).1 r.2 τ 1 = q
    rw [h1, h2]; exact dme_stop_self q τ
  · exact h.2.2 y hph

theorem dme_good_step {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ} {out : ℕ → Fin n → Fin 3 × P}
    {ev : ℕ → Ev n P} (hr : NRun g tr out ev) (q : P) (t : ℕ)
    (htg : ∀ i, ev t = .look i → (g t).ph i = .idle → (out t i).2 = q) (i : Fin n)
    (h : dmeCapGood q (g t) i) : dmeCapGood q (g (t + 1)) i := by
  obtain ⟨hp, hl, hm⟩ := h
  rw [hr.step t]
  by_cases hab : dmeEvAbout (ev t) i
  · rcases hab with he | he | ⟨x, he⟩ | he <;> rw [he] <;>
      rcases hph : (g t).ph i with _ | ⟨τ, cf, r⟩ | y <;> simp only [eventStep, hph]
    all_goals first | exact ⟨hp, hl, hm⟩ | skip
    · refine ⟨hp, fun τ' cf' r' hy => ?_, fun y hy => by simp at hy⟩
      simp only [Function.update_self, NPhase.looked.injEq] at hy
      obtain ⟨-, rfl, rfl⟩ := hy
      exact ⟨hp, htg i he hph⟩
    · obtain ⟨h1, h2⟩ := hl τ cf r hph
      refine ⟨hp, fun τ' cf' r' hy => by simp at hy, fun y hy => ?_⟩
      simp only [Function.update_self, NPhase.moving.injEq] at hy
      rw [← hy, h1, h2]; exact dme_stop_self q τ
    · have hyq := hm y hph
      split_ifs with hx
      · rw [hp, hyq, segment_same] at hx
        refine ⟨?_, fun τ' cf' r' hy' => by simp [hph] at hy', fun y' hy' => ?_⟩
        · show Function.update (g t).pos i x i = q
          rw [Function.update_self]; exact hx
        · have h2 : (g t).ph i = .moving y' := hy'
          rw [hph] at h2; cases h2; exact hyq
      · exact ⟨hp, hl, hm⟩
    · refine ⟨?_, fun τ' cf' r' hy => by simp at hy, fun y' hy => by simp at hy⟩
      show Function.update (g t).pos i y i = q
      rw [Function.update_self]; exact hm y hph
  · obtain ⟨h1, -, h3⟩ := dme_other (G := g t) (τs := tr t) (o := out t) hab
    exact ⟨h1.trans hp, by rw [h3]; exact hl, by rw [h3]; exact hm⟩

theorem dirty_line_me_tail {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P}
    (hr : NRun g tr out ev) (T : ℕ) (hline : OnOneLine (g T))
    (hdirty : DirtyColours (g T)) (hnoS : ∀ i, (g T).lt i ≠ cS)
    (lineStep : ∀ t, OnOneLine (g t) → (∃ i, (g t).lt i = cM) →
      OnOneLine (g (t + 1))) :
    (∃ U ≥ T, CleanE (g U)) ∨
      ∃ U ≥ T, ∃ q : P, ∀ t ≥ U, ∀ i,
        ev t = .look i → (g t).ph i = .idle → (out t i).2 = q := by
  have I0 : ∀ i, dmeMEI (g T) i := dme_init hdirty hnoS
  have reach : ∀ k, (∀ s < k, ∃ i, (g (T + s)).lt i = cM) →
      (∀ i, dmeMEI (g (T + k)) i) ∧ OnOneLine (g (T + k)) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨I0, hline⟩
    | succ k ih =>
      intro hk
      obtain ⟨hI, hL⟩ := ih fun s hs => hk s (by omega)
      have hM := hk k (by omega)
      exact ⟨fun i => (dme_step hr _ hI hM hL i).1, lineStep _ hL hM⟩
  by_cases hall : ∃ k, ∀ i, (g (T + k)).lt i ≠ cM
  · left
    have hk0 : ∀ i, (g (T + Nat.find hall)).lt i ≠ cM := Nat.find_spec hall
    have hlt : ∀ s < Nat.find hall, ∃ i, (g (T + s)).lt i = cM := by
      intro s hs
      have := Nat.find_min hall hs
      push Not at this
      exact this
    obtain ⟨hI, hL⟩ := reach _ hlt
    refine ⟨T + Nat.find hall, by omega, dme_col_of_line hL, fun i => ?_⟩
    have hE : (g (T + Nat.find hall)).lt i = cE := dme_col3 _ (hI i).1 (hk0 i)
    refine ⟨hE, ?_, fun τ cf r hph => ((hI i).2.2 τ cf r hph).2.2.2 hE⟩
    unfold Stationary
    rcases hph : (g (T + Nat.find hall)).ph i with _ | ⟨τ, cf, r⟩ | y
    · trivial
    · obtain ⟨h1, -, h3, h4⟩ := (hI i).2.2 τ cf r hph
      exact ⟨h1, h3 (h4 hE)⟩
    · rcases (hI i).2.1 y hph with h | h
      · exact absurd (h.symm.trans hE) dme_ME
      · exact h
  · right
    push Not at hall
    have hAt : ∀ t ≥ T, (∀ i, dmeMEI (g t) i) ∧ OnOneLine (g t) ∧ ∃ i, (g t).lt i = cM := by
      intro t ht
      have h1 := reach (t - T) fun s _ => hall s
      have h2 := hall (t - T)
      rw [Nat.add_sub_cancel' ht] at h1 h2
      exact ⟨h1.1, h1.2, h2⟩
    have hstepE : ∀ t ≥ T, ∀ i, (g t).lt i = cE →
        (g (t + 1)).lt i = cE ∧ (g (t + 1)).pos i = (g t).pos i := by
      intro t ht i h
      obtain ⟨hI, hL, hM⟩ := hAt t ht
      exact (dme_step hr t hI hM hL i).2 h
    have hfrz : ∀ a ≥ T, ∀ b ≥ a, ∀ i, (g a).lt i = cE →
        (g b).lt i = cE ∧ (g b).pos i = (g a).pos i := by
      intro a ha b hab i h
      induction b, hab using Nat.le_induction with
      | base => exact ⟨h, rfl⟩
      | succ b hab ih =>
        obtain ⟨h1, h2⟩ := hstepE b (by omega) i ih.1
        exact ⟨h1, h2.trans ih.2⟩
    let Es : ℕ → Finset (Fin n) := fun t => Finset.univ.filter fun i => (g t).lt i = cE
    have hmax : ∃ t0 ≥ T, ∀ t ≥ T, (Es t).card ≤ (Es t0).card := by
      by_contra hne
      push Not at hne
      have hgrow : ∀ m, ∃ t ≥ T, m ≤ (Es t).card := by
        intro m
        induction m with
        | zero => exact ⟨T, le_rfl, Nat.zero_le _⟩
        | succ m ih =>
          obtain ⟨t, ht, hm⟩ := ih
          obtain ⟨t', ht', hlt⟩ := hne t ht
          exact ⟨t', ht', by omega⟩
      obtain ⟨t, -, ht⟩ := hgrow (n + 1)
      have := Finset.card_le_univ (Es t)
      rw [Fintype.card_fin] at this
      omega
    obtain ⟨t0, ht0, hmaxc⟩ := hmax
    have hEs : ∀ t ≥ t0, Es t = Es t0 := by
      intro t ht
      have hsub : Es t0 ⊆ Es t := by
        intro i hi
        simp only [Es, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact (hfrz t0 ht0 t ht i hi).1
      exact (Finset.eq_of_subset_of_card_le hsub (hmaxc t (by omega))).symm
    have hePts : ∀ t ≥ t0, dmeEPts (g t) = dmeEPts (g t0) := by
      intro t ht
      have h1 : (Finset.univ.filter fun i => (g t).lt i = cE) =
          Finset.univ.filter fun i => (g t0).lt i = cE := hEs t ht
      unfold dmeEPts
      rw [h1]
      apply Finset.image_congr
      intro i hi
      rw [Finset.mem_coe, Finset.mem_filter] at hi
      exact (hfrz t0 ht0 t ht i hi.2).2
    have hnoConv : ∀ t ≥ t0, ∀ i, ev t = .look i → (g t).ph i = .idle →
        (g t).lt i = cM → (out t i).1 ≠ cE := by
      intro t ht i he hph hm hE
      have hlk : (g (t + 1)).ph i = .looked (tr t i) (eventSnap (g t)) (out t i) := by
        rw [hr.step t, he]; simp [eventStep, hph]
      obtain ⟨s, hs, hse, hsph⟩ := dme_looked_until hr i (t + 1) hlk
      have hlt : (g (s + 1)).lt i = cE := by
        rw [hr.step s, hse]; simp [eventStep, hsph, hE]
      have h1 : i ∈ Es (s + 1) := by
        simp only [Es, Finset.mem_filter, Finset.mem_univ, true_and]; exact hlt
      rw [hEs (s + 1) (by omega), ← hEs t ht] at h1
      simp only [Es, Finset.mem_filter, Finset.mem_univ, true_and] at h1
      exact dme_ME (hm.symm.trans h1)
    by_cases h1 : (dmeEPts (g t0)).card = 1
    · obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h1
      refine ⟨t0, ht0, q, fun t ht i he hph => ?_⟩
      obtain ⟨hI, hL, hM⟩ := hAt t (by omega)
      obtain ⟨b, hb⟩ := hr.legalLook t i he hph
      obtain ⟨-, hB, hC, hD⟩ :=
        dme_look_out (g t) i b (out t i) (dme_col_of_line hL) (fun j => (hI j).1) hM hb
      have hq' : dmeEPts (g t) = {q} := (hePts t ht).trans hq
      by_cases hm : (g t).lt i = cM
      · obtain ⟨q', hq'', hr2⟩ := hD hm (hnoConv t ht i he hph hm)
        rw [hr2]; rw [hq'] at hq''; exact (Finset.singleton_inj.mp hq'').symm
      · have hE := dme_col3 _ (hI i).1 hm
        rw [hB (hC hE)]
        have : (g t).pos i ∈ dmeEPts (g t) := Finset.mem_image.mpr ⟨i, by simp [hE], rfl⟩
        rw [hq'] at this
        exact Finset.mem_singleton.mp this
    · exfalso
      obtain ⟨i0, hi0⟩ := hall (t0 - T)
      rw [Nat.add_sub_cancel' ht0] at hi0
      have hMstay : ∀ s ≥ t0, (g s).lt i0 = cM := by
        intro s hs
        have hnE : (g s).lt i0 ≠ cE := by
          intro h
          have h1 : i0 ∈ Es s := by
            simp only [Es, Finset.mem_filter, Finset.mem_univ, true_and]; exact h
          rw [hEs s hs] at h1
          simp only [Es, Finset.mem_filter, Finset.mem_univ, true_and] at h1
          exact dme_ME (hi0.symm.trans h1)
        exact dme_col3' _ ((hAt s (by omega)).1 i0).1 hnE
      obtain ⟨s, hs, he, hph⟩ := dme_exists_look hr i0 t0
      obtain ⟨hI, hL, hM⟩ := hAt s (by omega)
      obtain ⟨b, hb⟩ := hr.legalLook s i0 he hph
      have hO := dme_look_out (g s) i0 b (out s i0) (dme_col_of_line hL) (fun j => (hI j).1) hM hb
      obtain ⟨q', hq', -⟩ := hO.2.2.2 (hMstay s hs) (hnoConv s hs i0 he hph (hMstay s hs))
      apply h1
      rw [← hePts s hs, hq', Finset.card_singleton]

theorem dirty_line_capture {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P}
    (hr : NRun g tr out ev) (T : ℕ) (q : P)
    (htarget : ∀ t ≥ T, ∀ i,
      ev t = .look i → (g t).ph i = .idle → (out t i).2 = q) :
    ∃ U ≥ T, GatheredAtRest (g U) := by
  have hgood : ∀ i, ∃ U ≥ T, ∀ t ≥ U, dmeCapGood q (g t) i := by
    intro i
    have hD1 : ∀ t ≥ T, dist (eventStop (g (t + 1)) i) q ≤ dist (eventStop (g t) i) q ∧
        (ev t = .look i → (g t).ph i = .idle → dist (eventStop (g (t + 1)) i) q = 0 ∨
          dist (eventStop (g (t + 1)) i) q + 1 ≤ dist (eventStop (g t) i) q) := by
      intro t ht
      by_cases hl : ev t = .look i ∧ (g t).ph i = .idle
      · obtain ⟨he, hph⟩ := hl
        obtain ⟨hs, hs'⟩ := dme_stop_look (g t) (tr t) (out t) i hph
        have hD : dist (eventStop (g (t + 1)) i) q =
            dist (stopPoint ((g t).pos i) q (tr t i) 1) q := by
          rw [hr.step t, he, hs', htarget t ht i he hph]
        rw [hD, hs]
        rcases dme_stop_dist ((g t).pos i) q (tr t i) with h | h
        · rw [h, dist_self]
          exact ⟨dist_nonneg, fun _ _ => Or.inl rfl⟩
        · exact ⟨by linarith, fun _ _ => Or.inr h⟩
      · have : eventStop (g (t + 1)) i = eventStop (g t) i := by
          rw [hr.step t, dme_stop_same _ _ _ _ _ hl]
        rw [this]
        exact ⟨le_rfl, fun he hph => absurd ⟨he, hph⟩ hl⟩
    have hDmono : ∀ a ≥ T, ∀ b ≥ a,
        dist (eventStop (g b) i) q ≤ dist (eventStop (g a) i) q := by
      intro a ha b hab
      induction b, hab using Nat.le_induction with
      | base => exact le_rfl
      | succ b hab ih => exact ((hD1 b (by omega)).1).trans ih
    have hreach : ∀ m : ℕ, ∃ t ≥ T, dist (eventStop (g t) i) q = 0 ∨
        dist (eventStop (g t) i) q + m ≤ dist (eventStop (g T) i) q := by
      intro m
      induction m with
      | zero => exact ⟨T, le_rfl, Or.inr (by simp)⟩
      | succ m ih =>
        obtain ⟨t, ht, h⟩ := ih
        obtain ⟨s, hs, he, hph⟩ := dme_exists_look hr i t
        have hst := hDmono t ht s hs
        have h2 := (hD1 s (by omega)).2 he hph
        refine ⟨s + 1, by omega, ?_⟩
        have h0 : 0 ≤ dist (eventStop (g (s + 1)) i) q := dist_nonneg
        have h0' : 0 ≤ dist (eventStop (g t) i) q := dist_nonneg
        push_cast
        rcases h with h | h <;> rcases h2 with h2 | h2
        · exact Or.inl h2
        · exfalso; linarith
        · exact Or.inl h2
        · right; linarith
    obtain ⟨m, hm⟩ := exists_nat_gt (dist (eventStop (g T) i) q)
    obtain ⟨t1, ht1, h⟩ := hreach m
    have hz : dist (eventStop (g t1) i) q = 0 := by
      rcases h with h | h
      · exact h
      · have : 0 ≤ dist (eventStop (g t1) i) q := dist_nonneg
        linarith
    obtain ⟨t2, ht2, he2, y, hy⟩ := hr.fair i t1
    have hD0 : dist (eventStop (g t2) i) q = 0 :=
      le_antisymm (by have := hDmono t1 ht1 t2 ht2; linarith) dist_nonneg
    have hyq : y = q := by
      have : eventStop (g t2) i = q := dist_eq_zero.mp hD0
      simpa [eventStop, hy] using this
    have hG : dmeCapGood q (g (t2 + 1)) i := by
      rw [hr.step t2, he2]
      refine ⟨?_, fun τ cf r h => ?_, fun y' h => ?_⟩
      · simp [eventStep, hy, hyq]
      · simp [eventStep, hy] at h
      · simp [eventStep, hy] at h
    refine ⟨t2 + 1, by omega, fun t ht => ?_⟩
    induction t, ht using Nat.le_induction with
    | base => exact hG
    | succ t ht ih =>
      exact dme_good_step hr q t (fun j he hph => htarget t (by omega) j he hph) i ih
  choose U hUT hU using hgood
  refine ⟨max T (Finset.univ.sup U), le_max_left _ _, q, fun i => ?_⟩
  have := hU i (max T (Finset.univ.sup U))
    (le_trans (Finset.le_sup (Finset.mem_univ i)) (le_max_right _ _))
  exact ⟨this.1, dme_good_stop this⟩

end MobilityMatters.Survey.Gathering.NakaiN

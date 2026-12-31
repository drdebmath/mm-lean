module

public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventCore
public import MobilityMatters.Survey.Gathering.Shared.DupDmeLookedUntil

@[expose] public section

/-!
# Advance an off-line simulation round or reach the switch

| Source | Lean name | Status |
| --- | --- | --- |
| Nakai et al. (2021), Algorithms 1 and 4, pp. 8–9 and 20; Lemma 14, p. 21 | `event_sim_round` | PROVED |

Proof outline (Nakai's SIM-for-Unfair round, Lemma 14, in the event model).

* `esr_snap_step`: from the initial state (all idle) every held Look stores the looker's own
  current position and light (positions and lights only change at a robot's own Move/Compute).
* Phase 1 (`EsrInv1`, no E yet): S robots sit at their checkpoint position; a Look on the all-S
  checkpoint follows ElectOneLDS (`ElectDest` of the checkpoint); every other Look keeps its
  position; only M robots travel; a stored E outcome means no S is left. Phase 2 (`EsrInv2`,
  after the first E): every Look keeps its position, S and M never coexist, and no new M
  appears. In both phases each robot's queued stop is its checkpoint or a cut ElectOneLDS
  move (`EsrTrack`), and some stop has left the checkpoint once an M exists.
* Progress (`esr_phase1`, `esr_phase2`) uses fair Looks and Computes: an enabled robot turns M
  on the checkpoint, then all turn M, then one turns E; then all leave M and all turn S.
* The first collinear time (if any) is reached by a travelling M robot, which gives
  `ElectionExit`; otherwise the first all-S time of phase 2 is a quiet off-line checkpoint.
-/

namespace MobilityMatters.Survey.Gathering.NakaiN

open Classical MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Gathering.Models
open Nakai (cS cM cE)

/-! ### Travel and colours -/

theorem esr_stop_self (p : P) (τ : ℝ) : stopPoint p p τ 1 = p := by
  unfold stopPoint; split_ifs <;> simp

theorem esr_stop_ne {p d : P} (τ : ℝ) (h : d ≠ p) : stopPoint p d τ 1 ≠ p := by
  intro he
  rcases stopPoint_reaches_or_far p d τ 1 with h1 | h1
  · exact h (h1.symm.trans he)
  · rw [he, dist_self] at h1; linarith

theorem esr_col3 (c : Fin 3) : c = cS ∨ c = cM ∨ c = cE := by revert c; decide

theorem esr_SM : cS ≠ cM := by decide
theorem esr_SE : cS ≠ cE := by decide
theorem esr_ME : cM ≠ cE := by decide

/-! ### ElectOneLDS: a robot that may move must move -/

theorem esr_elect_ne {A : Finset P} {x d d' : P} (hd : ElectDest A x d) (hdx : d ≠ x)
    (hd' : ElectDest A x d') : d' ≠ x := by
  unfold ElectDest at hd hd'
  by_cases hS : Sym A
  · rw [ite_eq_left hS] at hd hd'
    by_cases hcd : (Contr A ∧ x ≠ hc A) ∨ (¬ Contr A ∧ x ∉ verts A ∧ x ≠ hc A)
    · rw [ite_eq_left hcd] at hd hd'
      rw [hd']; rw [hd] at hdx; exact hdx
    · rw [ite_eq_right hcd] at hd; exact absurd hd hdx
  · rw [ite_eq_right hS] at hd hd'
    by_cases hC : Contr A
    · rw [ite_eq_left hC] at hd hd'
      by_cases hv : ∃ v, ChosenE A v ∧ x ∈ segment ℝ v (succV A v) ∧ x ≠ v
      · rw [ite_eq_left hv] at hd'
        obtain ⟨v, -, -, hxv, rfl⟩ := hd'
        exact fun h => hxv h.symm
      · rw [ite_eq_right hv] at hd; exact absurd hd hdx
    · rw [ite_eq_right hC] at hd hd'
      by_cases hx : x ∈ verts A
      · rw [ite_eq_left hx] at hd; exact absurd hd hdx
      · rw [ite_eq_right hx] at hd'
        intro h; apply hx; rw [← h]; exact hd'.1

/-! ### Supports and SIM-for-Unfair -/

theorem esr_hasC {n : ℕ} (g : NState n) (c : Fin 3) :
    HasC (eventSupport g) c ↔ ∃ j, g.lt j = c := by
  simp [HasC, eventSupport, eventSnap]

theorem esr_pts {n : ℕ} (g : NState n) : pts (eventSupport g) = eventPoints g := by
  ext x; simp [pts, eventSupport, eventPoints, eventSnap]

theorem esr_out {n : ℕ} {g : NState n} {i : Fin n} {b : Bool} {r : Fin 3 × P}
    (hc : ¬ Col (eventPoints g)) (h : Out4 (eventSupport g) (g.pos i) (g.lt i) b r) :
    ∃ d, ElectDest (eventPoints g) (g.pos i) d ∧
      r = simOut (eventSupport g) (g.pos i) (g.lt i) d := by
  have hc' : ¬ Col (pts (eventSupport g)) := by rw [esr_pts]; exact hc
  unfold Out4 at h
  rw [ite_eq_right hc', esr_pts] at h
  exact h

theorem esr_sim_allS {S : Sp} {x : P} {o : Fin 3} {d : P} (hM : ¬ HasC S cM)
    (hE : ¬ HasC S cE) : simOut S x o d = if d ≠ x then (cM, d) else (o, x) := by
  unfold simOut; rw [ite_eq_left ⟨hM, hE⟩]

theorem esr_sim_toM {S : Sp} {x : P} {o : Fin 3} {d : P} (hS : HasC S cS) (hM : HasC S cM)
    (hE : ¬ HasC S cE) : (simOut S x o d).1 = cM := by
  unfold simOut; rw [ite_eq_right (fun h => h.1 hM), ite_eq_left ⟨hS, hE⟩]

theorem esr_sim_toE {S : Sp} {x : P} {o : Fin 3} {d : P} (hS : ¬ HasC S cS)
    (hM : HasC S cM) : (simOut S x o d).1 = cE := by
  unfold simOut; rw [ite_eq_right (fun h => h.1 hM), ite_eq_right (fun h => hS h.1), ite_eq_left ⟨hS, hM⟩]

theorem esr_sim_toS {S : Sp} {x : P} {o : Fin 3} {d : P} (hM : ¬ HasC S cM)
    (hE : HasC S cE) : (simOut S x o d).1 = cS := by
  unfold simOut
  rw [ite_eq_right (fun h => h.2 hE), ite_eq_right (fun h => h.2 hE), ite_eq_right (fun h => hM h.2), ite_eq_left hM]

theorem esr_sim_gen {S : Sp} {x : P} {o : Fin 3} {d : P}
    (h3 : ¬ (HasC S cS ∧ HasC S cM ∧ HasC S cE)) (ho : HasC S o) :
    ((simOut S x o d).2 = x ∨
      (¬ HasC S cM ∧ ¬ HasC S cE ∧ simOut S x o d = (cM, d) ∧ d ≠ x)) ∧
    ((simOut S x o d).1 = cS → ¬ HasC S cM) ∧
    ((simOut S x o d).1 = cE → ¬ HasC S cS ∧ HasC S cM) ∧
    ((simOut S x o d).1 = cM → o = cM ∨ ¬ HasC S cE) := by
  have e1 : cS ≠ cM := esr_SM
  have e2 : cS ≠ cE := esr_SE
  have e3 : cM ≠ cE := esr_ME
  by_cases hM : HasC S cM
  · have hne : ¬ (¬ HasC S cM ∧ ¬ HasC S cE) := fun h => h.1 hM
    by_cases hE : HasC S cE
    · have hS : ¬ HasC S cS := fun hS => h3 ⟨hS, hM, hE⟩
      have hv : simOut S x o d = (cE, x) := by
        unfold simOut; rw [ite_eq_right hne, ite_eq_right (fun h => hS h.1), ite_eq_left ⟨hS, hM⟩]
      rw [hv]
      exact ⟨Or.inl rfl, fun h => absurd h.symm e2, fun _ => ⟨hS, hM⟩, fun h => absurd h.symm e3⟩
    · by_cases hS : HasC S cS
      · have hv : simOut S x o d = (cM, x) := by
          unfold simOut; rw [ite_eq_right hne, ite_eq_left ⟨hS, hE⟩]
        rw [hv]
        exact ⟨Or.inl rfl, fun h => absurd h.symm e1, fun h => absurd h e3, fun _ => Or.inr hE⟩
      · have hv : simOut S x o d = (cE, x) := by
          unfold simOut; rw [ite_eq_right hne, ite_eq_right (fun h => hS h.1), ite_eq_left ⟨hS, hM⟩]
        rw [hv]
        exact ⟨Or.inl rfl, fun h => absurd h.symm e2, fun _ => ⟨hS, hM⟩,
          fun h => absurd h.symm e3⟩
  · by_cases hE : HasC S cE
    · have hv : simOut S x o d = (cS, x) := by
        unfold simOut
        rw [ite_eq_right (fun h => h.2 hE), ite_eq_right (fun h => h.2 hE), ite_eq_right (fun h => hM h.2),
          ite_eq_left hM]
      rw [hv]
      exact ⟨Or.inl rfl, fun _ => hM, fun h => absurd h e2, fun h => absurd h e1⟩
    · rw [esr_sim_allS hM hE]
      split_ifs with hdx
      · exact ⟨Or.inr ⟨hM, hE, rfl, hdx⟩, fun h => absurd h.symm e1, fun h => absurd h e3,
          fun _ => Or.inr hE⟩
      · refine ⟨Or.inl rfl, fun _ => hM, fun h => ?_, fun _ => Or.inr hE⟩
        exact absurd (h ▸ ho) hE

/-! ### Event mechanics -/

/-- The event concerns robot `i`. -/
def esrAbout {n : ℕ} (e : Ev n P) (i : Fin n) : Prop :=
  dupEvAbout e i

theorem esr_other {n : ℕ} {G : NState n} {τs : Fin n → ℝ} {o : Fin n → Fin 3 × P} {e : Ev n P}
    {i : Fin n} (h : ¬ esrAbout e i) :
    (eventStep G τs o e).pos i = G.pos i ∧ (eventStep G τs o e).lt i = G.lt i ∧
      (eventStep G τs o e).ph i = G.ph i :=
  dup_other h

theorem esr_idle_step {n : ℕ} {G : NState n} {τs : Fin n → ℝ} {o : Fin n → Fin 3 × P} {e : Ev n P}
    {i : Fin n} (h : G.ph i = .idle) (hne : e ≠ .look i) : (eventStep G τs o e).ph i = .idle :=
  dup_idle_step h hne

theorem esr_looked_step {n : ℕ} {G : NState n} {τs : Fin n → ℝ} {o : Fin n → Fin 3 × P} {e : Ev n P}
    {i : Fin n} {τ : ℝ} {cf : Fin n → P × Fin 3} {r : Fin 3 × P}
    (h : G.ph i = .looked τ cf r) (hne : e ≠ .compute i) :
    (eventStep G τs o e).ph i = .looked τ cf r :=
  dup_looked_step h hne

theorem esr_looked_until {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) (i : Fin n)
    (a : ℕ) {τ : ℝ} {cf : Fin n → P × Fin 3} {r : Fin 3 × P}
    (ha : (g a).ph i = .looked τ cf r) :
    ∃ s ≥ a, ev s = .compute i ∧ (g s).ph i = .looked τ cf r :=
  dup_looked_until hr i a ha

theorem esr_exists_look {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) (i : Fin n)
    (a : ℕ) : ∃ s ≥ a, ev s = .look i ∧ (g s).ph i = .idle :=
  dup_exists_look hr i a

/-- A fresh Look of `i` after `a`, and the light it shows after the matching Compute. -/
theorem esr_cycle {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) (i : Fin n)
    (a : ℕ) : ∃ s ≥ a, ev s = .look i ∧ (g s).ph i = .idle ∧
      ∃ s' > s, (g (s' + 1)).lt i = (out s i).1 := by
  obtain ⟨s, hs, he, hid⟩ := esr_exists_look hr i a
  have h1 : (g (s + 1)).ph i = .looked (tr s i) (eventSnap (g s)) (out s i) := by
    rw [hr.step s, he]; simp [eventStep, hid]
  obtain ⟨s', hs', hc, hph⟩ := esr_looked_until hr i (s + 1) h1
  refine ⟨s, hs, he, hid, s', by omega, ?_⟩
  rw [hr.step s', hc]; simp [eventStep, hph]

/-- The five kinds of effective event, with their effect on every field. -/
theorem esr_cases {n : ℕ} {g g' : NState n} {τs : Fin n → ℝ} {o : Fin n → Fin 3 × P} {e : Ev n P}
    (hg : g' = eventStep g τs o e) :
    g' = g ∨
    (∃ i, g.ph i = .idle ∧ e = .look i ∧ g'.pos = g.pos ∧ g'.lt = g.lt ∧
      g'.ph i = .looked (τs i) (eventSnap g) (o i) ∧ ∀ k, k ≠ i → g'.ph k = g.ph k) ∨
    (∃ i τ cf r, g.ph i = .looked τ cf r ∧ e = .compute i ∧ g'.pos = g.pos ∧
      g'.lt i = r.1 ∧ (∀ k, k ≠ i → g'.lt k = g.lt k) ∧
      g'.ph i = .moving (stopPoint (cf i).1 r.2 τ 1) ∧ ∀ k, k ≠ i → g'.ph k = g.ph k) ∨
    (∃ i y q, g.ph i = .moving y ∧ e = .progress i q ∧ q ∈ segment ℝ (g.pos i) y ∧
      g'.pos i = q ∧ (∀ k, k ≠ i → g'.pos k = g.pos k) ∧ g'.lt = g.lt ∧ g'.ph = g.ph) ∨
    (∃ i y, g.ph i = .moving y ∧ e = .arrive i ∧ g'.pos i = y ∧
      (∀ k, k ≠ i → g'.pos k = g.pos k) ∧ g'.lt = g.lt ∧ g'.ph i = .idle ∧
      ∀ k, k ≠ i → g'.ph k = g.ph k) := by
  subst hg
  rcases e with _ | i | i | ⟨i, q⟩ | i
  · exact Or.inl rfl
  · rcases h : g.ph i with _ | ⟨τ, cf, r⟩ | y
    · exact Or.inr (Or.inl ⟨i, h, rfl, by simp [eventStep, h], by simp [eventStep, h],
        by simp [eventStep, h], fun k hk => by simp [eventStep, h, Function.update_of_ne hk]⟩)
    · exact Or.inl (by simp [eventStep, h])
    · exact Or.inl (by simp [eventStep, h])
  · rcases h : g.ph i with _ | ⟨τ, cf, r⟩ | y
    · exact Or.inl (by simp [eventStep, h])
    · exact Or.inr (Or.inr (Or.inl ⟨i, τ, cf, r, h, rfl, by simp [eventStep, h],
        by simp [eventStep, h], fun k hk => by simp [eventStep, h, Function.update_of_ne hk],
        by simp [eventStep, h], fun k hk => by simp [eventStep, h, Function.update_of_ne hk]⟩))
    · exact Or.inl (by simp [eventStep, h])
  · rcases h : g.ph i with _ | ⟨τ, cf, r⟩ | y
    · exact Or.inl (by simp [eventStep, h])
    · exact Or.inl (by simp [eventStep, h])
    · by_cases hq : q ∈ segment ℝ (g.pos i) y
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨i, y, q, h, rfl, hq, by simp [eventStep, h, hq],
          fun k hk => by simp [eventStep, h, hq, Function.update_of_ne hk],
          by simp [eventStep, h, hq], by simp [eventStep, h, hq]⟩)))
      · exact Or.inl (by simp [eventStep, h, hq])
  · rcases h : g.ph i with _ | ⟨τ, cf, r⟩ | y
    · exact Or.inl (by simp [eventStep, h])
    · exact Or.inl (by simp [eventStep, h])
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i, y, h, rfl, by simp [eventStep, h],
        fun k hk => by simp [eventStep, h, Function.update_of_ne hk], by simp [eventStep, h],
        by simp [eventStep, h], fun k hk => by simp [eventStep, h, Function.update_of_ne hk]⟩)))

theorem esr_lt_step {n : ℕ} {g g' : NState n} {τs : Fin n → ℝ} {o : Fin n → Fin 3 × P} {e : Ev n P}
    (hg : g' = eventStep g τs o e) (k : Fin n) :
    g'.lt k = g.lt k ∨ ∃ τ cf r, g.ph k = .looked τ cf r ∧ g'.lt k = r.1 := by
  rcases esr_cases hg with rfl | ⟨i, -, -, -, hlt, -⟩ |
    ⟨i, τ, cf, r, hph, -, -, hlti, hlto, -, -⟩ | ⟨i, y, q, -, -, -, -, -, hlt, -⟩ |
    ⟨i, y, -, -, -, -, hlt, -, -⟩
  · exact Or.inl rfl
  · exact Or.inl (by rw [hlt])
  · by_cases hki : k = i
    · subst hki; exact Or.inr ⟨τ, cf, r, hph, hlti⟩
    · exact Or.inl (hlto k hki)
  · exact Or.inl (by rw [hlt])
  · exact Or.inl (by rw [hlt])

/-! ### Queued stops -/

theorem esr_stop_idle {n : ℕ} {g : NState n} {k : Fin n} (h : g.ph k = .idle) :
    eventStop g k = g.pos k := by simp [eventStop, h]

theorem esr_stop_looked {n : ℕ} {g : NState n} {k : Fin n} {τ : ℝ} {cf : Fin n → P × Fin 3}
    {r : Fin 3 × P} (h : g.ph k = .looked τ cf r) :
    eventStop g k = stopPoint (cf k).1 r.2 τ 1 := by simp [eventStop, h]

theorem esr_stop_moving {n : ℕ} {g : NState n} {k : Fin n} {y : P} (h : g.ph k = .moving y) :
    eventStop g k = y := by simp [eventStop, h]

theorem esr_stop_eq {n : ℕ} {g g' : NState n} {k : Fin n} (hp : g'.pos k = g.pos k)
    (hh : g'.ph k = g.ph k) : eventStop g' k = eventStop g k := by
  simp only [eventStop, hp, hh]

theorem esr_stop_same {n : ℕ} {g g' : NState n} {τs : Fin n → ℝ} {o : Fin n → Fin 3 × P}
    {e : Ev n P} (hg : g' = eventStep g τs o e) (hne : ∀ k, e ≠ .look k) (k : Fin n) :
    eventStop g' k = eventStop g k := by
  rcases esr_cases hg with rfl | ⟨i, -, he, -⟩ |
    ⟨i, τ, cf, r, hph, -, hpos, -, -, hphi, hpho⟩ |
    ⟨i, y, q, hph, -, -, -, hposo, -, hpheq⟩ | ⟨i, y, hph, -, hposi, hposo, -, hphi, hpho⟩
  · rfl
  · exact absurd he (hne i)
  · by_cases hki : k = i
    · subst hki; rw [esr_stop_moving hphi, esr_stop_looked hph]
    · exact esr_stop_eq (congrFun hpos k) (hpho k hki)
  · by_cases hki : k = i
    · subst hki
      rw [esr_stop_moving (by rw [hpheq]; exact hph), esr_stop_moving hph]
    · exact esr_stop_eq (hposo k hki) (by rw [hpheq])
  · by_cases hki : k = i
    · subst hki; rw [esr_stop_idle hphi, hposi, esr_stop_moving hph]
    · exact esr_stop_eq (hposo k hki) (hpho k hki)

theorem esr_stop_stat {n : ℕ} {g : NState n} {k : Fin n} (h : Stationary g k) :
    eventStop g k = g.pos k := by
  unfold Stationary at h
  rcases hph : g.ph k with _ | ⟨τ, cf, r⟩ | y
  · exact esr_stop_idle hph
  · simp only [hph] at h; rw [esr_stop_looked hph, h.1, h.2, esr_stop_self]
  · simp only [hph] at h; rw [esr_stop_moving hph, h]

/-! ### Held Looks store the looker's own state -/

def EsrSnap {n : ℕ} (g : NState n) : Prop :=
  ∀ k τ cf r, g.ph k = .looked τ cf r → cf k = eventSnap g k

theorem esr_snap_step {n : ℕ} {g g' : NState n} {τs : Fin n → ℝ} {o : Fin n → Fin 3 × P}
    {e : Ev n P} (hg : g' = eventStep g τs o e) (h : EsrSnap g) : EsrSnap g' := by
  intro k τ cf r hk
  rcases esr_cases hg with rfl | ⟨i, -, -, hpos, hlt, hphi, hpho⟩ |
    ⟨i, τ', cf', r', -, -, hpos, -, hlto, hphi, hpho⟩ |
    ⟨i, y, q, hph, -, -, -, hposo, hlt, hpheq⟩ | ⟨i, y, -, -, -, hposo, hlt, hphi, hpho⟩
  · exact h k τ cf r hk
  · have hs : eventSnap g' k = eventSnap g k := by simp only [eventSnap, hpos, hlt]
    rw [hs]
    by_cases hki : k = i
    · subst hki; rw [hphi] at hk; cases hk; rfl
    · rw [hpho k hki] at hk; exact h k τ cf r hk
  · by_cases hki : k = i
    · subst hki; rw [hphi] at hk; cases hk
    · rw [hpho k hki] at hk
      rw [h k τ cf r hk]; simp only [eventSnap, hpos, hlto k hki]
  · by_cases hki : k = i
    · subst hki; rw [hpheq, hph] at hk; cases hk
    · rw [hpheq] at hk; rw [h k τ cf r hk]; simp only [eventSnap, hposo k hki, hlt]
  · by_cases hki : k = i
    · subst hki; rw [hphi] at hk; cases hk
    · rw [hpho k hki] at hk; rw [h k τ cf r hk]; simp only [eventSnap, hposo k hki, hlt]

/-! ### Tracking each robot against the checkpoint -/

/-- `s` is the checkpoint `x` or a cut ElectOneLDS move from it. -/
def EsrReach (A : Finset P) (x s : P) : Prop :=
  s = x ∨ ∃ d, ElectDest A x d ∧ s ∈ segment ℝ x d ∧ (s = d ∨ 1 ≤ dist x s)

def EsrTrack {n : ℕ} (A : Finset P) (p0 : Fin n → P) (g : NState n) (k : Fin n) : Prop :=
  EsrReach A (p0 k) (eventStop g k) ∧ g.pos k ∈ segment ℝ (p0 k) (eventStop g k)

theorem esr_reach_stop {A : Finset P} {x d : P} (hd : ElectDest A x d) (τ : ℝ) :
    EsrReach A x (stopPoint x d τ 1) :=
  Or.inr ⟨d, hd, stopPoint_mem_segment x d τ 1, stopPoint_reaches_or_far x d τ 1⟩

theorem esr_track_step {n : ℕ} {A : Finset P} {p0 : Fin n → P} {g g' : NState n}
    {τs : Fin n → ℝ} {o : Fin n → Fin 3 × P} {e : Ev n P} (hg : g' = eventStep g τs o e)
    (hT : ∀ k, EsrTrack A p0 g k)
    (hlook : ∀ i, e = .look i → g.ph i = .idle →
      (o i).2 = g.pos i ∨ (g.pos i = p0 i ∧ ElectDest A (p0 i) (o i).2)) :
    ∀ k, EsrTrack A p0 g' k := by
  intro k
  rcases esr_cases hg with rfl | ⟨i, hid, he, hpos, -, hphi, hpho⟩ |
    ⟨i, τ, cf, r, -, he, hpos, -, -, -, -⟩ |
    ⟨i, y, q, hph, he, hq, hposi, hposo, -, hpheq⟩ | ⟨i, y, hph, he, hposi, hposo, -, hphi, hpho⟩
  · exact hT k
  · by_cases hki : k = i
    · subst hki
      obtain ⟨hR, hP⟩ := hT k
      rw [esr_stop_idle hid] at hR hP
      have hs := esr_stop_looked hphi
      simp only [eventSnap] at hs
      unfold EsrTrack; rw [hs, hpos]
      rcases hlook k he hid with h1 | ⟨h1, h2⟩
      · rw [h1, esr_stop_self]; exact ⟨hR, hP⟩
      · rw [h1]; exact ⟨esr_reach_stop h2 _, left_mem_segment ℝ _ _⟩
    · unfold EsrTrack
      rw [esr_stop_eq (congrFun hpos k) (hpho k hki), hpos]; exact hT k
  · have hs := esr_stop_same hg (fun k h => by rw [he] at h; cases h) k
    unfold EsrTrack; rw [hs, hpos]; exact hT k
  · have hs := esr_stop_same hg (fun k h => by rw [he] at h; cases h) k
    unfold EsrTrack; rw [hs]
    by_cases hki : k = i
    · subst hki
      obtain ⟨hR, hP⟩ := hT k
      rw [esr_stop_moving hph] at hR hP ⊢
      rw [hposi]
      exact ⟨hR, (convex_segment (p0 k) y).segment_subset hP (right_mem_segment ℝ _ _) hq⟩
    · rw [hposo k hki]; exact hT k
  · have hs := esr_stop_same hg (fun k h => by rw [he] at h; cases h) k
    unfold EsrTrack; rw [hs]
    by_cases hki : k = i
    · subst hki
      obtain ⟨hR, -⟩ := hT k
      rw [esr_stop_moving hph] at hR ⊢
      rw [hposi]; exact ⟨hR, right_mem_segment ℝ _ _⟩
    · rw [hposo k hki]; exact hT k

theorem esr_mov_step {n : ℕ} {g g' : NState n} {τs : Fin n → ℝ} {o : Fin n → Fin 3 × P}
    {e : Ev n P} (hg : g' = eventStep g τs o e)
    (hM : ∀ k y, g.ph k = .moving y → g.lt k = cM ∨ y = g.pos k)
    (hc : ∀ k τ cf r, g.ph k = .looked τ cf r → r.1 = cM ∨ stopPoint (cf k).1 r.2 τ 1 = g.pos k) :
    ∀ k y, g'.ph k = .moving y → g'.lt k = cM ∨ y = g'.pos k := by
  intro k y hk
  rcases esr_cases hg with rfl | ⟨i, -, -, hpos, hlt, hphi, hpho⟩ |
    ⟨i, τ, cf, r, hph, -, hpos, hlti, hlto, hphi, hpho⟩ |
    ⟨i, y', q, hph, -, hq, hposi, hposo, hlt, hpheq⟩ |
    ⟨i, y', -, -, -, hposo, hlt, hphi, hpho⟩
  · exact hM k y hk
  · by_cases hki : k = i
    · subst hki; rw [hphi] at hk; cases hk
    · rw [hpho k hki] at hk; rw [hlt, hpos]; exact hM k y hk
  · by_cases hki : k = i
    · subst hki; rw [hphi] at hk; cases hk
      rw [hlti, hpos]; exact hc k τ cf r hph
    · rw [hpho k hki] at hk; rw [hlto k hki, hpos]; exact hM k y hk
  · rw [hpheq] at hk; rw [hlt]
    by_cases hki : k = i
    · subst hki
      have hyy : y' = y := by rw [hph] at hk; injection hk
      subst hyy
      rcases hM k _ hph with h1 | h1
      · exact Or.inl h1
      · right
        rw [← h1, segment_same] at hq
        rw [hposi, Set.mem_singleton_iff.mp hq]
    · rw [hposo k hki]; exact hM k y hk
  · by_cases hki : k = i
    · subst hki; rw [hphi] at hk; cases hk
    · rw [hpho k hki] at hk; rw [hlt, hposo k hki]; exact hM k y hk

/-- A change of the occupied points comes from a travelling M robot. -/
theorem esr_moved_M {n : ℕ} {g g' : NState n} {τs : Fin n → ℝ} {o : Fin n → Fin 3 × P}
    {e : Ev n P} (hg : g' = eventStep g τs o e)
    (hM : ∀ k y, g.ph k = .moving y → g.lt k = cM ∨ y = g.pos k)
    (hne : eventPoints g' ≠ eventPoints g) : ∃ j, g'.lt j = cM := by
  rcases esr_cases hg with rfl | ⟨i, -, -, hpos, -⟩ | ⟨i, τ, cf, r, -, -, hpos, -⟩ |
    ⟨i, y, q, hph, -, hq, hposi, hposo, hlt, -⟩ | ⟨i, y, hph, -, hposi, hposo, hlt, -⟩
  · exact absurd rfl hne
  · exact absurd (by unfold eventPoints; rw [hpos]) hne
  · exact absurd (by unfold eventPoints; rw [hpos]) hne
  · rcases hM i y hph with h1 | h1
    · exact ⟨i, by rw [hlt]; exact h1⟩
    · exfalso; apply hne
      rw [← h1, segment_same] at hq
      have hp : g'.pos = g.pos := funext fun k => by
        by_cases hki : k = i
        · subst hki; rw [hposi, Set.mem_singleton_iff.mp hq, h1]
        · exact hposo k hki
      unfold eventPoints; rw [hp]
  · rcases hM i y hph with h1 | h1
    · exact ⟨i, by rw [hlt]; exact h1⟩
    · exfalso; apply hne
      have hp : g'.pos = g.pos := funext fun k => by
        by_cases hki : k = i
        · subst hki; rw [hposi, h1]
        · exact hposo k hki
      unfold eventPoints; rw [hp]

/-! ### Phase 1: from the checkpoint to the first E -/

structure EsrInv1 {n : ℕ} (A : Finset P) (p0 : Fin n → P) (g : NState n) : Prop where
  track : ∀ k, EsrTrack A p0 g k
  mov : ∀ k y, g.ph k = .moving y → g.lt k = cM ∨ y = g.pos k
  sPos : ∀ k, g.lt k = cS → g.pos k = p0 k
  look : ∀ k τ cf r, g.ph k = .looked τ cf r → g.lt k ≠ cE ∧ (r.1 = cS → g.lt k = cS) ∧
    (r.1 = cE → ∀ j, g.lt j ≠ cS) ∧
    (r.2 = g.pos k ∨ (g.lt k = cS ∧ r.1 = cM ∧ ElectDest A (p0 k) r.2 ∧ r.2 ≠ p0 k))
  eS : (∃ j, g.lt j = cE) → ∀ j, g.lt j ≠ cS
  w : (∃ j, eventStop g j ≠ p0 j) ∨
    (∀ k, g.lt k = cS ∧ ∀ τ cf r, g.ph k = .looked τ cf r → r.1 = cS)

theorem esr_look1 {n : ℕ} {A : Finset P} {p0 : Fin n → P} {g : NState n} {i : Fin n} {b : Bool}
    {r : Fin 3 × P} (hA : A = Finset.univ.image p0) (h : EsrInv1 A p0 g)
    (hcol : ¬ Col (eventPoints g)) (hnoE : ∀ j, g.lt j ≠ cE)
    (hout : Out4 (eventSupport g) (g.pos i) (g.lt i) b r) :
    (r.1 = cS → g.lt i = cS) ∧ (r.1 = cE → ∀ j, g.lt j ≠ cS) ∧
    (r.2 = g.pos i ∨ (g.lt i = cS ∧ r.1 = cM ∧ ElectDest A (p0 i) r.2 ∧ r.2 ≠ p0 i)) ∧
    ((∀ k, g.lt k = cS) →
      (r.1 = cS ∧ r.2 = g.pos i) ∨ (r.1 = cM ∧ ElectDest A (p0 i) r.2 ∧ r.2 ≠ p0 i)) := by
  obtain ⟨d, hd, rfl⟩ := esr_out hcol hout
  have hE : ¬ HasC (eventSupport g) cE := fun h' => by
    obtain ⟨j, hj⟩ := (esr_hasC g cE).1 h'; exact hnoE j hj
  have h3 : ¬ (HasC (eventSupport g) cS ∧ HasC (eventSupport g) cM ∧
      HasC (eventSupport g) cE) := fun h' => hE h'.2.2
  have ho : HasC (eventSupport g) (g.lt i) := (esr_hasC g _).2 ⟨i, rfl⟩
  obtain ⟨g1, g2, g3, -⟩ := esr_sim_gen (x := g.pos i) (d := d) h3 ho
  have hallS : ¬ HasC (eventSupport g) cM → ∀ k, g.lt k = cS := fun hM k => by
    rcases esr_col3 (g.lt k) with h' | h' | h'
    · exact h'
    · exact absurd ((esr_hasC g cM).2 ⟨k, h'⟩) hM
    · exact absurd h' (hnoE k)
  have hptsA : (∀ k, g.lt k = cS) → eventPoints g = A := fun hS => by
    rw [hA]; unfold eventPoints; congr 1; funext k; exact h.sPos k (hS k)
  refine ⟨fun h1 => hallS (g2 h1) i, fun h1 j hj => (g3 h1).1 ((esr_hasC g cS).2 ⟨j, hj⟩),
    ?_, fun hS => ?_⟩
  · rcases g1 with h1 | ⟨hM, -, hr, hdx⟩
    · exact Or.inl h1
    · have hS := hallS hM
      have hpi := h.sPos i (hS i)
      rw [hptsA hS, hpi] at hd
      rw [hr]; exact Or.inr ⟨hS i, rfl, hd, by rw [← hpi]; exact hdx⟩
  · have hM : ¬ HasC (eventSupport g) cM := fun h' => by
      obtain ⟨j, hj⟩ := (esr_hasC g cM).1 h'; rw [hS j] at hj; exact esr_SM hj
    have hpi := h.sPos i (hS i)
    rw [esr_sim_allS hM hE]
    split_ifs with hdx
    · right; rw [hptsA hS, hpi] at hd; exact ⟨rfl, hd, by rw [← hpi]; exact hdx⟩
    · left; exact ⟨hS i, rfl⟩

theorem esr_inv1_step {n : ℕ} {A : Finset P} {p0 : Fin n → P} {g g' : NState n} {τs : Fin n → ℝ}
    {o : Fin n → Fin 3 × P} {e : Ev n P} (hg : g' = eventStep g τs o e)
    (hA : A = Finset.univ.image p0) (h : EsrInv1 A p0 g) (hsnap : EsrSnap g)
    (hcol : ¬ Col (eventPoints g)) (hnoE : ∀ j, g.lt j ≠ cE)
    (hlegal : ∀ i, e = .look i → g.ph i = .idle →
      ∃ b, Out4 (eventSupport g) (g.pos i) (g.lt i) b (o i)) :
    EsrInv1 A p0 g' := by
  have hLk : ∀ i, e = .look i → g.ph i = .idle →
      ((o i).1 = cS → g.lt i = cS) ∧ ((o i).1 = cE → ∀ j, g.lt j ≠ cS) ∧
      ((o i).2 = g.pos i ∨
        (g.lt i = cS ∧ (o i).1 = cM ∧ ElectDest A (p0 i) (o i).2 ∧ (o i).2 ≠ p0 i)) ∧
      ((∀ k, g.lt k = cS) → ((o i).1 = cS ∧ (o i).2 = g.pos i) ∨
        ((o i).1 = cM ∧ ElectDest A (p0 i) (o i).2 ∧ (o i).2 ≠ p0 i)) :=
    fun i he hid => by
      obtain ⟨b, hb⟩ := hlegal i he hid
      exact esr_look1 hA h hcol hnoE hb
  have htr := esr_track_step hg h.track (fun i he hid => by
    rcases (hLk i he hid).2.2.1 with h1 | ⟨hS, -, hd, -⟩
    · exact Or.inl h1
    · exact Or.inr ⟨h.sPos i hS, hd⟩)
  have hmv := esr_mov_step hg h.mov (fun k τ cf r hk => by
    rcases (h.look k τ cf r hk).2.2.2 with h1 | ⟨-, h1, -⟩
    · right; rw [hsnap k τ cf r hk, h1]; simp [eventSnap, esr_stop_self]
    · exact Or.inl h1)
  rcases esr_cases hg with rfl | ⟨i, hid, he, hpos, hlt, hphi, hpho⟩ |
    ⟨i, τ, cf, r, hph, he, hpos, hlti, hlto, hphi, hpho⟩ |
    ⟨i, y, q, hph, he, hq, hposi, hposo, hlt, hpheq⟩ |
    ⟨i, y, hph, he, hposi, hposo, hlt, hphi, hpho⟩
  · exact h
  · obtain ⟨L1, L2, L3, L4⟩ := hLk i he hid
    refine ⟨htr, hmv, ?_, ?_, ?_, ?_⟩
    · intro k hk; rw [hpos]; rw [hlt] at hk; exact h.sPos k hk
    · intro k τ' cf' r' hk
      rw [hlt, hpos]
      by_cases hki : k = i
      · subst hki; rw [hphi] at hk; cases hk
        exact ⟨hnoE k, L1, L2, L3⟩
      · rw [hpho k hki] at hk; exact h.look k τ' cf' r' hk
    · rw [hlt]; exact h.eS
    · rcases h.w with ⟨j, hj⟩ | hall
      · left; refine ⟨j, ?_⟩
        by_cases hji : j = i
        · subst hji
          rw [esr_stop_looked hphi]
          rw [esr_stop_idle hid] at hj
          rcases L3 with h1 | ⟨hS, -⟩
          · simp only [eventSnap]; rw [h1, esr_stop_self]; exact hj
          · exact absurd (h.sPos j hS) hj
        · rw [esr_stop_eq (congrFun hpos j) (hpho j hji)]; exact hj
      · rcases L4 (fun k => (hall k).1) with ⟨h1, -⟩ | ⟨-, -, hdx⟩
        · right; intro k; rw [hlt]; refine ⟨(hall k).1, fun τ' cf' r' hk => ?_⟩
          by_cases hki : k = i
          · subst hki; rw [hphi] at hk; cases hk; exact h1
          · rw [hpho k hki] at hk; exact (hall k).2 τ' cf' r' hk
        · left; refine ⟨i, ?_⟩
          rw [esr_stop_looked hphi]; simp only [eventSnap]
          rw [h.sPos i (hall i).1]; exact esr_stop_ne _ hdx
  · obtain ⟨-, hl2, hl3, -⟩ := h.look i τ cf r hph
    have hst := esr_stop_same hg (fun k h => by rw [he] at h; cases h)
    have noS' : (∀ j, g.lt j ≠ cS) → r.1 ≠ cS → ∀ j, g'.lt j ≠ cS := fun hn hr j => by
      by_cases hji : j = i
      · subst hji; rw [hlti]; exact hr
      · rw [hlto j hji]; exact hn j
    refine ⟨htr, hmv, ?_, ?_, ?_, ?_⟩
    · intro k hk; rw [hpos]
      by_cases hki : k = i
      · subst hki; rw [hlti] at hk; exact h.sPos k (hl2 hk)
      · rw [hlto k hki] at hk; exact h.sPos k hk
    · intro k τ' cf' r' hk
      by_cases hki : k = i
      · subst hki; rw [hphi] at hk; cases hk
      · rw [hpho k hki] at hk
        obtain ⟨m1, m2, m3, m4⟩ := h.look k τ' cf' r' hk
        rw [hlto k hki, hpos]
        exact ⟨m1, m2, fun h1 => noS' (m3 h1) (fun hr => m3 h1 i (hl2 hr)), m4⟩
    · rintro ⟨j, hj⟩
      by_cases hji : j = i
      · subst hji; rw [hlti] at hj
        exact noS' (hl3 hj) (by rw [hj]; exact esr_SE.symm)
      · rw [hlto j hji] at hj; exact absurd hj (hnoE j)
    · rcases h.w with ⟨j, hj⟩ | hall
      · left; exact ⟨j, by rw [hst j]; exact hj⟩
      · right; intro k
        have hr1 : r.1 = cS := (hall i).2 τ cf r hph
        by_cases hki : k = i
        · subst hki; rw [hlti, hphi]; exact ⟨hr1, fun _ _ _ h => by cases h⟩
        · rw [hlto k hki, hpho k hki]; exact hall k
  · have hst := esr_stop_same hg (fun k h => by rw [he] at h; cases h)
    refine ⟨htr, hmv, ?_, ?_, ?_, ?_⟩
    · intro k hk; rw [hlt] at hk
      by_cases hki : k = i
      · subst hki; rw [hposi]
        rcases h.mov k y hph with h1 | h1
        · rw [hk] at h1; exact absurd h1 esr_SM
        · rw [← h1, segment_same] at hq
          rw [Set.mem_singleton_iff.mp hq, h1]; exact h.sPos k hk
      · rw [hposo k hki]; exact h.sPos k hk
    · intro k τ' cf' r' hk; rw [hpheq] at hk; rw [hlt]
      by_cases hki : k = i
      · subst hki; rw [hph] at hk; cases hk
      · rw [hposo k hki]; exact h.look k τ' cf' r' hk
    · rw [hlt]; exact h.eS
    · rcases h.w with ⟨j, hj⟩ | hall
      · left; exact ⟨j, by rw [hst j]; exact hj⟩
      · right; intro k; rw [hlt, hpheq]; exact hall k
  · have hst := esr_stop_same hg (fun k h => by rw [he] at h; cases h)
    refine ⟨htr, hmv, ?_, ?_, ?_, ?_⟩
    · intro k hk; rw [hlt] at hk
      by_cases hki : k = i
      · subst hki; rw [hposi]
        rcases h.mov k y hph with h1 | h1
        · rw [hk] at h1; exact absurd h1 esr_SM
        · rw [h1]; exact h.sPos k hk
      · rw [hposo k hki]; exact h.sPos k hk
    · intro k τ' cf' r' hk
      by_cases hki : k = i
      · subst hki; rw [hphi] at hk; cases hk
      · rw [hpho k hki] at hk; rw [hlt, hposo k hki]; exact h.look k τ' cf' r' hk
    · rw [hlt]; exact h.eS
    · rcases h.w with ⟨j, hj⟩ | hall
      · left; exact ⟨j, by rw [hst j]; exact hj⟩
      · right; intro k
        by_cases hki : k = i
        · subst hki; rw [hlt, hphi]; exact ⟨(hall k).1, fun _ _ _ h => by cases h⟩
        · rw [hlt, hpho k hki]; exact hall k

/-! ### Phase 2: from the first E to the all-S checkpoint -/

structure EsrInv2 {n : ℕ} (A : Finset P) (p0 : Fin n → P) (g : NState n) : Prop where
  track : ∀ k, EsrTrack A p0 g k
  mov : ∀ k y, g.ph k = .moving y → g.lt k = cM ∨ y = g.pos k
  sNoM : ∀ k, g.lt k = cS → ∀ j, g.lt j ≠ cM
  look : ∀ k τ cf r, g.ph k = .looked τ cf r → r.2 = g.pos k ∧
    (r.1 = cS → ∀ j, g.lt j ≠ cM) ∧ (r.1 = cM → g.lt k = cM) ∧ (g.lt k = cS → r.1 = cS)
  moved : ∃ j, eventStop g j ≠ p0 j

theorem esr_look2 {n : ℕ} {A : Finset P} {p0 : Fin n → P} {g : NState n} {i : Fin n} {b : Bool}
    {r : Fin 3 × P} (h : EsrInv2 A p0 g) (hcol : ¬ Col (eventPoints g))
    (hnS : ¬ ∀ j, g.lt j = cS) (hout : Out4 (eventSupport g) (g.pos i) (g.lt i) b r) :
    r.2 = g.pos i ∧ (r.1 = cS → ∀ j, g.lt j ≠ cM) ∧ (r.1 = cM → g.lt i = cM) ∧
      (g.lt i = cS → r.1 = cS) := by
  obtain ⟨d, -, rfl⟩ := esr_out hcol hout
  have h3 : ¬ (HasC (eventSupport g) cS ∧ HasC (eventSupport g) cM ∧
      HasC (eventSupport g) cE) := fun ⟨a, b, _⟩ => by
    obtain ⟨j, hj⟩ := (esr_hasC g cS).1 a
    obtain ⟨k, hk⟩ := (esr_hasC g cM).1 b
    exact h.sNoM j hj k hk
  have ho : HasC (eventSupport g) (g.lt i) := (esr_hasC g _).2 ⟨i, rfl⟩
  obtain ⟨g1, g2, -, g4⟩ := esr_sim_gen (x := g.pos i) (d := d) h3 ho
  have hnotboth : ¬ HasC (eventSupport g) cM → ¬ HasC (eventSupport g) cE → False :=
    fun hM hE => hnS (fun k => by
      rcases esr_col3 (g.lt k) with h' | h' | h'
      · exact h'
      · exact absurd ((esr_hasC g cM).2 ⟨k, h'⟩) hM
      · exact absurd ((esr_hasC g cE).2 ⟨k, h'⟩) hE)
  refine ⟨?_, fun h1 j hj => g2 h1 ((esr_hasC g cM).2 ⟨j, hj⟩), fun h1 => ?_, fun h1 => ?_⟩
  · rcases g1 with h1 | ⟨hM, hE, -, -⟩
    · exact h1
    · exact (hnotboth hM hE).elim
  · rcases g4 h1 with h2 | hE
    · exact h2
    · rcases esr_col3 (g.lt i) with h' | h' | h'
      · exfalso; refine hnotboth (fun hM => ?_) hE
        obtain ⟨j, hj⟩ := (esr_hasC g cM).1 hM; exact h.sNoM i h' j hj
      · exact h'
      · exact absurd ((esr_hasC g cE).2 ⟨i, h'⟩) hE
  · have hM : ¬ HasC (eventSupport g) cM := fun hM => by
      obtain ⟨j, hj⟩ := (esr_hasC g cM).1 hM; exact h.sNoM i h1 j hj
    by_cases hE : HasC (eventSupport g) cE
    · exact esr_sim_toS hM hE
    · exact (hnotboth hM hE).elim

theorem esr_inv2_step {n : ℕ} {A : Finset P} {p0 : Fin n → P} {g g' : NState n} {τs : Fin n → ℝ}
    {o : Fin n → Fin 3 × P} {e : Ev n P} (hg : g' = eventStep g τs o e)
    (h : EsrInv2 A p0 g) (hsnap : EsrSnap g) (hcol : ¬ Col (eventPoints g))
    (hnS : ¬ ∀ j, g.lt j = cS)
    (hlegal : ∀ i, e = .look i → g.ph i = .idle →
      ∃ b, Out4 (eventSupport g) (g.pos i) (g.lt i) b (o i)) :
    EsrInv2 A p0 g' := by
  have hLk : ∀ i, e = .look i → g.ph i = .idle →
      (o i).2 = g.pos i ∧ ((o i).1 = cS → ∀ j, g.lt j ≠ cM) ∧ ((o i).1 = cM → g.lt i = cM) ∧
        (g.lt i = cS → (o i).1 = cS) := fun i he hid => by
    obtain ⟨b, hb⟩ := hlegal i he hid
    exact esr_look2 h hcol hnS hb
  have htr := esr_track_step hg h.track (fun i he hid => Or.inl (hLk i he hid).1)
  have hmv := esr_mov_step hg h.mov (fun k τ cf r hk => Or.inr (by
    rw [hsnap k τ cf r hk, (h.look k τ cf r hk).1]; simp [eventSnap, esr_stop_self]))
  rcases esr_cases hg with rfl | ⟨i, hid, he, hpos, hlt, hphi, hpho⟩ |
    ⟨i, τ, cf, r, hph, he, hpos, hlti, hlto, hphi, hpho⟩ |
    ⟨i, y, q, hph, he, hq, hposi, hposo, hlt, hpheq⟩ |
    ⟨i, y, hph, he, hposi, hposo, hlt, hphi, hpho⟩
  · exact h
  · obtain ⟨L1, L2, L3, L4⟩ := hLk i he hid
    refine ⟨htr, hmv, ?_, ?_, ?_⟩
    · rw [hlt]; exact h.sNoM
    · intro k τ' cf' r' hk
      rw [hlt, hpos]
      by_cases hki : k = i
      · subst hki; rw [hphi] at hk; cases hk; exact ⟨L1, L2, L3, L4⟩
      · rw [hpho k hki] at hk; exact h.look k τ' cf' r' hk
    · obtain ⟨j, hj⟩ := h.moved
      refine ⟨j, ?_⟩
      by_cases hji : j = i
      · subst hji
        rw [esr_stop_looked hphi]; rw [esr_stop_idle hid] at hj
        simp only [eventSnap]; rw [L1, esr_stop_self]; exact hj
      · rw [esr_stop_eq (congrFun hpos j) (hpho j hji)]; exact hj
  · have hl := h.look i τ cf r hph
    have hst := esr_stop_same hg (fun k h => by rw [he] at h; cases h)
    have Msub : ∀ j, g'.lt j = cM → g.lt j = cM := fun j hj => by
      by_cases hji : j = i
      · subst hji; rw [hlti] at hj; exact hl.2.2.1 hj
      · rw [hlto j hji] at hj; exact hj
    refine ⟨htr, hmv, ?_, ?_, ?_⟩
    · intro k hk j hj
      have hj' := Msub j hj
      by_cases hki : k = i
      · subst hki; rw [hlti] at hk; exact hl.2.1 hk j hj'
      · rw [hlto k hki] at hk; exact h.sNoM k hk j hj'
    · intro k τ' cf' r' hk
      by_cases hki : k = i
      · subst hki; rw [hphi] at hk; cases hk
      · rw [hpho k hki] at hk
        obtain ⟨m1, m2, m3, m4⟩ := h.look k τ' cf' r' hk
        rw [hlto k hki, hpos]
        exact ⟨m1, fun h1 j hj => m2 h1 j (Msub j hj), m3, m4⟩
    · obtain ⟨j, hj⟩ := h.moved; exact ⟨j, by rw [hst j]; exact hj⟩
  · have hst := esr_stop_same hg (fun k h => by rw [he] at h; cases h)
    refine ⟨htr, hmv, ?_, ?_, ?_⟩
    · rw [hlt]; exact h.sNoM
    · intro k τ' cf' r' hk; rw [hpheq] at hk; rw [hlt]
      by_cases hki : k = i
      · subst hki; rw [hph] at hk; cases hk
      · rw [hposo k hki]; exact h.look k τ' cf' r' hk
    · obtain ⟨j, hj⟩ := h.moved; exact ⟨j, by rw [hst j]; exact hj⟩
  · have hst := esr_stop_same hg (fun k h => by rw [he] at h; cases h)
    refine ⟨htr, hmv, ?_, ?_, ?_⟩
    · rw [hlt]; exact h.sNoM
    · intro k τ' cf' r' hk
      by_cases hki : k = i
      · subst hki; rw [hphi] at hk; cases hk
      · rw [hpho k hki] at hk; rw [hlt, hposo k hki]; exact h.look k τ' cf' r' hk
    · obtain ⟨j, hj⟩ := h.moved; exact ⟨j, by rw [hst j]; exact hj⟩

theorem esr_inv2_of_inv1 {n : ℕ} {A : Finset P} {p0 : Fin n → P} {g : NState n}
    (h : EsrInv1 A p0 g) (hE : ∃ j, g.lt j = cE) : EsrInv2 A p0 g := by
  have noS := h.eS hE
  refine ⟨h.track, h.mov, fun k hk => absurd hk (noS k), fun k τ cf r hk => ?_, ?_⟩
  · obtain ⟨m1, m2, -, m4⟩ := h.look k τ cf r hk
    refine ⟨m4.resolve_right (fun hh => noS k hh.1), fun h1 => absurd (m2 h1) (noS k),
      fun _ => ?_, fun h1 => absurd h1 (noS k)⟩
    rcases esr_col3 (g.lt k) with h' | h' | h'
    · exact absurd h' (noS k)
    · exact h'
    · exact absurd h' m1
  · rcases h.w with hj | hall
    · exact hj
    · obtain ⟨j, hj⟩ := hE; rw [(hall j).1] at hj; exact absurd hj esr_SE

/-! ### The two endings -/

theorem esr_trace {n : ℕ} {A : Finset P} {p0 : Fin n → P} {g : NState n}
    (hA : A = Finset.univ.image p0) (hoff : ¬ Col A) (ht : ∀ k, EsrTrack A p0 g k) :
    ∃ p : Fin n → P, ¬ Col (Finset.univ.image p) ∧
      (∀ i, eventStop g i = p i ∨
        ∃ d, ElectDest (Finset.univ.image p) (p i) d ∧ eventStop g i ∈ segment ℝ (p i) d) ∧
      ∀ i, g.pos i ∈ segment ℝ (p i) (eventStop g i) := by
  subst hA
  refine ⟨p0, hoff, fun k => ?_, fun k => (ht k).2⟩
  rcases (ht k).1 with h1 | ⟨d, hd, hs, -⟩
  · exact Or.inl h1
  · exact Or.inr ⟨d, hd, hs⟩

theorem esr_exit1 {n : ℕ} {A : Finset P} {p0 : Fin n → P} {g : NState n}
    (hA : A = Finset.univ.image p0) (hoff : ¬ Col A) (h : EsrInv1 A p0 g)
    (hsnap : EsrSnap g) (hcol : Col (eventPoints g)) (hM : ∃ j, g.lt j = cM) :
    ElectionExit g := by
  refine ⟨hcol, ⟨hM, ?_, h.mov, ?_⟩, esr_trace hA hoff h.track⟩
  · by_cases hE : ∃ j, g.lt j = cE
    · exact Or.inr (h.eS hE)
    · push Not at hE; exact Or.inl hE
  · intro k τ cf r hk
    refine ⟨hsnap k τ cf r hk, ?_⟩
    obtain ⟨m1, m2, m3, m4⟩ := h.look k τ cf r hk
    rcases esr_col3 r.1 with h1 | h1 | h1
    · left
      exact ⟨m4.resolve_right (fun hh => by rw [h1] at hh; exact esr_SM hh.2.1),
        Or.inl (by rw [h1, m2 h1])⟩
    · rcases esr_col3 (g.lt k) with h2 | h2 | h2
      · right; exact ⟨h2, h1⟩
      · left
        exact ⟨m4.resolve_right (fun hh => by rw [h2] at hh; exact esr_SM hh.1.symm),
          Or.inl (by rw [h1, h2])⟩
      · exact absurd h2 m1
    · have noS := m3 h1
      left
      refine ⟨m4.resolve_right (fun hh => noS k hh.1), Or.inr ⟨?_, h1, noS⟩⟩
      rcases esr_col3 (g.lt k) with h2 | h2 | h2
      · exact absurd h2 (noS k)
      · exact h2
      · exact absurd h2 m1

theorem esr_exit2 {n : ℕ} {A : Finset P} {p0 : Fin n → P} {g : NState n}
    (hA : A = Finset.univ.image p0) (hoff : ¬ Col A) (h : EsrInv2 A p0 g)
    (hsnap : EsrSnap g) (hcol : Col (eventPoints g)) (hM : ∃ j, g.lt j = cM) :
    ElectionExit g := by
  have noS : ∀ j, g.lt j ≠ cS := fun j hj => by
    obtain ⟨m, hm⟩ := hM; exact h.sNoM j hj m hm
  refine ⟨hcol, ⟨hM, Or.inr noS, h.mov, ?_⟩, esr_trace hA hoff h.track⟩
  intro k τ cf r hk
  refine ⟨hsnap k τ cf r hk, Or.inl ⟨(h.look k τ cf r hk).1, ?_⟩⟩
  obtain ⟨-, m2, m3, -⟩ := h.look k τ cf r hk
  rcases esr_col3 r.1 with h1 | h1 | h1
  · obtain ⟨m, hm⟩ := hM; exact absurd hm (m2 h1 m)
  · left; rw [h1, m3 h1]
  · rcases esr_col3 (g.lt k) with h2 | h2 | h2
    · exact absurd h2 (noS k)
    · right; exact ⟨h2, h1, noS⟩
    · left; rw [h1, h2]

theorem esr_final {n : ℕ} {A : Finset P} {p0 : Fin n → P} {g : NState n} (h : EsrInv2 A p0 g)
    (hsnap : EsrSnap g) (hall : ∀ j, g.lt j = cS) :
    Quiet g cS ∧ (∃ i, g.pos i ≠ p0 i) ∧
      ∀ i, g.pos i = p0 i ∨ ∃ d, ElectDest A (p0 i) d ∧ g.pos i ∈ segment ℝ (p0 i) d ∧
        (g.pos i = d ∨ 1 ≤ dist (p0 i) (g.pos i)) := by
  have hstat : ∀ k, Stationary g k := fun k => by
    unfold Stationary
    rcases hph : g.ph k with _ | ⟨τ, cf, r⟩ | y
    · trivial
    · exact ⟨by rw [hsnap k τ cf r hph]; rfl, (h.look k τ cf r hph).1⟩
    · rcases h.mov k y hph with h1 | h1
      · rw [hall k] at h1; exact absurd h1 esr_SM
      · exact h1
  have hstop : ∀ k, eventStop g k = g.pos k := fun k => esr_stop_stat (hstat k)
  refine ⟨fun k => ⟨hall k, hstat k, fun τ cf r hk => (h.look k τ cf r hk).2.2.2 (hall k)⟩,
    ?_, fun k => ?_⟩
  · obtain ⟨j, hj⟩ := h.moved; exact ⟨j, by rw [← hstop j]; exact hj⟩
  · have hR := (h.track k).1
    rw [hstop k] at hR
    exact hR

/-! ### Progress -/

theorem esr_eventually_all {n : ℕ} {Q : ℕ → Fin n → Prop} (a : ℕ) (hex : ∀ i, ∃ b ≥ a, Q b i)
    (hp : ∀ i t, a ≤ t → Q t i → Q (t + 1) i) : ∃ c ≥ a, ∀ i, ∀ t ≥ c, Q t i := by
  choose b hb hQ using hex
  refine ⟨a + Finset.univ.sup b, by omega, fun i t ht => ?_⟩
  have key : ∀ t, b i ≤ t → Q t i := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact hQ i
    | succ t ht ih => exact hp i t (le_trans (hb i) ht) ih
  exact key t (le_trans (Finset.le_sup (f := b) (Finset.mem_univ i)) (by omega))

theorem esr_phase1 {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ} {out : ℕ → Fin n → Fin 3 × P}
    {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A : Finset P} {p0 : Fin n → P} {T : ℕ}
    (hA : A = Finset.univ.image p0) (hoff : ¬ Col A)
    (enabled : ∃ x ∈ A, ∃ d, ElectDest A x d ∧ d ≠ x)
    (hinv : ∀ t ≥ T, EsrInv1 A p0 (g t))
    (hH : ∀ t ≥ T, ¬ Col (eventPoints (g t)) ∧ ∀ j, (g t).lt j ≠ cE) : False := by
  have hpers : ∀ j t, T ≤ t → (g t).lt j = cM → (g (t + 1)).lt j = cM := by
    intro j t ht hj
    rcases esr_lt_step (hr.step t) j with h1 | ⟨τ, cf, r, hph, h1⟩
    · rw [h1]; exact hj
    · rw [h1]
      obtain ⟨-, m2, -, -⟩ := (hinv t ht).look j τ cf r hph
      rcases esr_col3 r.1 with h2 | h2 | h2
      · rw [m2 h2] at hj; exact absurd hj esr_SM
      · exact h2
      · exact absurd (h1.trans h2) ((hH (t + 1) (by omega)).2 j)
  have hpersAll : ∀ j a, T ≤ a → (g a).lt j = cM → ∀ t ≥ a, (g t).lt j = cM := by
    intro j a ha hj t ht
    induction t, ht using Nat.le_induction with
    | base => exact hj
    | succ t ht ih => exact hpers j t (by omega) ih
  have hfirst : ∃ a ≥ T, ∃ j, (g a).lt j = cM := by
    obtain ⟨x, hx, d, hd, hdx⟩ := enabled
    rw [hA] at hx
    obtain ⟨i0, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨s, hs, he, hid, s', hs', hlt⟩ := esr_cycle hr i0 T
    by_cases hM : ∃ j, (g s).lt j = cM
    · exact ⟨s, hs, hM⟩
    · push Not at hM
      have hallS : ∀ k, (g s).lt k = cS := fun k => by
        rcases esr_col3 ((g s).lt k) with h | h | h
        · exact h
        · exact absurd h (hM k)
        · exact absurd h ((hH s hs).2 k)
      have hpos : (g s).pos = p0 := funext fun k => (hinv s hs).sPos k (hallS k)
      obtain ⟨b, hb⟩ := hr.legalLook s i0 he hid
      obtain ⟨d', hd', hout⟩ := esr_out (hH s hs).1 hb
      have hpts : eventPoints (g s) = A := by rw [hA]; unfold eventPoints; rw [hpos]
      rw [hpts, hpos] at hd'
      have hM' : ¬ HasC (eventSupport (g s)) cM := fun h => by
        obtain ⟨j, hj⟩ := (esr_hasC _ _).1 h; exact hM j hj
      have hE' : ¬ HasC (eventSupport (g s)) cE := fun h => by
        obtain ⟨j, hj⟩ := (esr_hasC _ _).1 h; exact (hH s hs).2 j hj
      rw [esr_sim_allS hM' hE', hpos, ite_eq_left (esr_elect_ne hd hdx hd')] at hout
      exact ⟨s' + 1, by omega, i0, by rw [hlt, hout]⟩
  obtain ⟨a, ha, j0, hj0⟩ := hfirst
  have hevery : ∀ i, ∃ b ≥ a, (g b).lt i = cM := by
    intro i
    obtain ⟨s, hs, he, hid, s', hs', hlt⟩ := esr_cycle hr i a
    by_cases hi : (g s).lt i = cM
    · exact ⟨s, hs, hi⟩
    · obtain ⟨b, hb⟩ := hr.legalLook s i he hid
      obtain ⟨d', -, hout⟩ := esr_out (hH s (by omega)).1 hb
      have hS : HasC (eventSupport (g s)) cS := (esr_hasC _ _).2 ⟨i, by
        rcases esr_col3 ((g s).lt i) with h | h | h
        · exact h
        · exact absurd h hi
        · exact absurd h ((hH s (by omega)).2 i)⟩
      have hM : HasC (eventSupport (g s)) cM :=
        (esr_hasC _ _).2 ⟨j0, hpersAll j0 a ha hj0 s hs⟩
      have hE : ¬ HasC (eventSupport (g s)) cE := fun h => by
        obtain ⟨j, hj⟩ := (esr_hasC _ _).1 h; exact (hH s (by omega)).2 j hj
      refine ⟨s' + 1, by omega, ?_⟩
      rw [hlt, hout]; exact esr_sim_toM hS hM hE
  obtain ⟨c, hc, hall⟩ := esr_eventually_all (Q := fun t i => (g t).lt i = cM) a hevery
    (fun i t ht hi => hpers i t (by omega) hi)
  have hne : ∃ _ : Fin n, True := by
    by_contra h0
    push Not at h0
    apply hoff; rw [hA]; unfold Col
    intro x hx
    obtain ⟨i, -, -⟩ := Finset.mem_image.mp hx
    exact (h0 i).elim
  obtain ⟨i0, -⟩ := hne
  obtain ⟨s, hs, he, hid, s', hs', hlt⟩ := esr_cycle hr i0 c
  obtain ⟨b, hb⟩ := hr.legalLook s i0 he hid
  obtain ⟨d', -, hout⟩ := esr_out (hH s (by omega)).1 hb
  have hS : ¬ HasC (eventSupport (g s)) cS := fun h => by
    obtain ⟨j, hj⟩ := (esr_hasC _ _).1 h
    have := hall j s hs
    rw [hj] at this; exact esr_SM this
  have hM : HasC (eventSupport (g s)) cM := (esr_hasC _ _).2 ⟨i0, hall i0 s hs⟩
  have hfin := (hH (s' + 1) (by omega)).2 i0
  rw [hlt, hout] at hfin
  exact hfin (esr_sim_toE hS hM)

theorem esr_phase2 {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ} {out : ℕ → Fin n → Fin 3 × P}
    {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {A : Finset P} {p0 : Fin n → P} {t1 : ℕ}
    (hinv : ∀ t ≥ t1, EsrInv2 A p0 (g t))
    (hH : ∀ t ≥ t1, ¬ Col (eventPoints (g t)) ∧ ¬ ∀ j, (g t).lt j = cS) : False := by
  have hpersN : ∀ j t, t1 ≤ t → (g t).lt j ≠ cM → (g (t + 1)).lt j ≠ cM := by
    intro j t ht hj
    rcases esr_lt_step (hr.step t) j with h1 | ⟨τ, cf, r, hph, h1⟩
    · rw [h1]; exact hj
    · rw [h1]; intro h2; exact hj (((hinv t ht).look j τ cf r hph).2.2.1 h2)
  have hevN : ∀ i, ∃ b ≥ t1, (g b).lt i ≠ cM := by
    intro i
    obtain ⟨s, hs, he, hid, s', hs', hlt⟩ := esr_cycle hr i t1
    by_cases hi : (g s).lt i = cM
    · obtain ⟨b, hb⟩ := hr.legalLook s i he hid
      obtain ⟨d', -, hout⟩ := esr_out (hH s hs).1 hb
      have hS : ¬ HasC (eventSupport (g s)) cS := fun h => by
        obtain ⟨j, hj⟩ := (esr_hasC _ _).1 h; exact (hinv s hs).sNoM j hj i hi
      have hM : HasC (eventSupport (g s)) cM := (esr_hasC _ _).2 ⟨i, hi⟩
      refine ⟨s' + 1, by omega, ?_⟩
      rw [hlt, hout, esr_sim_toE hS hM]; exact esr_ME.symm
    · exact ⟨s, hs, hi⟩
  obtain ⟨c1, hc1, hallN⟩ := esr_eventually_all (Q := fun t i => (g t).lt i ≠ cM) t1 hevN
    (fun i t ht hi => hpersN i t ht hi)
  have hpersS : ∀ j t, t1 ≤ t → (g t).lt j = cS → (g (t + 1)).lt j = cS := by
    intro j t ht hj
    rcases esr_lt_step (hr.step t) j with h1 | ⟨τ, cf, r, hph, h1⟩
    · rw [h1]; exact hj
    · rw [h1]; exact ((hinv t ht).look j τ cf r hph).2.2.2 hj
  have hevS : ∀ i, ∃ b ≥ c1, (g b).lt i = cS := by
    intro i
    obtain ⟨s, hs, he, hid, s', hs', hlt⟩ := esr_cycle hr i c1
    by_cases hi : (g s).lt i = cS
    · exact ⟨s, hs, hi⟩
    · have hiE : (g s).lt i = cE := by
        rcases esr_col3 ((g s).lt i) with h | h | h
        · exact absurd h hi
        · exact absurd h (hallN i s hs)
        · exact h
      obtain ⟨b, hb⟩ := hr.legalLook s i he hid
      obtain ⟨d', -, hout⟩ := esr_out (hH s (by omega)).1 hb
      have hM : ¬ HasC (eventSupport (g s)) cM := fun h => by
        obtain ⟨j, hj⟩ := (esr_hasC _ _).1 h; exact hallN j s hs hj
      have hE : HasC (eventSupport (g s)) cE := (esr_hasC _ _).2 ⟨i, hiE⟩
      exact ⟨s' + 1, by omega, by rw [hlt, hout, esr_sim_toS hM hE]⟩
  obtain ⟨c2, hc2, hallS⟩ := esr_eventually_all (Q := fun t i => (g t).lt i = cS) c1 hevS
    (fun i t ht hi => hpersS i t (by omega) hi)
  exact (hH c2 (by omega)).2 (fun j => hallS j c2 le_rfl)

theorem esr_inv1_init {n : ℕ} {g : NState n} (hS : Quiet g cS) : EsrInv1 (eventPoints g) g.pos g := by
  have hst : ∀ k, eventStop g k = g.pos k := fun k => esr_stop_stat (hS k).2.1
  refine ⟨fun k => ?_, fun k y hk => ?_, fun k _ => rfl, fun k τ cf r hk => ?_,
    fun ⟨j, hj⟩ => absurd ((hS j).1.symm.trans hj) esr_SE,
    Or.inr fun k => ⟨(hS k).1, (hS k).2.2⟩⟩
  · unfold EsrTrack; rw [hst k]; exact ⟨Or.inl rfl, left_mem_segment ℝ _ _⟩
  · have h2 := (hS k).2.1; unfold Stationary at h2; simp only [hk] at h2; exact Or.inr h2
  · have h1 := (hS k).2.2 τ cf r hk
    have h2 := (hS k).2.1; unfold Stationary at h2; simp only [hk] at h2
    exact ⟨by rw [(hS k).1]; exact esr_SE, fun _ => (hS k).1,
      fun h => absurd (h1.symm.trans h) esr_SE, Or.inl h2.2⟩

theorem event_sim_round {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P}
    (hr : NRun g tr out ev) (hinit : EventInitial (g 0)) (T : ℕ) (hS : Quiet (g T) cS)
    (hoff : ¬ Col (eventPoints (g T)))
    (enabled : ∀ A : Finset P, ¬ Col A → ∃ x ∈ A, ∃ d, ElectDest A x d ∧ d ≠ x) :
    ∃ U > T, ElectionExit (g U) ∨
      (Quiet (g U) cS ∧ ¬ Col (eventPoints (g U)) ∧
        (∃ i, (g U).pos i ≠ (g T).pos i) ∧
        ∀ i, (g U).pos i = (g T).pos i ∨
          ∃ d, ElectDest (eventPoints (g T)) ((g T).pos i) d ∧
            (g U).pos i ∈ segment ℝ ((g T).pos i) d ∧
            ((g U).pos i = d ∨ 1 ≤ dist ((g T).pos i) ((g U).pos i))) := by
  have hA : eventPoints (g T) = Finset.univ.image (g T).pos := rfl
  have hsnap : ∀ t, EsrSnap (g t) := by
    intro t
    induction t with
    | zero => intro k τ cf r hk; rw [(hinit k).2] at hk; cases hk
    | succ t ih => exact esr_snap_step (hr.step t) ih
  have I1T : EsrInv1 (eventPoints (g T)) (g T).pos (g T) := esr_inv1_init hS
  have hstep1 : ∀ t, EsrInv1 (eventPoints (g T)) (g T).pos (g t) →
      ¬ Col (eventPoints (g t)) → (∀ j, (g t).lt j ≠ cE) →
      EsrInv1 (eventPoints (g T)) (g T).pos (g (t + 1)) :=
    fun t h hc hn => esr_inv1_step (hr.step t) hA h (hsnap t) hc hn
      (fun i he hid => hr.legalLook t i he hid)
  have hT0 : ¬ Col (eventPoints (g T)) ∧ ∀ j, (g T).lt j ≠ cE :=
    ⟨hoff, fun j => by rw [(hS j).1]; exact esr_SE⟩
  have hex1 : ∃ t, T < t ∧ (Col (eventPoints (g t)) ∨ ∃ j, (g t).lt j = cE) := by
    by_contra hno
    push Not at hno
    have hH : ∀ t ≥ T, ¬ Col (eventPoints (g t)) ∧ ∀ j, (g t).lt j ≠ cE := by
      intro t ht
      rcases Nat.eq_or_lt_of_le ht with rfl | hlt
      · exact hT0
      · exact hno t hlt
    have hinv : ∀ t ≥ T, EsrInv1 (eventPoints (g T)) (g T).pos (g t) := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact I1T
      | succ t ht ih => exact hstep1 t ih (hH t ht).1 (hH t ht).2
    exact esr_phase1 hr hA hoff (enabled _ hoff) hinv hH
  obtain ⟨t1, ht1, hmin1⟩ : ∃ t1, (T < t1 ∧ (Col (eventPoints (g t1)) ∨ ∃ j, (g t1).lt j = cE)) ∧
      ∀ t < t1, ¬ (T < t ∧ (Col (eventPoints (g t)) ∨ ∃ j, (g t).lt j = cE)) :=
    ⟨Nat.find hex1, Nat.find_spec hex1, fun t h => Nat.find_min hex1 h⟩
  have hT1 : T < t1 := ht1.1
  have hbefore1 : ∀ t, T ≤ t → t < t1 →
      ¬ Col (eventPoints (g t)) ∧ ∀ j, (g t).lt j ≠ cE := by
    intro t ht htt
    rcases Nat.eq_or_lt_of_le ht with rfl | hlt
    · exact hT0
    · have := hmin1 t htt
      push Not at this
      exact this hlt
  have hinv1 : ∀ t, T ≤ t → t ≤ t1 → EsrInv1 (eventPoints (g T)) (g T).pos (g t) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro _; exact I1T
    | succ t ht ih =>
      intro h1
      exact hstep1 t (ih (by omega)) (hbefore1 t ht (by omega)).1 (hbefore1 t ht (by omega)).2
  by_cases hc1 : Col (eventPoints (g t1))
  · obtain ⟨u, hu⟩ : ∃ u, t1 = u + 1 := ⟨t1 - 1, by omega⟩
    have hTu : T ≤ u := by omega
    have hc1' : Col (eventPoints (g (u + 1))) := by rw [← hu]; exact hc1
    have hM : ∃ j, (g (u + 1)).lt j = cM :=
      esr_moved_M (hr.step u) (hinv1 u hTu (by omega)).mov
        (fun h => (hbefore1 u hTu (by omega)).1 (by rw [← h]; exact hc1'))
    rw [← hu] at hM
    exact ⟨t1, hT1, Or.inl (esr_exit1 hA hoff (hinv1 t1 (by omega) le_rfl) (hsnap t1) hc1 hM)⟩
  have hE1 : ∃ j, (g t1).lt j = cE := ht1.2.resolve_left hc1
  have I2 := esr_inv2_of_inv1 (hinv1 t1 (by omega) le_rfl) hE1
  have hstep2 : ∀ t, EsrInv2 (eventPoints (g T)) (g T).pos (g t) →
      ¬ Col (eventPoints (g t)) → (¬ ∀ j, (g t).lt j = cS) →
      EsrInv2 (eventPoints (g T)) (g T).pos (g (t + 1)) :=
    fun t h hc hn => esr_inv2_step (hr.step t) h (hsnap t) hc hn
      (fun i he hid => hr.legalLook t i he hid)
  have hex2 : ∃ t, t1 ≤ t ∧ (Col (eventPoints (g t)) ∨ ∀ j, (g t).lt j = cS) := by
    by_contra hno
    have hH : ∀ t ≥ t1, ¬ Col (eventPoints (g t)) ∧ ¬ ∀ j, (g t).lt j = cS :=
      fun t ht => ⟨fun h => hno ⟨t, ht, Or.inl h⟩, fun h => hno ⟨t, ht, Or.inr h⟩⟩
    have hinv : ∀ t ≥ t1, EsrInv2 (eventPoints (g T)) (g T).pos (g t) := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact I2
      | succ t ht ih => exact hstep2 t ih (hH t ht).1 (hH t ht).2
    exact esr_phase2 hr hinv hH
  obtain ⟨t2, ht2, hmin2⟩ : ∃ t2, (t1 ≤ t2 ∧ (Col (eventPoints (g t2)) ∨ ∀ j, (g t2).lt j = cS)) ∧
      ∀ t < t2, ¬ (t1 ≤ t ∧ (Col (eventPoints (g t)) ∨ ∀ j, (g t).lt j = cS)) :=
    ⟨Nat.find hex2, Nat.find_spec hex2, fun t h => Nat.find_min hex2 h⟩
  have ht12 : t1 ≤ t2 := ht2.1
  have hbefore2 : ∀ t, t1 ≤ t → t < t2 →
      ¬ Col (eventPoints (g t)) ∧ ¬ ∀ j, (g t).lt j = cS := fun t ht htt =>
    ⟨fun h => hmin2 t htt ⟨ht, Or.inl h⟩, fun h => hmin2 t htt ⟨ht, Or.inr h⟩⟩
  have hinv2 : ∀ t, t1 ≤ t → t ≤ t2 → EsrInv2 (eventPoints (g T)) (g T).pos (g t) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro _; exact I2
    | succ t ht ih =>
      intro h1
      exact hstep2 t (ih (by omega)) (hbefore2 t ht (by omega)).1 (hbefore2 t ht (by omega)).2
  by_cases hc2 : Col (eventPoints (g t2))
  · have hlt12 : t1 < t2 := lt_of_le_of_ne ht12 (fun h => hc1 (by rw [h]; exact hc2))
    obtain ⟨u, hu⟩ : ∃ u, t2 = u + 1 := ⟨t2 - 1, by omega⟩
    have htu : t1 ≤ u := by omega
    have hc2' : Col (eventPoints (g (u + 1))) := by rw [← hu]; exact hc2
    have hM : ∃ j, (g (u + 1)).lt j = cM :=
      esr_moved_M (hr.step u) (hinv2 u htu (by omega)).mov
        (fun h => (hbefore2 u htu (by omega)).1 (by rw [← h]; exact hc2'))
    rw [← hu] at hM
    exact ⟨t2, by omega,
      Or.inl (esr_exit2 hA hoff (hinv2 t2 ht12 le_rfl) (hsnap t2) hc2 hM)⟩
  · have hall : ∀ j, (g t2).lt j = cS := ht2.2.resolve_left hc2
    obtain ⟨hq, hmv, hpaths⟩ := esr_final (hinv2 t2 ht12 le_rfl) (hsnap t2) hall
    exact ⟨t2, by omega, Or.inr ⟨hq, hc2, hmv, hpaths⟩⟩

end MobilityMatters.Survey.Gathering.NakaiN

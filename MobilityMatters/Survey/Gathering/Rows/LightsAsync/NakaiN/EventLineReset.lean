module

public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventCore
public import MobilityMatters.Survey.Gathering.Rows.LightsAsync.NakaiN.EventLineGather

@[expose] public section

/-!
# Reset two settled E points to a clean S cycle

| Source | Lean name | Status |
| --- | --- | --- |
| Nakai et al. (2021), Lemma 17, p. 28 | `event_line_reset` | PROVED |

Proof. On two occupied points with colours in `{E}` or `{S, E}`, `lumiN` gives every robot the
outcome `(S, x)` (`eres_lumi`, `eres_out`): it stays and shows S. Invariant (`EresI`, preserved by
every event while some robot is not S, `eres_step`): positions are those at `T`, every colour is S
or E, a moving robot's stop is its position, and a held Look snapshots the position, has the
position as destination and colour S, or colour E while the robot still shows E. If no all-S time
existed, the invariant would hold forever; by fairness (`elg_idle_look`) each robot makes an idle
Look, its outcome is S, its next Compute shows S (`eres_q_step`), and S is kept (`eres_keep`), so
eventually all robots show S, a contradiction. At the first all-S time (`Nat.find`) the invariant
gives `CleanTwoS`, and the positions, hence `diameterBudget`, are those at `T`.
Event machinery from `EventLineGather`.
-/

namespace MobilityMatters.Survey.Gathering.NakaiN

open Classical MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Gathering.Models
open Nakai (cS cM cE)

/-! ## The rule on two points showing `{E}` or `{S, E}` -/

theorem eres_lumi (S : Sp) (hk : (pts S).card = 2) (hE : cE ∈ colset S) (hM : cM ∉ colset S)
    (x : P) (o : Fin 3) (ho : o = cS ∨ o = cE) (tb : Bool) : lumiN S x o tb = (cS, x) := by
  have hf : ∀ c : Fin 3, c = cS ∨ c = cM ∨ c = cE := by decide
  have hk1 : ¬ (pts S).card = 1 := by omega
  have n2 : ¬ colset S = {cS, cM} := fun h => hM (by rw [h]; simp)
  have n4 : ¬ colset S = {cM} := fun h => hM (by rw [h]; simp)
  have n5 : ¬ colset S = {cM, cE} := fun h => hM (by rw [h]; simp)
  by_cases hS : cS ∈ colset S
  · have n1 : ¬ colset S = {cS} := fun h => by
      rw [h, Finset.mem_singleton] at hE
      exact absurd hE (by decide)
    have hc : colset S = {cS, cE} := by
      ext c
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro h
        rcases hf c with h' | h' | h'
        · exact Or.inl h'
        · rw [h'] at h; exact absurd h hM
        · exact Or.inr h'
      · rintro (h | h) <;> rw [h]
        · exact hS
        · exact hE
    unfold lumiN
    dsimp only
    simp only [n1, n2, ↓reduceIte]
    simp only [hc, eq_true hk, eq_self, ↓reduceIte]
    rcases ho with h | h <;> rw [h] <;> split_ifs with h' <;> first | rfl | exact absurd rfl h'
  · have n1 : ¬ colset S = {cS} := fun h => hS (by rw [h]; simp)
    have n3 : ¬ colset S = {cS, cE} := fun h => hS (by rw [h]; simp)
    have hc : colset S = {cE} := by
      ext c
      simp only [Finset.mem_singleton]
      constructor
      · intro h
        rcases hf c with h' | h' | h'
        · rw [h'] at h; exact absurd h hS
        · rw [h'] at h; exact absurd h hM
        · exact h'
      · rintro rfl; exact hE
    unfold lumiN
    dsimp only
    simp only [n1, n2, n3, n4, n5, ↓reduceIte]
    simp only [hc, hk1, eq_true hk, eq_self, ↓reduceIte]

theorem eres_pts {n : ℕ} (g : NState n) : pts (eventSupport g) = eventPoints g := by
  ext x
  rw [elg_mem_pts]
  simp only [eventPoints, Finset.mem_image, Finset.mem_univ, true_and]

/-- A legal idle Look on two collinear points showing S/E, with some E, keeps the robot and
turns it S. -/
theorem eres_out {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) (t : ℕ)
    (i : Fin n) (hev : ev t = .look i) (hidle : (g t).ph i = .idle)
    (hcol : Col (eventPoints (g t))) (hk : (eventPoints (g t)).card = 2)
    (hc : ∀ j, (g t).lt j = cS ∨ (g t).lt j = cE) (hj : ∃ j, (g t).lt j = cE) :
    out t i = (cS, (g t).pos i) := by
  obtain ⟨b, hb⟩ := hr.legalLook t i hev hidle
  have hp := eres_pts (g t)
  simp only [Out4, hp, eq_true hcol, ↓reduceIte] at hb
  rw [hb]
  obtain ⟨j, hj⟩ := hj
  refine eres_lumi _ (by rw [hp]; exact hk) ((elg_colset _ _).2 ⟨j, hj⟩) ?_ _ _ (hc i) b
  intro hM
  obtain ⟨m, hm⟩ := (elg_colset _ _).1 hM
  rcases hc m with h | h <;> rw [h] at hm <;> exact absurd hm (by decide)

/-! ## The invariant -/

/-- The per-robot part of the invariant. -/
abbrev EresRI {n : ℕ} (g : NState n) (i : Fin n) : Prop :=
  (g.lt i = cS ∨ g.lt i = cE) ∧ (∀ y, g.ph i = .moving y → y = g.pos i) ∧
  ∀ τ cf r, g.ph i = .looked τ cf r →
    (cf i).1 = g.pos i ∧ r.2 = g.pos i ∧ (r.1 = cS ∨ (r.1 = cE ∧ g.lt i = cE))

/-- The invariant of the reset: positions as in `g0`, and the per-robot part. -/
abbrev EresI {n : ℕ} (g0 g : NState n) : Prop := g.pos = g0.pos ∧ ∀ i, EresRI g i

/-- Robot `i` holds a Look with colour S or shows S. -/
abbrev EresQ {n : ℕ} (g : NState n) (i : Fin n) : Prop :=
  (∃ τ cf r, g.ph i = .looked τ cf r ∧ r.1 = cS) ∨ g.lt i = cS

theorem eres_ri_step {n : ℕ} {g g' : NState n} {tr : Fin n → ℝ} {out : Fin n → Fin 3 × P}
    {e : Ev n P} {i : Fin n} (hR : ElgR g g' tr out e i) (hI : EresRI g i)
    (hout : e = .look i → g.ph i = .idle → out i = (cS, g.pos i)) :
    g'.pos i = g.pos i ∧ EresRI g' i := by
  obtain ⟨h1, h2, h3⟩ := hI
  rcases hR with ⟨hp, hl, hph⟩ | ⟨he, hidle, hp, hl, cf, hcf, hph⟩ | ⟨τ, cf, r, hold, hp, hl, hph⟩ |
    ⟨y, hold, hmem, hl, hph⟩ | ⟨y, hold, hp, hl, hph⟩
  · refine ⟨hp, by rw [hl]; exact h1, fun y hy => ?_, fun τ cf r h => ?_⟩
    · rw [hp]; exact h2 y (hph.symm.trans hy)
    · rw [hp, hl]; exact h3 τ cf r (hph.symm.trans h)
  · have ho := hout he hidle
    refine ⟨hp, by rw [hl]; exact h1, fun y hy => ?_, fun τ' cf' r' h => ?_⟩
    · rw [hph] at hy; cases hy
    · rw [hph] at h
      simp only [NPhase.looked.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      rw [hp, ho]
      exact ⟨hcf, rfl, Or.inl rfl⟩
  · obtain ⟨hc1, hc2, hc3⟩ := h3 τ cf r hold
    refine ⟨hp, ?_, fun y hy => ?_, fun τ' cf' r' h => ?_⟩
    · rw [hl]
      rcases hc3 with h | ⟨h, _⟩
      · exact Or.inl h
      · exact Or.inr h
    · rw [hph] at hy
      simp only [NPhase.moving.injEq] at hy
      rw [← hy, hc1, hc2, elg_stop_self, hp]
    · rw [hph] at h; cases h
  · have hy := h2 y hold
    rw [hy, segment_same] at hmem
    have hp : g'.pos i = g.pos i := Set.mem_singleton_iff.1 hmem
    refine ⟨hp, by rw [hl]; exact h1, fun y' hy' => ?_, fun τ' cf' r' h => ?_⟩
    · rw [hph] at hy'
      simp only [NPhase.moving.injEq] at hy'
      rw [hp, ← hy', hy]
    · rw [hph] at h; cases h
  · have hy := h2 y hold
    refine ⟨by rw [hp, hy], by rw [hl]; exact h1, fun y' hy' => ?_, fun τ' cf' r' h => ?_⟩
    · rw [hph] at hy'; cases hy'
    · rw [hph] at h; cases h

theorem eres_q_step {n : ℕ} {g g' : NState n} {tr : Fin n → ℝ} {out : Fin n → Fin 3 × P}
    {e : Ev n P} {i : Fin n} (hR : ElgR g g' tr out e i) (hI : EresRI g i)
    (hQ : EresQ g i) : EresQ g' i := by
  rcases hR with ⟨_, hl, hph⟩ | ⟨_, hidle, _, hl, _⟩ | ⟨τ, cf, r, hold, _, hl, _⟩ |
    ⟨y, hold, _, hl, _⟩ | ⟨y, hold, _, hl, _⟩
  · rcases hQ with ⟨τ, cf, r, h, h1⟩ | h
    · exact Or.inl ⟨τ, cf, r, hph.trans h, h1⟩
    · exact Or.inr (hl.trans h)
  · rcases hQ with ⟨τ, cf', r, h, _⟩ | h
    · rw [hidle] at h; cases h
    · exact Or.inr (hl.trans h)
  · right
    rw [hl]
    rcases hQ with ⟨τ', cf', r', h, h1⟩ | h
    · rw [hold] at h
      simp only [NPhase.looked.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      exact h1
    · rcases (hI.2.2 τ cf r hold).2.2 with h' | ⟨_, h'⟩
      · exact h'
      · rw [h] at h'; exact absurd h' (by decide)
  · rcases hQ with ⟨τ, cf, r, h, _⟩ | h
    · rw [hold] at h; cases h
    · exact Or.inr (hl.trans h)
  · rcases hQ with ⟨τ, cf, r, h, _⟩ | h
    · rw [hold] at h; cases h
    · exact Or.inr (hl.trans h)

theorem eres_keep {n : ℕ} {g g' : NState n} {tr : Fin n → ℝ} {out : Fin n → Fin 3 × P}
    {e : Ev n P} {i : Fin n} (hR : ElgR g g' tr out e i) (hI : EresRI g i)
    (hS : g.lt i = cS) : g'.lt i = cS := by
  rcases hR with ⟨_, hl, _⟩ | ⟨_, _, _, hl, _⟩ | ⟨τ, cf, r, hold, _, hl, _⟩ |
    ⟨_, _, _, hl, _⟩ | ⟨_, _, _, hl, _⟩
  · rw [hl]; exact hS
  · rw [hl]; exact hS
  · rw [hl]
    rcases (hI.2.2 τ cf r hold).2.2 with h' | ⟨_, h'⟩
    · exact h'
    · rw [hS] at h'; exact absurd h' (by decide)
  · rw [hl]; exact hS
  · rw [hl]; exact hS

theorem eres_init {n : ℕ} {g : NState n} {i : Fin n}
    (hq : g.lt i = cE ∧ Stationary g i ∧ ∀ τ cf r, g.ph i = .looked τ cf r → r.1 = cE) :
    EresRI g i := by
  obtain ⟨hl, hst, hr⟩ := hq
  refine ⟨Or.inr hl, fun y hy => ?_, fun τ cf r h => ?_⟩
  · simp only [Stationary, hy] at hst; exact hst
  · simp only [Stationary, h] at hst
    exact ⟨hst.1, hst.2, Or.inr ⟨hr τ cf r h, hl⟩⟩

theorem eres_step {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {T t : ℕ}
    (hI : EresI (g T) (g t)) (hcol : Col (eventPoints (g T)))
    (hk : (eventPoints (g T)).card = 2) (hns : ∃ j, (g t).lt j ≠ cS) :
    EresI (g T) (g (t + 1)) := by
  have hpe : eventPoints (g t) = eventPoints (g T) := by unfold eventPoints; rw [hI.1]
  obtain ⟨j, hj⟩ := hns
  have hout : ∀ i, ev t = .look i → (g t).ph i = .idle → out t i = (cS, (g t).pos i) :=
    fun i he hid => eres_out hr t i he hid (by rw [hpe]; exact hcol) (by rw [hpe]; exact hk)
      (fun m => (hI.2 m).1) ⟨j, (hI.2 j).1.resolve_left hj⟩
  have key : ∀ i, (g (t + 1)).pos i = (g t).pos i ∧ EresRI (g (t + 1)) i :=
    fun i => eres_ri_step (elg_R hr t i) (hI.2 i) (hout i)
  refine ⟨?_, fun i => (key i).2⟩
  funext i
  rw [(key i).1]
  exact congrFun hI.1 i

/-- If the invariant holds forever, every robot eventually shows S for good. -/
theorem eres_robot {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P} (hr : NRun g tr out ev) {T : ℕ}
    (hinv : ∀ t ≥ T, EresI (g T) (g t)) (hcol : Col (eventPoints (g T)))
    (hk : (eventPoints (g T)).card = 2) (hno : ∀ t ≥ T, ∃ j, (g t).lt j ≠ cS) (i : Fin n) :
    ∃ t, ∀ s ≥ t, (g s).lt i = cS := by
  obtain ⟨s, hs, hev, hidle⟩ := elg_idle_look hr i T
  have hpe : eventPoints (g s) = eventPoints (g T) := by
    unfold eventPoints; rw [(hinv s hs).1]
  obtain ⟨j, hj⟩ := hno s hs
  have ho : out s i = (cS, (g s).pos i) :=
    eres_out hr s i hev hidle (by rw [hpe]; exact hcol) (by rw [hpe]; exact hk)
      (fun m => ((hinv s hs).2 m).1) ⟨j, ((hinv s hs).2 j).1.resolve_left hj⟩
  have hph : (g (s + 1)).ph i = .looked (tr s i) (eventSnap (g s)) (out s i) := by
    rw [hr.step s, hev]
    simp only [eventStep, hidle]
    exact Function.update_self _ _ _
  have hQ : ∀ k, EresQ (g (s + 1 + k)) i := by
    intro k
    induction k with
    | zero => exact Or.inl ⟨_, _, _, hph, by rw [ho]⟩
    | succ k ih =>
      exact eres_q_step (elg_R hr (s + 1 + k) i) ((hinv (s + 1 + k) (by omega)).2 i) ih
  obtain ⟨t2, ht2, _, y, hy⟩ := hr.fair i (s + 1)
  have hlt : (g t2).lt i = cS := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht2
    rcases hQ k with ⟨τ, cf, r, h, _⟩ | h
    · rw [hy] at h; cases h
    · exact h
  refine ⟨t2, fun s' hs' => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs'
  induction k with
  | zero => exact hlt
  | succ k ih =>
    exact eres_keep (elg_R hr (t2 + k) i) ((hinv (t2 + k) (by omega)).2 i) (ih (by omega))

theorem event_line_reset {n : ℕ} {g : ℕ → NState n} {tr : ℕ → Fin n → ℝ}
    {out : ℕ → Fin n → Fin 3 × P} {ev : ℕ → Ev n P}
    (hr : NRun g tr out ev) (hn : 3 ≤ n) (T : ℕ)
    (hE : CleanE (g T)) (h2 : (eventPoints (g T)).card = 2) :
    ∃ U ≥ T, CleanTwoS (g U) ∧ diameterBudget (g U) = diameterBudget (g T) := by
  have _hn := hn
  obtain ⟨hcol, hq⟩ := hE
  have hI0 : EresI (g T) (g T) := ⟨rfl, fun i => eres_init (hq i)⟩
  have hall : ∀ k, (∀ j < k, ∃ i, (g (T + j)).lt i ≠ cS) → EresI (g T) (g (T + k)) := by
    intro k
    induction k with
    | zero => intro _; exact hI0
    | succ k ih =>
      intro h
      exact eres_step hr (ih (fun j hj => h j (by omega))) hcol h2 (h k (by omega))
  have hex : ∃ k, ∀ i, (g (T + k)).lt i = cS := by
    by_contra hno
    have hno' : ∀ k, ∃ i, (g (T + k)).lt i ≠ cS := fun k => by
      by_contra h
      exact hno ⟨k, fun i => by by_contra h'; exact h ⟨i, h'⟩⟩
    have hinv : ∀ t ≥ T, EresI (g T) (g t) := fun t ht => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      exact hall k (fun j _ => hno' j)
    have hno2 : ∀ t ≥ T, ∃ j, (g t).lt j ≠ cS := fun t ht => by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht
      exact hno' k
    have hrob : ∀ i, ∃ t, ∀ s ≥ t, (g s).lt i = cS :=
      fun i => eres_robot hr hinv hcol h2 hno2 i
    choose f hf using hrob
    obtain ⟨i, hi⟩ := hno' (Finset.univ.sup f)
    have hle := Finset.le_sup (f := f) (Finset.mem_univ i)
    exact hi (hf i (T + Finset.univ.sup f) (by omega))
  have hspec := Nat.find_spec hex
  have hmin : ∀ j < Nat.find hex, ∃ i, (g (T + j)).lt i ≠ cS := fun j hj => by
    have := Nat.find_min hex hj
    by_contra h
    exact this (fun i => by by_contra h'; exact h ⟨i, h'⟩)
  have hIU := hall (Nat.find hex) hmin
  refine ⟨T + Nat.find hex, by omega, And.intro ?_ ?_, ?_⟩
  · have hpe : eventPoints (g (T + Nat.find hex)) = eventPoints (g T) := by
      unfold eventPoints; rw [hIU.1]
    rw [hpe]; exact h2
  · intro i
    obtain ⟨_, h2', h3'⟩ := hIU.2 i
    refine ⟨hspec i, ?_, fun τ cf r h => ?_⟩
    · rcases hph : (g (T + Nat.find hex)).ph i with _ | ⟨τ, cf, r⟩ | y
      · simp only [Stationary, hph]
      · simp only [Stationary, hph]
        exact ⟨(h3' τ cf r hph).1, (h3' τ cf r hph).2.1⟩
      · simp only [Stationary, hph]
        exact h2' y hph
    · rcases (h3' τ cf r h).2.2 with h' | ⟨_, h'⟩
      · exact h'
      · rw [hspec i] at h'; exact absurd h' (by decide)
  · simp only [diameterBudget, hIU.1]

end MobilityMatters.Survey.Gathering.NakaiN

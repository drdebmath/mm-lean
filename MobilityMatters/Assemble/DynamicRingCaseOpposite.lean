module

public import MobilityMatters.Assemble.DynamicRingCaseSame

@[expose] public section

/-! # Coverage for agents with opposite private orientations (Case B)

Separated start, opposite orientations. Agent `i` (not reversed) asks for
physical port `false` (`+`), agent `j` (reversed) for `true` (`-`).

* Phase 1 (rounds `0 … 2N-5`): both stay in `init` (`caseB_inv`). Neither is
  ever refused (opposite physical ports), neither sees a catch (the other is
  never on its local port 0), and neither is caught: being blocked on the
  port towards the other while the other enters the node would need one edge
  both present and absent in the same round (`opp_round_no_caught`).
* At `T1 = 2N - 4` each bounces exactly when it stayed in the last `N - 1`
  rounds (`caseB_decision`).
* Phase 2: if neither bounced they keep their directions; if both bounced they
  are face to face and move apart (`motion_tail`).

The counting is `approach_cover` (DynamicRingCounting). -/

namespace MobilityMatters.Assemble.DynamicRing

open Fin.NatCast Fin.CommRing

variable {State : Type}

/-- In a round in which `i` asks for physical port `false` and `j` for `true`,
both granted, the round cannot end with one blocked on its port and the other
in the node at the same node. -/
theorem opp_round_no_caught (a : Algorithm State) (w : World) (d : Deletion w) (c : Config a w)
    (arb : Arbitration a w c) (i j : Fin a.k)
    (hi : desiredPort w i (proposed a w c i).2 = some false)
    (hj : desiredPort w j (proposed a w c j).2 = some true)
    (hgi : granted a w c arb i) (hgj : granted a w c arb j) :
    ¬ ((step a w d c arb).pos i = (step a w d c arb).pos j ∧
        (step a w d c arb).port i = some false ∧ (step a w d c arb).port j = none) ∧
    ¬ ((step a w d c arb).pos i = (step a w d c arb).pos j ∧
        (step a w d c arb).port j = some true ∧ (step a w d c arb).port i = none) := by
  have hai := step_granted_iff_adj a w d c arb i false hi hgi
  have haj := step_granted_iff_adj a w d c arb j true hj hgj
  simp only [Bool.false_eq_true, ↓reduceIte] at hai haj
  have hdi := step_physical_displacement a w d c arb i false hi
  have hdj := step_physical_displacement a w d c arb j true hj
  simp only [Bool.false_eq_true, ↓reduceIte] at hdi hdj
  constructor
  · rintro ⟨hpos, hpi, hpj⟩
    have hsi := step_port_stays a w d c arb i false hpi
    have hnadj : ¬ (snapshot w d).Adj (c.pos i) (c.pos i + 1) := by
      intro hadj
      have := hai.mpr hadj
      rw [hsi] at this
      exact fin_add_one_ne _ this.symm
    have hmj : (step a w d c arb).pos j = c.pos j - 1 := by
      rcases hdj with hs | hs
      · have := (step_granted_stay a w d c arb j true hj hgj hs).1
        rw [hpj] at this
        cases this
      · exact hs
    have hadj := haj.mp hmj
    rw [hsi, hmj] at hpos
    have hj' : c.pos j = c.pos i + 1 := by rw [hpos]; ring
    rw [hj', add_sub_cancel_right] at hadj
    exact hnadj (SimpleGraph.adj_symm _ hadj)
  · rintro ⟨hpos, hpj, hpi⟩
    have hsj := step_port_stays a w d c arb j true hpj
    have hnadj : ¬ (snapshot w d).Adj (c.pos j) (c.pos j - 1) := by
      intro hadj
      have := haj.mpr hadj
      rw [hsj] at this
      exact fin_sub_one_ne _ this.symm
    have hmi : (step a w d c arb).pos i = c.pos i + 1 := by
      rcases hdi with hs | hs
      · have := (step_granted_stay a w d c arb i false hi hgi hs).1
        rw [hpi] at this
        cases this
      · exact hs
    have hadj := hai.mp hmi
    rw [hsj, hmi] at hpos
    have hi' : c.pos i = c.pos j - 1 := by rw [← hpos]; ring
    rw [hi', sub_add_cancel] at hadj
    exact hnadj (SimpleGraph.adj_symm _ hadj)

theorem caseB_time1 (N : ℕ) (hN : 3 ≤ N) : N - 3 ≤ 2 * N - 4 - 1 ∧ 2 * N - 4 - (N - 1) = N - 3 ∧
    N - 1 ≤ 2 * N - 4 ∧ 2 * N - 4 < 3 * N - 6 ∧ 2 * N - 4 ≤ 3 * N - 6 + 1 := by
  omega

section CaseB

variable (w : World) (h : w.team = knownNAlgorithm.k)
  (schedule : ℕ → Deletion w) (arbs : ArbitrationSchedule knownNAlgorithm w)

set_option hygiene false in
local notation "CF" t:max => run knownNAlgorithm w h schedule arbs t
set_option hygiene false in
local notation "ACT" t:max k:max =>
  (proposed knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) k).2
set_option hygiene false in
local notation "PH" t:max k:max => knownNStatePhase ((run knownNAlgorithm w h schedule arbs t).state k)
set_option hygiene false in
local notation "ARB" t:max => arbs t (run knownNAlgorithm w h schedule arbs t)
set_option hygiene false in
local notation "OBS" t:max k:max => observation knownNAlgorithm w (run knownNAlgorithm w h schedule arbs t) k
set_option hygiene false in
local notation "NN" => (w.n + 3 + w.boundSlack)

/-- The phase-1 invariant of Case B. -/
def BInv (i j : Fin 2) (c : Config knownNAlgorithm w) : Prop :=
  knownNStatePhase (c.state i) = .init ∧ knownNStatePhase (c.state j) = .init ∧
  c.lastFailed i = false ∧ c.lastFailed j = false ∧
  (c.port i = none ∨ c.port i = some false) ∧ (c.port j = none ∨ c.port j = some true) ∧
  ¬ (c.pos i = c.pos j ∧ c.port i = some false ∧ c.port j = none) ∧
  ¬ (c.pos i = c.pos j ∧ c.port j = some true ∧ c.port i = none)

/-- Under the invariant neither agent sees a catch, and neither is caught. -/
theorem caseB_view (i j : Fin 2) (hij : i ≠ j) (hri : w.reversed i.val = false)
    (hrj : w.reversed j.val = true) (c : Config knownNAlgorithm w) (hc : BInv w i j c) :
    ((observation knownNAlgorithm w c i).onPort0 = 0 ∧
      ((observation knownNAlgorithm w c i).ownPort = none ∨
        (observation knownNAlgorithm w c i).atNode = 0)) ∧
    ((observation knownNAlgorithm w c j).onPort0 = 0 ∧
      ((observation knownNAlgorithm w c j).ownPort = none ∨
        (observation knownNAlgorithm w c j).atNode = 0)) := by
  obtain ⟨_, _, _, _, hpi, hpj, nci, ncj⟩ := hc
  obtain ⟨_, a2, _, a4, a5⟩ := obs_two w c i j hij
  obtain ⟨_, b2, _, b4, b5⟩ := obs_two w c j i (Ne.symm hij)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [a5]
    rintro ⟨_, hl⟩
    rcases hpj with hp | hp <;> rw [hp] at hl <;> simp [localPort, hri] at hl
  · rcases hpi with hp | hp
    · left
      rw [a2, hp]
      rfl
    · right
      rw [a4]
      rintro ⟨h1, h2⟩
      exact nci ⟨h1.symm, hp, h2⟩
  · rw [b5]
    rintro ⟨_, hl⟩
    rcases hpi with hp | hp <;> rw [hp] at hl <;> simp [localPort, hrj] at hl
  · rcases hpj with hp | hp
    · left
      rw [b2, hp]
      rfl
    · right
      rw [b4]
      rintro ⟨h1, h2⟩
      exact ncj ⟨h1, hp, h2⟩

/-- One round of phase 1. -/
theorem caseB_round (i j : Fin 2) (hij : i ≠ j) (hri : w.reversed i.val = false)
    (hrj : w.reversed j.val = true) (t : ℕ) (ht : t < 2 * NN - 4)
    (hinv : BInv w i j (CF t)) :
    desiredPort w i (ACT t i) = some false ∧ desiredPort w j (ACT t j) = some true ∧
    granted knownNAlgorithm w (CF t) (ARB t) i ∧ granted knownNAlgorithm w (CF t) (ARB t) j ∧
    BInv w i j (CF (t + 1)) := by
  obtain ⟨⟨vi1, vi2⟩, ⟨vj1, vj2⟩⟩ := caseB_view w i j hij hri hrj (CF t) hinv
  obtain ⟨hpi, hpj, hfi, hfj, hpoi, hpoj, _, _⟩ := hinv
  obtain ⟨hphi, hacti⟩ := kn_round w h schedule arbs t (by omega) i
  obtain ⟨hphj, hactj⟩ := kn_round w h schedule arbs t (by omega) j
  have hqi := knownNRule_init_no_event (OBS t i) t (observedBlocked (CF t) i)
    (by show 3 ≤ NN; omega) (by show t < 2 * NN - 4; omega) hfi vi1 vi2
  have hqj := knownNRule_init_no_event (OBS t j) t (observedBlocked (CF t) j)
    (by show 3 ≤ NN; omega) (by show t < 2 * NN - 4; omega) hfj vj1 vj2
  rw [hpi, hqi] at hphi hacti
  rw [hpj, hqj] at hphj hactj
  have hdi : desiredPort w i (ACT t i) = some false := by
    rw [hacti, desiredPort_port0 w, hri]
  have hdj : desiredPort w j (ACT t j) = some true := by
    rw [hactj, desiredPort_port0 w, hrj]
  obtain ⟨hgi, hgj⟩ := opposite_physical_granted w (CF t) (ARB t) i j hij hdi hdj hpoi hpoj
  obtain ⟨nc1, nc2⟩ := opp_round_no_caught knownNAlgorithm w (schedule t) (CF t) (ARB t) i j
    hdi hdj hgi hgj
  refine ⟨hdi, hdj, hgi, hgj, hphi, hphj, ?_, ?_, ?_, ?_, nc1, nc2⟩
  · exact step_lastFailed_of_granted knownNAlgorithm w (schedule t) (CF t) (ARB t) i hgi
  · exact step_lastFailed_of_granted knownNAlgorithm w (schedule t) (CF t) (ARB t) j hgj
  · exact step_port_is_requested_or_none knownNAlgorithm w (schedule t) (CF t) (ARB t) i false hdi
  · exact step_port_is_requested_or_none knownNAlgorithm w (schedule t) (CF t) (ARB t) j true hdj

/-- The invariant holds up to the late threshold. -/
theorem caseB_inv (i j : Fin 2) (hij : i ≠ j) (hri : w.reversed i.val = false)
    (hrj : w.reversed j.val = true) : ∀ t ≤ 2 * NN - 4, BInv w i j (CF t) := by
  intro t ht
  induction t with
  | zero =>
    refine ⟨phase_zero_init w h schedule arbs i, phase_zero_init w h schedule arbs j, rfl, rfl,
      Or.inl rfl, Or.inl rfl, ?_, ?_⟩
    · rintro ⟨_, h2, _⟩
      cases h2
    · rintro ⟨_, h2, _⟩
      cases h2
  | succ t ih =>
    exact (caseB_round w h schedule arbs i j hij hri hrj t (by omega) (ih (by omega))).2.2.2.2

/-- At the late threshold the blocked streak reaches `N - 1` exactly when the
agent stayed in each of the last `N - 1` rounds. -/
theorem caseB_blocked_iff (i j : Fin 2) (hij : i ≠ j) (hri : w.reversed i.val = false)
    (hrj : w.reversed j.val = true) (k : Fin 2) (hk : k = i ∨ k = j) :
    NN - 1 ≤ observedBlocked (CF (2 * NN - 4)) k ↔
      ∀ s, NN - 3 ≤ s → s < 2 * NN - 4 → (CF (s + 1)).pos k = (CF s).pos k := by
  obtain ⟨t1, t2, t3, t4, t5⟩ := caseB_time1 NN (by omega)
  constructor
  · intro hb s hs1 hs2
    have hsame := observedBlocked_suffix_same_node w h schedule arbs (2 * NN - 4) (NN - 1) k
      t5 hb t3
    rw [t2] at hsame
    rw [hsame (s + 1) (by omega) (by omega), hsame s hs1 (by omega)]
  · intro hst
    apply observedBlocked_ge w h schedule arbs k (2 * NN - 4) (NN - 1) t4.le t3
    intro s hs1 hs2
    rw [t2] at hs1
    obtain ⟨hdi, hdj, hgi, hgj, _⟩ := caseB_round w h schedule arbs i j hij hri hrj s hs2
      (caseB_inv w h schedule arbs i j hij hri hrj s hs2.le)
    rcases hk with rfl | rfl
    · exact (step_granted_stay knownNAlgorithm w (schedule s) (CF s) (ARB s) k false hdi hgi
        (hst s hs1 hs2)).2
    · exact (step_granted_stay knownNAlgorithm w (schedule s) (CF s) (ARB s) k true hdj hgj
        (hst s hs1 hs2)).2

/-- The decision at the late threshold: bounce exactly after `N - 1` stays. -/
theorem caseB_decision (i j : Fin 2) (hij : i ≠ j) (hri : w.reversed i.val = false)
    (hrj : w.reversed j.val = true) (k : Fin 2) (hk : k = i ∨ k = j) :
    ((∀ s, NN - 3 ≤ s → s < 2 * NN - 4 → (CF (s + 1)).pos k = (CF s).pos k) →
      PH (2 * NN - 4 + 1) k = .bounce ∧ ACT (2 * NN - 4) k = .port1) ∧
    (¬ (∀ s, NN - 3 ≤ s → s < 2 * NN - 4 → (CF (s + 1)).pos k = (CF s).pos k) →
      PH (2 * NN - 4 + 1) k = .forward ∧ ACT (2 * NN - 4) k = .port0) := by
  obtain ⟨_, _, _, t4, _⟩ := caseB_time1 NN (by omega)
  have hinv := caseB_inv w h schedule arbs i j hij hri hrj (2 * NN - 4) le_rfl
  obtain ⟨⟨vi1, vi2⟩, ⟨vj1, vj2⟩⟩ := caseB_view w i j hij hri hrj _ hinv
  obtain ⟨hpi, hpj, hfi, hfj, _⟩ := hinv
  have hv : (OBS (2 * NN - 4) k).onPort0 = 0 ∧ (OBS (2 * NN - 4) k).lastFailed = false ∧
      PH (2 * NN - 4) k = .init := by
    rcases hk with rfl | rfl
    · exact ⟨vi1, hfi, hpi⟩
    · exact ⟨vj1, hfj, hpj⟩
  obtain ⟨hph, hact⟩ := kn_round w h schedule arbs (2 * NN - 4) t4 k
  have hq := rule_init_late (OBS (2 * NN - 4) k) (2 * NN - 4) (observedBlocked (CF (2 * NN - 4)) k)
    (by show 2 * NN - 4 ≤ 2 * NN - 4; exact le_rfl) (by show 2 * NN - 4 < 3 * NN - 6; exact t4)
    hv.2.1 (Or.inr hv.1)
  rw [hv.2.2, hq] at hph hact
  have hiff := caseB_blocked_iff w h schedule arbs i j hij hri hrj k hk
  have hub : (OBS (2 * NN - 4) k).upperBound = NN := rfl
  rw [hub] at hph hact
  constructor
  · intro hst
    have hb := hiff.mpr hst
    simp only [hb, ↓reduceIte] at hph hact
    exact ⟨hph, hact⟩
  · intro hst
    have hb : ¬ NN - 1 ≤ observedBlocked (CF (2 * NN - 4)) k := fun hb => hst (hiff.mp hb)
    simp only [hb, ↓reduceIte] at hph hact
    exact ⟨hph, hact⟩

/-- **Case B.** Separated start, opposite private orientations. -/
theorem caseB_coverage (i j : Fin 2) (hij : i ≠ j) (hsep0 : (CF 0).pos i ≠ (CF 0).pos j)
    (hri : w.reversed i.val = false) (hrj : w.reversed j.val = true) :
    ∀ v, ∃ t ≤ 3 * NN - 6, ∃ k, (CF t).pos k = v := by
  obtain ⟨t1, t2, t3, t4, t5⟩ := caseB_time1 NN (by omega)
  have hround := fun s (hs : s < 2 * NN - 4) =>
    caseB_round w h schedule arbs i j hij hri hrj s hs (caseB_inv w h schedule arbs i j hij hri hrj s hs.le)
  have hopp := fun s (hs : s < 2 * NN - 4) =>
    opp_round knownNAlgorithm w (schedule s) (CF s) (ARB s) i j (hround s hs).1 (hround s hs).2.1
      (hround s hs).2.2.1 (hround s hs).2.2.2.1
  have hinvT := caseB_inv w h schedule arbs i j hij hri hrj (2 * NN - 4) le_rfl
  obtain ⟨di1, di2⟩ := caseB_decision w h schedule arbs i j hij hri hrj i (Or.inl rfl)
  obtain ⟨dj1, dj2⟩ := caseB_decision w h schedule arbs i j hij hri hrj j (Or.inr rfl)
  have hc := approach_cover (m := w.n) NN (by omega) (fun s => (CF s).pos i) (fun s => (CF s).pos j)
    hsep0 (fun s hs => (hopp s hs).1) (fun s hs => (hopp s hs).2.1)
    (fun s hs => (hopp s hs).2.2.1) (fun s hs => (hopp s hs).2.2.2)
    (by
      -- neither bounced: both go forward
      intro hnp hnq
      obtain ⟨phi, aci⟩ := di2 hnp
      obtain ⟨phj, acj⟩ := dj2 hnq
      obtain ⟨_, _, _, _, hpoi, hpoj, _⟩ := hinvT
      have hdi : desiredPort w i (ACT (2 * NN - 4) i) = some false := by
        rw [aci, desiredPort_port0 w, hri]
      have hdj : desiredPort w j (ACT (2 * NN - 4) j) = some true := by
        rw [acj, desiredPort_port0 w, hrj]
      obtain ⟨hgi, hgj⟩ := opposite_physical_granted w (CF (2 * NN - 4)) (ARB (2 * NN - 4)) i j hij
        hdi hdj hpoi hpoj
      have hmt := motion_tail w h schedule arbs i j hij (2 * NN - 4 + 1)
        (Or.inl ⟨phi, hri⟩) (Or.inl ⟨phj, hrj⟩)
        (step_port_is_requested_or_none knownNAlgorithm w (schedule (2 * NN - 4))
          (CF (2 * NN - 4)) (ARB (2 * NN - 4)) i false hdi)
        (step_port_is_requested_or_none knownNAlgorithm w (schedule (2 * NN - 4))
          (CF (2 * NN - 4)) (ARB (2 * NN - 4)) j true hdj)
      intro s hs1 hs2
      have hreq : desiredPort w i (ACT s i) = some false ∧ desiredPort w j (ACT s j) = some true ∧
          granted knownNAlgorithm w (CF s) (ARB s) i ∧ granted knownNAlgorithm w (CF s) (ARB s) j := by
        rcases Nat.eq_or_lt_of_le hs1 with he | hlt
        · subst he
          exact ⟨hdi, hdj, hgi, hgj⟩
        · obtain ⟨u, rfl⟩ : ∃ u, s = 2 * NN - 4 + 1 + u := ⟨s - (2 * NN - 4 + 1), by omega⟩
          exact hmt u hs2
      have ho := opp_round knownNAlgorithm w (schedule s) (CF s) (ARB s) i j hreq.1 hreq.2.1
        hreq.2.2.1 hreq.2.2.2
      exact ⟨ho.1, ho.2.1, ho.2.2.1⟩)
    (by
      -- both bounced: they are face to face and move apart
      intro hbp hbq
      obtain ⟨phi, aci⟩ := di1 hbp
      obtain ⟨phj, acj⟩ := dj1 hbq
      have hdi : desiredPort w i (ACT (2 * NN - 4) i) = some true := by
        rw [aci, desiredPort_port1 w, hri]
        rfl
      have hdj : desiredPort w j (ACT (2 * NN - 4) j) = some false := by
        rw [acj, desiredPort_port1 w, hrj]
        rfl
      -- both stayed in the last round of phase 1, hence face to face
      have hsi := hbp (2 * NN - 4 - 1) t1 (by omega)
      have hsj := hbq (2 * NN - 4 - 1) t1 (by omega)
      have hface : (CF (2 * NN - 4 - 1)).pos i + 1 = (CF (2 * NN - 4 - 1)).pos j := by
        by_contra hne
        rcases (hopp (2 * NN - 4 - 1) (by omega)).2.2.1 hne with hm | hm
        · have hm' : (CF (2 * NN - 4 - 1 + 1)).pos i = (CF (2 * NN - 4 - 1)).pos i + 1 := hm
          rw [hsi] at hm'
          exact fin_add_one_ne _ hm'.symm
        · have hm' : (CF (2 * NN - 4 - 1 + 1)).pos j = (CF (2 * NN - 4 - 1)).pos j - 1 := hm
          rw [hsj] at hm'
          exact fin_sub_one_ne _ hm'.symm
      have hsep : (CF (2 * NN - 4)).pos i ≠ (CF (2 * NN - 4)).pos j := by
        have e1 : 2 * NN - 4 - 1 + 1 = 2 * NN - 4 := by omega
        rw [e1] at hsi hsj
        rw [hsi, hsj, ← hface]
        exact (fin_add_one_ne _).symm
      have hgi := isolated_port_granted knownNAlgorithm w (CF (2 * NN - 4)) (ARB (2 * NN - 4)) i true hdi
        (isolated_two w _ i j hij hsep)
      have hgj := isolated_port_granted knownNAlgorithm w (CF (2 * NN - 4)) (ARB (2 * NN - 4)) j false hdj
        (isolated_two w _ j i (Ne.symm hij) (Ne.symm hsep))
      have hmt := motion_tail w h schedule arbs j i (Ne.symm hij) (2 * NN - 4 + 1)
        (Or.inr ⟨phj, by rw [hrj]; rfl⟩) (Or.inr ⟨phi, by rw [hri]; rfl⟩)
        (step_port_is_requested_or_none knownNAlgorithm w (schedule (2 * NN - 4))
          (CF (2 * NN - 4)) (ARB (2 * NN - 4)) j false hdj)
        (step_port_is_requested_or_none knownNAlgorithm w (schedule (2 * NN - 4))
          (CF (2 * NN - 4)) (ARB (2 * NN - 4)) i true hdi)
      intro s hs1 hs2
      have hreq : desiredPort w j (ACT s j) = some false ∧ desiredPort w i (ACT s i) = some true ∧
          granted knownNAlgorithm w (CF s) (ARB s) j ∧ granted knownNAlgorithm w (CF s) (ARB s) i := by
        rcases Nat.eq_or_lt_of_le hs1 with he | hlt
        · subst he
          exact ⟨hdj, hdi, hgj, hgi⟩
        · obtain ⟨u, rfl⟩ : ∃ u, s = 2 * NN - 4 + 1 + u := ⟨s - (2 * NN - 4 + 1), by omega⟩
          exact hmt u hs2
      have ho := opp_round knownNAlgorithm w (schedule s) (CF s) (ARB s) j i hreq.1 hreq.2.1
        hreq.2.2.1 hreq.2.2.2
      exact ⟨ho.1, ho.2.1, ho.2.2.1⟩)
  intro v
  obtain ⟨s, hs, hv⟩ := hc v
  rcases hv with hv | hv
  · exact ⟨s, hs, i, hv⟩
  · exact ⟨s, hs, j, hv⟩

end CaseB

end MobilityMatters.Assemble.DynamicRing

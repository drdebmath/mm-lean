module

public import MobilityMatters.Survey.PatternFormation.BoseFat.TwoPhaseTwoRule
public import MobilityMatters.Survey.PatternFormation.BoseFat.TwoPairProgress
public import MobilityMatters.Survey.PatternFormation.BoseFat.TwoPhaseTwoEyeLook
public import MobilityMatters.Survey.PatternFormation.BoseFat.TwoPhaseTwoWalkLook
public import MobilityMatters.Survey.PatternFormation.BoseFat.TwoPhaseTwoSwitchLook
public import MobilityMatters.Survey.PatternFormation.BoseFat.TwoPhaseTwoEyeRun
public import MobilityMatters.Survey.PatternFormation.BoseFat.TwoPhaseTwoSwitchRun

@[expose] public section

/-!
# [Bose2020Fat] Phase 2 for the repaired program: `PhaseTwoTwo`

Hub task 6931.  **The rule `phaseTwoRule` is our own repaired program (`BoseFat/TwoPhaseTwoRule`), not
the printed Algorithm 3**; no survey row is booked here.  This file proves the stage in which the two
ends of the next column walk to their place, and assembles `PhaseTwoTwo`.

*Walk.*  Only the two ends move, on their horizontal lines, from the next column to distance
`pairGap > 2` from the eyes.  They were in one column of the start, so their lines are `2` apart, and
the robots at rest are to the right of their way or far enough on the left.  Each cycle gains at least
`1` or ends at the place, where the end stays.

| Source | Lean declarations | Status |
| --- | --- | --- |
| one event of the walk (ours) | `Round.Walk.still`, `WalkLook.effect`, `Round.Walk.apart` | PROVED (hypotheses: `WalkInv`; `WalkLook` for the event) |
| obligation 5 (ours; cf. Bose2020Fat Thm 6 pp.14-15) | `walkStep` | PROVED (CONDITIONAL: `WalkLook`) |
| obligation 8 (ours; cf. Bose2020Fat Thm 6 pp.14-15) | `walkProgress` | PROVED (CONDITIONAL: `WalkLook`) |
| Bose2020Fat Thm 6 pp.14-15, for our program | `phaseTwoTwo_of_walk` | PROVED (CONDITIONAL: `WalkLook`, `EyeStep`, `EyeProgress`, `SwitchStep`, `SwitchProgress`) |
| `PhaseTwoTwo` (Bose2020Fat Thm 6 pp.14-15, for our program) | `phaseTwoTwo` | PROVED (our own repaired program, not the printed Algorithm 3; all five pieces 6972-6976 proved; standard axioms only) |
-/

namespace MobilityMatters.Survey.PatternFormation.BoseFat.Two

open MobilityMatters.Common MobilityMatters.Plane
open MobilityMatters.Assemble.Plane MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Assemble.Plane.OpaqueEventAbs MobilityMatters.Assemble.Plane.FatEventAbs
open Classical

noncomputable section

/-! ## The walk of the two ends -/

section WalkRun

variable {s2 : PatternRule} {F : Multiset P} {n : ℕ} {R : Round n} {r s : Fin n}

/-- During the walk everybody but the two ends holds a no-op. -/
theorem Round.Walk.still {rule : Rule n} {g : GS n (Fin 10)} (h : R.Walk F rule r s g) {j : Fin n}
    (hr : j ≠ r) (hs : j ≠ s) : heldLight rule g j = g.lt j ∧ heldDest rule g j = g.pos j := by
  by_cases hD : j ∈ R.D
  · by_cases ha : j = R.a ∨ j = R.b
    · obtain ⟨h1, h2, h3⟩ := h.eye j ha; exact ⟨h2.trans h1.symm, h3⟩
    · push Not at ha
      obtain ⟨-, h1, h2, h3⟩ := h.geo.old j hD ha.1 ha.2
      exact ⟨h2.trans h1.symm, h3⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h.rest j hD hr hs
    exact ⟨h4.trans h3.symm, h2.trans h1.symm⟩

/-- **One event of the walk**: nobody but the two ends changes; an end stays `ready` and only moves
left, not past its place. -/
theorem WalkLook.effect (hL : WalkLook) (hn : F.card = n) (h3 : 3 ≤ n) {g : GS n (Fin 10)}
    {fr : Fin n → Frame} {tr : Fin n → ℝ} {ev : Ev n P} (hfr : ∀ i, UnitFrame (fr i))
    (h : R.WalkInv F (ruleTwo s2 F n) r s g) :
    let g' := eventTwo (ruleTwo s2 F n) g fr tr ev
    (∀ j, j ≠ r → j ≠ s → g'.pos j = g.pos j ∧ g'.lt j = g.lt j ∧
      heldLight (ruleTwo s2 F n) g' j = heldLight (ruleTwo s2 F n) g j ∧
      heldDest (ruleTwo s2 F n) g' j = heldDest (ruleTwo s2 F n) g j) ∧
    (∀ q, q = r ∨ q = s → g'.lt q = ready ∧ heldLight (ruleTwo s2 F n) g' q = ready ∧
      g'.pos q 0 = R.p q 0 ∧ heldDest (ruleTwo s2 F n) g' q 0 = R.p q 0 ∧
      R.X + pairGap F ≤ heldDest (ruleTwo s2 F n) g' q 1 ∧
      heldDest (ruleTwo s2 F n) g' q 1 ≤ g'.pos q 1 ∧ g'.pos q 1 ≤ g.pos q 1) ∧
    ∃ i, ∀ j, j ≠ i → g'.pos j = g.pos j := by
  intro g'
  have hq0 : ∀ q, q = r ∨ q = s → g.lt q = ready ∧ heldLight (ruleTwo s2 F n) g q = ready ∧
      g.pos q 0 = R.p q 0 ∧ heldDest (ruleTwo s2 F n) g q 0 = R.p q 0 ∧
      R.X + pairGap F ≤ heldDest (ruleTwo s2 F n) g q 1 ∧
      heldDest (ruleTwo s2 F n) g q 1 ≤ g.pos q 1 ∧ g.pos q 1 ≤ g.pos q 1 := fun q hq => by
    obtain ⟨h1, h2, h4, h5, h6, -⟩ := h.base.walk q hq
    exact ⟨h1, h2, h.base.geo.height q, h4, h5, h6, le_rfl⟩
  rcases event_cases (ruleTwo s2 F n) h.base.geo.fresh fr tr ev with he | ⟨i, ho, hi⟩
  · have he' : g' = g := he
    rw [he']
    exact ⟨fun j _ _ => ⟨rfl, rfl, rfl, rfl⟩, hq0, r, fun j _ => rfl⟩
  · refine ⟨fun j hr hs => ?_, fun q hq => ?_, i, fun j hj => (ho j hj).1⟩
    · by_cases hj : j = i
      · subst hj
        obtain ⟨h1, h2⟩ := h.base.still hr hs
        rcases hi with ⟨-, a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
        · obtain ⟨b1, b2⟩ := hL s2 F n hn h3 R r s g (fr j) j (hfr j) h
          rw [ite_eq_right (by tauto)] at b2
          exact ⟨a1, a2, a3.trans (b1.trans h1.symm), a4.trans (b2.trans h2.symm)⟩
        · rw [h2, segment_same, Set.mem_singleton_iff] at a3
          rw [a3, segment_same, Set.mem_singleton_iff] at a4
          exact ⟨a4, a1.trans h1, a2, a3.trans h2.symm⟩
      · exact ho j hj
    · obtain ⟨c1, c2, c3, c4, c5, c6, -⟩ := hq0 q hq
      by_cases hj : q = i
      · subst hj
        rcases hi with ⟨-, a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩
        · obtain ⟨b1, b2⟩ := hL s2 F n hn h3 R r s g (fr q) q (hfr q) h
          rw [ite_eq_left hq] at b2
          have hd := a4.trans b2
          refine ⟨a2.trans c1, a3.trans (b1.trans c1), ?_, ?_, ?_, ?_, ?_⟩
          · show g'.pos q 0 = _; rw [show g'.pos q = g.pos q from a1]; exact c3
          · rw [show heldDest (ruleTwo s2 F n) g' q = _ from hd]; rfl
          · rw [show heldDest (ruleTwo s2 F n) g' q = _ from hd]; exact le_rfl
          · rw [show heldDest (ruleTwo s2 F n) g' q = _ from hd,
              show g'.pos q = g.pos q from a1]
            exact c5.trans c6
          · rw [show g'.pos q = g.pos q from a1]
        · obtain ⟨u, u0, u1, hu⟩ := mem_segment_coord a3
          obtain ⟨w, w0, w1, hw⟩ := mem_segment_coord a4
          have hu0 := hu 0; have hu1 := hu 1; have hw0 := hw 0; have hw1 := hw 1
          have e0 : heldDest (ruleTwo s2 F n) g' q 0 = R.p q 0 := by
            show heldDest (ruleTwo s2 F n) (eventTwo (ruleTwo s2 F n) g fr tr ev) q 0 = _
            rw [hu0, c3, c4]; ring
          have e1 : heldDest (ruleTwo s2 F n) g q 1 ≤ heldDest (ruleTwo s2 F n) g' q 1 := by
            show _ ≤ heldDest (ruleTwo s2 F n) (eventTwo (ruleTwo s2 F n) g fr tr ev) q 1
            rw [hu1]; nlinarith
          have e2 : heldDest (ruleTwo s2 F n) g' q 1 ≤ g.pos q 1 := by
            show heldDest (ruleTwo s2 F n) (eventTwo (ruleTwo s2 F n) g fr tr ev) q 1 ≤ _
            rw [hu1]; nlinarith
          refine ⟨a1.trans c2, a2.trans c2, ?_, e0, c5.trans e1, ?_, ?_⟩
          · show (eventTwo (ruleTwo s2 F n) g fr tr ev).pos q 0 = _
            rw [hw0, c3, show heldDest (ruleTwo s2 F n) (eventTwo (ruleTwo s2 F n) g fr tr ev) q 0
              = _ from e0]; ring
          · show heldDest (ruleTwo s2 F n) g' q 1 ≤
              (eventTwo (ruleTwo s2 F n) g fr tr ev).pos q 1
            rw [hw1]
            show heldDest (ruleTwo s2 F n) g' q 1 ≤
              g.pos q 1 + w * (heldDest (ruleTwo s2 F n) g' q 1 - g.pos q 1)
            nlinarith
          · show (eventTwo (ruleTwo s2 F n) g fr tr ev).pos q 1 ≤ _
            rw [hw1]
            show g.pos q 1 + w * (heldDest (ruleTwo s2 F n) g' q 1 - g.pos q 1) ≤ _
            nlinarith
      · obtain ⟨a1, a2, a3, a4⟩ := ho q hj
        show (eventTwo (ruleTwo s2 F n) g fr tr ev).lt q = _ ∧
          heldLight _ (eventTwo (ruleTwo s2 F n) g fr tr ev) q = _ ∧
          (eventTwo (ruleTwo s2 F n) g fr tr ev).pos q 0 = _ ∧
          heldDest _ (eventTwo (ruleTwo s2 F n) g fr tr ev) q 0 = _ ∧
          _ ≤ heldDest _ (eventTwo (ruleTwo s2 F n) g fr tr ev) q 1 ∧
          heldDest _ (eventTwo (ruleTwo s2 F n) g fr tr ev) q 1 ≤
            (eventTwo (ruleTwo s2 F n) g fr tr ev).pos q 1 ∧
          (eventTwo (ruleTwo s2 F n) g fr tr ev).pos q 1 ≤ _
        rw [a1, a2, a3, a4]
        exact ⟨c1, c2, c3, c4, c5, c6, le_rfl⟩

/-- A walking end keeps distance `2` from everybody on its way. -/
theorem Round.Walk.apart {rule : Rule n} {g : GS n (Fin 10)} (h : R.Walk F rule r s g)
    (hF : 0 < F.card) {q j : Fin n} (hq : q = r ∨ q = s) (hj : j ≠ q) {x : P}
    (h0 : x 0 = R.p q 0) (h1 : R.X + pairGap F ≤ x 1) (h2 : x 1 ≤ g.pos q 1) :
    2 ≤ dist x (g.pos j) := by
  have G := h.geo
  have hC := two_lt_pairGap hF
  have hqN : R.Next q := by rcases hq with rfl | rfl; exacts [h.endR.1, h.endS.1]
  have hx : x 1 ≤ R.p q 1 := h2.trans (h.walk q hq).2.2.2.2.2
  have hp := two_le_dist_iff.1 (G.fatStart q j (Ne.symm hj))
  rw [two_le_dist_iff]
  by_cases hD : j ∈ R.D
  · have : g.pos j 1 ≤ R.X := by
      by_cases ha : j = R.a
      · rw [ha, G.eyeA]
      by_cases hb : j = R.b
      · rw [hb, G.eyeB]
      linarith [(G.old j hD ha hb).1]
    nlinarith [sq_nonneg (x 0 - g.pos j 0)]
  · have hc := hqN.2 j hD
    rw [G.height j, h0]
    by_cases hw : j = r ∨ j = s
    · have hjN : R.Next j := by rcases hw with rfl | rfl; exacts [h.endR.1, h.endS.1]
      have he : R.p j 1 = R.p q 1 := le_antisymm (hjN.2 q hqN.1) hc
      rw [he, sub_self] at hp
      nlinarith [sq_nonneg (x 1 - g.pos j 1)]
    · push Not at hw
      rw [(h.rest j hD hw.1 hw.2).1]
      nlinarith

/-- **Obligation 5** of `TwoPhaseTwoRule` from the *Looks* of the walk. -/
theorem walkStep (hL : WalkLook) : WalkStep := by
  intro s2 F n hn h3 R r s g fr tr ev hfr h
  obtain ⟨ho, hw, i, hi⟩ := hL.effect (tr := tr) (ev := ev) hn h3 hfr h
  have B := h.base
  have G := B.geo
  set g' := eventTwo (ruleTwo s2 F n) g fr tr ev with hg'
  have hF : 0 < F.card := by omega
  have hrD : r ∉ R.D := B.endR.1.1
  have hsD : s ∉ R.D := B.endS.1.1
  have hDo : ∀ j ∈ R.D, g'.pos j = g.pos j ∧ g'.lt j = g.lt j ∧
      heldLight (ruleTwo s2 F n) g' j = heldLight (ruleTwo s2 F n) g j ∧
      heldDest (ruleTwo s2 F n) g' j = heldDest (ruleTwo s2 F n) g j := fun j hj =>
    ho j (fun e => hrD (e ▸ hj)) (fun e => hsD (e ▸ hj))
  have hsw : SweptFree .touchAllowed g.pos g'.pos := by
    refine swept_of_one G.fat i hi fun j hj x hx => ?_
    by_cases hq : i = r ∨ i = s
    · obtain ⟨-, -, c3, -, c5, c6, c7⟩ := hw i hq
      obtain ⟨u, u0, u1, hu⟩ := mem_segment_coord hx
      refine B.apart hF hq hj ?_ ?_ ?_
      · rw [hu 0, c3, G.height i]; ring
      · rw [hu 1]; nlinarith
      · rw [hu 1]; nlinarith
    · push Not at hq
      rw [(ho i hq.1 hq.2).1, segment_same, Set.mem_singleton_iff] at hx
      subst hx; exact G.fat i j (Ne.symm hj)
  refine ⟨hsw, ⟨⟨fat_of_swept hsw, fresh_gstep G.fresh _ _ _, G.fatStart, G.noMirror, G.memA, G.memB,
    G.below, G.mirror, fun j => ?_, G.paired, ?_, ?_, ?_, ?_, ?_, G.room⟩, ?_, B.balanced, B.endR,
    B.endS, B.belowR, B.mirrorRS, ?_, ?_⟩⟩
  · by_cases hq : j = r ∨ j = s
    · exact (hw j hq).2.2.1
    · push Not at hq; rw [(ho j hq.1 hq.2).1]; exact G.height j
  · rw [(hDo _ G.memA).1]; exact G.eyeA
  · rw [(hDo _ G.memB).1]; exact G.eyeB
  · intro j hj ha hb
    obtain ⟨a1, a2, a3, a4⟩ := hDo j hj
    rw [a1, a2, a3, a4]; exact G.old j hj ha hb
  · intro j hj k hk
    rw [(hDo j hj).1, (hDo k hk).1]; exact G.gaps j hj k hk
  · rcases G.prev with hp | ⟨j, hj, hp⟩
    · exact Or.inl hp
    · exact Or.inr ⟨j, hj, by rw [(hDo j hj).1]; exact hp⟩
  · intro e he
    have heD : e ∈ R.D := by rcases he with rfl | rfl; exacts [G.memA, G.memB]
    obtain ⟨a1, a2, a3, a4⟩ := hDo e heD
    rw [a1, a2, a3, a4]; exact B.eye e he
  · intro q hq
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := hw q hq
    exact ⟨c1, c2, c4, c5, c6, c7.trans (B.walk q hq).2.2.2.2.2⟩
  · intro j hj hr hs
    obtain ⟨a1, a2, a3, a4⟩ := ho j hr hs
    rw [a1, a2, a3, a4]; exact B.rest j hj hr hs

/-- **Obligation 8** of `TwoPhaseTwoRule` from the *Looks* of the walk: each cycle of an end gains at
least `1` or ends at its place, where the end stays. -/
theorem walkProgress (hL : WalkLook) : WalkProgress := by
  intro s2 F n hn h3 R r s g fr tr ev hR hfr h
  have hstep : ∀ q, q = r ∨ q = s → ∀ t, (g (t + 1)).pos q 1 ≤ (g t).pos q 1 := fun q hq t => by
    have := ((hL.effect (tr := tr t) (ev := ev t) hn h3 (hfr t) (h t)).2.1 q hq).2.2.2.2.2.2
    rw [hR.step t]; exact this
  have hanti : ∀ q, q = r ∨ q = s → ∀ t t', t ≤ t' → (g t').pos q 1 ≤ (g t).pos q 1 :=
    fun q hq t t' htt => antitone_nat_of_succ_le (f := fun t => (g t).pos q 1) (hstep q hq) htt
  have hlow : ∀ q, q = r ∨ q = s → ∀ t, R.X + pairGap F ≤ (g t).pos q 1 := fun q hq t => by
    obtain ⟨-, -, -, h1, h2, -⟩ := (h t).base.walk q hq
    exact h1.trans h2
  have harr : ∀ q, q = r ∨ q = s → ∀ (m t : ℕ), (g t).pos q 1 ≤ R.X + pairGap F + m →
      ∃ t', (g t').pos q 1 = R.X + pairGap F := by
    intro q hq m
    induction m with
    | zero => exact fun t ht => ⟨t, le_antisymm (by simpa using ht) (hlow q hq t)⟩
    | succ m ih =>
      intro t ht
      obtain ⟨l, hl, hidle, hev⟩ := next_look hR q t
      obtain ⟨-, k, hk, hpos⟩ := cycle hR hidle hev
      have hd : (fr l q).toGlobal ((ruleTwo s2 F n)
          (oview .unlimited (fatSight n) (fr l q) (cur (g l)) q)).2 =
          pt2 (R.p q 0) (R.X + pairGap F) := by
        have := (hL s2 F n hn h3 R r s (g l) (fr l q) q (hfr l q) (h l)).2
        rwa [ite_eq_left hq] at this
      rw [hd] at hpos
      rcases stop_gain (p := (g l).pos q) (D := pt2 (R.p q 0) (R.X + pairGap F)) (τ := tr l q)
        (k := 1) (k' := 0) (by decide) ((h l).base.geo.height q) with h1 | h1
      · exact ⟨k, by rw [hpos, h1]; rfl⟩
      · rw [← hpos] at h1
        have h2 := hanti q hq l k hk.le
        have h4 := hanti q hq t l hl
        rw [abs_of_nonpos (by linarith)] at h1
        exact ih k (by push_cast at ht; linarith)
  have hex : ∀ q, q = r ∨ q = s → ∃ t', (g t').pos q 1 = R.X + pairGap F := fun q hq => by
    obtain ⟨m, hm⟩ := exists_nat_ge ((g 0).pos q 1 - (R.X + pairGap F))
    exact harr q hq m 0 (by linarith)
  obtain ⟨t1, h1⟩ := hex r (Or.inl rfl)
  obtain ⟨t2, h2⟩ := hex s (Or.inr rfl)
  refine (h (max t1 t2)).far ⟨le_antisymm ?_ (hlow r (Or.inl rfl) _),
    le_antisymm ?_ (hlow s (Or.inr rfl) _)⟩
  · rw [← h1]; exact hanti r (Or.inl rfl) _ _ (le_max_left _ _)
  · rw [← h2]; exact hanti s (Or.inr rfl) _ _ (le_max_right _ _)

end WalkRun

/-- `PhaseTwoTwo` from the *Looks* of the walk and the two other stages. -/
theorem phaseTwoTwo_of_walk (hW : WalkLook) (h1 : EyeStep) (h2 : EyeProgress) (h3 : SwitchStep)
    (h4 : SwitchProgress) : PhaseTwoTwo :=
  phaseTwoTwo_of ⟨h1, h2, walkStep hW, walkProgress hW, h3, h4⟩

/-- **[Bose2020Fat] Thm 6 for the repaired program**: with the rule `phaseTwoRule` every run from the
end of Phase 1 with two terminal robots reaches the leader boundary, collision free, whatever Stage 2
does. -/
theorem phaseTwoTwo : PhaseTwoTwo :=
  phaseTwoTwo_of_walk walkLook (eyeStep eyeLook) (eyeProgress eyeLook) (switchStep switchLook)
    (switchProgress switchLook)

end

end MobilityMatters.Survey.PatternFormation.BoseFat.Two

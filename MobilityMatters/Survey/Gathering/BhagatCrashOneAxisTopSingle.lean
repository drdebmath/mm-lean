module

public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopSupport
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopHold
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopLook
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopEntry
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopRevisit
public import MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopReach

@[expose] public section

/-!
# `GatheringObstructed`: under a constant maximal height the top becomes one point

Hub task #1195 piece ([Bhagat2016Faulttolerant] §4.3, Lemma 6 and Theorem 3, case analysis of the top
line): if from `T₀` on the maximal height is the constant `h`, then from some time on one point `g`
is the only occupied point at height `h`.

| Source | Lean name | Status |
|---|---|---|
| [Bhagat2016Faulttolerant] §4.3, Lemma 6 / Theorem 3 (the top line becomes one fixed point) | `single_top` | PROVED (from the hub #1222 pieces `top_support`, `extreme_hold`, `top_look`, `entry_corner`, `top_looks`, `correct_reach`, subtasks #1232-1237) |

Proof (assembly): the top points lie in a finite set from some time on (`top_support`); let `I` be
those occupied infinitely often, so from `T₃` on every top point is in `I`; let `w`, `e` be the
West-most and East-most points of `I`.  Both, once occupied late enough, stay occupied
(`extreme_hold`).  If `w = e` it is the single top point `g`.  Otherwise some correct robot `c` is at
height `h` infinitely often (`correct_reach`, pigeonhole); looking there (`top_looks`) beside `w` or
`e` it is interior and descends (`top_look`); its next rise to height `h` ends at a corner of an
earlier top line (`entry_corner`), that is at `w` or `e`; its next look there (`top_looks`) finds it a
corner of a top line of two points, which `top_look` excludes.
-/

namespace MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopSingle

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Plane
open MobilityMatters.Survey.Gathering.BhagatCrashOneAxisProgram

theorem single_top {axes : PlaneAxes} {k : ℕ} {alg : PlaneAlgo axes k}
    (r : PlaneEventRun axes alg) (d : PlaneEventCrash r)
    (hrule : ∀ t i a cf, r.ev t = .compute i → (r.state t).phase i = .looked a cf →
      ∃ (b : Bool) (τ : ℝ), (r.state (t + 1)).phase i =
        .moving (stopPoint (r.posAt t i)
          (bdestB b (r.posAt t i) (Finset.univ.image fun j => ((cf j).1 : P))) τ 1))
    (hfair : ∀ i, i ∉ d.crashed → ∀ T, ∃ t ≥ T, r.Completes t i)
    (hcor : ∃ i, i ∉ d.crashed) (T₀ : ℕ) (h : ℝ)
    (hh : ∀ t ≥ T₀, (∃ j, r.posAt t j 1 = h) ∧ ∀ j, r.posAt t j 1 ≤ h) :
    ∃ (T : ℕ) (g : P), ∀ t ≥ T,
      (∃ j, r.posAt t j = g) ∧
        ∀ j, r.posAt t j 1 ≤ g 1 ∧ (r.posAt t j 1 = g 1 → r.posAt t j = g) := by
  classical
  obtain ⟨A, Ta, hA⟩ := BhagatCrashOneAxisTopSupport.top_support r d hrule hfair T₀ h hh
  obtain ⟨A', hA'def⟩ : ∃ A' : Finset P,
      A' = A.filter (fun a => a 1 = h ∧ ∀ T, ∃ t ≥ T, ∃ j, r.posAt t j = a) := ⟨_, rfl⟩
  have hmemA' : ∀ a ∈ A', a 1 = h ∧ ∀ T, ∃ t ≥ T, ∃ j, r.posAt t j = a := by
    intro a ha
    rw [hA'def, Finset.mem_filter] at ha
    exact ha.2
  -- from some time on, every top point is occupied infinitely often
  have hfin : ∃ T3', ∀ t ≥ T3', ∀ j, r.posAt t j 1 = h → r.posAt t j ∈ A' := by
    have hb : ∀ a ∈ A, ∃ Tb : ℕ, ∀ t ≥ Tb, ∀ j, r.posAt t j 1 = h → r.posAt t j = a → a ∈ A' := by
      intro a ha
      by_cases hinf : ∀ T, ∃ t ≥ T, ∃ j, r.posAt t j = a
      · refine ⟨0, fun t _ j hj hja => ?_⟩
        rw [hA'def, Finset.mem_filter]
        exact ⟨ha, by rw [← hja]; exact hj, hinf⟩
      · push Not at hinf
        obtain ⟨Tb, hTb⟩ := hinf
        exact ⟨Tb, fun t ht j _ hja => absurd hja (hTb t ht j)⟩
    choose! Tb hTb using hb
    refine ⟨max Ta (A.sup Tb), fun t ht j hj => ?_⟩
    have hjA := hA t (le_trans (le_max_left _ _) ht) j hj
    exact hTb _ hjA t (le_trans (le_trans (Finset.le_sup hjA) (le_max_right _ _)) ht) j hj rfl
  obtain ⟨T3', hT3'⟩ := hfin
  obtain ⟨T3, hT3, hT30⟩ : ∃ T3, (∀ t ≥ T3, ∀ j, r.posAt t j 1 = h → r.posAt t j ∈ A') ∧
      T₀ ≤ T3 := ⟨max T3' T₀, fun t ht => hT3' t (le_trans (le_max_left _ _) ht), le_max_right _ _⟩
  obtain ⟨j0, hj0⟩ := (hh T3 hT30).1
  have hne : A'.Nonempty := ⟨_, hT3 T3 le_rfl j0 hj0⟩
  obtain ⟨w, hwA, hwmin⟩ := Finset.exists_min_image A' (fun a => a 0) hne
  obtain ⟨e, heA, hemax⟩ := Finset.exists_max_image A' (fun a => a 0) hne
  have hw1 : w 1 = h := (hmemA' w hwA).1
  have he1 : e 1 = h := (hmemA' e heA).1
  -- the extremes, once occupied, stay occupied
  obtain ⟨Tw, hTw, hwhold⟩ := BhagatCrashOneAxisTopHold.extreme_hold r d hrule hfair T₀ h hh
    T3 hT30 w hw1 (Or.inl fun t ht j hj => hwmin _ (hT3 t ht j hj))
  obtain ⟨tw, htw, hwocc⟩ := (hmemA' w hwA).2 Tw
  have hwall : ∀ t ≥ tw, ∃ j, r.posAt t j = w := fun t ht => hwhold tw htw hwocc t ht
  obtain ⟨Te, hTe, hehold⟩ := BhagatCrashOneAxisTopHold.extreme_hold r d hrule hfair T₀ h hh
    T3 hT30 e he1 (Or.inr fun t ht j hj => hemax _ (hT3 t ht j hj))
  obtain ⟨te, hte, heocc⟩ := (hmemA' e heA).2 Te
  have heall : ∀ t ≥ te, ∃ j, r.posAt t j = e := fun t ht => hehold te hte heocc t ht
  by_cases hwe : w = e
  · subst hwe
    refine ⟨max tw T3, w, fun t ht => ⟨hwall t (le_trans (le_max_left _ _) ht), fun j => ?_⟩⟩
    have ht3 : T3 ≤ t := le_trans (le_max_right _ _) ht
    refine ⟨by rw [hw1]; exact (hh t (le_trans hT30 ht3)).2 j, fun hj => ?_⟩
    have hjA := hT3 t ht3 j (hj.trans hw1)
    exact bc_ext (le_antisymm (hemax _ hjA) (hwmin _ hjA)) hj
  · exfalso
    obtain ⟨T5, htwT5, hteT5, hT3T5⟩ : ∃ T5, tw ≤ T5 ∧ te ≤ T5 ∧ T3 ≤ T5 :=
      ⟨max (max tw te) T3, le_trans (le_max_left _ _) (le_max_left _ _),
        le_trans (le_max_right _ _) (le_max_left _ _), le_max_right _ _⟩
    have hT50 : T₀ ≤ T5 := le_trans hT30 hT3T5
    obtain ⟨T5', hT5', hQ5a⟩ :=
      BhagatCrashOneAxisTopRevisit.top_looks r d hrule hfair T₀ h hh T5 hT50
    -- a correct robot at `w` or `e` late enough is impossible
    have hK : ∀ t ≥ T5', ∀ c, c ∉ d.crashed → (r.posAt t c = w ∨ r.posAt t c = e) → False := by
      intro t ht c hc hcwe
      have hch : r.posAt t c 1 = h := by
        rcases hcwe with h' | h'
        · rw [h']; exact hw1
        · rw [h']; exact he1
      obtain ⟨s, hs, hl, hps⟩ := hQ5a t ht c hc hch
      have hsT5 : T5 ≤ s := hs
      obtain ⟨jw, hjw⟩ := hwall s (le_trans htwT5 hsT5)
      obtain ⟨je, hje⟩ := heall s (le_trans hteT5 hsT5)
      have hch' : r.posAt s c 1 = h := by rw [hps]; exact hch
      rcases hcwe with hcw | hce
      · obtain ⟨⟨j, hj1, hj0⟩, -, -⟩ :=
          BhagatCrashOneAxisTopLook.top_look r d hrule hfair T₀ h hh s c (le_trans hT50 hsT5) hc
            hl hch' ⟨je, by rw [hje]; exact he1, by rw [hje, hps, hcw]; exact Ne.symm hwe⟩
        have h2 := hwmin _ (hT3 s (le_trans hT3T5 hsT5) j hj1)
        rw [hps, hcw] at hj0
        exact absurd hj0 (not_lt.2 h2)
      · obtain ⟨-, ⟨j, hj1, hj0⟩, -⟩ :=
          BhagatCrashOneAxisTopLook.top_look r d hrule hfair T₀ h hh s c (le_trans hT50 hsT5) hc
            hl hch' ⟨jw, by rw [hjw]; exact hw1, by rw [hjw, hps, hce]; exact hwe⟩
        have h2 := hemax _ (hT3 s (le_trans hT3T5 hsT5) j hj1)
        rw [hps, hce] at hj0
        exact absurd hj0 (not_lt.2 h2)
    obtain ⟨T45, hT5T45, hT5'T45⟩ : ∃ T45, T5 ≤ T45 ∧ T5' ≤ T45 :=
      ⟨max T5 T5', le_max_left _ _, le_max_right _ _⟩
    obtain ⟨T4', hT4', hQ4⟩ :=
      BhagatCrashOneAxisTopEntry.entry_corner r d hrule hfair T₀ h hh T45 (le_trans hT50 hT5T45)
    obtain ⟨T6, hT6, hQ5b⟩ := BhagatCrashOneAxisTopRevisit.top_looks r d hrule hfair T₀ h hh T4'
      (le_trans (le_trans hT50 hT5T45) hT4')
    -- some correct robot is at height `h` infinitely often
    obtain ⟨c, hc, hcinf⟩ : ∃ c, c ∉ d.crashed ∧ ∀ T, ∃ t ≥ T, r.posAt t c 1 = h := by
      by_contra hno
      push Not at hno
      choose! Tb hTb using hno
      obtain ⟨t, ht, c, hc, hch⟩ :=
        BhagatCrashOneAxisTopReach.correct_reach r d hrule hfair T₀ h hh hcor (Finset.univ.sup Tb)
      exact hTb c hc t (le_trans (Finset.le_sup (Finset.mem_univ c)) ht) hch
    obtain ⟨t1, ht1, hc1⟩ := hcinf T6
    obtain ⟨s1, hs1, hl1, hps1⟩ := hQ5b t1 ht1 c hc hc1
    have hs1T5 : T5 ≤ s1 := le_trans (le_trans hT5T45 hT4') hs1
    have hother : ∃ j, r.posAt s1 j 1 = h ∧ r.posAt s1 j ≠ r.posAt s1 c := by
      obtain ⟨jw, hjw⟩ := hwall s1 (le_trans htwT5 hs1T5)
      obtain ⟨je, hje⟩ := heall s1 (le_trans hteT5 hs1T5)
      by_cases hcw : r.posAt s1 c = w
      · exact ⟨je, by rw [hje]; exact he1, by rw [hje, hcw]; exact Ne.symm hwe⟩
      · exact ⟨jw, by rw [hjw]; exact hw1, by rw [hjw]; exact Ne.symm hcw⟩
    have hch1 : r.posAt s1 c 1 = h := by rw [hps1]; exact hc1
    obtain ⟨-, -, t2, ht2, hbelow⟩ := BhagatCrashOneAxisTopLook.top_look r d hrule hfair T₀ h hh
      s1 c (le_trans hT50 hs1T5) hc hl1 hch1 hother
    obtain ⟨t3, ht3, hc3⟩ := hcinf t2
    have hex : ∃ n, r.posAt (t2 + n) c 1 = h :=
      ⟨t3 - t2, by rw [Nat.add_sub_cancel' ht3]; exact hc3⟩
    obtain ⟨m, hmspec, hmmin⟩ : ∃ m, r.posAt (t2 + m) c 1 = h ∧
        ∀ n < m, ¬ r.posAt (t2 + n) c 1 = h :=
      ⟨Nat.find hex, Nat.find_spec hex, fun n hn => Nat.find_min hex hn⟩
    have hs1T4 : T4' ≤ s1 := hs1
    rcases m with _ | m
    · rw [Nat.add_zero] at hmspec
      linarith
    · have hT0t : T₀ ≤ t2 + m := by
        have := le_trans hT50 hs1T5
        omega
      have hte' : r.posAt (t2 + m) c 1 < h :=
        lt_of_le_of_ne ((hh _ hT0t).2 c) (hmmin m (Nat.lt_succ_self m))
      have hte'' : r.posAt (t2 + m + 1) c 1 = h := hmspec
      have htT4 : t2 + m ≥ T4' := by omega
      obtain ⟨s', hs', -, -, hcorner⟩ := hQ4 (t2 + m) htT4 c hc hte' hte''
      have hs'T5 : T5 ≤ s' := le_trans hT5T45 hs'
      have hT3x : T3 ≤ t2 + m + 1 := by
        have := le_trans hT5T45 hT4'
        omega
      have hxA := hT3 (t2 + m + 1) hT3x c hte''
      have hKx : t2 + m + 1 ≥ T5' := by
        have := le_trans hT5'T45 hT4'
        omega
      rcases hcorner with hW | hE
      · obtain ⟨jw, hjw⟩ := hwall s' (le_trans htwT5 hs'T5)
        have h1 := hW jw (by rw [hjw]; exact hw1)
        rw [hjw] at h1
        exact hK _ hKx c hc
          (Or.inl (bc_ext (le_antisymm h1 (hwmin _ hxA)) (by rw [hte'', hw1])))
      · obtain ⟨je, hje⟩ := heall s' (le_trans hteT5 hs'T5)
        have h1 := hE je (by rw [hje]; exact he1)
        rw [hje] at h1
        exact hK _ hKx c hc
          (Or.inr (bc_ext (le_antisymm (hemax _ hxA) h1) (by rw [hte'', he1])))

end MobilityMatters.Survey.Gathering.BhagatCrashOneAxisTopSingle

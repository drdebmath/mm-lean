module

public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.ThreeLineInterior

@[expose] public section

/-!
# A fair nonexploring run on a finite line

| Source | Lean name | Status |
| --- | --- | --- |
| Model-specific argument for Bramas2026AsyncGrid, Theorem 3 (PDF p. 9), audit #240 | `lineFiniteThree` | PROVED (hub task 612; finite-line adversary obligation, from `lineAtMostTwo` (#610) and `lineInteriorThree` (#611)) |
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

/-- Depth band of the line `[0, n)`: at least `m` nodes from both endpoints. -/
abbrev TlfDeep (n : ℕ) (m x : ℤ) : Prop := m ≤ x ∧ x ≤ (n : ℤ) - 1 - m

/-- A segment move stays on the segment. -/
theorem tlf_tick_mem {k : ℕ} (nodes : Set ℤ) (rule : LineRule) (pos : Fin k → ℤ) (b : Bool)
    (i : Fin k) (h : pos i ∈ nodes) : lineTick nodes rule pos b i ∈ nodes := by
  unfold lineTick
  extract_lets orient visible counts step
  split
  next hc => exact hc.2.2
  next => exact h

/-- Away from the walls and from the other robots, a segment move of an embedded team
equals its wall-free move. -/
theorem tlf_tick_embed {k : ℕ} (n : ℕ) (rule : LineRule) (σ : Fin k → Fin 3)
    (hσ : Function.Injective σ) (Y : Fin 3 → ℤ) (Z : Fin k → ℤ) (hYZ : ∀ c, Y (σ c) = Z c)
    (b : Bool) (a : Fin k) (hwall : 2 ≤ Z a ∧ Z a ≤ (n : ℤ) - 3)
    (hfar : ∀ j, (∀ c, σ c ≠ j) → Y j + 3 ≤ Z a ∨ Z a + 3 ≤ Y j) :
    lineTick (lineSegment n) rule Y b (σ a) = lineTick Set.univ rule Z b a := by
  have hV : ∀ d : ℤ, (|d| ≤ 2 ∧ Z a + (if b then -d else d) ∈ lineSegment n) ↔
      (|d| ≤ 2 ∧ Z a + (if b then -d else d) ∈ (Set.univ : Set ℤ)) := by
    intro d
    simp only [lineSegment, Set.mem_Ico, Set.mem_univ, and_true]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      have := abs_le.mp h
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> constructor <;> omega
  unfold lineTick
  simp only [hYZ, hV]
  congr
  all_goals
    funext d
    symm
    apply Finset.card_bij (fun c _ => σ c)
    · intro c hc
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact ⟨hc.1, by rw [hYZ]; exact hc.2⟩
    · intro c _ c' _ h
      exact hσ h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
      by_cases hr : ∃ c, σ c = j
      · obtain ⟨c, rfl⟩ := hr
        refine ⟨c, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
        exact ⟨hj.1, by rw [← hYZ]; exact hj.2⟩
      · push Not at hr
        have h1 := hfar j hr
        have h2 := abs_le.mp hj.1.1
        have h3 := hj.2
        exfalso
        cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at h3 <;> omega


/-- The trajectory of a segment schedule. -/
noncomputable def tlfTraj (n : ℕ) (rule : LineRule) (X : Fin 3 → ℤ) (act : ℕ → Finset (Fin 3))
    (bw : ℕ → Fin 3 → Bool) : ℕ → Fin 3 → ℤ
  | 0 => X
  | t + 1 => fun i => if i ∈ act t then
      lineTick (lineSegment n) rule (tlfTraj n rule X act bw t) (bw t i) i
      else tlfTraj n rule X act bw t i

/-- The segment run of a fair schedule. -/
noncomputable def tlfMkRun (n : ℕ) (rule : LineRule) (X : Fin 3 → ℤ)
    (hX : ∀ i, X i ∈ lineSegment n) (act : ℕ → Finset (Fin 3)) (bw : ℕ → Fin 3 → Bool)
    (hne : ∀ t, (act t).Nonempty) (hfair : ∀ i t, ∃ u ≥ t, i ∈ act u) :
    LineRun (lineSegment n) rule X where
  pos := tlfTraj n rule X act bw
  active := act
  backward := bw
  initial := rfl
  valid t := by
    induction t with
    | zero => exact hX
    | succ t ih =>
      intro i
      show (if i ∈ act t then _ else _) ∈ _
      split_ifs
      · exact tlf_tick_mem _ _ _ _ _ (ih i)
      · exact ih i
  nonempty := hne
  step _ _ := rfl
  fair := hfair

/-- Concatenation of a prefix of one run with a run from the reached configuration. -/
noncomputable def tlfSplice {nodes : Set ℤ} {rule : LineRule} {X : Fin 3 → ℤ}
    (r1 : LineRun nodes rule X) (t0 : ℕ) (r2 : LineRun nodes rule (r1.pos t0)) :
    LineRun nodes rule X where
  pos s := if s < t0 then r1.pos s else r2.pos (s - t0)
  active s := if s < t0 then r1.active s else r2.active (s - t0)
  backward s := if s < t0 then r1.backward s else r2.backward (s - t0)
  initial := by
    show (if 0 < t0 then r1.pos 0 else r2.pos (0 - t0)) = X
    split_ifs with h
    · exact r1.initial
    · obtain rfl : t0 = 0 := by omega
      rw [Nat.zero_sub, r2.initial, r1.initial]
  valid s i := by
    show (if s < t0 then r1.pos s else r2.pos (s - t0)) i ∈ nodes
    split_ifs
    · exact r1.valid s i
    · exact r2.valid _ i
  nonempty s := by
    show (if s < t0 then r1.active s else r2.active (s - t0)).Nonempty
    split_ifs
    · exact r1.nonempty s
    · exact r2.nonempty _
  step t i := by
    by_cases h1 : t + 1 < t0
    · have h2 : t < t0 := by omega
      simp only [h1, h2, ↓reduceIte]
      exact r1.step t i
    · by_cases h2 : t < t0
      · have he : t + 1 = t0 := by omega
        simp only [h1, h2, ↓reduceIte]
        have h3 : t + 1 - t0 = 0 := by omega
        rw [h3, r2.initial, ← he]
        exact r1.step t i
      · simp only [h1, h2, ↓reduceIte]
        have h3 : t + 1 - t0 = (t - t0) + 1 := by omega
        rw [h3]
        exact r2.step (t - t0) i
  fair i t := by
    obtain ⟨u, _, hi⟩ := r2.fair i t
    refine ⟨u + t0, by omega, ?_⟩
    show i ∈ (if u + t0 < t0 then r1.active (u + t0) else r2.active (u + t0 - t0))
    rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), Nat.add_sub_cancel]
    exact hi

/-- For a run `r1` and a run `r2` from the configuration `r1` reaches at time `t0`, the concatenated run
`tlfSplice r1 t0 r2` has at time `t0 + s` the positions of `r2` at time `s`. -/
theorem tlf_splice_pos {nodes : Set ℤ} {rule : LineRule} {X : Fin 3 → ℤ}
    (r1 : LineRun nodes rule X) (t0 : ℕ) (r2 : LineRun nodes rule (r1.pos t0)) (s : ℕ) :
    (tlfSplice r1 t0 r2).pos (t0 + s) = r2.pos s := by
  show (if t0 + s < t0 then r1.pos (t0 + s) else r2.pos (t0 + s - t0)) = r2.pos s
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), Nat.add_sub_cancel_left]

/-- A configuration reached by a fair segment run from the start. -/
def TlfReach (n : ℕ) (rule : LineRule) (start C : Fin 3 → ℤ) : Prop :=
  ∃ (r : LineRun (lineSegment n) rule start) (t : ℕ), r.pos t = C

/-- The contradiction hypothesis: every fair run visits every node arbitrarily late. -/
def TlfAll (n : ℕ) (rule : LineRule) (start : Fin 3 → ℤ) : Prop :=
  ∀ (run : LineRun (lineSegment n) rule start) (v : ℤ), v ∈ lineSegment n →
    ∀ T : ℕ, ∃ t ≥ T, ∃ i, run.pos t i = v

/-- If every fair segment run from `start` visits every node arbitrarily late (`TlfAll`), and `C` is
reached from `start`, then every fair segment run from `C` visits every node `v` of the segment at
some time. -/
theorem tlf_visit {n : ℕ} {rule : LineRule} {start : Fin 3 → ℤ} (hA : TlfAll n rule start)
    {C : Fin 3 → ℤ} (hC : TlfReach n rule start C) (r : LineRun (lineSegment n) rule C)
    (v : ℤ) (hv : v ∈ lineSegment n) : ∃ t i, r.pos t i = v := by
  obtain ⟨r1, t0, rfl⟩ := hC
  obtain ⟨t, ht, i, hi⟩ := hA (tlfSplice r1 t0 r) v hv t0
  refine ⟨t - t0, i, ?_⟩
  have := tlf_splice_pos r1 t0 r (t - t0)
  rw [Nat.add_sub_cancel' ht] at this
  rw [← this]
  exact hi

/-- Reachability extends along runs: if `C` is reached from `start`, then so is every configuration of a
fair segment run from `C`. -/
theorem tlf_reach_ext {n : ℕ} {rule : LineRule} {start : Fin 3 → ℤ} {C : Fin 3 → ℤ}
    (hC : TlfReach n rule start C) (r : LineRun (lineSegment n) rule C) (t : ℕ) :
    TlfReach n rule start (r.pos t) := by
  obtain ⟨r1, t0, rfl⟩ := hC
  exact ⟨tlfSplice r1 t0 r, t0 + t, tlf_splice_pos r1 t0 r t⟩

/-- In a configuration reached by a fair segment run from `start`, every robot is on a node of the
segment. -/
theorem tlf_reach_valid {n : ℕ} {rule : LineRule} {start : Fin 3 → ℤ} {C : Fin 3 → ℤ}
    (hC : TlfReach n rule start C) : ∀ i, C i ∈ lineSegment n := by
  obtain ⟨r1, t0, rfl⟩ := hC
  exact r1.valid t0

/-- A wall-free run that keeps two nodes from both walls is a segment run. -/
noncomputable def tlfOfUniv (n : ℕ) (rule : LineRule) {X : Fin 3 → ℤ}
    (R : LineRun Set.univ rule X) (h : ∀ t i, 2 ≤ R.pos t i ∧ R.pos t i ≤ (n : ℤ) - 3) :
    LineRun (lineSegment n) rule X where
  pos := R.pos
  active := R.active
  backward := R.backward
  initial := R.initial
  valid t i := by
    have := h t i
    simp only [lineSegment, Set.mem_Ico]
    omega
  nonempty := R.nonempty
  step t i := by
    rw [R.step t i]
    split_ifs
    · exact (tlf_tick_embed n rule id Function.injective_id (R.pos t) (R.pos t) (fun _ => rfl)
        _ i (h t i) (fun j hj => absurd rfl (hj j))).symm
    · rfl
  fair := R.fair


/-- One stage: a deep team of one or two robots runs its wall-free continuation until
an outside robot first enters the band of depth `m`. -/
theorem tlf_stage {n : ℕ} {rule : LineRule} {start : Fin 3 → ℤ} (hA : TlfAll n rule start)
    {C : Fin 3 → ℤ} (hC : TlfReach n rule start C) (S : Finset (Fin 3)) (m : ℤ)
    (hm : 0 ≤ m) (hmn : m + 4 ≤ (n : ℤ) - 1 - (m + 4))
    (hSne : S.Nonempty) (hSu : S ≠ Finset.univ)
    (hS : ∀ i ∈ S, TlfDeep n (m + 4) (C i)) :
    ∃ C', TlfReach n rule start C' ∧ (∀ i ∈ S, TlfDeep n (m + 2) (C' i)) ∧
      ∃ j ∉ S, TlfDeep n m (C' j) := by
  classical
  obtain ⟨k, σ, hk0, hk2, hσ, hσS, hσsurj⟩ : ∃ (k : ℕ) (σ : Fin k → Fin 3), 0 < k ∧ k ≤ 2 ∧
      Function.Injective σ ∧ (∀ c, σ c ∈ S) ∧ (∀ i ∈ S, ∃ c, σ c = i) := by
    refine ⟨S.card, fun c => (S.equivFin.symm c).1, Finset.card_pos.mpr hSne, ?_, ?_,
      fun c => (S.equivFin.symm c).2, fun i hi => ⟨S.equivFin ⟨i, hi⟩, by simp⟩⟩
    · obtain ⟨j, hj⟩ : ∃ j, j ∉ S := by
        by_contra h
        push Not at h
        exact hSu (Finset.eq_univ_iff_forall.mpr h)
      have h1 : S ⊆ Finset.univ.erase j := fun i hi =>
        Finset.mem_erase.mpr ⟨fun h => hj (h ▸ hi), Finset.mem_univ i⟩
      have h2 := Finset.card_le_card h1
      rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin] at h2
      omega
    · exact Subtype.val_injective.comp S.equivFin.symm.injective
  have : Nonempty (Fin k) := ⟨⟨0, hk0⟩⟩
  have hinv : ∀ c, Function.invFun σ (σ c) = c := Function.leftInverse_invFun hσ
  obtain ⟨solo, hsolo⟩ := lineAtMostTwo hk0 hk2 rule (fun c => C (σ c)) (m + 4)
    ((n : ℤ) - 1 - (m + 4)) (fun c => hS _ (hσS c))
  have hCv := tlf_reach_valid hC
  obtain ⟨comb, hact, hbw⟩ : ∃ comb : LineRun (lineSegment n) rule C,
      (∀ t, comb.active t = Sᶜ ∪ (solo.active t).image σ) ∧
      (∀ t i, comb.backward t i = solo.backward t (Function.invFun σ i)) := by
    refine ⟨tlfMkRun n rule C hCv (fun t => Sᶜ ∪ (solo.active t).image σ)
      (fun t i => solo.backward t (Function.invFun σ i)) ?_ ?_, fun _ => rfl, fun _ _ => rfl⟩
    · intro t
      obtain ⟨c, hc⟩ := solo.nonempty t
      exact ⟨σ c, Finset.mem_union_right _ (Finset.mem_image_of_mem σ hc)⟩
    · intro i t
      by_cases hi : i ∈ S
      · obtain ⟨c, rfl⟩ := hσsurj i hi
        obtain ⟨u, hu, hcu⟩ := solo.fair c t
        exact ⟨u, hu, Finset.mem_union_right _ (Finset.mem_image_of_mem σ hcu)⟩
      · exact ⟨t, le_refl t, Finset.mem_union_left _ (Finset.mem_compl.mpr hi)⟩
  have inv : ∀ t, (∀ s < t, ∀ j ∉ S, ¬ TlfDeep n m (comb.pos s j)) →
      ∀ c, comb.pos t (σ c) = solo.pos t c := by
    intro t
    induction t with
    | zero =>
      intro _ c
      rw [comb.initial, solo.initial]
    | succ t ih =>
      intro hs c
      have IH := ih (fun s hst => hs s (by omega))
      rw [comb.step, solo.step, hact, hbw, hinv]
      have hmem : σ c ∈ Sᶜ ∪ (solo.active t).image σ ↔ c ∈ solo.active t := by
        rw [Finset.mem_union, Finset.mem_compl, hσ.mem_finset_image]
        constructor
        · rintro (h | h)
          · exact absurd (hσS c) h
          · exact h
        · exact Or.inr
      by_cases hc : c ∈ solo.active t
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (hmem.mpr hc)), ite_eq_left_of_eq_true _ _ (eq_true hc)]
        have hb := hsolo t c
        apply tlf_tick_embed n rule σ hσ (comb.pos t) (solo.pos t) IH
        · constructor <;> omega
        · intro j hj
          have hjS : j ∉ S := fun h => by
            obtain ⟨c', hc'⟩ := hσsurj j h
            exact hj c' hc'
          have := hs t (by omega) j hjS
          simp only [TlfDeep] at this
          omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hc (hmem.mp h))),
          ite_eq_right_of_eq_false _ _ (eq_false hc), IH]
  by_cases hex : ∃ t, ∃ j ∉ S, TlfDeep n m (comb.pos t j)
  · refine ⟨comb.pos (Nat.find hex), tlf_reach_ext hC comb _, ?_, Nat.find_spec hex⟩
    have hinv' := inv (Nat.find hex) (fun s hs j hj hd => Nat.find_min hex hs ⟨j, hj, hd⟩)
    intro i hi
    obtain ⟨c, rfl⟩ := hσsurj i hi
    rw [hinv']
    have := hsolo (Nat.find hex) c
    simp only [TlfDeep]
    constructor <;> omega
  · exfalso
    push Not at hex
    have hinv' : ∀ t c, comb.pos t (σ c) = solo.pos t c :=
      fun t => inv t (fun s _ j hj => hex s j hj)
    have hmseg : m ∈ lineSegment n := by
      simp only [lineSegment, Set.mem_Ico]
      omega
    obtain ⟨t, i, hti⟩ := tlf_visit hA hC comb m hmseg
    by_cases hi : i ∈ S
    · obtain ⟨c, rfl⟩ := hσsurj i hi
      rw [hinv'] at hti
      have := hsolo t c
      omega
    · have := hex t i hi
      rw [hti] at this
      exact this ⟨le_refl m, by omega⟩


/-- One stage raises the number of robots in a slightly shallower band. -/
theorem tlf_up {n : ℕ} {rule : LineRule} {start : Fin 3 → ℤ} (hA : TlfAll n rule start)
    {C : Fin 3 → ℤ} (hC : TlfReach n rule start C) (x : ℤ) (hx : 4 ≤ x)
    (hxn : x ≤ (n : ℤ) - 1 - x)
    (hne : (Finset.univ.filter (fun i => TlfDeep n x (C i))).Nonempty) :
    ∃ C', TlfReach n rule start C' ∧
      min 3 ((Finset.univ.filter (fun i => TlfDeep n x (C i))).card + 1) ≤
        (Finset.univ.filter (fun i => TlfDeep n (x - 4) (C' i))).card := by
  set S := Finset.univ.filter (fun i => TlfDeep n x (C i)) with hSdef
  by_cases hSu : S = Finset.univ
  · refine ⟨C, hC, ?_⟩
    have h1 : Finset.univ.filter (fun i => TlfDeep n (x - 4) (C i)) = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      have hi : i ∈ S := hSu ▸ Finset.mem_univ i
      simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and, TlfDeep] at hi ⊢
      constructor <;> omega
    rw [h1, Finset.card_univ, Fintype.card_fin]
    exact min_le_left _ _
  · obtain ⟨C', hC', hSd, j, hj, hjd⟩ := tlf_stage hA hC S (x - 4) (by omega) (by omega) hne hSu
      (fun i hi => by
        simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and] at hi
        simpa using hi)
    refine ⟨C', hC', le_trans (min_le_right _ _) ?_⟩
    rw [← Finset.card_insert_of_notMem hj]
    apply Finset.card_le_card
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hjd
    · have := hSd i hi
      simp only [TlfDeep] at this ⊢
      constructor <;> omega

/-- Three deep robots: the wall-free confinement run is a segment run missing node `0`. -/
theorem tlf_final {n B : ℕ} {rule : LineRule} {start : Fin 3 → ℤ} (hA : TlfAll n rule start)
    (hB : ∀ (rule : LineRule) (start : Fin 3 → ℤ) (lo hi : ℤ),
      (∀ i, lo ≤ start i ∧ start i ≤ hi) →
      ∃ run : LineRun Set.univ rule start,
        ∀ t i, lo - (B : ℤ) ≤ run.pos t i ∧ run.pos t i ≤ hi + (B : ℤ))
    (hn : 0 < n) {C : Fin 3 → ℤ} (hC : TlfReach n rule start C)
    (hdeep : ∀ i, TlfDeep n (B + 3) (C i)) : False := by
  obtain ⟨R, hR⟩ := hB rule C ((B : ℤ) + 3) ((n : ℤ) - 1 - ((B : ℤ) + 3)) (fun i => hdeep i)
  have hb : ∀ t i, 2 ≤ R.pos t i ∧ R.pos t i ≤ (n : ℤ) - 3 := by
    intro t i
    have := hR t i
    constructor <;> omega
  have h0 : (0 : ℤ) ∈ lineSegment n := by
    simp only [lineSegment, Set.mem_Ico]
    omega
  obtain ⟨t, i, hti⟩ := tlf_visit hA hC (tlfOfUniv n rule R hb) 0 h0
  have := hb t i
  change R.pos t i = 0 at hti
  omega

/-- One finite line admits a fair suffix missing a node for every oblivious rule and start. -/
theorem lineFiniteThree :
    ∃ n : ℕ, 0 < n ∧ ∀ (rule : LineRule) (start : Fin 3 → ℤ),
      (∀ i, start i ∈ lineSegment n) →
      ∃ (run : LineRun (lineSegment n) rule start) (v : ℤ),
        v ∈ lineSegment n ∧ ∃ T : ℕ, ∀ t ≥ T, ∀ i, run.pos t i ≠ v := by
  obtain ⟨B, hB⟩ := lineInteriorThree
  refine ⟨2 * (B + 11) + 1, by omega, fun rule start hstart => ?_⟩
  by_contra hcon
  have hA : TlfAll (2 * (B + 11) + 1) rule start := by
    intro run v hv T
    by_contra h
    push Not at h
    exact hcon ⟨run, v, hv, T, h⟩
  set n := 2 * (B + 11) + 1 with hn
  let R0 := tlfMkRun n rule start hstart (fun _ => Finset.univ) (fun _ _ => false)
    (fun _ => Finset.univ_nonempty) (fun i t => ⟨t, le_refl t, Finset.mem_univ i⟩)
  have hR : TlfReach n rule start start := ⟨R0, 0, R0.initial⟩
  have hHseg : ((B : ℤ) + 11) ∈ lineSegment n := by
    simp only [lineSegment, Set.mem_Ico, hn]
    push_cast
    omega
  obtain ⟨t, i, hti⟩ := tlf_visit hA hR R0 _ hHseg
  have hne0 : (Finset.univ.filter (fun j => TlfDeep n ((B : ℤ) + 11) (R0.pos t j))).Nonempty :=
    ⟨i, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, TlfDeep, hti, hn]
      push_cast
      constructor <;> omega⟩
  obtain ⟨C1, h1, hc1⟩ := tlf_up hA (tlf_reach_ext hR R0 t) ((B : ℤ) + 11) (by omega)
    (by rw [hn]; push_cast; omega) hne0
  have hc0 := Finset.card_pos.mpr hne0
  have hne1 : (Finset.univ.filter (fun j => TlfDeep n ((B : ℤ) + 11 - 4) (C1 j))).Nonempty := by
    apply Finset.card_pos.mp
    omega
  obtain ⟨C2, h2, hc2⟩ := tlf_up hA h1 ((B : ℤ) + 11 - 4) (by omega)
    (by rw [hn]; push_cast; omega) hne1
  have hall : Finset.univ.filter (fun j => TlfDeep n ((B : ℤ) + 11 - 4 - 4) (C2 j)) =
      Finset.univ := by
    apply Finset.eq_univ_of_card
    have := Finset.card_le_univ (Finset.univ.filter
      (fun j => TlfDeep n ((B : ℤ) + 11 - 4 - 4) (C2 j)))
    rw [Fintype.card_fin] at this ⊢
    omega
  apply tlf_final hA hB (by omega) h2
  intro j
  have hj : j ∈ Finset.univ.filter (fun j => TlfDeep n ((B : ℤ) + 11 - 4 - 4) (C2 j)) := by
    rw [hall]; exact Finset.mem_univ j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, TlfDeep] at hj ⊢
  constructor <;> omega

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

module

public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.ThreeLineInterior

@[expose] public section

/-!
# Four robots on a long finite line: a fair run missing a node

| Source | Lean name | Status |
| --- | --- | --- |
| Supplementary obstruction for Bramas2026AsyncGrid §2 p.3 (engine finding GR4), hub task #678 | `lineFiniteFour_of_interior` | PROVED (CONDITIONAL: on the wall-free bound `hB` for four robots, the statement of `lineInteriorFour`, #677; teams of one to three robots use `lineAtMostTwo` (#610) and `lineInteriorThree` (#611)) |

Route of `lineFiniteThree` (#612) with four robots: `n0 = 2 (B + 3 + 3 (Bs + 2)) + 1`, where
`Bs` is the solo bound of `lff_solo`; every stage lemma needs only `x ≤ n - 1 - x`, so every
`n ≥ n0` works.
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

/-- Depth band of the line `[0, n)`: at least `m` nodes from both endpoints. -/
abbrev LffDeep (n : ℕ) (m x : ℤ) : Prop := m ≤ x ∧ x ≤ (n : ℤ) - 1 - m

/-- A segment move stays on the segment. -/
theorem lff_tick_mem {k : ℕ} (nodes : Set ℤ) (rule : LineRule) (pos : Fin k → ℤ) (b : Bool)
    (i : Fin k) (h : pos i ∈ nodes) : lineTick nodes rule pos b i ∈ nodes := by
  unfold lineTick
  extract_lets orient visible counts step
  split
  next hc => exact hc.2.2
  next => exact h

/-- Away from the walls and from the other robots, a segment move of an embedded team
equals its wall-free move. -/
theorem lff_tick_embed {k : ℕ} (n : ℕ) (rule : LineRule) (σ : Fin k → Fin 4)
    (hσ : Function.Injective σ) (Y : Fin 4 → ℤ) (Z : Fin k → ℤ) (hYZ : ∀ c, Y (σ c) = Z c)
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
noncomputable def lffTraj (n : ℕ) (rule : LineRule) (X : Fin 4 → ℤ) (act : ℕ → Finset (Fin 4))
    (bw : ℕ → Fin 4 → Bool) : ℕ → Fin 4 → ℤ
  | 0 => X
  | t + 1 => fun i => if i ∈ act t then
      lineTick (lineSegment n) rule (lffTraj n rule X act bw t) (bw t i) i
      else lffTraj n rule X act bw t i

/-- The segment run of a fair schedule. -/
noncomputable def lffMkRun (n : ℕ) (rule : LineRule) (X : Fin 4 → ℤ)
    (hX : ∀ i, X i ∈ lineSegment n) (act : ℕ → Finset (Fin 4)) (bw : ℕ → Fin 4 → Bool)
    (hne : ∀ t, (act t).Nonempty) (hfair : ∀ i t, ∃ u ≥ t, i ∈ act u) :
    LineRun (lineSegment n) rule X where
  pos := lffTraj n rule X act bw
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
      · exact lff_tick_mem _ _ _ _ _ (ih i)
      · exact ih i
  nonempty := hne
  step _ _ := rfl
  fair := hfair

/-- Concatenation of a prefix of one run with a run from the reached configuration. -/
noncomputable def lffSplice {nodes : Set ℤ} {rule : LineRule} {X : Fin 4 → ℤ}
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

/-- From time `t0` on, the spliced run follows its second run: its configuration at time
`t0 + s` is that of `r2` at time `s`. -/
theorem lff_splice_pos {nodes : Set ℤ} {rule : LineRule} {X : Fin 4 → ℤ}
    (r1 : LineRun nodes rule X) (t0 : ℕ) (r2 : LineRun nodes rule (r1.pos t0)) (s : ℕ) :
    (lffSplice r1 t0 r2).pos (t0 + s) = r2.pos s := by
  show (if t0 + s < t0 then r1.pos (t0 + s) else r2.pos (t0 + s - t0)) = r2.pos s
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)), Nat.add_sub_cancel_left]

/-- A configuration reached by a fair segment run from the start. -/
def LffReach (n : ℕ) (rule : LineRule) (start C : Fin 4 → ℤ) : Prop :=
  ∃ (r : LineRun (lineSegment n) rule start) (t : ℕ), r.pos t = C

/-- The contradiction hypothesis: every fair run visits every node arbitrarily late. -/
def LffAll (n : ℕ) (rule : LineRule) (start : Fin 4 → ℤ) : Prop :=
  ∀ (run : LineRun (lineSegment n) rule start) (v : ℤ), v ∈ lineSegment n →
    ∀ T : ℕ, ∃ t ≥ T, ∃ i, run.pos t i = v

/-- Under the contradiction hypothesis `LffAll`, every segment run `r` that begins in a
configuration `C` reachable from `start` has some robot on each segment node `v` at some time. -/
theorem lff_visit {n : ℕ} {rule : LineRule} {start : Fin 4 → ℤ} (hA : LffAll n rule start)
    {C : Fin 4 → ℤ} (hC : LffReach n rule start C) (r : LineRun (lineSegment n) rule C)
    (v : ℤ) (hv : v ∈ lineSegment n) : ∃ t i, r.pos t i = v := by
  obtain ⟨r1, t0, rfl⟩ := hC
  obtain ⟨t, ht, i, hi⟩ := hA (lffSplice r1 t0 r) v hv t0
  refine ⟨t - t0, i, ?_⟩
  have := lff_splice_pos r1 t0 r (t - t0)
  rw [Nat.add_sub_cancel' ht] at this
  rw [← this]
  exact hi

/-- Reachability extends along runs: if `C` is reachable from `start`, then so is every
configuration `r.pos t` of a segment run `r` that begins in `C`. -/
theorem lff_reach_ext {n : ℕ} {rule : LineRule} {start : Fin 4 → ℤ} {C : Fin 4 → ℤ}
    (hC : LffReach n rule start C) (r : LineRun (lineSegment n) rule C) (t : ℕ) :
    LffReach n rule start (r.pos t) := by
  obtain ⟨r1, t0, rfl⟩ := hC
  exact ⟨lffSplice r1 t0 r, t0 + t, lff_splice_pos r1 t0 r t⟩

/-- In a configuration reachable from `start`, every robot is on a node of the segment. -/
theorem lff_reach_valid {n : ℕ} {rule : LineRule} {start : Fin 4 → ℤ} {C : Fin 4 → ℤ}
    (hC : LffReach n rule start C) : ∀ i, C i ∈ lineSegment n := by
  obtain ⟨r1, t0, rfl⟩ := hC
  exact r1.valid t0

/-- A wall-free run that keeps two nodes from both walls is a segment run. -/
noncomputable def lffOfUniv (n : ℕ) (rule : LineRule) {X : Fin 4 → ℤ}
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
    · exact (lff_tick_embed n rule id Function.injective_id (R.pos t) (R.pos t) (fun _ => rfl)
        _ i (h t i) (fun j hj => absurd rfl (hj j))).symm
    · rfl
  fair := R.fair


/-- A uniform wall-free bound for every team of one to three robots. -/
def LffSolo (Bs : ℕ) : Prop :=
  ∀ (k : ℕ), 0 < k → k ≤ 3 → ∀ (rule : LineRule) (start : Fin k → ℤ) (lo hi : ℤ),
    (∀ i, lo ≤ start i ∧ start i ≤ hi) →
    ∃ run : LineRun Set.univ rule start,
      ∀ t i, lo - (Bs : ℤ) ≤ run.pos t i ∧ run.pos t i ≤ hi + (Bs : ℤ)

/-- Teams of one or two robots (`lineAtMostTwo`) and of three (`lineInteriorThree`) share one
uniform bound. -/
theorem lff_solo : ∃ Bs : ℕ, LffSolo Bs := by
  obtain ⟨B3, h3⟩ := lineInteriorThree
  refine ⟨B3 + 2, fun k hk0 hk3 rule start lo hi hull => ?_⟩
  by_cases hk2 : k ≤ 2
  · obtain ⟨run, hrun⟩ := lineAtMostTwo hk0 hk2 rule start lo hi hull
    refine ⟨run, fun t i => ?_⟩
    have := hrun t i
    push_cast
    constructor <;> linarith [this.1, this.2, (Nat.cast_nonneg B3 : (0 : ℤ) ≤ B3)]
  · obtain rfl : k = 3 := by omega
    obtain ⟨run, hrun⟩ := h3 rule start lo hi hull
    refine ⟨run, fun t i => ?_⟩
    have := hrun t i
    push_cast
    constructor <;> linarith [this.1, this.2]

/-- One stage: a deep team of one to three robots runs its wall-free continuation until
an outside robot first enters the band of depth `m`. -/
theorem lff_stage {n Bs : ℕ} (hBs : LffSolo Bs) {rule : LineRule} {start : Fin 4 → ℤ} (hA : LffAll n rule start)
    {C : Fin 4 → ℤ} (hC : LffReach n rule start C) (S : Finset (Fin 4)) (m : ℤ)
    (hm : 0 ≤ m) (hmn : m + ((Bs : ℤ) + 2) ≤ (n : ℤ) - 1 - (m + ((Bs : ℤ) + 2)))
    (hSne : S.Nonempty) (hSu : S ≠ Finset.univ)
    (hS : ∀ i ∈ S, LffDeep n (m + ((Bs : ℤ) + 2)) (C i)) :
    ∃ C', LffReach n rule start C' ∧ (∀ i ∈ S, LffDeep n (m + 2) (C' i)) ∧
      ∃ j ∉ S, LffDeep n m (C' j) := by
  classical
  obtain ⟨k, σ, hk0, hk2, hσ, hσS, hσsurj⟩ : ∃ (k : ℕ) (σ : Fin k → Fin 4), 0 < k ∧ k ≤ 3 ∧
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
  obtain ⟨solo, hsolo⟩ := hBs k hk0 hk2 rule (fun c => C (σ c)) (m + ((Bs : ℤ) + 2))
    ((n : ℤ) - 1 - (m + ((Bs : ℤ) + 2))) (fun c => hS _ (hσS c))
  have hCv := lff_reach_valid hC
  obtain ⟨comb, hact, hbw⟩ : ∃ comb : LineRun (lineSegment n) rule C,
      (∀ t, comb.active t = Sᶜ ∪ (solo.active t).image σ) ∧
      (∀ t i, comb.backward t i = solo.backward t (Function.invFun σ i)) := by
    refine ⟨lffMkRun n rule C hCv (fun t => Sᶜ ∪ (solo.active t).image σ)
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
  have inv : ∀ t, (∀ s < t, ∀ j ∉ S, ¬ LffDeep n m (comb.pos s j)) →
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
        apply lff_tick_embed n rule σ hσ (comb.pos t) (solo.pos t) IH
        · constructor <;> omega
        · intro j hj
          have hjS : j ∉ S := fun h => by
            obtain ⟨c', hc'⟩ := hσsurj j h
            exact hj c' hc'
          have := hs t (by omega) j hjS
          simp only [LffDeep] at this
          omega
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hc (hmem.mp h))),
          ite_eq_right_of_eq_false _ _ (eq_false hc), IH]
  by_cases hex : ∃ t, ∃ j ∉ S, LffDeep n m (comb.pos t j)
  · refine ⟨comb.pos (Nat.find hex), lff_reach_ext hC comb _, ?_, Nat.find_spec hex⟩
    have hinv' := inv (Nat.find hex) (fun s hs j hj hd => Nat.find_min hex hs ⟨j, hj, hd⟩)
    intro i hi
    obtain ⟨c, rfl⟩ := hσsurj i hi
    rw [hinv']
    have := hsolo (Nat.find hex) c
    simp only [LffDeep]
    constructor <;> omega
  · exfalso
    push Not at hex
    have hinv' : ∀ t c, comb.pos t (σ c) = solo.pos t c :=
      fun t => inv t (fun s _ j hj => hex s j hj)
    have hmseg : m ∈ lineSegment n := by
      simp only [lineSegment, Set.mem_Ico]
      omega
    obtain ⟨t, i, hti⟩ := lff_visit hA hC comb m hmseg
    by_cases hi : i ∈ S
    · obtain ⟨c, rfl⟩ := hσsurj i hi
      rw [hinv'] at hti
      have := hsolo t c
      omega
    · have := hex t i hi
      rw [hti] at this
      exact this ⟨le_refl m, by omega⟩


/-- One stage raises the number of robots in a slightly shallower band. -/
theorem lff_up {n Bs : ℕ} (hBs : LffSolo Bs) {rule : LineRule} {start : Fin 4 → ℤ} (hA : LffAll n rule start)
    {C : Fin 4 → ℤ} (hC : LffReach n rule start C) (x : ℤ) (hx : (Bs : ℤ) + 2 ≤ x)
    (hxn : x ≤ (n : ℤ) - 1 - x)
    (hne : (Finset.univ.filter (fun i => LffDeep n x (C i))).Nonempty) :
    ∃ C', LffReach n rule start C' ∧
      min 4 ((Finset.univ.filter (fun i => LffDeep n x (C i))).card + 1) ≤
        (Finset.univ.filter (fun i => LffDeep n (x - ((Bs : ℤ) + 2)) (C' i))).card := by
  set S := Finset.univ.filter (fun i => LffDeep n x (C i)) with hSdef
  by_cases hSu : S = Finset.univ
  · refine ⟨C, hC, ?_⟩
    have h1 : Finset.univ.filter (fun i => LffDeep n (x - ((Bs : ℤ) + 2)) (C i)) = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      have hi : i ∈ S := hSu ▸ Finset.mem_univ i
      simp only [hSdef, Finset.mem_filter, Finset.mem_univ, true_and, LffDeep] at hi ⊢
      constructor <;> omega
    rw [h1, Finset.card_univ, Fintype.card_fin]
    exact min_le_left _ _
  · obtain ⟨C', hC', hSd, j, hj, hjd⟩ := lff_stage hBs hA hC S (x - ((Bs : ℤ) + 2)) (by omega) (by omega) hne hSu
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
      simp only [LffDeep] at this ⊢
      constructor <;> omega

/-- Four deep robots: the wall-free run of `hB` is a segment run missing node `0`. -/
theorem lff_final {n B : ℕ} {rule : LineRule} {start : Fin 4 → ℤ} (hA : LffAll n rule start)
    (hB : ∀ (rule : LineRule) (start : Fin 4 → ℤ) (lo hi : ℤ),
      (∀ i, lo ≤ start i ∧ start i ≤ hi) →
      ∃ run : LineRun Set.univ rule start,
        ∀ t i, lo - (B : ℤ) ≤ run.pos t i ∧ run.pos t i ≤ hi + (B : ℤ))
    (hn : 0 < n) {C : Fin 4 → ℤ} (hC : LffReach n rule start C)
    (hdeep : ∀ i, LffDeep n (B + 3) (C i)) : False := by
  obtain ⟨R, hR⟩ := hB rule C ((B : ℤ) + 3) ((n : ℤ) - 1 - ((B : ℤ) + 3)) (fun i => hdeep i)
  have hb : ∀ t i, 2 ≤ R.pos t i ∧ R.pos t i ≤ (n : ℤ) - 3 := by
    intro t i
    have := hR t i
    constructor <;> omega
  have h0 : (0 : ℤ) ∈ lineSegment n := by
    simp only [lineSegment, Set.mem_Ico]
    omega
  obtain ⟨t, i, hti⟩ := lff_visit hA hC (lffOfUniv n rule R hb) 0 h0
  have := hb t i
  change R.pos t i = 0 at hti
  omega

/-- A uniform wall-free bound for four robots gives, on every long enough segment, a fair run
that eventually never visits some node. -/
theorem lineFiniteFour_of_interior (B : ℕ)
    (hB : ∀ (rule : LineRule) (start : Fin 4 → ℤ) (lo hi : ℤ),
      (∀ i, lo ≤ start i ∧ start i ≤ hi) →
      ∃ run : LineRun Set.univ rule start,
        ∀ t i, lo - (B : ℤ) ≤ run.pos t i ∧ run.pos t i ≤ hi + (B : ℤ)) :
    ∃ n0 : ℕ, 0 < n0 ∧ ∀ n ≥ n0, ∀ (rule : LineRule) (start : Fin 4 → ℤ),
      (∀ i, start i ∈ lineSegment n) →
      ∃ (run : LineRun (lineSegment n) rule start) (v : ℤ),
        v ∈ lineSegment n ∧ ∃ T : ℕ, ∀ t ≥ T, ∀ i, run.pos t i ≠ v := by
  obtain ⟨Bs, hBs⟩ := lff_solo
  refine ⟨2 * (B + 3 + 3 * (Bs + 2)) + 1, by omega, fun n hn rule start hstart => ?_⟩
  by_contra hcon
  have hA : LffAll n rule start := by
    intro run v hv T
    by_contra h
    push Not at h
    exact hcon ⟨run, v, hv, T, h⟩
  have hnx : 2 * ((B : ℤ) + 3 + 3 * ((Bs : ℤ) + 2)) + 1 ≤ (n : ℤ) := by omega
  let R0 := lffMkRun n rule start hstart (fun _ => Finset.univ) (fun _ _ => false)
    (fun _ => Finset.univ_nonempty) (fun i t => ⟨t, le_refl t, Finset.mem_univ i⟩)
  have hR : LffReach n rule start start := ⟨R0, 0, R0.initial⟩
  have hHseg : ((B : ℤ) + 3 + 3 * ((Bs : ℤ) + 2)) ∈ lineSegment n := by
    simp only [lineSegment, Set.mem_Ico]
    omega
  obtain ⟨t, i, hti⟩ := lff_visit hA hR R0 _ hHseg
  have hne0 : (Finset.univ.filter (fun j => LffDeep n ((B : ℤ) + 3 + 3 * ((Bs : ℤ) + 2)) (R0.pos t j))).Nonempty :=
    ⟨i, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, LffDeep, hti]
      constructor <;> omega⟩
  obtain ⟨C1, h1, hc1⟩ := lff_up hBs hA (lff_reach_ext hR R0 t) ((B : ℤ) + 3 + 3 * ((Bs : ℤ) + 2)) (by omega) (by omega) hne0
  have hc0 := Finset.card_pos.mpr hne0
  have hne1 : (Finset.univ.filter (fun j => LffDeep n (((B : ℤ) + 3 + 3 * ((Bs : ℤ) + 2)) - ((Bs : ℤ) + 2)) (C1 j))).Nonempty := by
    apply Finset.card_pos.mp
    omega
  obtain ⟨C2, h2, hc2⟩ := lff_up hBs hA h1 (((B : ℤ) + 3 + 3 * ((Bs : ℤ) + 2)) - ((Bs : ℤ) + 2)) (by omega) (by omega) hne1
  have hne2 : (Finset.univ.filter (fun j => LffDeep n (((B : ℤ) + 3 + 3 * ((Bs : ℤ) + 2)) - ((Bs : ℤ) + 2) - ((Bs : ℤ) + 2)) (C2 j))).Nonempty := by
    apply Finset.card_pos.mp
    omega
  obtain ⟨C3, h3, hc3⟩ := lff_up hBs hA h2 (((B : ℤ) + 3 + 3 * ((Bs : ℤ) + 2)) - ((Bs : ℤ) + 2) - ((Bs : ℤ) + 2)) (by omega) (by omega) hne2
  have hall : Finset.univ.filter (fun j => LffDeep n (((B : ℤ) + 3 + 3 * ((Bs : ℤ) + 2)) - ((Bs : ℤ) + 2) - ((Bs : ℤ) + 2) - ((Bs : ℤ) + 2)) (C3 j)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    have := Finset.card_le_univ (Finset.univ.filter (fun j => LffDeep n (((B : ℤ) + 3 + 3 * ((Bs : ℤ) + 2)) - ((Bs : ℤ) + 2) - ((Bs : ℤ) + 2) - ((Bs : ℤ) + 2)) (C3 j)))
    rw [Fintype.card_fin] at this ⊢
    omega
  apply lff_final hA hB (by omega) h3
  intro j
  have hj : j ∈ Finset.univ.filter (fun j => LffDeep n (((B : ℤ) + 3 + 3 * ((Bs : ℤ) + 2)) - ((Bs : ℤ) + 2) - ((Bs : ℤ) + 2) - ((Bs : ℤ) + 2)) (C3 j)) := by
    rw [hall]; exact Finset.mem_univ j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, LffDeep] at hj ⊢
  constructor <;> omega

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

module

public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.ThreeLineLocal
public import MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2.ThreeLineInterior

@[expose] public section

/-!
# Four robots on an unbounded line: a bounded fair run (stub of hub task #630)

| Source | Lean name | Status |
| --- | --- | --- |
| Hub task #677 (obstruction for one-row grids, which Bramas2026AsyncGrid §2 p. 3 excludes; not a survey row) | `lineInteriorFour` | PROVED (abstract line model `LineRun`, wall-free, fair SSYNC rounds) |

Proof. In a mirror-symmetric configuration the adversary activates all robots with mirrored frames,
so the mirror and its centre are kept; the run is bounded, or the robots separate into groups that
are confined by `lineAtMostTwo`, `lineSeparatedThree` and the bound 63 for three robots (`l4_sym`,
`l4_term`). For every other configuration a strategy tree asks the rule for its move on one view at
a time and ends in a symmetric, separable or earlier settled configuration, or in a closed play
that starts with a round of all robots. The kernel checks the trees (`l4_cert_ok`, `l4_chk`).
A view is coded in base five (counts at offsets `-2..2`), a round in base three (displacement plus
one of each robot).
-/

namespace MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

/-! ### Symmetries, rounds and recurrent plays -/

/-- The local view is unchanged by a symmetry of the line and a relabelling of the robots. -/
theorem l4_cnt_act {k : ℕ} (X : Fin k → ℤ) (n : Bool) (c : ℤ) (σ : Equiv.Perm (Fin k)) (p : ℤ)
    (b : Bool) :
    tllCnt (fun j => tllO n (X (σ j)) + c) (tllO n p + c) (xor b n) = tllCnt X p b := by
  funext d
  unfold tllCnt
  have key : ∀ q : ℤ, tllO n q + c = tllO n p + c + tllO (xor b n) d ↔ q = p + tllO b d := by
    intro q
    cases b <;> cases n <;> simp only [tllO, Bool.xor_false, Bool.xor_true, Bool.not_false,
      Bool.not_true, ite_true, ite_false, Bool.false_eq_true] <;> constructor <;> intro h <;> linarith
  apply Finset.card_bij (fun j _ => σ j)
  · intro j hj
    simpa [key] using hj
  · intro a _ b _ h
    exact σ.injective h
  · intro j hj
    exact ⟨σ.symm j, by simpa [key] using hj, by simp⟩

/-- A computed move commutes with a symmetry of the line and a relabelling of the robots. -/
theorem l4_tick_act {k : ℕ} (rule : LineRule) (X : Fin k → ℤ) (n : Bool) (c : ℤ)
    (σ : Equiv.Perm (Fin k)) (b : Bool) (i : Fin k) :
    lineTick Set.univ rule (fun j => tllO n (X (σ j)) + c) (xor b n) i =
      tllO n (lineTick Set.univ rule X b (σ i)) + c := by
  rw [tll_tick, tll_tick, l4_cnt_act]
  cases b <;> cases n <;> simp [tllO] <;> ring

theorem l4_tick_perm {k : ℕ} (rule : LineRule) (X : Fin k → ℤ) (σ : Equiv.Perm (Fin k)) (b : Bool)
    (i : Fin k) :
    lineTick Set.univ rule (X ∘ σ) b i = lineTick Set.univ rule X b (σ i) := by
  have h := l4_tick_act rule X false 0 σ b i
  simp only [tllO, Bool.xor_false, Bool.false_eq_true, ite_false, add_zero] at h
  exact h

/-- Translation of a confined run. -/
theorem l4_shift {k : ℕ} (rule : LineRule) (X : Fin k → ℤ) (L U c : ℤ)
    (h : TllReach rule (tllBox L U) X) :
    TllReach rule (tllBox (L + c) (U + c)) (fun i => X i + c) := by
  obtain ⟨r, hr⟩ := h
  refine ⟨{ pos := fun t i => r.pos t i + c
            active := r.active
            backward := r.backward
            initial := by rw [r.initial]
            valid := by simp
            nonempty := r.nonempty
            step := ?_
            fair := r.fair }, ?_⟩
  · intro t i
    have h := l4_tick_act rule (r.pos t) false c 1 (r.backward t i) i
    simp only [tllO, Bool.xor_false, Bool.false_eq_true, ite_false, Equiv.Perm.coe_one, id] at h
    simp only [r.step t i]
    split_ifs
    · exact h.symm
    · rfl
  · intro t i
    have := hr t i
    exact ⟨by linarith [this.1], by linarith [this.2]⟩

/-- Relabelling of a confined run. -/
theorem l4_perm {k : ℕ} (rule : LineRule) (X : Fin k → ℤ) (L U : ℤ) (σ : Equiv.Perm (Fin k))
    (h : TllReach rule (tllBox L U) (X ∘ σ)) : TllReach rule (tllBox L U) X := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨r', hr'⟩ := tll_perm rule X σ r
  exact ⟨r', fun t i => by rw [hr']; exact hr t _⟩

/-- Reflection of a confined run. -/
theorem l4_neg {k : ℕ} (rule : LineRule) (X : Fin k → ℤ) (L U : ℤ)
    (h : TllReach rule (tllBox L U) (fun i => -X i)) : TllReach rule (tllBox (-U) (-L)) X := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨r', hr'⟩ := tll_refl rule X r
  refine ⟨r', fun t i => ?_⟩
  have := hr t i
  rw [hr']
  exact ⟨by linarith [this.2], by linarith [this.1]⟩

/-- One round of some nonempty set of robots. -/
def L4Prt (rule : LineRule) (X Y : Fin 4 → ℤ) : Prop :=
  ∃ (act : Finset (Fin 4)) (b : Fin 4 → Bool), act.Nonempty ∧
    ∀ i, (if i ∈ act then lineTick Set.univ rule X (b i) i else X i) = Y i

/-- One round of all robots. -/
def L4Ful (rule : LineRule) (X Y : Fin 4 → ℤ) : Prop :=
  ∃ b : Fin 4 → Bool, ∀ i, lineTick Set.univ rule X (b i) i = Y i

/-- A play of `m` rounds. -/
def L4Pth (rule : LineRule) : ℕ → (Fin 4 → ℤ) → (Fin 4 → ℤ) → Prop
  | 0, X, Z => X = Z
  | m + 1, X, Z => ∃ Y, L4Prt rule X Y ∧ L4Pth rule m Y Z

/-- A fair run within distance `M` of the origin. -/
def L4Bd (rule : LineRule) (M : ℤ) (X : Fin 4 → ℤ) : Prop := TllReach rule (tllBox (-M) M) X

theorem l4_bd_mono {rule : LineRule} {M N : ℤ} {X : Fin 4 → ℤ} (h : L4Bd rule M X) (hMN : M ≤ N) :
    L4Bd rule N X := tll_box_mono rule _ _ _ _ X h (by linarith) hMN

theorem l4_ful_prt {rule : LineRule} {X Y : Fin 4 → ℤ} (h : L4Ful rule X Y) : L4Prt rule X Y := by
  obtain ⟨b, hb⟩ := h
  exact ⟨Finset.univ, b, Finset.univ_nonempty, fun i => by simpa using hb i⟩

theorem l4_tick_near (rule : LineRule) (X : Fin 4 → ℤ) (b : Bool) (i : Fin 4) :
    X i - 1 ≤ lineTick Set.univ rule X b i ∧ lineTick Set.univ rule X b i ≤ X i + 1 := by
  rw [tll_tick]
  rcases tll_mv_cases (rule tllV (tllCnt X (X i) b)) with h | h | h <;> rw [h] <;> cases b <;>
    simp [tllO] <;> omega

theorem l4_prt_near {rule : LineRule} {X Y : Fin 4 → ℤ} (h : L4Prt rule X Y) (i : Fin 4) :
    X i - 1 ≤ Y i ∧ Y i ≤ X i + 1 := by
  obtain ⟨act, b, _, hY⟩ := h
  rw [← hY i]
  split_ifs
  · exact l4_tick_near rule X (b i) i
  · constructor <;> linarith

theorem l4_prt_perm {rule : LineRule} {X Y : Fin 4 → ℤ} (σ : Equiv.Perm (Fin 4))
    (h : L4Prt rule X Y) : L4Prt rule (X ∘ σ) (Y ∘ σ) := by
  obtain ⟨act, b, ⟨j, hj⟩, hY⟩ := h
  refine ⟨Finset.univ.filter (fun i => σ i ∈ act), b ∘ σ, ⟨σ.symm j, by simp [hj]⟩, fun i => ?_⟩
  rw [l4_tick_perm]
  simpa using hY (σ i)

theorem l4_ful_perm {rule : LineRule} {X Y : Fin 4 → ℤ} (σ : Equiv.Perm (Fin 4))
    (h : L4Ful rule X Y) : L4Ful rule (X ∘ σ) (Y ∘ σ) := by
  obtain ⟨b, hY⟩ := h
  refine ⟨b ∘ σ, fun i => ?_⟩
  rw [l4_tick_perm]
  exact hY (σ i)

theorem l4_pth_perm {rule : LineRule} (σ : Equiv.Perm (Fin 4)) (m : ℕ) :
    ∀ {X Z : Fin 4 → ℤ}, L4Pth rule m X Z → L4Pth rule m (X ∘ σ) (Z ∘ σ) := by
  induction m with
  | zero => intro X Z h; exact congrArg (· ∘ σ) h
  | succ m ih =>
    intro X Z h
    obtain ⟨Y, h1, h2⟩ := h
    exact ⟨Y ∘ σ, l4_prt_perm σ h1, ih h2⟩

theorem l4_prt_bd {rule : LineRule} {X Y : Fin 4 → ℤ} {M : ℤ} (h : L4Prt rule X Y)
    (hX : ∀ i, -M ≤ X i ∧ X i ≤ M) (hY : L4Bd rule M Y) : L4Bd rule M X := by
  obtain ⟨act, b, hne, hs⟩ := h
  exact tll_cons rule _ X Y act hne b hs hX hY

theorem l4_pth_near {rule : LineRule} (m : ℕ) : ∀ {X Z : Fin 4 → ℤ} {K : ℤ}, L4Pth rule m X Z →
    (∀ i, -K ≤ X i ∧ X i ≤ K) → ∀ i, -(K + m) ≤ Z i ∧ Z i ≤ K + m := by
  induction m with
  | zero =>
    intro X Z K h hX i
    have h' : X = Z := h
    subst h'
    simpa using hX i
  | succ m ih =>
    intro X Z K h hX i
    obtain ⟨Y, h1, h2⟩ := h
    have := ih (K := K + 1) h2 (fun j => by
      have a := l4_prt_near h1 j
      have b := hX j
      constructor <;> linarith [a.1, a.2, b.1, b.2]) i
    push_cast
    constructor <;> linarith [this.1, this.2]

theorem l4_pth_bd {rule : LineRule} (m : ℕ) : ∀ {X Z : Fin 4 → ℤ} {K M : ℤ}, L4Pth rule m X Z →
    (∀ i, -K ≤ X i ∧ X i ≤ K) → K + m ≤ M → L4Bd rule M Z → L4Bd rule M X := by
  induction m with
  | zero =>
    intro X Z K M h _ _ hZ
    have h' : X = Z := h
    subst h'
    exact hZ
  | succ m ih =>
    intro X Z K M h hX hM hZ
    obtain ⟨Y, h1, h2⟩ := h
    push_cast at hM
    have hm : (0 : ℤ) ≤ m := Int.natCast_nonneg m
    refine l4_prt_bd h1 (fun i => ?_) (ih (K := K + 1) h2 (fun j => ?_) (by linarith) hZ)
    · have := hX i
      constructor <;> linarith [this.1, this.2]
    · have a := l4_prt_near h1 j
      have b := hX j
      constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- A bounded recurrent class, left by a round of all robots and re-entered by a short play, has a
fair confined run. -/
theorem l4_rec (rule : LineRule) (P : (Fin 4 → ℤ) → Prop) (K : ℤ) (m0 : ℕ)
    (h : ∀ X, P X → (∀ i, -K ≤ X i ∧ X i ≤ K) ∧
      ∃ Y m Z, m ≤ m0 ∧ L4Ful rule X Y ∧ L4Pth rule m Y Z ∧ P Z)
    (X : Fin 4 → ℤ) (hX : P X) : L4Bd rule (K + 1 + m0) X := by
  let Inv : (Fin 4 → ℤ) × ℕ → Prop := fun s =>
    (∃ Z, L4Pth rule s.2 s.1 Z ∧ P Z) ∧
      ∀ i, -(K + 1 + m0) + s.2 ≤ s.1 i ∧ s.1 i + s.2 ≤ K + 1 + m0
  have hm0 : (0 : ℤ) ≤ m0 := Int.natCast_nonneg m0
  have h0 : Inv (X, 0) := by
    refine ⟨⟨X, rfl, hX⟩, fun i => ?_⟩
    have := (h X hX).1 i
    simp only [Nat.cast_zero]
    constructor <;> linarith [this.1, this.2]
  have next : ∀ s : {s // Inv s}, ∃ (s' : {s // Inv s}) (act : Finset (Fin 4)) (b : Fin 4 → Bool),
      act.Nonempty ∧
      (∀ i, s'.1.1 i = if i ∈ act then lineTick Set.univ rule s.1.1 (b i) i else s.1.1 i) ∧
      (s.1.2 = 0 → act = Finset.univ) ∧ (s.1.2 ≠ 0 → s'.1.2 + 1 = s.1.2) := by
    rintro ⟨⟨A, n⟩, ⟨Z, hZ, hP⟩, hb⟩
    cases n with
    | zero =>
      have hAZ : A = Z := hZ
      subst hAZ
      obtain ⟨hK, Y, m, Z, hm, hF, hp, hPZ⟩ := h A hP
      have hnear := l4_prt_near (l4_ful_prt hF)
      obtain ⟨b, hY⟩ := hF
      have hm' : (m : ℤ) ≤ m0 := by exact_mod_cast hm
      refine ⟨⟨(Y, m), ⟨Z, hp, hPZ⟩, fun i => ?_⟩, Finset.univ, b, Finset.univ_nonempty,
        fun i => by simpa using (hY i).symm, fun _ => rfl, fun hc => absurd rfl hc⟩
      have a := hK i
      have c := hnear i
      show -(K + 1 + m0) + (m : ℤ) ≤ Y i ∧ Y i + (m : ℤ) ≤ K + 1 + m0
      constructor <;> linarith [a.1, a.2, c.1, c.2]
    | succ n =>
      obtain ⟨Y, h1, h2⟩ := hZ
      have hnear := l4_prt_near h1
      obtain ⟨act, b, hne, hY⟩ := h1
      refine ⟨⟨(Y, n), ⟨Z, h2, hP⟩, fun i => ?_⟩, act, b, hne, fun i => (hY i).symm,
        fun hc => absurd hc (Nat.succ_ne_zero n), fun _ => rfl⟩
      have a := hb i
      have c := hnear i
      simp only [Nat.cast_add, Nat.cast_one] at a
      show -(K + 1 + m0) + (n : ℤ) ≤ Y i ∧ Y i + (n : ℤ) ≤ K + 1 + m0
      constructor <;> linarith [a.1, a.2, c.1, c.2]
  choose nx act b hne hst hall hdec using next
  let tr : ℕ → {s // Inv s} := fun t => Nat.rec ⟨(X, 0), h0⟩ (fun _ s => nx s) t
  have hz : ∀ n t, (tr t).1.2 = n → ∃ u ≥ t, (tr u).1.2 = 0 := by
    intro n
    induction n with
    | zero => intro t ht; exact ⟨t, le_rfl, ht⟩
    | succ n ih =>
      intro t ht
      have h1 := hdec (tr t) (by omega)
      have h2 : (tr (t + 1)).1.2 = n := by
        show (nx (tr t)).1.2 = n
        omega
      obtain ⟨u, hu, hu0⟩ := ih (t + 1) h2
      exact ⟨u, by omega, hu0⟩
  refine ⟨{ pos := fun t => (tr t).1.1
            active := fun t => act (tr t)
            backward := fun t => b (tr t)
            initial := rfl
            valid := by simp
            nonempty := fun t => hne _
            step := fun t i => hst (tr t) i
            fair := fun i t => ?_ }, fun t i => ?_⟩
  · obtain ⟨u, hu, hu0⟩ := hz _ t rfl
    exact ⟨u, hu, by rw [hall _ hu0]; exact Finset.mem_univ i⟩
  · have := (tr t).2.2 i
    have hn : (0 : ℤ) ≤ (tr t).1.2 := Int.natCast_nonneg _
    constructor <;> linarith [this.1, this.2]

/-- A play from `X` back to a relabelling of `X`, started by a round of all robots. -/
theorem l4_loop {rule : LineRule} {X Y : Fin 4 → ℤ} {m : ℕ} {K : ℤ} (σ : Equiv.Perm (Fin 4))
    (hX : ∀ i, -K ≤ X i ∧ X i ≤ K) (hF : L4Ful rule X Y) (hp : L4Pth rule m Y (X ∘ σ)) :
    L4Bd rule (K + 1 + m) X := by
  refine l4_rec rule (fun Z => ∃ τ : Equiv.Perm (Fin 4), Z = X ∘ τ) K m ?_ X ⟨1, rfl⟩
  rintro _ ⟨τ, rfl⟩
  exact ⟨fun i => hX (τ i), Y ∘ τ, m, X ∘ σ ∘ τ, le_rfl, l4_ful_perm τ hF, l4_pth_perm τ m hp,
    σ * τ, rfl⟩

/-! ### Separated groups -/

theorem l4_cnt_left {m n : ℕ} (X : Fin m → ℤ) (Y : Fin n → ℤ) (h : ∀ i j, X i + 3 ≤ Y j)
    (i : Fin m) (b : Bool) : tllCnt (Fin.append X Y) (X i) b = tllCnt X (X i) b := by
  funext d
  unfold tllCnt
  rw [← Finset.card_map (Fin.castAddEmb n : Fin m ↪ Fin (m + n))]
  congr 1
  ext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp
  · have := h i j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.append_right, Finset.mem_map,
      Fin.castAddEmb_apply]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exfalso
      cases b <;> simp [tllO] at h3 <;> omega
    · rintro ⟨a, _, ha⟩
      exfalso
      have := congrArg Fin.val ha
      simp at this
      omega

theorem l4_cnt_right {m n : ℕ} (X : Fin m → ℤ) (Y : Fin n → ℤ) (h : ∀ i j, X i + 3 ≤ Y j)
    (i : Fin n) (b : Bool) : tllCnt (Fin.append X Y) (Y i) b = tllCnt Y (Y i) b := by
  funext d
  unfold tllCnt
  rw [← Finset.card_map (Fin.natAddEmb m : Fin n ↪ Fin (m + n))]
  congr 1
  ext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · have := h j i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.append_left, Finset.mem_map,
      Fin.natAddEmb_apply]
    constructor
    · rintro ⟨h1, h2, h3⟩
      exfalso
      cases b <;> simp [tllO] at h3 <;> omega
    · rintro ⟨a, _, ha⟩
      exfalso
      have := congrArg Fin.val ha
      simp at this
      omega
  · simp

/-- Two groups whose confined runs never see each other run side by side. -/
theorem l4_append {m n : ℕ} (rule : LineRule) (X : Fin m → ℤ) (Y : Fin n → ℤ) (L U L' U' : ℤ)
    (hsep : U + 3 ≤ L') (hL : L ≤ L') (hU : U ≤ U') (hX : TllReach rule (tllBox L U) X)
    (hY : TllReach rule (tllBox L' U') Y) : TllReach rule (tllBox L U') (Fin.append X Y) := by
  obtain ⟨r, hr⟩ := hX
  obtain ⟨s, hs⟩ := hY
  have hfar : ∀ t i j, r.pos t i + 3 ≤ s.pos t j := fun t i j => by
    have a := (hr t i).2
    have b := (hs t j).1
    linarith
  refine ⟨{ pos := fun t => Fin.append (r.pos t) (s.pos t)
            active := fun t => (r.active t).map (Fin.castAddEmb n) ∪
              (s.active t).map (Fin.natAddEmb m)
            backward := fun t => Fin.append (r.backward t) (s.backward t)
            initial := by rw [r.initial, s.initial]
            valid := by simp
            nonempty := fun t => ((r.nonempty t).map).mono Finset.subset_union_left
            step := fun t i => ?_
            fair := fun i t => ?_ }, fun t i => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · have hm : (Fin.castAdd n i ∈ (r.active t).map (Fin.castAddEmb n) ∪
          (s.active t).map (Fin.natAddEmb m)) ↔ i ∈ r.active t := by
        simp only [Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
        constructor
        · rintro (⟨a, ha, e⟩ | ⟨a, _, e⟩)
          · rwa [← Fin.castAdd_injective m n e]
          · have := congrArg Fin.val e
            simp at this
            omega
        · intro hi; exact Or.inl ⟨i, hi, rfl⟩
      simp only [hm, Fin.append_left, tll_tick, l4_cnt_left _ _ (hfar t)]
      rw [r.step t i, tll_tick]
    · have hm : (Fin.natAdd m i ∈ (r.active t).map (Fin.castAddEmb n) ∪
          (s.active t).map (Fin.natAddEmb m)) ↔ i ∈ s.active t := by
        simp only [Finset.mem_union, Finset.mem_map, Fin.castAddEmb_apply, Fin.natAddEmb_apply]
        constructor
        · rintro (⟨a, _, e⟩ | ⟨a, ha, e⟩)
          · have := congrArg Fin.val e
            simp at this
            omega
          · rwa [← Fin.natAdd_injective n m e]
        · intro hi; exact Or.inr ⟨i, hi, rfl⟩
      simp only [hm, Fin.append_right, tll_tick, l4_cnt_right _ _ (hfar t)]
      rw [s.step t i, tll_tick]
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · obtain ⟨u, hu, h⟩ := r.fair i t
      exact ⟨u, hu, Finset.mem_union_left _ (Finset.mem_map_of_mem (Fin.castAddEmb n) h)⟩
    · obtain ⟨u, hu, h⟩ := s.fair i t
      exact ⟨u, hu, Finset.mem_union_right _ (Finset.mem_map_of_mem (Fin.natAddEmb m) h)⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · have := hr t i
      simp only [Fin.append_left]
      exact ⟨this.1, this.2.trans hU⟩
    · have := hs t i
      simp only [Fin.append_right]
      exact ⟨hL.trans this.1, this.2⟩

theorem l4_one (rule : LineRule) (x : ℤ) : TllReach rule (tllBox (x - 2) (x + 2)) ![x] :=
  lineAtMostTwo (by norm_num) (by norm_num) rule ![x] x x (by simp)

theorem l4_two (rule : LineRule) (x y : ℤ) (h : x ≤ y) :
    TllReach rule (tllBox (x - 2) (y + 2)) ![x, y] :=
  lineAtMostTwo (by norm_num) (by norm_num) rule ![x, y] x y (tll_all2 ⟨le_rfl, h⟩ ⟨h, le_rfl⟩)

theorem l4_three_sep (rule : LineRule) (x y z : ℤ) (h1 : x ≤ y) (h2 : y ≤ z)
    (h : x + 3 ≤ y ∨ y + 3 ≤ z) : TllReach rule (tllBox (x - 2) (z + 2)) ![x, y, z] := by
  have hull : ∀ i, x ≤ ![x, y, z] i ∧ ![x, y, z] i ≤ z :=
    tll_all3 ⟨le_rfl, h1.trans h2⟩ ⟨h1, h2⟩ ⟨h1.trans h2, le_rfl⟩
  rcases h with h | h
  · exact lineSeparatedThree rule ![x, y, z] x z x hull
      (tll_all3 (Or.inl le_rfl) (Or.inr h) (Or.inr (h.trans h2))) ⟨0, le_rfl⟩ ⟨1, h⟩
  · exact lineSeparatedThree rule ![x, y, z] x z y hull
      (tll_all3 (Or.inl h1) (Or.inl le_rfl) (Or.inr h)) ⟨0, h1⟩ ⟨2, h⟩

theorem l4_three (rule : LineRule) (x y z : ℤ) (h1 : x ≤ y) (h2 : y ≤ z) :
    TllReach rule (tllBox (x - 63) (z + 63)) ![x, y, z] := by
  have hull : ∀ i, x ≤ ![x, y, z] i ∧ ![x, y, z] i ≤ z :=
    tll_all3 ⟨le_rfl, h1.trans h2⟩ ⟨h1, h2⟩ ⟨h1.trans h2, le_rfl⟩
  have hg : TliGood rule 63 ![x, y, z] := by
    rcases tli_classify ![x, y, z] with hs | ⟨g, a, b, ha, hab, hb, he⟩
    · exact tli_good_mono (by norm_num) (tli_good_sep hs)
    · rw [he]; exact tli_good_act g (tli_canon_good rule a b ha hab hb)
  exact hg x z hull

/-- Gaps for which the groups can be confined separately. -/
def L4Term (a b c : ℤ) : Prop :=
  7 ≤ b ∨ (7 ≤ a ∧ (3 ≤ b ∨ 3 ≤ c ∨ 68 ≤ a)) ∨ (7 ≤ c ∧ (3 ≤ a ∨ 3 ≤ b ∨ 68 ≤ c))

theorem l4_app22 (w x y z : ℤ) : Fin.append ![w, x] ![y, z] = ![w, x, y, z] := by
  funext i; fin_cases i <;> rfl

theorem l4_app13 (w x y z : ℤ) : Fin.append ![w] ![x, y, z] = ![w, x, y, z] := by
  funext i; fin_cases i <;> rfl

theorem l4_app31 (w x y z : ℤ) : Fin.append ![w, x, y] ![z] = ![w, x, y, z] := by
  funext i; fin_cases i <;> rfl

theorem l4_term (rule : LineRule) (w x y z : ℤ) (h1 : w ≤ x) (h2 : x ≤ y) (h3 : y ≤ z)
    (h : L4Term (x - w) (y - x) (z - y)) :
    TllReach rule (tllBox (w - 63) (z + 63)) ![w, x, y, z] := by
  have fin : ∀ L U : ℤ, w - 63 ≤ L → U ≤ z + 63 → TllReach rule (tllBox L U) ![w, x, y, z] →
      TllReach rule (tllBox (w - 63) (z + 63)) ![w, x, y, z] :=
    fun L U hL hU hr => tll_box_mono rule _ _ _ _ _ hr hL hU
  rcases h with h | ⟨h, h'⟩ | ⟨h, h'⟩
  · have := l4_append rule _ _ _ _ _ _ (by linarith) (by linarith) (by linarith)
      (l4_two rule w x h1) (l4_two rule y z h3)
    rw [l4_app22] at this
    exact fin _ _ (by linarith) (by linarith) this
  · by_cases hs : x + 3 ≤ y ∨ y + 3 ≤ z
    · have := l4_append rule _ _ _ _ _ _ (by linarith) (by linarith) (by linarith)
        (l4_one rule w) (l4_three_sep rule x y z h2 h3 hs)
      rw [l4_app13] at this
      exact fin _ _ (by linarith) (by linarith) this
    · have := l4_append rule _ _ _ _ _ _ (by omega) (by omega) (by omega)
        (l4_one rule w) (l4_three rule x y z h2 h3)
      rw [l4_app13] at this
      exact fin _ _ (by linarith) (by linarith) this
  · by_cases hs : w + 3 ≤ x ∨ x + 3 ≤ y
    · have := l4_append rule _ _ _ _ _ _ (by linarith) (by linarith) (by linarith)
        (l4_three_sep rule w x y h1 h2 hs) (l4_one rule z)
      rw [l4_app31] at this
      exact fin _ _ (by linarith) (by linarith) this
    · have := l4_append rule _ _ _ _ _ _ (by omega) (by omega) (by omega)
        (l4_three rule w x y h1 h2) (l4_one rule z)
      rw [l4_app31] at this
      exact fin _ _ (by linarith) (by linarith) this

/-! ### Mirror-symmetric configurations: the adversary keeps the mirror, so the centre is fixed -/

theorem l4_eta (X : Fin 4 → ℤ) : X = ![X 0, X 1, X 2, X 3] := by
  funext i; fin_cases i <;> rfl

theorem l4_symterm (rule : LineRule) (X : Fin 4 → ℤ) (K : ℤ) (hs : X 0 + X 3 = X 1 + X 2)
    (hK : ∀ i, -K ≤ X i ∧ X i ≤ K) (hd : 20 < |X 0 - X 3| ∨ 20 < |X 1 - X 2|) :
    L4Bd rule (K + 63) X := by
  have main : ∀ X : Fin 4 → ℤ, X 0 + X 3 = X 1 + X 2 → (∀ i, -K ≤ X i ∧ X i ≤ K) →
      (20 < |X 0 - X 3| ∨ 20 < |X 1 - X 2|) → X 0 ≤ X 3 → X 1 ≤ X 2 → X 0 ≤ X 1 →
      L4Bd rule (K + 63) X := by
    intro X hs hK hd h1 h2 h3
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at hd
    have := l4_term rule (X 0) (X 1) (X 2) (X 3) h3 h2 (by linarith)
      (by unfold L4Term; omega)
    rw [← l4_eta X] at this
    exact tll_box_mono rule _ _ _ _ X this (by linarith [(hK 0).1]) (by linarith [(hK 3).2])
  have m2 : ∀ X : Fin 4 → ℤ, X 0 + X 3 = X 1 + X 2 → (∀ i, -K ≤ X i ∧ X i ≤ K) →
      (20 < |X 0 - X 3| ∨ 20 < |X 1 - X 2|) → X 0 ≤ X 3 → X 1 ≤ X 2 → L4Bd rule (K + 63) X := by
    intro X hs hK hd h1 h2
    rcases le_total (X 0) (X 1) with h | h
    · exact main X hs hK hd h1 h2 h
    · refine l4_perm rule X _ _ (Equiv.swap 0 1 * Equiv.swap 2 3) (main _ ?_ (fun i => hK _) ?_ ?_ ?_ ?_)
      · show X 1 + X 2 = X 0 + X 3
        exact hs.symm
      · exact hd.symm
      · exact h2
      · exact h1
      · exact h
  have m3 : ∀ X : Fin 4 → ℤ, X 0 + X 3 = X 1 + X 2 → (∀ i, -K ≤ X i ∧ X i ≤ K) →
      (20 < |X 0 - X 3| ∨ 20 < |X 1 - X 2|) → X 0 ≤ X 3 → L4Bd rule (K + 63) X := by
    intro X hs hK hd h1
    rcases le_total (X 1) (X 2) with h | h
    · exact m2 X hs hK hd h1 h
    · refine l4_perm rule X _ _ (Equiv.swap 1 2) (m2 _ ?_ (fun i => hK _) ?_ ?_ ?_)
      · show X 0 + X 3 = X 2 + X 1
        linarith
      · show 20 < |X 0 - X 3| ∨ 20 < |X 2 - X 1|
        rwa [abs_sub_comm (X 2)]
      · exact h1
      · exact h
  rcases le_total (X 0) (X 3) with h | h
  · exact m3 X hs hK hd h
  · refine l4_perm rule X _ _ (Equiv.swap 0 3) (m3 _ ?_ (fun i => hK _) ?_ ?_)
    · show X 3 + X 0 = X 1 + X 2
      linarith
    · show 20 < |X 3 - X 0| ∨ 20 < |X 1 - X 2|
      rwa [abs_sub_comm (X 3)]
    · exact h

/-- In a mirror-symmetric configuration all robots can move so that the mirror is kept. -/
theorem l4_symstep (rule : LineRule) (X : Fin 4 → ℤ) (s : ℤ) (h0 : X 0 + X 3 = s)
    (h1 : X 1 + X 2 = s) : ∃ Y, L4Ful rule X Y ∧ Y 0 + Y 3 = s ∧ Y 1 + Y 2 = s := by
  have hX : (fun j => tllO true (X ((Equiv.swap 0 3 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) j)) + s)
      = X := by
    funext j
    fin_cases j
    · show -(X 3) + s = X 0
      linarith
    · show -(X 2) + s = X 1
      linarith
    · show -(X 1) + s = X 2
      linarith
    · show -(X 0) + s = X 3
      linarith
  have key := l4_tick_act rule X true s (Equiv.swap 0 3 * Equiv.swap 1 2) false
  rw [hX] at key
  have k3 : lineTick Set.univ rule X true 3 = -(lineTick Set.univ rule X false 0) + s := key 3
  have k2 : lineTick Set.univ rule X true 2 = -(lineTick Set.univ rule X false 1) + s := key 2
  refine ⟨fun i => lineTick Set.univ rule X (![false, false, true, true] i) i, ⟨_, fun i => rfl⟩,
    ?_, ?_⟩
  · show lineTick Set.univ rule X false 0 + lineTick Set.univ rule X true 3 = s
    linarith
  · show lineTick Set.univ rule X false 1 + lineTick Set.univ rule X true 2 = s
    linarith

/-- A mirror-symmetric configuration has a confined fair run. -/
theorem l4_sym (rule : LineRule) (X : Fin 4 → ℤ) (K : ℤ) (hs : X 0 + X 3 = X 1 + X 2)
    (hK : ∀ i, -K ≤ X i ∧ X i ≤ K) : L4Bd rule (K + 100) X := by
  by_contra hno
  have hsK : -(2 * K) ≤ X 0 + X 3 ∧ X 0 + X 3 ≤ 2 * K := by
    constructor <;> linarith [(hK 0).1, (hK 0).2, (hK 3).1, (hK 3).2]
  have hbig : ∀ Z : Fin 4 → ℤ, Z 0 + Z 3 = X 0 + X 3 → Z 1 + Z 2 = X 0 + X 3 →
      |Z 0 - Z 3| ≤ 24 → |Z 1 - Z 2| ≤ 24 → ∀ i, -(K + 12) ≤ Z i ∧ Z i ≤ K + 12 := by
    intro Z h1 h2 h3 h4 i
    rw [abs_le] at h3 h4
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> constructor <;> omega
  have hsmall : ∀ Z : Fin 4 → ℤ, Z 0 + Z 3 = X 0 + X 3 → Z 1 + Z 2 = X 0 + X 3 →
      (∀ i, -(K + 12) ≤ Z i ∧ Z i ≤ K + 12) → ¬ L4Bd rule (K + 100) Z →
      |Z 0 - Z 3| ≤ 20 ∧ |Z 1 - Z 2| ≤ 20 := by
    intro Z h1 h2 h3 h4
    by_contra hc
    refine h4 (l4_bd_mono (l4_symterm rule Z (K + 12) (by linarith) h3 ?_) (by linarith))
    by_cases h5 : 20 < |Z 0 - Z 3|
    · exact Or.inl h5
    · exact Or.inr (by by_contra h6; exact hc ⟨not_lt.mp h5, not_lt.mp h6⟩)
  refine hno (l4_bd_mono (l4_rec rule (fun Z => Z 0 + Z 3 = X 0 + X 3 ∧ Z 1 + Z 2 = X 0 + X 3 ∧
    (∀ i, -(K + 12) ≤ Z i ∧ Z i ≤ K + 12) ∧ ¬ L4Bd rule (K + 100) Z) (K + 12) 0 ?_ X
    ⟨rfl, hs.symm, fun i => ?_, hno⟩) (by norm_num))
  · rintro Z ⟨h1, h2, h3, h4⟩
    refine ⟨h3, ?_⟩
    obtain ⟨h5, h6⟩ := hsmall Z h1 h2 h3 h4
    obtain ⟨Y, hF, e1, e2⟩ := l4_symstep rule Z _ h1 h2
    have near := l4_prt_near (l4_ful_prt hF)
    rw [abs_le] at h5 h6
    refine ⟨Y, 0, Y, le_rfl, hF, rfl, e1, e2, hbig Y e1 e2 ?_ ?_, fun hY => h4 ?_⟩
    · rw [abs_le]
      constructor <;> linarith [(near 0).1, (near 0).2, (near 3).1, (near 3).2]
    · rw [abs_le]
      constructor <;> linarith [(near 1).1, (near 1).2, (near 2).1, (near 2).2]
    · exact l4_prt_bd (l4_ful_prt hF)
        (fun i => ⟨by linarith [(h3 i).1], by linarith [(h3 i).2]⟩) hY
  · constructor <;> linarith [(hK i).1, (hK i).2]

/-! ### The finite rule table: views as base-five codes -/

/-- Weight of a robot at offset `d` in the code of a view. -/
def l4W (d : ℤ) : ℕ :=
  if d = -2 then 1 else if d = -1 then 5 else if d = 0 then 25 else if d = 1 then 125
  else if d = 2 then 625 else 0

/-- The view with code `q`. -/
def l4Cnt (q : ℕ) : ℤ → ℕ := fun d =>
  if d = -2 then q % 5 else if d = -1 then q / 5 % 5 else if d = 0 then q / 25 % 5
  else if d = 1 then q / 125 % 5 else if d = 2 then q / 625 % 5 else 0

/-- Indicator of an offset. -/
def l4I (e d : ℤ) : ℕ := if e = d then 1 else 0

theorem l4_I_le (e d : ℤ) : l4I e d ≤ 1 := by
  unfold l4I
  split_ifs <;> norm_num

theorem l4_W_split (d : ℤ) :
    l4W d = l4I d (-2) + 5 * l4I d (-1) + 25 * l4I d 0 + 125 * l4I d 1 + 625 * l4I d 2 := by
  by_cases h : d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2
  · rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
  · simp only [not_or] at h
    simp [l4W, l4I, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]

theorem l4_I_sum (a b c e d : ℤ) : l4I a d + l4I b d + l4I c d + l4I e d ≤ 4 := by
  linarith [l4_I_le a d, l4_I_le b d, l4_I_le c d, l4_I_le e d]

theorem l4_digits {A B C E F q : ℕ} (hq : q = A + 5 * B + 25 * C + 125 * E + 625 * F) (hA : A ≤ 4)
    (hB : B ≤ 4) (hC : C ≤ 4) (hE : E ≤ 4) (hF : F ≤ 4) :
    q % 5 = A ∧ q / 5 % 5 = B ∧ q / 25 % 5 = C ∧ q / 125 % 5 = E ∧ q / 625 % 5 = F := by
  have st : ∀ a r : ℕ, a ≤ 4 → (a + 5 * r) % 5 = a ∧ (a + 5 * r) / 5 = r := by
    intro a r h
    constructor <;> omega
  have e : q = A + 5 * (B + 5 * (C + 5 * (E + 5 * F))) := by rw [hq]; ring
  have h1 : q / 5 = B + 5 * (C + 5 * (E + 5 * F)) := by rw [e]; exact (st _ _ hA).2
  have h2 : q / 25 = C + 5 * (E + 5 * F) := by
    rw [show 25 = 5 * 5 from rfl, ← Nat.div_div_eq_div_mul, h1]; exact (st _ _ hB).2
  have h3 : q / 125 = E + 5 * F := by
    rw [show 125 = 25 * 5 from rfl, ← Nat.div_div_eq_div_mul, h2]; exact (st _ _ hC).2
  have h4 : q / 625 = F := by
    rw [show 625 = 125 * 5 from rfl, ← Nat.div_div_eq_div_mul, h3]; exact (st _ _ hE).2
  rw [h1, h2, h3, h4]
  refine ⟨by rw [e]; exact (st _ _ hA).1, (st _ _ hB).1, (st _ _ hC).1, (st _ _ hE).1, ?_⟩
  exact Nat.mod_eq_of_lt (by linarith)

theorem l4_cnt_code (X : Fin 4 → ℤ) (p : ℤ) (b : Bool) :
    tllCnt X p b = l4Cnt (l4W (tllO b (X 0 - p)) + l4W (tllO b (X 1 - p)) +
      l4W (tllO b (X 2 - p)) + l4W (tllO b (X 3 - p))) := by
  funext d
  have key : ∀ j, X j = p + tllO b d ↔ tllO b (X j - p) = d := by
    intro j
    cases b <;> simp only [tllO, ite_true, ite_false, Bool.false_eq_true] <;> constructor <;>
      intro h <;> linarith
  unfold tllCnt
  simp only [key, Finset.card_filter, Fin.sum_univ_four]
  generalize tllO b (X 0 - p) = d0
  generalize tllO b (X 1 - p) = d1
  generalize tllO b (X 2 - p) = d2
  generalize tllO b (X 3 - p) = d3
  by_cases hd : -2 ≤ d ∧ d ≤ 2
  · obtain ⟨qa, qb, qc, qe, qf⟩ := l4_digits (q := l4W d0 + l4W d1 + l4W d2 + l4W d3)
      (by rw [l4_W_split d0, l4_W_split d1, l4_W_split d2, l4_W_split d3]; ring)
      (l4_I_sum d0 d1 d2 d3 (-2)) (l4_I_sum d0 d1 d2 d3 (-1)) (l4_I_sum d0 d1 d2 d3 0)
      (l4_I_sum d0 d1 d2 d3 1) (l4_I_sum d0 d1 d2 d3 2)
    obtain ⟨l, u⟩ := hd
    have hd' : d = -2 ∨ d = -1 ∨ d = 0 ∨ d = 1 ∨ d = 2 := by omega
    rcases hd' with rfl | rfl | rfl | rfl | rfl
    · refine Eq.trans ?_ (show _ = (l4W d0 + l4W d1 + l4W d2 + l4W d3) % 5 from qa.symm)
      simp [l4I]
    · refine Eq.trans ?_ (show _ = (l4W d0 + l4W d1 + l4W d2 + l4W d3) / 5 % 5 from qb.symm)
      simp [l4I]
    · refine Eq.trans ?_ (show _ = (l4W d0 + l4W d1 + l4W d2 + l4W d3) / 25 % 5 from qc.symm)
      simp [l4I]
    · refine Eq.trans ?_ (show _ = (l4W d0 + l4W d1 + l4W d2 + l4W d3) / 125 % 5 from qe.symm)
      simp [l4I]
    · refine Eq.trans ?_ (show _ = (l4W d0 + l4W d1 + l4W d2 + l4W d3) / 625 % 5 from qf.symm)
      simp [l4I]
  · have h : ∀ e : ℤ, ¬ (-2 ≤ d ∧ d ≤ 2 ∧ e = d) := fun e h => hd ⟨h.1, h.2.1⟩
    simp only [h, ite_false]
    have n1 : d ≠ -2 := fun h => hd (by rw [h]; norm_num)
    have n2 : d ≠ -1 := fun h => hd (by rw [h]; norm_num)
    have n3 : d ≠ 0 := fun h => hd (by rw [h]; norm_num)
    have n4 : d ≠ 1 := fun h => hd (by rw [h]; norm_num)
    have n5 : d ≠ 2 := fun h => hd (by rw [h]; norm_num)
    simp [l4Cnt, n1, n2, n3, n4, n5]

/-- The move of the rule on the view with code `q`. -/
noncomputable def l4Val (rule : LineRule) (q : ℕ) : ℤ := tllMv (rule tllV (l4Cnt q))

/-- Meaning of a table entry: `0` stay, `1` forward, `2` backward, `3` some move. -/
def L4Sem (rule : LineRule) (q : ℕ) : ℕ → Prop
  | 0 => l4Val rule q = 0
  | 1 => l4Val rule q = 1
  | 2 => l4Val rule q = -1
  | 3 => l4Val rule q = 1 ∨ l4Val rule q = -1
  | _ => True

/-- The rule agrees with a partial table. -/
def L4Holds (rule : LineRule) : List (ℕ × ℕ) → Prop
  | [] => True
  | e :: k => L4Sem rule e.1 e.2 ∧ L4Holds rule k

/-- Entry of a partial table (`4` if there is none). -/
def l4Look : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 4
  | e :: k, q => bif Nat.beq e.1 q then e.2 else l4Look k q

theorem l4_look {rule : LineRule} (q : ℕ) :
    ∀ k, L4Holds rule k → L4Sem rule q (l4Look k q) := by
  intro k
  induction k with
  | nil => intro _; trivial
  | cons e k ih =>
    intro h
    unfold l4Look
    cases hb : Nat.beq e.1 q with
    | true =>
      have := Nat.eq_of_beq_eq_true hb
      subst this
      exact h.1
    | false => exact ih h.2

/-! ### Configurations and the checker -/

/-- Four positions. -/
structure L4Q where
  w : ℤ
  x : ℤ
  y : ℤ
  z : ℤ

/-- The configuration as a function of the robot. -/
def L4Q.f (c : L4Q) : Fin 4 → ℤ := ![c.w, c.x, c.y, c.z]

/-- Admissible displacement for a table entry read in the canonical frame. -/
def l4Dir : ℕ → ℤ → Bool
  | 0, d => decide (d = 0)
  | 1, d => decide (d = 1)
  | 2, d => decide (d = -1)
  | _, _ => false

/-- Admissible displacement for a table entry of a symmetric view. -/
def l4Any : ℕ → ℤ → Bool
  | 0, d => decide (d = 0)
  | 1, d => decide (d = 1) || decide (d = -1)
  | 2, d => decide (d = 1) || decide (d = -1)
  | 3, d => decide (d = 1) || decide (d = -1)
  | _, _ => false

/-- Admissible displacement, from the codes of the view in both frames. -/
def l4OkC (k : List (ℕ × ℕ)) (q q' : ℕ) (d : ℤ) : Bool :=
  bif Nat.beq q q' then l4Any (l4Look k q) d
  else bif Nat.ble q q' then l4Dir (l4Look k q) d
  else l4Dir (l4Look k q') (-d)

/-- The table allows a robot at `p` the displacement `d`. -/
def l4Ok (k : List (ℕ × ℕ)) (c : L4Q) (p d : ℤ) : Bool :=
  l4OkC k (l4W (c.w - p) + l4W (c.x - p) + l4W (c.y - p) + l4W (c.z - p))
    (l4W (p - c.w) + l4W (p - c.x) + l4W (p - c.y) + l4W (p - c.z)) d

theorem l4_okC {rule : LineRule} {k : List (ℕ × ℕ)} (hk : L4Holds rule k) {q q' : ℕ} {d : ℤ}
    (h : l4OkC k q q' d = true) : l4Val rule q = d ∨ -l4Val rule q' = d := by
  unfold l4OkC at h
  have hq := l4_look (rule := rule) q k hk
  have hq' := l4_look (rule := rule) q' k hk
  revert hq hq' h
  generalize l4Look k q = s
  generalize l4Look k q' = s'
  cases hb : Nat.beq q q' with
  | true =>
    have := Nat.eq_of_beq_eq_true hb
    subst this
    intro h hq _
    rcases s with _ | _ | _ | _ | s <;> simp [l4Any, L4Sem] at h hq ⊢ <;> omega
  | false =>
    cases Nat.ble q q' with
    | true =>
      intro h hq _
      left
      rcases s with _ | _ | _ | s <;> simp [l4Dir, L4Sem] at h hq ⊢ <;> omega
    | false =>
      intro h _ hq
      right
      rcases s' with _ | _ | _ | s <;> simp [l4Dir, L4Sem] at h hq ⊢ <;> omega

theorem l4_ok {rule : LineRule} {k : List (ℕ × ℕ)} (hk : L4Holds rule k) {c : L4Q} (i : Fin 4)
    {p d : ℤ} (hp : c.f i = p) (h : l4Ok k c p d = true) :
    ∃ b, lineTick Set.univ rule c.f b i = p + d := by
  subst hp
  rcases l4_okC hk h with h | h
  · refine ⟨false, ?_⟩
    rw [tll_tick, l4_cnt_code, tll_o_false]
    simp only [tll_o_false]
    rw [← h]; rfl
  · refine ⟨true, ?_⟩
    rw [tll_tick, l4_cnt_code, tll_o_true]
    simp only [tll_o_true, neg_sub]
    rw [← h]; rfl

/-- A base-three digit as a displacement. -/
def l4Dig : ℕ → ℤ
  | 0 => -1
  | 1 => 0
  | _ => 1

/-- Displacement coded by `e` at weight `m`. -/
def l4D (e m : ℕ) : ℤ := l4Dig (e / m % 3)

/-- The configuration after the coded displacements. -/
def l4Mv (c : L4Q) (e : ℕ) : L4Q :=
  ⟨c.w + l4D e 1, c.x + l4D e 3, c.y + l4D e 9, c.z + l4D e 27⟩

/-- Check of a round of all robots. -/
def l4Full (k : List (ℕ × ℕ)) (c : L4Q) (e : ℕ) : Bool :=
  l4Ok k c c.w (l4D e 1) && l4Ok k c c.x (l4D e 3) && l4Ok k c c.y (l4D e 9) &&
    l4Ok k c c.z (l4D e 27)

/-- The displacement is zero or allowed. -/
def l4Lazy (k : List (ℕ × ℕ)) (c : L4Q) (p d : ℤ) : Bool := decide (d = 0) || l4Ok k c p d

/-- Check of a round of the robots with a nonzero displacement. -/
def l4Part (k : List (ℕ × ℕ)) (c : L4Q) (e : ℕ) : Bool :=
  (!(decide (l4D e 1 = 0) && decide (l4D e 3 = 0) && decide (l4D e 9 = 0) &&
      decide (l4D e 27 = 0))) &&
  (l4Lazy k c c.w (l4D e 1) && l4Lazy k c c.x (l4D e 3) && l4Lazy k c c.y (l4D e 9) &&
    l4Lazy k c c.z (l4D e 27))

theorem l4_all4 {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i, P i := by
  intro i; fin_cases i <;> assumption

theorem l4_full {rule : LineRule} {k : List (ℕ × ℕ)} (hk : L4Holds rule k) {c : L4Q} {e : ℕ}
    (h : l4Full k c e = true) : L4Ful rule c.f (l4Mv c e).f := by
  simp only [l4Full, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  have : ∀ i, ∃ b, lineTick Set.univ rule c.f b i = (l4Mv c e).f i :=
    l4_all4 (l4_ok hk 0 rfl h0) (l4_ok hk 1 rfl h1) (l4_ok hk 2 rfl h2) (l4_ok hk 3 rfl h3)
  choose b hb using this
  exact ⟨b, hb⟩

theorem l4_lazy {rule : LineRule} {k : List (ℕ × ℕ)} (hk : L4Holds rule k) {c : L4Q} (i : Fin 4)
    {p d : ℤ} (hp : c.f i = p) (h : l4Lazy k c p d = true) :
    ∃ b, p + d ≠ p → lineTick Set.univ rule c.f b i = p + d := by
  simp only [l4Lazy, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h
  · exact ⟨false, fun hc => absurd (by rw [h, add_zero]) hc⟩
  · obtain ⟨b, hb⟩ := l4_ok hk i hp h
    exact ⟨b, fun _ => hb⟩

theorem l4_part {rule : LineRule} {k : List (ℕ × ℕ)} (hk : L4Holds rule k) {c : L4Q} {e : ℕ}
    (h : l4Part k c e = true) : L4Prt rule c.f (l4Mv c e).f := by
  simp only [l4Part, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not] at h
  obtain ⟨hne, ⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  have : ∀ i, ∃ b, (l4Mv c e).f i ≠ c.f i →
      lineTick Set.univ rule c.f b i = (l4Mv c e).f i :=
    l4_all4 (l4_lazy hk 0 rfl h0) (l4_lazy hk 1 rfl h1) (l4_lazy hk 2 rfl h2) (l4_lazy hk 3 rfl h3)
  choose b hb using this
  refine ⟨Finset.univ.filter (fun i => (l4Mv c e).f i ≠ c.f i), b, ?_, fun i => ?_⟩
  · rcases hne with ((h | h) | h) | h
    · refine ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hc => h ?_⟩⟩
      have hc' : c.w + l4D e 1 = c.w := hc
      linarith
    · refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hc => h ?_⟩⟩
      have hc' : c.x + l4D e 3 = c.x := hc
      linarith
    · refine ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hc => h ?_⟩⟩
      have hc' : c.y + l4D e 9 = c.y := hc
      linarith
    · refine ⟨3, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hc => h ?_⟩⟩
      have hc' : c.z + l4D e 27 = c.z := hc
      linarith
  · by_cases hi : (l4Mv c e).f i = c.f i
    · simp [hi]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, hi, not_false_eq_true,
        ite_true]
      exact hb i hi

/-- Follow a coded play, then test its end. -/
def l4Run (k : List (ℕ × ℕ)) (t : L4Q → Bool) : L4Q → List ℕ → Bool
  | c, [] => t c
  | c, e :: l => l4Part k c e && l4Run k t (l4Mv c e) l

theorem l4_run {rule : LineRule} {k : List (ℕ × ℕ)} (hk : L4Holds rule k) (t : L4Q → Bool)
    (l : List ℕ) : ∀ c, l4Run k t c l = true →
      ∃ d, t d = true ∧ L4Pth rule l.length c.f d.f := by
  induction l with
  | nil => intro c h; exact ⟨c, h, rfl⟩
  | cons e l ih =>
    intro c h
    simp only [l4Run, Bool.and_eq_true] at h
    obtain ⟨d, h1, h2⟩ := ih _ h.2
    exact ⟨d, h1, _, l4_part hk h.1, h2⟩

/-- Order the first two positions. -/
def l4S1 (c : L4Q) : L4Q := bif decide (c.w ≤ c.x) then c else ⟨c.x, c.w, c.y, c.z⟩
/-- Order the two middle positions. -/
def l4S2 (c : L4Q) : L4Q := bif decide (c.x ≤ c.y) then c else ⟨c.w, c.y, c.x, c.z⟩
/-- Order the last two positions. -/
def l4S3 (c : L4Q) : L4Q := bif decide (c.y ≤ c.z) then c else ⟨c.w, c.x, c.z, c.y⟩
/-- Order the four positions. -/
def l4Sort (c : L4Q) : L4Q := l4S1 (l4S2 (l4S1 (l4S3 (l4S2 (l4S1 c)))))

theorem l4_s1 (c : L4Q) : ∃ σ : Equiv.Perm (Fin 4), (l4S1 c).f = c.f ∘ σ := by
  unfold l4S1
  cases decide (c.w ≤ c.x)
  · exact ⟨Equiv.swap 0 1, funext (l4_all4 rfl rfl rfl rfl)⟩
  · exact ⟨1, rfl⟩

theorem l4_s2 (c : L4Q) : ∃ σ : Equiv.Perm (Fin 4), (l4S2 c).f = c.f ∘ σ := by
  unfold l4S2
  cases decide (c.x ≤ c.y)
  · exact ⟨Equiv.swap 1 2, funext (l4_all4 rfl rfl rfl rfl)⟩
  · exact ⟨1, rfl⟩

theorem l4_s3 (c : L4Q) : ∃ σ : Equiv.Perm (Fin 4), (l4S3 c).f = c.f ∘ σ := by
  unfold l4S3
  cases decide (c.y ≤ c.z)
  · exact ⟨Equiv.swap 2 3, funext (l4_all4 rfl rfl rfl rfl)⟩
  · exact ⟨1, rfl⟩

theorem l4_sort (c : L4Q) : ∃ σ : Equiv.Perm (Fin 4), (l4Sort c).f = c.f ∘ σ := by
  unfold l4Sort
  obtain ⟨a, ha⟩ := l4_s1 c
  obtain ⟨b, hb⟩ := l4_s2 (l4S1 c)
  obtain ⟨d, hd⟩ := l4_s3 (l4S2 (l4S1 c))
  obtain ⟨e, he⟩ := l4_s1 (l4S3 (l4S2 (l4S1 c)))
  obtain ⟨g, hg⟩ := l4_s2 (l4S1 (l4S3 (l4S2 (l4S1 c))))
  obtain ⟨h, hh⟩ := l4_s1 (l4S2 (l4S1 (l4S3 (l4S2 (l4S1 c)))))
  refine ⟨a * b * d * e * g * h, ?_⟩
  rw [hh, hg, he, hd, hb, ha]
  rfl

/-- The configuration with gaps `a`, `b`, `c` and leftmost robot at `0`. -/
def l4Sh (a b c : ℕ) : L4Q := ⟨0, a, a + b, a + b + c⟩

/-- Membership of a triple of gaps. -/
def l4Mem (a b c : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => false
  | s :: l => (Nat.beq s.1 a && (Nat.beq s.2.1 b && Nat.beq s.2.2 c)) || l4Mem a b c l

theorem l4_mem {a b c : ℕ} (l : List (ℕ × ℕ × ℕ)) (h : l4Mem a b c l = true) : (a, b, c) ∈ l := by
  induction l with
  | nil => exact absurd h (by simp [l4Mem])
  | cons s l ih =>
    simp only [l4Mem, Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨h1, h2, h3⟩ | h
    · have e1 := Nat.eq_of_beq_eq_true h1
      have e2 := Nat.eq_of_beq_eq_true h2
      have e3 := Nat.eq_of_beq_eq_true h3
      subst e1 e2 e3
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

/-- Gaps already settled: symmetric, separable, or proved before (up to reflection). -/
def l4Done (pr : List (ℕ × ℕ × ℕ)) (a b c : ℕ) : Bool :=
  Nat.beq a c || (Nat.ble 7 b ||
    ((Nat.ble 7 a && (Nat.ble 3 b || (Nat.ble 3 c || Nat.ble 68 a))) ||
    ((Nat.ble 7 c && (Nat.ble 3 a || (Nat.ble 3 b || Nat.ble 68 c))) ||
    (l4Mem a b c pr || l4Mem c b a pr))))

/-- Test of a sorted configuration at the end of a play. -/
def l4Sink (pr : List (ℕ × ℕ × ℕ)) (d : L4Q) : Bool :=
  decide (d.w ≤ d.x) && (decide (d.x ≤ d.y) && (decide (d.y ≤ d.z) &&
    l4Done pr (d.x - d.w).toNat (d.y - d.x).toNat (d.z - d.y).toNat))

theorem l4_sink {rule : LineRule} {pr : List (ℕ × ℕ × ℕ)} {M K : ℤ} (hM : 0 ≤ M)
    (hpr : ∀ s ∈ pr, L4Bd rule M (l4Sh s.1 s.2.1 s.2.2).f) {d : L4Q}
    (hK : ∀ i, -K ≤ d.f i ∧ d.f i ≤ K) (h : l4Sink pr d = true) :
    L4Bd rule (M + K + 100) d.f := by
  obtain ⟨w, x, y, z⟩ := d
  simp only [l4Sink, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h⟩ := h
  have hw : -K ≤ w ∧ w ≤ K := hK 0
  have hz : -K ≤ z ∧ z ≤ K := hK 3
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h1)
  obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h2)
  obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr h3)
  rw [ha, hb, hc] at h
  simp only [Int.toNat_natCast, l4Done, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  have hterm : L4Term (x - w) (y - x) (z - y) →
      L4Bd rule (M + K + 100) (L4Q.mk w x y z).f := fun ht =>
    tll_box_mono rule _ _ _ _ _ (l4_term rule w x y z h1 h2 h3 ht) (by linarith [hw.1])
      (by linarith [hz.2])
  rcases h with h | h | h | h | h | h
  · have e := Nat.eq_of_beq_eq_true h
    subst e
    refine l4_bd_mono (l4_sym rule _ K ?_ hK) (by linarith)
    show w + z = x + y
    linarith
  · exact hterm (by unfold L4Term; omega)
  · exact hterm (by unfold L4Term; omega)
  · exact hterm (by unfold L4Term; omega)
  · have := l4_shift rule _ _ _ w (hpr _ (l4_mem pr h))
    have e : (fun i => (l4Sh a b c).f i + w) = (L4Q.mk w x y z).f := by
      refine funext (l4_all4 ?_ ?_ ?_ ?_)
      · show (0 : ℤ) + w = w
        ring
      · show (a : ℤ) + w = x
        linarith
      · show (a : ℤ) + b + w = y
        linarith
      · show (a : ℤ) + b + c + w = z
        linarith
    simp only at this
    rw [e] at this
    exact tll_box_mono rule _ _ _ _ _ this (by linarith [hw.1]) (by linarith [hw.2])
  · have := l4_shift rule _ _ _ (-z) (hpr _ (l4_mem pr h))
    have e : (fun i => (l4Sh c b a).f i + -z) =
        (fun i => -(L4Q.mk w x y z).f i) ∘ (Equiv.swap 0 3 * Equiv.swap 1 2 : Equiv.Perm (Fin 4)) := by
      refine funext (l4_all4 ?_ ?_ ?_ ?_)
      · show (0 : ℤ) + -z = -z
        ring
      · show (c : ℤ) + -z = -y
        linarith
      · show (c : ℤ) + b + -z = -x
        linarith
      · show (c : ℤ) + b + a + -z = -w
        linarith
    simp only at this
    rw [e] at this
    exact tll_box_mono rule _ _ _ _ _ (l4_neg rule _ _ _ (l4_perm rule _ _ _ _ this))
      (by linarith [hz.1]) (by linarith [hz.2])

/-- Equality test for configurations. -/
def l4Eq (c d : L4Q) : Bool :=
  decide (c.w = d.w) && (decide (c.x = d.x) && (decide (c.y = d.y) && decide (c.z = d.z)))

theorem l4_eq {c d : L4Q} (h : l4Eq c d = true) : c = d := by
  simp only [l4Eq, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases c; cases d
  simp_all

/-- Test of a play from `c` back to `c`, started by a round of all robots. -/
def l4Loop (k : List (ℕ × ℕ)) (c : L4Q) : List ℕ → Bool
  | [] => false
  | e :: l => l4Full k c e && l4Run k (fun d => l4Eq (l4Sort d) c) (l4Mv c e) l

/-- Adversary strategies: `s` asks the rule for its move on an asymmetric view, `y` on a symmetric
view, `k` plays to a settled configuration, `a` plays and then repeats a closed play. -/
inductive L4T where
  | s (q : ℕ) (t0 t1 t2 : L4T)
  | y (q : ℕ) (t0 t1 : L4T)
  | k (p : List ℕ)
  | a (p l : List ℕ)

/-- The checker for strategies. -/
def l4Chk (pr : List (ℕ × ℕ × ℕ)) (c : L4Q) : L4T → List (ℕ × ℕ) → Bool
  | .s q t0 t1 t2, k => l4Chk pr c t0 ((q, 0) :: k) && (l4Chk pr c t1 ((q, 1) :: k) &&
      l4Chk pr c t2 ((q, 2) :: k))
  | .y q t0 t1, k => l4Chk pr c t0 ((q, 0) :: k) && l4Chk pr c t1 ((q, 3) :: k)
  | .k p, k => l4Run k (fun d => l4Sink pr (l4Sort d)) c p
  | .a p l, k => l4Run k (fun d => l4Loop k (l4Sort d) l) c p

theorem l4_chk (M : ℤ) (hM : 0 ≤ M) (t : L4T) : ∃ N : ℤ, 0 ≤ N ∧
    ∀ (rule : LineRule) (pr : List (ℕ × ℕ × ℕ)) (c : L4Q) (k : List (ℕ × ℕ)),
      (∀ i, -200 ≤ c.f i ∧ c.f i ≤ 200) → L4Holds rule k →
      (∀ s ∈ pr, L4Bd rule M (l4Sh s.1 s.2.1 s.2.2).f) → l4Chk pr c t k = true →
      L4Bd rule N c.f := by
  induction t with
  | s q t0 t1 t2 h0 h1 h2 =>
    obtain ⟨N0, p0, h0⟩ := h0
    obtain ⟨N1, p1, h1⟩ := h1
    obtain ⟨N2, p2, h2⟩ := h2
    refine ⟨N0 + N1 + N2, by linarith, fun rule pr c k hc hk hpr h => ?_⟩
    simp only [l4Chk, Bool.and_eq_true] at h
    rcases tll_mv_cases (rule tllV (l4Cnt q)) with hv | hv | hv
    · exact l4_bd_mono (h0 rule pr c ((q, 0) :: k) hc ⟨hv, hk⟩ hpr h.1) (by linarith)
    · exact l4_bd_mono (h1 rule pr c ((q, 1) :: k) hc ⟨hv, hk⟩ hpr h.2.1) (by linarith)
    · exact l4_bd_mono (h2 rule pr c ((q, 2) :: k) hc ⟨hv, hk⟩ hpr h.2.2) (by linarith)
  | y q t0 t1 h0 h1 =>
    obtain ⟨N0, p0, h0⟩ := h0
    obtain ⟨N1, p1, h1⟩ := h1
    refine ⟨N0 + N1, by linarith, fun rule pr c k hc hk hpr h => ?_⟩
    simp only [l4Chk, Bool.and_eq_true] at h
    rcases tll_mv_cases (rule tllV (l4Cnt q)) with hv | hv
    · exact l4_bd_mono (h0 rule pr c ((q, 0) :: k) hc ⟨hv, hk⟩ hpr h.1) (by linarith)
    · exact l4_bd_mono (h1 rule pr c ((q, 3) :: k) hc ⟨hv, hk⟩ hpr h.2) (by linarith)
  | k p =>
    refine ⟨M + (200 + p.length) + 100, by positivity, fun rule pr c k hc hk hpr h => ?_⟩
    obtain ⟨d, h1, h2⟩ := l4_run hk _ p c h
    obtain ⟨σ, hσ⟩ := l4_sort d
    have hd := l4_pth_near _ h2 hc
    have hs := l4_sink hM hpr (K := 200 + p.length) (fun i => by rw [hσ]; exact hd (σ i)) h1
    rw [hσ] at hs
    exact l4_pth_bd _ h2 hc (by linarith) (l4_perm rule _ _ _ σ hs)
  | a p l =>
    refine ⟨200 + p.length + 1 + l.length, by positivity, fun rule pr c k hc hk _ h => ?_⟩
    obtain ⟨d, h1, h2⟩ := l4_run hk _ p c h
    obtain ⟨σ, hσ⟩ := l4_sort d
    have hd := l4_pth_near _ h2 hc
    cases l with
    | nil => exact absurd h1 (by simp [l4Loop])
    | cons e l =>
      simp only [l4Loop, Bool.and_eq_true] at h1
      obtain ⟨d', h3, h4⟩ := l4_run hk _ l _ h1.2
      obtain ⟨τ, hτ⟩ := l4_sort d'
      rw [l4_eq h3] at hτ
      have hd' : d'.f = (l4Sort d).f ∘ τ.symm := by
        rw [hτ]; funext i; simp
      rw [hd'] at h4
      have hs := l4_loop (K := 200 + p.length) τ.symm
        (fun i => by rw [hσ]; exact hd (σ i)) (l4_full hk h1.1) h4
      rw [hσ] at hs
      have hl : (0 : ℤ) ≤ l.length := Int.natCast_nonneg _
      refine l4_pth_bd _ h2 hc (by simp only [List.length_cons]; push_cast; linarith)
        (l4_bd_mono (l4_perm rule _ _ _ σ hs) (by simp only [List.length_cons]; push_cast; linarith))

/-- Check a list of strategies; each may use the configurations settled before it. -/
def l4All : List (ℕ × ℕ × ℕ × L4T) → List (ℕ × ℕ × ℕ) → Bool
  | [], _ => true
  | e :: r, pr => (Nat.ble (e.1 + e.2.1 + e.2.2.1) 200 &&
      l4Chk pr (l4Sh e.1 e.2.1 e.2.2.1) e.2.2.2 []) && l4All r ((e.1, e.2.1, e.2.2.1) :: pr)

/-- The configurations settled after a list of strategies. -/
def l4Keys : List (ℕ × ℕ × ℕ × L4T) → List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | [], pr => pr
  | e :: r, pr => l4Keys r ((e.1, e.2.1, e.2.2.1) :: pr)

theorem l4_all (l : List (ℕ × ℕ × ℕ × L4T)) : ∀ M : ℤ, 0 ≤ M → ∃ N : ℤ, 0 ≤ N ∧
    ∀ (rule : LineRule) (pr : List (ℕ × ℕ × ℕ)),
      (∀ s ∈ pr, L4Bd rule M (l4Sh s.1 s.2.1 s.2.2).f) → l4All l pr = true →
      ∀ s ∈ l4Keys l pr, L4Bd rule N (l4Sh s.1 s.2.1 s.2.2).f := by
  induction l with
  | nil => intro M hM; exact ⟨M, hM, fun rule pr hpr _ => hpr⟩
  | cons e r ih =>
    intro M hM
    obtain ⟨N, hN, h1⟩ := l4_chk M hM e.2.2.2
    obtain ⟨N', hN', h2⟩ := ih (M + N) (by linarith)
    refine ⟨N', hN', fun rule pr hpr h => ?_⟩
    simp only [l4All, Bool.and_eq_true, Nat.ble_eq] at h
    refine h2 rule _ (fun s hs => ?_) h.2
    rcases List.mem_cons.mp hs with rfl | hs
    · refine l4_bd_mono (h1 rule pr _ [] (l4_all4 ?_ ?_ ?_ ?_) trivial hpr h.1.2) (by linarith)
      all_goals simp only [l4Sh, L4Q.f, Matrix.cons_val]; omega
    · exact l4_bd_mono (hpr s hs) (by linarith)

/-! ### The strategies -/

/-- Strategies for a connected triple with gaps `a`, `b` and a robot at gap 9 to 67. -/
def l4Triple : List (ℕ × ℕ × L4T) :=
    [(0, 0, .y 75 (.y 25 (.a [] [40]) (.k [67])) (.k [27])),
      (2, 2, .s 26 (.y 651 (.y 25 (.a [] [40]) (.k [67])) (.k [43])) (.k [49]) (.k [31])),
      (1, 1, .y 25 (.s 31 (.y 155 (.a [] [40]) (.s 27 (.s 51 (.a [43] [40]) (.k [43, 52]) (.k [43,
      28])) (.k [43, 39]) (.k [37, 31]))) (.y 155 (.s 26 (.y 651 (.a [48] [40]) (.k [48, 43])) (.k
      [49, 49]) (.a [] [48, 32])) (.k [46])) (.k [31])) (.k [67])),
      (1, 2, .s 26 (.y 25 (.s 30 (.s 151 (.a [] [40]) (.k [37]) (.a [] [43, 37])) (.k [39]) (.s
      151 (.s 51 (.s 27 (.a [41] [40]) (.k [41, 49]) (.k [41, 31])) (.k [41, 36]) (.k [41, 43]))
      (.k [37]) (.k [44]))) (.k [67])) (.k [49]) (.k [31])),
      (2, 1, .s 26 (.s 151 (.y 25 (.s 30 (.a [] [40]) (.y 651 (.a [49] [40]) (.k [49, 43])) (.k
      [31])) (.k [67])) (.k [43]) (.k [37])) (.k [39]) (.k [41])),
      (0, 2, .s 51 (.s 27 (.y 25 (.a [] [40]) (.k [67])) (.k [49]) (.k [31])) (.k [37]) (.k
      [43])),
      (0, 1, .s 55 (.y 25 (.s 35 (.a [] [40]) (.s 27 (.s 51 (.a [49] [40]) (.k [49, 36]) (.y 155
      (.s 31 (.a [49, 43] [40]) (.s 26 (.y 651 (.a [49, 43, 48] [40]) (.k [49, 43, 48, 43])) (.k
      [49, 43, 39, 39]) (.a [49, 43] [48, 32])) (.k [49, 43, 32])) (.k [49, 43, 43, 28, 39, 31])))
      (.k [49, 49]) (.a [] [49, 31])) (.k [31])) (.k [67])) (.k [37]) (.k [44])),
      (1, 0, .y 25 (.s 35 (.s 55 (.a [] [40]) (.s 51 (.s 27 (.a [52] [40]) (.k [52, 39]) (.y 155
      (.s 31 (.a [49] [40]) (.s 26 (.y 651 (.a [49, 48] [40]) (.k [49, 48, 43])) (.k [49, 39, 39])
      (.a [49] [48, 32])) (.k [49, 32])) (.k [49, 37, 31]))) (.k [52, 52]) (.a [] [52, 28])) (.k
      [31])) (.s 55 (.s 27 (.s 51 (.a [39] [40]) (.k [39, 52]) (.k [39, 31])) (.k [39, 39]) (.a []
      [39, 41])) (.k [51]) (.k [31])) (.k [41])) (.k [67])),
      (2, 0, .s 27 (.s 51 (.y 25 (.a [] [40]) (.k [67])) (.k [52]) (.k [31])) (.k [39]) (.k
      [41]))]

/-- Strategies for the remaining shapes, by their gaps. -/
def l4Small : List (ℕ × ℕ × ℕ × L4T) :=
    [(3, 3, 4, .y 25 (.a [] [40]) (.k [13])),
      (3, 3, 5, .y 25 (.a [] [40]) (.k [13])),
      (3, 3, 6, .y 25 (.a [] [40]) (.k [67])),
      (3, 4, 4, .y 25 (.a [] [40]) (.k [13])),
      (3, 4, 5, .y 25 (.a [] [40]) (.k [13])),
      (3, 4, 6, .y 25 (.a [] [40]) (.k [67])),
      (3, 5, 4, .y 25 (.a [] [40]) (.k [13])),
      (3, 5, 5, .y 25 (.a [] [40]) (.k [13])),
      (3, 5, 6, .y 25 (.a [] [40]) (.k [67])),
      (3, 6, 4, .y 25 (.a [] [40]) (.k [13])),
      (3, 6, 5, .y 25 (.a [] [40]) (.k [13])),
      (3, 6, 6, .y 25 (.a [] [40]) (.k [67])),
      (4, 3, 5, .y 25 (.a [] [40]) (.k [13])),
      (4, 3, 6, .y 25 (.a [] [40]) (.k [67])),
      (4, 4, 5, .y 25 (.a [] [40]) (.k [13])),
      (4, 4, 6, .y 25 (.a [] [40]) (.k [67])),
      (4, 5, 5, .y 25 (.a [] [40]) (.k [13])),
      (4, 5, 6, .y 25 (.a [] [40]) (.k [67])),
      (4, 6, 5, .y 25 (.a [] [40]) (.k [13])),
      (4, 6, 6, .y 25 (.a [] [40]) (.k [67])),
      (5, 3, 6, .y 25 (.a [] [40]) (.k [67])),
      (5, 4, 6, .y 25 (.a [] [40]) (.k [67])),
      (5, 5, 6, .y 25 (.a [] [40]) (.k [67])),
      (5, 6, 6, .y 25 (.a [] [40]) (.k [67])),
      (0, 0, 3, .y 75 (.y 25 (.a [] [40]) (.k [67, 67, 67, 67, 67, 67])) (.k [35])),
      (0, 0, 4, .y 75 (.y 25 (.a [] [40]) (.k [13])) (.k [53])),
      (0, 0, 5, .y 75 (.y 25 (.a [] [40]) (.k [13])) (.k [53])),
      (0, 0, 6, .y 75 (.y 25 (.a [] [40]) (.k [13])) (.k [53])),
      (0, 3, 3, .y 50 (.y 25 (.a [] [40]) (.k [67, 67, 67, 67])) (.k [36, 36, 36, 36])),
      (0, 3, 4, .y 50 (.y 25 (.a [] [40]) (.k [13])) (.k [36, 36, 36, 36])),
      (0, 3, 5, .y 50 (.y 25 (.a [] [40]) (.k [13])) (.k [36, 36, 36, 36])),
      (0, 3, 6, .y 50 (.y 25 (.a [] [40]) (.k [67])) (.k [36, 36, 36, 36])),
      (0, 4, 1, .y 50 (.s 30 (.a [] [40]) (.k [58]) (.k [13])) (.k [43])),
      (0, 4, 2, .y 50 (.s 26 (.a [] [40]) (.k [31]) (.k [13])) (.k [38])),
      (0, 4, 3, .y 50 (.y 25 (.a [] [40]) (.k [13])) (.k [44])),
      (0, 4, 4, .y 50 (.y 25 (.a [] [40]) (.k [13])) (.k [44])),
      (0, 4, 5, .y 50 (.y 25 (.a [] [40]) (.k [13])) (.k [44])),
      (0, 4, 6, .y 50 (.y 25 (.a [] [40]) (.k [67])) (.k [44])),
      (0, 5, 1, .y 50 (.s 30 (.a [] [40]) (.k [31]) (.k [13])) (.k [43])),
      (0, 5, 2, .y 50 (.s 26 (.a [] [40]) (.k [31]) (.k [13])) (.k [44])),
      (0, 5, 3, .y 50 (.y 25 (.a [] [40]) (.k [13])) (.k [44])),
      (0, 5, 4, .y 50 (.y 25 (.a [] [40]) (.k [13])) (.k [44])),
      (0, 5, 5, .y 50 (.y 25 (.a [] [40]) (.k [13])) (.k [44])),
      (0, 5, 6, .y 50 (.y 25 (.a [] [40]) (.k [67])) (.k [44])),
      (0, 6, 1, .y 50 (.s 30 (.a [] [40]) (.k [31]) (.k [13])) (.k [43])),
      (0, 6, 2, .y 50 (.s 26 (.a [] [40]) (.k [31]) (.k [13])) (.k [44])),
      (0, 6, 3, .y 50 (.y 25 (.a [] [40]) (.k [13])) (.k [44])),
      (0, 6, 4, .y 50 (.y 25 (.a [] [40]) (.k [13])) (.k [44])),
      (0, 6, 5, .y 50 (.y 25 (.a [] [40]) (.k [13])) (.k [44])),
      (0, 6, 6, .y 50 (.y 25 (.a [] [40]) (.k [67])) (.k [44])),
      (1, 3, 3, .s 30 (.y 25 (.a [] [40]) (.k [22])) (.k [42]) (.k [37])),
      (1, 4, 2, .s 30 (.s 26 (.a [] [40]) (.k [31]) (.k [13])) (.k [43]) (.k [37])),
      (1, 4, 3, .s 30 (.y 25 (.a [] [40]) (.k [13])) (.k [42]) (.k [37])),
      (1, 4, 4, .s 30 (.y 25 (.a [] [40]) (.k [13])) (.k [42]) (.k [37])),
      (1, 4, 5, .s 30 (.y 25 (.a [] [40]) (.k [13])) (.k [42]) (.k [37])),
      (1, 4, 6, .s 30 (.y 25 (.a [] [40]) (.k [67])) (.k [42]) (.k [37])),
      (1, 5, 2, .s 30 (.s 26 (.a [] [40]) (.k [31]) (.k [13])) (.k [43]) (.k [37])),
      (1, 5, 3, .s 30 (.y 25 (.a [] [40]) (.k [13])) (.k [42]) (.k [37])),
      (1, 5, 4, .s 30 (.y 25 (.a [] [40]) (.k [13])) (.k [42]) (.k [37])),
      (1, 5, 5, .s 30 (.y 25 (.a [] [40]) (.k [13])) (.k [42]) (.k [37])),
      (1, 5, 6, .s 30 (.y 25 (.a [] [40]) (.k [67])) (.k [42]) (.k [37])),
      (1, 6, 2, .s 30 (.s 26 (.a [] [40]) (.k [31]) (.k [13])) (.k [43]) (.k [37])),
      (1, 6, 3, .s 30 (.y 25 (.a [] [40]) (.k [13])) (.k [42]) (.k [37])),
      (1, 6, 4, .s 30 (.y 25 (.a [] [40]) (.k [13])) (.k [42]) (.k [37])),
      (1, 6, 5, .s 30 (.y 25 (.a [] [40]) (.k [13])) (.k [42]) (.k [37])),
      (1, 6, 6, .s 30 (.y 25 (.a [] [40]) (.k [67])) (.k [42]) (.k [37])),
      (2, 3, 3, .s 26 (.y 25 (.a [] [40]) (.k [13])) (.k [43]) (.k [37])),
      (2, 3, 4, .s 26 (.y 25 (.a [] [40]) (.k [13])) (.k [39]) (.k [37])),
      (2, 3, 5, .s 26 (.y 25 (.a [] [40]) (.k [13])) (.k [39]) (.k [37])),
      (2, 3, 6, .s 26 (.y 25 (.a [] [40]) (.k [67])) (.k [39]) (.k [37])),
      (2, 4, 3, .s 26 (.y 25 (.a [] [40]) (.k [13])) (.k [43]) (.k [37])),
      (2, 4, 4, .s 26 (.y 25 (.a [] [40]) (.k [13])) (.k [43]) (.k [37])),
      (2, 4, 5, .s 26 (.y 25 (.a [] [40]) (.k [13])) (.k [43]) (.k [37])),
      (2, 4, 6, .s 26 (.y 25 (.a [] [40]) (.k [67])) (.k [43]) (.k [37])),
      (2, 5, 3, .s 26 (.y 25 (.a [] [40]) (.k [13])) (.k [43]) (.k [37])),
      (2, 5, 4, .s 26 (.y 25 (.a [] [40]) (.k [13])) (.k [43]) (.k [37])),
      (2, 5, 5, .s 26 (.y 25 (.a [] [40]) (.k [13])) (.k [43]) (.k [37])),
      (2, 5, 6, .s 26 (.y 25 (.a [] [40]) (.k [67])) (.k [43]) (.k [37])),
      (2, 6, 3, .s 26 (.y 25 (.a [] [40]) (.k [13])) (.k [43]) (.k [37])),
      (2, 6, 4, .s 26 (.y 25 (.a [] [40]) (.k [13])) (.k [43]) (.k [37])),
      (2, 6, 5, .s 26 (.y 25 (.a [] [40]) (.k [13])) (.k [43]) (.k [37])),
      (2, 6, 6, .s 26 (.y 25 (.a [] [40]) (.k [67])) (.k [43]) (.k [37])),
      (3, 0, 4, .y 25 (.y 50 (.a [] [40]) (.k [49])) (.k [13])),
      (3, 0, 5, .y 25 (.y 50 (.a [] [40]) (.k [52])) (.k [13])),
      (3, 0, 6, .y 25 (.y 50 (.a [] [40]) (.k [52, 49])) (.k [67])),
      (3, 1, 4, .y 25 (.s 30 (.a [] [40]) (.k [49]) (.k [31])) (.k [13])),
      (3, 1, 5, .y 25 (.s 30 (.a [] [40]) (.k [46]) (.k [31])) (.k [13])),
      (3, 1, 6, .y 25 (.s 30 (.a [] [40]) (.k [46]) (.k [31])) (.k [67])),
      (3, 2, 4, .y 25 (.s 26 (.a [] [40]) (.k [49]) (.k [31])) (.k [13])),
      (3, 2, 5, .y 25 (.s 26 (.a [] [40]) (.k [49]) (.k [31])) (.k [13])),
      (3, 2, 6, .y 25 (.s 26 (.a [] [40]) (.k [49]) (.k [31])) (.k [67])),
      (4, 0, 5, .y 25 (.y 50 (.a [] [40]) (.k [49])) (.k [13])),
      (4, 0, 6, .y 25 (.y 50 (.a [] [40]) (.k [31])) (.k [67])),
      (4, 1, 5, .y 25 (.s 30 (.a [] [40]) (.k [49]) (.k [31])) (.k [13])),
      (4, 1, 6, .y 25 (.s 30 (.a [] [40]) (.k [37]) (.k [31])) (.k [67])),
      (4, 2, 5, .y 25 (.s 26 (.a [] [40]) (.k [49]) (.k [31])) (.k [13])),
      (4, 2, 6, .y 25 (.s 26 (.a [] [40]) (.k [49]) (.k [31])) (.k [67])),
      (5, 0, 6, .y 25 (.y 50 (.a [] [40]) (.k [49])) (.k [67])),
      (5, 1, 6, .y 25 (.s 30 (.a [] [40]) (.k [49]) (.k [31])) (.k [67])),
      (5, 2, 6, .y 25 (.s 26 (.a [] [40]) (.k [49]) (.k [31])) (.k [67])),
      (0, 0, 7, .y 75 (.y 25 (.a [] [40]) (.k [13])) (.k [53])),
      (0, 0, 8, .y 75 (.y 25 (.a [] [40]) (.k [67])) (.k [53])),
      (0, 3, 2, .y 50 (.s 26 (.a [] [40]) (.k [67]) (.k [49])) (.k [38])),
      (1, 3, 2, .s 30 (.s 26 (.a [] [40]) (.k [67]) (.k [13])) (.k [43]) (.k [37])),
      (1, 3, 4, .s 30 (.y 25 (.a [] [40]) (.k [13])) (.k [39]) (.k [37])),
      (1, 3, 5, .s 30 (.y 25 (.a [] [40]) (.k [13])) (.k [39]) (.k [37])),
      (1, 3, 6, .s 30 (.y 25 (.a [] [40]) (.k [67])) (.k [39]) (.k [37])),
      (0, 3, 1, .y 50 (.s 30 (.a [] [40]) (.k [67]) (.k [13])) (.k [43])),
      (0, 0, 1, .s 80 (.s 40 (.a [] [40]) (.s 76 (.s 28 (.a [67] [40]) (.k [67, 67]) (.a [] [67,
      13])) (.k [67, 27]) (.k [67, 52])) (.k [13])) (.k [31]) (.k [49])),
      (0, 0, 2, .s 76 (.s 28 (.a [] [40]) (.k [67]) (.k [13])) (.k [27]) (.k [52])),
      (2, 2, 8, .s 26 (.y 651 (.y 25 (.a [] [40]) (.k [67])) (.k [43])) (.k [49]) (.k [31])),
      (0, 2, 3, .y 25 (.s 51 (.s 27 (.a [] [40]) (.k [49]) (.s 55 (.s 35 (.a [31] [40]) (.a []
      [31, 49]) (.k [31, 31])) (.k [31, 36, 31, 36, 31, 36, 31, 36, 31, 36, 31]) (.k [31, 44])))
      (.k [36]) (.s 27 (.s 31 (.y 155 (.a [43] [40]) (.a [43] [43, 31])) (.k [43, 48]) (.k [43,
      32])) (.k [49]) (.k [35]))) (.k [67, 67, 67, 67, 67, 67])),
      (0, 2, 4, .y 25 (.s 51 (.s 27 (.a [] [40]) (.k [49]) (.s 55 (.s 35 (.a [31] [40]) (.a []
      [31, 49]) (.k [31, 31])) (.k [31, 36, 31, 36, 31, 36, 31, 36, 31]) (.k [31, 44]))) (.k [36])
      (.s 27 (.s 55 (.s 35 (.a [44] [40]) (.k [44, 49]) (.k [44, 31])) (.a [] [44, 36]) (.k [44,
      44])) (.k [49]) (.k [35]))) (.k [13])),
      (0, 2, 5, .y 25 (.s 51 (.s 27 (.a [] [40]) (.k [49]) (.s 55 (.s 35 (.a [31] [40]) (.a []
      [31, 49]) (.k [31, 31])) (.k [31, 36, 31, 36, 31, 36, 31]) (.k [31, 44]))) (.k [36]) (.s 27
      (.s 55 (.s 35 (.a [44] [40]) (.k [44, 49]) (.k [44, 31])) (.a [] [44, 36]) (.k [44, 44]))
      (.k [49]) (.k [35]))) (.k [13])),
      (0, 2, 6, .y 25 (.s 51 (.s 27 (.a [] [40]) (.k [49]) (.s 55 (.s 35 (.a [31] [40]) (.a []
      [31, 49]) (.k [31, 31])) (.k [31, 36, 31, 36, 31]) (.k [31, 44]))) (.k [36]) (.s 27 (.s 55
      (.s 35 (.a [44] [40]) (.k [44, 49]) (.k [44, 31])) (.a [] [44, 36]) (.k [44, 44])) (.k [49])
      (.k [35]))) (.k [13])),
      (1, 0, 2, .s 35 (.s 176 (.s 27 (.a [] [40]) (.s 55 (.y 25 (.a [67] [40]) (.k [67, 67, 67,
      67, 67, 67, 67])) (.k [67, 52]) (.k [67, 28])) (.k [13])) (.k [28]) (.k [49])) (.k [39]) (.k
      [41])),
      (1, 0, 3, .s 55 (.y 25 (.s 35 (.a [] [40]) (.s 27 (.s 51 (.a [39] [40]) (.k [39, 49]) (.k
      [39, 28, 39, 28, 39, 28, 39, 28, 39, 28, 39, 28])) (.k [39, 39]) (.a [] [39, 41])) (.k
      [41])) (.k [13])) (.k [52]) (.k [28])),
      (1, 0, 4, .y 25 (.s 35 (.s 55 (.a [] [40]) (.s 31 (.y 155 (.a [49] [40]) (.k [49, 37])) (.k
      [49, 48]) (.k [49, 32])) (.k [28])) (.s 55 (.s 27 (.s 51 (.a [39] [40]) (.k [39, 52]) (.k
      [39, 28, 39, 28, 39, 28, 39, 28, 39, 28])) (.k [39, 39]) (.a [] [39, 41])) (.k [51]) (.k
      [28])) (.k [41])) (.k [13])),
      (1, 1, 3, .s 31 (.y 155 (.y 25 (.a [] [40]) (.k [67, 67, 67, 67, 67, 67])) (.k [37])) (.k
      [48]) (.k [31])),
      (1, 1, 4, .y 155 (.y 25 (.s 31 (.a [] [40]) (.s 26 (.y 651 (.a [48] [40]) (.k [48, 43])) (.k
      [49, 49]) (.a [] [48, 32])) (.k [32])) (.k [13])) (.k [37])),
      (1, 1, 5, .y 155 (.y 25 (.s 31 (.a [] [40]) (.s 26 (.y 651 (.a [48] [40]) (.k [48, 43])) (.k
      [49, 49]) (.a [] [48, 32])) (.k [32])) (.k [13])) (.k [37])),
      (1, 1, 6, .y 155 (.y 25 (.s 31 (.a [] [40]) (.s 26 (.y 651 (.a [48] [40]) (.k [48, 43])) (.k
      [49, 49]) (.a [] [48, 32])) (.k [32])) (.k [13])) (.k [37])),
      (1, 2, 3, .s 26 (.y 25 (.s 30 (.s 151 (.a [] [40]) (.k [37]) (.a [] [43, 37])) (.y 651 (.a
      [39] [40]) (.k [39, 43])) (.k [41])) (.k [67, 67, 67, 67, 67, 67])) (.k [49]) (.k [31])),
      (1, 2, 4, .s 26 (.y 25 (.s 30 (.s 151 (.a [] [40]) (.k [37]) (.a [] [43, 37])) (.y 651 (.a
      [39] [40]) (.k [39, 43])) (.k [41])) (.k [13])) (.k [49]) (.k [31])),
      (1, 2, 5, .s 26 (.y 25 (.s 30 (.s 151 (.a [] [40]) (.k [37]) (.a [] [43, 37])) (.y 651 (.a
      [39] [40]) (.k [39, 43])) (.k [41])) (.k [13])) (.k [49]) (.k [31])),
      (2, 0, 3, .s 27 (.s 51 (.y 25 (.a [] [40]) (.k [13])) (.k [49]) (.k [31])) (.k [39]) (.k
      [41])),
      (2, 0, 4, .s 27 (.s 51 (.y 25 (.a [] [40]) (.k [13])) (.k [52]) (.k [31])) (.k [39]) (.k
      [41])),
      (2, 0, 5, .s 51 (.y 25 (.s 27 (.a [] [40]) (.k [39]) (.s 35 (.s 55 (.a [41] [40]) (.k [41,
      49]) (.k [41, 28])) (.a [] [41, 39]) (.k [41, 41]))) (.k [13])) (.k [52]) (.k [31])),
      (2, 0, 6, .s 51 (.y 25 (.s 27 (.a [] [40]) (.k [39]) (.s 35 (.s 55 (.a [41] [40]) (.k [41,
      49]) (.k [41, 28])) (.a [] [41, 39]) (.k [41, 41]))) (.k [13])) (.k [52]) (.k [31])),
      (2, 1, 3, .s 26 (.s 151 (.s 30 (.y 25 (.a [] [40]) (.k [13])) (.k [49]) (.k [31])) (.k [43])
      (.k [37])) (.k [39]) (.k [41])),
      (2, 1, 4, .s 26 (.s 151 (.y 25 (.s 30 (.a [] [40]) (.y 651 (.a [49] [40]) (.k [49, 43])) (.k
      [31])) (.k [13])) (.k [43]) (.k [37])) (.k [39]) (.k [41])),
      (2, 1, 5, .s 26 (.s 151 (.y 25 (.s 30 (.a [] [40]) (.y 651 (.a [49] [40]) (.k [49, 43])) (.k
      [31])) (.k [13])) (.k [43]) (.k [37])) (.k [39]) (.k [41])),
      (2, 2, 3, .s 26 (.y 651 (.y 25 (.a [] [40]) (.k [13])) (.k [43])) (.k [49]) (.k [31])),
      (2, 2, 4, .s 26 (.y 651 (.y 25 (.a [] [40]) (.k [13])) (.k [43])) (.k [49]) (.k [31])),
      (2, 2, 5, .s 26 (.y 651 (.y 25 (.a [] [40]) (.k [13])) (.k [43])) (.k [49]) (.k [41])),
      (0, 1, 7, .s 35 (.y 25 (.s 55 (.a [] [40]) (.s 51 (.s 27 (.a [36] [40]) (.k [36, 49]) (.k
      [36, 31, 36, 31])) (.k [36, 36]) (.a [] [36, 44])) (.k [44])) (.k [67, 67])) (.k [49]) (.k
      [31])),
      (0, 1, 8, .y 25 (.s 55 (.s 35 (.a [] [40]) (.s 51 (.s 27 (.a [49] [40]) (.k [49, 49]) (.a []
      [49, 31])) (.k [49, 36]) (.k [49, 44])) (.k [31])) (.s 35 (.s 51 (.s 27 (.a [36] [40]) (.k
      [36, 49]) (.k [36, 31])) (.k [36, 36]) (.a [] [36, 44])) (.k [45]) (.k [31])) (.k [44])) (.k
      [67])),
      (0, 2, 7, .s 51 (.s 27 (.y 25 (.a [] [40]) (.k [13])) (.k [49]) (.k [31])) (.k [36]) (.k
      [44])),
      (0, 2, 8, .s 51 (.s 27 (.y 25 (.a [] [40]) (.k [67])) (.k [49]) (.k [31])) (.k [36]) (.k
      [44])),
      (1, 0, 7, .s 55 (.y 25 (.s 35 (.a [] [40]) (.s 27 (.s 51 (.a [39] [40]) (.k [39, 52]) (.k
      [39, 28, 39, 28])) (.k [39, 39]) (.a [] [39, 41])) (.k [41])) (.k [67, 67])) (.k [49]) (.k
      [31])),
      (1, 1, 7, .y 155 (.y 25 (.s 31 (.a [] [40]) (.s 26 (.y 651 (.a [48] [40]) (.k [48, 43])) (.k
      [49, 49]) (.a [] [48, 32])) (.k [41])) (.k [13])) (.k [37])),
      (1, 1, 8, .y 155 (.y 25 (.s 31 (.a [] [40]) (.s 26 (.y 651 (.a [48] [40]) (.k [48, 43])) (.k
      [49, 49]) (.a [] [48, 32])) (.k [31])) (.k [67])) (.k [37])),
      (1, 2, 7, .s 26 (.y 25 (.s 30 (.s 151 (.a [] [40]) (.k [37]) (.a [] [43, 37])) (.y 651 (.a
      [39] [40]) (.k [39, 43])) (.k [41])) (.k [67, 67])) (.k [49]) (.k [31])),
      (1, 2, 8, .s 30 (.s 26 (.y 25 (.s 151 (.a [] [40]) (.k [37]) (.a [] [43, 37])) (.k [67]))
      (.k [49]) (.k [31])) (.k [39]) (.k [41])),
      (2, 0, 7, .s 27 (.s 51 (.y 25 (.a [] [40]) (.k [13])) (.k [52]) (.k [31])) (.k [39]) (.k
      [41])),
      (2, 0, 8, .s 51 (.y 25 (.s 27 (.a [] [40]) (.k [39]) (.s 35 (.s 55 (.a [41] [40]) (.k [41,
      49]) (.k [41, 31])) (.a [] [41, 39]) (.k [41, 41]))) (.k [67])) (.k [52]) (.k [31])),
      (2, 1, 7, .s 26 (.s 151 (.y 25 (.s 30 (.a [] [40]) (.y 651 (.a [49] [40]) (.k [49, 43])) (.k
      [31])) (.k [67, 67])) (.k [43]) (.k [37])) (.k [39]) (.k [41])),
      (2, 1, 8, .s 26 (.s 151 (.y 25 (.s 30 (.a [] [40]) (.y 651 (.a [49] [40]) (.k [49, 43])) (.k
      [31])) (.k [67])) (.k [43]) (.k [37])) (.k [39]) (.k [41])),
      (2, 2, 7, .s 26 (.y 651 (.y 25 (.a [] [40]) (.k [67])) (.k [43])) (.k [49]) (.k [31])),
      (0, 1, 4, .s 55 (.s 35 (.y 25 (.a [] [40]) (.k [67, 67, 67])) (.k [49]) (.k [31])) (.k [37])
      (.k [43])),
      (0, 1, 5, .s 55 (.s 35 (.y 25 (.a [] [40]) (.k [13])) (.k [49]) (.k [31])) (.k [37]) (.k
      [44])),
      (0, 1, 6, .s 55 (.s 35 (.y 25 (.a [] [40]) (.k [67])) (.k [49]) (.k [31])) (.k [37]) (.k
      [44])),
      (1, 0, 5, .s 35 (.s 55 (.y 25 (.a [] [40]) (.k [13])) (.k [49]) (.k [31])) (.k [39]) (.k
      [41])),
      (1, 0, 6, .s 35 (.s 55 (.y 25 (.a [] [40]) (.k [67])) (.k [49]) (.k [31])) (.k [39]) (.k
      [41])),
      (1, 2, 6, .s 26 (.y 25 (.s 30 (.s 151 (.a [] [40]) (.k [37]) (.a [] [43, 37])) (.y 651 (.a
      [39] [40]) (.k [39, 43])) (.k [41])) (.k [67])) (.k [49]) (.k [31])),
      (2, 1, 6, .s 26 (.s 151 (.s 30 (.y 25 (.a [] [40]) (.k [67])) (.k [49]) (.k [31])) (.k [43])
      (.k [37])) (.k [39]) (.k [41])),
      (2, 2, 6, .s 26 (.y 651 (.y 25 (.a [] [40]) (.k [67])) (.k [43])) (.k [49]) (.k [31])),
      (1, 0, 8, .s 35 (.s 55 (.y 25 (.a [] [40]) (.k [67])) (.k [49]) (.k [31])) (.k [39]) (.k
      [41])),
      (0, 1, 3, .s 55 (.y 25 (.s 35 (.a [] [40]) (.s 652 (.s 51 (.s 26 (.a [49] [40]) (.k [49,
      67]) (.s 30 (.s 152 (.a [49, 13] [40]) (.k [49, 13, 49]) (.s 276 (.s 56 (.s 160 (.s 32 (.a
      [49, 13, 31, 13] [40]) (.a [49, 13, 31] [13, 67]) (.k [49, 13, 31, 13, 13])) (.k [49, 13,
      31, 13, 49]) (.k [49, 13, 31, 13, 31])) (.k [49, 13, 31, 13, 37]) (.k [49, 13, 31, 13, 43]))
      (.k [49, 13, 31, 31]) (.k [49, 13, 31, 22]))) (.a [49] [13, 67]) (.k [49, 13, 13]))) (.k
      [49, 36]) (.s 26 (.s 276 (.a [49, 44] [40]) (.k [49, 44, 31]) (.k [49, 44, 49, 43])) (.k
      [49, 67]) (.k [49, 16]))) (.k [49, 49]) (.a [] [49, 31])) (.k [31])) (.k [67])) (.k [37])
      (.k [43])),
      (0, 2, 1, .s 51 (.s 152 (.s 30 (.a [] [40]) (.s 652 (.s 26 (.a [67] [40]) (.k [67, 67]) (.a
      [] [67, 13])) (.k [67, 49]) (.k [67, 31])) (.k [13])) (.k [49]) (.s 30 (.s 276 (.s 55 (.s 26
      (.a [31] [40]) (.k [31, 67]) (.s 56 (.s 160 (.s 32 (.a [31, 13] [40]) (.a [31] [13, 67]) (.k
      [31, 13, 13])) (.k [31, 13, 49]) (.k [31, 13, 31])) (.k [31, 13, 37]) (.k [31, 13, 43])))
      (.s 26 (.s 652 (.a [31, 36] [40]) (.k [31, 36, 49]) (.k [31, 36, 31])) (.k [31, 67]) (.k
      [31, 10])) (.k [31, 43])) (.k [31, 31]) (.a [] [31, 49])) (.k [58]) (.k [13]))) (.k [37])
      (.k [43])),
      (0, 2, 2, .s 652 (.s 26 (.s 51 (.a [] [40]) (.k [36]) (.y 155 (.s 656 (.s 31 (.a [43] [40])
      (.k [43, 39]) (.s 55 (.s 276 (.a [44] [40]) (.k [44, 31]) (.k [44, 49])) (.a [] [44, 36])
      (.k [44, 43]))) (.k [43, 49]) (.k [43, 31])) (.k [43, 43]))) (.k [67]) (.k [13])) (.k [49])
      (.k [31])),
      (1, 1, 2, .y 155 (.s 656 (.s 26 (.s 31 (.a [] [40]) (.k [39]) (.s 55 (.s 276 (.a [41] [40])
      (.k [41, 31]) (.k [41, 49])) (.k [41, 36]) (.k [41, 43]))) (.k [67]) (.k [13])) (.k [49])
      (.k [31])) (.k [43])),
      (1, 2, 2, .s 30 (.s 151 (.y 651 (.s 26 (.a [] [40]) (.k [67]) (.k [13])) (.k [49])) (.k
      [37]) (.k [43])) (.k [39]) (.k [41])),
      (0, 1, 1, .s 56 (.s 160 (.s 32 (.a [] [40]) (.s 55 (.s 276 (.s 26 (.a [67] [40]) (.k [67,
      67]) (.a [] [67, 13])) (.k [67, 31]) (.k [67, 49])) (.k [67, 37]) (.k [67, 43])) (.k [13]))
      (.k [49]) (.k [31])) (.k [37]) (.k [43])),
      (0, 1, 2, .s 55 (.s 276 (.s 26 (.a [] [40]) (.k [67]) (.k [13])) (.k [31]) (.k [49])) (.k
      [37]) (.k [43]))]

/-- The strategies for a connected triple and a robot at gap `n + 8`, ..., `9`. -/
def l4Fam : ℕ → List (ℕ × ℕ × ℕ × L4T)
  | 0 => []
  | n + 1 => l4Triple.map (fun e => (e.1, e.2.1, n + 9, e.2.2)) ++ l4Fam n

/-- All strategies, in the order of their dependencies. -/
def l4Cert : List (ℕ × ℕ × ℕ × L4T) := l4Fam 59 ++ l4Small

theorem l4_cert_ok : l4All l4Cert [] = true := by decide +kernel

/-- Every shape with gaps at most six is settled. -/
theorem l4_cover_small : ((List.range 7).all fun a => (List.range 7).all fun b =>
    (List.range 7).all fun c => l4Done (l4Keys l4Cert []) a b c) = true := by decide +kernel

/-- Every connected triple with a robot at gap at most `67` is settled. -/
theorem l4_cover_far : ((List.range 3).all fun a => (List.range 3).all fun b =>
    (List.range 68).all fun c => l4Done (l4Keys l4Cert []) a b c &&
      l4Done (l4Keys l4Cert []) c b a) = true := by decide +kernel

theorem l4_cover (a b c : ℕ) : l4Done (l4Keys l4Cert []) a b c = true := by
  have h1 := l4_cover_small
  have h2 := l4_cover_far
  simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true] at h1 h2
  by_cases hs : a < 7 ∧ b < 7 ∧ c < 7
  · exact h1 a hs.1 b hs.2.1 c hs.2.2
  by_cases hc : a < 3 ∧ b < 3 ∧ c < 68
  · exact (h2 a hc.1 b hc.2.1 c hc.2.2).1
  by_cases ha : c < 3 ∧ b < 3 ∧ a < 68
  · exact (h2 c ha.1 b ha.2.1 a ha.2.2).2
  simp only [l4Done, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq]
  omega

/-- Every wall-free team of four has a fair run within a uniformly enlarged initial interval. -/
theorem lineInteriorFour :
    ∃ B : ℕ, ∀ (rule : LineRule) (start : Fin 4 → ℤ) (lo hi : ℤ),
      (∀ i, lo ≤ start i ∧ start i ≤ hi) →
      ∃ run : LineRun Set.univ rule start,
        ∀ t i, lo - (B : ℤ) ≤ run.pos t i ∧ run.pos t i ≤ hi + (B : ℤ) := by
  obtain ⟨N, hN, h⟩ := l4_all l4Cert 0 le_rfl
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hN
  refine ⟨n + 400, fun rule start lo hi hull => ?_⟩
  have hB := h rule [] (by simp) l4_cert_ok
  obtain ⟨σ, hm⟩ : ∃ σ : Equiv.Perm (Fin 4), Monotone (start ∘ σ) := ⟨_, Tuple.monotone_sort start⟩
  have h01 : start (σ 0) ≤ start (σ 1) := hm (show (0 : Fin 4) ≤ 1 by decide)
  have h12 : start (σ 1) ≤ start (σ 2) := hm (show (1 : Fin 4) ≤ 2 by decide)
  have h23 : start (σ 2) ≤ start (σ 3) := hm (show (2 : Fin 4) ≤ 3 by decide)
  have e := l4_eta (start ∘ σ)
  simp only [Function.comp_apply] at e
  have hw := hull (σ 0)
  have hz := hull (σ 3)
  revert e h01 h12 h23 hw hz
  generalize start (σ 0) = w
  generalize start (σ 1) = x
  generalize start (σ 2) = y
  generalize start (σ 3) = z
  intro h01 h12 h23 e hw hz
  have fin : TllReach rule (tllBox (lo - ((n + 400 : ℕ) : ℤ)) (hi + ((n + 400 : ℕ) : ℤ)))
      ![w, x, y, z] → ∃ run : LineRun Set.univ rule start,
        ∀ t i, lo - ((n + 400 : ℕ) : ℤ) ≤ run.pos t i ∧
          run.pos t i ≤ hi + ((n + 400 : ℕ) : ℤ) := by
    intro hr
    rw [← e] at hr
    exact l4_perm rule start _ _ σ hr
  apply fin
  push_cast
  by_cases ht : L4Term (x - w) (y - x) (z - y)
  · exact tll_box_mono rule _ _ _ _ _ (l4_term rule w x y z h01 h12 h23 ht) (by linarith [hw.1])
      (by linarith [hz.2])
  have hsmall : z - w ≤ 200 := by
    unfold L4Term at ht
    omega
  have hs : l4Sink (l4Keys l4Cert []) ⟨0, x - w, y - w, z - w⟩ = true := by
    simp only [l4Sink, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨by linarith, by linarith, by linarith, l4_cover _ _ _⟩
  have hr := l4_sink (rule := rule) (K := 200) hN hB
    (l4_all4 (P := fun i => -200 ≤ (L4Q.mk 0 (x - w) (y - w) (z - w)).f i ∧
      (L4Q.mk 0 (x - w) (y - w) (z - w)).f i ≤ 200)
      ⟨by norm_num [L4Q.f], by norm_num [L4Q.f]⟩
      ⟨show -200 ≤ x - w by linarith, show x - w ≤ 200 by linarith⟩
      ⟨show -200 ≤ y - w by linarith, show y - w ≤ 200 by linarith⟩
      ⟨show -200 ≤ z - w by linarith, show z - w ≤ 200 by linarith⟩) hs
  have hr' := l4_shift rule _ _ _ w hr
  have e' : (fun i => (L4Q.mk 0 (x - w) (y - w) (z - w)).f i + w) = ![w, x, y, z] := by
    refine funext (l4_all4 ?_ ?_ ?_ ?_)
    · show (0 : ℤ) + w = w
      ring
    · show x - w + w = x
      ring
    · show y - w + w = y
      ring
    · show z - w + w = z
      ring
  rw [e'] at hr'
  exact tll_box_mono rule _ _ _ _ _ hr' (by linarith [hw.1]) (by linarith [hw.2])

end MobilityMatters.Survey.ExplorationLuminous.GridAsyncPhi2

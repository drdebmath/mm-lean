module

public import MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign

@[expose] public section

/-!
# Centralised transformations, variant `sliding`, parallel time: a separated timetable is a good run

Hub task #7011: obligation O1 (`ScheduleSound`) of the design for `compact_skyline` (CompactDesign.lean,
hub task #7004). **This is a statement about our own schedule, not the printed one.** The source
statement behind it is the pipelining step of [Michail2019Transformation] Theorem 19 (p. 32), in the
move model of `GoodStep` ([Michail2019Transformation] §2 footnote 1 p. 6, §5.1 p. 32).

| Source | Lean name | Status |
|---|---|---|
| O1 of hub task #7004 (own; cf. [Michail2019Transformation] Thm 19 p. 32) | `scheduleSound` : `ScheduleSound` | PROVED (no hypothesis beyond those inside `ScheduleSound`: `S 0` finite and connected, `SeqPlan`, `s 0 = 0`, `s` strictly increasing, `Separated`, `Settled`, every walk ends by `T`) |
| every time is a good step of the labelled schedule (own) | `Timetable.goodStep` | PROVED (hypotheses: the bundle `Timetable`, a finite labelling of `S 0` with `SeqPlan`, `Separated`, `s` strictly increasing; the static cells connected) |
| a legal move is a rotation or a sliding over any set with its supports and without its swept cells (own) | `LegalMv.move`, `LegalMv.sweep_subset` | PROVED (hypotheses as named) |
| [Michail2019Transformation] Theorem 19 itself | none | NOT STATED here |

**Edge cases of the statement** (none makes it false):

* `N = 0`: nobody moves, the static shape is `S 0`, connected by hypothesis;
* a round of length 0 moves no module and changes neither the shape nor the labels;
* two walks of one module: the second starts in the cell where the first ends, both sweep it, so
  `Separated` makes the second start after the first has ended (`Timetable.chain`);
* `T` larger than the last arrival: all modules rest, and the static shape is `S N`, which `Settled`
  covers since the last round has no end of its time window.

Proof: `lab m k` is the cell of module `k` before round `m` of the sequential plan, `pos t N k` its cell at
time `t`: its place on the last of its walks that has started. If `M` rounds have started at time `t`,
a module without a walk under way is at `lab M k` at the times `t` and `t + 1` (`Timetable.pos_rest`), so
the static cells are `S M` without the ends of the walks under way (`Timetable.static_eq`), and `Settled`
applies. A support cell of a move is held by a module that rests, for its last walk before and its
first walk after that round conflict with the move (`Timetable.supp_static`); in the same way no
resting module is in a swept cell (`Timetable.swept_free`), and two moves at the same time do not
conflict. Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign

open MobilityMatters.Assemble.Matter.Centralised.Parallel
open MobilityMatters.Problems (unit4 rot90)

/-! ## One legal move -/

/-- A legal move changes the cell. -/
theorem LegalMv.ne {R : Set Cell} {a b d : Cell} (h : LegalMv R a b d) : b ≠ a := by
  obtain ⟨hd, ⟨w, hw, hb⟩, -, -⟩ := h
  obtain ⟨n1, -, n3, -⟩ := gs_ne (a := a) hd hw
  rcases hb with rfl | rfl
  · exact n3
  · exact n1

/-- The end of a rotation is not adjacent to its start. -/
theorem not_adj_rot {a d w : Cell} (hd : d ∈ unit4) (hw : w ∈ ({rot90 d, -rot90 d} : Set Cell)) :
    ¬ grid.Adj a (a + d + w) := by
  intro h
  have h1 := rv_adj_cases h
  have h2 := rv_unit_cases hd
  have h3 := rv_perp hw
  simp only [Prod.fst_add, Prod.snd_add] at h1
  omega

/-- A legal move is a rotation or a sliding over every set `A` of modules that holds its support cells
and none of its swept cells. -/
theorem LegalMv.move {R A : Set Cell} {a b d : Cell} (h : LegalMv R a b d)
    (hs : mvSupp a b d ⊆ A) (hf : ∀ q ∈ mvSwept a b d, q ∉ A) :
    Problems.RotationOrSlidingMove (insert a A) a b := by
  have hne := h.ne
  obtain ⟨hd, ⟨w, hw, hb⟩, -, -⟩ := h
  have hbn : b ∉ insert a A := by
    rintro (h' | h')
    · exact hne h'
    · exact hf b (Or.inr (Or.inl rfl)) h'
  have hp : a + d ∈ insert a A := Or.inr (hs (Or.inl rfl))
  rcases hb with hb | hb
  · have hadj : grid.Adj a b := ⟨w, rv_w_unit hd hw, hb⟩
    refine Or.inr ⟨Or.inl rfl, w, rv_w_unit hd hw, d, ?_, hp, ?_, hb, hbn⟩
    · rcases hw with rfl | rfl
      · exact Or.inr (Prod.ext (by simp [rot90]) (by simp [rot90]))
      · exact Or.inl (Prod.ext (by simp [rot90]) (by simp [rot90]))
    · rw [← hb]
      exact Or.inr (hs (Or.inr ⟨hadj, rfl⟩))
  · have hnadj : ¬ grid.Adj a b := by
      rw [hb]
      exact not_adj_rot hd hw
    refine Or.inl ⟨Or.inl rfl, d, hd, w, hw, hp, ?_, hb, hbn⟩
    rintro (h' | h')
    · exact (gs_ne (a := a) hd hw).2.2.1 h'
    · exact hf (a + w) (Or.inr (Or.inr ⟨hnadj, by rw [hb]; abel⟩)) h'

/-- The area swept by a legal move against modules that hold its supports lies in `mvSwept`. -/
theorem LegalMv.sweep_subset {R A : Set Cell} {a b d : Cell} (h : LegalMv R a b d)
    (hs : mvSupp a b d ⊆ A) : sweep A a b ⊆ mvSwept a b d := by
  obtain ⟨hd, ⟨w, hw, hb⟩, -, -⟩ := h
  have hp : a + d ∈ A := hs (Or.inl rfl)
  have h2 := rv_unit_cases hd
  have h3 := rv_perp hw
  rintro c ((hc | hc) | ⟨hcA, h4, h5⟩)
  · exact Or.inl hc
  · exact Or.inr (Or.inl hc)
  · have h4' := rv_adj_cases h4
    have h5' := rv_adj_cases h5
    have hca : ¬ (c.1 = a.1 + d.1 ∧ c.2 = a.2 + d.2) := fun e =>
      hcA (by rw [show c = a + d from Prod.ext e.1 e.2]; exact hp)
    rcases hb with hb | hb
    · exfalso
      rw [hb] at h5'
      simp only [Prod.fst_add, Prod.snd_add] at h5'
      omega
    · refine Or.inr (Or.inr ⟨by rw [hb]; exact not_adj_rot hd hw, ?_⟩)
      rw [hb] at h5' ⊢
      simp only [Prod.fst_add, Prod.snd_add] at h5'
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.fst_sub]; omega
      · simp only [Prod.snd_add, Prod.snd_sub]; omega

/-! ## Labels and positions -/

/-- The cell of module `k` before round `m` of the sequential plan, from the labelling `y` of the first
shape. -/
def lab (a : ℕ → Act) (y : ℕ → Cell) : ℕ → ℕ → Cell
  | 0, k => y k
  | m + 1, k => if 0 < (a m).len ∧ lab a y m k = (a m).c 0 then (a m).c (a m).len else lab a y m k

/-- Module `k` is the one that walks in round `i`. -/
def Walks (a : ℕ → Act) (y : ℕ → Cell) (k i : ℕ) : Prop :=
  0 < (a i).len ∧ lab a y i k = (a i).c 0

/-- The cell of module `k` at time `t`, when only the first `m` rounds are executed: its place on the
last of its walks that has started. -/
def pos (a : ℕ → Act) (s : ℕ → ℕ) (y : ℕ → Cell) (t : ℕ) : ℕ → ℕ → Cell
  | 0, k => y k
  | m + 1, k => if (0 < (a m).len ∧ lab a y m k = (a m).c 0) ∧ s m ≤ t
      then (a m).c (min (t - s m) (a m).len) else pos a s y t m k

theorem lab_walk {a : ℕ → Act} {y : ℕ → Cell} {k m : ℕ} (h : Walks a y k m) :
    lab a y (m + 1) k = (a m).c (a m).len := by
  have h' : 0 < (a m).len ∧ lab a y m k = (a m).c 0 := h
  rw [lab, ite_eq_left h']

theorem lab_stay {a : ℕ → Act} {y : ℕ → Cell} {k m : ℕ} (h : ¬ Walks a y k m) :
    lab a y (m + 1) k = lab a y m k := by
  have h' : ¬ (0 < (a m).len ∧ lab a y m k = (a m).c 0) := h
  rw [lab, ite_eq_right h']

theorem pos_walk {a : ℕ → Act} {s : ℕ → ℕ} {y : ℕ → Cell} {k m t : ℕ} (h : Walks a y k m)
    (ht : s m ≤ t) : pos a s y t (m + 1) k = (a m).c (min (t - s m) (a m).len) := by
  have h' : (0 < (a m).len ∧ lab a y m k = (a m).c 0) ∧ s m ≤ t := ⟨h, ht⟩
  rw [pos, ite_eq_left h']

theorem pos_stay {a : ℕ → Act} {s : ℕ → ℕ} {y : ℕ → Cell} {k m t : ℕ}
    (h : ¬ (Walks a y k m ∧ s m ≤ t)) : pos a s y t (m + 1) k = pos a s y t m k := by
  have h' : ¬ ((0 < (a m).len ∧ lab a y m k = (a m).c 0) ∧ s m ≤ t) := h
  rw [pos, ite_eq_right h']

/-- Between the rounds `i ≤ m` a module stays, or it has a last walk. -/
theorem lab_last (a : ℕ → Act) (y : ℕ → Cell) (k : ℕ) {i m : ℕ} (him : i ≤ m) :
    (lab a y m k = lab a y i k ∧ ∀ q, i ≤ q → q < m → ¬ Walks a y k q) ∨
      ∃ r, i ≤ r ∧ r < m ∧ Walks a y k r ∧ lab a y m k = (a r).c (a r).len ∧
        ∀ q, r < q → q < m → ¬ Walks a y k q := by
  induction m, him using Nat.le_induction with
  | base => exact Or.inl ⟨rfl, fun q h1 h2 => absurd h2 (by omega)⟩
  | succ m him ih =>
    by_cases hw : Walks a y k m
    · exact Or.inr ⟨m, him, by omega, hw, lab_walk hw, fun q h1 h2 => absurd h2 (by omega)⟩
    · rw [lab_stay hw]
      have ext : ∀ q, q < m + 1 → (q < m → ¬ Walks a y k q) → ¬ Walks a y k q := by
        intro q hq h
        rcases Nat.lt_succ_iff_lt_or_eq.1 hq with h' | rfl
        · exact h h'
        · exact hw
      rcases ih with ⟨h1, h2⟩ | ⟨r, h1, h2, h3, h4, h5⟩
      · exact Or.inl ⟨h1, fun q hq hq' => ext q hq' (h2 q hq)⟩
      · exact Or.inr ⟨r, h1, by omega, h3, h4, fun q hq hq' => ext q hq' (h5 q hq)⟩

/-- Between the rounds `i ≤ m` a module stays, or it has a first walk. -/
theorem lab_first (a : ℕ → Act) (y : ℕ → Cell) (k : ℕ) {i m : ℕ} (him : i ≤ m) :
    (lab a y m k = lab a y i k ∧ ∀ q, i ≤ q → q < m → ¬ Walks a y k q) ∨
      ∃ r, i ≤ r ∧ r < m ∧ Walks a y k r ∧ lab a y i k = (a r).c 0 := by
  induction m, him using Nat.le_induction with
  | base => exact Or.inl ⟨rfl, fun q h1 h2 => absurd h2 (by omega)⟩
  | succ m him ih =>
    rcases ih with ⟨h1, h2⟩ | ⟨r, h1, h2, h3, h4⟩
    · by_cases hw : Walks a y k m
      · exact Or.inr ⟨m, him, by omega, hw, h1.symm.trans hw.2⟩
      · refine Or.inl ⟨(lab_stay hw).trans h1, fun q hq hq' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hq' with h' | rfl
        · exact h2 q hq h'
        · exact hw
    · exact Or.inr ⟨r, h1, by omega, h3, h4⟩

/-- The start and the end of a move are swept. -/
theorem Act.swept_start (a : Act) (j : ℕ) : a.c j ∈ a.swept j := Or.inl rfl

theorem Act.swept_end (a : Act) (j : ℕ) : a.c (j + 1) ∈ a.swept j := Or.inr (Or.inl rfl)

/-- The final cell of a walk is swept by its last move. -/
theorem Act.swept_last (a : Act) (h : 0 < a.len) : a.c a.len ∈ a.swept (a.len - 1) := by
  have := a.swept_end (a.len - 1)
  rwa [Nat.sub_add_cancel h] at this

/-! ## A labelled plan with a timetable -/

/-- A sequential plan with separated start times and a labelling `y` of the first shape by the modules
`k < n`. -/
structure Timetable (n N : ℕ) (S : ℕ → Set Cell) (a : ℕ → Act) (s : ℕ → ℕ) (y : ℕ → Cell) :
    Prop where
  plan : SeqPlan N S a
  sep : Separated N a s
  mono : ∀ m, s m < s (m + 1)
  img : y '' Set.Iio n = S 0
  inj : Set.InjOn y (Set.Iio n)

namespace Timetable

variable {n N : ℕ} {S : ℕ → Set Cell} {a : ℕ → Act} {s : ℕ → ℕ} {y : ℕ → Cell}

theorem legal (h : Timetable n N S a s y) {i j : ℕ} (hi : i < N) (hj : j < (a i).len) :
    LegalMv (S i \ {(a i).c 0}) ((a i).c j) ((a i).c (j + 1)) ((a i).d j) :=
  ((h.plan i hi).2 (by omega)).2.2.1 j hj

/-- The labels before round `m` are the cells of the shape `S m`, one module in each. -/
theorem labels (h : Timetable n N S a s y) : ∀ m ≤ N,
    lab a y m '' Set.Iio n = S m ∧ Set.InjOn (lab a y m) (Set.Iio n) := by
  intro m
  induction m with
  | zero => exact fun _ => ⟨h.img, h.inj⟩
  | succ m ih =>
    intro hm
    obtain ⟨him, hin⟩ := ih (by omega)
    obtain ⟨hz, hp⟩ := h.plan m (by omega)
    rcases Nat.eq_zero_or_pos (a m).len with h0 | h0
    · have e : lab a y (m + 1) = lab a y m := by
        funext k
        exact lab_stay (fun hw => by have := hw.1; omega)
      rw [e, hz h0]
      exact ⟨him, hin⟩
    · obtain ⟨h1, -, -, h4⟩ := hp h0
      have hlast : (a m).c (a m).len ∉ S m \ {(a m).c 0} := fun h' =>
        Set.disjoint_left.1 (h.legal (by omega) (show (a m).len - 1 < (a m).len by omega)).2.2.2
          ((a m).swept_last h0) h'
      have hmem : ∀ k ∈ Set.Iio n, ¬ Walks a y k m → lab a y m k ∈ S m \ {(a m).c 0} :=
        fun k hk hw => ⟨by rw [← him]; exact ⟨k, hk, rfl⟩, fun e => hw ⟨h0, e⟩⟩
      constructor
      · rw [h4]
        ext c
        constructor
        · rintro ⟨k, hk, rfl⟩
          by_cases hw : Walks a y k m
          · exact Or.inl (lab_walk hw)
          · rw [lab_stay hw]
            exact Or.inr (hmem k hk hw)
        · rintro (rfl | ⟨hc, hc0⟩)
          · rw [← him] at h1
            obtain ⟨k, hk, hkc⟩ := h1
            exact ⟨k, hk, lab_walk ⟨h0, hkc⟩⟩
          · rw [← him] at hc
            obtain ⟨k, hk, rfl⟩ := hc
            exact ⟨k, hk, lab_stay (fun hw => hc0 hw.2)⟩
      · intro k hk k' hk' e
        by_cases hw : Walks a y k m <;> by_cases hw' : Walks a y k' m
        · exact hin hk hk' (hw.2.trans hw'.2.symm)
        · rw [lab_walk hw, lab_stay hw'] at e
          exact absurd (e ▸ hmem k' hk' hw') hlast
        · rw [lab_stay hw, lab_walk hw'] at e
          exact absurd (e ▸ hmem k hk hw) hlast
        · rw [lab_stay hw, lab_stay hw'] at e
          exact hin hk hk' e

/-- Two walks of the same module do not overlap in time. -/
theorem chain (h : Timetable n N S a s y) {k i : ℕ} (hw : Walks a y k i) : ∀ m, i < m → m < N →
    Walks a y k m → s i + (a i).len ≤ s m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro him hm hwm
    rcases lab_last a y k him.le with ⟨-, h2⟩ | ⟨r, h1, h2, h3, h4, -⟩
    · exact absurd hw (h2 i le_rfl him)
    · have hlen := h3.1
      have hc : s r + ((a r).len - 1) < s m + 0 := by
        refine h.sep m hm r h2 _ (by omega) 0 hwm.1 (Or.inl ⟨(a r).c (a r).len, ?_, Or.inl ?_⟩)
        · exact (a r).swept_last hlen
        · rw [← h4, hwm.2]
          exact (a m).swept_start 0
      rcases Nat.eq_or_lt_of_le h1 with rfl | h1
      · omega
      · have := ih r h2 h1 (by omega) h3
        omega

/-- When the walks of `k` among the first `m` rounds have ended, `k` is at its label. -/
theorem pos_done (_h : Timetable n N S a s y) {k t : ℕ} : ∀ m,
    (∀ i < m, Walks a y k i → s i + (a i).len ≤ t) → pos a s y t m k = lab a y m k := by
  intro m
  induction m with
  | zero => exact fun _ => rfl
  | succ m ih =>
    intro hd
    by_cases hw : Walks a y k m
    · have := hd m (by omega) hw
      rw [pos_walk hw (by omega), lab_walk hw, min_eq_right (by omega)]
    · rw [pos_stay (fun h' => hw h'.1), lab_stay hw]
      exact ih (fun i hi => hd i (by omega))

/-- A walk that starts at the present time does not change the cell yet. -/
theorem pos_start (h : Timetable n N S a s y) {k m t : ℕ} (hm : m < N) (ht : t ≤ s m) :
    pos a s y t (m + 1) k = pos a s y t m k := by
  by_cases hw : Walks a y k m ∧ s m ≤ t
  · obtain ⟨hw, h'⟩ := hw
    have e : t = s m := le_antisymm ht h'
    rw [pos_walk hw h', h.pos_done m (fun i hi hwi => e ▸ h.chain hwi m hi hm hw), hw.2, e]
    simp
  · exact pos_stay hw

/-- A module whose walks among the first `M` rounds have ended rests at its label, when the other
rounds have not yet started. -/
theorem pos_rest (h : Timetable n N S a s y) {k t M : ℕ} (hM : M ≤ N)
    (hd : ∀ i < M, Walks a y k i → s i + (a i).len ≤ t) (hl : ∀ i, M ≤ i → i < N → t ≤ s i) :
    pos a s y t N k = lab a y M k := by
  have key : ∀ m, M ≤ m → m ≤ N → pos a s y t m k = lab a y M k := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact fun _ => h.pos_done M hd
    | succ m hm ih =>
      intro hmN
      rw [h.pos_start (by omega) (hl m hm (by omega))]
      exact ih (by omega)
  exact key N hM le_rfl

/-- During its walk a module is on the walk. -/
theorem pos_active (h : Timetable n N S a s y) {k i t : ℕ} (hi : i < N) (hw : Walks a y k i)
    (h1 : s i ≤ t) (h2 : t ≤ s i + (a i).len) : pos a s y t N k = (a i).c (t - s i) := by
  have key : ∀ m, i + 1 ≤ m → m ≤ N → pos a s y t m k = (a i).c (t - s i) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _
      rw [pos_walk hw h1, min_eq_left (by omega)]
    | succ m hm ih =>
      intro hmN
      by_cases hwm : Walks a y k m
      · have := h.chain hw m (by omega) (by omega) hwm
        rw [h.pos_start (by omega) (by omega)]
        exact ih (by omega)
      · rw [pos_stay (fun h' => hwm h'.1)]
        exact ih (by omega)
  exact key N hi le_rfl

/-- All walks of `k` among the first `M` rounds have ended at time `t`. -/
def Done (_ : Timetable n N S a s y) (M t k : ℕ) : Prop :=
  ∀ i < M, Walks a y k i → s i + (a i).len ≤ t

/-- A module on a walk under way has the end of this walk as its label. -/
theorem lab_active (h : Timetable n N S a s y) {k i t M : ℕ} (hM : M ≤ N)
    (hst : ∀ i < M, s i ≤ t) (hi : i < M) (hw : Walks a y k i) (h2 : t < s i + (a i).len) :
    lab a y M k = (a i).c (a i).len := by
  rcases lab_first a y k (show i + 1 ≤ M from hi) with ⟨h3, -⟩ | ⟨r, h3, h4, h5, -⟩
  · rw [h3, lab_walk hw]
  · have := h.chain hw r (by omega) (by omega) h5
    have := hst r h4
    omega

/-- A support cell of a move at time `t` is held by a module at rest. -/
theorem supp_static (h : Timetable n N S a s y) {i t M : ℕ} (hM : M ≤ N)
    (hst : ∀ i < M, s i ≤ t) (hi : i < M) (h2 : t < s i + (a i).len) {p : Cell}
    (hp : p ∈ (a i).supp (t - s i)) : ∃ k < n, h.Done M t k ∧ lab a y M k = p := by
  have h1 := hst i hi
  have hj : t - s i < (a i).len := by omega
  have hpS := (h.legal (by omega) hj).2.2.1 hp
  obtain ⟨hpS, hp0⟩ := hpS
  rw [← (h.labels i (by omega)).1] at hpS
  obtain ⟨k, hk, hkp⟩ := hpS
  -- the walks before round `i` have ended
  have hbefore : ∀ q < i, Walks a y k q → s q + (a q).len ≤ t := by
    rcases lab_last a y k (Nat.zero_le i) with ⟨-, h3⟩ | ⟨r, -, h4, h5, h6, h7⟩
    · exact fun q hq hw => absurd hw (h3 q (Nat.zero_le _) hq)
    · have hlen := h5.1
      have hc : s r + ((a r).len - 1) < s i + (t - s i) :=
        h.sep i (by omega) r h4 _ (by omega) _ hj
          (Or.inl ⟨p, by rw [← hkp, h6]; exact (a r).swept_last hlen, Or.inr hp⟩)
      intro q hq hw
      rcases lt_trichotomy q r with h8 | rfl | h8
      · have := h.chain hw r h8 (by omega) h5
        omega
      · omega
      · exact absurd hw (h7 q h8 hq)
  -- no walk after round `i` has started
  rcases lab_first a y k hi.le with ⟨h3, h4⟩ | ⟨r, h3, h4, h5, h6⟩
  · refine ⟨k, hk, fun q hq hw => ?_, h3.trans hkp⟩
    by_cases hqi : q < i
    · exact hbefore q hqi hw
    · exact absurd hw (h4 q (by omega) hq)
  · exfalso
    have hpr : p = (a r).c 0 := hkp.symm.trans h6
    rcases Nat.eq_or_lt_of_le h3 with rfl | h3
    · exact hp0 hpr
    · have hc : s i + (t - s i) < s r + 0 :=
        h.sep r (by omega) i h3 _ hj 0 h5.1
          (Or.inr ⟨p, hp, by rw [hpr]; exact (a r).swept_start 0⟩)
      have := hst r h4
      omega

/-- No module at rest is in a cell swept by a move at time `t`. -/
theorem swept_free (h : Timetable n N S a s y) {i t M : ℕ} (hM : M ≤ N)
    (hst : ∀ i < M, s i ≤ t) (hi : i < M) (h2 : t < s i + (a i).len) {k : ℕ} (hk : k < n)
    (hd : h.Done M t k) : lab a y M k ∉ (a i).swept (t - s i) := by
  intro hq
  have h1 := hst i hi
  have hj : t - s i < (a i).len := by omega
  rcases lab_last a y k hi.le with ⟨h3, h4⟩ | ⟨r, h3, h4, h5, h6, -⟩
  · refine Set.disjoint_left.1 (h.legal (by omega) hj).2.2.2 hq ⟨?_, fun e => ?_⟩
    · rw [h3, ← (h.labels i (by omega)).1]
      exact ⟨k, hk, rfl⟩
    · exact h4 i le_rfl hi ⟨by omega, h3.symm.trans e⟩
  · have hdr := hd r h4 h5
    have hlen := h5.1
    rcases Nat.eq_or_lt_of_le h3 with rfl | h3
    · omega
    · have hc : s i + (t - s i) < s r + ((a r).len - 1) :=
        h.sep r (by omega) i h3 _ hj _ (by omega)
          (Or.inl ⟨_, hq, Or.inl (by rw [h6]; exact (a r).swept_last hlen)⟩)
      omega

/-- Two different modules on walks under way sweep disjoint cells. -/
theorem swept_disjoint (h : Timetable n N S a s y) {i i' t k k' : ℕ} (hi : i < N) (hi' : i' < N)
    (hk : k < n) (hk' : k' < n) (hne : k ≠ k') (hw : Walks a y k i) (hw' : Walks a y k' i')
    (h1 : s i ≤ t) (h1' : s i' ≤ t) (h2 : t < s i + (a i).len) (h2' : t < s i' + (a i').len) :
    Disjoint ((a i).swept (t - s i)) ((a i').swept (t - s i')) := by
  rw [Set.disjoint_left]
  intro q hq hq'
  rcases lt_trichotomy i i' with h3 | rfl | h3
  · have := h.sep i' hi' i h3 (t - s i) (by omega) (t - s i') (by omega)
      (Or.inl ⟨q, hq, Or.inl hq'⟩)
    omega
  · exact hne ((h.labels i hi.le).2 hk hk' (hw.2.trans hw'.2.symm))
  · have := h.sep i hi i' h3 (t - s i') (by omega) (t - s i) (by omega)
      (Or.inl ⟨q, hq', Or.inl hq⟩)
    omega

/-- At time `t`, after the start of `M` rounds, a module rests at its label or is on a walk under way. -/
theorem cases (h : Timetable n N S a s y) {t M : ℕ} (hM : M ≤ N) (hst : ∀ i < M, s i ≤ t)
    (hl : ∀ i, M ≤ i → i < N → t < s i) (k : ℕ) :
    (h.Done M t k ∧ pos a s y t N k = lab a y M k ∧ pos a s y (t + 1) N k = lab a y M k) ∨
      ∃ i < M, Walks a y k i ∧ t < s i + (a i).len ∧ pos a s y t N k = (a i).c (t - s i) ∧
        pos a s y (t + 1) N k = (a i).c (t - s i + 1) := by
  by_cases hd : h.Done M t k
  · exact Or.inl ⟨hd, h.pos_rest hM hd (fun i h1 h2 => (hl i h1 h2).le),
      h.pos_rest hM (fun i hi hw => (hd i hi hw).trans (Nat.le_succ t)) hl⟩
  · right
    unfold Done at hd
    push Not at hd
    obtain ⟨i, hi, hw, h2⟩ := hd
    have h1 := hst i hi
    refine ⟨i, hi, hw, h2, h.pos_active (by omega) hw h1 h2.le, ?_⟩
    rw [h.pos_active (by omega) hw (by omega) h2]
    exact congrArg _ (by omega)

/-- The static cells are the labels of the modules at rest. -/
theorem mem_static (h : Timetable n N S a s y) {t M : ℕ} (hM : M ≤ N) (hst : ∀ i < M, s i ≤ t)
    (hl : ∀ i, M ≤ i → i < N → t < s i) (p : Cell) :
    p ∈ staticAt n (fun k t => pos a s y t N k) t ↔ ∃ k < n, h.Done M t k ∧ lab a y M k = p := by
  constructor
  · rintro ⟨k, ⟨hk, hs⟩, rfl⟩
    rcases h.cases hM hst hl k with ⟨hd, h1, -⟩ | ⟨i, hi, -, h2, h3, h4⟩
    · exact ⟨k, hk, hd, h1.symm⟩
    · have h1 := hst i hi
      exact absurd (h4.symm.trans (hs.trans h3))
        (h.legal (show i < N by omega) (show t - s i < (a i).len by omega)).ne
  · rintro ⟨k, hk, hd, rfl⟩
    rcases h.cases hM hst hl k with ⟨-, h1, h2⟩ | ⟨i, hi, hw, h2, -, -⟩
    · exact ⟨k, ⟨hk, h2.trans h1.symm⟩, h1⟩
    · have := hd i hi hw
      omega

/-- The static cells are the shape after the started rounds, without the ends of the walks under
way. -/
theorem static_eq (h : Timetable n N S a s y) {t M : ℕ} (hM : M ≤ N) (hst : ∀ i < M, s i ≤ t)
    (hl : ∀ i, M ≤ i → i < N → t < s i) :
    staticAt n (fun k t => pos a s y t N k) t =
      S M \ {p | ∃ i < M, p = (a i).c (a i).len ∧ t < s i + (a i).len} := by
  obtain ⟨him, hin⟩ := h.labels M hM
  ext p
  rw [h.mem_static hM hst hl]
  constructor
  · rintro ⟨k, hk, hd, rfl⟩
    refine ⟨by rw [← him]; exact ⟨k, hk, rfl⟩, ?_⟩
    rintro ⟨i, hi, he, h2⟩
    have h1 := hst i hi
    have hlen : 0 < (a i).len := by omega
    have h0 := ((h.plan i (by omega)).2 hlen).1
    rw [← (h.labels i (by omega)).1] at h0
    obtain ⟨k', hk', hkc⟩ := h0
    have hw : Walks a y k' i := ⟨hlen, hkc⟩
    have hkk : k = k' := hin hk hk' (he.trans (h.lab_active hM hst hi hw h2).symm)
    subst hkk
    have := hd i hi hw
    omega
  · rintro ⟨hp, hn⟩
    rw [← him] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    refine ⟨k, hk, fun i hi hw => ?_, rfl⟩
    by_contra h2
    exact hn ⟨i, hi, h.lab_active hM hst hi hw (by omega), by omega⟩

/-- **Every time is a good step**, when the static cells are connected. -/
theorem goodStep (h : Timetable n N S a s y) {t M : ℕ} (hM : M ≤ N) (hst : ∀ i < M, s i ≤ t)
    (hl : ∀ i, M ≤ i → i < N → t < s i)
    (hc : ConnectedShape (S M \ {p | ∃ i < M, p = (a i).c (a i).len ∧ t < s i + (a i).len})) :
    GoodStep n (fun k t => pos a s y t N k) t := by
  have hmem := h.mem_static hM hst hl
  have hsupp : ∀ i < M, t < s i + (a i).len →
      (a i).supp (t - s i) ⊆ staticAt n (fun k t => pos a s y t N k) t :=
    fun i hi h2 p hp => (hmem p).2 (h.supp_static hM hst hi h2 hp)
  have hfree : ∀ i < M, t < s i + (a i).len → ∀ q ∈ (a i).swept (t - s i),
      q ∉ staticAt n (fun k t => pos a s y t N k) t := by
    intro i hi h2 q hq hqs
    obtain ⟨k, hk, hd, rfl⟩ := (hmem q).1 hqs
    exact h.swept_free hM hst hi h2 hk hd hq
  have hleg : ∀ i < M, t < s i + (a i).len →
      LegalMv (S i \ {(a i).c 0}) ((a i).c (t - s i)) ((a i).c (t - s i + 1)) ((a i).d (t - s i)) :=
    fun i hi h2 => h.legal (by omega) (by have := hst i hi; omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk k' hk' e
    by_contra hne
    simp only at e
    rcases h.cases hM hst hl k with ⟨hd, h1, -⟩ | ⟨i, hi, hw, h2, h3, -⟩ <;>
      rcases h.cases hM hst hl k' with ⟨hd', h1', -⟩ | ⟨i', hi', hw', h2', h3', -⟩
    · exact hne ((h.labels M hM).2 hk hk' (h1.symm.trans (e.trans h1')))
    · refine h.swept_free hM hst hi' h2' hk hd ?_
      rw [← h1, e, h3']
      exact (a i').swept_start _
    · refine h.swept_free hM hst hi h2 hk' hd' ?_
      rw [← h1', ← e, h3]
      exact (a i).swept_start _
    · refine Set.disjoint_left.1 (h.swept_disjoint (by omega) (by omega) hk hk' hne hw hw'
        (hst i hi) (hst i' hi') h2 h2') ((a i).swept_start _) ?_
      rw [← h3, e, h3']
      exact (a i').swept_start _
  · intro k hk hm
    simp only at hm ⊢
    rcases h.cases hM hst hl k with ⟨-, h1, h1'⟩ | ⟨i, hi, -, h2, h3, h4⟩
    · exact absurd (h1'.trans h1.symm) hm
    · rw [h3, h4]
      exact (hleg i hi h2).move (hsupp i hi h2) (hfree i hi h2)
  · intro k hk k' hk' hne hm hm'
    simp only at hm hm' ⊢
    rcases h.cases hM hst hl k with ⟨-, h1, h1'⟩ | ⟨i, hi, hw, h2, h3, h4⟩
    · exact absurd (h1'.trans h1.symm) hm
    rcases h.cases hM hst hl k' with ⟨-, h1, h1'⟩ | ⟨i', hi', hw', h2', h3', h4'⟩
    · exact absurd (h1'.trans h1.symm) hm'
    rw [h3, h4, h3', h4']
    exact (h.swept_disjoint (by omega) (by omega) hk hk' hne hw hw' (hst i hi) (hst i' hi') h2
      h2').mono ((hleg i hi h2).sweep_subset (hsupp i hi h2))
        ((hleg i' hi' h2').sweep_subset (hsupp i' hi' h2'))
  · rw [h.static_eq hM hst hl]
    exact hc

end Timetable

/-- The cells of a finite set, numbered from `0`. -/
theorem exists_labelling {F : Set Cell} (hF : F.Finite) :
    ∃ y : ℕ → Cell, y '' Set.Iio F.ncard = F ∧ Set.InjOn y (Set.Iio F.ncard) := by
  classical
  have hcard : hF.toFinset.card = F.ncard := (Set.ncard_eq_toFinset_card F hF).symm
  let e := hF.toFinset.equivFinOfCardEq hcard
  refine ⟨fun k => if hk : k < F.ncard then (e.symm ⟨k, hk⟩).1 else 0, ?_, ?_⟩
  · ext c
    constructor
    · rintro ⟨k, hk, rfl⟩
      have hk' : k < F.ncard := hk
      simp only [hk', dite_eq_left]
      exact hF.mem_toFinset.1 (e.symm ⟨k, hk'⟩).2
    · intro hc
      have hlt := (e ⟨c, hF.mem_toFinset.2 hc⟩).2
      exact ⟨(e ⟨c, hF.mem_toFinset.2 hc⟩).1, hlt, by simp⟩
  · intro k hk k' hk' he
    have h1 : k < F.ncard := hk
    have h2 : k' < F.ncard := hk'
    simp only [h1, h2, dite_eq_left] at he
    exact congrArg Fin.val (e.symm.injective (Subtype.ext he))

/-- At every time a number `M ≤ N` of rounds has started. -/
theorem exists_started {s : ℕ → ℕ} (hs : StrictMono s) (N t : ℕ) :
    ∃ M ≤ N, (∀ i < M, s i ≤ t) ∧ ∀ i, M ≤ i → i < N → t < s i := by
  induction N with
  | zero => exact ⟨0, le_rfl, fun i hi => absurd hi (by omega), fun i _ hi => absurd hi (by omega)⟩
  | succ N ih =>
    by_cases h : s N ≤ t
    · exact ⟨N + 1, le_rfl, fun i hi => (hs.monotone (by omega : i ≤ N)).trans h,
        fun i h1 h2 => absurd h2 (by omega)⟩
    · obtain ⟨M, hM, h1, h2⟩ := ih
      refine ⟨M, by omega, h1, fun i h3 h4 => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h4 with h5 | rfl
      · exact h2 i h3 h5
      · omega

/-- **O1 of hub task #7004**: a sequential plan with a timetable that separates conflicting moves and
keeps the resting modules connected is a good run. -/
theorem scheduleSound : ScheduleSound := by
  intro N S a s T hfin hconn hplan h0 hmono hsep hset hT
  obtain ⟨y, himg, hinj⟩ := exists_labelling hfin
  have h : Timetable (S 0).ncard N S a s y := ⟨hplan, hsep, hmono, himg, hinj⟩
  have hs : StrictMono s := strictMono_nat_of_lt_succ hmono
  have hgood : ∀ t, GoodStep (S 0).ncard (fun k t => pos a s y t N k) t := by
    intro t
    obtain ⟨M, hM, h1, h2⟩ := exists_started hs N t
    refine h.goodStep hM h1 h2 ?_
    rcases Nat.eq_zero_or_pos M with rfl | hpos
    · have e : {p : Cell | ∃ i < 0, p = (a i).c (a i).len ∧ t < s i + (a i).len} = ∅ := by
        ext p
        simp
      rw [e, Set.sdiff_empty]
      exact hconn
    · obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
      have := hset m (by omega) t (h1 m (by omega)) (fun hm => h2 (m + 1) le_rfl hm)
      simpa only [Nat.lt_succ_iff] using this
  refine ⟨fun k t => pos a s y t N k, ?_, ?_, fun t _ => (hgood t).1, fun t _ => hgood t⟩
  · refine Eq.trans ?_ himg
    refine Set.image_congr fun k _ => ?_
    exact h.pos_rest (Nat.zero_le N) (fun i hi => absurd hi (by omega)) (fun i _ _ => Nat.zero_le _)
  · rw [← (h.labels N le_rfl).1]
    refine Set.image_congr fun k _ => ?_
    exact h.pos_done N (fun i hi _ => hT i hi)

end MobilityMatters.Survey.CentralisedTransformations.SlidingParallel.CompactDesign

module

public import MobilityMatters.Survey.Separation.Async.ThreeEarly
public import MobilityMatters.Survey.Separation.Shared.PosOfCompletes

@[expose] public section

/-!
# Third revision for `separation/async`: teams of at most four robots (P6)

Hub task 6966.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots",
Theorem 2 with its algorithm and proof, pp. 186-189 (small teams: p. 189).  **The program is our own third
revision** (`Async/RevisedThree.lean`, task 6925), never the printed one; for `n = 4` and two colours its rule is
`Four`, a repair of p. 189.  No survey row is booked.

## Status

| source | Lean | status |
|---|---|---|
| P6 (ours; p. 189), at most four robots, every colouring, every start | `p6_small : P6_small` | PROVED, no hypothesis; constant `6` |
| the same bound for at most four robots, or one colour and any number of robots | `time_small` | PROVED, no hypothesis besides `0 < δ` |
| distinct abscissae within `n` epochs, also for one colour (ours) | `exists_distinct_small` | PROVED, for a start that is not one colour on one column |
| the rules with distinct abscissae: only vertical moves, to one height per colour | `small_rule` | PROVED |

One robot alone is not a world of the model: every colour is on at least two robots (p. 184).

## The argument

`Two.Loose` holds for ever (`loose_all`, task 6964), so robots do not meet and the order of the abscissae is kept.

1. One colour on one column at the start: nobody ever moves (`frozen`).
2. Otherwise, in an epoch that begins with a shared column, the lowest robot of it leaves it, and no robot
   returns.  So the abscissae are distinct at some time within `n` epochs, and they stay distinct.
3. Then every destination is vertical (`small_rule`): for the first colour the height `R`, the greatest one of
   this colour, and for the second colour `R` minus the width.  `R` never changes (`Box`).  One epoch later no
   sideways target is left, so the width is constant, and every robot has one fixed goal height.
4. One epoch later no target is outdated.  From then on the distance of a target from the goal height does not
   grow, and it drops by the minimum move `δ` in every epoch.  It is at most `3 h + w`.

## Test before the proof: evidence only

A search in exact rational arithmetic over the rules for `n = 2, 3, 4`: 6672 starts on small grids (`n = 3, 4`) with
complete graphs of all schedules, for one finite set of stop points, 12 more cut off at 15000 states, and about
280000 random schedules (`n = 2, 3, 4`).  No meeting, stuck state or cycle.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

/-! ## The rules for small teams, or for one colour -/

section rules

variable {n m : ℕ} {S p g : Fin n → P} {col : Fin n → Fin m}

/-- Robot `i` has the first present colour. -/
def Lead (col : Fin n → Fin m) (i : Fin n) : Prop := ∀ j, col i ≤ col j

/-- The height to which the rules send robot `i` when the abscissae are distinct: the greatest height of the first
colour, lowered by the width for a robot of another colour. -/
def SmallAim (p : Fin n → P) (col : Fin n → Fin m) (i : Fin n) (y : ℝ) : Prop :=
  ∃ r, Lead col r ∧ (∀ j, Lead col j → p j 1 ≤ p r 1) ∧
    ((Lead col i ∧ y = p r 1) ∨ (¬ Lead col i ∧ ∃ a b, (∀ j k, |p j 0 - p k 0| ≤ |p a 0 - p b 0|) ∧
      y = p r 1 - |p a 0 - p b 0|))

theorem inj_of_not_shared (hx : ¬ SharedIn p) : Function.Injective fun i => p i 0 := fun a b hab => by
  by_contra hne; exact hx ⟨a, b, hne, hab⟩

/-- **The rules with distinct abscissae** for at most four robots, or one colour. -/
theorem small_rule {i : Fin n} {O : Seen m} (hv : Two.ViewOf p col i O) (hsc : Scene (p i) (col i) O)
    (hc : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hs : n ≤ 4 ∨ ∀ a b, col a = col b) (hx : ¬ SharedIn p)
    {σ : ℝ} {D : P} (h : Step σ (p i) O D) : D 0 = p i 0 ∧ SmallAim p col i (D 1) := by
  have hpos : ∀ q, q ∈ pos (p i) O ↔ ∃ j, p j = q := fun q => by rw [hv.pos_eq]; simp
  by_cases hK : ∀ a b, col a = col b
  · have hL : ∀ j, Lead col j := fun j k => (hK j k).le
    rcases h with ⟨⟨-, hrc⟩, e⟩ | ⟨-, ⟨hsh, -⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩⟩
    · rcases hrc with hrow | hcol
      · have := hv.row.1 hrow
        rw [e]
        exact ⟨rfl, i, hL i, fun j _ => (this j i).le, .inl ⟨hL i, rfl⟩⟩
      · obtain ⟨j, hj, -⟩ := hc i
        exact absurd ⟨j, i, hj, hcol _ ((hv.mem _).2 ⟨j, hj, rfl⟩)⟩ hx
    · exact absurd (hv.shared.1 hsh) hx
    · obtain ⟨d0, ⟨q, hq, hq1⟩, hle⟩ := h
      obtain ⟨k, rfl⟩ := (hpos q).1 hq
      exact ⟨d0, k, hL k, fun j _ => by rw [← hq1]; exact hle _ ((hpos _).2 ⟨j, rfl⟩), .inl ⟨hL i, hq1⟩⟩
    · exact absurd (hv.pal_iff.2 hK) h
  · have hK' : ¬ (pal O).card ≤ 1 := fun h' => hK (hv.pal_iff.1 h')
    have h3 : O.card = 3 := by
      have := hsc.three_le hK'
      have := hv.card
      rcases hs with hs | hs
      · omega
      · exact absurd hs hK
    rcases h with ⟨⟨h', -⟩, -⟩ | ⟨-, ⟨hsh, -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, ⟨-, h⟩ | ⟨h', -⟩⟩⟩⟩
    · exact absurd h' hK'
    · exact absurd (hv.shared.1 hsh) hx
    · exact absurd h' hK'
    swap
    · exact absurd h3 h'
    obtain ⟨d0, c, ⟨q, hq, hqc, huniq⟩, r, hr, hfirst, hmax, hsel⟩ := h
    have hown : c = col i := by
      by_contra hne
      obtain ⟨j, hj, rfl⟩ := (hv.mem _).1 hq
      obtain ⟨k, hkj, hk⟩ := hc j
      have hkc : col k = c := hk.trans hqc
      have hki : k ≠ i := fun e => hne (by rw [← hkc, e])
      have := huniq _ ((hv.mem _).2 ⟨k, hki, rfl⟩) hkc
      exact hkj (inj_of_not_shared hx (congrArg (fun q : P => q 0) this))
    subst hown
    have hall : ∀ q, q ∈ insert (p i, col i) O ↔ ∃ j, q = (p j, col j) := fun q => by
      rw [Finset.mem_insert, hv.mem]
      constructor
      · rintro (rfl | ⟨j, -, e⟩)
        · exact ⟨i, rfl⟩
        · exact ⟨j, e⟩
      · rintro ⟨j, e⟩
        by_cases hj : j = i
        · left; rw [e, hj]
        · exact .inr ⟨j, hj, e⟩
    have hF : ∀ j, First (pal O) (col j) ↔ Lead col j := fun j => by
      constructor
      · intro h k
        by_cases hk : k = i
        · obtain ⟨k', hk', e⟩ := hc i
          rw [hk, ← e]
          exact h _ (Finset.mem_image.2 ⟨_, (hv.mem _).2 ⟨k', hk', rfl⟩, rfl⟩)
        · exact h _ (Finset.mem_image.2 ⟨_, (hv.mem _).2 ⟨k, hk, rfl⟩, rfl⟩)
      · intro h c' hc'
        obtain ⟨q', hq', rfl⟩ := Finset.mem_image.1 hc'
        obtain ⟨k, -, rfl⟩ := (hv.mem _).1 hq'
        exact h k
    obtain ⟨r, rfl⟩ := (hall _).1 hr
    refine ⟨d0, r, (hF r).1 hfirst, fun j hj => hmax _ ((hall _).2 ⟨j, rfl⟩) ((hF j).2 hj), ?_⟩
    rcases hsel with ⟨h, e⟩ | ⟨h, a, ha, b, hb, hw, e⟩
    · exact .inl ⟨(hF i).1 h, e⟩
    · obtain ⟨a, rfl⟩ := (hpos _).1 ha
      obtain ⟨b, rfl⟩ := (hpos _).1 hb
      exact .inr ⟨fun h' => h ((hF i).2 h'), a, b,
        fun j k => hw _ ((hpos _).2 ⟨j, rfl⟩) _ ((hpos _).2 ⟨k, rfl⟩), e⟩

/-- The rules with a shared column: stay, or rule A. -/
theorem shared_rule {i : Fin n} {O : Seen m} (hv : Two.ViewOf p col i O) (hx : SharedIn p) {σ : ℝ} {D : P}
    (h : Step σ (p i) O D) :
    (D = p i ∧ (pal O).card ≤ 1 ∧ (AllRow (p i) O ∨ AllCol (p i) O)) ∨ Spread σ (p i) O D := by
  rcases h with ⟨h, e⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
  · exact .inl ⟨e, h⟩
  · exact .inr h
  · exact absurd (hv.shared.2 hx) h

/-! ### At most two colours -/

/-- In a team of at most four robots all robots that do not have the first colour have one colour. -/
theorem second_colour (hc : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hs : n ≤ 4 ∨ ∀ a b, col a = col b)
    {i j : Fin n} (hi : ¬ Lead col i) (hj : ¬ Lead col j) : col i = col j := by
  rcases hs with hs | hs
  swap
  · exact hs i j
  by_contra hne
  have : Nonempty (Fin n) := ⟨i⟩
  obtain ⟨k, hk⟩ := Finite.exists_min col
  obtain ⟨k', hkk, ek⟩ := hc k
  obtain ⟨i', hii, ei⟩ := hc i
  have ki : col k ≠ col i := fun e => hi fun a => e ▸ hk a
  have kj : col k ≠ col j := fun e => hj fun a => e ▸ hk a
  have ne : ∀ {a b : Fin n}, col a ≠ col b → a ≠ b := fun h e => h (congrArg col e)
  have hnd : [k, k', i, i', j].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true]
    exact ⟨⟨hkk.symm, ne ki, ne (by rwa [ei]), ne kj⟩, ⟨ne (by rwa [ek]), ne (by rwa [ek, ei]),
      ne (by rwa [ek])⟩, ⟨hii.symm, ne hne⟩, ne (by rwa [ei])⟩
  have := hnd.length_le_card
  simp only [List.length_cons, List.length_nil, Fintype.card_fin] at this
  omega

/-- Classes on distinct parallel lines are separated, whatever the absent colours are. -/
theorem separated_of_levels {a : Fin 2 → ℝ} {L : Fin n → ℝ} (hL : ∀ i, p i ∈ Survey.Separation.Line a (L i))
    (hcol : ∀ i j, L i = L j ↔ col i = col j) : SeparatedAt col (ParallelLines a) p := by
  obtain ⟨M, hM⟩ := (Set.finite_range L).bddAbove
  have hM : ∀ i, L i ≤ M := fun i => hM ⟨i, rfl⟩
  let f : Fin m → ℝ := fun c => if h : ∃ i, col i = c then L h.choose else M + 1 + (c : ℕ)
  have f1 : ∀ i, f (col i) = L i := fun i => by
    have h : ∃ j, col j = col i := ⟨i, rfl⟩
    simp only [f, h, dite_true]
    exact (hcol _ _).2 h.choose_spec
  have f2 : ∀ c, (¬ ∃ i, col i = c) → f c = M + 1 + (c : ℕ) := fun c h => by simp only [f, h, dite_false]
  refine ⟨0, fun c => Survey.Separation.Line a (f c), fun c => ⟨_, rfl⟩, fun c c' hne => parallelLines_disjoint fun e => ?_,
    fun i => ?_⟩
  swap
  · show p i ∈ Survey.Separation.Line a (f (col i))
    rw [f1]; exact hL i
  by_cases h : ∃ i, col i = c <;> by_cases h' : ∃ i, col i = c'
  · obtain ⟨i, rfl⟩ := h
    obtain ⟨j, rfl⟩ := h'
    rw [f1, f1] at e
    exact hne ((hcol i j).1 e)
  · obtain ⟨i, rfl⟩ := h
    rw [f1, f2 c' h'] at e
    have := hM i
    have : (0 : ℝ) ≤ ((c' : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · obtain ⟨i, rfl⟩ := h'
    rw [f1, f2 c h] at e
    have := hM i
    have : (0 : ℝ) ≤ ((c : ℕ) : ℝ) := Nat.cast_nonneg _
    linarith
  · rw [f2 c h, f2 c' h'] at e
    exact hne (Fin.ext (by exact_mod_cast (add_left_cancel e)))

/-! ### The box of all places and targets -/

theorem mix {lo hi a b β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (ha : lo ≤ a ∧ a ≤ hi) (hb : lo ≤ b ∧ b ≤ hi) :
    lo ≤ a + β * (b - a) ∧ a + β * (b - a) ≤ hi := by
  have a1 := mul_nonneg h0 (sub_nonneg.2 hb.1)
  have a2 := mul_nonneg h0 (sub_nonneg.2 hb.2)
  have b1 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ha.1)
  have b2 := mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 ha.2)
  constructor <;> nlinarith

theorem update_all {f : Fin n → P} {i : Fin n} {v : P} {F : Fin n → P → Prop} (h : ∀ j, F j (f j))
    (hv : F i v) (j : Fin n) : F j (Function.update f i v j) := by
  by_cases hj : j = i
  · subst hj; rwa [Function.update_self]
  · rw [Function.update_of_ne hj]; exact h j

/-- **Where places and targets are**, for a start in `[x0, x1] × [y0, y1]`, and the constant greatest height `R`
of the first colour. -/
structure Box (col : Fin n → Fin m) (x0 x1 y0 y1 R : ℝ) (p g : Fin n → P) : Prop where
  px : ∀ i, x0 - (y1 - y0) ≤ p i 0 ∧ p i 0 ≤ x1 + (y1 - y0)
  gx : ∀ i, x0 - (y1 - y0) ≤ g i 0 ∧ g i 0 ≤ x1 + (y1 - y0)
  py : ∀ i, y0 - (x1 - x0) - 2 * (y1 - y0) ≤ p i 1 ∧ p i 1 ≤ y1
  gy : ∀ i, y0 - (x1 - x0) - 2 * (y1 - y0) ≤ g i 1 ∧ g i 1 ≤ y1
  le : ∀ i, Lead col i → p i 1 ≤ R ∧ g i 1 ≤ R
  top : ∃ k, Lead col k ∧ p k 1 = R ∧ g k 1 = R

namespace Box

variable {x0 x1 y0 y1 R : ℝ}

theorem move (h : Box col x0 x1 y0 y1 R p g) {i : Fin n} {q : P} (hq : q ∈ segment ℝ (p i) (g i)) :
    Box col x0 x1 y0 y1 R (Function.update p i q) g := by
  obtain ⟨b, b0, b1, hb⟩ := Two.Pre.seg hq
  refine ⟨update_all (F := fun _ v => _ ≤ v 0 ∧ v 0 ≤ _) h.px (by rw [hb]; exact mix b0 b1 (h.px i) (h.gx i)),
    h.gx,
    update_all (F := fun _ v => _ ≤ v 1 ∧ v 1 ≤ _) h.py (by rw [hb]; exact mix b0 b1 (h.py i) (h.gy i)),
    h.gy, fun j hj => ⟨?_, (h.le j hj).2⟩, ?_⟩
  · refine update_all (F := fun j v => Lead col j → v 1 ≤ R) (fun j hj => (h.le j hj).1) (fun hi => ?_) j hj
    rw [hb]
    exact (mix (lo := min (p i 1) (g i 1)) b0 b1 ⟨min_le_left _ _, (h.le i hi).1⟩
      ⟨min_le_right _ _, (h.le i hi).2⟩).2
  · obtain ⟨k, hk, e1, e2⟩ := h.top
    refine ⟨k, hk, ?_, e2⟩
    by_cases hki : k = i
    · subst hki; rw [Function.update_self, hb, e1, e2]; ring
    · rw [Function.update_of_ne hki]; exact e1

theorem look (h : Box col x0 x1 y0 y1 R p g) {i : Fin n} {z D : P} {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1)
    (hz : ∀ k, z k = p i k + β * (D k - p i k))
    (h0 : x0 - (y1 - y0) ≤ D 0 ∧ D 0 ≤ x1 + (y1 - y0))
    (h1 : y0 - (x1 - x0) - 2 * (y1 - y0) ≤ D 1 ∧ D 1 ≤ y1) (hl : Lead col i → D 1 ≤ R)
    (ht : Lead col i → p i 1 = R → D 1 = R) : Box col x0 x1 y0 y1 R p (Function.update g i z) := by
  refine ⟨h.px,
    update_all (F := fun _ v => _ ≤ v 0 ∧ v 0 ≤ _) h.gx (by rw [hz]; exact mix b0 b1 (h.px i) h0), h.py,
    update_all (F := fun _ v => _ ≤ v 1 ∧ v 1 ≤ _) h.gy (by rw [hz]; exact mix b0 b1 (h.py i) h1),
    fun j hj => ⟨(h.le j hj).1, ?_⟩, ?_⟩
  · refine update_all (F := fun j v => Lead col j → v 1 ≤ R) (fun j hj => (h.le j hj).2) (fun hi => ?_) j hj
    rw [hz]
    exact (mix (lo := min (p i 1) (D 1)) b0 b1 ⟨min_le_left _ _, (h.le i hi).1⟩ ⟨min_le_right _ _, hl hi⟩).2
  · obtain ⟨k, hk, e1, e2⟩ := h.top
    refine ⟨k, hk, e1, ?_⟩
    by_cases hki : k = i
    · subst hki; rw [Function.update_self, hz, ht hk e1, e1]; ring
    · rw [Function.update_of_ne hki]; exact e2

/-- The greatest height of the first colour is `R`. -/
theorem lead_max (h : Box col x0 x1 y0 y1 R p g) {r : Fin n} (hr : Lead col r)
    (hm : ∀ j, Lead col j → p j 1 ≤ p r 1) : p r 1 = R := by
  obtain ⟨k, hk, e, -⟩ := h.top
  exact le_antisymm (h.le r hr).1 (e ▸ hm k hk)

theorem width_le (h : Box col x0 x1 y0 y1 R p g) (a b : Fin n) :
    |p a 0 - p b 0| ≤ x1 - x0 + 2 * (y1 - y0) := by
  obtain ⟨a1, a2⟩ := h.px a
  obtain ⟨b1, b2⟩ := h.px b
  exact abs_le.2 ⟨by linarith, by linarith⟩

end Box

/-- Robots that share an abscissa stand on their starting column. -/
theorem loose_home (h : Two.Loose S p g) (hS : Function.Injective S) {i j : Fin n} (hne : i ≠ j)
    (hij : p i 0 = p j 0) : S i 0 = S j 0 ∧ p i 0 = S i 0 := by
  have := h.inv.home hS hne (by rw [Two.Pre.fl0, Two.Pre.fl0, hij])
  rwa [Two.Pre.fl0] at this

/-- Rule A stays in the box. -/
theorem spread_box {x0 x1 y0 y1 R : ℝ} (hb : Box col x0 x1 y0 y1 R p g) (h : Two.Loose S p g)
    (hS : Function.Injective S) (hs : SharedIn p) (hx : ∀ i, x0 ≤ S i 0 ∧ S i 0 ≤ x1)
    (hy : ∀ i, y0 ≤ S i 1 ∧ S i 1 ≤ y1) {i : Fin n} {O : Seen m} (hv : Two.ViewOf p col i O) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {D : P} (hD : Spread σ (p i) O D) :
    D 1 = p i 1 ∧ x0 - (y1 - y0) ≤ D 0 ∧ D 0 ≤ x1 + (y1 - y0) := by
  rcases hD with ⟨-, d1, hD⟩ | ⟨-, e⟩
  swap
  · rw [e]; exact ⟨rfl, hb.px i⟩
  refine ⟨d1, ?_⟩
  rcases hD with ⟨hc, q, hq, -, e⟩ | ⟨-, q, hq, -, -, e⟩
  · obtain ⟨j, hj, rfl⟩ := (hv.mem _).1 hq
    have h0 := (loose_home h hS (Ne.symm hj) (hc _ hq).symm).2
    have e' : D 0 = S i 0 + σ * (S j 1 - S i 1) := by
      rw [← (h.shared hs j).1, ← (h.shared hs i).1, ← h0]; linarith
    obtain ⟨a1, a2⟩ := hx i
    obtain ⟨b1, b2⟩ := hy i
    obtain ⟨c1, c2⟩ := hy j
    rw [e']
    rcases hσ with rfl | rfl <;> constructor <;> linarith
  · obtain ⟨j, hj, rfl⟩ := (hv.mem _).1 hq
    have := mix (β := 1 / 5) (by norm_num) (by norm_num) (hb.px i) (hb.px j)
    rw [show D 0 = p i 0 + 1 / 5 * (p j 0 - p i 0) by linarith]
    exact this

end rules

/-! ## Runs -/

section run

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk}

/-! ### *Look* and completion of one robot -/

theorem pos_of_looks {t : ℕ} {i : Fin w.1.n} (hl : r.Looks t i) : r.posAt (t + 1) = r.posAt t := by
  funext j
  show (((r.state t).run _ _ (r.adv t) (r.ev t)).conf j).1.1 = _
  rw [hl.1]
  simp only [EState.run, hl.2]
  rfl

/-- The target after a *Look*, with the minimum move. -/
theorem look_dest (hr : EAdmitted (axesAt δ) w.1 r) {t : ℕ} {i : Fin w.1.n}
    (hp : Function.Injective (r.posAt t)) (hl : r.Looks t i) :
    ∃ (σ : ℝ) (D : P) (O : Seen w.1.m), (σ = 1 ∨ σ = -1) ∧
      NonRigidMove δ (r.posAt t i) D (aimAt r (t + 1) i) ∧ Two.ViewOf (r.posAt t) w.1.col i O ∧
      Scene (r.posAt t i) (w.1.col i) O ∧ Step σ (r.posAt t i) O D := by
  have hF := hr.2.2.left t
  have e : aimAt r (t + 1) i = Two.stopBy program δ (r.adv t) (r.state t).seen i := by
    show Two.aimBy program ((r.state t).run _ _ (r.adv t) (r.ev t)) i = _
    rw [hl.1]
    simp [EState.run, hl.2, Two.aimBy]
  have e' : (r.state t).seen = fun j => (r.posAt t j, w.1.col j) := by
    funext j
    exact Prod.ext rfl (coloured_at hr t j).1
  rw [e'] at e
  set cfg : Fin w.1.n → P × Fin w.1.m := fun j => (r.posAt t j, w.1.col j) with hcfg
  have hmv := colouredSystem_move_nonRigid (axesAt δ) w.1.n w.1.m rfl (r.adv t) cfg i
    (program.dest w.1.m (ColouredView.ofSnapshot ((colouredSystem (axesAt δ) w.1.n w.1.m).look (r.adv t) cfg i)))
  rw [program_look δ (r.adv t) cfg i hF] at hmv
  have hσ : ((r.adv t).frames i).R 0 0 = 1 ∨ ((r.adv t).frames i).R 0 0 = -1 :=
    (AxisMap.ofFrame ((r.adv t).frames i) (hF i)).hε
  refine ⟨_, _, _, hσ, ?_, Two.viewOf hp w.2.2.2 i, scene_of_world w.2 hp i,
    worldDest_spec hσ (scene_of_world w.2 hp i)⟩
  rw [e]; exact hmv

theorem pos_of_completes {t : ℕ} {i : Fin w.1.n} (hi : r.Completes t i) :
    r.posAt (t + 1) i = aimAt r t i := by
  obtain ⟨y, hy, h⟩ := pos_of_completes_moving (r := r) hi
  have e : aimAt r t i = y := by
    show Two.aimBy program (r.state t) i = y
    unfold Two.aimBy; rw [hy]
  rw [e]; exact h

/-- What every *Look* brings about and every event keeps holds for all robots after one epoch. -/
theorem epoch_look {Q : ℕ → Fin w.1.n → Prop} {s u : ℕ} (hst : ∀ t ≥ s, ∀ i, Q t i → Q (t + 1) i)
    (hl : ∀ t ≥ s, ∀ i, r.Looks t i → Q (t + 1) i) (he : r.Epoch s u) (i : Fin w.1.n) : Q u i := by
  obtain ⟨a, b, h1, h2, h3, h4, -⟩ := he.2 i
  have : ∀ d, Q (a + 1 + d) i := fun d => by
    induction d with
    | zero => exact hl a h1 i h4
    | succ d ih => exact hst (a + 1 + d) (by omega) i ih
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show a + 1 ≤ u by omega)
  exact this d

section admitted

variable (hr : EAdmitted (axesAt δ) w.1 r) (hs : w.1.n ≤ 4 ∨ ∀ a b, w.1.col a = w.1.col b)

include hr hs

theorem inj_all (t : ℕ) : Function.Injective (r.posAt t) := (loose_all hr hs t).injective w.2.2.1

/-- One event, with the rules for small teams: a new target is that of rule A, or vertical, or the own place. -/
theorem small_event (t : ℕ) :
    (r.posAt (t + 1) = r.posAt t ∧ aimAt r (t + 1) = aimAt r t) ∨
      (∃ i, ∃ q ∈ segment ℝ (r.posAt t i) (aimAt r t i),
        r.posAt (t + 1) = Function.update (r.posAt t) i q ∧ aimAt r (t + 1) = aimAt r t) ∨
      ∃ i z, ∃ (σ : ℝ) (D : P) (β : ℝ) (O : Seen w.1.m), aimAt r t i = r.posAt t i ∧
        r.posAt (t + 1) = r.posAt t ∧ aimAt r (t + 1) = Function.update (aimAt r t) i z ∧
        Two.ViewOf (r.posAt t) w.1.col i O ∧ (σ = 1 ∨ σ = -1) ∧
        0 ≤ β ∧ β ≤ 1 ∧ (∀ k, z k = r.posAt t i k + β * (D k - r.posAt t i k)) ∧
        ((SharedIn (r.posAt t) ∧ (D = r.posAt t i ∨ Spread σ (r.posAt t i) O D)) ∨
          (¬ SharedIn (r.posAt t) ∧ D 0 = r.posAt t i 0 ∧ SmallAim (r.posAt t) w.1.col i (D 1))) := by
  rcases run_event hr (inj_all hr hs t) with h | h |
    ⟨i, z, σ, D, β, O, hi, hp, hg, hv, hsc, hσ, h0, h1, hz, hD⟩
  · exact .inl h
  · exact .inr (.inl h)
  refine .inr (.inr ⟨i, z, σ, D, β, O, hi, hp, hg, hv, hσ, h0, h1, hz, ?_⟩)
  by_cases hx : SharedIn (r.posAt t)
  · refine .inl ⟨hx, ?_⟩
    rcases shared_rule hv hx hD with h | h
    · exact .inl h.1
    · exact .inr h
  · exact .inr ⟨hx, small_rule hv hsc w.2.2.2 hs hx hD⟩

theorem box_all {x0 x1 y0 y1 : ℝ} {k0 : Fin w.1.n} (hx : ∀ i, x0 ≤ w.1.start i 0 ∧ w.1.start i 0 ≤ x1)
    (hy : ∀ i, y0 ≤ w.1.start i 1 ∧ w.1.start i 1 ≤ y1) (hk : Lead w.1.col k0)
    (hm : ∀ i, Lead w.1.col i → w.1.start i 1 ≤ w.1.start k0 1) :
    ∀ t, Box w.1.col x0 x1 y0 y1 (w.1.start k0 1) (r.posAt t) (aimAt r t) := by
  have hxx : x0 ≤ x1 := (hx k0).1.trans (hx k0).2
  have hyy : y0 ≤ y1 := (hy k0).1.trans (hy k0).2
  intro t
  induction t with
  | zero =>
    obtain ⟨h1, h2⟩ := run_start hr
    rw [h1, h2]
    have a : ∀ i, x0 - (y1 - y0) ≤ w.1.start i 0 ∧ w.1.start i 0 ≤ x1 + (y1 - y0) := fun i =>
      ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
    have b : ∀ i, y0 - (x1 - x0) - 2 * (y1 - y0) ≤ w.1.start i 1 ∧ w.1.start i 1 ≤ y1 := fun i =>
      ⟨by linarith [(hy i).1], (hy i).2⟩
    exact ⟨a, a, b, b, fun i hi => ⟨hm i hi, hm i hi⟩, k0, hk, rfl, rfl⟩
  | succ t h =>
    rcases small_event hr hs t with ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ |
      ⟨i, z, σ, D, β, O, hi, hp, hg, hv, hσ, h0, h1, hz, hD⟩
    · rw [hp, hg]; exact h
    · rw [hp, hg]; exact h.move hq
    rw [hp, hg]
    rcases hD with ⟨hsh, hD⟩ | ⟨-, d0, l, hl, hmax, hD⟩
    · have key : D 1 = r.posAt t i 1 ∧ x0 - (y1 - y0) ≤ D 0 ∧ D 0 ≤ x1 + (y1 - y0) := by
        rcases hD with e | hD
        · rw [e]; exact ⟨rfl, h.px i⟩
        · exact spread_box h (loose_all hr hs t) w.2.2.1 hsh hx hy hv hσ hD
      exact h.look h0 h1 hz key.2 (by rw [key.1]; exact h.py i) (fun hl => by rw [key.1]; exact (h.le i hl).1)
        fun _ e => by rw [key.1, e]
    · have hR := h.lead_max hl hmax
      rw [hR] at hD
      refine h.look h0 h1 hz (by rw [d0]; exact h.px i) ?_ ?_ ?_
      · rcases hD with ⟨-, e⟩ | ⟨-, a, b, -, e⟩
        · rw [e]; exact ⟨by linarith [(hy k0).1], (hy k0).2⟩
        · rw [e]
          have := h.width_le a b
          have := abs_nonneg (r.posAt t a 0 - r.posAt t b 0)
          exact ⟨by linarith [(hy k0).1], by linarith [(hy k0).2]⟩
      · intro hi'
        rcases hD with ⟨-, e⟩ | ⟨h', -⟩
        · exact e.le
        · exact absurd hi' h'
      · intro hi' _
        rcases hD with ⟨-, e⟩ | ⟨h', -⟩
        · exact e
        · exact absurd hi' h'

/-! ### Distinct abscissae within `n` epochs -/

/-- A robot off its starting column gets no sideways target any more. -/
theorem look_keeps {t : ℕ} {i : Fin w.1.n} {O : Seen w.1.m} {σ β : ℝ} {D z : P}
    (hv : Two.ViewOf (r.posAt t) w.1.col i O) (h0 : 0 ≤ β) (h1 : β ≤ 1)
    (hz : ∀ k, z k = r.posAt t i k + β * (D k - r.posAt t i k))
    (hD : (SharedIn (r.posAt t) ∧ (D = r.posAt t i ∨ Spread σ (r.posAt t i) O D)) ∨
      (¬ SharedIn (r.posAt t) ∧ D 0 = r.posAt t i 0 ∧ SmallAim (r.posAt t) w.1.col i (D 1)))
    (hoff : r.posAt t i 0 ≠ w.1.start i 0) : z 0 = r.posAt t i 0 := by
  rcases hD with ⟨-, e | hD⟩ | ⟨-, e, -⟩
  · rw [hz, e]; ring
  · rcases Two.spread_far hv h0 h1 hD hz with e | ⟨⟨⟨j, hj, e⟩, -⟩, -⟩
    · rw [e]
    · exact absurd (loose_home (loose_all hr hs t) w.2.2.1 (Ne.symm hj) e.symm).2 hoff
  · rw [hz, e]; ring

theorem off_succ {t : ℕ} {i : Fin w.1.n} :
    (aimAt r t i 0 ≠ w.1.start i 0 → aimAt r (t + 1) i 0 ≠ w.1.start i 0) ∧
      (r.posAt t i 0 ≠ w.1.start i 0 → r.posAt (t + 1) i 0 ≠ w.1.start i 0) := by
  have hL := loose_all hr hs t
  rcases small_event hr hs t with ⟨hp, hg⟩ | ⟨j, q, hq, hp, hg⟩ |
    ⟨j, z, σ, D, β, O, hj, hp, hg, hv, -, h0, h1, hz, hD⟩
  · rw [hp, hg]; exact ⟨id, id⟩
  · rw [hp, hg]
    refine ⟨id, fun h => ?_⟩
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self]
      obtain ⟨b, b0, b1, hb⟩ := Two.Pre.seg hq
      obtain ⟨l, l0, l1, e⟩ := hL.inv.btw i
      rw [Two.Pre.fl0, Two.Pre.fl0] at e
      have hl : 0 < l := lt_of_le_of_ne l0 fun e' => h (by rw [← e', zero_mul] at e; linarith)
      have hg0 : aimAt r t i 0 - w.1.start i 0 ≠ 0 := fun e' => h (by rw [e', mul_zero] at e; linarith)
      have e2 : q 0 - w.1.start i 0 = (l + b * (1 - l)) * (aimAt r t i 0 - w.1.start i 0) := by
        rw [hb]; linear_combination (1 - b) * e
      intro e'
      rw [e', sub_self] at e2
      have := mul_nonneg b0 (sub_nonneg.2 l1)
      rcases mul_eq_zero.1 e2.symm with h' | h'
      · linarith
      · exact hg0 h'
    · rwa [Function.update_of_ne hij]
  · rw [hp, hg]
    refine ⟨fun h => ?_, id⟩
    by_cases hij : i = j
    · subst hij
      rw [hj] at h
      rw [Function.update_self, look_keeps hr hs hv h0 h1 hz hD h]
      exact h
    · rwa [Function.update_of_ne hij]

theorem off_later {s t : ℕ} (hst : s ≤ t) {i : Fin w.1.n} :
    (aimAt r s i 0 ≠ w.1.start i 0 → aimAt r t i 0 ≠ w.1.start i 0) ∧
      (r.posAt s i 0 ≠ w.1.start i 0 → r.posAt t i 0 ≠ w.1.start i 0) := by
  induction t, hst using Nat.le_induction with
  | base => exact ⟨id, id⟩
  | succ t _ ih => exact ⟨fun h => (off_succ hr hs).1 (ih.1 h), fun h => (off_succ hr hs).2 (ih.2 h)⟩

/-- The lowest robot of a shared column stays the lowest one until it gets a target off the column. -/
theorem low_later {s a : ℕ} (hsa : s ≤ a) {i : Fin w.1.n} (hl : Columns.LowAt (r.posAt s) i)
    (ha : aimAt r a i 0 = w.1.start i 0) : Columns.LowAt (r.posAt a) i := by
  have hS := w.2.2.1
  have Ls := loose_all hr hs s
  have La := loose_all hr hs a
  obtain ⟨⟨j, hj, hj0⟩, hlow⟩ := hl
  have shs : SharedIn (r.posAt s) := ⟨j, i, hj, hj0⟩
  obtain ⟨c1, c2⟩ := loose_home Ls hS (Ne.symm hj) hj0.symm
  have hlt : w.1.start i 1 < w.1.start j 1 := by
    have := hlow j hj hj0
    rwa [(Ls.shared shs i).1, (Ls.shared shs j).1] at this
  have pi : r.posAt a i 0 = w.1.start i 0 := by
    have := La.inv.target_home (i := i) (by rw [Two.Pre.fl0]; exact ha)
    rwa [Two.Pre.fl0] at this
  have pj : r.posAt a j 0 = w.1.start j 0 := by
    have hg : aimAt r a j 0 = w.1.start j 0 := by
      by_contra hg
      have := La.fifth i j c1 hlt hg
      rw [pi, c1, sub_self, abs_zero] at this
      have := abs_pos.2 (sub_ne_zero.2 hg)
      linarith
    have := La.inv.target_home (i := j) (by rw [Two.Pre.fl0]; exact hg)
    rwa [Two.Pre.fl0] at this
  have hji : r.posAt a j 0 = r.posAt a i 0 := by rw [pi, pj, c1]
  have sha : SharedIn (r.posAt a) := ⟨j, i, hj, hji⟩
  refine ⟨⟨j, hj, hji⟩, fun k hk hk0 => ?_⟩
  obtain ⟨d1, d2⟩ := loose_home La hS hk hk0
  have ps : r.posAt s k 0 = w.1.start k 0 := by
    by_contra h
    exact (off_later hr hs hsa).2 h d2
  have := hlow k hk (by rw [ps, c2, d1])
  rw [(Ls.shared shs i).1, (Ls.shared shs k).1] at this
  rwa [(La.shared sha i).1, (La.shared sha k).1]

omit hr hs in
/-- A column with two robots has a lowest one. -/
theorem exists_low {p : Fin w.1.n → P} (hp : Function.Injective p) (h : SharedIn p) :
    ∃ i, Columns.LowAt p i := by
  obtain ⟨a, b, hab, e⟩ := h
  obtain ⟨i, hi, hmin⟩ := (Finset.univ.filter fun k => p k 0 = p a 0).exists_min_image (fun k => p k 1)
    ⟨a, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hmin
  refine ⟨i, ?_, fun j hj hj0 => lt_of_le_of_ne (hmin j (hj0.trans hi)) fun e' =>
    hj (hp (Columns.plane_ext hj0 e'.symm))⟩
  by_cases hia : i = a
  · exact ⟨b, fun h => hab (by rw [← hia, h]), by rw [hi, e]⟩
  · exact ⟨a, fun h => hia h.symm, hi.symm⟩

variable (hδ : 0 < δ)
  (hcol : ¬ ((∀ a b, w.1.col a = w.1.col b) ∧ ∀ a b, w.1.start a 0 = w.1.start b 0))

include hδ hcol

/-- A *Look* of the lowest robot of a shared column gives it a target off the column. -/
theorem low_leaves {a : ℕ} {i : Fin w.1.n} (hl : r.Looks a i) (hlow : Columns.LowAt (r.posAt a) i) :
    aimAt r (a + 1) i 0 ≠ w.1.start i 0 := by
  have hS := w.2.2.1
  have hp := inj_all hr hs a
  have hL := loose_all hr hs a
  obtain ⟨⟨j, hj, hj0⟩, hlt⟩ := hlow
  have hsh : SharedIn (r.posAt a) := ⟨j, i, hj, hj0⟩
  have hi0 := (loose_home hL hS (Ne.symm hj) hj0.symm).2
  obtain ⟨σ, D, O, hσ, ⟨hseg, hmin⟩, hv, -, hD⟩ := look_dest hr hp hl
  have hO : ∀ k, k ≠ i → (r.posAt a k, w.1.col k) ∈ O := fun k hk => (hv.mem _).2 ⟨k, hk, rfl⟩
  have hD0 : D 0 ≠ r.posAt a i 0 := by
    rcases shared_rule hv hsh hD with ⟨-, hK, hrow | hc⟩ | ⟨-, -, h⟩ | ⟨h, -⟩
    · exact absurd (hp (Columns.plane_ext hj0 (hv.row.1 hrow j i))) hj
    · refine absurd ⟨hv.pal_iff.1 hK, ?_⟩ hcol
      have : ∀ k, w.1.start k 0 = w.1.start i 0 := fun k => by
        by_cases hk : k = i
        · rw [hk]
        · exact (loose_home hL hS hk (hc (r.posAt a k, w.1.col k) (hO k hk))).1
      exact fun x y => (this x).trans (this y).symm
    · rcases h with ⟨hc, q, hq, -, e⟩ | ⟨-, q, hq, hne, -, e⟩
      · obtain ⟨k, hk, rfl⟩ := (hv.mem _).1 hq
        have := hlt k hk (hc (r.posAt a k, w.1.col k) hq)
        intro e'
        rw [e', sub_self] at e
        rcases hσ with rfl | rfl <;> simp only at e <;> linarith
      · intro e'
        rw [e', sub_self] at e
        exact hne (by linarith)
    · refine absurd ⟨⟨_, hO j hj, hj0⟩, fun q hq hq0 => ?_⟩ h
      obtain ⟨k, hk, rfl⟩ := (hv.mem _).1 hq
      exact hlt k hk hq0
  rw [← hi0]
  obtain ⟨b, b0, b1, hb⟩ := Two.Pre.seg hseg
  intro e
  have e1 := hb 0
  rw [e] at e1
  have hb0 : b = 0 := by
    have : b * (D 0 - r.posAt a i 0) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 hD0)
  rcases hmin with h | h
  · exact hD0 (by rw [← h, e])
  · have : r.posAt a i = aimAt r (a + 1) i :=
      Columns.plane_ext (by rw [hb, hb0]; ring) (by rw [hb, hb0]; ring)
    rw [← this, dist_self] at h
    linarith

/-- The number of robots off their starting columns. -/
theorem off_epoch {s u : ℕ} (he : r.Epoch s u) (hsh : SharedIn (r.posAt s)) :
    (Finset.univ.filter fun i => r.posAt s i 0 ≠ w.1.start i 0).card + 1 ≤
      (Finset.univ.filter fun i => r.posAt u i 0 ≠ w.1.start i 0).card := by
  obtain ⟨i, hi⟩ := exists_low (inj_all hr hs s) hsh
  have h0 : r.posAt s i 0 = w.1.start i 0 := by
    obtain ⟨⟨j, hj, e⟩, -⟩ := hi
    exact (loose_home (loose_all hr hs s) w.2.2.1 (Ne.symm hj) e.symm).2
  obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := he.2 i
  have hg : aimAt r (a + 1) i 0 ≠ w.1.start i 0 := by
    by_cases ha : aimAt r a i 0 = w.1.start i 0
    · exact low_leaves hr hs hδ hcol h4 (low_later hr hs h1 hi ha)
    · exact (off_succ hr hs).1 ha
  have hab : a + 1 ≤ b := by
    rcases Nat.lt_or_ge a b with h | h
    · exact h
    · obtain rfl : a = b := le_antisymm h2 h
      have := h4.1.symm.trans h5.1
      cases this
  have hu : r.posAt u i 0 ≠ w.1.start i 0 := by
    refine (off_later hr hs (show b + 1 ≤ u by omega)).2 ?_
    rw [pos_of_completes h5]
    exact (off_later hr hs hab).1 hg
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun k hk => ?_) |>.2 ⟨i, ?_, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact (off_later hr hs he.1).2 hk
  · simpa using hu
  · simpa using h0

/-- **Distinct abscissae within `n` epochs**, for at most four robots or one colour, unless the start is one
colour on one column. -/
theorem exists_distinct_small {T : ℕ} (hE : r.EpochsBetween w.1.n 0 T) :
    ∃ t ≤ T, ¬ SharedIn (r.posAt t) := by
  by_contra hno
  push Not at hno
  have key : ∀ k s, r.EpochsBetween k s T →
      (Finset.univ.filter fun i => r.posAt s i 0 ≠ w.1.start i 0).card + k ≤
        (Finset.univ.filter fun i => r.posAt T i 0 ≠ w.1.start i 0).card := by
    intro k
    induction k with
    | zero =>
      intro s h
      rw [Nat.add_zero]
      refine Finset.card_le_card fun i hi => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact (off_later hr hs h).2 hi
    | succ k ih =>
      rintro s ⟨u, hu, h⟩
      have := off_epoch hr hs hδ hcol hu (hno s (hu.1.trans (epochs_le h)))
      have := ih u h
      omega
  obtain ⟨a, b, hab, e⟩ := hno T le_rfl
  have h0 := (loose_home (loose_all hr hs T) w.2.2.1 hab e).2
  have h1 : (Finset.univ.filter fun i => r.posAt T i 0 ≠ w.1.start i 0).card < w.1.n := by
    have : (Finset.univ.filter fun i => r.posAt T i 0 ≠ w.1.start i 0).card <
        (Finset.univ : Finset (Fin w.1.n)).card :=
      Finset.card_lt_card (Finset.filter_ssubset.2 ⟨a, Finset.mem_univ _, fun h => h h0⟩)
    simpa using this
  have := key _ 0 hE
  omega

omit hδ hcol

/-! ### After the abscissae are distinct -/

theorem distinct_later {s t : ℕ} (hst : s ≤ t) (h : ¬ SharedIn (r.posAt s)) : ¬ SharedIn (r.posAt t) := by
  induction t, hst using Nat.le_induction with
  | base => exact h
  | succ t _ ih =>
    rcases small_event hr hs t with ⟨hp, -⟩ | ⟨i, q, hq, hp, -⟩ | ⟨i, z, σ, D, β, O, -, hp, -⟩
    · rwa [hp]
    · rintro ⟨a, b, hab, e⟩
      exact hab (((loose_all hr hs t).apart w.2.2.1).inj (inj_of_not_shared ih) hq hp e)
    · rwa [hp]

/-- One event after the abscissae are distinct, for one robot: nothing, an advance, or a vertical *Look*. -/
theorem late_event {t : ℕ} (h : ¬ SharedIn (r.posAt t)) (i : Fin w.1.n) :
    (∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ (∀ k, r.posAt (t + 1) i k =
        r.posAt t i k + b * (aimAt r t i k - r.posAt t i k)) ∧ aimAt r (t + 1) i = aimAt r t i) ∨
      ∃ (D : P) (b : ℝ), 0 ≤ b ∧ b ≤ 1 ∧ aimAt r t i = r.posAt t i ∧ r.posAt (t + 1) i = r.posAt t i ∧
        (∀ k, aimAt r (t + 1) i k = r.posAt t i k + b * (D k - r.posAt t i k)) ∧ D 0 = r.posAt t i 0 ∧
        SmallAim (r.posAt t) w.1.col i (D 1) := by
  have same : r.posAt (t + 1) i = r.posAt t i → aimAt r (t + 1) i = aimAt r t i →
      ∃ b : ℝ, 0 ≤ b ∧ b ≤ 1 ∧ (∀ k, r.posAt (t + 1) i k =
        r.posAt t i k + b * (aimAt r t i k - r.posAt t i k)) ∧ aimAt r (t + 1) i = aimAt r t i :=
    fun e e' => ⟨0, le_rfl, zero_le_one, fun k => by rw [e]; ring, e'⟩
  rcases small_event hr hs t with ⟨hp, hg⟩ | ⟨j, q, hq, hp, hg⟩ |
    ⟨j, z, σ, D, β, O, hj, hp, hg, -, -, h0, h1, hz, hD⟩
  · exact .inl (same (by rw [hp]) (by rw [hg]))
  · by_cases hij : i = j
    · subst hij
      obtain ⟨b, b0, b1, hb⟩ := Two.Pre.seg hq
      exact .inl ⟨b, b0, b1, fun k => by rw [hp, Function.update_self]; exact hb k, by rw [hg]⟩
    · exact .inl (same (by rw [hp, Function.update_of_ne hij]) (by rw [hg]))
  · by_cases hij : i = j
    · subst hij
      rcases hD with ⟨h', -⟩ | ⟨-, d0, d1⟩
      · exact absurd h' h
      · exact .inr ⟨D, β, h0, h1, hj, by rw [hp], fun k => by rw [hg, Function.update_self]; exact hz k, d0, d1⟩
    · exact .inl (same (by rw [hp]) (by rw [hg, Function.update_of_ne hij]))

/-- A *Look* with distinct abscissae: a vertical target, with the minimum move. -/
theorem late_look {t : ℕ} (h : ¬ SharedIn (r.posAt t)) {i : Fin w.1.n} (hl : r.Looks t i) :
    r.posAt (t + 1) i = r.posAt t i ∧ aimAt r (t + 1) i 0 = r.posAt t i 0 ∧
      ∃ y b, 0 ≤ b ∧ b ≤ 1 ∧ SmallAim (r.posAt t) w.1.col i y ∧
        aimAt r (t + 1) i 1 = r.posAt t i 1 + b * (y - r.posAt t i 1) ∧
        (aimAt r (t + 1) i 1 = y ∨ δ ≤ |r.posAt t i 1 - aimAt r (t + 1) i 1|) := by
  obtain ⟨σ, D, O, hσ, ⟨hseg, hmin⟩, hv, hsc, hD⟩ := look_dest hr (inj_all hr hs t) hl
  obtain ⟨d0, d1⟩ := small_rule hv hsc w.2.2.2 hs h hD
  obtain ⟨b, b0, b1, hb⟩ := Two.Pre.seg hseg
  have e0 : aimAt r (t + 1) i 0 = r.posAt t i 0 := by rw [hb, d0]; ring
  refine ⟨by rw [pos_of_looks hl], e0, D 1, b, b0, b1, d1, hb 1, ?_⟩
  rcases hmin with e | e
  · exact .inl (by rw [e])
  · right
    rwa [EuclideanSpace.dist_eq, Fin.sum_univ_two, e0, dist_self, Real.dist_eq, sq_abs, zero_pow two_ne_zero,
      zero_add, Real.sqrt_sq_eq_abs] at e

/-- **The last phase**: with distinct abscissae, no sideways target, and one goal height `L i` for every robot,
the robots are on their goal heights after `k + 2` epochs, if `k δ` is at least the distance of the targets. -/
theorem settle (hδ : 0 < δ) {s T k : ℕ} {L : Fin w.1.n → ℝ} {B : ℝ}
    (hx : ∀ t ≥ s, ¬ SharedIn (r.posAt t))
    (hL : ∀ t ≥ s, ∀ i y, SmallAim (r.posAt t) w.1.col i y → y = L i)
    (hB : ∀ t i, |aimAt r t i 1 - L i| ≤ B) (hk : B ≤ k * δ) (hE : r.EpochsBetween (k + 2) s T) :
    ∀ t ≥ T, ∀ i, r.posAt t i 1 = L i := by
  -- a target is between the place and the goal height
  let F : ℕ → Fin w.1.n → Prop := fun t i =>
    (r.posAt t i 1 ≤ aimAt r t i 1 ∧ aimAt r t i 1 ≤ L i) ∨ (L i ≤ aimAt r t i 1 ∧ aimAt r t i 1 ≤ r.posAt t i 1)
  have between : ∀ {x l b : ℝ}, 0 ≤ b → b ≤ 1 →
      (x ≤ x + b * (l - x) ∧ x + b * (l - x) ≤ l) ∨ (l ≤ x + b * (l - x) ∧ x + b * (l - x) ≤ x) :=
    fun h0 h1 => on_way h0 h1
  have F1 : ∀ t ≥ s, ∀ i, F t i → F (t + 1) i ∧ |aimAt r (t + 1) i 1 - L i| ≤ |aimAt r t i 1 - L i| := by
    intro t ht i hF
    rcases late_event hr hs (hx t ht) i with ⟨b, b0, b1, hp, hg⟩ | ⟨D, b, b0, b1, hi, hp, hg, -, hD⟩
    · refine ⟨?_, by rw [hg]⟩
      show (_ ≤ _ ∧ _) ∨ _
      rw [hg, hp 1]
      rcases hF with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact .inl ⟨by nlinarith, h2⟩
      · exact .inr ⟨h1, by nlinarith⟩
    · have e := hL t ht i _ hD
      have hb := between (x := r.posAt t i 1) (l := L i) b0 b1
      have e1 : aimAt r (t + 1) i 1 = r.posAt t i 1 + b * (L i - r.posAt t i 1) := by rw [hg 1, e]
      refine ⟨?_, ?_⟩
      · show (_ ≤ _ ∧ _) ∨ _
        rw [e1, hp]; exact hb
      · rw [e1, hi]
        rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
  have F2 : ∀ t ≥ s, ∀ i, r.Looks t i → F (t + 1) i ∧
      (aimAt r (t + 1) i 1 = L i ∨ |aimAt r (t + 1) i 1 - L i| ≤ |aimAt r t i 1 - L i| - δ) := by
    intro t ht i hl
    obtain ⟨hp, -, y, b, b0, b1, hy, hg, hm⟩ := late_look hr hs (hx t ht) hl
    obtain rfl := hL t ht i y hy
    have hi : aimAt r t i = r.posAt t i := by
      show Two.aimBy program (r.state t) i = _
      unfold Two.aimBy; rw [hl.2]; rfl
    have hb := between (x := r.posAt t i 1) (l := L i) b0 b1
    rw [← hg] at hb
    refine ⟨?_, hm.imp id fun hm => ?_⟩
    · show (_ ≤ _ ∧ _) ∨ _
      rw [hp]; exact hb
    · rw [hi]
      rcases hb with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonpos (by linarith)] at hm ⊢
        rw [abs_of_nonpos (by linarith)]; linarith
      · rw [abs_of_nonneg (by linarith)] at hm ⊢
        rw [abs_of_nonneg (by linarith)]; linarith
  -- the distance drops
  have drop : ∀ j a u, s ≤ a → (∀ i, F a i) → r.EpochsBetween j a u →
      ∀ i, F u i ∧ (aimAt r u i 1 = L i ∨ |aimAt r u i 1 - L i| ≤ B - j * δ) := by
    intro j
    induction j with
    | zero =>
      intro a u ha hF h i
      have : ∀ d, F (a + d) i := fun d => by
        induction d with
        | zero => exact hF i
        | succ d ih => exact (F1 _ (by omega) i ih).1
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ u from h)
      exact ⟨this d, .inr (by simpa using hB (a + d) i)⟩
    | succ j ih =>
      intro a u ha hF h
      obtain ⟨v, h1, h2⟩ := epochs_add j h
      obtain ⟨u', he, hu'⟩ := h2
      have hav := epochs_le h1
      have hv := ih a v ha hF h1
      -- up to the `Look` the bound of `v` holds, after it the smaller one
      have low : ∀ t ≥ v, ∀ i, F t i ∧ (aimAt r t i 1 = L i ∨ |aimAt r t i 1 - L i| ≤ B - j * δ) := by
        intro t ht i
        induction t, ht using Nat.le_induction with
        | base => exact hv i
        | succ t ht ih =>
          obtain ⟨f1, f2⟩ := F1 t (by omega) i ih.1
          refine ⟨f1, ih.2.imp (fun e => ?_) f2.trans⟩
          rw [e, sub_self, abs_zero] at f2
          exact sub_eq_zero.1 (abs_nonpos_iff.1 f2)
      intro i
      have hq := epoch_look (r := r) (s := v) (u := u')
        (Q := fun t i => F t i ∧ (aimAt r t i 1 = L i ∨ |aimAt r t i 1 - L i| ≤ B - (j + 1 : ℕ) * δ))
        (fun t ht i hQ => by
          obtain ⟨f1, f2⟩ := F1 t (by omega) i hQ.1
          refine ⟨f1, hQ.2.imp (fun e => ?_) f2.trans⟩
          rw [e, sub_self, abs_zero] at f2
          exact sub_eq_zero.1 (abs_nonpos_iff.1 f2))
        (fun t ht i hl => by
          obtain ⟨f1, f2⟩ := F2 t (by omega) i hl
          refine ⟨f1, ?_⟩
          rcases f2 with e | f2
          · exact .inl e
          rcases (low t ht i).2 with e | h'
          · rw [e, sub_self, abs_zero] at f2
            linarith [abs_nonneg (aimAt r (t + 1) i 1 - L i)]
          · right; push_cast; linarith) he i
      have : ∀ d, F (u' + d) i ∧
          (aimAt r (u' + d) i 1 = L i ∨ |aimAt r (u' + d) i 1 - L i| ≤ B - (j + 1 : ℕ) * δ) := fun d => by
        induction d with
        | zero => exact hq
        | succ d ih =>
          have := he.1
          obtain ⟨f1, f2⟩ := F1 (u' + d) (by omega) i ih.1
          refine ⟨f1, ih.2.imp (fun e => ?_) f2.trans⟩
          rw [e, sub_self, abs_zero] at f2
          exact sub_eq_zero.1 (abs_nonpos_iff.1 f2)
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show u' ≤ u from hu')
      exact this d
  rw [show k + 2 = 1 + (k + 1) by ring] at hE
  obtain ⟨s1, ⟨s1', he1, hs1⟩, hE⟩ := epochs_add 1 hE
  obtain ⟨s2, hE1, s3, he3, hT⟩ := epochs_add k hE
  have a1 := he1.1
  have a2 : s1' ≤ s1 := hs1
  have a3 := epochs_le hE1
  have a5 := he3.1
  have a4 : s3 ≤ T := hT
  have fr : ∀ i, F s1' i := epoch_look (fun t ht i h => (F1 t ht i h).1) (fun t ht i hl => (F2 t ht i hl).1) he1
  have fr' : ∀ i, F s1 i := fun i => (drop 0 s1' s1 a1 fr a2 i).1
  have goal : ∀ t ≥ s2, ∀ i, F t i ∧ aimAt r t i 1 = L i := by
    intro t ht i
    induction t, ht using Nat.le_induction with
    | base =>
      obtain ⟨f, h | h⟩ := drop k s1 s2 (by omega) fr' hE1 i
      · exact ⟨f, h⟩
      · exact ⟨f, sub_eq_zero.1 (abs_nonpos_iff.1 (by linarith))⟩
    | succ t ht ih =>
      obtain ⟨f1, f2⟩ := F1 t (by omega) i ih.1
      rw [ih.2, sub_self, abs_zero] at f2
      exact ⟨f1, sub_eq_zero.1 (abs_nonpos_iff.1 f2)⟩
  intro t ht i
  obtain ⟨a, b, h1, h2, h3, -, h5⟩ := he3.2 i
  have hbt : b + 1 ≤ t := by omega
  clear ht
  induction t, hbt using Nat.le_induction with
  | base => rw [pos_of_completes h5]; exact (goal b (by omega) i).2
  | succ t ht ih =>
    rcases late_event hr hs (hx t (by omega)) i with ⟨c, -, -, hp, -⟩ | ⟨D, c, -, -, -, hp, -⟩
    · rw [hp 1, ih, (goal t (by omega) i).2]; ring
    · rw [hp]; exact ih

end admitted

/-- One colour on one column at the start: nobody ever moves. -/
theorem frozen (hr : EAdmitted (axesAt δ) w.1 r) (h1 : ∀ a b, w.1.col a = w.1.col b)
    (h2 : ∀ a b, w.1.start a 0 = w.1.start b 0) :
    ∀ t, r.posAt t = w.1.start ∧ aimAt r t = w.1.start := by
  intro t
  induction t with
  | zero => exact run_start hr
  | succ t h =>
    rcases run_event hr (inj_all hr (.inr h1) t) with ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ |
      ⟨i, z, σ, D, β, O, -, hp, hg, hv, -, -, -, -, hz, hD⟩
    · rw [hp, hg]; exact h
    · rw [h.1, h.2, segment_same] at hq
      rw [hp, hg, h.1, Set.mem_singleton_iff.1 hq, Function.update_eq_self]
      exact ⟨rfl, h.2⟩
    · have hD' : D = r.posAt t i := by
        rcases hD with ⟨-, e⟩ | ⟨hno, -⟩
        · exact e
        · refine absurd ⟨hv.pal_iff.2 h1, .inr fun q hq => ?_⟩ hno
          obtain ⟨j, -, rfl⟩ := (hv.mem _).1 hq
          show r.posAt t j 0 = r.posAt t i 0
          rw [h.1]; exact h2 j i
      have e : z = w.1.start i := by
        rw [← h.1]
        exact Columns.plane_ext (by rw [hz, hD']; ring) (by rw [hz, hD']; ring)
      rw [hp, hg, h.1, h.2, e, Function.update_eq_self]
      exact ⟨rfl, rfl⟩

/-- **Separation in the time of Theorem 2 for at most four robots, or for one colour**: the colours are on distinct
horizontal lines (or one colour is on one column) and nobody moves any more, after `6` times `epochs`. -/
theorem time_small (hδ : 0 < δ) (hs : w.1.n ≤ 4 ∨ ∀ a b, w.1.col a = w.1.col b) :
    ETimeBound (axesAt δ) asyncGoal program w.1 w.junk (6 * epochs δ w.1) := by
  intro r hr T hE
  show ∃ a : Fin 2 → ℝ, a ≠ 0 ∧ (∀ t ≥ T, r.posAt t = r.posAt T) ∧
    SeparatedAt w.1.col (ParallelLines a) (r.posAt T)
  have hc := w.2.2.2
  by_cases hcol : (∀ a b, w.1.col a = w.1.col b) ∧ ∀ a b, w.1.start a 0 = w.1.start b 0
  · have hF := frozen hr hcol.1 hcol.2
    refine ⟨![1, 0], fun h => by simpa using congrFun h 0, fun t _ => by rw [(hF t).1, (hF T).1], ?_⟩
    refine separated_of_levels (L := fun i => w.1.start i 0) (fun i => ?_)
      fun i j => ⟨fun _ => hcol.1 i j, fun _ => hcol.2 i j⟩
    rw [(hF T).1]
    simp [Survey.Separation.Line]
  -- the start
  set x0 := ⨅ i, w.1.start i 0 with hx0
  set x1 := ⨆ i, w.1.start i 0 with hx1
  set y0 := ⨅ i, w.1.start i 1 with hy0
  set y1 := ⨆ i, w.1.start i 1 with hy1
  have bd : ∀ (k : Fin 2) i, (⨅ i, w.1.start i k) ≤ w.1.start i k ∧ w.1.start i k ≤ ⨆ i, w.1.start i k :=
    fun k i => ⟨ciInf_le (Set.finite_range fun i => w.1.start i k).bddBelow i,
      le_ciSup (Set.finite_range fun i => w.1.start i k).bddAbove i⟩
  have hx : ∀ i, x0 ≤ w.1.start i 0 ∧ w.1.start i 0 ≤ x1 := bd 0
  have hy : ∀ i, y0 ≤ w.1.start i 1 ∧ w.1.start i 1 ≤ y1 := bd 1
  have : Nonempty (Fin w.1.n) := ⟨⟨0, w.2.1⟩⟩
  obtain ⟨c, hcl⟩ := Finite.exists_min w.1.col
  obtain ⟨k0, hk0, hmax⟩ := (Finset.univ.filter (Lead w.1.col)).exists_max_image (fun i => w.1.start i 1)
    ⟨c, by simpa [Lead] using hcl⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk0 hmax
  have hbox := box_all hr hs hx hy hk0 hmax
  set R := w.1.start k0 1 with hR
  -- the number of epochs
  set H := ⌈height w.1 / δ⌉₊ with hH
  set W := ⌈width w.1 / δ⌉₊ with hW
  have hn := n_le_epochs hδ w
  have hn2 : 2 ≤ w.1.n := by
    obtain ⟨j, hj, -⟩ := hc k0
    have := j.isLt
    have := k0.isLt
    have : (j : ℕ) ≠ k0 := fun e => hj (Fin.ext e)
    omega
  have hHW : H + W ≤ epochs δ w.1 := Nat.le_mul_of_pos_left _ w.2.1
  have hE := epochs_fewer hE (a' := w.1.n + (1 + (3 * H + W + 2))) (by omega)
  obtain ⟨s0, e0, hE⟩ := epochs_add _ hE
  obtain ⟨s1, ⟨u, hu, hus⟩, e2⟩ := epochs_add 1 hE
  have hus : u ≤ s1 := hus
  obtain ⟨t0, ht0, hd⟩ := exists_distinct_small hr hs hδ hcol e0
  have hdis : ∀ t ≥ s0, ¬ SharedIn (r.posAt t) := fun t ht => distinct_later hr hs (ht0.trans ht) hd
  have h0u := hu.1
  -- no sideways target after one more epoch
  have Vst : ∀ t ≥ s0, ∀ i, aimAt r t i 0 = r.posAt t i 0 →
      r.posAt (t + 1) i 0 = r.posAt t i 0 ∧ aimAt r (t + 1) i 0 = r.posAt (t + 1) i 0 := by
    intro t ht i h
    rcases late_event hr hs (hdis t ht) i with ⟨b, -, -, hp, hg⟩ | ⟨D, b, -, -, -, hp, hg, d0, -⟩
    · have : r.posAt (t + 1) i 0 = r.posAt t i 0 := by rw [hp 0, h]; ring
      exact ⟨this, by rw [hg, this, h]⟩
    · exact ⟨by rw [hp], by rw [hp, hg 0, d0]; ring⟩
  have V0 : ∀ i, aimAt r u i 0 = r.posAt u i 0 :=
    epoch_look (Q := fun t i => aimAt r t i 0 = r.posAt t i 0) (fun t ht i h => (Vst t ht i h).2)
      (fun t ht i hl => by
        obtain ⟨a, b, -⟩ := late_look hr hs (hdis t ht) hl
        show aimAt r (t + 1) i 0 = r.posAt (t + 1) i 0
        rw [a, b]) hu
  have hX : ∀ t ≥ u, ∀ i, r.posAt t i 0 = r.posAt u i 0 ∧ aimAt r t i 0 = r.posAt t i 0 := by
    intro t ht i
    induction t, ht using Nat.le_induction with
    | base => exact ⟨rfl, V0 i⟩
    | succ t ht ih =>
      obtain ⟨a, b⟩ := Vst t (by omega) i ih.2
      exact ⟨a.trans ih.1, b⟩
  -- the goal heights
  obtain ⟨⟨a, b⟩, hab⟩ := Finite.exists_max fun q : Fin w.1.n × Fin w.1.n => |r.posAt u q.1 0 - r.posAt u q.2 0|
  have hab : ∀ i j, |r.posAt u i 0 - r.posAt u j 0| ≤ |r.posAt u a 0 - r.posAt u b 0| := fun i j => hab (i, j)
  set V := |r.posAt u a 0 - r.posAt u b 0| with hV
  let L : Fin w.1.n → ℝ := fun i => if Lead w.1.col i then R else R - V
  have L1 : ∀ i, Lead w.1.col i → L i = R := fun i h => by simp only [L, h, ite_true]
  have L2 : ∀ i, ¬ Lead w.1.col i → L i = R - V := fun i h => by simp only [L, h, ite_false]
  have hL : ∀ t ≥ s1, ∀ i y, SmallAim (r.posAt t) w.1.col i y → y = L i := by
    rintro t ht i y ⟨l, hl, hm, h⟩
    rw [(hbox t).lead_max hl hm] at h
    rcases h with ⟨h, e⟩ | ⟨h, a', b', hw, e⟩
    · rw [e, L1 i h]
    · rw [e, L2 i h]
      have ex := fun i => (hX t (by omega) i).1
      simp only [ex] at hw ⊢
      rw [le_antisymm (hab a' b') (hw a b)]
  have hhδ : y1 - y0 ≤ H * δ := (div_le_iff₀ hδ).1 (Nat.le_ceil (height w.1 / δ))
  have hwδ : x1 - x0 ≤ W * δ := (div_le_iff₀ hδ).1 (Nat.le_ceil (width w.1 / δ))
  have hV0 : 0 ≤ V := abs_nonneg _
  have hV1 : V ≤ x1 - x0 + 2 * (y1 - y0) := (hbox u).width_le a b
  have hB : ∀ t i, |aimAt r t i 1 - L i| ≤ 3 * (y1 - y0) + (x1 - x0) := by
    intro t i
    obtain ⟨g1, g2⟩ := (hbox t).gy i
    obtain ⟨r1, r2⟩ := hy k0
    by_cases h : Lead w.1.col i
    · rw [L1 i h]; exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [L2 i h]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have hend := settle hr hs hδ (k := 3 * H + W) (fun t ht => hdis t (by omega)) hL hB
    (by push_cast; linarith) e2
  have hsT := epochs_le e2
  refine ⟨![0, 1], fun h => by simpa using congrFun h 1, fun t ht => funext fun i => ?_, ?_⟩
  · exact Columns.plane_ext (by rw [(hX t (by omega) i).1, (hX T (by omega) i).1])
      (by rw [hend t ht i, hend T le_rfl i])
  refine separated_of_levels (L := L) (fun i => ?_) fun i j => ?_
  · show ![(0 : ℝ), 1] 0 * _ + ![(0 : ℝ), 1] 1 * _ = L i
    rw [← hend T le_rfl i]; simp
  have hpos : i ≠ j → 0 < V := fun hij =>
    (abs_pos.2 (sub_ne_zero.2 fun e => hdis u h0u ⟨i, j, hij, e⟩)).trans_le (hab i j)
  have diff : ∀ {i j}, Lead w.1.col i → ¬ Lead w.1.col j → w.1.col i ≠ w.1.col j :=
    fun h h' e => h' fun k => e ▸ h k
  by_cases h : Lead w.1.col i <;> by_cases h' : Lead w.1.col j
  · rw [L1 i h, L1 j h']
    exact ⟨fun _ => le_antisymm (h j) (h' i), fun _ => rfl⟩
  · rw [L1 i h, L2 j h']
    have := hpos fun e => h' (e ▸ h)
    exact ⟨fun e => by linarith, fun e => absurd e (diff h h')⟩
  · rw [L2 i h, L1 j h']
    have := hpos fun e => h (e ▸ h')
    exact ⟨fun e => by linarith, fun e => absurd e.symm (diff h' h)⟩
  · rw [L2 i h, L2 j h']
    exact ⟨fun _ => second_colour hc hs h h', fun _ => rfl⟩

/-- **P6** (ours; p. 189): the third revision separates every team of at most four robots in the time of
Theorem 2, for every colouring, every start and every minimum move. -/
theorem p6_small : P6_small := ⟨6, fun _ hδ _ hn => time_small hδ (.inl hn)⟩

end run

end

end MobilityMatters.Survey.Separation.Async.Revised.Three

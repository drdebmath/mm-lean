module

public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.DiLuna2017Mutual.VertexRun
public import MobilityMatters.Survey.MutualVisibility.Rows.LightsAsyncTime.DiLuna2017Mutual.DepletionProgress

@[expose] public section

/-!
# Mutual visibility, Lights ASYNC rigid ([DiLuna2017Mutual]): the depletion phase

Hub task #1862, part (D) of the argument in `Program.lean`.  Robots inside the hull go to the
boundary one move each, with stale *Looks*.  The invariant `W` says that the ways still to go are
pairwise disjoint; a new way keeps this by `Program.no_meet_async`.  While a robot is inside, every
robot of the boundary sees a light `Off`, so no default move starts.

| source | Lean name | status |
|---|---|---|
| [DiLuna2017Mutual] Lemma 5.2 pp. 42-43: no two robots meet while robots are inside | `W.step`, `W.posInj` | PROVED |
| the depletion phase ends | `ends` | PROVED |
| from a quiet configuration (no real move pending) all robots come to see each other | `quiet_solves` | PROVED |
-/

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.VertexRun

open MobilityMatters MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Program
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Run
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.View

/-! ## Events of a resting robot -/

theorem Rest.look {x : P} {d : Prop} {p : P} {l : Fin 3} {O : Finset (P × Fin 3)}
    {out : Fin 3 × P} {fin : Bool} (h : Rest x d p l .idle)
    (hc : (others p O).card ≠ 0) (hL : ¬ Lined p (seen O)) (hB : OnBdry p (seen O))
    (hA : ¬ Adjusts p l O) (ha : Allowed p l O out) (hf : fin = true ↔ Halts p l O) :
    Rest x d p l (.decided out fin) := by
  obtain ⟨hp, hl, -⟩ := h
  have hlA : l ≠ cA := by rcases hl with hl | hl <;> rw [hl] <;> decide
  have hfin : fin = false := by
    rw [Bool.eq_false_iff]; intro h1
    rcases hf.1 h1 with h2 | h2
    · exact hc h2
    · exact hlA h2.1
  subst hfin
  refine ⟨hp, hl, Or.inr (Or.inl ⟨out, rfl, ?_⟩)⟩
  rcases ha with ⟨-, ha⟩ | ⟨-, ha, -⟩ | ⟨-, -, ha, -⟩ | ⟨-, -, -, -, ha⟩ | ⟨-, -, -, -, ha⟩
  · rw [ha]; exact ⟨hp, Or.inr rfl, fun _ => rfl⟩
  · exact absurd ha (not_breaks hL)
  · exact absurd ha hA
  · exact absurd hB ha.2.2.1
  · rw [ha]; exact ⟨hp, hl, id⟩

theorem Rest.decided {x : P} {d : Prop} {p : P} {l : Fin 3} {o : Fin 3 × P} {f : Bool}
    (h : Rest x d p l (.decided o f)) : f = false ∧ (l ≠ cO → o.1 = cE) ∧
      Rest x d p o.1 (.moving o.2) := by
  obtain ⟨hp, hl, h | ⟨o', h, h1, h2, h3⟩ | h | ⟨h, -⟩⟩ := h
  · cases h
  · obtain ⟨rfl, rfl⟩ := Ph.dec_inj h
    exact ⟨rfl, fun h4 => h3 (hl.resolve_left h4), hp, h2, Or.inr (Or.inr (Or.inl (by rw [h1])))⟩
  · cases h
  · cases h

theorem Rest.moving {x : P} {d : Prop} {p : P} {l : Fin 3} {y : P}
    (h : Rest x d p l (.moving y)) : y = x ∧ p = x ∧ Rest x d p l .idle := by
  obtain ⟨hp, hl, h | ⟨o', h, h1, h2, h3⟩ | h | ⟨h, -⟩⟩ := h
  · cases h
  · cases h
  · injection h with h; exact ⟨h, hp, hp, hl, Or.inl rfl⟩
  · cases h

end MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.VertexRun

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Depletion

open MobilityMatters MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Program
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Run
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.View
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.VertexGeom
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.VertexRun

variable {k : ℕ} {x0 : Config k}

/-! ## Points of the hull -/

/-- `p` is in the hull of the robots `x0`: no direction has it beyond all robots. -/
def In (x0 : Config k) (p : P) : Prop := ∀ n : P, n ≠ 0 → ∃ b, inner ℝ (p - x0 b) n ≤ 0

/-- `p` is inside the hull of the robots `x0`. -/
def St (x0 : Config k) (p : P) : Prop := ∀ n : P, n ≠ 0 → ∃ b, inner ℝ (p - x0 b) n < 0

theorem top (i₀ : Fin k) (n : P) (hn : n ≠ 0) :
    ∃ b, Supp x0 b ∧ ∀ j, inner ℝ (x0 j - x0 b) n ≤ 0 := by
  obtain ⟨b, -, hb⟩ := Finset.univ.exists_max_image (fun j => inner ℝ (x0 j) n)
    ⟨i₀, Finset.mem_univ _⟩
  have h : ∀ j, inner ℝ (x0 j - x0 b) n ≤ 0 := fun j => by
    rw [inner_sub_left]; linarith [hb j (Finset.mem_univ _)]
  exact ⟨b, ⟨n, hn, h⟩, h⟩

theorem inner_tri (a b d n : P) : inner ℝ (a - d) n = inner ℝ (a - b) n + inner ℝ (b - d) n := by
  rw [← inner_add_left]; congr 1; abel

theorem In.top {p : P} (h : In x0 p) {b : Fin k} {n : P} (hn : n ≠ 0)
    (hb : ∀ j, inner ℝ (x0 j - x0 b) n ≤ 0) : inner ℝ (p - x0 b) n ≤ 0 := by
  obtain ⟨a, ha⟩ := h n hn
  rw [inner_tri p (x0 a) (x0 b)]; linarith [hb a]

theorem St.top {p : P} (h : St x0 p) {b : Fin k} {n : P} (hn : n ≠ 0)
    (hb : ∀ j, inner ℝ (x0 j - x0 b) n ≤ 0) : inner ℝ (p - x0 b) n < 0 := by
  obtain ⟨a, ha⟩ := h n hn
  rw [inner_tri p (x0 a) (x0 b)]; linarith [hb a]

theorem in_self (i : Fin k) : In x0 (x0 i) := fun n _ => ⟨i, by simp⟩

theorem St.in {p : P} (h : St x0 p) : In x0 p := fun n hn => (h n hn).imp fun _ => le_of_lt

theorem mean_inner {p q z n : P} {a b : ℝ} (hab : a + b = 1) :
    inner ℝ (a • p + b • q - z) n = a * inner ℝ (p - z) n + b * inner ℝ (q - z) n := by
  obtain rfl : b = 1 - a := by linarith
  simp only [inn, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

theorem in_seg (i₀ : Fin k) {p q r : P} (hp : In x0 p) (hq : In x0 q) (hr : r ∈ segment ℝ p q) :
    In x0 r := by
  intro n hn
  obtain ⟨b, -, hb⟩ := Depletion.top (x0 := x0) i₀ n hn
  obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hr
  refine ⟨b, ?_⟩
  rw [mean_inner hab]
  linarith [mul_nonpos_of_nonneg_of_nonpos hα (hp.top hn hb),
    mul_nonpos_of_nonneg_of_nonpos hβ (hq.top hn hb)]

theorem st_seg (i₀ : Fin k) {p q r : P} (hp : St x0 p) (hq : In x0 q)
    (hr : r ∈ openSegment ℝ p q) : St x0 r := by
  intro n hn
  obtain ⟨b, -, hb⟩ := Depletion.top (x0 := x0) i₀ n hn
  obtain ⟨α, β, hα, hβ, hab, rfl⟩ := hr
  refine ⟨b, ?_⟩
  rw [mean_inner hab]
  linarith [mul_neg_of_pos_of_neg hα (hp.top hn hb),
    mul_nonpos_of_nonneg_of_nonpos hβ.le (hq.top hn hb)]

theorem st_of_not_supp {i : Fin k} (h : ¬ Supp x0 i) : St x0 (x0 i) := by
  intro n hn
  by_contra hno
  push Not at hno
  refine h ⟨n, hn, fun j => ?_⟩
  have := hno j
  have e : x0 j - x0 i = -(x0 i - x0 j) := by abel
  rw [e, inner_neg_left]; linarith

/-- A point with a supporting line is not inside. -/
theorem not_st {p : P} (h : ∃ n : P, n ≠ 0 ∧ ∀ j, inner ℝ (x0 j - p) n ≤ 0) : ¬ St x0 p := by
  rintro hs
  obtain ⟨n, hn, h⟩ := h
  obtain ⟨b, hb⟩ := hs n hn
  have := h b
  have e : x0 b - p = -(p - x0 b) := by abel
  rw [e, inner_neg_left] at this; linarith

theorem supp_in {p q n : P} (hn : n ≠ 0) (h : ∀ j, inner ℝ (x0 j - p) n ≤ 0) (hq : In x0 q) :
    inner ℝ (q - p) n ≤ 0 := by
  obtain ⟨b, hb⟩ := hq n hn
  rw [inner_tri q (x0 b) p]; linarith [h b]

/-- An open segment from its start, or an end. -/
theorem seg_cases {p q r : P} (h : r ∈ segment ℝ p q) : r = p ∨ r = q ∨ r ∈ openSegment ℝ p q := by
  rw [← insert_endpoints_openSegment] at h
  exact h

/-! ## The invariant -/

/-- What is known of a robot in the depletion phase. -/
def Rob (x0 x1 : Config k) (d : Fin k → Prop) (st : Fin k → Fin 3) (g : GS k) (i : Fin k) : Prop :=
  (Supp x0 i ∧ st i = 0 ∧ Rest (x0 i) (d i) (g.pos i) (g.lt i) (g.ph i)) ∨
  (¬ Supp x0 i ∧ st i = 0 ∧ g.pos i = x0 i ∧ g.lt i = cO ∧
    (g.ph i = .idle ∨ g.ph i = .decided (cO, x0 i) false ∨ g.ph i = .moving (x0 i))) ∨
  (¬ Supp x0 i ∧ st i = 1 ∧ g.lt i = cO ∧ g.pos i ≠ x1 i ∧ g.pos i ∈ segment ℝ (x0 i) (x1 i) ∧
    (g.ph i = .decided (cO, x1 i) false ∨ g.ph i = .moving (x1 i))) ∨
  (¬ Supp x0 i ∧ st i = 2 ∧ Rest (x1 i) False (g.pos i) (g.lt i) (g.ph i))

/-- Where a robot is heading. -/
def tg (x0 x1 : Config k) (st : Fin k → Fin 3) (i : Fin k) : P := if st i = 0 then x0 i else x1 i

/-- The rank of a robot. -/
def rk (s l : Fin 3) : ℕ :=
  if s = 0 then (if l = cO then 0 else 1) else if s = 1 then 2 else if l = cO then 3 else 4

theorem rk_le (s l : Fin 3) : rk s l ≤ 4 := by revert s l; decide
theorem rk_st {s l s' l' : Fin 3} (h : rk s l = rk s' l') : s = s' := by
  revert s l s' l'; decide

/-- **The invariant of the depletion phase.** -/
structure W (x0 : Config k) (d : Fin k → Prop) (g : GS k) (st : Fin k → Fin 3) (x1 : Config k) :
    Prop where
  inj : Function.Injective x0
  rob : ∀ i, Rob x0 x1 d st g i
  tgt : ∀ i, st i ≠ 0 → In x0 (x1 i) ∧ ∃ n : P, n ≠ 0 ∧ ∀ j, inner ℝ (x0 j - x1 i) n ≤ 0
  /-- the ways still to go do not meet -/
  dis : ∀ i j, i ≠ j → ∀ p, p ∈ segment ℝ (g.pos i) (tg x0 x1 st i) →
    p ∈ segment ℝ (g.pos j) (tg x0 x1 st j) → False
  /-- a robot under way does not head towards an inner robot that has not left -/
  hs : ∀ i j, i ≠ j → st i = 1 → st j = 0 → ¬ Supp x0 j →
    inner ℝ (x0 j - x0 i) (x1 i - x0 i) ≤ 0

/-- Robot `i` has not arrived on the boundary. -/
def Inr (x0 : Config k) (st : Fin k → Fin 3) (i : Fin k) : Prop := ¬ Supp x0 i ∧ st i ≠ 2

variable {x1 : Config k} {d : Fin k → Prop} {g g' : GS k} {st : Fin k → Fin 3}

theorem W.posInj (h : W x0 d g st x1) : Function.Injective g.pos := by
  intro i j hij
  by_contra hne
  exact h.dis i j hne _ (left_mem_segment ℝ _ _) (by rw [hij]; exact left_mem_segment ℝ _ _)

theorem W.dich (h : W x0 d g st x1) (i : Fin k) :
    (Inr x0 st i ∧ St x0 (g.pos i) ∧ g.lt i = cO) ∨
    (¬ Inr x0 st i ∧ Rest (tg x0 x1 st i) (d i ∧ st i = 0) (g.pos i) (g.lt i) (g.ph i) ∧
      In x0 (g.pos i) ∧ ∃ n : P, n ≠ 0 ∧ ∀ j, inner ℝ (x0 j - g.pos i) n ≤ 0) := by
  rcases h.rob i with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, -⟩ | ⟨h1, h2, h3, h4, h5, -⟩ | ⟨h1, h2, h3⟩
  · right
    have e : tg x0 x1 st i = x0 i := ite_eq_left h2
    refine ⟨fun h => h.1 h1, ?_, by rw [h3.1]; exact in_self i, by rw [h3.1]; exact h1⟩
    rw [e]
    obtain ⟨a, b, c⟩ := h3
    exact ⟨a, b, c.imp id (Or.imp id (Or.imp id fun h => ⟨h.1, h.2.1, h.2.2, h2⟩))⟩
  · left
    exact ⟨⟨h1, by rw [h2]; decide⟩, by rw [h3]; exact st_of_not_supp h1, h4⟩
  · left
    refine ⟨⟨h1, by rw [h2]; decide⟩, ?_, h3⟩
    obtain ⟨t1, -⟩ := h.tgt i (by rw [h2]; decide)
    rcases seg_cases h5 with h6 | h6 | h6
    · rw [h6]; exact st_of_not_supp h1
    · exact absurd h6 h4
    · exact st_seg i (st_of_not_supp h1) t1 h6
  · right
    have h0 : st i ≠ 0 := by rw [h2]; decide
    have e : tg x0 x1 st i = x1 i := ite_eq_right h0
    obtain ⟨t1, t2⟩ := h.tgt i h0
    refine ⟨fun h => h.2 h2, ?_, by rw [h3.1]; exact t1, by rw [h3.1]; exact t2⟩
    rw [e]
    obtain ⟨a, b, c⟩ := h3
    exact ⟨a, b, c.imp id (Or.imp id (Or.imp id fun h => ⟨h.1, h.2.1, h.2.2.elim⟩))⟩

theorem W.in (h : W x0 d g st x1) (i : Fin k) : In x0 (g.pos i) := by
  rcases h.dich i with ⟨-, h1, -⟩ | ⟨-, -, h1, -⟩
  · exact h1.in
  · exact h1

theorem W.bdry (h : W x0 d g st x1) {b : Fin k} (hb : Supp x0 b) : g.pos b = x0 b := by
  rcases h.rob b with ⟨-, -, h3⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · exact h3.1
  all_goals exact absurd hb h1

theorem W.supp (h : W x0 d g st x1) {i : Fin k} (hi : ¬ Inr x0 st i) : Supp g.pos i := by
  rcases h.dich i with ⟨h1, -⟩ | ⟨-, -, -, n, hn, h2⟩
  · exact absurd h1 hi
  · exact ⟨n, hn, fun j => supp_in hn h2 (h.in j)⟩

theorem W.not_supp (h : W x0 d g st x1) {i : Fin k} (hi : Inr x0 st i) : ¬ Supp g.pos i := by
  rintro ⟨n, hn, h1⟩
  rcases h.dich i with ⟨-, h2, -⟩ | ⟨h2, -⟩
  · obtain ⟨b, hb, hb'⟩ := Depletion.top (x0 := x0) i n hn
    have h3 := h2.top hn hb'
    have h4 := h1 b
    rw [h.bdry hb] at h4
    have e : x0 b - g.pos i = -(g.pos i - x0 b) := by abel
    rw [e, inner_neg_left] at h4; linarith
  · exact h2 hi

/-- While a robot is inside, the robots are not on a line. -/
theorem W.not_line (h : W x0 d g st x1) {e : Fin k} (he : Inr x0 st e) (x : P) :
    ¬ ∃ n : P, n ≠ 0 ∧ ∀ j, inner ℝ (g.pos j - x) n = 0 := by
  rintro ⟨n, hn, h1⟩
  exact h.not_supp he ⟨n, hn, fun j => by rw [inner_tri _ x, h1 j, zero_add,
    ← neg_sub (g.pos e) x, inner_neg_left, h1 e, neg_zero]⟩

theorem W.exists_ne (h : W x0 d g st x1) {e : Fin k} (he : Inr x0 st e) (i : Fin k) :
    ∃ j, j ≠ i := by
  by_contra hno
  push Not at hno
  exact h.not_line he (g.pos i) ⟨!₂[1, 0], by rw [ne_zero_iff]; simp, fun j => by rw [hno j]; simp⟩

/-- On its way to a robot inside the hull a robot sees a robot with light `Off`. -/
theorem W.sees_off (h : W x0 d g st x1) {e i : Fin k} (he : Inr x0 st e) (hi : ¬ Inr x0 st i) :
    ¬ Adjusts (g.pos i) (g.lt i) (view g.pos g.lt i) := by
  intro hA
  have hei : e ≠ i := fun h => hi (h ▸ he)
  obtain ⟨m, hm, hsee, μ, hμ0, hμ1, hμ⟩ := first h.posInj hei
  have hl := hA.2.2.2 (g.pos m, g.lt m) (mem_view.2 ⟨m, Or.inr hsee, rfl⟩)
  have hSe : St x0 (g.pos e) := by
    rcases h.dich e with ⟨-, h2, -⟩ | ⟨h2, -⟩
    · exact h2
    · exact absurd he h2
  have hSm : St x0 (g.pos m) := by
    rcases eq_or_lt_of_le hμ1 with h1 | h1
    · rw [h1, one_smul] at hμ
      rw [sub_left_inj.1 hμ]; exact hSe
    · refine st_seg i hSe (h.in i) ?_
      refine ⟨μ, 1 - μ, hμ0, by linarith, by ring, ?_⟩
      have : g.pos m = g.pos i + μ • (g.pos e - g.pos i) := by rw [← hμ]; abel
      rw [this]; module
  rcases h.dich m with ⟨-, -, h2⟩ | ⟨-, -, -, h2⟩
  · have : cO = cE := h2.symm.trans hl
    exact absurd this (by decide)
  · exact not_st h2 hSm

/-- **What a depletion target is** in the whole configuration. -/
theorem W.dep (h : W x0 d g st x1) {i : Fin k} (hi : Inr x0 st i) {q : P}
    (hD : Dep (g.pos i) (view g.pos g.lt i) q) :
    In x0 q ∧ (∃ n : P, n ≠ 0 ∧ ∀ j, inner ℝ (x0 j - q) n ≤ 0) ∧ q ≠ g.pos i ∧
      (∀ j, j ≠ i → g.lt j = cO → inner ℝ (g.pos j - g.pos i) (q - g.pos i) ≤ 0) ∧
        ∀ j, g.pos j ≠ q := by
  obtain ⟨a, b, n, ha, hb, -, hq, -, hqn, hs, hqs, hO⟩ := hD
  have hSi : St x0 (g.pos i) := by
    rcases h.dich i with ⟨-, h2, -⟩ | ⟨h2, -⟩
    · exact h2
    · exact absurd hi h2
  have hn : n ≠ 0 := by rintro rfl; simp at hqn
  have hqp : q ≠ g.pos i := by rintro rfl; simp at hqn
  -- a robot is seen, or is behind an `Off` robot
  have key : ∀ j, j ≠ i → SeesOpaque g.pos i j ∨
      (inner ℝ (g.pos j - g.pos i) (q - g.pos i) ≤ 0 ∧ inner ℝ (g.pos j - g.pos i) n ≤ 0) := by
    intro j hj
    obtain ⟨m, hm, hsee, μ, hμ0, hμ1, hμ⟩ := first h.posInj hj
    rcases eq_or_lt_of_le hμ1 with h1 | h1
    · rw [h1, one_smul] at hμ
      left; rw [← h.posInj (sub_left_inj.1 hμ)]; exact hsee
    · right
      have hSm : St x0 (g.pos m) := by
        refine st_seg i hSi (h.in j) ?_
        refine ⟨1 - μ, μ, by linarith, hμ0, by ring, ?_⟩
        have : g.pos m = g.pos i + μ • (g.pos j - g.pos i) := by rw [← hμ]; abel
        rw [this]; module
      have hl : g.lt m = cO := by
        rcases h.dich m with ⟨-, -, h2⟩ | ⟨-, -, -, h2⟩
        · exact h2
        · exact absurd hSm (not_st h2)
      obtain ⟨h2, h3⟩ := hO (g.pos m, g.lt m) (mem_view.2 ⟨m, Or.inr hsee, rfl⟩) hl
      have h2 : inner ℝ (g.pos m - g.pos i) (q - g.pos i) ≤ 0 := h2
      have h3 : inner ℝ (g.pos m - g.pos i) n ≤ 0 := h3
      rw [hμ, real_inner_smul_left] at h2 h3
      constructor
      · by_contra hc; linarith [mul_pos hμ0 (not_le.1 hc)]
      · by_contra hc; linarith [mul_pos hμ0 (not_le.1 hc)]
  have hside : ∀ j, inner ℝ (g.pos j - q) n ≤ 0 := by
    intro j
    by_cases hj : j = i
    · rw [hj, ← neg_sub, inner_neg_left]; linarith
    rcases key j hj with h1 | ⟨-, h1⟩
    · exact hs _ (mem_seen.2 ⟨j, Or.inr h1, rfl⟩)
    · have e := inner_tri (g.pos j) (g.pos i) q n
      rw [← neg_sub q (g.pos i), inner_neg_left] at e
      linarith
  refine ⟨?_, ⟨n, hn, fun j => ?_⟩, hqp, fun j hj hl => ?_, fun j hj => ?_⟩
  · obtain ⟨ja, -, h1⟩ := mem_view.1 ha
    obtain ⟨jb, -, h2⟩ := mem_view.1 hb
    have h1 : a = g.pos ja := congrArg Prod.fst h1
    have h2 : b = g.pos jb := congrArg Prod.fst h2
    refine in_seg i (h.in ja) (h.in jb) ?_
    rw [← h1, ← h2]; exact openSegment_subset_segment ℝ _ _ hq
  · obtain ⟨m, hm, hm'⟩ := Depletion.top (x0 := x0) i n hn
    have h1 := hside m
    rw [h.bdry hm] at h1
    rw [inner_tri _ (x0 m)]; linarith [hm' j]
  · rcases key j hj with h1 | ⟨h1, -⟩
    · exact (hO (g.pos j, g.lt j) (mem_view.2 ⟨j, Or.inr h1, rfl⟩) hl).1
    · exact h1
  · by_cases hji : j = i
    · rw [hji] at hj; exact hqp hj.symm
    rcases key j hji with h1 | ⟨h1, -⟩
    · exact hqs (mem_seen.2 ⟨j, Or.inr h1, hj.symm⟩)
    · rw [hj] at h1
      exact hqp (sub_eq_zero.1 (inner_self_eq_zero.1 (le_antisymm h1 real_inner_self_nonneg)))

/-- **A new way does not meet a way under way.** -/
theorem W.dis_new (h : W x0 d g st x1) {i : Fin k} (hi : ¬ Supp x0 i) (hi0 : st i = 0) {q : P}
    (hin : In x0 q) (hqO : ∀ j, j ≠ i → g.lt j = cO →
      inner ℝ (g.pos j - g.pos i) (q - g.pos i) ≤ 0) (hq : ∀ j, g.pos j ≠ q)
    {j : Fin k} (hj : j ≠ i) {p : P} (h1 : p ∈ segment ℝ (g.pos i) q)
    (h2 : p ∈ segment ℝ (g.pos j) (tg x0 x1 st j)) : False := by
  have hpi : g.pos i = x0 i := by
    rcases h.rob i with ⟨h3, -⟩ | ⟨-, -, h3, -⟩ | ⟨-, h3, -⟩ | ⟨-, h3, -⟩
    · exact absurd h3 hi
    · exact h3
    · rw [hi0] at h3; exact absurd h3 (by decide)
    · rw [hi0] at h3; exact absurd h3 (by decide)
  rcases h.dich j with ⟨hjI, -, hl⟩ | ⟨-, hR, -, hsup⟩
  · -- the other robot is inside
    obtain ⟨α', u, hα', hu, hrem, hhs⟩ : ∃ (α' : ℝ) (u : P), 0 ≤ α' ∧ g.pos j = x0 j + α' • u ∧
        (∃ α, α' ≤ α ∧ p = x0 j + α • u) ∧ inner ℝ u (x0 i - x0 j) ≤ 0 := by
      rcases h.rob j with ⟨h3, -⟩ | ⟨-, h3, h4, -⟩ | ⟨-, h3, -, -, h5, -⟩ | ⟨-, h3, -⟩
      · exact absurd h3 hjI.1
      · refine ⟨0, 0, le_rfl, by rw [h4]; simp, ⟨0, le_rfl, ?_⟩, by simp⟩
        have e : tg x0 x1 st j = x0 j := ite_eq_left h3
        rw [h4, e, segment_same] at h2
        rw [h2]; simp
      · have e : tg x0 x1 st j = x1 j := ite_eq_right (by rw [h3]; decide)
        rw [e] at h2
        rw [segment_eq_image'] at h5
        obtain ⟨α', ⟨ha, ha'⟩, hα⟩ := h5
        have hα : x0 j + α' • (x1 j - x0 j) = g.pos j := hα
        rw [segment_eq_image'] at h2
        obtain ⟨γ, ⟨hγ, hγ'⟩, hp⟩ := h2
        have hp : g.pos j + γ • (x1 j - g.pos j) = p := hp
        refine ⟨α', x1 j - x0 j, ha, hα.symm, ⟨α' + γ * (1 - α'), ?_, ?_⟩, ?_⟩
        · linarith [mul_nonneg hγ (sub_nonneg.2 ha')]
        · rw [← hp, ← hα]; module
        · rw [real_inner_comm]; exact h.hs j i hj h3 hi0 hi
      · exact absurd h3 hjI.2
    obtain ⟨α, hα, hp⟩ := hrem
    rw [segment_eq_image'] at h1
    obtain ⟨β, ⟨hβ, -⟩, hp'⟩ := h1
    have hp' : g.pos i + β • (q - g.pos i) = p := hp'
    have h3 := hqO j hj hl
    rw [real_inner_comm, hu] at h3
    rw [hpi] at h3 hp'
    exact no_meet_async (fun e => hj (h.inj e)) hα' hα hβ hhs h3 (hp.symm.trans hp'.symm)
  · -- the other robot rests on the boundary
    rw [hR.1, segment_same] at h2
    have h2 : p = g.pos j := by rw [h2, hR.1]
    rcases seg_cases h1 with h3 | h3 | h3
    · exact hj (h.posInj (h2.symm.trans h3))
    · exact hq j (h2.symm.trans h3)
    · refine not_st hsup ?_
      rw [← h2]
      refine st_seg i ?_ hin h3
      rw [hpi]; exact st_of_not_supp hi

/-- One robot changes. -/
theorem W.upd (h : W x0 d g st x1) {i : Fin k} {s : Fin 3} {y : P}
    (hp : ∀ j, j ≠ i → g'.pos j = g.pos j) (hl : ∀ j, j ≠ i → g'.lt j = g.lt j)
    (hf : ∀ j, j ≠ i → g'.ph j = g.ph j)
    (hr : Rob x0 (Function.update x1 i y) d (Function.update st i s) g' i)
    (h0 : s = 0 → st i = 0)
    (ht : s ≠ 0 → In x0 y ∧ ∃ n : P, n ≠ 0 ∧ ∀ j, inner ℝ (x0 j - y) n ≤ 0)
    (hd : ∀ j, j ≠ i → ∀ p, p ∈ segment ℝ (g'.pos i) (if s = 0 then x0 i else y) →
      p ∈ segment ℝ (g.pos j) (tg x0 x1 st j) → False)
    (hh : s = 1 → ∀ j, j ≠ i → st j = 0 → ¬ Supp x0 j → inner ℝ (x0 j - x0 i) (y - x0 i) ≤ 0)
    (hrk : rk (st i) (g.lt i) ≤ rk s (g'.lt i)) :
    ∃ st' x1', W x0 d g' st' x1' ∧ ∀ j, rk (st j) (g.lt j) ≤ rk (st' j) (g'.lt j) := by
  have es : ∀ j, j ≠ i → Function.update st i s j = st j := fun j hj => Function.update_of_ne hj _ _
  have ey : ∀ j, j ≠ i → Function.update x1 i y j = x1 j := fun j hj => Function.update_of_ne hj _ _
  have es' : Function.update st i s i = s := Function.update_self ..
  have ey' : Function.update x1 i y i = y := Function.update_self ..
  have et : ∀ j, j ≠ i → tg x0 (Function.update x1 i y) (Function.update st i s) j =
      tg x0 x1 st j := fun j hj => by unfold tg; rw [es j hj, ey j hj]
  have et' : tg x0 (Function.update x1 i y) (Function.update st i s) i = if s = 0 then x0 i else y := by
    unfold tg; rw [es', ey']
  refine ⟨Function.update st i s, Function.update x1 i y, ⟨h.inj, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j
    by_cases hj : j = i
    · rw [hj]; exact hr
    · unfold Rob
      rw [es j hj, ey j hj, hp j hj, hl j hj, hf j hj]
      exact h.rob j
  · intro j hj0
    by_cases hj : j = i
    · subst hj; rw [ey']; exact ht (by rwa [es'] at hj0)
    · rw [ey j hj]; exact h.tgt j (by rwa [es j hj] at hj0)
  · intro a b hab p h1 h2
    by_cases ha : a = i
    · subst ha
      rw [et'] at h1
      rw [et b hab.symm, hp b hab.symm] at h2
      exact hd b hab.symm p h1 h2
    · by_cases hb : b = i
      · subst hb
        rw [et'] at h2
        rw [et a ha, hp a ha] at h1
        exact hd a ha p h2 h1
      · rw [et a ha, hp a ha] at h1
        rw [et b hb, hp b hb] at h2
        exact h.dis a b hab p h1 h2
  · intro a b hab h1 h2 h3
    by_cases ha : a = i
    · subst ha
      rw [es'] at h1
      rw [es b hab.symm] at h2
      rw [ey']
      exact hh h1 b hab.symm h2 h3
    · rw [es a ha] at h1
      rw [ey a ha]
      by_cases hb : b = i
      · subst hb
        rw [es'] at h2
        exact h.hs a b hab h1 (h0 h2) h3
      · rw [es b hb] at h2
        exact h.hs a b hab h1 h2 h3
  · intro j
    by_cases hj : j = i
    · subst hj; rw [es']; exact hrk
    · rw [es j hj, hl j hj]

/-- One robot changes, not its status and target. -/
theorem W.upd' (h : W x0 d g st x1) {i : Fin k}
    (hp : ∀ j, j ≠ i → g'.pos j = g.pos j) (hl : ∀ j, j ≠ i → g'.lt j = g.lt j)
    (hf : ∀ j, j ≠ i → g'.ph j = g.ph j) (hr : Rob x0 x1 d st g' i)
    (hd : g'.pos i ∈ segment ℝ (g.pos i) (tg x0 x1 st i))
    (hrk : rk (st i) (g.lt i) ≤ rk (st i) (g'.lt i)) :
    ∃ st' x1', W x0 d g' st' x1' ∧ ∀ j, rk (st j) (g.lt j) ≤ rk (st' j) (g'.lt j) := by
  refine h.upd (i := i) (s := st i) (y := x1 i) hp hl hf ?_ id (h.tgt i) ?_ ?_ hrk
  · rw [Function.update_eq_self, Function.update_eq_self]; exact hr
  · intro j hj p h1 h2
    exact h.dis i j hj.symm p
      ((convex_segment _ _).segment_subset hd (right_mem_segment ℝ _ _) h1) h2
  · intro h1 j hj h2 h3; exact h.hs i j hj.symm h1 h2 h3

/-- A robot arrives on the boundary. -/
theorem W.updA (h : W x0 d g st x1) {i : Fin k} (hi : ¬ Supp x0 i) (hs : st i = 1)
    (hp : ∀ j, j ≠ i → g'.pos j = g.pos j) (hl : ∀ j, j ≠ i → g'.lt j = g.lt j)
    (hf : ∀ j, j ≠ i → g'.ph j = g.ph j) (hr : Rest (x1 i) False (g'.pos i) (g'.lt i) (g'.ph i)) :
    ∃ st' x1', W x0 d g' st' x1' ∧ ∀ j, rk (st j) (g.lt j) ≤ rk (st' j) (g'.lt j) := by
  have h0 : st i ≠ 0 := by rw [hs]; decide
  refine h.upd (i := i) (s := 2) (y := x1 i) hp hl hf ?_ (fun h => absurd h (by decide))
    (fun _ => h.tgt i h0) ?_ (fun h => absurd h (by decide)) ?_
  · refine Or.inr (Or.inr (Or.inr ⟨hi, Function.update_self .., ?_⟩))
    rw [Function.update_eq_self]; exact hr
  · intro j hj p h1 h2
    have e : (if (2 : Fin 3) = 0 then x0 i else x1 i) = x1 i := ite_eq_right (by decide)
    rw [e, hr.1, segment_same] at h1
    refine h.dis i j hj.symm p ?_ h2
    have e : tg x0 x1 st i = x1 i := ite_eq_right h0
    rw [h1, e]; exact right_mem_segment ℝ _ _
  · rw [hs]; generalize g.lt i = l; generalize g'.lt i = l'; revert l l'; decide

/-- **Every event keeps the invariant**, while a robot is inside. -/
theorem W.step (h : W x0 d g st x1) {e : Fin k} (he : Inr x0 st e) (hG : GStep g g') :
    ∃ st' x1', W x0 d g' st' x1' ∧ ∀ j, rk (st j) (g.lt j) ≤ rk (st' j) (g'.lt j) := by
  have hOE : cO ≠ cE := by decide
  have rkm : ∀ (s l l' : Fin 3), (l = cO ∨ l = cE) → (l ≠ cO → l' = cE) → rk s l ≤ rk s l' := by
    decide
  have rk0 : ∀ l l', rk 0 l ≤ rk 1 l' := by decide
  cases hG with
  | stay => exact ⟨st, x1, h, fun _ => le_rfl⟩
  | look i out fin hi ha hf =>
    have hof : ∀ j, j ≠ i → Function.update g.ph i (.decided out fin) j = g.ph j :=
      fun j hj => Function.update_of_ne hj _ _
    have hos : Function.update g.ph i (.decided out fin) i = .decided out fin :=
      Function.update_self ..
    obtain ⟨j0, hj0⟩ := h.exists_ne he i
    have v1 : (others (g.pos i) (view g.pos g.lt i)).card ≠ 0 :=
      (Finset.card_pos.2 (others_nonempty h.posInj hj0)).ne'
    have v2 : ¬ Lined (g.pos i) (seen (view g.pos g.lt i)) := by
      rw [lined_view h.posInj]; exact h.not_line he _
    have v3 := onBdry_view (l := g.lt) h.posInj hj0
    have rest : ∀ x d', ¬ Inr x0 st i → Rest x d' (g.pos i) (g.lt i) (g.ph i) →
        Rest x d' (g.pos i) (g.lt i) (.decided out fin) := by
      intro x d' h1 h2
      rw [hi] at h2
      exact h2.look v1 v2 (v3.2 (h.supp h1)) (h.sees_off he h1) ha hf
    rcases h.rob i with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, -⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3⟩
    · refine h.upd' (i := i) (fun _ _ => rfl) (fun _ _ => rfl) hof
        (Or.inl ⟨h1, h2, ?_⟩) (left_mem_segment ℝ _ _) le_rfl
      show Rest _ _ _ _ (Function.update g.ph i (.decided out fin) i)
      rw [hos]; exact rest _ _ (fun h => h.1 h1) h3
    · have hI : Inr x0 st i := ⟨h1, by rw [h2]; decide⟩
      have hnB : ¬ OnBdry (g.pos i) (seen (view g.pos g.lt i)) := fun h5 => h.not_supp hI (v3.1 h5)
      have hnT : ¬ TurnsExt (g.pos i) (g.lt i) (view g.pos g.lt i) := by
        rintro (h5 | ⟨-, h5⟩ | ⟨-, h5, -⟩)
        · exact v1 h5
        · rw [h4] at h5; exact absurd h5 (by decide)
        · exact hnB h5
      have hfin : fin = false := by
        rw [Bool.eq_false_iff]; intro h5
        rcases hf.1 h5 with h6 | h6
        · exact v1 h6
        · exact hnT h6.2
      rcases ha with ⟨h5, -⟩ | ⟨-, h5, -⟩ | ⟨-, -, h5, -⟩ | ⟨-, -, -, h6, h5⟩ | ⟨-, -, -, -, h5⟩
      · exact absurd h5 hnT
      · exact absurd h5 (not_breaks v2)
      · have := h4.symm.trans h5.1; exact absurd this hOE
      · obtain ⟨-, -, -, -, hD⟩ := h5
        obtain ⟨d1, d2, d3, d4, d5⟩ := h.dep hI hD
        refine h.upd (i := i) (s := 1) (y := out.2) (fun _ _ => rfl) (fun _ _ => rfl) hof ?_
          (fun h => absurd h (by decide)) (fun _ => ⟨d1, d2⟩) ?_ ?_ (by rw [h2]; exact rk0 _ _)
        · refine Or.inr (Or.inr (Or.inl ⟨h1, Function.update_self .., h4, ?_, ?_, Or.inl ?_⟩))
          · rw [Function.update_self]; exact d3.symm
          · show g.pos i ∈ _
            rw [h3]; exact left_mem_segment ℝ _ _
          · show Function.update g.ph i (.decided out fin) i = _
            rw [hos, Function.update_self, hfin, ← h6]
        · intro j hj p h5 h7
          have e : (if (1 : Fin 3) = 0 then x0 i else out.2) = out.2 := ite_eq_right (by decide)
          rw [e] at h5
          exact h.dis_new h1 h2 d1 d4 d5 hj h5 h7
        · intro _ j hj h5 h7
          rcases h.rob j with ⟨h8, -⟩ | ⟨-, -, h8, h9, -⟩ | ⟨-, h8, -⟩ | ⟨-, h8, -⟩
          · exact absurd h8 h7
          · have := d4 j hj h9
            rwa [h8, h3] at this
          · rw [h5] at h8; exact absurd h8 (by decide)
          · rw [h5] at h8; exact absurd h8 (by decide)
      · refine h.upd' (i := i) (fun _ _ => rfl) (fun _ _ => rfl) hof
          (Or.inr (Or.inl ⟨h1, h2, h3, h4, Or.inr (Or.inl ?_)⟩)) (left_mem_segment ℝ _ _) le_rfl
        show Function.update g.ph i (.decided out fin) i = _
        rw [hos, hfin, h5, h3, h4]
    · rw [hi] at h6; rcases h6 with h6 | h6 <;> cases h6
    · refine h.upd' (i := i) (fun _ _ => rfl) (fun _ _ => rfl) hof
        (Or.inr (Or.inr (Or.inr ⟨h1, h2, ?_⟩))) (left_mem_segment ℝ _ _) le_rfl
      show Rest _ _ _ _ (Function.update g.ph i (.decided out fin) i)
      rw [hos]; exact rest _ _ (fun h => h.2 h2) h3
  | compute i out hi =>
    have hof : ∀ j, j ≠ i → Function.update g.ph i (.moving out.2) j = g.ph j :=
      fun j hj => Function.update_of_ne hj _ _
    have hol : ∀ j, j ≠ i → Function.update g.lt i out.1 j = g.lt j :=
      fun j hj => Function.update_of_ne hj _ _
    have go : Rob x0 x1 d st ⟨g.pos, Function.update g.lt i out.1,
        Function.update g.ph i (.moving out.2)⟩ i → (g.lt i = cO ∨ g.lt i = cE) →
        (g.lt i ≠ cO → out.1 = cE) →
        ∃ st' x1', W x0 d ⟨g.pos, Function.update g.lt i out.1,
          Function.update g.ph i (.moving out.2)⟩ st' x1' ∧
          ∀ j, rk (st j) (g.lt j) ≤ rk (st' j) (Function.update g.lt i out.1 j) := by
      intro h1 h2 h3
      refine h.upd' (i := i) (fun _ _ => rfl) hol hof h1 (left_mem_segment ℝ _ _) ?_
      show _ ≤ rk _ (Function.update g.lt i out.1 i)
      rw [Function.update_self]; exact rkm _ _ _ h2 h3
    have R := h.rob i
    unfold Rob at go R
    rw [hi] at R
    have e1 : Function.update g.lt i out.1 i = out.1 := Function.update_self ..
    have e2 : Function.update g.ph i (.moving out.2) i = .moving out.2 := Function.update_self ..
    simp only [e1, e2] at go
    rcases R with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3⟩
    · exact go (Or.inl ⟨h1, h2, h3.decided.2.2⟩) h3.2.1 h3.decided.2.1
    · rcases h5 with h5 | h5 | h5
      · cases h5
      · obtain ⟨rfl, -⟩ := Ph.dec_inj h5
        exact go (Or.inr (Or.inl ⟨h1, h2, h3, rfl, Or.inr (Or.inr rfl)⟩)) (Or.inl h4)
          (fun h => absurd h4 h)
      · cases h5
    · rcases h6 with h6 | h6
      · obtain ⟨rfl, -⟩ := Ph.dec_inj h6
        exact go (Or.inr (Or.inr (Or.inl ⟨h1, h2, rfl, h4, h5, Or.inr rfl⟩))) (Or.inl h3)
          (fun h => absurd h3 h)
      · cases h6
    · exact go (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3.decided.2.2⟩))) h3.2.1 h3.decided.2.1
  | finish i out hi =>
    exfalso
    have R := h.rob i
    unfold Rob at R
    rw [hi] at R
    rcases R with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3⟩
    · exact absurd h3.decided.1 (by decide)
    · rcases h5 with h5 | h5 | h5
      · cases h5
      · exact absurd (Ph.dec_inj h5).2 (by decide)
      · cases h5
    · rcases h6 with h6 | h6
      · exact absurd (Ph.dec_inj h6).2 (by decide)
      · cases h6
    · exact absurd h3.decided.1 (by decide)
  | progress i y q hi hq =>
    have hop : ∀ j, j ≠ i → Function.update g.pos i q j = g.pos j :=
      fun j hj => Function.update_of_ne hj _ _
    have e1 : Function.update g.pos i q i = q := Function.update_self ..
    have same : q = g.pos i → ∃ st' x1', W x0 d ⟨Function.update g.pos i q, g.lt, g.ph⟩ st' x1' ∧
        ∀ j, rk (st j) (g.lt j) ≤ rk (st' j) (g.lt j) := by
      rintro rfl
      rw [Function.update_eq_self]; exact ⟨st, x1, h, fun _ => le_rfl⟩
    have R := h.rob i
    unfold Rob at R
    rw [hi] at R
    rcases R with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3⟩
    · obtain ⟨a1, a2, -⟩ := h3.moving
      rw [a1, a2, segment_same] at hq
      exact same (hq.trans a2.symm)
    · rcases h5 with h5 | h5 | h5
      · cases h5
      · cases h5
      · injection h5 with h5
        rw [h5, h3, segment_same] at hq
        exact same (hq.trans h3.symm)
    · rcases h6 with h6 | h6
      · cases h6
      injection h6 with h6
      subst h6
      by_cases hqy : q = x1 i
      · refine h.updA (i := i) h1 h2 hop (fun _ _ => rfl) (fun _ _ => rfl) ?_
        show Rest _ _ (Function.update g.pos i q i) (g.lt i) (g.ph i)
        rw [e1, hi]
        exact ⟨hqy, Or.inl h3, Or.inr (Or.inr (Or.inl rfl))⟩
      · have ht : tg x0 x1 st i = x1 i := ite_eq_right (by rw [h2]; decide)
        refine h.upd' (i := i) hop (fun _ _ => rfl) (fun _ _ => rfl)
          (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3, ?_, ?_, Or.inr hi⟩))) ?_ le_rfl
        · show Function.update g.pos i q i ≠ _
          rw [e1]; exact hqy
        · show Function.update g.pos i q i ∈ _
          rw [e1]; exact (convex_segment _ _).segment_subset h5 (right_mem_segment ℝ _ _) hq
        · show Function.update g.pos i q i ∈ _
          rw [e1, ht]; exact hq
    · obtain ⟨a1, a2, -⟩ := h3.moving
      rw [a1, a2, segment_same] at hq
      exact same (hq.trans a2.symm)
  | arrive i y hi =>
    have hop : ∀ j, j ≠ i → Function.update g.pos i y j = g.pos j :=
      fun j hj => Function.update_of_ne hj _ _
    have hof : ∀ j, j ≠ i → Function.update g.ph i .idle j = g.ph j :=
      fun j hj => Function.update_of_ne hj _ _
    have e1 : Function.update g.pos i y i = y := Function.update_self ..
    have e2 : Function.update g.ph i .idle i = .idle := Function.update_self ..
    have go : y = g.pos i → Rob x0 x1 d st ⟨Function.update g.pos i y, g.lt,
          Function.update g.ph i .idle⟩ i →
        ∃ st' x1', W x0 d ⟨Function.update g.pos i y, g.lt, Function.update g.ph i .idle⟩ st' x1' ∧
          ∀ j, rk (st j) (g.lt j) ≤ rk (st' j) (g.lt j) := by
      intro h1 h2
      refine h.upd' (i := i) hop (fun _ _ => rfl) hof h2 ?_ le_rfl
      show Function.update g.pos i y i ∈ _
      rw [e1, h1]; exact left_mem_segment ℝ _ _
    have R := h.rob i
    unfold Rob at R go
    simp only [e1, e2] at go
    rw [hi] at R
    rcases R with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3⟩
    · obtain ⟨a1, a2, a3⟩ := h3.moving
      have a4 : y = g.pos i := a1.trans a2.symm
      exact go a4 (Or.inl ⟨h1, h2, by rw [a4]; exact a3⟩)
    · rcases h5 with h5 | h5 | h5
      · cases h5
      · cases h5
      · injection h5 with h5
        exact go (h5.trans h3.symm) (Or.inr (Or.inl ⟨h1, h2, h5, h4, Or.inl trivial⟩))
    · rcases h6 with h6 | h6
      · cases h6
      injection h6 with h6
      refine h.updA (i := i) h1 h2 hop (fun _ _ => rfl) hof ?_
      show Rest _ _ (Function.update g.pos i y i) (g.lt i) (Function.update g.ph i .idle i)
      rw [e1, e2]
      exact ⟨h6, Or.inl h3, Or.inl rfl⟩
    · obtain ⟨a1, a2, a3⟩ := h3.moving
      have a4 : y = g.pos i := a1.trans a2.symm
      exact go a4 (Or.inr (Or.inr (Or.inr ⟨h1, h2, by rw [a4]; exact a3⟩)))

end MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Depletion

namespace MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Depletion

open MobilityMatters MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Program
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Run
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.View
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.VertexGeom
open MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.VertexRun

variable {k : ℕ} {start x0 : Config k} {g : ℕ → GS k} {d : Fin k → Prop}

/-! ## The end of the depletion phase -/

/-- **Not all states of a run have a robot inside.** -/
theorem ends (hR : IsRun start g) {T : ℕ} {S : ℕ → (Fin k → Fin 3) × Config k}
    (hW : ∀ n, W x0 d (g (T + n)) (S n).1 (S n).2)
    (hr : ∀ n j, rk ((S n).1 j) ((g (T + n)).lt j) ≤ rk ((S (n + 1)).1 j) ((g (T + (n + 1))).lt j))
    (hI : ∀ n, ∃ e, Inr x0 (S n).1 e) : False := by
  classical
  let r : Fin k → ℕ → ℕ := fun i n => rk ((S n).1 i) ((g (T + n)).lt i)
  choose N hNc using fun i => mono_const (r i) (fun n => hr n i) 4 (fun n => rk_le _ _)
  let M := Finset.univ.sup N
  have hM : ∀ i, ∀ n ≥ M, r i n = r i M := by
    intro i n hn
    have h1 : N i ≤ M := Finset.le_sup (Finset.mem_univ i)
    rw [hNc i n (h1.trans hn), hNc i M h1]
  set st := (S M).1 with hst
  set T0 := T + M with hT0
  have V : ∀ t ≥ T0, ∃ y1, W x0 d (g t) st y1 ∧ ∀ i, rk (st i) ((g t).lt i) = r i M := by
    intro t ht
    obtain ⟨m, rfl⟩ : ∃ m, t = T + (M + m) := ⟨t - (T + M), by omega⟩
    have hs : (S (M + m)).1 = st := funext fun i => rk_st (hM i (M + m) (Nat.le_add_right _ _))
    refine ⟨(S (M + m)).2, ?_, fun i => ?_⟩
    · have := hW (M + m); rwa [hs] at this
    · rw [← hs]; exact hM i (M + m) (Nat.le_add_right _ _)
  obtain ⟨e, he⟩ := hI M
  -- nobody is on its way
  have h1 : ∀ i, st i ≠ 1 := by
    intro i hi
    have hno : ∀ t ≥ T0, (g t).ph i = .idle → False := by
      intro t ht h3
      obtain ⟨y1, hV, -⟩ := V t ht
      rcases hV.rob i with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, -, -, -, h | h⟩ | ⟨-, h, -⟩
      · rw [hi] at h; exact absurd h (by decide)
      · rw [hi] at h; exact absurd h (by decide)
      · rw [h3] at h; cases h
      · rw [h3] at h; cases h
      · rw [hi] at h; exact absurd h (by decide)
    have mv : ∃ t ≥ T0, ∃ y, (g t).ph i = .moving y := by
      obtain ⟨y1, hV, -⟩ := V T0 le_rfl
      rcases hV.rob i with ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, -, -, -, h | h⟩ | ⟨-, h, -⟩
      · rw [hi] at h; exact absurd h (by decide)
      · rw [hi] at h; exact absurd h (by decide)
      · obtain ⟨t', h2, -, -, h3⟩ := decided_resolves hR h
        exact ⟨t' + 1, by omega, _, h3⟩
      · exact ⟨T0, le_rfl, _, h⟩
      · rw [hi] at h; exact absurd h (by decide)
    obtain ⟨t, ht, y, hy⟩ := mv
    obtain ⟨t', h2, -, -, h3⟩ := moving_resolves hR hy
    exact hno (t' + 1) (by omega) h3
  have hlt : ∀ t ≥ T0, ∀ i, (g t).lt i = cO ∨ (g t).lt i = cE := by
    intro t ht i
    obtain ⟨y1, hV, -⟩ := V t ht
    rcases hV.dich i with ⟨-, -, h⟩ | ⟨-, h, -⟩
    · exact Or.inl h
    · exact h.2.1
  -- a robot of the boundary shows `Ext`
  have h2 : ∀ i, ¬ Inr x0 st i → ∀ t ≥ T0, (g t).lt i = cE := by
    intro i hi t ht
    refine (hlt t ht i).resolve_left fun hl => ?_
    have hrO : ∀ t ≥ T0, (g t).lt i = cO := by
      intro t' ht'
      obtain ⟨-, -, a1⟩ := V t ht
      obtain ⟨-, -, a2⟩ := V t' ht'
      have a3 := (a2 i).trans (a1 i).symm
      rw [hl] at a3
      have := h1 i
      revert this a3; generalize (g t').lt i = l; generalize st i = s; revert l s; decide
    have hnd : ∀ t, (g t).ph i ≠ .done := by
      intro t0 h0
      have h3 := done_from hR h0 (max t0 T0) (le_max_left _ _)
      obtain ⟨y1, hV, -⟩ := V _ (le_max_right t0 T0)
      have h4 := hrO _ (le_max_right t0 T0)
      rcases hV.dich i with ⟨h, -⟩ | ⟨-, ⟨-, -, h | ⟨o, h, -⟩ | h | ⟨-, h, -⟩⟩, -⟩
      · exact hi h
      · rw [h3] at h; cases h
      · rw [h3] at h; cases h
      · rw [h3] at h; cases h
      · rw [h4] at h; exact absurd h (by decide)
    obtain ⟨t, ht, -, out, -, hal, -, t', ht', hlt', -⟩ := exists_look hR hnd T0
    obtain ⟨y1, hV, -⟩ := V t ht
    obtain ⟨j0, hj0⟩ := hV.exists_ne he i
    have hTE : TurnsExt ((g t).pos i) ((g t).lt i) (view (g t).pos (g t).lt i) := by
      refine Or.inr (Or.inr ⟨?_, (onBdry_view hV.posInj hj0).2 (hV.supp hi),
        Or.inr ⟨hrO t ht, Or.inl ?_⟩⟩)
      · rw [lined_view hV.posInj]; exact hV.not_line he _
      · intro x hx
        obtain ⟨j, -, rfl⟩ := mem_view.1 hx
        show (g t).lt j ≠ cA
        rcases hlt t ht j with h | h <;> rw [h] <;> decide
    rcases hal with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · rw [h, hrO (t' + 1) (by omega)] at hlt'; exact absurd hlt' (show ¬ cO = cE by decide)
    all_goals exact h hTE
  -- nobody moves
  have h0 : ∀ i, Inr x0 st i → st i = 0 := by
    intro i hi
    have a := h1 i; have b := hi.2
    revert a b; generalize st i = s; revert s; decide
  have hst0 : ∀ t ≥ T0, ∀ i, Inr x0 st i → (g t).pos i = x0 i ∧ (g t).lt i = cO ∧
      ((g t).ph i = .idle ∨ (g t).ph i = .decided (cO, x0 i) false ∨
        (g t).ph i = .moving (x0 i)) := by
    intro t ht i hi
    obtain ⟨y1, hV, -⟩ := V t ht
    rcases hV.rob i with ⟨h, -⟩ | ⟨-, -, h⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
    · exact absurd h hi.1
    · exact h
    · exact absurd h (h1 i)
    · exact absurd h hi.2
  have hpos1 : ∀ t ≥ T0, (g (t + 1)).pos = (g t).pos := by
    intro t ht
    funext i
    obtain ⟨y1, hV, -⟩ := V t ht
    have hc : ∀ x d', Rest x d' ((g t).pos i) ((g t).lt i) ((g t).ph i) →
        (g (t + 1)).pos i = (g t).pos i := by
      intro x d' h
      have hs := hR.step t
      generalize g t = a at h hs
      generalize g (t + 1) = b at hs
      cases hs with
      | stay => rfl
      | look j => rfl
      | compute j => rfl
      | finish j => rfl
      | progress j y q hj hq =>
        by_cases hij : i = j
        · subst hij
          rw [hj] at h
          obtain ⟨a1, a2, -⟩ := h.moving
          rw [a1, a2, segment_same] at hq
          show Function.update a.pos i q i = _
          rw [Function.update_self, a2]; exact hq
        · exact Function.update_of_ne hij _ _
      | arrive j y hj =>
        by_cases hij : i = j
        · subst hij
          rw [hj] at h
          obtain ⟨a1, a2, -⟩ := h.moving
          show Function.update a.pos i y i = _
          rw [Function.update_self, a2, a1]
        · exact Function.update_of_ne hij _ _
    by_cases hi : Inr x0 st i
    · rw [(hst0 t ht i hi).1, (hst0 (t + 1) (by omega) i hi).1]
    · rcases hV.dich i with ⟨h, -⟩ | ⟨-, h, -⟩
      · exact absurd h hi
      · exact hc _ _ h
  have hpos : ∀ m, (g (T0 + m)).pos = (g T0).pos := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [← ih]; exact hpos1 (T0 + m) (Nat.le_add_right _ _)
  -- some robot inside leaves
  obtain ⟨y1, hV, -⟩ := V T0 le_rfl
  have hin : ∀ i, ¬ Supp (g T0).pos i ↔ Inr x0 st i :=
    fun i => ⟨fun h => by by_contra h'; exact h (hV.supp h'), hV.not_supp⟩
  have hE : ∀ i, Supp (g T0).pos i → (g T0).lt i = cE := fun i hi =>
    h2 i (fun h => hV.not_supp h hi) T0 le_rfl
  have hO : ∀ i, (g T0).lt i = cO → ¬ Supp (g T0).pos i := fun i hi h => by
    rw [hE i h] at hi; exact absurd hi (by decide)
  obtain ⟨i, hi, q, hq⟩ := DepletionProgress.dep_exists hE hO ((hin e).2 he)
  have hiI := (hin i).1 hi
  have hltc : ∀ t ≥ T0, (g t).lt = (g T0).lt := by
    intro t ht
    funext j
    by_cases hj : Inr x0 st j
    · rw [(hst0 t ht j hj).2.1, (hst0 T0 le_rfl j hj).2.1]
    · rw [h2 j hj t ht, h2 j hj T0 le_rfl]
  have hnd : ∀ t, (g t).ph i ≠ .done := by
    intro t0 h0
    have h3 := done_from hR h0 (max t0 T0) (le_max_left _ _)
    rcases (hst0 _ (le_max_right t0 T0) i hiI).2.2 with h | h | h <;> rw [h3] at h <;> cases h
  obtain ⟨t, ht, -, out, -, hal, -, t', ht', -, hph⟩ := exists_look hR hnd T0
  have hpt : (g t).pos = (g T0).pos := by
    obtain ⟨m, rfl⟩ : ∃ m, t = T0 + m := ⟨t - T0, by omega⟩
    exact hpos m
  rw [hpt, hltc t ht] at hal
  have hlO := (hst0 T0 le_rfl i hiI).2.1
  obtain ⟨j0, hj0⟩ := hV.exists_ne he i
  have v2 : ¬ Lined ((g T0).pos i) (seen (view (g T0).pos (g T0).lt i)) := by
    rw [lined_view hV.posInj]; exact hV.not_line he _
  have v3 : ¬ OnBdry ((g T0).pos i) (seen (view (g T0).pos (g T0).lt i)) := fun h =>
    hi ((onBdry_view hV.posInj hj0).1 h)
  have hDp : Depletes ((g T0).pos i) ((g T0).lt i) (view (g T0).pos (g T0).lt i) q := by
    refine ⟨hlO, v2, v3, ?_, hq⟩
    intro x hx
    obtain ⟨j, -, rfl⟩ := mem_view.1 hx
    show (g T0).lt j ≠ cA
    rcases hlt T0 le_rfl j with h | h <;> rw [h] <;> decide
  rcases hal with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, h, -⟩ | ⟨-, -, -, -, h⟩ | ⟨-, -, -, h, -⟩
  · rcases h with h | ⟨-, h⟩ | ⟨-, h, -⟩
    · exact (Finset.card_pos.2 (others_nonempty hV.posInj hj0)).ne' h
    · rw [hlO] at h; exact absurd h (by decide)
    · exact v3 h
  · exact not_breaks v2 h
  · have := hlO.symm.trans h.1; exact absurd this (show ¬ cO = cE by decide)
  · obtain ⟨-, -, -, -, a, b, n, -, -, -, -, -, h3, -⟩ := h
    rcases (hst0 (t' + 1) (by omega) i hiI).2.2 with h | h | h
    · rw [hph] at h; cases h
    · rw [hph] at h; cases h
    · rw [hph] at h
      injection h with h
      rw [h, (hst0 T0 le_rfl i hiI).1, sub_self, inner_zero_left] at h3
      exact lt_irrefl _ h3
  · exact h ⟨q, hDp⟩

/-- **From a quiet configuration all robots come to see each other.**  At time `T` nobody has a real
move pending, robots inside show `Off`, and a line through two halted robots has robots on both
sides, or all robots are on the boundary and nobody is between two halted robots. -/
theorem quiet_solves (hR : IsRun start g) (hk : 3 ≤ k) {T : ℕ} (hinj : Function.Injective x0)
    (hN : NL x0)
    (hB : ∀ i, Supp x0 i → Rest (x0 i) (d i) ((g T).pos i) ((g T).lt i) ((g T).ph i))
    (hI : ∀ i, ¬ Supp x0 i → (g T).pos i = x0 i ∧ (g T).lt i = cO ∧
      ((g T).ph i = .idle ∨ (g T).ph i = .decided (cO, x0 i) false ∨ (g T).ph i = .moving (x0 i)))
    (hH : (∀ i j, i ≠ j → d i → d j → ∀ n : P, n ≠ 0 → inner ℝ (x0 j - x0 i) n = 0 →
        ∃ m, 0 < inner ℝ (x0 m - x0 i) n) ∨
      ((∀ i, Supp x0 i) ∧ ∀ i j l, i ≠ j → d i → d j → x0 l ∉ openSegment ℝ (x0 i) (x0 j))) :
    (∀ t ≥ T, Function.Injective (g t).pos) ∧ ∃ T', ∀ t ≥ T', (g t).pos = (g T').pos ∧
      ∀ i j, i ≠ j → SeesOpaque (g T').pos i j := by
  classical
  by_cases hall : ∀ i, Supp x0 i
  · refine vertex_phase (D := d) hR hk hinj hall hN (fun i => hB i (hall i)) ?_
    rcases hH with hH | ⟨-, hH⟩
    · intro i j l hij hi hj hl
      obtain ⟨n, hn, hs⟩ := hall l
      obtain ⟨a, b, ha, hb, hab, he⟩ := hl
      have h1 := hs i; have h2 := hs j
      have h3 : a * inner ℝ (x0 i - x0 l) n + b * inner ℝ (x0 j - x0 l) n = 0 := by
        rw [← mean_inner hab, he, sub_self, inner_zero_left]
      have h4 : inner ℝ (x0 i - x0 l) n = 0 := by nlinarith
      have h5 : inner ℝ (x0 j - x0 l) n = 0 := by nlinarith
      have h6 : inner ℝ (x0 l - x0 i) n = 0 := by rw [← neg_sub, inner_neg_left, h4, neg_zero]
      obtain ⟨m, hm⟩ := hH i j hij hi hj n hn (by rw [inner_tri _ (x0 l), h5, h6, add_zero])
      rw [inner_tri _ (x0 l), h6, add_zero] at hm
      linarith [hs m]
    · exact hH
  push Not at hall
  obtain ⟨e₀, he₀⟩ := hall
  have hH : ∀ i j, i ≠ j → d i → d j → ∀ n : P, n ≠ 0 → inner ℝ (x0 j - x0 i) n = 0 →
      ∃ m, 0 < inner ℝ (x0 m - x0 i) n := hH.resolve_right fun h => he₀ (h.1 e₀)
  have hW0 : W x0 d (g (T + 0)) (fun _ => 0) x0 := by
    have hp : ∀ i, (g T).pos i = x0 i := fun i => by
      by_cases h : Supp x0 i
      · exact (hB i h).1
      · exact (hI i h).1
    refine ⟨hinj, fun i => ?_, fun i h => absurd rfl h, ?_, fun i j _ h => absurd h (by decide)⟩
    · by_cases h : Supp x0 i
      · exact Or.inl ⟨h, rfl, hB i h⟩
      · exact Or.inr (Or.inl ⟨h, rfl, hI i h⟩)
    · intro i j hij p h1 h2
      have e : ∀ i, segment ℝ ((g (T + 0)).pos i) (tg x0 x0 (fun _ => 0) i) = {x0 i} := by
        intro i
        have e1 : tg x0 x0 (fun _ => 0) i = x0 i := ite_eq_left rfl
        rw [e1, show (g (T + 0)).pos i = x0 i from hp i, segment_same]
      rw [e] at h1 h2
      exact hij (hinj ((Set.mem_singleton_iff.1 h1).symm.trans (Set.mem_singleton_iff.1 h2)))
  by_cases hend : ∃ n st x1, W x0 d (g (T + n)) st x1 ∧ (∀ i, ¬ Inr x0 st i) ∧
      ∀ m ≤ n, Function.Injective (g (T + m)).pos
  · obtain ⟨n, st, x1, hW, hno, hinjn⟩ := hend
    have hS : ∀ i, Supp (g (T + n)).pos i := fun i => hW.supp (hno i)
    have hRest : ∀ i, Rest ((g (T + n)).pos i) (d i ∧ st i = 0) ((g (T + n)).pos i)
        ((g (T + n)).lt i) ((g (T + n)).ph i) := by
      intro i
      rcases hW.dich i with ⟨h, -⟩ | ⟨-, h, -⟩
      · exact absurd h (hno i)
      · have := h.1
        rw [← this] at h; exact h
    have h0S : ∀ i, st i = 0 → (g (T + n)).pos i = x0 i := by
      intro i hi
      rcases hW.rob i with ⟨h, -⟩ | ⟨h, h', -⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩
      · exact hW.bdry h
      · exact absurd ⟨h, by rw [h']; decide⟩ (hno i)
      · rw [hi] at h; exact absurd h (by decide)
      · rw [hi] at h; exact absurd h (by decide)
    have hNL : NL (g (T + n)).pos := by
      by_contra hno'
      unfold NL at hno'
      push Not at hno'
      have hi := hW.posInj
      obtain ⟨a, b, hab⟩ : ∃ a b : Fin k, a ≠ b := ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩
      set u := (g (T + n)).pos b - (g (T + n)).pos a with hu
      have hu0 : perp u ≠ 0 := by
        have := (ne_zero_iff u).1 (sub_ne_zero.2 fun h => hab (hi h).symm)
        rw [ne_zero_iff]; simp only [perp0, perp1]; linarith
      have hz : ∀ j, inner ℝ ((g (T + n)).pos j - (g (T + n)).pos a) (perp u) = 0 := by
        intro j; rw [hu, tri_inn]; exact hno' a b j
      -- the inner robot of the start is on the line as well
      obtain ⟨b1, h1, h1'⟩ := Depletion.top (x0 := x0) e₀ (perp u) hu0
      obtain ⟨b2, h2, h2'⟩ := Depletion.top (x0 := x0) e₀ (-perp u) (neg_ne_zero.2 hu0)
      have z1 := hz b1; have z2 := hz b2
      rw [hW.bdry h1] at z1
      rw [hW.bdry h2] at z2
      have a1 := h1' e₀
      have a2 := h2' e₀
      rw [inner_neg_right] at a2
      refine he₀ ⟨perp u, hu0, fun j => ?_⟩
      have a3 := h1' j
      have e1 := inner_tri (x0 j) (x0 b1) (x0 e₀) (perp u)
      have e2 := inner_tri (x0 b1) ((g (T + n)).pos a) (x0 e₀) (perp u)
      have e3 := inner_tri (x0 e₀) (x0 b2) ((g (T + n)).pos a) (perp u)
      have e4 : inner ℝ ((g (T + n)).pos a - x0 e₀) (perp u) =
          -inner ℝ (x0 e₀ - (g (T + n)).pos a) (perp u) := by rw [← inner_neg_left, neg_sub]
      linarith
    obtain ⟨h1, h2⟩ := vertex_phase (D := fun i => d i ∧ st i = 0) hR hk hW.posInj hS hNL hRest (by
      rintro i j l hij ⟨hi, hi'⟩ ⟨hj, hj'⟩ hl
      obtain ⟨n', hn, hs⟩ := hS l
      obtain ⟨a, b, ha, hb, hab, he⟩ := hl
      have h1 := hs i; have h2 := hs j
      have h3 : a * inner ℝ ((g (T + n)).pos i - (g (T + n)).pos l) n' +
          b * inner ℝ ((g (T + n)).pos j - (g (T + n)).pos l) n' = 0 := by
        rw [← mean_inner hab, he, sub_self, inner_zero_left]
      have h4 : inner ℝ ((g (T + n)).pos i - (g (T + n)).pos l) n' = 0 := by nlinarith
      have h5 : inner ℝ ((g (T + n)).pos j - (g (T + n)).pos l) n' = 0 := by nlinarith
      have h6 : inner ℝ ((g (T + n)).pos l - (g (T + n)).pos i) n' = 0 := by
        rw [← neg_sub, inner_neg_left, h4, neg_zero]
      have h7 := inner_tri ((g (T + n)).pos j) ((g (T + n)).pos l) ((g (T + n)).pos i) n'
      rw [h5, h6, add_zero, h0S i hi', h0S j hj'] at h7
      obtain ⟨m, hm⟩ := hH i j hij hi hj n' hn h7
      obtain ⟨b', h8, h9⟩ := Depletion.top (x0 := x0) i n' hn
      have h10 := hs b'
      rw [hW.bdry h8] at h10
      have e1 := inner_tri (x0 b') ((g (T + n)).pos l) (x0 i) n'
      rw [← h0S i hi', h6, add_zero, h0S i hi'] at e1
      have e2 := inner_tri (x0 m) (x0 b') (x0 i) n'
      linarith [h9 m])
    refine ⟨fun t ht => ?_, h2⟩
    by_cases h : t ≤ T + n
    · obtain ⟨m, rfl⟩ : ∃ m, t = T + m := ⟨t - T, by omega⟩
      exact hinjn m (by omega)
    · exact h1 t (by omega)
  · exfalso
    let Q : ℕ → Type := fun n => {s : (Fin k → Fin 3) × Config k //
      W x0 d (g (T + n)) s.1 s.2 ∧ ∀ m ≤ n, Function.Injective (g (T + m)).pos}
    have hex : ∀ n (s : Q n), ∃ e, Inr x0 s.1.1 e := by
      intro n s
      by_contra h
      push Not at h
      exact hend ⟨n, s.1.1, s.1.2, s.2.1, h, s.2.2⟩
    have hstep : ∀ n (s : Q n), ∃ s' : Q (n + 1), ∀ j,
        rk (s.1.1 j) ((g (T + n)).lt j) ≤ rk (s'.1.1 j) ((g (T + (n + 1))).lt j) := by
      intro n s
      obtain ⟨e, he⟩ := hex n s
      obtain ⟨st', x1', h1, h2⟩ := s.2.1.step he (hR.step (T + n))
      refine ⟨⟨(st', x1'), h1, fun m hm => ?_⟩, h2⟩
      rcases Nat.lt_or_ge n m with h | h
      · obtain rfl : m = n + 1 := by omega
        exact h1.posInj
      · exact s.2.2 m h
    choose F hF using hstep
    let S : ∀ n, Q n := fun n => Nat.rec (motive := Q) ⟨(fun _ => 0, x0), hW0, fun m hm => by
      obtain rfl : m = 0 := Nat.le_zero.1 hm
      exact hW0.posInj⟩ F n
    exact ends (S := fun n => (S n).1) hR (fun n => (S n).2.1) (fun n => hF n (S n))
      (fun n => hex n (S n))

end MobilityMatters.Survey.MutualVisibility.LightsAsyncTime.DiLuna2017Mutual.Depletion

module

public import MobilityMatters.Survey.Separation.Async.SevenInsideReturns

@[expose] public section

/-!
# Seventh revision for `separation/async`: returns from the inside, the other leader free

Hub task 7213.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**`SpacedReturns` and `SlowReturns` are neither proved nor refuted here.**  `SevenReturns.ray_returns` counts the returns on
the rays of one `Ξ`, if the leader is still on its ray when the next break begins (`hkeep`) and gets no target in a good view
during a break (`hfirst`).  Here both hypotheses are gone, and that the leader is on a ray is a result.  What is asked instead
is that the followers rest on the rows of one `Ξ`.  **Nothing is asked of the other leader.**

| source | Lean | status |
|---|---|---|
| ours, S3 repaired, on pp. 187-189 | `SevenSlowReturns.SpacedReturns`, `SevenSlowReturns.SlowReturns` | STATED ONLY, **OPEN** |
| ours: in a good view a leader stays or goes towards `(b, Ξ)` | `SevenRayReturns.rows_rule` | PROVED; `OnRows`, `TwoOwn`, end base |
| ours: a leader inside in sound places is on the ray of one of its followers, or at one of two other points | `SevenRayReturns.inside_place` | PROVED; `OnRows`, `TwoOwn`, even `n` |
| ours: between two good views with a break between them the direction from `(b, Ξ)` gets strictly steeper | `SevenRayReturns.steeper` | PROVED; `OnRows` between the two, `TwoOwn`, even `n` |
| ours: at most `n + 2` returns find the leader inside | `SevenRayReturns.inside_returns` | PROVED; the same |
| ours: from the return `n + 2` on (counted from 0) every return finds the leader on its base column | `SevenRayReturns.later_on_column` | PROVED; the same |

**Hypotheses.**  `OnRows`: at the times in question (from the first good view to the last one) every follower is on the row
of its colour under one common `Ξ`.  `TwoOwn`: two followers of the own half of the leader have different colours; this is
weaker than `SevenInsideReturns.HalfHues` and can hold for `n = 6`.  The run theorems also ask for `0 < δ`, an admitted run,
`5 ≤ n`, two colours, even `n`, and the frame of the start (`IsFrame`).  They hold for all `Returns`, so for the slow ones too
(`slow_later_on_column`).  No open statement is used: not `Span`, `FewReturns`, `PhiDrops`, `RowOver`, `StartLength`,
`StartEnds`.  `OnRows`, `TwoOwn` and even `n` are gaps of our proof, not restrictions of the paper.

## Why

1. If the followers are on the rows of `Ξ`, two of them with different colours fix the `Ξ` of every rule that a leader of
   their half can use.  So in a good view the leader stays, or goes straight towards `(b, Ξ)`.
2. In a bad view it goes down or out.  So the cone of the points that are not above `Ξ` and not less steep, seen from
   `(b, Ξ)`, than a place inside is never left, neither by good nor by bad views.  A break leaves the edge of the cone.
3. So the directions of the places at the returns get strictly steeper as long as the leader is inside.  Sound places allow
   the rays of the followers, and, under a wrong reading `Ξ'`, the signal points of two followers: `n + 2` directions.
4. Who is once on the base column or outside never comes inside again.

**No search was run for this file**, neither for the statement nor for a run without end.

## What is left (a flat list)

1. Even `n`: the returns that find the leader exactly on its base column, with the followers on their rows.
2. Even `n`: windows in which a follower is not on its row (served, or giving a last signal), or in which `Ξ` changes.
3. A half whose followers have one colour (`TwoOwn` fails).
4. Odd `n`.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

namespace SevenRayReturns

open Settle (Cells le_mix mix_le)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts part_fst part_snd Toward)
open SevenReturns (offs_end offs_mix unsound_goes)

/-! ## One view -/

section grid

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {σ q b Ξ : ℝ} {i g g' : Fin n}
  {Q : GridView m} {s z : ℝ × ℝ}

/-- Every follower is on the row of its colour under `Ξ`. -/
def OnRows (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (Ξ : ℝ) : Prop := ∀ f, Inner n (x f).1 → (x f).2 = rowOf col Ξ f

/-- `g` and `g'` are followers of the half of `b` with different colours. -/
def TwoOwn (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (b : ℝ) (g g' : Fin n) : Prop :=
  ((Inner n (x g).1 ∧ Own b (x g).1) ∧ Inner n (x g').1 ∧ Own b (x g').1) ∧ col g ≠ col g'

/-- Two ranks fix `Ξ`. -/
theorem xi_eq {X X' h h' : ℝ} {k k' : ℕ} (hk : k ≠ k') (h1 : h = X - ((k : ℝ) + 1 / 2)) (h2 : h' = X - ((k' : ℝ) + 1 / 2))
    (a : h = X' ∨ h = X' - ((k : ℝ) + 1 / 2)) (a' : h' = X' ∨ h' = X' - ((k' : ℝ) + 1 / 2)) : X' = X := by
  rcases a with a | a
  · rcases a' with a' | a'
    · exact absurd (by exact_mod_cast (show (k : ℝ) = k' by linarith)) hk
    · linarith
  · linarith

theorem rk_ne (h : TwoOwn x col b g g') : rk (palette col) (col g) ≠ rk (palette col) (col g') := fun e =>
  h.2 (rk_inj (mem_palette col g) (mem_palette col g') e)

/-- Rows of two colours are no homecoming. -/
theorem no_home (hR : OnRows x col Ξ) (h : TwoOwn x col b g g') (H : ℝ) : ¬ HomeX x H := fun hH => by
  have h1 : H = Ξ - ((rk (palette col) (col g) : ℝ) + 1 / 2) := (hH.1 g h.1.1.1).symm.trans (hR g h.1.1.1)
  have h2 : H = Ξ - ((rk (palette col) (col g') : ℝ) + 1 / 2) := (hH.1 g' h.1.2.1).symm.trans (hR g' h.1.2.1)
  exact rk_ne h (by exact_mod_cast (show (rk (palette col) (col g) : ℝ) = rk (palette col) (col g') by linarith))

/-- If all followers in the view are on the rows of `X`, then `X` is the reading of the final phase, and it is legitimate. -/
theorem rows_reading {K : Finset (Fin m)} {X : ℝ} (right : ∀ q ∈ Q, Foll n q.1.1 → Right K X q)
    (hq : ∃ q ∈ Q, Foll n q.1.1) : Reading n K Q X ∧ Legit n K Q X := by
  obtain ⟨q₀, hq₀, hf₀⟩ := hq
  have off0 : ∀ q ∈ Q, Foll n q.1.1 → off K X q = 0 := fun q hq hf => SevenTrueBreaks.off_zero (right q hq hf)
  have nocall : ∀ q ∈ Q, Foll n q.1.1 → ∀ b, ¬ Calls n K Q X q b := by
    rintro q hq hf b ⟨-, -, ⟨h, -⟩ | ⟨h, -⟩⟩ <;> rw [off0 q hq hf] at h <;> exact lt_irrefl _ h
  have legit : Legit n K Q X := fun q hq hf b h => absurd h (nocall q hq hf b)
  refine ⟨⟨⟨⟨⟨q₀, hq₀, hf₀, right _ hq₀ hf₀⟩, fun q hq hf => ⟨by rw [off0 q hq hf, abs_zero]; norm_num,
      fun h => absurd (off0 q hq hf) h⟩, fun q hq _ _ hf _ b h => absurd h (nocall q hq hf b)⟩,
      fun q hq _ _ hf _ h => absurd (off0 q hq hf) h⟩, .inl legit, ?_⟩, legit⟩
  rintro X' ⟨⟨⟨q, hq, hf, h1⟩, -⟩, -⟩ -
  have h2 := right q hq hf
  unfold Right row at h1 h2
  linarith

/-- With all followers on their rows the rule SIGNAL lets the leader stay or sends it to `(b, X)`. -/
theorem rows_signal {K : Finset (Fin m)} {X u : ℝ} (right : ∀ q ∈ Q, Foll n q.1.1 → Right K X q)
    (hs : SignalStep σ n K Q b u X s) : s = (u, 0) ∨ s = (b, X) := by
  rcases hs with ⟨-, ⟨-, q, hq, hd, -⟩ | ⟨-, h⟩⟩ | ⟨-, ⟨-, q, hq, hd, -⟩ | ⟨-, h⟩⟩
  · exact absurd (right q hq hd.1) hd.2.2
  · exact .inl h
  · exact absurd (right q hq hd.1) hd.2.2
  · exact .inr h

/-- The same for the final phase: nobody calls. -/
theorem rows_call {K : Finset (Fin m)} {X u : ℝ} (right : ∀ q ∈ Q, Foll n q.1.1 → Right K X q)
    (hs : CallStep n K Q b u X s) : s = (u, 0) ∨ s = (b, X) := by
  rcases hs with ⟨-, h⟩ | ⟨-, ⟨-, k, ⟨q, hq, hf, -, hk⟩, -⟩ | ⟨-, ⟨-, h⟩ | ⟨-, h⟩⟩⟩
  · exact .inr h
  · exfalso
    rw [SevenTrueBreaks.off_zero (right q hq hf)] at hk
    rcases hk with ⟨-, h⟩ | ⟨-, h⟩ <;> norm_num at h
  · exact .inr h
  · exact .inl h

/-- The rule of a leader in a sound view, if the followers in the view are on the rows of `X`, and those of its half fix
`X`. -/
theorem rows_step {K : Finset (Fin m)} {X u : ℝ} {a : Fin m} (hS : Sound n K (insert ((u, 0), a) Q)) (hb : Base n b)
    (hw : Wide u b) (right : ∀ q ∈ Q, Foll n q.1.1 → Right K X q)
    (xi : ∀ X', (∀ q ∈ Q, Foll n q.1.1 → Own b q.1.1 → Good K X' q) → X' = X) (hq : ∃ q ∈ Q, Foll n q.1.1)
    (hs : Three.LeaderStep σ n K Q b u s) : s = (u, 0) ∨ s = (b, X) := by
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb hw => (hS.1 b hb q (Finset.mem_insert_of_mem hq) hw).1
  have own := (hS.1 b hb _ (Finset.mem_insert_self _ _) hw).2
  obtain ⟨reading, legit⟩ := rows_reading right hq
  unfold Three.LeaderStep at hs
  rw [hT] at hs
  rcases hs with ⟨-, h⟩ | ⟨-, ⟨⟨-, hB⟩, -⟩ | ⟨-, ⟨-, ⟨-, X', hJ, ht⟩ | ⟨-, h⟩⟩ | ⟨-, ⟨-, X', hX, ht⟩ |
    ⟨hno, -⟩⟩⟩⟩
  · exact .inl h
  · exfalso
    rcases hB with hB | ⟨l, hlQ, b₁, hb₁, -, hw₁, hB⟩
    · exact own hB
    · exact (hS.1 b₁ hb₁ l (Finset.mem_insert_of_mem hlQ) hw₁).2 hB
  · rw [xi X' hJ.2.1] at ht
    exact rows_signal right ht
  · exact .inl h
  · obtain ⟨q, hq, hf, h1⟩ := hX.1.1.1.1
    have h2 := right q hq hf
    unfold Right row at h1 h2
    rw [show X' = X by linarith] at ht
    exact rows_call right ht
  · exact absurd ⟨_, reading, legit⟩ hno

/-- In sound places all followers in the view of `i` are on the rows of `Ξ`, seen from the height of `i`. -/
theorem rows_right (hn : 5 ≤ n) (hc : Cells x e) (hR : OnRows x col Ξ) (hQ : Sight (lower (x i).2 x) col i Q)
    {K : Finset (Fin m)} {p : (ℝ × ℝ) × Fin m} (hS : Sound n K (insert p Q)) :
    ∀ q ∈ Q, Foll n q.1.1 → Right (palette col) (Ξ - (x i).2) q := by
  intro q hq hf
  obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
  have hj : Inner n (x j).1 := (Settle.inner_or hn hc j).resolve_right fun ⟨b₁, h1⟩ =>
    hf b₁ h1.1 (hS.1 b₁ h1.1 _ (Finset.mem_insert_of_mem hq) h1.2).1
  have h1 : (x j).2 = Ξ - ((rk (palette col) (col j) : ℝ) + 1 / 2) := hR j hj
  show (x j).2 - (x i).2 = Ξ - (x i).2 - ((rk (palette col) (col j) : ℝ) + 1 / 2)
  linarith

theorem in_sight (hl : Leads x b i) (hQ : Sight (lower (x i).2 x) col i Q) {f : Fin n} (hf : Inner n (x f).1) :
    (((x f).1, (x f).2 - (x i).2), col f) ∈ Q := by
  have hfi : f ≠ i := fun h => by rw [h] at hf; exact hf b hl.1 hl.2
  exact hQ.mem hfi

theorem rows_some (hl : Leads x b i) (hh : TwoOwn x col b g g') (hQ : Sight (lower (x i).2 x) col i Q) :
    ∃ q ∈ Q, Foll n q.1.1 := ⟨_, in_sight hl hQ hh.1.1.1, hh.1.1.1.foll⟩

/-- Two followers of the half of `b` with different colours fix `Ξ`. -/
theorem rows_xi (hl : Leads x b i) (hR : OnRows x col Ξ) (hh : TwoOwn x col b g g')
    (hQ : Sight (lower (x i).2 x) col i Q) {X' : ℝ}
    (hX : ∀ q ∈ Q, Foll n q.1.1 → Own b q.1.1 → Good (palette col) X' q) : X' = Ξ - (x i).2 := by
  obtain ⟨⟨⟨g1, g2⟩, g1', g2'⟩, -⟩ := id hh
  have a : (x g).2 - (x i).2 = X' ∨ (x g).2 - (x i).2 = X' - ((rk (palette col) (col g) : ℝ) + 1 / 2) :=
    hX _ (in_sight hl hQ g1) g1.foll g2
  have a' : (x g').2 - (x i).2 = X' ∨ (x g').2 - (x i).2 = X' - ((rk (palette col) (col g') : ℝ) + 1 / 2) :=
    hX _ (in_sight hl hQ g1') g1'.foll g2'
  have h1 : (x g).2 = Ξ - ((rk (palette col) (col g) : ℝ) + 1 / 2) := hR g g1
  have h2 : (x g').2 = Ξ - ((rk (palette col) (col g') : ℝ) + 1 / 2) := hR g' g1'
  exact xi_eq (rk_ne hh) (by linarith) (by linarith) a a'

/-- **In a good view a leader stays or goes towards `(b, Ξ)`**, whatever the other leader does. -/
theorem rows_rule (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x b i) (hR : OnRows x col Ξ) (hh : TwoOwn x col b g g')
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s)
    (hG : ∃ a ∈ palette col, Sound n (palette col) (insert (((x i).1, 0), a) Q)) :
    s = ((x i).1, 0) ∨ s = (b, Ξ - (x i).2) := by
  have hv := view_pts hQ
  rcases hs with ⟨⟨H, hH⟩, -⟩ | ⟨-, ⟨-, h, -, ⟨h', -⟩ | ⟨-, hs⟩⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b', hb', hw', hs⟩⟩⟩
  · exact absurd ((homeAt_iff hv).1 hH) (no_home hR hh _)
  · exact absurd hl.2 (h' b hl.1)
  · exact .inl hs
  · exact absurd hl.2 (h' b hl.1)
  obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
  rcases hs with ⟨⟨a, ha, hS⟩, hs⟩ | ⟨hno, -⟩
  swap
  · exact absurd hG hno
  exact rows_step hS hb' hw' (rows_right hn hc hR hQ hS) (fun X' hX => rows_xi hl hR hh hQ hX) (rows_some hl hh hQ) hs

/-- **The new target of a leader** whose followers rest on their rows: towards `(b, Ξ)`, or not further inside and not
higher. -/
theorem look_kind (hn : 5 ≤ n) (hc : Cells x e) (hb : b ≠ 0) (hl : Leads x b i) (hR : OnRows x col Ξ)
    (hh : TwoOwn x col b g g') (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s)
    (hT : Toward q (x i) z s) : (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (x i) (b, Ξ) β) ∨
      (min (2 / 5) (offs b (x i).1) ≤ offs b z.1 ∧ z.2 ≤ (x i).2) := by
  obtain ⟨β, b0, b1, rfl, -⟩ := hT
  by_cases hG : ∃ a ∈ palette col, Sound n (palette col) (insert (((x i).1, 0), a) Q)
  · rcases rows_rule hn hc hl hR hh hQ hs hG with rfl | rfl
    · refine .inr ⟨?_, ?_⟩
      · rw [part_fst, sub_self, mul_zero, add_zero]; exact min_le_right _ _
      · rw [part_snd]; exact le_of_eq (by ring)
    · exact .inl ⟨β, b0, b1, by rw [sub_add_cancel]⟩
  · obtain ⟨h1, h2, -⟩ := unsound_goes hn hl hb hQ rfl hs
      (fun ⟨H, hH⟩ => no_home hR hh H (by
        have := (homeAt_iff (n := n) (H := H) (v := 0) (SevenSpan.image_iff x)).1 hH
        rwa [add_zero] at this))
      (fun ⟨a, ha, hS⟩ => hG ⟨a, ha, by rw [Length.sight_insert _ hQ rfl]; exact Length.sound_down _ hS⟩)
    refine .inr ⟨?_, ?_⟩
    · rw [part_fst, offs_mix hb]; exact le_mix b0 b1 (min_le_right _ _) h1
    · rw [part_snd]; exact mix_le b0 b1 le_rfl (by show s.2 + (x i).2 ≤ _; linarith)

/-- **A break moves the target** of a leader that is not at `2/5`. -/
theorem look_moves (hn : 5 ≤ n) (hb : b ≠ 0) (hl : Leads x b i) (hq : 0 < q)
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) (hT : Toward q (x i) z s)
    (hH : ¬ ∃ H, HomeAt n (Finset.univ.image x) H)
    (hno : ¬ ∃ a ∈ palette col, Sound n (palette col) (Finset.univ.image fun j => (x j, if j = i then a else col j)))
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (ho : offs b (x i).1 < 0) :
    offs b (x i).1 ≤ offs b z.1 ∧ z.2 ≤ (x i).2 ∧ z ≠ x i := by
  obtain ⟨h1, h2, h3⟩ := unsound_goes hn hl hb hQ rfl hs hH hno
  rw [min_eq_right (by linarith)] at h1
  obtain ⟨β, b0, b1, hz, hd⟩ := hT
  refine ⟨?_, ?_, fun he => ?_⟩
  · rw [hz, part_fst, offs_mix hb]; exact le_mix b0 b1 le_rfl h1
  · rw [hz, part_snd]; exact mix_le b0 b1 le_rfl (by show s.2 + (x i).2 ≤ _; linarith)
  · rcases hd with rfl | hd
    · refine h3 hW (by linarith) ?_
      have e1 := congrArg Prod.fst (he.symm.trans hz)
      have e2 := congrArg Prod.snd (he.symm.trans hz)
      rw [part_fst] at e1
      rw [part_snd] at e2
      simp only at e1 e2
      exact Prod.ext (by show s.1 = _; linarith) (by show s.2 = 0; linarith)
    · rw [he] at hd
      have : Service.sqDist (x i) (x i) = 0 := by unfold Service.sqDist; ring
      rw [this] at hd
      nlinarith

/-! ## Where a leader inside can be -/

/-- The signal point of the follower `f`, seen from `(b, 0)`: how far outside, and how far below. -/
def arm (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (b : ℝ) (f : Fin n) : ℝ × ℝ :=
  (offs b (sig n (palette col).card b 0 (((e f : Fin n) : ℕ) - half n) (rk (palette col) (col f))).1,
    -(sig n (palette col).card b 0 (((e f : Fin n) : ℕ) - half n) (rk (palette col) (col f))).2)

theorem sig_up (κ : ℕ) (b Ξ u : ℝ) (k : ℕ) : sig n κ b Ξ u k = ((sig n κ b 0 u k).1, Ξ + (sig n κ b 0 u k).2) :=
  Prod.ext rfl (by unfold sig; simp only; ring)

/-- A signal point is below `Ξ`. -/
theorem arm_pos (hn : 5 ≤ n) (hc : Cells x e) (hb : Base n b) {f : Fin n} (hf : Inner n (x f).1) (ho : Own b (x f).1) :
    0 < (arm e col b f).2 := by
  have hu := Settle.inner_at hn hc hf
  obtain ⟨a, s, ha, ha2, hs, hv⟩ := col_offset hb ⟨(e f : ℕ), (e f).isLt, hu⟩ ho hf.foll
  unfold arm
  rw [← hu, hv]
  simp only
  rw [sig_eval n _ b 0 _ ha hs]
  obtain ⟨t0, t1⟩ := theta_mem ha ha2 (rk_pos (mem_palette col f)) (rk_le (palette col) (col f))
  have := Real.sin_pos_of_pos_of_lt_pi t0 (by linarith [Real.pi_pos])
  simp only
  linarith

/-- The possible places inside: on the ray of a follower, or at one of two points. -/
def Tag (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (b Ξ : ℝ) (g g' : Fin n) (p : ℝ × ℝ) : Fin n ⊕ Bool → Prop
  | .inl f => 0 < (arm e col b f).2 ∧ ∃ s, 0 < s ∧ offs b p.1 = s * (arm e col b f).1 ∧ Ξ - p.2 = s * (arm e col b f).2
  | .inr true => 0 < (arm e col b g).2 ∧ offs b p.1 = (arm e col b g).1 ∧ Ξ - p.2 = Ξ - rowOf col Ξ g' + (arm e col b g).2
  | .inr false => 0 < (arm e col b g').2 ∧ offs b p.1 = (arm e col b g').1 ∧ Ξ - p.2 = Ξ - rowOf col Ξ g + (arm e col b g').2

theorem row_lt (f : Fin n) : rowOf col Ξ f < Ξ := by
  have : (0 : ℝ) ≤ rk (palette col) (col f) := Nat.cast_nonneg _
  show Ξ - ((rk (palette col) (col f) : ℝ) + 1 / 2) < Ξ
  linarith

theorem Tag.below {p : ℝ × ℝ} {τ : Fin n ⊕ Bool} (h : Tag e col b Ξ g g' p τ) : p.2 < Ξ := by
  rcases τ with f | _ | _
  · obtain ⟨h0, s, s0, -, h2⟩ := h
    have := mul_pos s0 h0
    linarith
  · obtain ⟨h0, -, h2⟩ := h
    have := row_lt (col := col) (Ξ := Ξ) g
    linarith
  · obtain ⟨h0, -, h2⟩ := h
    have := row_lt (col := col) (Ξ := Ξ) g'
    linarith

/-- One tag, one direction. -/
theorem Tag.cross {p p' : ℝ × ℝ} {τ : Fin n ⊕ Bool} (h : Tag e col b Ξ g g' p τ) (h' : Tag e col b Ξ g g' p' τ) :
    offs b p'.1 * (Ξ - p.2) - (Ξ - p'.2) * offs b p.1 = 0 := by
  rcases τ with f | _ | _
  · obtain ⟨-, s, -, h1, h2⟩ := h
    obtain ⟨-, s', -, h1', h2'⟩ := h'
    rw [h1, h2, h1', h2']; ring
  · rw [h.2.1, h.2.2, h'.2.1, h'.2.2]; ring
  · rw [h.2.1, h.2.2, h'.2.1, h'.2.2]; ring

/-- **A leader inside its base in sound places** is on the ray from `(b, Ξ)` to the signal point of a follower of its half,
or, under a wrong reading, at the signal point of `g` or of `g'`. -/
theorem inside_place (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hb : b ≠ 0) (hl : Leads x b i) (hR : OnRows x col Ξ)
    (hh : TwoOwn x col b g g') (hin : offs b (x i).1 < 0) {a : Fin m}
    (hS : Sound n (palette col) (Finset.univ.image fun j => (x j, if j = i then a else col j))) :
    ∃ τ, Tag e col b Ξ g g' (x i) τ := by
  have mem : ∀ j, (x j, if j = i then a else col j) ∈ Finset.univ.image fun j => (x j, if j = i then a else col j) :=
    fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have off_b : (x i).1 ≠ b := fun h => by
    rw [h, offs_end hb, sub_self, mul_zero] at hin; exact lt_irrefl _ hin
  have gi : ∀ {f}, Inner n (x f).1 → f ≠ i := fun hf h => hf b hl.1 (h ▸ hl.2)
  have memf : ∀ {f}, Inner n (x f).1 → (x f, col f) ∈ Finset.univ.image fun j => (x j, if j = i then a else col j) :=
    fun {f} hf => by have := mem f; rwa [ite_eq_right (gi hf)] at this
  obtain ⟨hnear, Ξ', hK⟩ := hS
  have inner : ∀ {f}, Foll n (x f).1 → Inner n (x f).1 := fun {f} hf => (Settle.inner_or hn hc f).resolve_right
    fun ⟨b', hb'⟩ => hf b' hb'.1 (hnear b' hb'.1 _ (mem f) hb'.2).1
  have hrow : ∀ {f}, Inner n (x f).1 → (x f).2 = Ξ - ((rk (palette col) (col f) : ℝ) + 1 / 2) := fun {f} hf => hR f hf
  obtain ⟨⟨⟨g1, g2⟩, g1', g2'⟩, hne⟩ := id hh
  -- the signal point of a follower
  have hsig : ∀ {f}, Inner n (x f).1 → ∀ X, offs b (sigOf n (palette col) b X (x f, col f)).1 = (arm e col b f).1 ∧
      (sigOf n (palette col) b X (x f, col f)).2 = X - (arm e col b f).2 := fun {f} hf X => by
    unfold sigOf arm
    simp only
    rw [sig_up, ← Settle.inner_at hn hc hf]
    exact ⟨rfl, by simp only; ring⟩
  have ray : Ξ' = Ξ → Reach n (palette col) (Finset.univ.image fun j => (x j, if j = i then a else col j)) b Ξ' (x i) →
      ∃ τ, Tag e col b Ξ g g' (x i) τ := by
    rintro rfl (h | ⟨p, hp, p1, p2, ⟨s, s0, -, s1, s2⟩, -⟩)
    · exact absurd (congrArg Prod.fst h) off_b
    obtain ⟨f, -, rfl⟩ := Finset.mem_image.1 hp
    have hf := inner p1
    simp only [ite_eq_right (gi hf)] at s1 s2
    obtain ⟨e1, e2⟩ := hsig hf Ξ'
    have s0' : 0 < s := lt_of_le_of_ne s0 fun h => off_b (by rw [← h, zero_mul] at s1; linarith)
    refine ⟨.inl f, arm_pos hn hc hl.1 hf p2, s, s0', ?_, ?_⟩
    · rw [← e1, offs_end hb, offs_end hb, s1]; ring
    · rw [e2] at s2; linarith
  rcases hK with ⟨-, hf, hr⟩ | ⟨hf, hr⟩
  · have hreach := hr b hl.1 _ (mem i) hl.2
    -- a follower on its way down has the leader at its signal point
    have desc : ∀ {f}, Inner n (x f).1 → Own b (x f).1 → Good (palette col) Ξ' (x f, col f) ∨
        x i = sigOf n (palette col) b Ξ' (x f, col f) := fun {f} hf' ho => by
      refine (hf _ (memf hf') hf'.foll).imp_right ?_
      rintro ⟨b', hb', ho', -, p, hp, hw, hs⟩
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hp
      obtain rfl := SevenInsideReturns.half_one hn hodd hc hf' hl.1 hb' ho ho'
      obtain rfl := Settle.lead_one hn hc ⟨hb', hw⟩ hl
      exact hs
    rcases desc g1 g2 with a1 | a1 <;> rcases desc g1' g2' with a2 | a2
    · exact ray (xi_eq (rk_ne hh) (hrow g1) (hrow g1') a1 a2) hreach
    · -- `g'` on its way
      obtain ⟨e1, e2⟩ := hsig g1' Ξ'
      rcases a1 with a1 | a1
      · have a1 : (x g).2 = Ξ' := a1
        refine ⟨.inr false, arm_pos hn hc hl.1 g1' g2', by rw [a2]; exact e1, ?_⟩
        rw [a2, e2, ← hR g g1, a1]; ring
      · have a1 : (x g).2 = Ξ' - ((rk (palette col) (col g) : ℝ) + 1 / 2) := a1
        exact ray (by linarith [hrow g1]) hreach
    · obtain ⟨e1, e2⟩ := hsig g1 Ξ'
      rcases a2 with a2 | a2
      · have a2 : (x g').2 = Ξ' := a2
        refine ⟨.inr true, arm_pos hn hc hl.1 g1 g2, by rw [a1]; exact e1, ?_⟩
        rw [a1, e2, ← hR g' g1', a2]; ring
      · have a2 : (x g').2 = Ξ' - ((rk (palette col) (col g') : ℝ) + 1 / 2) := a2
        exact ray (by linarith [hrow g1']) hreach
    · -- one leader cannot signal to two followers
      exfalso
      have hu := Settle.inner_at hn hc g1
      have hu' := Settle.inner_at hn hc g1'
      have h1 := SevenMixed.sig_col hl.1 ⟨(e g : ℕ), (e g).isLt, hu⟩ g2 g1.foll ⟨(e g' : ℕ), (e g').isLt, hu'⟩ g2' g1'.foll
        (rk_pos (mem_palette col g)) (rk_le (palette col) (col g)) (rk_pos (mem_palette col g'))
        (rk_le (palette col) (col g')) (congrArg Prod.fst (a1.symm.trans a2))
      rw [hu, hu'] at h1
      have h2 : ((e g : ℕ) : ℝ) = (e g' : ℕ) := by linarith
      have h3 : g = g' := e.injective (Fin.ext (by exact_mod_cast h2))
      exact hne (by rw [h3])
  · have hli := hr b hl.1 _ (mem i) hl.2
    rcases hli with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨hall, h | ⟨-, h, -⟩⟩
    · exact absurd h off_b
    · exact absurd (congrArg Prod.fst h) off_b
    · exact absurd h off_b
    · refine ray ?_ h
      have a1 : (x g).2 = Ξ' - ((rk (palette col) (col g) : ℝ) + 1 / 2) := hall _ (memf g1) g1.foll
      linarith [hrow g1]
    · exact absurd h off_b

end grid

/-! ## The cone -/

section cone

variable {b Ξ o d β : ℝ} {p z : ℝ × ℝ}

/-- Not above `Ξ`, and seen from `(b, Ξ)` not less steep than the point `o` outside and `d` below (`o < 0 < d`). -/
def Cone (b Ξ o d : ℝ) (p : ℝ × ℝ) : Prop := p.2 ≤ Ξ ∧ 0 ≤ offs b p.1 * d - (Ξ - p.2) * o

/-- Strictly steeper, or the point `(b, Ξ)`. -/
def Past (b Ξ o d : ℝ) (p : ℝ × ℝ) : Prop :=
  p.2 ≤ Ξ ∧ (0 < offs b p.1 * d - (Ξ - p.2) * o ∨ (offs b p.1 = 0 ∧ p.2 = Ξ))

/-- What goes down and out, or straight towards `(b, Ξ)`, does not leave `X`. -/
structure Kept (b Ξ : ℝ) (X : ℝ × ℝ → Prop) : Prop where
  down : ∀ p z, X p → min (2 / 5) (offs b p.1) ≤ offs b z.1 → z.2 ≤ p.2 → X z
  home : ∀ p β, X p → 0 ≤ β → β ≤ 1 → X (partWay p (b, Ξ) β)

theorem offs_home (hb : b ≠ 0) (p : ℝ × ℝ) (β : ℝ) : offs b (partWay p (b, Ξ) β).1 = (1 - β) * offs b p.1 ∧
    Ξ - (partWay p (b, Ξ) β).2 = (1 - β) * (Ξ - p.2) := by
  have h0 : offs b b = 0 := by rw [offs_end hb, sub_self, mul_zero]
  constructor
  · rw [part_fst, offs_mix hb, h0]; ring
  · rw [part_snd]; ring

theorem Past.cone (h : Past b Ξ o d p) : Cone b Ξ o d p := by
  refine ⟨h.1, ?_⟩
  rcases h.2 with h | ⟨h1, h2⟩
  · exact h.le
  · rw [h1, h2, sub_self, zero_mul, zero_mul, sub_zero]

/-- Down and out from the base column or from outside is past every direction inside. -/
theorem past_out (ho : o < 0) (hd : 0 < d) (hz : z.2 ≤ Ξ) (h : 0 ≤ offs b z.1) : Past b Ξ o d z := by
  refine ⟨hz, ?_⟩
  have h1 : 0 ≤ offs b z.1 * d := mul_nonneg h hd.le
  have h2 : 0 ≤ (Ξ - z.2) * -o := mul_nonneg (by linarith) (by linarith)
  rcases h.eq_or_lt with h | h
  · rcases hz.eq_or_lt with hz | hz
    · exact .inr ⟨h.symm, hz⟩
    · left
      have : 0 < (Ξ - z.2) * -o := mul_pos (by linarith) (by linarith)
      linarith
  · left
    have : 0 < offs b z.1 * d := mul_pos h hd
    linarith

theorem min_out (h : 0 ≤ offs b p.1) (h' : min (2 / 5) (offs b p.1) ≤ offs b z.1) : 0 ≤ offs b z.1 :=
  (le_min (by norm_num) h).trans h'

theorem kept_cone (hb : b ≠ 0) (ho : o < 0) (hd : 0 < d) : Kept b Ξ (Cone b Ξ o d) where
  down := fun p z h h1 h2 => by
    by_cases h0 : 0 ≤ offs b p.1
    · exact (past_out ho hd (h2.trans h.1) (min_out h0 h1)).cone
    · rw [min_eq_right (by linarith [not_le.1 h0])] at h1
      have a1 := mul_nonneg (sub_nonneg.2 h1) hd.le
      have a2 := mul_nonneg (sub_nonneg.2 h2) (neg_nonneg.2 ho.le)
      exact ⟨h2.trans h.1, by linarith [h.2]⟩
  home := fun p β h b0 b1 => by
    obtain ⟨e1, e2⟩ := offs_home (Ξ := Ξ) hb p β
    have a1 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h.1)
    have a2 := mul_nonneg (sub_nonneg.2 b1) h.2
    refine ⟨by linarith, ?_⟩
    rw [e1, e2]; linarith

theorem kept_past (hb : b ≠ 0) (ho : o < 0) (hd : 0 < d) : Kept b Ξ (Past b Ξ o d) where
  down := fun p z h h1 h2 => by
    by_cases h0 : 0 ≤ offs b p.1
    · exact past_out ho hd (h2.trans h.1) (min_out h0 h1)
    · rw [min_eq_right (by linarith [not_le.1 h0])] at h1
      have a1 := mul_nonneg (sub_nonneg.2 h1) hd.le
      have a2 := mul_nonneg (sub_nonneg.2 h2) (neg_nonneg.2 ho.le)
      rcases h.2 with h3 | ⟨h3, -⟩
      · exact ⟨h2.trans h.1, .inl (by linarith)⟩
      · exact absurd h3.ge h0
  home := fun p β h b0 b1 => by
    obtain ⟨e1, e2⟩ := offs_home (Ξ := Ξ) hb p β
    have a1 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h.1)
    refine ⟨by linarith, ?_⟩
    rw [e1, e2]
    rcases h.2 with h3 | ⟨h3, h4⟩
    · rcases b1.eq_or_lt with rfl | b1
      · right; rw [sub_self, zero_mul] at e2 ⊢; exact ⟨rfl, by linarith⟩
      · left
        have := mul_pos (sub_pos.2 b1) h3
        linarith
    · right; rw [h3, mul_zero]; rw [h4, sub_self, mul_zero] at e2; exact ⟨rfl, by linarith⟩

theorem kept_out (hb : b ≠ 0) : Kept b Ξ fun p => 0 ≤ offs b p.1 where
  down := fun _ _ h h1 _ => min_out h h1
  home := fun p β h _ b1 => by
    show 0 ≤ offs b _
    rw [(offs_home (Ξ := Ξ) hb p β).1]; exact mul_nonneg (sub_nonneg.2 b1) h

theorem cone_mix (hb : b ≠ 0) (h : Cone b Ξ o d p) (h' : Cone b Ξ o d z) (b0 : 0 ≤ β) (b1 : β ≤ 1) :
    Cone b Ξ o d (partWay p z β) := by
  refine ⟨mix_le b0 b1 h.1 h'.1, ?_⟩
  rw [part_fst, part_snd, offs_mix hb]
  have a1 := mul_nonneg (sub_nonneg.2 b1) h.2
  have a2 := mul_nonneg b0 h'.2
  linarith

/-- **A break leaves the edge of the cone.** -/
theorem past_of (ho : o < 0) (hd : 0 < d) (h : Cone b Ξ o d p) (h1 : offs b p.1 ≤ offs b z.1) (h2 : z.2 ≤ p.2)
    (hne : offs b z.1 ≠ offs b p.1 ∨ z.2 ≠ p.2) : Past b Ξ o d z := by
  refine ⟨h2.trans h.1, .inl ?_⟩
  have a1 := mul_nonneg (sub_nonneg.2 h1) hd.le
  have a2 := mul_nonneg (sub_nonneg.2 h2) (neg_nonneg.2 ho.le)
  have a3 := h.2
  rcases hne with hne | hne
  · have := mul_pos (sub_pos.2 (lt_of_le_of_ne h1 hne.symm)) hd
    linarith
  · have := mul_pos (sub_pos.2 (lt_of_le_of_ne h2 hne)) (neg_pos.2 ho)
    linarith

end cone

/-! ## The run -/

section runs

open SevenOver (Looking unit_event)
open SevenSpacedReturns (carry)
open SevenCalls (Even even_of)
open SevenInsideReturns (same_abs)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b Ξ : ℝ} {l g g' : Fin w.1.n}

theorem two_at (D : Even r α c e) {t : ℕ} (t' : ℕ) (h : TwoOwn (placesAt r α c t) w.1.col b g g') :
    TwoOwn (placesAt r α c t') w.1.col b g g' := by
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := h
  exact ⟨⟨⟨D.inner t' h1, by rw [same_abs D t' h1]; exact h2⟩, D.inner t' h3, by rw [same_abs D t' h3]; exact h4⟩, h5⟩

theorem looking (D : Even r α c e) {t : ℕ} (h : r.Looks t l) : Looking r α c t l :=
  (unit_event D.pos D.adm D.n5 D.two (D.stay t).framed).2.2 l h

/-- **One event**: the place stays in a convex set `C` and the target in its part `X`, if both are `Kept`. -/
theorem kept_next (D : Even r α c e) {C X : ℝ × ℝ → Prop} (hX : Kept b Ξ X) (hXC : ∀ p, X p → C p)
    (hC : ∀ p z β, C p → C z → 0 ≤ β → β ≤ 1 → C (partWay p z β)) {t : ℕ} (hl : Leads (placesAt r α c t) b l)
    (hh : TwoOwn (placesAt r α c t) w.1.col b g g') (hR : OnRows (placesAt r α c t) w.1.col Ξ)
    (h : C (placesAt r α c t l) ∧ X (aimsAt r α c t l)) :
    C (placesAt r α c (t + 1) l) ∧ X (aimsAt r α c (t + 1) l) := by
  rcases D.event t l with ⟨β, b0, b1, h1, h2⟩ | ⟨hx, hy, -, Q, σ, s, hQ, hs, hT⟩
  · rw [h1, h2]; exact ⟨hC _ _ β h.1 (hXC _ h.2) b0 b1, h.2⟩
  · have hp : X (placesAt r α c t l) := by rw [← hy]; exact h.2
    refine ⟨by rw [hx]; exact h.1, ?_⟩
    rcases look_kind D.n5 (D.cells t) (D.ne0 hl.1) hl hR hh hQ hs hT with ⟨β, b0, b1, hz⟩ | ⟨h1, h2⟩
    · rw [hz]; exact hX.home _ β hp b0 b1
    · exact hX.down _ _ hp h1 h2

/-- **Who is on its base column or outside does not come inside again**, while its followers rest on their rows. -/
theorem stays_out (D : Even r α c e) {s t : ℕ} (hst : s ≤ t) (hl : Leads (placesAt r α c s) b l)
    (hh : TwoOwn (placesAt r α c s) w.1.col b g g') (hR : ∀ u, s ≤ u → u < t → OnRows (placesAt r α c u) w.1.col Ξ)
    (hs : r.Looks s l) (h : 0 ≤ offs b (placesAt r α c s l).1) : 0 ≤ offs b (placesAt r α c t l).1 := by
  have hb := D.ne0 hl.1
  refine (carry (S := fun u => 0 ≤ offs b (placesAt r α c u l).1 ∧ 0 ≤ offs b (aimsAt r α c u l).1) hst
    ⟨h, by rw [(looking D hs).2.1]; exact h⟩ fun u h1 h2 hu => ?_).1
  exact kept_next D (C := fun p => 0 ≤ offs b p.1) (X := fun p => 0 ≤ offs b p.1) (kept_out hb) (fun _ h => h)
    (fun p z β a1 a2 b0 b1 => by
      show 0 ≤ offs b _
      rw [part_fst, offs_mix hb]; exact le_mix b0 b1 a1 a2)
    (D.lead u hl) (two_at D u hh) (hR u h1 h2) hu

/-- **Steeper after a break.**  The leader looks at `d` inside and below `Ξ`, begins a break at `a`, and looks at `v`; the
followers rest on their rows.  If it is inside at `v` too, then on a strictly steeper direction from `(b, Ξ)`.  What it sees
in between, and what the other leader does, is free. -/
theorem steeper (D : Even r α c e) {d a v : ℕ} (hda : d ≤ a) (hav : a < v) (hl : Leads (placesAt r α c d) b l)
    (hh : TwoOwn (placesAt r α c d) w.1.col b g g') (hR : ∀ u, d ≤ u → u < v → OnRows (placesAt r α c u) w.1.col Ξ)
    (hd : r.Looks d l) (ha : LeadLooks r α c a l) (hno : ¬ Sees r α c a l) (hv : r.Looks v l)
    (h1 : offs b (placesAt r α c d l).1 < 0) (h2 : (placesAt r α c d l).2 < Ξ) (h3 : offs b (placesAt r α c v l).1 < 0) :
    0 < offs b (placesAt r α c v l).1 * (Ξ - (placesAt r α c d l).2) -
      (Ξ - (placesAt r α c v l).2) * offs b (placesAt r α c d l).1 := by
  have hb := D.ne0 hl.1
  have hd0 : 0 < Ξ - (placesAt r α c d l).2 := sub_pos.2 h2
  generalize ho' : offs b (placesAt r α c d l).1 = o at h1
  generalize hd' : Ξ - (placesAt r α c d l).2 = q at hd0
  have mix : ∀ p z β, Cone b Ξ o q p → Cone b Ξ o q z → 0 ≤ β → β ≤ 1 → Cone b Ξ o q (partWay p z β) :=
    fun p z β a1 a2 b0 b1 => cone_mix hb a1 a2 b0 b1
  have c0 : Cone b Ξ o q (placesAt r α c d l) := ⟨h2.le, by rw [ho', hd']; exact le_of_eq (by ring)⟩
  obtain ⟨c1, c2⟩ := carry (S := fun u => Cone b Ξ o q (placesAt r α c u l) ∧ Cone b Ξ o q (aimsAt r α c u l)) hda
    ⟨c0, by rw [(looking D hd).2.1]; exact c0⟩ fun u a1 a2 hu =>
      kept_next D (kept_cone hb h1 hd0) (fun _ h => h) mix (D.lead u hl) (two_at D u hh) (hR u a1 (by omega)) hu
  -- the break
  have key : Cone b Ξ o q (placesAt r α c (a + 1) l) ∧ Past b Ξ o q (aimsAt r α c (a + 1) l) := by
    obtain ⟨hx, -, -, Q, σ, s, hQ, hs, hT⟩ := looking D ha.1
    refine ⟨by rw [hx]; exact c1, ?_⟩
    have hla := D.lead a hl
    by_cases h0 : 0 ≤ offs b (placesAt r α c a l).1
    · rcases look_kind D.n5 (D.cells a) hb hla (hR a hda hav) (two_at D a hh) hQ hs hT with ⟨β, b0, b1, hz⟩ | ⟨e1, e2⟩
      · rw [hz]
        have hp : Past b Ξ o q (placesAt r α c a l) := past_out h1 hd0 c1.1 h0
        exact (kept_past hb h1 hd0).home _ β hp b0 b1
      · exact past_out h1 hd0 (e2.trans c1.1) (min_out h0 e1)
    · obtain ⟨e1, e2, e3⟩ := look_moves D.n5 hb hla (div_pos D.pos (D.stay a).1) hQ hs hT (fun h => hno (.inl h))
        (fun h => hno (.inr h)) ha.2.2 (not_le.1 h0)
      refine past_of h1 hd0 c1 e1 e2 ?_
      by_contra hcon
      push Not at hcon
      exact e3 (Prod.ext (SevenReturns.offs_inj hb hcon.1) hcon.2)
  obtain ⟨-, c3⟩ := carry (S := fun u => Cone b Ξ o q (placesAt r α c u l) ∧ Past b Ξ o q (aimsAt r α c u l))
    (Nat.succ_le_of_lt hav) key fun u a1 a2 hu =>
      kept_next D (kept_past hb h1 hd0) (fun _ h => h.cone) mix (D.lead u hl) (two_at D u hh) (hR u (by omega) a2) hu
  rw [(looking D hv).2.1] at c3
  exact c3.2.resolve_right fun h => h3.ne h.1

/-- In a sequence of returns the good view of an earlier one is not after the break of a later one. -/
theorem order {N : ℕ} {a d : ℕ → ℕ} (hR : Returns r α c l N a d) {i j : ℕ} (hij : i < j) (hj : j < N) : d i ≤ a j := by
  induction j, hij using Nat.le_induction with
  | base => exact hR.2 i hj
  | succ j _ ih => exact ((ih (by omega)).trans (hR.1 j (by omega)).1.le).trans (hR.2 j hj)

theorem order_le {N : ℕ} {a d : ℕ → ℕ} (hR : Returns r α c l N a d) {i j : ℕ} (hij : i ≤ j) (hj : j < N) : d i ≤ d j := by
  rcases hij.eq_or_lt with rfl | h
  · exact le_rfl
  · exact (order hR h hj).trans (hR.1 j hj).1.le

/-- **At most `n + 2` returns from the inside**, even `n`.  `a i < d i` are the times of a sequence of returns, and at every
good view `d i` the leader is inside its base.  HYPOTHESES: from the first good view to the last one the followers rest on the
rows of one `Ξ`, and two followers of the half of the leader have different colours.  The other leader is free. -/
theorem inside_returns (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hodd : ¬ Odd w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hl : Leads (placesAt r α c 0) b l)
    (hh : TwoOwn (placesAt r α c 0) w.1.col b g g') {N : ℕ} {a d : ℕ → ℕ} (hR : Returns r α c l N a d)
    (hrow : ∀ i < N, ∀ t, d 0 ≤ t → t ≤ d i → OnRows (placesAt r α c t) w.1.col Ξ)
    (hin : ∀ i < N, offs b (placesAt r α c (d i) l).1 < 0) : N ≤ w.1.n + 2 := by
  obtain ⟨e, D⟩ := even_of hδ hr hn h2 hodd hF
  have hb := D.ne0 hl.1
  have tag : ∀ i : Fin N, ∃ τ, Tag e w.1.col b Ξ g g' (placesAt r α c (d i) l) τ := fun i => by
    have rows := hrow i i.isLt _ (order_le hR (Nat.zero_le _) i.isLt) le_rfl
    rcases (hR.1 i i.isLt).2.2.2.1 with ⟨H, h⟩ | ⟨a', -, h⟩
    · exact absurd ((Even.home_iff _ H).1 h) (no_home rows (two_at D _ hh) H)
    · exact inside_place D.n5 D.even (D.cells _) hb (D.lead _ hl) rows (two_at D _ hh) (hin i i.isLt) h
  choose τ hτ using tag
  have apart : ∀ i j : Fin N, i < j → τ i ≠ τ j := fun i j hij he => by
    have hj := hτ j
    rw [← he] at hj
    have h0 := (hτ i).cross hj
    obtain ⟨p1, ⟨p2, p3⟩, p4, -⟩ := hR.1 j j.isLt
    have := steeper D (order hR hij j.isLt) p1 (D.lead _ hl) (two_at D _ hh)
      (fun u u1 u2 => hrow j j.isLt u ((order_le hR (Nat.zero_le _) i.isLt).trans u1) u2.le)
      (hR.1 i i.isLt).2.2.1.1 p2 p3 p4.1 (hin i i.isLt) (hτ i).below (hin j j.isLt)
    linarith
  have inj : Function.Injective τ := fun i j he => by
    rcases lt_trichotomy i j with h | h | h
    · exact absurd he (apart i j h)
    · exact h
    · exact absurd he.symm (apart j i h)
  simpa using Fintype.card_le_of_injective τ inj

/-- **All returns but the first `n + 2` find the leader exactly on its base column**, even `n`, under the hypotheses of
`inside_returns`, but with no condition on the place of the leader. -/
theorem later_on_column (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hodd : ¬ Odd w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hl : Leads (placesAt r α c 0) b l)
    (hh : TwoOwn (placesAt r α c 0) w.1.col b g g') {N : ℕ} {a d : ℕ → ℕ} (hR : Returns r α c l N a d)
    (hrow : ∀ i < N, ∀ t, d 0 ≤ t → t ≤ d i → OnRows (placesAt r α c t) w.1.col Ξ) {i : ℕ} (hi : i < N)
    (hni : w.1.n + 2 ≤ i) : (placesAt r α c (d i) l).1 = b := by
  obtain ⟨e, D⟩ := even_of hδ hr hn h2 hodd hF
  have hb := D.ne0 hl.1
  have hli := D.lead (d i) hl
  have hle : offs b (placesAt r α c (d i) l).1 ≤ 0 := by
    have rows := hrow i hi _ (order_le hR (Nat.zero_le _) hi) le_rfl
    rcases (hR.1 i hi).2.2.2.1 with ⟨H, h⟩ | ⟨a', -, h⟩
    · exact absurd ((Even.home_iff _ H).1 h) (no_home rows (two_at D _ hh) H)
    · refine not_lt.1 fun ho => (h.1 b hl.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)) hli.2).2 ?_
      exact SevenStretch.outside_of_offs hb ho
  refine SevenOver.offs_zero (le_antisymm hle (not_lt.1 fun hlt => ?_))
  have := inside_returns hδ hr hn h2 hodd hF hl hh (N := i + 1) (a := a) (d := d)
    ⟨fun j hj => hR.1 j (by omega), fun j hj => hR.2 j (by omega)⟩ (fun j hj => hrow j (by omega)) fun j hj => by
      by_contra h0
      exact absurd (stays_out D (order_le hR (Nat.le_of_lt_succ hj) hi) (D.lead _ hl) (two_at D _ hh)
        (fun u u1 u2 => hrow i hi u ((order_le hR (Nat.zero_le _) (by omega)).trans u1) u2.le)
        (hR.1 j (by omega)).2.2.1.1 (not_lt.1 h0)) (not_le.2 hlt)
  omega

/-- The same for slow returns, with any pause `E`. -/
theorem slow_later_on_column (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hodd : ¬ Odd w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hl : Leads (placesAt r α c 0) b l) (hh : TwoOwn (placesAt r α c 0) w.1.col b g g') {E N : ℕ} {a d : ℕ → ℕ}
    (hR : SevenSlowReturns.Slow r α c l E N a d)
    (hrow : ∀ i < N, ∀ t, d 0 ≤ t → t ≤ d i → OnRows (placesAt r α c t) w.1.col Ξ) {i : ℕ} (hi : i < N)
    (hni : w.1.n + 2 ≤ i) : (placesAt r α c (d i) l).1 = b :=
  later_on_column hδ hr hn h2 hodd hF hl hh hR.1 hrow hi hni

end runs

end SevenRayReturns

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

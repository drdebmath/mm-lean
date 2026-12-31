module

public import MobilityMatters.Survey.Separation.Async.SevenLateLooks

@[expose] public section

/-!
# Seventh revision for `separation/async`: the history of a leader between two levels (items (1) and (2) of `SevenDrift`)

Hub task 7206.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**`SevenDrift.LowWide` is NOT decided here, neither proved nor refuted.**  The two steps about one
leader that the task asks for first are proved only in weaker forms, for an end base (`b ≠ 0`, so for even `n`).  Item (1): only
for a low follower of the leader's own half and while the leader is strictly inside its base; that a leader goes down again only
when the whole team is on one level is not proved.  Item (2): only from a `Kept` state and without a dive.

`κ` is the number of colours; heights are in grid units; `offs` is the offset of a leader from its base, negative inside.

| source | Lean | status |
|---|---|---|
| the followers' half of `Span`, with free constants | `SevenDrift.LowWide C₁ C₂` | STATED ONLY (there), OPEN for large constants; not used here |
| item (1), one *Look*: a leader inside its base, with a follower of its **own half** more than `3/4` below it, gets a target more than `3/4` above that follower | `SevenLowWide.low_look` | PROVED; premises: the cells (`FCol`), `n ≥ 5`, `b ≠ 0`, the leader strictly inside (`offs < 0`), the follower an inner one of its own half and more than `3/4` below it |
| item (1), runs: if such a follower does not rise, all this stays, up to the time when the leader is no longer strictly inside its base | `SevenLowWide.low_keeps` | PROVED; premises: `Framed` at time 0, `n ≥ 5`, two colours, at the first time `Leads`, `Inner`, `Own` and `Low`, and `offs < 0` at every time of the stretch before the last |
| item (2) as the task words it: a target below the true row needs a leader that has just gone down | | neither proved nor refuted on runs: it fails from a planted state by a computation (not exact, not in Lean), see below; whether a run from a frame reaches that state is not known |
| item (2), corrected, geometry: in the disc of `Ξ₀` a leader shows under `Ξ ≤ Ξ₀` true ranks only, and `Ξ = Ξ₀` | `SevenLowWide.InDisc.right` | PROVED, `b ≠ 0` |
| the way to the base and the way on a ray to a true signal point keep a leader in the disc | `SevenLowWide.Kept.home`, `SevenLowWide.Kept.ray` | PROVED |
| item (2), corrected, runs: this stays true while every new target of the leader has the height of its place and is not further inside | `SevenLowWide.kept_run`, `SevenLowWide.true_rank` | PROVED; premises: `Framed` at time 0, `n ≥ 5`, two colours, `b ≠ 0`, `Kept` at the first time, and the stated premise on the new targets; for `true_rank` also that the leader stands on the signal point of an own follower's column for a rank `k` of the palette under `Ξ ≤ Ξ₀`.  The numbering `e` of the columns is arbitrary: the rank is the true one if `e` is that of the run |
| a signal that a follower obeys: sound places are the places of a service under the same `Ξ`, or all followers are on their rows; the nearer ones of the half are on their rows | `SevenLowWide.gate_same` | PROVED; premises in the statement, among them one other follower of the half that is good under `Ξ` |
| `PhiDrops`, `FewReturns`, `Span`, `FirstTargets`, `LowLooks`, `RowOver`, `SevenRowEven.InsideEnds`, `SevenRowEven.CrossEnds` (all false), `StartEnds`, `StartLength` | | not used here |

## What the corrected items say, and what they do not

* `low_keeps` needs the low follower in the half of the leader.  A leader also goes out for a low follower of the *other*
  half; that case is not covered.  The stretch ends when the leader reaches its base column or passes it.
* `low_keeps` is a floor for the targets: `l` may still go down, to more than `3/4` above `f`.
* It is not shown that a run reaches a `Low` or a `Kept` state, and `gate_same` is not joined to the theorems on runs.
* `true_rank` leaves two causes for a wrong rank: the leader has gone down or inwards since its last sound *Look*, or the
  common `Ξ` has risen above `Ξ₀`.  The second cause is the one that item (2) of `SevenDrift` overlooks.

## Item (2) without a dive (computed with the literal rules, NOT in Lean)

`n = 6`, two colours; near followers of rank 2 (left) and 1 (right), far ones 1 (left) and 2 (right), leaders of rank 1.
Both leaders serve their near followers rightly under `Ξ = 0`; these stop `ε = (sin 60° - sin 30°)/3 = 0.122` above their
rows.  An old target of the far right follower makes the views unsound; both leaders go **out**, none goes down.  Then all
places are sound under `Ξ = ε`, and the left leader passes the signal point of its far follower for the wrong rank 2,
which obeys.  The old targets were planted: **it is not known that a run from a frame reaches this state.**

## Search: evidence, not a proof

Own C++ port of the literal rules, long double, tolerance `10⁻¹¹`, **not exact arithmetic**, about 24 CPU-minutes.  The 12
*Looks* of `SevenLowLooks.bad_run` that were replayed agree.  Control: from planted old targets (`n = 5`) it finds the
endless drift of task 7191, more than 15 units deep, in at most 8 CPU-seconds.  Even `n`, planted old targets: `n = 6`, two colours, all
28 colourings: the highest final place is at most `3.75` lower; three colours, all 48: `4.5` (`5.5` with more slack in the
old targets); `n = 8`, 28 random colourings: `2.5` (two colours) and `3.5` (three).  We read this
as at most one further round below the planted slack; no second one was seen.  From the start of `bad_run` the lowest target is `3.5` below the start.  Limits: every run was cut by time, none was exhausted; states
with a leader strictly outside its base were dropped; **the control on the fault of task 7160 was not run**, and
`SevenPhi.bad_run` was not used as a start.

## What is left (a flat list)

1. `LowWide` for some constants, even `n`: by `SevenDrift.few_span`, a bound on the new targets of one follower before the first
   complete break.  The route we see is a bound on the number of times the team comes to one level again.
2. Item (1) when the only low followers are in the other half, and after the leader has reached its base column.
3. A bound on the total rise of the common `Ξ` without a dive (one rise is less than `1/3` in the example above).
4. Item (3), the margin `√3/6 - 1/4`: not examined further here.
5. Whether a run from a frame reaches the planted state of the example.
6. The first half of item (1), that a leader goes down again only when the whole team is on one level: not proved in any form.
7. The search control on the fault of task 7160, and `SevenPhi.bad_run` as a start: not run.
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

namespace SevenLowWide

open SevenSpan (Look plc tgt)

/-! ## Signal points -/

section points

variable {n m κ k k' : ℕ} {b Ξ Ξ' v v' : ℝ}

/-- **A signal point tells the column and the rank**, by its abscissa alone. -/
theorem sig_tells (hb : Base n b) (hv : OnCol n v) (ho : Own b v) (hf : Foll n v) (k1 : 1 ≤ k) (k2 : k ≤ κ)
    (hv' : OnCol n v') (ho' : Own b v') (hf' : Foll n v') (k1' : 1 ≤ k') (k2' : k' ≤ κ)
    (h : (sig n κ b Ξ v k).1 = (sig n κ b Ξ' v' k').1) : v = v' ∧ k = k' := by
  obtain ⟨i, s, hi, hi2, hs, rfl⟩ := col_offset hb hv ho hf
  obtain ⟨i', s', hi', hi2', hs', rfl⟩ := col_offset hb hv' ho' hf'
  rw [sig_eval n κ b Ξ k hi hs, sig_eval n κ b Ξ' k' hi' hs'] at h
  obtain ⟨t0, t1⟩ := theta_mem hi hi2 k1 k2
  obtain ⟨t0', t1'⟩ := theta_mem hi' hi2' k1' k2'
  have c0 := Real.cos_pos_of_mem_Ioo ⟨by linarith, t1⟩
  have c0' := Real.cos_pos_of_mem_Ioo ⟨by linarith, t1'⟩
  simp only at h
  have hss : s = s' ∧ Real.cos (theta n κ i k) = Real.cos (theta n κ i' k') := by
    rcases hs with rfl | rfl <;> rcases hs' with rfl | rfl
    · exact ⟨rfl, by linarith⟩
    · exfalso; linarith
    · exfalso; linarith
    · exact ⟨rfl, by linarith⟩
  have ht := Real.injOn_cos ⟨t0.le, by linarith [Real.pi_pos]⟩ ⟨t0'.le, by linarith [Real.pi_pos]⟩ hss.2
  obtain ⟨rfl, rfl⟩ := theta_inj hi hi' (by omega) k1 k2 k1' k2' ht
  exact ⟨by rw [hss.1], rfl⟩

/-- A signal point is on the circle of radius `1/3`, off the base column and strictly below `Ξ`. -/
theorem sig_circle (hb : Base n b) (hv : OnCol n v) (ho : Own b v) (hf : Foll n v) (k1 : 1 ≤ k) (k2 : k ≤ κ) :
    ((sig n κ b Ξ v k).1 - b) ^ 2 + ((sig n κ b Ξ v k).2 - Ξ) ^ 2 = 1 / 9 ∧ (sig n κ b Ξ v k).1 ≠ b ∧
      (sig n κ b Ξ v k).2 < Ξ := by
  obtain ⟨s, θ, hs, ⟨t0, t1⟩, e⟩ := SevenFirstTargets.signal_form hb hv ho hf k1 k2 Ξ
  have c0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, t1⟩
  have d0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi t0 (by linarith [Real.pi_pos])
  have q := Real.sin_sq_add_cos_sq θ
  rw [e]
  refine ⟨?_, ?_, by simp only; linarith⟩
  · rcases hs with rfl | rfl <;> simp only <;> nlinarith
  · rcases hs with rfl | rfl <;> simp only <;> intro h <;> linarith

/-- No signal point is more than `1/3` below `Ξ`. -/
theorem sig_floor (n κ k : ℕ) (b Ξ v : ℝ) : Ξ - 1 / 3 ≤ (sig n κ b Ξ v k).2 := by
  unfold sig; simp only
  linarith [Real.sin_le_one (ang n κ b v k)]

end points

/-! ## A signal that is obeyed: one `Ξ` for all -/

section gate

variable {n m k : ℕ} {K : Finset (Fin m)} {S : GridView m} {b Ξ u : ℝ} {l g : (ℝ × ℝ) × Fin m}

/-- A leader on a signal point for `(u, k)` that a service under `Ξ` allows is there for the follower of the column `u`:
all nearer followers are on their rows. -/
theorem reach_near (hb : Base n b) (hS : ∀ q ∈ S, Foll n q.1.1 → OnCol n q.1.1) (hK : ∀ q ∈ S, q.2 ∈ K) (hu : OnCol n u)
    (ho : Own b u) (hf : Foll n u) (k1 : 1 ≤ k) (k2 : k ≤ K.card) {p : ℝ × ℝ} (e : p = sig n K.card b Ξ u k)
    (hR : Reach n K S b Ξ p) : ∀ q ∈ S, Foll n q.1.1 → Own b q.1.1 → |q.1.1 - b| < |u - b| → Right K Ξ q := by
  obtain ⟨c1, c2, -⟩ := sig_circle (Ξ := Ξ) hb hu ho hf k1 k2
  rcases hR with h | ⟨q, hq, hqf, hqo, ⟨t, t0, t1, a1, a2⟩, h⟩
  · rw [← e, h] at c2; exact absurd rfl c2
  obtain ⟨d1, -, -⟩ := sig_circle (Ξ := Ξ) hb (hS q hq hqf) hqo hqf (rk_pos (hK q hq)) (rk_le K q.2)
  rw [← e, a1, a2] at c1
  have ht : t = 1 := by
    have d1 : ((sigOf n K b Ξ q).1 - b) ^ 2 + ((sigOf n K b Ξ q).2 - Ξ) ^ 2 = 1 / 9 := d1
    have : t ^ 2 * (((sigOf n K b Ξ q).1 - b) ^ 2 + ((sigOf n K b Ξ q).2 - Ξ) ^ 2) = 1 / 9 := by rw [← c1]; ring
    rw [d1] at this
    nlinarith
  subst ht
  have hx : (sig n K.card b Ξ u k).1 = (sig n K.card b Ξ q.1.1 (rk K q.2)).1 := by
    rw [← e]; have := a1; unfold sigOf at this; linarith
  obtain ⟨rfl, -⟩ := sig_tells hb hu ho hf k1 k2 (hS q hq hqf) hqo hqf (rk_pos (hK q hq)) (rk_le K q.2) hx
  exact fun q' hq' hf' ho' hl => h q' hq' hf' ho' hl

/-- **One `Ξ` for all.**  A leader stands on the signal point under `Ξ` for the column `u`; another follower `g` of its half
is good under `Ξ` (the signal asks for it).  If the places are sound at all, they are the places of a service under the
same `Ξ`, or all followers are on their rows under it. -/
theorem gate_same (hb : Base n b) (hS : ∀ q ∈ S, Foll n q.1.1 → OnCol n q.1.1) (hK : ∀ q ∈ S, q.2 ∈ K) (hu : OnCol n u)
    (ho : Own b u) (hf : Foll n u) (k1 : 1 ≤ k) (k2 : k ≤ K.card) (hone : ∀ b', Base n b' → Own b' g.1.1 → b' = b)
    (hl : l ∈ S) (hw : Wide l.1.1 b) (hlone : ∀ l' ∈ S, Wide l'.1.1 b → l' = l) (e : l.1 = sig n K.card b Ξ u k) (hg : g ∈ S) (hgf : Foll n g.1.1)
    (hne : g.1.1 ≠ u) (hgood : Good K Ξ g) (hs : Sound n K S) :
    (InService n K S Ξ ∨ ∀ q ∈ S, Foll n q.1.1 → Right K Ξ q) ∧
      ∀ q ∈ S, Foll n q.1.1 → Own b q.1.1 → |q.1.1 - b| < |u - b| → Right K Ξ q := by
  obtain ⟨-, c2, c3⟩ := sig_circle (Ξ := Ξ) hb hu ho hf k1 k2
  have fl := sig_floor n K.card k b Ξ u
  rw [← e] at c2 c3 fl
  have r1 : (1 : ℝ) ≤ rk K g.2 := by exact_mod_cast rk_pos (hK g hg)
  obtain ⟨s, θ, hs1, ⟨θ0, θ1⟩, hform⟩ := SevenFirstTargets.signal_form hb hu ho hf k1 k2 Ξ
  have hL := e.trans hform
  have key : ∀ Ξ', Reach n K S b Ξ' l.1 → Right K Ξ' g ∨ g.1.2 = Ξ' → Ξ' = Ξ := fun Ξ' hR h => by
    have hle := SevenFirstTargets.reach_le hR hs1 θ0 θ1 (congrArg Prod.fst hL) (congrArg Prod.snd hL)
    have hbel : l.1.2 ≤ Ξ' := by
      rcases hR with h | ⟨q, hq, hqf, hqo, ⟨t, t0, -, -, a2⟩, -⟩
      · rw [h]
      · have := (sig_circle (Ξ := Ξ') hb (hS q hq hqf) hqo hqf (rk_pos (hK q hq)) (rk_le K q.2)).2.2
        unfold sigOf at a2
        nlinarith
    unfold Good Right row at hgood
    unfold Right row at h
    rcases hgood with h1 | h1 <;> rcases h with h | h <;> linarith
  obtain ⟨-, Ξ', hI | ⟨-, hlead⟩⟩ := hs
  · have hR := hI.2.2 b hb l hl hw
    have : Ξ' = Ξ := by
      rcases hI.2.1 g hg hgf with h | ⟨b', hb', ho', -, l', hl', hw', el⟩
      · exact key Ξ' hR h.symm
      · exfalso
        obtain rfl := hone b' hb' ho'
        obtain rfl := hlone l' hl' hw'
        have : (sig n K.card b' Ξ u k).1 = (sig n K.card b' Ξ' g.1.1 (rk K g.2)).1 := by
          rw [← e, el]; rfl
        exact hne (sig_tells hb hu ho hf k1 k2 (hS g hg hgf) ho' hgf (rk_pos (hK g hg)) (rk_le K g.2) this).1.symm
    subst this
    exact ⟨.inl hI, reach_near hb hS hK hu ho hf k1 k2 e hR⟩
  · rcases hlead b hb l hl hw with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨hall, h | ⟨-, h, -⟩⟩
    · exact absurd h c2
    · exact absurd (congrArg Prod.fst h) c2
    · exact absurd h c2
    · obtain rfl := key Ξ' h (.inl (hall g hg hgf))
      exact ⟨.inr hall, fun q hq hqf _ _ => hall q hq hqf⟩
    · exact absurd h c2

end gate

/-! ## The disc of a leader that does not go down -/

section disc

variable {n m : ℕ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {b Ξ₀ β : ℝ} {p z : ℝ × ℝ}

/-- `p` is the signal point under `Ξ₀` by which the leader with base `b` sends a follower of its half to its **own** row. -/
def Fair (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (b Ξ₀ : ℝ) (p : ℝ × ℝ) : Prop :=
  ∃ g : Fin n, Foll n ((e g : ℕ) - half n) ∧ Own b ((e g : ℕ) - half n) ∧
    p = sig n (palette col).card b Ξ₀ ((e g : ℕ) - half n) (rk (palette col) (col g))

/-- Not above `Ξ₀`, and not inside the base, or in the open disc of radius `1/3` about `(b, Ξ₀)`, or on a fair point. -/
def InDisc (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (b Ξ₀ : ℝ) (p : ℝ × ℝ) : Prop :=
  p.2 ≤ Ξ₀ ∧ (0 ≤ offs b p.1 ∨ (p.1 - b) ^ 2 + (p.2 - Ξ₀) ^ 2 < 1 / 9 ∨ Fair e col b Ξ₀ p)

/-- The whole way from the place `p` to the target `z` is in the disc. -/
def Kept (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (b Ξ₀ : ℝ) (p z : ℝ × ℝ) : Prop :=
  ∀ β, 0 ≤ β → β ≤ 1 → InDisc e col b Ξ₀ (partWay p z β)

theorem offs_sign (hb : b ≠ 0) (u : ℝ) : offs b u = Real.sign b * (u - b) := by unfold offs; rw [ite_eq_right hb]

theorem offs_sq (hb : b ≠ 0) (u : ℝ) : offs b u ^ 2 = (u - b) ^ 2 := by
  rw [offs_sign hb]; rcases sign_cases hb with h | h <;> rw [h] <;> ring

theorem fair_circle (hb : Base n b) (h : Fair e col b Ξ₀ p) :
    (p.1 - b) ^ 2 + (p.2 - Ξ₀) ^ 2 = 1 / 9 ∧ p.2 < Ξ₀ := by
  obtain ⟨g, hf, ho, rfl⟩ := h
  have := sig_circle (Ξ := Ξ₀) hb ⟨e g, (e g).isLt, rfl⟩ ho hf (rk_pos (mem_palette col g)) (rk_le _ _)
  exact ⟨this.1, this.2.2⟩

theorem Kept.start (h : Kept e col b Ξ₀ p z) : InDisc e col b Ξ₀ p := by
  have := h 0 le_rfl zero_le_one
  rwa [show partWay p z 0 = p by unfold partWay; simp] at this

/-- A leader that advances stays in the disc. -/
theorem Kept.move (h : Kept e col b Ξ₀ p z) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Kept e col b Ξ₀ (partWay p z β) z := by
  intro γ g0 g1
  have : partWay (partWay p z β) z γ = partWay p z (β + γ * (1 - β)) := by
    unfold partWay; ext <;> simp only <;> ring
  rw [this]
  exact h _ (by nlinarith [mul_nonneg g0 (sub_nonneg.2 b1)]) (by nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 b1)])

/-- **A leader that goes out, or stays, stays in the disc.** -/
theorem Kept.out (hb : Base n b) (h0 : b ≠ 0) (h : InDisc e col b Ξ₀ p) (e1 : z.2 = p.2) (e2 : offs b p.1 ≤ offs b z.1) :
    Kept e col b Ξ₀ p z := by
  intro β b0 b1
  have s2 : (partWay p z β).2 = p.2 := by unfold partWay; simp only; rw [e1]; ring
  have s1 : offs b (partWay p z β).1 = offs b p.1 + β * (offs b z.1 - offs b p.1) := by
    rw [offs_sign h0, offs_sign h0, offs_sign h0]; unfold partWay; simp only; ring
  have mono := mul_nonneg b0 (sub_nonneg.2 e2)
  refine ⟨by rw [s2]; exact h.1, ?_⟩
  by_cases hneg : 0 ≤ offs b (partWay p z β).1
  · exact .inl hneg
  rw [not_le] at hneg
  right
  have sq : (partWay p z β).1 = p.1 ∨ ((partWay p z β).1 - b) ^ 2 < (p.1 - b) ^ 2 := by
    rcases mono.eq_or_lt with h' | h'
    · left
      have : offs b (partWay p z β).1 = offs b p.1 := by rw [s1, ← h', add_zero]
      rw [offs_sign h0, offs_sign h0] at this
      rcases sign_cases h0 with hs | hs <;> rw [hs] at this <;> linarith
    · right
      rw [← offs_sq h0, ← offs_sq h0]
      nlinarith
  rcases sq with sq | sq
  · rw [show partWay p z β = p from Prod.ext sq s2]
    rcases h.2 with h' | h'
    · rw [sq] at hneg; exact absurd h' (not_le.2 hneg)
    · exact h'
  · left
    rw [s2]
    rcases h.2 with h' | h' | h'
    · exfalso; linarith
    · linarith
    · linarith [(fair_circle hb h').1]

/-- The way to the base point keeps in the disc. -/
theorem Kept.home (hb : Base n b) (h0 : b ≠ 0) (h : InDisc e col b Ξ₀ p) (b0 : 0 ≤ β) (b1 : β ≤ 1) :
    Kept e col b Ξ₀ p (partWay p (b, Ξ₀) β) := by
  intro γ g0 g1
  have a1 : (partWay p (partWay p (b, Ξ₀) β) γ).1 - b = (1 - γ * β) * (p.1 - b) := by unfold partWay; simp only; ring
  have a2 : (partWay p (partWay p (b, Ξ₀) β) γ).2 - Ξ₀ = (1 - γ * β) * (p.2 - Ξ₀) := by unfold partWay; simp only; ring
  have t0 : 0 ≤ γ * β := mul_nonneg g0 b0
  have t1 : 0 ≤ 1 - γ * β := by nlinarith [mul_nonneg (sub_nonneg.2 g1) b0]
  have h1 := h.1
  refine ⟨by nlinarith, ?_⟩
  rcases h.2 with h' | h'
  · left
    rw [offs_sign h0] at h' ⊢
    rw [a1]; nlinarith [mul_nonneg t1 h']
  · right
    rcases t0.eq_or_lt with e0 | t0
    · have : partWay p (partWay p (b, Ξ₀) β) γ = p := Prod.ext (by rw [← e0] at a1; linarith) (by rw [← e0] at a2; linarith)
      rw [this]; exact h'
    · left
      rw [a1, a2]
      have c : (p.1 - b) ^ 2 + (p.2 - Ξ₀) ^ 2 ≤ 1 / 9 := h'.elim le_of_lt fun h => (fair_circle hb h).1.le
      have d : 0 ≤ (p.1 - b) ^ 2 + (p.2 - Ξ₀) ^ 2 := by positivity
      have t2 : (1 - γ * β) ^ 2 < 1 := by nlinarith
      nlinarith

/-- **The way along the ray to a fair point keeps in the disc.** -/
theorem Kept.ray (hb : Base n b) {s : ℝ × ℝ} (hs : Fair e col b Ξ₀ s) {τ : ℝ} (t0 : 0 ≤ τ) (t1 : τ ≤ 1) (b0 : 0 ≤ β) (b1 : β ≤ 1) :
    Kept e col b Ξ₀ (partWay (b, Ξ₀) s τ) (partWay (partWay (b, Ξ₀) s τ) s β) := by
  intro γ g0 g1
  obtain ⟨c1, c2⟩ := fair_circle hb hs
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = τ + γ * β * (1 - τ) := ⟨_, rfl⟩
  have e : partWay (partWay (b, Ξ₀) s τ) (partWay (partWay (b, Ξ₀) s τ) s β) γ = partWay (b, Ξ₀) s ρ := by
    rw [hρ]; unfold partWay; ext <;> simp only <;> ring
  have gb0 := mul_nonneg g0 b0
  have gb1 : γ * β ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.2 g1) b0]
  have r0 : 0 ≤ ρ := by rw [hρ]; nlinarith [mul_nonneg gb0 (sub_nonneg.2 t1)]
  have r1 : ρ ≤ 1 := by rw [hρ]; nlinarith [mul_nonneg (sub_nonneg.2 gb1) (sub_nonneg.2 t1)]
  rw [e]
  have a1 : (partWay (b, Ξ₀) s ρ).1 - b = ρ * (s.1 - b) := by unfold partWay; simp only; ring
  have a2 : (partWay (b, Ξ₀) s ρ).2 - Ξ₀ = ρ * (s.2 - Ξ₀) := by unfold partWay; simp only; ring
  refine ⟨by nlinarith, .inr ?_⟩
  rcases r1.eq_or_lt with rfl | r1
  · right; rwa [show partWay (b, Ξ₀) s 1 = s by unfold partWay; ext <;> simp]
  · left
    have : (ρ * (s.1 - b)) ^ 2 + (ρ * (s.2 - Ξ₀)) ^ 2 = ρ ^ 2 * (1 / 9) := by rw [← c1]; ring
    rw [a1, a2, this]; nlinarith

/-- A signal point of an end base is strictly inside. -/
theorem sig_inside {κ k : ℕ} {Ξ v : ℝ} (hb : Base n b) (h0 : b ≠ 0) (hv : OnCol n v) (ho : Own b v) (hf : Foll n v)
    (k1 : 1 ≤ k) (k2 : k ≤ κ) : offs b (sig n κ b Ξ v k).1 < 0 := by
  obtain ⟨i, s, hi, hi2, hs, rfl⟩ := col_offset hb hv ho hf
  rw [sig_eval n κ b Ξ k hi hs, offs_sign h0]
  obtain ⟨t0, t1⟩ := theta_mem hi hi2 k1 k2
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith, t1⟩
  obtain ⟨j, hj, e⟩ := hv
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have hb' : b = half n ∨ b = -half n := by
    unfold Base at hb
    split_ifs at hb with hodd
    · exact absurd hb h0
    · exact hb
  simp only
  rcases hb' with hb' | hb'
  · have hpos : 0 < b := lt_of_le_of_ne (by rw [hb', hh]; linarith) (Ne.symm h0)
    rw [Real.sign_of_pos hpos]
    rcases hs with rfl | rfl
    · exfalso; linarith
    · linarith
  · have hneg : b < 0 := lt_of_le_of_ne (by rw [hb', hh]; linarith) h0
    rw [Real.sign_of_neg hneg]
    rcases hs with rfl | rfl
    · linarith
    · exfalso; linarith

/-- **In the disc only right ranks are shown.**  If a leader in the disc of `Ξ₀` stands on the signal point under some
`Ξ ≤ Ξ₀` for the follower `i` and the rank `k`, then `Ξ = Ξ₀` and `k` is the rank of the colour of `i`. -/
theorem InDisc.right (hb : Base n b) (h0 : b ≠ 0) (h : InDisc e col b Ξ₀ p) {i : Fin n} {k : ℕ} {Ξ : ℝ}
    (hf : Foll n ((e i : ℕ) - half n)) (ho : Own b ((e i : ℕ) - half n)) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card)
    (hp : p = sig n (palette col).card b Ξ ((e i : ℕ) - half n) k) (hle : Ξ ≤ Ξ₀) :
    Ξ = Ξ₀ ∧ k = rk (palette col) (col i) := by
  have hc : OnCol n ((e i : ℕ) - half n) := ⟨e i, (e i).isLt, rfl⟩
  obtain ⟨c1, c2, c3⟩ := sig_circle (Ξ := Ξ) hb hc ho hf k1 k2
  have hin := sig_inside (Ξ := Ξ) hb h0 hc ho hf k1 k2
  rw [← hp] at c1 c2 c3 hin
  rcases h.2 with h' | h' | ⟨g, hgf, hgo, hg⟩
  · exfalso
    linarith
  · exfalso; nlinarith
  · obtain ⟨e1, e2⟩ := sig_tells hb hc ho hf k1 k2 ⟨e g, (e g).isLt, rfl⟩ hgo hgf (rk_pos (mem_palette col g)) (rk_le _ _)
      (congrArg Prod.fst (hp.symm.trans hg))
    have hgi : g = i := by
      have : ((e i : ℕ) : ℝ) = (e g : ℕ) := by linarith
      exact (e.injective (Fin.ext (by exact_mod_cast this))).symm
    subst hgi
    refine ⟨?_, e2⟩
    have := congrArg Prod.snd (hp.symm.trans hg)
    rw [← e2] at this
    unfold sig at this
    simp only at this
    linarith

end disc

/-! ## One *Look* of a leader that has a low follower in its own half -/

section look

variable {n m : ℕ} {K : Finset (Fin m)} {S Q : GridView m} {b b' u v Ξ σ : ℝ} {t : ℝ × ℝ}

/-- For even `n` a follower belongs to one half only. -/
theorem own_one (hb : Base n b) (h0 : b ≠ 0) (hb' : Base n b') (hv : OnCol n v) (h : Own b v) (h' : Own b' v) : b' = b := by
  obtain ⟨i, -, rfl⟩ := hv
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  by_cases ho : Odd n
  · exact absurd ((base_odd ho).1 hb) h0
  rw [base_even ho] at hb hb'
  have hv0 : (i : ℝ) - half n ≠ 0 := fun h => ho (by
    rw [hh] at h
    have : (2 * i + 1 : ℝ) = n := by linarith
    exact ⟨i, by exact_mod_cast this.symm⟩)
  by_contra hne
  have e : b' = -b := by rcases hb with h1 | h1 <;> rcases hb' with h2 | h2 <;> first | exact absurd (h2.trans h1.symm) hne | linarith
  unfold Own at h h'
  rw [e] at h'
  have : ((i : ℝ) - half n) * b = 0 := by nlinarith
  exact (mul_ne_zero hv0 h0) this

/-- **A follower on its way down in a service has a leader whose signal is live.** -/
theorem descends_live (hb : Base n b) (h0 : b ≠ 0) (hS : ∀ q ∈ Q, Foll n q.1.1 → OnCol n q.1.1) (hK : ∀ q ∈ Q, q.2 ∈ K)
    (hinj : ∀ q ∈ Q, ∀ q' ∈ Q, Foll n q.1.1 → q.1.1 = q'.1.1 → q.1 = q'.1) {p : ℝ × ℝ}
    (hp : ∀ l ∈ S, Wide l.1.1 b → l.1 = p) {q : (ℝ × ℝ) × Fin m} (hq : q ∈ Q) (hqf : Foll n q.1.1) (hqo : Own b q.1.1)
    (hr : row Ξ (rk K q.2) < q.1.2 ∧ q.1.2 < Ξ) (he : p = sigOf n K b Ξ q)
    (hall : ∀ q' ∈ Q, Foll n q'.1.1 → Good K Ξ q' ∨ Descends n K S Ξ q') : Two.Live n K Q b p Ξ := by
  refine ⟨q, hq, rk K q.2, ⟨he, rk_pos (hK q hq), rk_le K _, hqo, hqf, fun q' hq' hf' ho' hne => ?_⟩, hr.1, hr.2.le⟩
  refine (hall q' hq' hf').resolve_right ?_
  rintro ⟨b₁, hb₁, ho₁, -, l, hl, hw, hle⟩
  obtain rfl := own_one hb h0 hb₁ (hS q' hq' hf') ho' ho₁
  have : (sig n K.card b₁ Ξ q.1.1 (rk K q.2)).1 = (sig n K.card b₁ Ξ q'.1.1 (rk K q'.2)).1 := by
    have := (hp l hl hw).symm.trans hle
    rw [he] at this
    exact congrArg Prod.fst this
  have := (sig_tells hb (hS q hq hqf) hqo hqf (rk_pos (hK q hq)) (rk_le K _) (hS q' hq' hf') ho' hf' (rk_pos (hK q' hq'))
    (rk_le K _) this).1
  exact hne (hinj q hq q' hq' hqf this).symm

/-- If all followers are on their rows, this can be read. -/
theorem reading_right (hne : ∃ q ∈ Q, Foll n q.1.1) (h : ∀ q ∈ Q, Foll n q.1.1 → Right K Ξ q) : Reading n K Q Ξ := by
  have o : ∀ q ∈ Q, Foll n q.1.1 → off K Ξ q = 0 := fun q hq hf => by
    have := h q hq hf; unfold Right at this; unfold off; rw [this, sub_self]
  have nc : ∀ q ∈ Q, Foll n q.1.1 → ∀ b, ¬ Calls n K Q Ξ q b := fun q hq hf b hc => by
    rcases hc.2.2 with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [o q hq hf] at a <;> exact lt_irrefl _ a
  obtain ⟨w, hw, hwf⟩ := hne
  refine ⟨⟨⟨⟨w, hw, hwf, h w hw hwf⟩, fun q hq hf => ⟨by rw [o q hq hf]; norm_num, fun h' => absurd (o q hq hf) h'⟩,
    fun q hq q' hq' hf hf' b hc => absurd hc (nc q hq hf b)⟩, fun q hq q' hq' hf hf' h' => absurd (o q hq hf) h'⟩,
    .inl fun q hq hf b hc => absurd hc (nc q hq hf b), fun Ξ' hP _ => ?_⟩
  obtain ⟨a, ha, haf, har⟩ := hP.1.1
  have := h a ha haf
  unfold Right row at this har
  linarith

/-- The target of a leader that serves under `Ξ` is its place, or at most `1/3` below `Ξ`. -/
theorem signalStep_floor (h : SignalStep σ n K Q b u Ξ t) : t.2 = 0 ∨ Ξ - 1 / 3 ≤ t.2 := by
  rcases h with ⟨-, ⟨-, q, -, -, -, ht⟩ | ⟨-, ht⟩⟩ | ⟨-, ⟨-, q, -, -, -, ht⟩ | ⟨-, ht⟩⟩
  · right; rw [ht]; exact sig_floor ..
  · left; rw [ht]
  · right; rw [ht]; exact sig_floor ..
  · right; rw [ht]; simp only; linarith

variable {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {f l : Fin n} {z : ℝ × ℝ}

/-- **One *Look* of a leader inside its base with a low follower in its own half**: if the follower is more than `3/4` below
the leader, it is more than `3/4` below the new target too.  So the leader does not go straight down to it. -/
theorem low_look (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x b l) (h0 : b ≠ 0) (hin : offs b (x l).1 < 0)
    (hf : Inner n (x f).1) (ho : Own b (x f).1) (hlow : (x f).2 + 3 / 4 < (x l).2) (hL : Look col x l z) :
    (x f).2 + 3 / 4 < z.2 := by
  obtain ⟨Q, σ, β, t, hQ, hs, b0, b1, rfl⟩ := hL
  have hne : f ≠ l := fun h => SevenSpan.not_lead hf (h ▸ hl)
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = (x f).2 - (x l).2 := ⟨_, rfl⟩
  have hφ0 : φ < -(3 / 4) := by linarith
  suffices H : φ + 3 / 4 < t.2 by
    show _ < (x l).2 + β * (t.2 + (x l).2 - (x l).2)
    rcases b0.eq_or_lt with h | h
    · rw [← h]; linarith
    · nlinarith [mul_lt_mul_of_pos_left H h, mul_nonneg (sub_nonneg.2 b1) (by linarith : 0 ≤ -(φ + 3 / 4))]
  have hx : (x l).1 ≠ b := fun h => by rw [h, offs_sign h0, sub_self, mul_zero] at hin; exact lt_irrefl _ hin
  have stay : t.2 = 0 → φ + 3 / 4 < t.2 := fun h => by linarith
  have hm : (lower (x l).2 x f, col f) ∈ Q := hQ.mem hne
  have hmf : Foll n (lower (x l).2 x f).1 := hf.foll
  have hm2 : (lower (x l).2 x f).2 = φ := hφ.symm
  have r1 : (1 : ℝ) ≤ rk (palette col) (col f) := by exact_mod_cast rk_pos (mem_palette col f)
  have good : ∀ {Ξ}, Good (palette col) Ξ (lower (x l).2 x f, col f) → 0 ≤ Ξ → φ ≤ Ξ - 3 / 2 := fun h h' => by
    unfold Good Right row at h
    simp only [hm2] at h
    rcases h with h | h <;> linarith
  have old : Three.BreakMove σ n Q b (x l).1 t → φ + 3 / 4 < t.2 := by
    rintro ⟨w, -, ⟨-, ht⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, l', -, ⟨-, -, h⟩, ht⟩ | ⟨-, ⟨h, ht⟩ | ⟨-, ht⟩⟩⟩⟩⟩ <;> rw [ht] <;> simp only <;>
      linarith
  rcases hs with ⟨-, H, hH, -⟩ | ⟨-, ⟨-, g, -, ht⟩ | ⟨-, ht⟩⟩
  · exact absurd (hH.2.1 _ (mem_pts.2 (.inl rfl)) b hl.1 hl.2).1.1 (not_le.2 hin)
  · rcases ht with ⟨hu, -⟩ | ⟨-, rfl⟩
    · exact absurd hl (SevenSpan.not_lead hu)
    · exact stay rfl
  rcases ht with ⟨hu, -⟩ | ⟨-, b', hb', hw', ht⟩
  · exact absurd hl (SevenSpan.not_lead hu)
  obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
  rcases ht with ⟨⟨c, hcK, hS⟩, ht⟩ | ⟨-, w, ⟨⟨q, hq, hqf, hqw⟩, hw⟩, hB⟩
  swap
  · -- a view that is not sound: the leader goes out
    have hwφ : w ≤ φ := by rw [← hm2]; exact hw _ (inner_tidy hm hf) hmf
    have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
    rcases hB with ⟨h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨h, -⟩⟩⟩
    · linarith
    · linarith
    · exact stay (by rw [ht])
    · exact absurd ⟨by linarith, by linarith⟩ h
  -- a sound view
  have near : ∀ q ∈ Q, ∀ b₁, Base n b₁ → Wide q.1.1 b₁ → Near q.1.1 b₁ := fun q hq b₁ h1 h2 =>
    (hS.1 b₁ h1 q (Finset.mem_insert_of_mem hq) h2).1
  have hT : tidy n Q = Q := tidy_eq near
  have rob : ∀ q ∈ Q, ∃ j, j ≠ l ∧ q = (lower (x l).2 x j, col j) := fun q hq => (hQ q).1 hq
  have hcolr : ∀ j, Foll n (x j).1 → (x j).1 = (e j : ℕ) - half n := fun j hj => by
    rcases hc j with ⟨h1, h2⟩ | ⟨-, h2⟩
    · by_cases hjl : j = l
      · subst hjl; exact absurd (hS.1 _ h1 _ (Finset.mem_insert_self _ _) h2).1 (hj _ h1)
      · exact absurd (near _ (hQ.mem hjl) _ h1 h2) (hj _ h1)
    · exact h2
  have hOn : ∀ q ∈ Q, Foll n q.1.1 → OnCol n q.1.1 := fun q hq hqf => by
    obtain ⟨j, -, rfl⟩ := rob q hq
    exact ⟨e j, (e j).isLt, hcolr j hqf⟩
  have hK : ∀ q ∈ Q, q.2 ∈ palette col := fun q hq => by obtain ⟨j, -, rfl⟩ := rob q hq; exact mem_palette col j
  have hinj : ∀ q ∈ Q, ∀ q' ∈ Q, Foll n q.1.1 → q.1.1 = q'.1.1 → q.1 = q'.1 := fun q hq q' hq' hqf h => by
    obtain ⟨j, -, rfl⟩ := rob q hq
    obtain ⟨j', -, rfl⟩ := rob q' hq'
    have h : (x j).1 = (x j').1 := h
    have a := hcolr j hqf
    have a' := hcolr j' (h ▸ hqf)
    have : ((e j : ℕ) : ℝ) = (e j' : ℕ) := by linarith
    have : j = j' := e.injective (Fin.ext (by exact_mod_cast this))
    subst this; rfl
  have bad : (¬ ∃ Ξ, Two.Live n (palette col) Q b' ((x l).1, 0) Ξ) → (¬ ∃ Ξ, OtherLive n (palette col) Q b' Ξ) →
      ∀ Ξ, Servable n (palette col) Q Ξ → φ = Ξ → ∃ Ξ', Reading n (palette col) Q Ξ' := by
    intro n1 n2 Ξ hsv hΞ
    obtain ⟨-, Ξ', hI | ⟨-, hlead⟩⟩ := id hS
    · have r0 : (0 : ℝ) ≤ Ξ' := by
        rcases hI.2.2 b' hb' _ (Finset.mem_insert_self _ _) hw' with h | ⟨q, hq, hqf, hqo, ⟨τ, τ0, -, -, a2⟩, -⟩
        · exact (congrArg Prod.snd h).le
        · have hqQ : q ∈ Q := (Finset.mem_insert.1 hq).resolve_left fun h => by
            subst h; exact hqf b' hb' (hS.1 b' hb' _ (Finset.mem_insert_self _ _) hw').1
          have := (sig_circle (Ξ := Ξ') hb' (hOn q hqQ hqf) hqo hqf (rk_pos (hK q hqQ)) (rk_le _ q.2)).2.2
          unfold sigOf at a2
          simp only at a2
          nlinarith
      have hall := fun q hq hqf => hI.2.1 q (Finset.mem_insert_of_mem hq) hqf
      have allgood : ∀ q ∈ Q, Foll n q.1.1 → Good (palette col) Ξ' q := fun q hq hqf => by
        refine (hall q hq hqf).resolve_right ?_
        rintro ⟨b₁, hb₁, ho₁, hr, l₁, hl₁, hw₁, he₁⟩
        have b₁0 : b₁ ≠ 0 := fun h => by
          rw [h] at hb₁
          by_cases hodd : Odd n
          · exact h0 ((base_odd hodd).1 hb')
          · rw [base_even hodd] at hb₁ hb'
            rcases hb₁ with h1 | h1 <;> rcases hb' with h2 | h2 <;> exact h0 (by linarith)
        have uniq : ∀ l₂ ∈ insert (((x l).1, (0 : ℝ)), c) Q, Wide l₂.1.1 b₁ → l₂.1 = l₁.1 := by
          have lead : ∀ l₂ ∈ insert (((x l).1, (0 : ℝ)), c) Q, Wide l₂.1.1 b₁ → ∃ j, l₂.1 = lower (x l).2 x j ∧ Leads x b₁ j := by
            intro l₂ h2 h3
            rcases Finset.mem_insert.1 h2 with rfl | h2
            · exact ⟨l, Prod.ext rfl (sub_self _).symm, hb₁, h3⟩
            · obtain ⟨j, -, rfl⟩ := rob l₂ h2
              exact ⟨j, rfl, hb₁, h3⟩
          intro l₂ h2 h3
          obtain ⟨j, e1, a1⟩ := lead l₂ h2 h3
          obtain ⟨j', e2, a2⟩ := lead l₁ hl₁ hw₁
          rw [e1, e2, SevenSpan.lead_one hn hc a1 a2]
        have live := descends_live hb₁ b₁0 hOn hK hinj uniq hq hqf ho₁ hr he₁ hall
        rcases Finset.mem_insert.1 hl₁ with rfl | hl₁
        · obtain rfl := wide_unique hn hb₁ hb' hw₁ hw'
          exact n1 ⟨Ξ', live⟩
        · refine n2 ⟨Ξ', b₁, hb₁, fun h => ?_, l₁, hl₁, near l₁ hl₁ b₁ hb₁ hw₁, live⟩
          subst h
          obtain ⟨j, hj, rfl⟩ := rob l₁ hl₁
          exact hj (SevenSpan.lead_one hn hc ⟨hb₁, hw₁⟩ hl)
      refine ⟨Ξ', reading_right ⟨_, hm, hmf⟩ fun q hq hqf => ?_⟩
      have a := allgood q hq hqf
      refine a.resolve_left fun a => ?_
      have r2 : (0 : ℝ) ≤ rk (palette col) q.2 := Nat.cast_nonneg _
      have := hsv.1 q hq hqf
      unfold Good Right row at this
      rcases this with h | h <;> linarith
    · rcases hlead b' hb' _ (Finset.mem_insert_self _ _) hw' with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨hall, -⟩
      · exact absurd h hx
      · exact absurd (congrArg Prod.fst h) hx
      · exact absurd h hx
      · exact ⟨Ξ', reading_right ⟨_, hm, hmf⟩ fun q hq hqf => hall q (Finset.mem_insert_of_mem hq) hqf⟩
  have serve : ∀ {Ξ}, SideOK n (palette col) Q b' ((x l).1, 0) Ξ → SignalStep σ n (palette col) Q b' (x l).1 Ξ t →
      φ + 3 / 4 < t.2 := fun hO h => by
    have := good (hO.1 _ hm hmf ho) hO.2.1
    rcases signalStep_floor h with h | h
    · exact stay h
    · linarith
  unfold Three.LeaderStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ht⟩ | ⟨n1, ⟨-, ht⟩ | ⟨-, ⟨-, ht⟩ | ⟨n2, ⟨-, Ξ, ⟨hR, -⟩, ht⟩ | ⟨-, ⟨⟨n3, -⟩, Ξ, hG, ht⟩ | ⟨-, ht⟩⟩⟩⟩⟩
  · exact stay (by rw [ht])
  · exact old ht
  · rcases ht with ⟨-, Ξ, ⟨-, hO⟩, ht⟩ | ⟨-, ht⟩
    · exact serve hO ht
    · exact stay (by rw [ht])
  · have a := (abs_le.1 (hR.1.1.2.1 _ hm hmf).1).2
    unfold off row at a
    simp only [hm2] at a
    rcases ht with ⟨-, ht⟩ | ⟨h, -⟩
    · rw [ht]; simp only; linarith
    · exact absurd (.inl hx) h
  · rcases ht with ⟨hO, ht⟩ | ⟨-, ht⟩
    · rw [Ready, hT] at hO
      exact serve hO.1 ht
    · have a := hG.1 _ hm hmf
      unfold Good Right row at a
      simp only [hm2] at a
      rcases a with a | a
      · exact absurd (bad n1 n2 Ξ hG a) n3
      · rw [ht]; simp only; linarith
  · exact old ht

end look

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- The state of a leader `l` with a low follower `f`: `f` does not rise, and `l` is and stays more than `3/4` above it. -/
def Low {n : ℕ} (x y : Fin n → ℝ × ℝ) (f l : Fin n) : Prop :=
  (y f).2 ≤ (x f).2 ∧ (x f).2 + 3 / 4 < (x l).2 ∧ (x f).2 + 3 / 4 < (y l).2

/-- **Item (1) on runs.**  Once a follower `f` of its own half does not rise and is more than `3/4` below the leader `l` and
its target, this stays so as long as `l` stands inside its base, `offs < 0`.  So on this whole stretch every target of `l`
is more than `3/4` above `f`; `l` may still go down as far as that. -/
theorem low_keeps (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : Framed α c (r.posAt 0) (aimAt r 0)) {b : ℝ} {f l : Fin w.1.n} {s : ℕ} (hl : Leads (plc r α c s) b l)
    (hf : Inner w.1.n (plc r α c s f).1) (ho : Own b (plc r α c s f).1) (h : Low (plc r α c s) (tgt r α c s) f l) :
    ∀ t ≥ s, (∀ u, s ≤ u → u < t → offs b (plc r α c u l).1 < 0) → Low (plc r α c t) (tgt r α c t) f l := by
  obtain ⟨e, he⟩ := SevenLateLooks.cells_run hδ hr hn h2 hF
  have col : ∀ t, Inner w.1.n (plc r α c t f).1 → (plc r α c t f).1 = (e f : ℕ) - half w.1.n := fun t hi => by
    rcases he t f with ⟨h1, h2⟩ | ⟨-, h2⟩
    · exact absurd h2 (hi _ h1)
    · exact h2
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => h
  | succ t ht ih =>
    intro hu
    obtain ⟨i1, i2, i3⟩ := ih fun u h1 h2 => hu u h1 (h2.trans t.lt_succ_self)
    have hin := hu t ht t.lt_succ_self
    have hl' := SevenSpan.lead_same hn (he s) (he t) hl
    have hf' := SevenSpan.inner_same hn (he s) (he t) hf
    have ho' : Own b (plc r α c t f).1 := by rw [col t hf', ← col s hf]; exact ho
    have b0 : b ≠ 0 := fun h0 => by
      unfold offs at hin; rw [ite_eq_left h0] at hin; exact absurd (abs_nonneg _) (not_le.2 hin)
    have hne : f ≠ l := fun h' => SevenSpan.not_lead hf' (h' ▸ hl')
    rcases SevenSpan.run_units hr hn h2 (p2_frame δ hδ w r hr hn h2 α c 0 hF t t.zero_le) with
      ⟨hx, hy⟩ | ⟨i, β, β0, β1, hi, hj, hy⟩ | ⟨i, hi, hx, hj, hL⟩
    · rw [hx, hy]; exact ⟨i1, i2, i3⟩
    · have bet : (plc r α c (t + 1) i).2 = (plc r α c t i).2 + β * ((tgt r α c t i).2 - (plc r α c t i).2) := by rw [hi]; rfl
      rw [hy]
      by_cases h1 : i = f
      · subst h1
        have := mul_nonneg β0 (sub_nonneg.2 i1)
        have := mul_nonneg (sub_nonneg.2 β1) (sub_nonneg.2 i1)
        unfold Low
        rw [bet, hj l hne.symm]
        exact ⟨by linarith, by linarith, by linarith⟩
      · unfold Low
        rw [hj f (Ne.symm h1)]
        refine ⟨i1, ?_, i3⟩
        by_cases h3 : i = l
        · subst h3
          rw [bet]
          rcases β0.eq_or_lt with h | h
          · rw [← h]; linarith
          · nlinarith [mul_pos h (sub_pos.2 i3), mul_nonneg (sub_nonneg.2 β1) (sub_pos.2 i2).le]
        · rw [hj l (Ne.symm h3)]; exact i2
    · unfold Low
      rw [hx]
      by_cases h1 : i = f
      · subst h1
        refine ⟨?_, i2, by rw [hj l hne.symm]; exact i3⟩
        have hW : ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c t)) h := fun ⟨h, hW, _⟩ => by
          have := (hW _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)) b hl'.1 hl'.2).1
          linarith
        rcases SevenFirstTargets.follower_look hn (he t) hf' hL hW with hz | ⟨-, -, -, -, -, -, -, -, hz⟩ | ⟨hz, -⟩
        · rw [hz]
        · exact hz
        · have h4 := hz b l hl'
          rw [h4, offs_sign b0, sub_self, mul_zero] at hin
          exact absurd hin (lt_irrefl _)
      · rw [hj f (Ne.symm h1)]
        refine ⟨i1, i2, ?_⟩
        by_cases h3 : i = l
        · subst h3; exact low_look hn (he t) hl' b0 hin hf' ho' i2 hL
        · rw [hj l (Ne.symm h3)]; exact i3

/-- **Item (2) on runs, first half.**  A leader whose way was kept under `Ξ₀` keeps it as long as each of its new targets has
the height of its place and does not lie further inside (it stays, or it goes out). -/
theorem kept_run (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : Framed α c (r.posAt 0) (aimAt r 0)) {e : Fin w.1.n ≃ Fin w.1.n} {b Ξ₀ : ℝ} (hb : Base w.1.n b) (b0 : b ≠ 0)
    {l : Fin w.1.n} {s : ℕ} (h : Kept e w.1.col b Ξ₀ (plc r α c s l) (tgt r α c s l)) :
    ∀ t ≥ s, (∀ u, s ≤ u → u < t → tgt r α c (u + 1) l = tgt r α c u l ∨
        (tgt r α c (u + 1) l).2 = (plc r α c u l).2 ∧ offs b (plc r α c u l).1 ≤ offs b (tgt r α c (u + 1) l).1) →
      Kept e w.1.col b Ξ₀ (plc r α c t l) (tgt r α c t l) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => h
  | succ t ht ih =>
    intro hu
    have ik := ih fun u h1 h2 => hu u h1 (h2.trans t.lt_succ_self)
    rcases SevenSpan.run_units hr hn h2 (p2_frame δ hδ w r hr hn h2 α c 0 hF t t.zero_le) with
      ⟨hx, hy⟩ | ⟨i, β, β0, β1, hi, hj, hy⟩ | ⟨i, hi, hx, hj, hL⟩
    · rw [hx, hy]; exact ik
    · rw [hy]
      by_cases h1 : i = l
      · subst h1; rw [hi]; exact ik.move β0 β1
      · rw [hj l (Ne.symm h1)]; exact ik
    · rw [hx]
      rcases hu t ht t.lt_succ_self with h1 | ⟨h1, h3⟩
      · rw [h1]; exact ik
      · exact Kept.out hb b0 ik.start h1 h3

/-- **Item (2) on runs, from a `Kept` state.**  On such a stretch the leader shows, under every `Ξ ≤ Ξ₀`, true ranks only, and only under `Ξ₀`
itself.  So a signal for a wrong rank needs a leader that has gone down, or inwards, since then, **or a common `Ξ` that has
risen above `Ξ₀`**. -/
theorem true_rank (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : Framed α c (r.posAt 0) (aimAt r 0)) {e : Fin w.1.n ≃ Fin w.1.n} {b Ξ₀ : ℝ} (hb : Base w.1.n b) (b0 : b ≠ 0)
    {l : Fin w.1.n} {s t : ℕ} (h : Kept e w.1.col b Ξ₀ (plc r α c s l) (tgt r α c s l)) (ht : s ≤ t)
    (hu : ∀ u, s ≤ u → u < t → tgt r α c (u + 1) l = tgt r α c u l ∨
        (tgt r α c (u + 1) l).2 = (plc r α c u l).2 ∧ offs b (plc r α c u l).1 ≤ offs b (tgt r α c (u + 1) l).1)
    {i : Fin w.1.n} {k : ℕ} {Ξ : ℝ} (hf : Foll w.1.n ((e i : ℕ) - half w.1.n)) (ho : Own b ((e i : ℕ) - half w.1.n))
    (k1 : 1 ≤ k) (k2 : k ≤ (palette w.1.col).card)
    (hp : plc r α c t l = sig w.1.n (palette w.1.col).card b Ξ ((e i : ℕ) - half w.1.n) k) (hle : Ξ ≤ Ξ₀) :
    Ξ = Ξ₀ ∧ k = rk (palette w.1.col) (w.1.col i) :=
  (kept_run hδ hr hn h2 hF hb b0 h t ht hu).start.right hb b0 hf ho k1 k2 hp hle

end runs

end SevenLowWide

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

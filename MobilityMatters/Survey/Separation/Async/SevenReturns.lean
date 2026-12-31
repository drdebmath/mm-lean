module

public import MobilityMatters.Survey.Separation.Async.SevenService
public import MobilityMatters.Survey.Separation.Async.SixRun
public import MobilityMatters.Survey.Separation.Async.FiveBreak

@[expose] public section

/-!
# Seventh revision for `separation/async`: the returns of a leader, the half about the leader

Hub task 7162.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says anything about the printed program.  No survey row is booked.

**`FewReturns` is false** (`not_fewReturns`, `Async/SevenFewReturns.lean`, task 7173); it is not decided in this file.  Proved are the parts about the way of one leader.  What is left is
about the followers, the column of the leader, the homecomings and odd `n` (list below).

| source | Lean | status |
|---|---|---|
| ours, S3, on pp. 187-189: a leader comes back at most `n` times | `FewReturns` | REFUTED in `Async/SevenFewReturns.lean` |
| ours: an unsound *Look* sends an end leader down or out | `SevenReturns.unsound_goes`, `SevenReturns.look_goes` | PROVED, end bases (`b ≠ 0`, so even `n`) |
| ours: between two *Looks* in sound views or homecomings it goes only down and out | `SevenReturns.past_run` | PROVED, end bases |
| ours: a leader outside its base stays outside until a homecoming gives it a target | `SevenReturns.outer_run` | PROVED, end bases |
| ours: so a return of a leader that is outside is a homecoming | `SevenReturns.outer_return` | PROVED, end bases |
| ours: returns on the rays of one `Ξ` are at most `n` | `SevenReturns.ray_returns` | PROVED (CONDITIONAL: `hray`, `hkeep`, `hfirst`), end bases |

The hypotheses of `ray_returns`, for the times `a i < d i` of the `i`-th return:

* `hray`: at `d i` the leader is on the ray from `(b, Ξ)` to the signal of a follower `f i`, not at `(b, Ξ)`, and `Ξ` is the
  same for all `i`;
* `hkeep`: at `a (i + 1)`, when it next begins a break, it is still on that ray;
* `hfirst`: from `a i` until `d i` it gets no target in a sound view or a homecoming (so `d i` is the first return).

By hand and in the program they hold together in the run below, so the statement is not empty (no Lean proof of this).  `hb : b ≠ 0` says that the leader has an end base.

## Why one ray gives one return

A break goes straight down, straight out, or to `2/5`.  So the angle of the leader about `(b, Ξ)`, measured from the row
`Ξ`, grows in every break (`steeper`).  A sound *Look* on a ray keeps the ray.  Hence the followers `f i` are different.

## The number of returns grows with `n`

The text of `RevisedSeven.lean` reports at most **one** return per run.  That was a weakness of the search.  Own program, in
floating point numbers, tolerance `10⁻⁷`, **no Lean proof**: for even `n` one leader returns `n/2 - 1` times
(`n = 6, 8, 12`: 2, 3, 5).  All followers are on their rows, two colours, idle start.

1. Leader `B` is on its flattest ray and looks while leader `A` is off its rays: unsound, so `B` will go sideways out to
   `1/2`.  This way crosses all `n/2 - 1` rays of its half.
2. While `B` is between two rays, `A` looks: unsound, sideways out; it is stopped on its next steeper ray.
3. `B` goes on to its next ray.  `A` looks: sound; it goes a little towards `(b, Ξ)`.  Go to 2.

The start is never over, since the target of `B` is outside.  So a proof of `FewReturns` must count rays; no bound that does
not depend on `n` holds in this search.

Aimed search (states scored by returns, stops at all special points): most returns found `2` for `n = 6, 8, 10, 12`, and `0`
for `n = 5, 7`; at most one return by a homecoming.  It misses the five returns for `n = 12`, so it is weak.  Control: `3`
returns for the third revision, `1` for the fifth.

## What was left for `FewReturns` (a flat list; it is false by the case of item 3)

1. Even `n`, the followers: between two homecomings of the leader all sound views have one `Ξ`, and a follower that is on
   its row stays there up to calls.  This gives the common `Ξ` of `hray`.
2. Even `n`, the sound *Look*: the target of a leader on a ray is on this ray; from `(b, Ξ)` it goes only to the ray of a
   follower farther away than those already served.  This gives `hkeep`, also when the leader passes `(b, Ξ)`.
3. Even `n`, the column: the returns at `(b, Ξ)` and below it.  If no follower has the colour of the leaders, a leader low in
   its column can return as often as the *other* leader makes the places sound, so the rays of the other leader must be
   counted there.
4. Even `n`, the number of homecomings that call a leader before the start is over (at most one was seen).
5. Odd `n`: one leader.  No return was seen; a sound *Look* with no pending move of a follower is a clean state.
6. The sum: the bounds of 1 to 4 must add up to at most `n`.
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

namespace SevenReturns

/-! ## The distance outside an end base -/

section grid

variable {n m : ℕ} {b u σ : ℝ}

theorem offs_end (hb : b ≠ 0) (u : ℝ) : offs b u = Real.sign b * (u - b) := by unfold offs; rw [ite_eq_right hb]

theorem sign_sq (hb : b ≠ 0) : Real.sign b * Real.sign b = 1 := by
  rcases sign_cases hb with h | h <;> rw [h] <;> norm_num

theorem offs_out (hb : b ≠ 0) (z : ℝ) : offs b (b + outward σ b u * z) = z := by
  rw [offs_end hb]; unfold outward; rw [ite_eq_right hb]; linear_combination z * sign_sq hb

theorem offs_half (hb : b ≠ 0) : offs b (b + outward σ b u / 2) = 1 / 2 := by
  rw [div_eq_mul_inv, offs_out hb]; norm_num

theorem offs_mix (hb : b ≠ 0) (u v β : ℝ) : offs b (u + β * (v - u)) = offs b u + β * (offs b v - offs b u) := by
  rw [offs_end hb, offs_end hb, offs_end hb]; ring

theorem offs_inj (hb : b ≠ 0) {v : ℝ} (h : offs b u = offs b v) : u = v := by
  rw [offs_end hb, offs_end hb] at h
  linear_combination Real.sign b * h - (u - v) * sign_sq hb

/-- The same places, seen from the height `v`. -/
theorem pts_lower {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {i : Fin n} {Q : GridView m} {v : ℝ}
    (hQ : Sight (lower v x) col i Q) (h0 : (x i).2 = v) :
    pts Q (x i).1 = (Finset.univ.image x).image fun p => (p.1, p.2 - v) := by
  ext p
  rw [mem_pts, Finset.image_image, Finset.mem_image]
  constructor
  · rintro (rfl | ⟨q, hq, rfl⟩)
    · exact ⟨i, Finset.mem_univ _, Prod.ext rfl (by show (x i).2 - v = 0; rw [h0, sub_self])⟩
    · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
      exact ⟨j, Finset.mem_univ _, rfl⟩
  · rintro ⟨j, -, rfl⟩
    by_cases hj : j = i
    · subst hj; exact .inl (Prod.ext rfl (by show (x j).2 - v = 0; rw [h0, sub_self]))
    · exact .inr ⟨_, hQ.mem hj, rfl⟩

theorem homeAt_up {A : Finset (ℝ × ℝ)} {v H : ℝ} (h : HomeAt n (A.image fun p => (p.1, p.2 - v)) H) :
    HomeAt n A (H + v) := by
  unfold HomeAt at h ⊢
  simp only [Finset.forall_mem_image, Finset.exists_mem_image] at h
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨fun p hp hf => by have := h1 hp hf; linarith,
    fun p hp b hb hw => by have := h2 hp b hb hw; exact ⟨this.1, by linarith [this.2]⟩, h3⟩

theorem waitAt_up {A : Finset (ℝ × ℝ)} {v H : ℝ} (h : WaitAt n (A.image fun p => (p.1, p.2 - v)) H) :
    WaitAt n A (H + v) := by
  unfold WaitAt at h ⊢
  simp only [Finset.forall_mem_image] at h
  obtain ⟨h1, h2⟩ := h
  exact ⟨fun p hp b hb hw => by have := h1 hp b hb hw; exact ⟨this.1, by linarith [this.2]⟩,
    fun p hp hf => by have := h2 hp hf; linarith⟩

/-- **A break goes down or out.**  The rule of a leader of an end base whose view is neither a homecoming nor sound for
any own colour: the destination is not higher, not further inside than the leader or than `2/5`, and it is another point
if the leader is not at `2/5` and the break is not complete. -/
theorem unsound_goes {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {i : Fin n} {Q : GridView m} {v : ℝ} {t : ℝ × ℝ}
    (hn : 5 ≤ n) (hl : Leads x b i) (hb : b ≠ 0) (hQ : Sight (lower v x) col i Q) (h0 : (x i).2 = v)
    (hs : GridStep σ n (palette col) Q (x i).1 t) (hH : ¬ ∃ H, HomeAt n (Finset.univ.image x) H)
    (hno : ¬ ∃ a ∈ palette col, Sound n (palette col) (Finset.univ.image fun j => (x j, if j = i then a else col j))) :
    min (2 / 5) (offs b (x i).1) ≤ offs b t.1 ∧ t.2 ≤ 0 ∧
      ((¬ ∃ h, WaitAt n (Finset.univ.image x) h) → offs b (x i).1 ≠ 2 / 5 → t ≠ ((x i).1, 0)) := by
  have hP := pts_lower hQ h0
  have hm : min (2 / 5) (offs b (x i).1) ≤ offs b (x i).1 := min_le_right _ _
  have hm' : min (2 / 5) (offs b (x i).1) ≤ 2 / 5 := min_le_left _ _
  rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨-, H, hW, ⟨h, -⟩ | ⟨-, rfl⟩⟩ | ⟨-, ⟨h, -⟩ | ⟨-, b', hb', hw', hs⟩⟩⟩
  · rw [hP] at h; exact absurd ⟨_, homeAt_up h⟩ hH
  · exact absurd hl.2 (h b hl.1)
  · rw [hP] at hW; exact ⟨hm, le_rfl, fun h => absurd ⟨_, waitAt_up hW⟩ h⟩
  · exact absurd hl.2 (h b hl.1)
  obtain rfl := wide_unique hn hl.1 hb' hl.2 hw'
  rcases hs with ⟨⟨a, ha, hS⟩, -⟩ | ⟨-, w, -, hB⟩
  · refine absurd ⟨a, ha, ?_⟩ hno
    rw [Length.sight_insert v hQ h0] at hS
    have h := Length.sound_down (-v) hS
    have e : ∀ S : GridView m, Length.down (-v) (Length.down v S) = S := fun S => by
      unfold Length.down
      rw [Finset.image_image]
      refine (Finset.image_congr fun q _ => ?_).trans Finset.image_id
      show (((q.1.1, q.1.2 - v - -v), q.2) : (ℝ × ℝ) × Fin m) = q
      rw [sub_neg_eq_add, sub_add_cancel]
    rwa [e] at h
  rcases hB with ⟨h25, ⟨-, l, -, ⟨_, -, -, -, -, h3, -⟩, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩⟩ |
    ⟨h25, ⟨-, rfl⟩ | ⟨h4, ⟨h5, rfl⟩ | ⟨-, rfl⟩⟩⟩
  · exact ⟨hm, h3.le, fun _ h => absurd h25 h⟩
  · exact ⟨hm, le_rfl, fun _ h => absurd h25 h⟩
  · exact ⟨by show _ ≤ offs b (b + outward σ b (x i).1 / 2); rw [offs_half hb]; linarith, le_rfl, fun _ h => absurd h25 h⟩
  · refine ⟨by show _ ≤ offs b (b + outward σ b (x i).1 * (2 / 5)); rw [offs_out hb]; exact hm', le_rfl, fun _ _ e => h25 ?_⟩
    rw [← congrArg Prod.fst e]; exact offs_out hb _
  · refine ⟨by show _ ≤ offs b (b + outward σ b (x i).1 / 2); rw [offs_half hb]; linarith, le_rfl, fun _ _ e => ?_⟩
    have h1 := h5.1
    rw [← congrArg Prod.fst e] at h1
    change offs b (b + outward σ b (x i).1 / 2) < _ at h1
    rw [offs_half hb] at h1; norm_num at h1
  · rw [not_le] at h4
    exact ⟨hm, by show w - 2 * _ - 2 ≤ (0 : ℝ); linarith, fun _ _ e => by
      have h1 : w - 2 * ((palette col).card : ℝ) - 2 = 0 := congrArg Prod.snd e
      linarith⟩

end grid

/-! ## The way of one leader in a run -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk}

/-- The places in folded grid units. -/
abbrev at_ (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Fin w.1.n → ℝ × ℝ := shape w.1.n α c (r.posAt t)

/-- The targets in folded grid units. -/
abbrev to_ (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Fin w.1.n → ℝ × ℝ := shape w.1.n α c (aimAt r t)

/-- Place and target of every robot are in the cell that `e` gives it. -/
def Stay (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (t : ℕ) : Prop :=
  0 < α ∧ ∀ i, FCol w.1.n (e i) (at_ r α c t i).1 ∧ FCol w.1.n (e i) (to_ r α c t i).1

theorem Stay.framed {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {t : ℕ} (h : Stay r α c e t) :
    Framed α c (r.posAt t) (aimAt r t) := ⟨h.1, e, h.2⟩

/-- **The cells stay the same for ever.** -/
theorem stay_succ (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {t : ℕ} (h : Stay r α c e t) : Stay r α c e (t + 1) := by
  have hx := h.framed.inj hn
  obtain ⟨hα, e', he'⟩ := framed_succ hr hn h2 h.framed
  have keep : ∀ j, r.posAt (t + 1) j = r.posAt t j ∨ aimAt r (t + 1) j = aimAt r t j := by
    intro j
    rcases (run_event hr (fun a b e => hx (congrArg (fun q : P => q 0) e))).1 with
      ⟨hp, -⟩ | ⟨i, q, -, -, hg⟩ | ⟨i, z, σ, D, β, O, -, hp, -⟩
    · exact .inl (by rw [hp])
    · exact .inr (by rw [hg])
    · exact .inl (by rw [hp])
  refine ⟨hα, fun j => ?_⟩
  have e1 : ((e' j : Fin w.1.n) : ℕ) = e j := by
    rcases keep j with k | k
    · have := (he' j).1
      rw [k] at this
      exact this.index hn (h.2 j).1
    · have := (he' j).2
      rw [k] at this
      exact this.index hn (h.2 j).2
  have := he' j
  rw [e1] at this
  exact this

theorem stay_run (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {s : ℕ} (h : Stay r α c e s) : ∀ t ≥ s, Stay r α c e t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact h
  | succ t _ ih => exact stay_succ hr hn h2 ih

/-- From a start that is a frame, the cells of the robots. -/
theorem stay_start (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {α c : ℝ} (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) : ∃ e, Stay r α c e 0 := by
  have h0 : r.posAt 0 = w.1.start := by
    funext i
    show (r.c₀ i).1.1 = _
    rw [hr.1]; rfl
  obtain ⟨hα, e, he⟩ := p2_enter δ hδ w r hr hn h2 α c 0 (by rw [h0]; exact hF)
  exact ⟨e, hα, he⟩

/-- Who leads at one time leads at all times. -/
theorem lead_same (hn : 5 ≤ w.1.n) {α c b : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {s t : ℕ} (hs : Stay r α c e s)
    (ht : Stay r α c e t) {l : Fin w.1.n} (h : Leads (at_ r α c s) b l) : Leads (at_ r α c t) b l := by
  obtain ⟨j, -, rfl, hc⟩ := fcol_of_wide hn h.1 h.2
  obtain rfl := hc.index hn (hs.2 l).1
  exact ⟨h.1, ((ht.2 l).1.resolve_right fun h' => h'.1 h.1).2⟩

/-- **What an unsound *Look* does**: the leader was at its target; the new target is not further inside than the leader or
than `2/5`, not higher, and it is another point if the leader is not at `2/5` and the break is not complete. -/
theorem look_goes (hδ : 0 < δ) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {α c b : ℝ}
    {e : Fin w.1.n ≃ Fin w.1.n} {t : ℕ} (h : Stay r α c e t) {l : Fin w.1.n} (hl : Leads (at_ r α c t) b l) (hb : b ≠ 0)
    {z : P} (hz : LookAt r t l z) (hno : ¬ Sees r α c t l) :
    to_ r α c t l = at_ r α c t l ∧
      min (2 / 5) (offs b (at_ r α c t l).1) ≤ offs b (to_ r α c (t + 1) l).1 ∧
      (to_ r α c (t + 1) l).2 ≤ (at_ r α c t l).2 ∧
      ((¬ ∃ h, WaitAt w.1.n (Finset.univ.image (at_ r α c t)) h) → offs b (at_ r α c t l).1 ≠ 2 / 5 →
        to_ r α c (t + 1) l ≠ at_ r α c t l) := by
  obtain ⟨σ, D, β, O, hi, hp, hg, hv, hsc, hσ, b0, b1, hz, hd, hD⟩ := hz
  obtain ⟨Q, s, hQ, hs, eD, hcD⟩ := step_units hn h2 h.framed (fun i => (h.2 i).1) hv hσ hD
  obtain ⟨g1, g2, g3⟩ := unsound_goes hn hl hb hQ rfl hs (fun h => hno (.inl h)) fun h => hno (.inr h)
  have hα := h.1
  have ey : to_ r α c (t + 1) l = ((at_ r α c t l).1 + β * (s.1 - (at_ r α c t l).1), (at_ r α c t l).2 + β * s.2) := by
    have h1 : spot w.1.n α c (r.posAt t l 1) (aimAt r (t + 1) l) =
        partWay (spot w.1.n α c (r.posAt t l 1) (r.posAt t l)) s β := by
      rw [hg, Function.update_self, ← eD]
      exact shape_mix hn (e l).isLt (h.2 l).1 hcD b0 b1 hz
    have h3 := congrArg Prod.fst h1
    have h4 := congrArg Prod.snd h1
    unfold spot partWay at h3 h4
    simp only at h3 h4
    refine Prod.ext h3 ?_
    show (aimAt r (t + 1) l 1 - 0) / α = (r.posAt t l 1 - 0) / α + β * s.2
    have h5 : (aimAt r (t + 1) l 1 - 0) / α = (r.posAt t l 1 - 0) / α + (aimAt r (t + 1) l 1 - r.posAt t l 1) / α := by ring
    rw [h5, h4]; ring
  refine ⟨by unfold to_ at_ shape; rw [hi], ?_, ?_, fun hw h25 heq => ?_⟩
  · rw [ey]
    show _ ≤ offs b (_ + β * (s.1 - _))
    rw [offs_mix hb]
    exact Settle.le_mix b0 b1 (min_le_right _ _) g1
  · rw [ey]
    show (at_ r α c t l).2 + β * s.2 ≤ _
    nlinarith
  · rcases hd with rfl | hd
    · refine g3 hw h25 ?_
      rw [heq] at ey
      have h3 := congrArg Prod.fst ey
      have h4 := congrArg Prod.snd ey
      simp only at h3 h4
      exact Prod.ext (by show s.1 = _; linarith) (by show s.2 = 0; linarith)
    · have cz : FCol w.1.n (e l) (fold w.1.n ((z 0 - c) / α)) := by
        rw [hz 0]; exact plane_between hn hα (h.2 l).1 hcD (on_way b0 b1)
      have h5 := Service.sqDist_spot (h := 0) hn (e l).isLt hδ.le (h.2 l).1 cz hd
      have h6 : spot w.1.n α c 0 z = at_ r α c t l := by
        rw [← heq]; unfold to_ shape; rw [hg, Function.update_self]
      rw [h6] at h5
      have h7 : Service.sqDist (spot w.1.n α c 0 (r.posAt t l)) (at_ r α c t l) = 0 := by
        show Service.sqDist (at_ r α c t l) (at_ r α c t l) = 0
        unfold Service.sqDist; ring
      rw [h7] at h5
      have : 0 < (δ / α) ^ 2 := by positivity
      linarith

/-- Place and target of the leader `l` with base `b` are at least `o` outside the base (`o < 0`: at most `-o` inside), and
not above `h`. -/
structure Past (r : SepERun (axesAt δ) program w.1 w.junk) (α c b o h : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop where
  out : o ≤ offs b (at_ r α c t l).1
  low : (at_ r α c t l).2 ≤ h
  aim_out : o ≤ offs b (to_ r α c t l).1
  aim_low : (to_ r α c t l).2 ≤ h

/-- The target is strictly further out than `o`, or strictly lower than `h`. -/
def Gone (r : SepERun (axesAt δ) program w.1 w.junk) (α c b o h : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  o < offs b (to_ r α c t l).1 ∨ (to_ r α c t l).2 < h

/-- **One event**: a leader that gets no new target in a sound view or a homecoming goes only down and out. -/
theorem past_succ (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {α c b o h : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {t : ℕ} (hS : Stay r α c e t) {l : Fin w.1.n}
    (hl : Leads (at_ r α c t) b l) (hb : b ≠ 0) (ho : o ≤ 2 / 5) (hP : Past r α c b o h l t)
    (hno : aimAt r (t + 1) l ≠ aimAt r t l → ¬ Sees r α c t l) :
    Past r α c b o h l (t + 1) ∧ (o < 2 / 5 → Gone r α c b o h l t → Gone r α c b o h l (t + 1)) := by
  have hx := hS.framed.inj hn
  -- the target does not change
  have still : aimAt r (t + 1) l = aimAt r t l → (o ≤ offs b (at_ r α c (t + 1) l).1 ∧ (at_ r α c (t + 1) l).2 ≤ h) →
      Past r α c b o h l (t + 1) ∧ (o < 2 / 5 → Gone r α c b o h l t → Gone r α c b o h l (t + 1)) := by
    intro ha hp
    have e1 : to_ r α c (t + 1) l = to_ r α c t l := by unfold to_ shape; rw [ha]
    exact ⟨⟨hp.1, hp.2, by rw [e1]; exact hP.aim_out, by rw [e1]; exact hP.aim_low⟩, fun _ hG => by
      unfold Gone; rw [e1]; exact hG⟩
  have same : r.posAt (t + 1) l = r.posAt t l → o ≤ offs b (at_ r α c (t + 1) l).1 ∧ (at_ r α c (t + 1) l).2 ≤ h := by
    intro hp
    have e1 : at_ r α c (t + 1) l = at_ r α c t l := by unfold at_ shape; rw [hp]
    rw [e1]; exact ⟨hP.out, hP.low⟩
  rcases (run_event hr (fun a b e => hx (congrArg (fun q : P => q 0) e))).1 with
    ⟨hp, hg⟩ | ⟨i, q, hq, hp, hg⟩ | ⟨i, z, hz⟩
  · exact still (by rw [hg]) (same (by rw [hp]))
  · refine still (by rw [hg]) ?_
    by_cases hi : l = i
    swap
    · exact same (by rw [hp, Function.update_of_ne hi])
    subst hi
    obtain ⟨β, b0, b1, eq⟩ := Two.Pre.seg hq
    have hmix : at_ r α c (t + 1) l = partWay (at_ r α c t l) (to_ r α c t l) β := by
      unfold at_ to_ shape
      rw [hp, Function.update_self]
      exact shape_mix hn (e l).isLt (hS.2 l).1 (hS.2 l).2 b0 b1 eq
    rw [hmix]
    unfold partWay
    refine ⟨?_, Settle.mix_le b0 b1 hP.low hP.aim_low⟩
    show o ≤ offs b (_ + β * (_ - _))
    rw [offs_mix hb]
    exact Settle.le_mix b0 b1 hP.out hP.aim_out
  · have hz' := hz
    obtain ⟨σ, D, β, O, hi, hp, hg, -⟩ := hz'
    by_cases hli : l = i
    swap
    · exact still (by rw [hg, Function.update_of_ne hli]) (same (by rw [hp]))
    subst hli
    by_cases ha : aimAt r (t + 1) l = aimAt r t l
    · exact still ha (same (by rw [hp]))
    obtain ⟨g0, g1, g2, -⟩ := look_goes hδ hn h2 hS hl hb hz (hno ha)
    obtain ⟨s1, s2⟩ := same (by rw [hp])
    refine ⟨⟨s1, s2, le_trans (le_min ho hP.out) g1, g2.trans hP.low⟩, fun ho' hG => ?_⟩
    unfold Gone at hG ⊢
    rw [g0] at hG
    rcases hG with hG | hG
    · exact .inl (lt_of_lt_of_le (lt_min ho' hG) g1)
    · exact .inr (lt_of_le_of_lt g2 hG)

/-- **A stretch in which the leader gets no target in a sound view or a homecoming**: it goes only down and out. -/
theorem past_run (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {α c b o h : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {s : ℕ} (hS : Stay r α c e s) {l : Fin w.1.n}
    (hl : Leads (at_ r α c s) b l) (hb : b ≠ 0) (ho : o ≤ 2 / 5) (hP : Past r α c b o h l s) :
    ∀ t ≥ s, (∀ u, s ≤ u → u < t → aimAt r (u + 1) l ≠ aimAt r u l → ¬ Sees r α c u l) →
      Past r α c b o h l t ∧ (o < 2 / 5 → Gone r α c b o h l s → Gone r α c b o h l t) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => ⟨hP, fun _ h => h⟩
  | succ t hst ih =>
    intro hno
    obtain ⟨i1, i2⟩ := ih fun u h1 h3 => hno u h1 (by omega)
    have hS' := stay_run hr hn h2 hS t hst
    obtain ⟨j1, j2⟩ := past_succ hδ hr hn h2 hS' (lead_same hn hS hS' hl) hb ho i1 (hno t hst (by omega))
    exact ⟨j1, fun a b => j2 a (i2 a b)⟩

/-! ## Outside, a leader comes back only by a homecoming -/

/-- A view with a leader outside its end base is sound for no own colour. -/
theorem outer_not_sound {α c b : ℝ} {l : Fin w.1.n} {t : ℕ} (hl : Leads (at_ r α c t) b l) (hb : b ≠ 0)
    (ho : 0 < offs b (at_ r α c t l).1) (hs : Sees r α c t l) :
    ∃ H, HomeAt w.1.n (Finset.univ.image (at_ r α c t)) H := by
  rcases hs with h | ⟨a, -, h, -⟩
  · exact h
  · refine absurd ?_ (h b hl.1 _ (Finset.mem_image_of_mem _ (Finset.mem_univ l)) hl.2).2
    show Outside b (at_ r α c t l).1
    unfold Outside
    rw [ite_eq_right hb, ← offs_end hb]
    exact ho

/-- **Who is outside stays outside until a homecoming calls it**: place and target at least `o > 0` outside the end base. -/
theorem outer_run (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {α c b o h : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {s : ℕ} (hS : Stay r α c e s) {l : Fin w.1.n}
    (hl : Leads (at_ r α c s) b l) (hb : b ≠ 0) (h0 : 0 < o) (ho : o ≤ 2 / 5) (hP : Past r α c b o h l s) :
    ∀ t ≥ s, (∀ u, s ≤ u → u < t → aimAt r (u + 1) l ≠ aimAt r u l →
        ¬ ∃ H, HomeAt w.1.n (Finset.univ.image (at_ r α c u)) H) → Past r α c b o h l t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => hP
  | succ t hst ih =>
    intro hno
    have i1 := ih fun u h1 h3 => hno u h1 (by omega)
    have hS' := stay_run hr hn h2 hS t hst
    have hl' := lead_same hn hS hS' hl
    exact (past_succ hδ hr hn h2 hS' hl' hb ho i1 fun ha hs =>
      hno t hst (by omega) ha (outer_not_sound hl' hb (lt_of_lt_of_le h0 i1.out) hs)).1

/-- **A return of a leader that is outside is a homecoming.**  If place and target of the leader are outside at some time
`s` before its `i`-th return, and no homecoming has given it a target since then, then the return sees a homecoming, not
sound places. -/
theorem outer_return (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {α c b o h : ℝ} (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {s : ℕ} {l : Fin w.1.n}
    (hl : Leads (at_ r α c s) b l) (hb : b ≠ 0) (h0 : 0 < o) (ho : o ≤ 2 / 5) (hP : Past r α c b o h l s)
    {k : ℕ} {a d : ℕ → ℕ} (hR : Returns r α c l k a d) {i : ℕ} (hi : i < k) (hs : s ≤ d i)
    (hno : ∀ u, s ≤ u → u < d i → aimAt r (u + 1) l ≠ aimAt r u l →
      ¬ ∃ H, HomeAt w.1.n (Finset.univ.image (at_ r α c u)) H) :
    ∃ H, HomeAt w.1.n (Finset.univ.image (at_ r α c (d i))) H := by
  obtain ⟨e, h0'⟩ := stay_start hδ hr hn h2 hF
  have hS := stay_run hr hn h2 h0' s (Nat.zero_le s)
  have hS' := stay_run hr hn h2 hS (d i) hs
  exact outer_not_sound (lead_same hn hS hS' hl) hb
    (lt_of_lt_of_le h0 (outer_run hδ hr hn h2 hS hl hb h0 ho hP (d i) hs hno).out) (hR.1 i hi).2.2.2.1

/-! ## One ray, one return -/

/-- The angle of the signal of the follower `f`, whose column is `e f`, for the base `b`. -/
def slope (col : Fin w.1.n → Fin w.1.m) (e : Fin w.1.n ≃ Fin w.1.n) (b : ℝ) (f : Fin w.1.n) : ℝ :=
  ang w.1.n (palette col).card b (((e f : Fin w.1.n) : ℝ) - half w.1.n) (rk (palette col) (col f))

/-- The leader `l` is at time `t` on the ray from `(b, Ξ)` to the signal of the follower `f` of its half, not at
`(b, Ξ)`. -/
def OnRayOf (r : SepERun (axesAt δ) program w.1 w.junk) (α c b Ξ : ℝ) (l f : Fin w.1.n) (t : ℕ) : Prop :=
  Inner w.1.n (at_ r α c t f).1 ∧ Own b (at_ r α c t f).1 ∧
    ∃ s : ℝ, 0 < s ∧ at_ r α c t l = onWay b Ξ (signalFor w.1.col (at_ r α c t) b Ξ f) s

/-- **The place on a ray of an end base**: `s cos θ / 3` inside and `s sin θ / 3` below, with `0 < θ < π/2`. -/
theorem ray_place (hn : 5 ≤ w.1.n) {α c b Ξ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {t : ℕ} (hS : Stay r α c e t)
    (hb : Base w.1.n b) (hb0 : b ≠ 0) {l f : Fin w.1.n} (h : OnRayOf r α c b Ξ l f t) :
    (0 < slope w.1.col e b f ∧ slope w.1.col e b f < Real.pi / 2) ∧ ∃ s : ℝ, 0 < s ∧
      offs b (at_ r α c t l).1 = -(s * Real.cos (slope w.1.col e b f)) ∧
      (at_ r α c t l).2 = Ξ - s * Real.sin (slope w.1.col e b f) := by
  obtain ⟨hf, ho, s, s0, hx⟩ := h
  have hu : (at_ r α c t f).1 = ((e f : Fin w.1.n) : ℝ) - half w.1.n := 
    ((hS.2 f).1.resolve_left fun h => hf _ h.1 h.2).2
  have hcol : OnCol w.1.n (at_ r α c t f).1 := ⟨e f, (e f).isLt, hu⟩
  have ho' : ¬ Odd w.1.n := fun h => hb0 ((base_odd h).1 hb)
  obtain ⟨i, s', hi, hi2, hs', hv⟩ := col_offset hb hcol ho hf.foll
  have k1 := rk_pos (mem_palette w.1.col f)
  have k2 := rk_le (palette w.1.col) (w.1.col f)
  have hh : half w.1.n = ((w.1.n : ℝ) - 1) / 2 := rfl
  have hr5 : (5 : ℝ) ≤ w.1.n := by exact_mod_cast hn
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hlt : (((e f : Fin w.1.n) : ℕ) : ℝ) + 1 ≤ w.1.n := by exact_mod_cast (e f).isLt
  have hge : (0 : ℝ) ≤ (((e f : Fin w.1.n) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hsb : s' = -Real.sign b := by
    rcases (base_even ho').1 hb with rfl | rfl
    · rw [Real.sign_of_pos (by linarith)]
      rcases hs' with rfl | rfl
      · exfalso; rw [hu] at hv; linarith
      · rfl
    · rw [Real.sign_of_neg (by linarith)]
      rcases hs' with rfl | rfl
      · norm_num
      · exfalso; rw [hu] at hv; linarith
  have hsl : slope w.1.col e b f = theta w.1.n (palette w.1.col).card i (rk (palette w.1.col) (w.1.col f)) := by
    unfold slope ang theta
    rw [← hu, hv]
    have : |b + s' * (i : ℝ) - b| = i := by
      rw [add_sub_cancel_left]
      rcases hs' with rfl | rfl
      · rw [one_mul, abs_of_pos (by linarith)]
      · rw [neg_one_mul, abs_neg, abs_of_pos (by linarith)]
    rw [this]
  have hsig : signalFor w.1.col (at_ r α c t) b Ξ f = (b + s' * (Real.cos (slope w.1.col e b f) / 3),
      Ξ - Real.sin (slope w.1.col e b f) / 3) := by
    unfold signalFor
    rw [hv, hsl]
    exact sig_eval _ _ b Ξ _ hi hs'
  refine ⟨by rw [hsl]; exact theta_mem hi hi2 k1 k2, s / 3, by positivity, ?_, ?_⟩
  · rw [hx, hsig, offs_end hb0, hsb]
    unfold onWay
    simp only
    linear_combination (-(s * Real.cos (slope w.1.col e b f)) / 3) * sign_sq hb0
  · rw [hx, hsig]
    unfold onWay
    simp only
    ring

/-- **Down or out from one ray means a steeper ray.** -/
theorem steeper {θ θ' s s' : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (h0' : 0 < θ') (h1' : θ' < Real.pi / 2) (hs : 0 < s)
    (hs' : 0 < s') (ho : -(s * Real.cos θ) ≤ -(s' * Real.cos θ')) (hd : s * Real.sin θ ≤ s' * Real.sin θ')
    (hne : -(s * Real.cos θ) < -(s' * Real.cos θ') ∨ s * Real.sin θ < s' * Real.sin θ') : θ < θ' := by
  have c0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have c0' : 0 < Real.cos θ' := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1'⟩
  have d0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have p1 := mul_pos hs c0
  have p2 := mul_pos hs' c0'
  have p3 := mul_pos hs d0
  have key : (s * Real.sin θ) * (s' * Real.cos θ') < (s' * Real.sin θ') * (s * Real.cos θ) := by
    rcases hne with h | h
    · calc (s * Real.sin θ) * (s' * Real.cos θ') < (s * Real.sin θ) * (s * Real.cos θ) :=
            mul_lt_mul_of_pos_left (by linarith) p3
        _ ≤ _ := mul_le_mul_of_nonneg_right hd p1.le
    · calc (s * Real.sin θ) * (s' * Real.cos θ') ≤ (s * Real.sin θ) * (s * Real.cos θ) :=
            mul_le_mul_of_nonneg_left (by linarith) p3.le
        _ < _ := mul_lt_mul_of_pos_right h p1
  have hsin : Real.sin (θ - θ') < 0 := by
    rw [Real.sin_sub]
    have : s * s' * (Real.sin θ * Real.cos θ' - Real.cos θ * Real.sin θ') < 0 := by linarith
    exact neg_of_mul_neg_right this (mul_pos hs hs').le
  by_contra hle
  exact absurd (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])) (not_le.2 hsin)

/-- **Returns on the rays of one `Ξ` are at most `n`**, for an end leader.  `a i < d i` are the times of a sequence of
returns.  HYPOTHESES, each named in the table: `hray`, the `i`-th return finds the leader on the ray of a follower `f i`
under one common `Ξ`; `hkeep`, the leader is still on that ray when it next begins a break; `hfirst`, in the break itself
the leader gets no target in a sound view or a homecoming. -/
theorem ray_returns (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {α c b Ξ : ℝ} (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {l : Fin w.1.n} (hb : b ≠ 0)
    {k : ℕ} {a d : ℕ → ℕ} (hR : Returns r α c l k a d) (hl : Leads (at_ r α c 0) b l) {f : ℕ → Fin w.1.n}
    (hray : ∀ i < k, OnRayOf r α c b Ξ l (f i) (d i))
    (hkeep : ∀ i, i + 1 < k → OnRayOf r α c b Ξ l (f i) (a (i + 1)))
    (hfirst : ∀ i < k, ∀ u, a i ≤ u → u < d i → aimAt r (u + 1) l ≠ aimAt r u l → ¬ Sees r α c u l) : k ≤ w.1.n := by
  obtain ⟨e, h0⟩ := stay_start hδ hr hn h2 hF
  have hS := fun t => stay_run hr hn h2 h0 t (Nat.zero_le t)
  have step : ∀ i, i + 1 < k → slope w.1.col e b (f i) < slope w.1.col e b (f (i + 1)) := by
    intro i hi
    obtain ⟨had, ⟨⟨hlk, -, hW⟩, hns⟩, ⟨hlk', -⟩, -⟩ := hR.1 (i + 1) hi
    obtain ⟨⟨p1, p2⟩, s, s0, q1, q2⟩ := ray_place hn (hS _) hl.1 hb (hkeep i hi)
    obtain ⟨⟨p1', p2'⟩, s', s0', q1', q2'⟩ := ray_place hn (hS _) hl.1 hb (hray (i + 1) hi)
    have hla := lead_same hn h0 (hS (a (i + 1))) hl
    have c0 : 0 < Real.cos (slope w.1.col e b (f i)) := Real.cos_pos_of_mem_Ioo ⟨by linarith, p2⟩
    have hneg : offs b (at_ r α c (a (i + 1)) l).1 < 0 := by rw [q1]; have := mul_pos s0 c0; linarith
    have hinj : ∀ t, Function.Injective (r.posAt t) := fun t x y h =>
      (hS t).framed.inj hn (congrArg (fun q : P => q 0) h)
    obtain ⟨z, hz⟩ := (run_event hr (hinj _)).2 l hlk
    obtain ⟨g0, g1, g2, g3⟩ := look_goes hδ hn h2 (hS _) hla hb hz hns
    have hpos : at_ r α c (a (i + 1) + 1) l = at_ r α c (a (i + 1)) l := by
      obtain ⟨σ, D, β, O, -, hp, -⟩ := hz
      unfold at_ shape; rw [hp]
    have hmin : offs b (at_ r α c (a (i + 1)) l).1 ≤ offs b (to_ r α c (a (i + 1) + 1) l).1 :=
      le_trans (le_min (by linarith) le_rfl) g1
    have hP : Past r α c b (offs b (at_ r α c (a (i + 1)) l).1) (at_ r α c (a (i + 1)) l).2 l (a (i + 1) + 1) :=
      ⟨by rw [hpos], by rw [hpos], hmin, g2⟩
    have hG : Gone r α c b (offs b (at_ r α c (a (i + 1)) l).1) (at_ r α c (a (i + 1)) l).2 l (a (i + 1) + 1) := by
      by_contra hno
      unfold Gone at hno
      push Not at hno
      exact g3 hW (by linarith) (Prod.ext (offs_inj hb (le_antisymm hno.1 hmin)) (le_antisymm g2 hno.2))
    obtain ⟨j1, j2⟩ := past_run hδ hr hn h2 (hS _) (lead_same hn h0 (hS _) hl) hb (by linarith) hP (d (i + 1)) had
      fun u h1 h3 => hfirst (i + 1) hi u (by omega) h3
    have hG' := j2 (by linarith) hG
    -- at the return the leader is at its target
    obtain ⟨z', σ, D, β, O, hi', -⟩ := (run_event hr (hinj _)).2 l hlk'
    have eaim : to_ r α c (d (i + 1)) l = at_ r α c (d (i + 1)) l := by unfold to_ at_ shape; rw [hi']
    unfold Gone at hG'
    rw [eaim] at hG'
    have o1 := j1.out
    have o2 := j1.low
    rw [q1, q1'] at o1
    rw [q2, q2'] at o2
    rw [q1, q1', q2, q2'] at hG'
    exact steeper p1 p2 p1' p2' s0 s0' o1 (by linarith) (hG'.imp id fun h => by linarith)
  have mono : ∀ i j, i < j → j < k → slope w.1.col e b (f i) < slope w.1.col e b (f j) := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact fun h => step i h
    | succ j _ ih => exact fun h => (ih (by omega)).trans (step j h)
  have inj : Function.Injective fun i : Fin k => f i := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · have := mono i j h j.isLt
      simp only at hij
      rw [hij] at this; exact absurd this (lt_irrefl _)
    · exact h
    · have := mono j i h i.isLt
      simp only at hij
      rw [hij] at this; exact absurd this (lt_irrefl _)
  simpa using Fintype.card_le_of_injective _ inj

end runs

end SevenReturns

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

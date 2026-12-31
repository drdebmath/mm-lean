module

public import MobilityMatters.Survey.Separation.Async.SevenOddService

@[expose] public section

/-!
# Seventh revision for `separation/async`: signals and final phases late in a stretch, odd `n ≥ 7`

Hub task 7231, which continues 7224 (`Async/SevenOddService.lean`).  Source: [Flocchini2025Separation], "Asynchronous Separation of
Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the final phase are on
pp. 187-188, LAST SIGNAL on p. 188.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task 7113), never the
printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**`LateServiceFirst` is neither proved nor refuted, and `SevenSeen.InsideEnds` stays OPEN**, also for odd `n ≥ 7`.  Proved are
two parts, both for stretches in which services, final phases, homecomings and last signals come in any order.

| source | Lean | status |
|---|---|---|
| ours: `SevenSeen.InsideEnds`, on pp. 187-188 | `SevenSeen.InsideEnds` | **OPEN** |
| ours: from `C` epochs on, services come first | `SevenOddLate.LateServiceFirst` | **OPEN**, STATED ONLY |
| ours: the conclusion of `InsideEnds` for odd `n ≥ 7` | `SevenOddLate.over_of_late` | PROVED (CONDITIONAL: `LateServiceFirst`, which is open) |
| pp. 187-188: a signal is right if one other follower has the height that it had at the last *Look* of the leader; and it is `Held`, or that *Look* saw the called follower on its row | `SevenOddLate.Part.right_of_rest` | PROVED (CONDITIONAL: `Part`, that follower, the last *Look* of the leader is in the stretch, the leader is off the middle column) |
| pp. 187-188: the leader holds a signal as long as a follower keeps its height, until it sees the called follower on its row | `SevenOddLate.Part.held_of_rest` | PROVED (CONDITIONAL: `Part`, `Held` at the start, and that follower, on `Ξ` or on its row at the start) |
| pp. 187-188: every *Look* of the leader has one reading | `SevenOddLate.Part.see` | PROVED, one *Look* (CONDITIONAL: `Part`; not for a final phase seen from the middle column) |
| p. 188: after a quiet final phase the leader sees only final phases | `SevenOddLate.Part.final_of_quiet` | PROVED (CONDITIONAL: `Part`, `Quiet` at one time) |
| ours: so `ServiceFirst` holds from there on | `SevenOddLate.Part.serviceFirst_of_quiet` | PROVED (CONDITIONAL: the same) |
| ours: what a service after a final phase needs | `SevenOddLate.Part.far_of_service` | PROVED (CONDITIONAL: `Part`) |
| ours: a quiet final phase ends the start in `21 · size` epochs | `SevenOddLate.Part.over_of_quiet` | PROVED (CONDITIONAL: `Part`, `Quiet` at one time) |
| ours: `Seen` and `Inside` give `Part` | `SevenOddLate.part_of` | PROVED (CONDITIONAL: `Solo`, so odd `n ≥ 7`) |

The hypotheses are about the stretch from `s` to `T`; none of them is proved to hold in a run:

* `Part`: the setting `SevenSeenOdd.Solo` (an admitted run in a frame, odd `n ≥ 7`, two colours, the leader named), the leader is
  less than `1/3` from the middle column, place and target, and each of its *Looks* sees a homecoming, a service or a final phase.
* `Quiet` at a time: the leader looks, sees a final phase, is exactly on the middle column, and no follower has a target more than
  `1/4` away from its place.
* `Held`: place and target of the leader are the signal point for the true colour of the follower.
* `Seen` and `Inside`: the hypotheses of `InsideEnds`, see `Async/SevenOddService.lean`.

## Why

1. **One reading** (`Part.see`).  In a service, in a homecoming, and in a final phase seen from off the middle column, each follower
   is on `X`, on its row, or between them with the leader at its signal point.  Afterwards the leader is on a ray below `(0, X)` or
   on the home line above it (`Aim`).
2. **One follower at rest is enough** (`See.kept`).  A signal obeyed on that leg is read under some `Y` with `X ≤ Y ≤ X + 5/12`
   (`Aim.circle`), and all other followers are on `Y` or on their rows under `Y`.  Rows are `3/2` or more below, so a follower with
   the same height at both times gives `Y = X`.  The argument does not ask that heights only fall, so it allows last signals.
   Hence **a wrong signal, or a signal that is given up, needs that all other followers change their heights** within one leg.
3. **The band** (`band`, `final_of_band`).  While the leader is on the middle column, two readings of a final phase share a follower
   that is no caller.  So all levels stay in `[Ξ - 1/2, Ξ + 1/4]`.  A service that is no final phase needs two followers whose
   levels differ by `1` or more.

## What is left for `LateServiceFirst` (a flat list)

1. After a fixed number of epochs not all followers but one move within one leg of the leader.  With `right_of_rest` and
   `held_of_rest` this gives that late signals are right and held.
2. A final phase late in the stretch is quiet.  By hand: a longer pending move is an old signal, and 1 excludes it.  A final phase seen
   from off the middle column is not `Quiet`.
3. The case in which `ServiceFirst` starts from a last signal and not from a view of the leader.
4. The leader can go down a row again and again before 1 is reached.  By hand each such descent lowers the reading of the next
   final phase, so a lower bound on the heights should limit their number; not proved, and no lemma for it is given here.

## Search: evidence, not a proof

**The program of task 7224 had a wrong rule**: for odd `n` a follower that reads a final phase does not stay because the reading is
not legitimate; `Three.Reply` has this clause only for even `n`.  So the counts in the docstring of `SevenOddService.lean` are those
of another program.  Its Lean theorems are not touched.

With the right rule, exact arithmetic (integer vectors over a basis of a real cyclotomic field), best first and not exhaustive, from
planted states that a run need not reach: `(n, colours) = (7, 2), (7, 3), (9, 2)`, 7 runs, about 6 CPU-minutes.  Signals with a wrong
rank: only in the first epoch.  Signals not held: only in the first two.  A service after a final phase or a last signal: 12 times,
all in the first epoch, and never without a pending signal.  Limits: few states after the second epoch, since the runs are clean by
then; no homecoming was reached; no start that a run reaches was tried.  The control `n = 5` shows faults in the first two epochs; it
stands in for the start of task 7160, which has two leaders and so is none for odd `n`.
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

namespace SevenOddLate

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenNoSink (Moves looks_same)
open SevenSeenInside (seenBy lev)
open SevenSeenOver (off_ray)
open SevenSeenOdd (Solo Raw Reads L G solo_of team_at not_wait not_out inner_of own_mid foll_ne final_reads mk_final
  lead_nearer mix_mem go)
open SevenSeenService (On Seen1 View Obeyed SeesFinal halfOf mem_half sigA sigD below far row_at signal_at same_half serve_of
  view_of on_iff)
open SevenOddService (Geo geo_of home_look home_stay call_of ServiceFirst stretch over_of_raw over_of_serviceFirst)

/-! ## One leg of the leader as numbers -/

section numbers

variable {N : ℕ} {H : Finset (Fin N)} {a d ρ κ h h₁ : Fin N → ℝ} {X Y p v p' v' z' : ℝ} {f c : Fin N}

/-- **Place and target of the leader fit `X`**: both on one ray below `(0, X)`, or both on the home line above `X`. -/
def Aim (H : Finset (Fin N)) (a d : Fin N → ℝ) (X p v p' v' : ℝ) : Prop :=
  (∃ g ∈ H, ∃ s s' : ℝ, (0 ≤ s ∧ s ≤ 1) ∧ (0 ≤ s' ∧ s' ≤ 1) ∧ On (a g) (d g) X s p v ∧ On (a g) (d g) X s' p' v') ∨
    (|p| < 1 / 3 ∧ v = X + |p| / 4 ∧ |p'| ≤ |p| ∧ 0 ≤ p * p' ∧ v' = X + |p'| / 4)

/-- **One *Look* of the leader with the reading `X`**, whatever it sees: every follower is on `X`, on its row, or on the way
between them while the leader is at its signal point; and at the signal point of a follower that is not on its row it stays. -/
structure See (H : Finset (Fin N)) (a d ρ h : Fin N → ℝ) (X p v p' v' : ℝ) : Prop where
  fit : ∀ g ∈ H, Seen1 (a g) (d g) (ρ g) X (h g) p v
  aim : Aim H a d X p v p' v'
  stay : ∀ g ∈ H, On (a g) (d g) X 1 p v → h g ≠ X - ρ g → On (a g) (d g) X 1 p' v'

theorem See.of_view (G : Geo H a d ρ κ) (V : View H a d ρ κ h X p v p' v') : See H a d ρ h X p v p' v' := by
  obtain ⟨V1, g, hg, s, s', s0, s1, s0', s1', e1, e2, -, c2, -⟩ := V
  refine ⟨V1, .inl ⟨g, hg, s, s', ⟨s0, s1⟩, ⟨s0', s1'⟩, e1, e2⟩, fun k hk h1 h2 => ?_⟩
  obtain ⟨es, rfl⟩ := G.ray hk hg one_pos s0 h1 e1
  subst es
  rcases s1'.eq_or_lt with rfl | hlt
  · exact e2
  · exact absurd (c2 hlt) h2

/-- On the way the leader still fits `X`. -/
theorem Aim.seg (A : Aim H a d X p v p' v') {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) :
    Aim H a d X (p + β * (p' - p)) (v + β * (v' - v)) p' v' := by
  rcases A with ⟨g, hg, s, s', ⟨s0, s1⟩, hs', e1, e2⟩ | ⟨h1, h2, h3, h4, h5⟩
  · exact .inl ⟨g, hg, s + β * (s' - s), s', mix_mem b0 b1 ⟨s0, s1⟩ hs', hs',
      ⟨by rw [e1.1, e2.1]; ring, by rw [e1.2, e2.2]; ring⟩, e2⟩
  · have key : |p + β * (p' - p)| = |p| + β * (|p'| - |p|) := by
      rcases le_total 0 p with hp | hp <;> rcases le_total 0 p' with hp' | hp'
      · rw [abs_of_nonneg hp, abs_of_nonneg hp', abs_of_nonneg (mix_mem b0 b1 ⟨hp, le_max_left p p'⟩ ⟨hp', le_max_right p p'⟩).1]
      · have : p * p' = 0 := le_antisymm (mul_nonpos_of_nonneg_of_nonpos hp hp') h4
        rcases mul_eq_zero.1 this with rfl | rfl
        · have : p' = 0 := by rw [abs_zero] at h3; exact abs_nonpos_iff.1 h3
          subst this; simp
        · have : 0 ≤ p + β * (0 - p) := by nlinarith
          rw [abs_of_nonneg this, abs_of_nonneg hp, abs_zero]
      · have : p * p' = 0 := le_antisymm (mul_nonpos_of_nonpos_of_nonneg hp hp') h4
        rcases mul_eq_zero.1 this with rfl | rfl
        · have : p' = 0 := by rw [abs_zero] at h3; exact abs_nonpos_iff.1 h3
          subst this; simp
        · have : p + β * (0 - p) ≤ 0 := by nlinarith
          rw [abs_of_nonpos this, abs_of_nonpos hp, abs_zero]; ring
      · rw [abs_of_nonpos hp, abs_of_nonpos hp', abs_of_nonpos (mix_mem b0 b1 ⟨min_le_left p p', hp⟩ ⟨min_le_right p p', hp'⟩).2]
        ring
    have n1 := abs_nonneg p'
    refine .inr ⟨?_, ?_, ?_, ?_, h5⟩
    · rw [key]; nlinarith
    · rw [key, h2, h5]; ring
    · rw [key]; nlinarith
    · have : (p + β * (p' - p)) * p' = (1 - β) * (p * p') + β * p' ^ 2 := by ring
      rw [this]
      exact add_nonneg (mul_nonneg (by linarith) h4) (mul_nonneg b0 (sq_nonneg _))

/-- **The circle**: a signal read under `Y` has `X ≤ Y ≤ X + 5/12`. -/
theorem Aim.circle (G : Geo H a d ρ κ) (A : Aim H a d X p v p' v') {A' D : ℝ} (hD : 0 < D) (hn : A' ^ 2 + D ^ 2 = 1 / 9)
    (hp : p = A') (hv : v = Y - D) : X ≤ Y ∧ Y ≤ X + 5 / 12 := by
  rcases A with ⟨g, hg, s, s', ⟨s0, s1⟩, -, e1, -⟩ | ⟨h1, h2, -⟩
  · obtain ⟨c1, c2, -⟩ := G.circle hg s0 s1 e1 hD hn hp hv
    exact ⟨c1, by linarith⟩
  · have := abs_nonneg p
    have : D ≤ 1 / 3 := by nlinarith [sq_nonneg A']
    constructor <;> linarith

/-- **A follower that keeps its height keeps the reading**: if `c` has at the signal for `f` the height that the leader saw in
its last *Look*, the signal is read under the leader's own `X`. -/
theorem See.kept (G : Geo H a d ρ κ) (S : See H a d ρ h X p v p' v') {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1)
    (O : Obeyed H a d ρ h₁ f Y (p + β * (p' - p)) (v + β * (v' - v)) z') (hc : c ∈ H) (hcf : c ≠ f) (hr : h₁ c = h c) :
    Y = X := by
  obtain ⟨A, D, W, hD, hn, hp, hv, ho, -⟩ := O
  obtain ⟨c1, c2⟩ := (S.aim.seg b0 b1).circle G hD hn hp hv
  have hρ := G.row c hc
  have h1 := ho c hc hcf
  rw [hr] at h1
  rcases S.fit c hc with h2 | h2 | ⟨h2, h3, h4⟩
  · rcases h1 with h1 | h1 <;> linarith
  · rcases h1 with h1 | h1 <;> linarith
  · have h5 := S.stay c hc h4 h2.ne'
    exact G.at_point hc (p := p + β * (p' - p)) (v := v + β * (v' - v))
      ⟨by rw [h4.1, h5.1]; ring, by rw [h4.2, h5.2]; ring⟩ hD hn hp hv

/-- **A signal under the leader's own `X` is right**: the leader is at the signal point for the true colour of `f`, and it stays
there unless it saw `f` on its row. -/
theorem See.right (G : Geo H a d ρ κ) (S : See H a d ρ h X p v p' v') {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1)
    (O : Obeyed H a d ρ h₁ f X (p + β * (p' - p)) (v + β * (v' - v)) z') :
    On (a f) (d f) X 1 (p + β * (p' - p)) (v + β * (v' - v)) ∧ X - ρ f ≤ z' ∧ z' ≤ h₁ f ∧
      (On (a f) (d f) X 1 p' v' ∨ h f = X - ρ f) := by
  obtain ⟨A, D, W, hD, hn, hp, hv, -, hd, -, z1, z2⟩ := O
  rcases S.aim.seg b0 b1 with ⟨-, -⟩ | ⟨-, h2, -⟩
  swap
  · have := abs_nonneg (p + β * (p' - p))
    exfalso; linarith
  rcases S.aim with ⟨g, hg, s, s', ⟨s0, s1⟩, ⟨s0', s1'⟩, e1, e2⟩ | ⟨-, h2, h3, -, h5⟩
  · have hs := mix_mem b0 b1 ⟨s0, s1⟩ ⟨s0', s1'⟩
    have e3 : On (a g) (d g) X (s + β * (s' - s)) (p + β * (p' - p)) (v + β * (v' - v)) :=
      ⟨by rw [e1.1, e2.1]; ring, by rw [e1.2, e2.2]; ring⟩
    obtain ⟨es, ha, hd'⟩ := (G.circle hg hs.1 hs.2 e3 hD hn hp hv).2.2 rfl
    obtain ⟨rfl, rfl⟩ := hd g hg ha hd'
    rw [es] at e3
    refine ⟨e3, z1, z2, ?_⟩
    rcases s1'.eq_or_lt with rfl | hlt
    · exact .inl e2
    have : s = 1 := by
      by_contra hne
      have hlt' := lt_of_le_of_ne s1 hne
      rcases b1.eq_or_lt with rfl | hβ
      · linarith
      · nlinarith [mul_pos (sub_pos.2 hβ) (sub_pos.2 hlt'), mul_nonneg b0 (sub_nonneg.2 s1')]
    subst this
    by_cases hx : h g = X - ρ g
    · exact .inr hx
    · exact .inl (S.stay g hg e1 hx)
  · exfalso
    have := abs_nonneg p
    have := abs_nonneg p'
    nlinarith

/-- **The leader holds a signal while another follower keeps its height**: a *Look* at the signal point of `f` under `X`. -/
theorem See.hold (G : Geo H a d ρ κ) (S : See H a d ρ h Y p v p' v') (hf : f ∈ H) (I : On (a f) (d f) X 1 p v) (hc : c ∈ H)
    (hr : h c = X ∨ h c = X - ρ c) (hn : h f ≠ X - ρ f) : On (a f) (d f) X 1 p' v' := by
  obtain ⟨c1, c2⟩ := S.aim.circle G (Y := X) (G.pos f hf) (G.norm f hf) (by rw [I.1, one_mul]) (by rw [I.2, one_mul])
  have hρ := G.row c hc
  have e : Y = X := by
    rcases S.fit c hc with h2 | h2 | ⟨-, -, h4⟩
    · rcases hr with h1 | h1 <;> linarith
    · rcases hr with h1 | h1 <;> linarith
    · exact G.at_point hf I (G.pos c hc) (G.norm c hc) (by rw [h4.1, one_mul]) (by rw [h4.2, one_mul])
  subst e
  exact S.stay f hf I hn

end numbers

/-! ## A final phase that is no service -/

section places

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {l : Fin n} {a : Fin m} {Ξ : ℝ}

theorem sigA_ne (h : Team x col e) (ho : Odd n) {g : Fin n} (hg : Foll n (x g).1) : sigA col x 0 g ≠ 0 := by
  obtain ⟨s, a, d, hs, ha, -, -, -, h2⟩ := h.signal_form (col := col) ((base_odd ho).2 rfl) hg (own_mid _)
  unfold sigA
  rw [h2 0]
  simp only
  rcases hs with rfl | rfl <;> intro h <;> linarith

/-- **A service seen from the middle column, with all levels in a band of width `3/4`, is a final phase.** -/
theorem final_of_band (h : Team x col e) (ho : Odd n) (hl : Leads x 0 l) (h0 : (x l).1 = 0)
    (hI : InService n (palette col) (seenBy col x l a) Ξ)
    (hB : ∀ j k, j ≠ l → k ≠ l → lev col x j ≤ lev col x k + 3 / 4) :
    ∃ a ∈ palette col, ∃ Ξ, InFinal n (palette col) (seenBy col x l a) Ξ := by
  have foll : ∀ {j}, Foll n (x j).1 ↔ j ≠ l := foll_ne h ho hl
  obtain ⟨S, O⟩ := serve_of h hl hI
  obtain ⟨V1, g, hg, s, -, s0, s1, -, -, e1, -⟩ := view_of h h hl S O fun _ _ => rfl
  rw [h0, sub_zero] at V1 e1
  have hs : s = 0 := (mul_eq_zero.1 e1.1.symm).resolve_right (sigA_ne h ho (mem_half.1 hg).1)
  have hv : (x l).2 = Ξ := by rw [e1.2, hs]; ring
  have two : ∀ j, j ≠ l → (x j).2 = Ξ ∨ (x j).2 = Ξ - below col j := fun j hj => by
    rcases V1 j (mem_half.2 ⟨foll.2 hj, own_mid _⟩) with h1 | h1 | ⟨-, -, h1, -⟩
    · exact .inl h1
    · exact .inr h1
    · rw [one_mul] at h1
      exact absurd h1.symm (sigA_ne h ho (foll.2 hj))
  have elev : ∀ j, lev col x j = (x j).2 + below col j := fun j => by unfold lev below; ring
  have big : ∀ j, 3 / 2 ≤ below col j := fun j => by
    have : (1 : ℝ) ≤ rk (palette col) (col j) := by exact_mod_cast rk_pos (mem_palette col j)
    unfold below; linarith
  by_cases hx : ∃ j, j ≠ l ∧ (x j).2 = Ξ
  · exfalso
    obtain ⟨j, hj, ej⟩ := hx
    have all : ∀ k, k ≠ l → (x k).2 = Ξ := fun k hk => (two k hk).resolve_right fun h => by
      have := hB j k hj hk
      rw [elev, elev, h, ej] at this
      linarith [big j]
    obtain ⟨f, f', hf, hf', hne⟩ := S.two
    have hr : rk (palette col) (col f) ≠ rk (palette col) (col f') := fun e' =>
      hne (rk_eq_of_mem (mem_palette col f) (mem_palette col f') e')
    have k1 := hB f f' (foll.1 hf) (foll.1 hf')
    have k2 := hB f' f (foll.1 hf') (foll.1 hf)
    rw [elev, elev, all f (foll.1 hf), all f' (foll.1 hf')] at k1 k2
    unfold below at k1 k2
    rcases lt_or_gt_of_ne hr with hlt | hlt
    · have : (rk (palette col) (col f) : ℝ) + 1 ≤ rk (palette col) (col f') := by exact_mod_cast hlt
      linarith
    · have : (rk (palette col) (col f') : ℝ) + 1 ≤ rk (palette col) (col f) := by exact_mod_cast hlt
      linarith
  · push Not at hx
    have all : ∀ k, k ≠ l → lev col x k = Ξ := fun k hk => by rw [elev, (two k hk).resolve_left (hx k hk)]; ring
    exact ⟨col l, mem_palette col l, Ξ, mk_final h ho hl h0 (fun j hj => by rw [all j hj]; constructor <;> linarith)
      (fun j hj hne => absurd (all j hj) hne) (.inr (.inl hv))⟩

end places

/-! ## Stretches with every kind of view -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {l : Fin w.1.n} {s T : ℕ}

/-- **A stretch with services, final phases and homecomings in any order**, odd `n ≥ 7`, with the leader `l` named.  Last signals
are allowed. -/
structure Part (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) (l : Fin w.1.n) (s T : ℕ) :
    Prop where
  solo : Solo r α c e l
  near : ∀ t, s ≤ t → t ≤ T → |(plc r α c t l).1| < 1 / 3 ∧ |(tgt r α c t l).1| < 1 / 3
  view : ∀ t, s ≤ t → t < T → r.Looks t l → (∃ H, HomeX (plc r α c t) H) ∨
    (∃ a Ξ, InService w.1.n (palette w.1.col) (seenBy w.1.col (plc r α c t) l a) Ξ) ∨ SeesFinal r α c t l

/-- **`Seen` and `Inside`, the hypotheses of `SevenSeen.InsideEnds`, give a `Part`.** -/
theorem part_of (D : Solo r α c e l) (hS : ∀ l, SevenStartEnds.Seen r α c s T l)
    (hI : ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) : Part r α c e l s T :=
  ⟨D, (stretch D hS hI).1, (stretch D hS hI).2⟩

/-- **The leader holds the signal** for the true colour of `f` under `Ξ`: its place and its target are the signal point. -/
def Held (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l f : Fin w.1.n) (Ξ : ℝ) (t : ℕ) : Prop :=
  plc r α c t l = signalFor w.1.col (plc r α c t) 0 Ξ f ∧ tgt r α c t l = signalFor w.1.col (plc r α c t) 0 Ξ f

namespace Part

variable (P : Part r α c e l s T)

include P

theorem mono {s' T' : ℕ} (h : s ≤ s') (h' : T' ≤ T) : Part r α c e l s' T' :=
  ⟨P.solo, fun t a b => P.near t (h.trans a) (b.trans h'), fun t a b => P.view t (h.trans a) (by omega)⟩

theorem team {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) : Team (plc r α c t) w.1.col e := team_at P.solo (P.near t h1 h2).1

theorem geo (hsT : s ≤ T) : Geo (halfOf (plc r α c s) 0) (sigA w.1.col (plc r α c s) 0) (sigD w.1.col (plc r α c s) 0)
    (below w.1.col) (far (plc r α c s) 0) := geo_of (P.team le_rfl hsT) P.solo.odd P.solo.team.n5

theorem mem {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) {g : Fin w.1.n} (hg : g ≠ l) : g ∈ halfOf (plc r α c s) 0 := by
  have h₀ := P.team le_rfl (h1.trans h2)
  exact mem_half.2 ⟨(foll_ne h₀ P.solo.odd (P.solo.lead s)).2 hg, own_mid _⟩

/-- The signal points do not depend on the time. -/
theorem on_at {t : ℕ} (h1 : s ≤ t) (h2 : t ≤ T) {g : Fin w.1.n} (hg : g ≠ l) {Ξ : ℝ} {z : ℝ × ℝ} :
    On (sigA w.1.col (plc r α c s) 0 g) (sigD w.1.col (plc r α c s) 0 g) Ξ 1 (z.1 - 0) z.2 ↔
      z = signalFor w.1.col (plc r α c t) 0 Ξ g := by
  have h₀ := P.team le_rfl (h1.trans h2)
  rw [on_iff, onWay_one, h₀.same_signal (P.team h1 h2) (mem_half.1 (P.mem h1 h2 hg)).1]

/-- **Every *Look* of the leader, whatever it sees, has a reading** (`See`), except a final phase seen from the middle column. -/
theorem see {t : ℕ} (h1 : s ≤ t) (h2 : t < T) (hl : r.Looks t l) (hp : (plc r α c t l).1 ≠ 0 ∨ ¬ SeesFinal r α c t l) :
    ∃ X, See (halfOf (plc r α c s) 0) (sigA w.1.col (plc r α c s) 0) (sigD w.1.col (plc r α c s) 0) (below w.1.col)
      (fun g => (plc r α c t g).2) X ((plc r α c t l).1 - 0) (plc r α c t l).2 ((tgt r α c (t + 1) l).1 - 0)
      (tgt r α c (t + 1) l).2 := by
  have D := P.solo
  have h₀ := P.team le_rfl (h1.trans h2.le)
  have h := P.team h1 h2.le
  have G := P.geo (h1.trans h2.le)
  have hN := (P.near t h1 h2.le).1
  obtain ⟨-, -, hT⟩ := D.look hl
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · obtain ⟨X, β, hX, b0, b1, hz⟩ := home_look D.team.n5 (D.lead t) hT hH
    have hC := call_of h₀ h D.odd (D.lead t) hN hX
    have h3 := hC.2.2.2
    have h4 := hC.2.2.1
    refine ⟨X, fun g hg => .inl (hC.1 g hg), .inr ⟨h4, h3, ?_⟩, fun g hg h5 _ => ?_⟩
    · simp only [sub_zero] at h3 ⊢
      rw [hz]
      unfold partWay
      simp only
      have e1 : (plc r α c t l).1 + β * (0 - (plc r α c t l).1) = (1 - β) * (plc r α c t l).1 := by ring
      have e2 : |(1 - β) * (plc r α c t l).1| = (1 - β) * |(plc r α c t l).1| := by
        rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - β)]
      have e3 := abs_nonneg (plc r α c t l).1
      rw [e1, e2]
      refine ⟨by nlinarith, ?_, by rw [h3]; ring⟩
      have : (plc r α c t l).1 * ((1 - β) * (plc r α c t l).1) = (1 - β) * (plc r α c t l).1 ^ 2 := by ring
      rw [this]
      exact mul_nonneg (by linarith) (sq_nonneg _)
    · exfalso
      have := h5.2
      have := G.pos g hg
      have := abs_nonneg ((plc r α c t l).1 - 0)
      linarith
  by_cases hF : SeesFinal r α c t l
  · have hx := hp.resolve_right fun h => h hF
    obtain ⟨a, ha, Ξ, hI⟩ := hF
    have foll : ∀ {j}, Foll w.1.n (plc r α c t j).1 ↔ j ≠ l := foll_ne h D.odd (D.lead t)
    obtain ⟨ex, f, hf, -, σ, s0, s1, e1⟩ := off_ray hI (fun f hf => foll.1 hf) (D.lead t) hx
    obtain ⟨zt, β, b0, b1, hz, -, hc⟩ := SevenSeenOdd.lead_look h D.odd D.n7 (D.lead t) hT hH (not_wait D hN) (not_out hN) ha hI
    obtain rfl := (hc.resolve_right fun h => hx h.1).2
    have hfH := P.mem h1 h2.le (foll.1 hf)
    have e2 : On (sigA w.1.col (plc r α c s) 0 f) (sigD w.1.col (plc r α c s) 0 f) Ξ σ ((plc r α c t l).1 - 0)
        (plc r α c t l).2 := by
      rw [on_iff, ← h₀.same_signal h (mem_half.1 hfH).1]; exact e1
    have row : ∀ g ∈ halfOf (plc r α c s) 0, (plc r α c t g).2 = Ξ - below w.1.col g := fun g hg => by
      have := ex g ((same_half h₀ h).1 hg).1
      unfold gap at this
      rw [row_at] at this
      linarith
    refine ⟨Ξ, fun g hg => .inr (.inl (row g hg)), .inl ⟨f, hfH, σ, (1 - β) * σ, ⟨s0, s1⟩,
      ⟨mul_nonneg (by linarith) s0, by nlinarith⟩, e2, ?_⟩, fun g hg _ h6 => absurd (row g hg) h6⟩
    have i1 := e2.1
    have i2 := e2.2
    rw [sub_zero] at i1
    constructor
    · rw [hz]; unfold partWay; simp only; rw [i1]; ring
    · rw [hz]; unfold partWay; simp only; rw [i2]; ring
  · obtain ⟨a, Ξ, hI⟩ := ((P.view t h1 h2 hl).resolve_left hH).resolve_right hF
    obtain ⟨S, O⟩ := SevenSeenService.lead_look h (D.lead t) hT hI hF
    have V := view_of h₀ h (D.lead t) S O fun j hj => Function.update_of_ne hj _ _
    rw [Function.update_self] at V
    exact ⟨Ξ, .of_view G V⟩

/-- **A *Look* that moves a follower while the leader is off the middle column obeys a signal.** -/
theorem obeyed {t : ℕ} (h1 : s ≤ t) (h2 : t < T) {f : Fin w.1.n} (hf : f ≠ l) (hm : Moves r α c t f)
    (hp : (plc r α c t l).1 ≠ 0) :
    ∃ Y, Obeyed (halfOf (plc r α c s) 0) (sigA w.1.col (plc r α c s) 0) (sigD w.1.col (plc r α c s) 0) (below w.1.col)
      (fun g => (plc r α c t g).2) f Y ((plc r α c t l).1 - 0) (plc r α c t l).2 (tgt r α c (t + 1) f).2 := by
  have D := P.solo
  have h₀ := P.team le_rfl (h1.trans h2.le)
  have h := P.team h1 h2.le
  obtain ⟨hlf, hne⟩ := hm
  obtain ⟨-, -, hT⟩ := D.look hlf
  have hff := (foll_ne h D.odd (D.lead t)).2 hf
  have hfo : Own 0 (plc r α c t f).1 := own_mid _
  by_cases hH : ∃ H, HomeX (plc r α c t) H
  · exact absurd (home_stay (inner_of h hff) hT hH) hne
  rcases SevenSeenService.foll_look h (not_wait D (P.near t h1 h2.le).1) hH hff hT with
    h3 | h3 | ⟨b₁, l₁, hl₁, ho₁, Ξ, k, k1, k2, h4, h5, h6, h7, h8⟩
  · exact absurd h3 hne
  · exact absurd (h3 0 l (D.lead t)) hp
  · obtain rfl := (base_odd D.odd).1 hl₁.1
    obtain rfl := h.lead_one (D.lead t) hl₁
    obtain ⟨σ, a, d, hσ, ha, hd, hn, -, hs⟩ := sig_form (D.lead t).1 (h.onCol hff) hfo hff k1 k2
    have hs' := h4.trans (hs Ξ)
    refine ⟨Ξ, σ * a, d, k + 1 / 2, hd, ?_, by simp only [hs']; ring, by simp only [hs'], fun g hg hgf => ?_,
      fun g hg h9 h10 => ?_, h6, h7, h8⟩
    · have : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
      rw [mul_pow, this, one_mul, hn]
    · obtain ⟨a1, a2⟩ := (same_half h₀ h).1 hg
      exact h5 g a1 a2 hgf
    · obtain ⟨a1, a2⟩ := (same_half h₀ h).1 hg
      obtain ⟨-, e1, e2⟩ := h.way_decode (Ξ := Ξ) (D.lead t).1 a1 a2 hff hfo zero_le_one le_rfl k1 k2 (by
        rw [onWay_one, h₀.same_signal h (mem_half.1 hg).1, signal_at, h9, h10, hs Ξ])
      subst e1
      exact ⟨rfl, by unfold below; rw [e2]⟩

/-- Between two *Looks* the leader is on the segment from the place of its last *Look* to its target. -/
theorem segment {a t : ℕ} (hl : r.Looks a l) (hat : a < t) (hn : ∀ u, a < u → u < t → ¬ r.Looks u l) :
    ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c t l = partWay (plc r α c a l) (tgt r α c (a + 1) l) β ∧
      tgt r α c t l = tgt r α c (a + 1) l := by
  have D := P.solo
  induction t, (show a + 1 ≤ t from hat) using Nat.le_induction with
  | base =>
    refine ⟨0, le_rfl, zero_le_one, ?_, rfl⟩
    rw [(D.look hl).2.1]; unfold partWay; ext <;> simp
  | succ t ht ih =>
    obtain ⟨β, b0, b1, e1, e2⟩ := ih (by omega) fun u h1 h2 => hn u h1 (by omega)
    obtain ⟨β', b0', b1', x1, x2⟩ := (D.team.one t l).resolve_right (hn t (by omega) (by omega))
    refine ⟨β + β' * (1 - β), by nlinarith, by nlinarith, ?_, x2.trans e2⟩
    rw [x1, e1, e2]
    unfold partWay
    ext <;> simp only <;> ring

/-- **A signal is right if one other follower kept its height.**  `a` is the last *Look* of the leader before the time `t`, at
which the follower `f` moves on a signal; `k` is another follower with the same height at `a` and at `t`.  Nothing is asked of the
kind of the view at `a`, and last signals may have been obeyed before.  Then the leader is at the signal point of `f` for the
true colour of `f`, the new target is not below the row of `f`, and the leader has this point as its target unless it saw `f`
on its row. -/
theorem right_of_rest {a t : ℕ} (h1 : s ≤ a) (hat : a < t) (h2 : t < T) (hl : r.Looks a l)
    (hn : ∀ u, a < u → u < t → ¬ r.Looks u l) {f k : Fin w.1.n} (hf : f ≠ l) (hm : Moves r α c t f)
    (hp : (plc r α c t l).1 ≠ 0) (hk : k ≠ l) (hkf : k ≠ f) (hr : (plc r α c t k).2 = (plc r α c a k).2) :
    ∃ Ξ, plc r α c t l = signalFor w.1.col (plc r α c t) 0 Ξ f ∧
      (rowOf w.1.col Ξ f ≤ (tgt r α c (t + 1) f).2 ∧ (tgt r α c (t + 1) f).2 ≤ (plc r α c t f).2) ∧
      ((plc r α c t k).2 = Ξ ∨ (plc r α c t k).2 = rowOf w.1.col Ξ k) ∧
      (Held r α c l f Ξ t ∨ (plc r α c a f).2 = rowOf w.1.col Ξ f) := by
  have D := P.solo
  have Ge := P.geo (by omega)
  have hfH := P.mem (h1.trans hat.le) h2.le hf
  have hkH := P.mem (h1.trans hat.le) h2.le hk
  obtain ⟨β, b0, b1, e1, e2⟩ := P.segment hl hat hn
  have hv : (plc r α c a l).1 ≠ 0 ∨ ¬ SeesFinal r α c a l := by
    by_contra hx
    push Not at hx
    obtain ⟨hx, hF⟩ := hx
    have hN := (P.near a h1 (by omega)).1
    have := lead_nearer (P.team h1 (by omega)) D.odd D.n7 (D.lead a) (D.look hl).2.2 (not_wait D hN) (not_out hN) (.inr hF)
    rw [hx, abs_zero, zero_sub, max_eq_left (neg_nonpos.2 (div_nonneg D.step_pos.le (Nat.cast_nonneg _)))] at this
    refine hp ?_
    rw [e1]; unfold partWay; simp only
    rw [hx, abs_nonpos_iff.1 this]; ring
  obtain ⟨X, S⟩ := P.see h1 (by omega) hl hv
  obtain ⟨Y, O⟩ := P.obeyed (h1.trans hat.le) h2 hf hm hp
  have p1 : (plc r α c t l).1 - 0 = ((plc r α c a l).1 - 0) + β * (((tgt r α c (a + 1) l).1 - 0) - ((plc r α c a l).1 - 0)) := by
    rw [e1]; unfold partWay; simp only; ring
  have p2 : (plc r α c t l).2 = (plc r α c a l).2 + β * ((tgt r α c (a + 1) l).2 - (plc r α c a l).2) := by
    rw [e1]; unfold partWay; rfl
  have O' := O
  rw [p1, p2] at O'
  obtain rfl := S.kept Ge b0 b1 O' hkH hkf hr
  obtain ⟨g1, g2, g3, g4⟩ := S.right Ge b0 b1 O'
  rw [← p1, ← p2] at g1
  have at1 := (P.on_at (h1.trans hat.le) h2.le hf).1 g1
  obtain ⟨-, -, -, -, -, -, -, ho, -⟩ := O
  refine ⟨Y, at1, ⟨g2, g3⟩, ho k hkH hkf, g4.imp_left fun g => ⟨at1, ?_⟩⟩
  rw [e2]
  exact (P.on_at (h1.trans hat.le) h2.le hf).1 g

/-- **A signal is held as long as a follower `k` keeps its height**: from the time `t` on the leader stays at the signal
point of `f`, place and target, until one of its *Looks* finds `f` on its row. -/
theorem held_of_rest {t t' : ℕ} (h1 : s ≤ t) (htt : t ≤ t') (h2 : t' ≤ T) {f k : Fin w.1.n} {Ξ : ℝ} (hf : f ≠ l)
    (hH : Held r α c l f Ξ t) (hk : k ≠ l)
    (hfit : (plc r α c t k).2 = Ξ ∨ (plc r α c t k).2 = rowOf w.1.col Ξ k)
    (hr : ∀ u, t ≤ u → u ≤ t' → (plc r α c u k).2 = (plc r α c t k).2) :
    Held r α c l f Ξ t' ∨ ∃ u, t ≤ u ∧ u < t' ∧ r.Looks u l ∧ (plc r α c u f).2 = rowOf w.1.col Ξ f := by
  have D := P.solo
  induction t', htt using Nat.le_induction with
  | base => exact .inl hH
  | succ u hu ih =>
    rcases ih (by omega) fun v a1 a2 => hr v a1 (by omega) with ⟨i1, i2⟩ | ⟨v, a1, a2, a3⟩
    swap
    · exact .inr ⟨v, a1, by omega, a3⟩
    have Ge := P.geo (by omega)
    have su : s ≤ u := h1.trans hu
    have on := fun z => (P.on_at (Ξ := Ξ) (z := z) su (by omega) hf)
    have on' := fun z => (P.on_at (Ξ := Ξ) (z := z) (su.trans u.le_succ) h2 hf)
    rcases D.team.one u l with ⟨β, -, -, x1, x2⟩ | hq
    · left
      have e1 : plc r α c (u + 1) l = plc r α c u l := by
        rw [x1, i1, i2]; unfold partWay; ext <;> simp
      exact ⟨by rw [e1]; exact (on' _).1 ((on _).2 i1), by rw [x2]; exact (on' _).1 ((on _).2 i2)⟩
    · by_cases hx : (plc r α c u f).2 = rowOf w.1.col Ξ f
      · exact .inr ⟨u, hu, by omega, hq, hx⟩
      left
      have hfH := P.mem su (by omega) hf
      have hkH := P.mem su (by omega) hk
      have hp0 : (plc r α c u l).1 ≠ 0 := fun h0 => by
        have := ((on _).2 i1).1
        rw [h0, sub_zero, one_mul] at this
        exact sigA_ne (P.team le_rfl (by omega)) D.odd (mem_half.1 hfH).1 this.symm
      obtain ⟨X, S⟩ := P.see su (by omega) hq (.inl hp0)
      have hfit' : (plc r α c u k).2 = Ξ ∨ (plc r α c u k).2 = Ξ - below w.1.col k := by
        rw [hr u hu (by omega)]; exact hfit
      have := S.hold Ge hfH ((on _).2 i1) hkH hfit' hx
      refine ⟨?_, (on' _).1 this⟩
      rw [(D.look hq).2.1]
      exact i1

end Part

/-- **The band**, when the leader stays on the middle column and sees only final phases: if at the time `s` the followers read
`Ξ₀` and no target is more than `1/4` away from its place, all levels stay between `Ξ₀ - 1/2` and `Ξ₀ + 1/4`. -/
theorem band (M : SevenSeenOdd.Mid r α c e l s T) {Ξ₀ : ℝ} (hsT : s ≤ T) (hR₀ : Reads w.1.col (plc r α c s) l l Ξ₀)
    (near : ∀ j, j ≠ l → |G r α c s j - L r α c s j| ≤ 1 / 4) : ∀ t, s ≤ t → t ≤ T → ∀ j, j ≠ l →
      ((Ξ₀ - 1 / 2 ≤ L r α c t j ∧ L r α c t j ≤ Ξ₀ + 1 / 4) ∧ (Ξ₀ - 1 / 2 ≤ G r α c t j ∧ G r α c t j ≤ Ξ₀ + 1 / 4)) ∧
      (¬ SevenSeenOdd.Front w.1.col (plc r α c s) l j → L r α c s j = Ξ₀ →
        Ξ₀ - 1 / 4 ≤ L r α c t j ∧ Ξ₀ - 1 / 4 ≤ G r α c t j) := by
  have D := M.solo
  refine SevenSeen.Team.keeps (s := s) (fun t h1 h2 hP j hj => ?_) le_rfl fun j hj => ?_
  · obtain ⟨⟨a1, a2⟩, a3⟩ := hP j hj
    by_cases hl : r.Looks t j
    swap
    · rcases go D t j with ⟨β, b0, b1, x1, x2⟩ | ⟨hl', -⟩
      · rw [x1, x2]
        exact ⟨⟨mix_mem b0 b1 a1 a2, a2⟩, fun h h' => ⟨(mix_mem b0 b1 ⟨(a3 h h').1, a1.2⟩ ⟨(a3 h h').2, a2.2⟩).1, (a3 h h').2⟩⟩
      · exact absurd hl' hl
    have x2 : L r α c (t + 1) j = L r α c t j := by unfold L; rw [(D.look hl).2.1]
    rw [x2]
    rcases M.read h1 h2 hj hl with ⟨hz, -⟩ | ⟨Ξ, M', hR, -, -, hTr⟩
    · rw [hz]; exact ⟨⟨a1, a1⟩, fun h h' => ⟨(a3 h h').1, (a3 h h').1⟩⟩
    obtain ⟨j₁, q1, q2, q3, q4⟩ := M.spare_at le_rfl hsT (hR₀.skip j)
    obtain ⟨j₂, q5, q6, q7, q8⟩ := M.spare_at h1 h2.le hR
    have g1 := ((hP j₁ q1).2 q3 q4).1
    have g2 : L r α c t j₁ ≤ Ξ := (hR.1 j₁ q1 q2).2
    have g3 := (hP j₂ q5).1.1.2
    have hTr := hTr ⟨by linarith [a1.1], by linarith [a1.2]⟩
    refine ⟨⟨a1, ?_⟩, fun h h' => ⟨(a3 h h').1, ((a3 h h').1).trans (M.true_up (fun hf => h
      (M.front h1 h2.le le_rfl hsT hj hf)) hTr).1⟩⟩
    obtain ⟨-, hb, ⟨h, -⟩ | ⟨d, β, b0, b1, h, -, hd⟩⟩ := hTr
    · rw [h]; exact a1
    · rw [h]
      have : d = -(1 / 4) ∨ d = 0 := hd.imp And.left And.left
      refine mix_mem b0 b1 a1 ?_
      rcases this with rfl | rfl <;> constructor <;> linarith
  · have hb : Ξ₀ - 1 / 4 ≤ L r α c s j ∧ L r α c s j ≤ Ξ₀ := hR₀.1 j hj hj
    have hn := abs_le.1 (near j hj)
    exact ⟨⟨⟨by linarith [hb.1], by linarith [hb.2]⟩, by linarith [hb.1, hn.1], by linarith [hb.2, hn.2]⟩,
      fun _ h => ⟨hb.1, by rw [h] at hn; linarith [hn.1]⟩⟩

/-- **The leader sees at time `t` a quiet final phase**: a final phase, seen from the middle column, while no follower has a target
more than `1/4` away from its place. -/
def Quiet (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  r.Looks t l ∧ SeesFinal r α c t l ∧ (plc r α c t l).1 = 0 ∧ ∀ j, j ≠ l → |(tgt r α c t j).2 - (plc r α c t j).2| ≤ 1 / 4

namespace Part

variable (P : Part r α c e l s T)

include P

/-- From a quiet final phase on the leader stays on the middle column and sees only final phases. -/
theorem mid_of_quiet (hsT : s ≤ T) (hQ : Quiet r α c l s) : ∀ u, s ≤ u → u ≤ T → SevenSeenOdd.Mid r α c e l s u := by
  have D := P.solo
  obtain ⟨hl, ⟨a, ha, Ξ₀, hI⟩, h0, hq⟩ := hQ
  have hR₀ := (final_reads (P.team le_rfl hsT) D.odd (D.lead s) hI).1
  have hnear : ∀ j, j ≠ l → |G r α c s j - L r α c s j| ≤ 1 / 4 := fun j hj => by
    have : G r α c s j - L r α c s j = (tgt r α c s j).2 - (plc r α c s j).2 := by unfold G L lev; ring
    rw [this]; exact hq j hj
  intro u hu
  induction u, hu using Nat.le_induction with
  | base =>
    intro _
    refine ⟨D, fun t h1 h2 => ?_, fun t h1 h2 => by omega⟩
    obtain rfl := le_antisymm h2 h1
    exact ⟨h0, by rw [(D.look hl).1]; exact h0⟩
  | succ u hu ih =>
    intro huT
    have M := ih (by omega)
    obtain ⟨m1, m2⟩ := M.home u hu le_rfl
    have hF : r.Looks u l → SeesFinal r α c u l := fun hlu => by
      rcases P.view u hu huT hlu with ⟨H, hH⟩ | ⟨a', Ξ', hS⟩ | h
      · obtain ⟨-, -, b, k, hk, hne⟩ := hH
        obtain rfl := (base_odd D.odd).1 hk.1
        obtain rfl := (P.team hu (by omega)).lead_one hk (D.lead u)
        exact absurd m1 hne
      · refine final_of_band (P.team hu (by omega)) D.odd (D.lead u) m1 hS fun j k hj hk => ?_
        have b1 := (band M hu hR₀ hnear u hu le_rfl j hj).1.1.2
        have b2 := (band M hu hR₀ hnear u hu le_rfl k hk).1.1.1
        have b3 : L r α c u j ≤ L r α c u k + 3 / 4 := by linarith
        exact b3
      · exact h
    refine ⟨D, fun t h1 h2 => ?_, fun t h1 h2 hlt => ?_⟩
    · rcases h2.eq_or_lt with rfl | h2
      swap
      · exact M.home t h1 (by omega)
      rcases D.team.one u l with ⟨β, -, -, x1, x2⟩ | hlu
      · rw [x2]
        refine ⟨?_, m2⟩
        rw [x1]; unfold partWay; simp only; rw [m1, m2]; ring
      · have hN := (P.near u hu (by omega)).1
        have := lead_nearer (P.team hu (by omega)) D.odd D.n7 (D.lead u) (D.look hlu).2.2 (not_wait D hN) (not_out hN)
          (.inr (hF hlu))
        rw [m1, abs_zero, zero_sub, max_eq_left (neg_nonpos.2 (div_nonneg D.step_pos.le (Nat.cast_nonneg _)))] at this
        exact ⟨by rw [(D.look hlu).2.1]; exact m1, abs_nonpos_iff.1 this⟩
    · rcases (Nat.lt_succ_iff.1 h2).eq_or_lt with rfl | h2
      · exact hF hlt
      · exact M.view t h1 h2 hlt

/-- **After a quiet final phase the leader sees only final phases.** -/
theorem final_of_quiet {t₀ t : ℕ} (h0 : s ≤ t₀) (hQ : Quiet r α c l t₀) (h1 : t₀ ≤ t) (h2 : t < T) (hl : r.Looks t l) :
    SeesFinal r α c t l :=
  ((P.mono h0 le_rfl).mid_of_quiet (by omega) hQ (t + 1) (by omega) h2).view t h1 t.lt_succ_self hl

/-- **After a quiet final phase services come first**, since none comes any more. -/
theorem serviceFirst_of_quiet {t₀ : ℕ} (h0 : s ≤ t₀) (hQ : Quiet r α c l t₀) : ServiceFirst r α c t₀ T := by
  intro t t' h1 h2 h3 _ β p hp hl
  obtain rfl := (base_odd P.solo.odd).1 hp.1
  obtain rfl := (P.team (t := t') (by omega) h3.le).lead_one (P.solo.lead t') hp
  exact .inl (P.final_of_quiet h0 hQ (h1.trans h2) h3 hl)

/-- **What a later service needs**: if the leader sees a final phase from the middle column and at a later *Look* no final phase, then
at the final phase some follower had a target more than `1/4` away from its place. -/
theorem far_of_service {t₀ t : ℕ} (h0 : s ≤ t₀) (hl₀ : r.Looks t₀ l) (hF : SeesFinal r α c t₀ l) (hx : (plc r α c t₀ l).1 = 0)
    (h1 : t₀ ≤ t) (h2 : t < T) (hl : r.Looks t l) (hno : ¬ SeesFinal r α c t l) :
    ∃ j, j ≠ l ∧ 1 / 4 < |(tgt r α c t₀ j).2 - (plc r α c t₀ j).2| := by
  by_contra hcon
  push Not at hcon
  exact hno (P.final_of_quiet h0 ⟨hl₀, hF, hx, hcon⟩ h1 h2 hl)

/-- **A quiet final phase ends the start**, within `21 · size` epochs. -/
theorem over_of_quiet (hr : EAdmitted (axesAt δ) w.1 r) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {t₀ : ℕ}
    (h0 : s ≤ t₀) (hQ : Quiet r α c l t₀) (hE : r.EpochsBetween (21 * SevenStartEnds.size δ w.1) t₀ T) :
    ∃ u ≤ T, Over r α c u :=
  over_of_raw hr hF ⟨P.solo, fun t h1 h2 => P.near t (h0.trans h1) h2,
    fun _ h1 h2 hl => .inr (P.final_of_quiet h0 hQ h1 h2 hl)⟩ hE

end Part

/-! ## The eventual form of `ServiceFirst` -/

/-- **Services come first after a fixed number of epochs**, odd `n ≥ 7`: STATED, OPEN.  The number `C` is chosen before the spacing, the
team, the run and the stretch; `ServiceFirst` is asked only for the part of the stretch from the time `m` on, `C` epochs after its
start `s`. -/
def LateServiceFirst : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 7 ≤ w.1.n → Odd w.1.n →
  (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s m T, r.EpochsBetween C s m → m ≤ T →
  ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
    ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) → ServiceFirst r α c m T

/-- **The conclusion of `SevenSeen.InsideEnds` for odd `n ≥ 7` follows from `LateServiceFirst`.** -/
theorem over_of_late (hL : LateServiceFirst) : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 7 ≤ w.1.n → Odd w.1.n →
    (∃ i j, w.1.col i ≠ w.1.col j) → ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ s T, r.EpochsBetween (C * SevenStartEnds.size δ w.1) s T →
    ((∀ l, SevenStartEnds.Seen r α c s T l) ∧
      ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → SevenSeen.Inside r α c b l t) → ∃ u ≤ T, Over r α c u := by
  obtain ⟨C, hL⟩ := hL
  obtain ⟨C', hO⟩ := over_of_serviceFirst
  refine ⟨C + C', fun δ hδ w hn ho h2 r hr α c hF s T hE hyp => ?_⟩
  have hp := SevenSeen.size_pos hδ w
  obtain ⟨m, E₁, E₂⟩ := epochs_add C (b := C' * SevenStartEnds.size δ w.1) (epochs_fewer hE (by
    rw [Nat.add_mul]; exact Nat.add_le_add_right (Nat.le_mul_of_pos_right C hp) _))
  have sm := epochs_le E₁
  exact hO δ hδ w hn ho h2 r hr α c hF m T E₂ ⟨fun l t h1 => hyp.1 l t (sm.trans h1), fun t h1 => hyp.2 t (sm.trans h1)⟩
    (hL δ hδ w hn ho h2 r hr α c hF s m T E₁ (epochs_le E₂) hyp)

end runs

end SevenOddLate

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

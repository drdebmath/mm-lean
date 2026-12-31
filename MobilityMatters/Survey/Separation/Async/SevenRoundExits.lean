module

public import MobilityMatters.Survey.Separation.Async.SevenSecondRound

@[expose] public section

/-!
# Seventh revision for `separation/async`: the bound across calls of a low follower, and why the loss does not repeat (even `n`)

Hub task 7240, which continues task 7229 (`Async/SevenSecondRound.lean`).  Source: [Flocchini2025Separation], "Asynchronous
Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189 (signals and last signals: p. 188).
**The program is our own seventh revision** (`Async/RevisedSeven.lean`, task 7113), never the printed one: nothing here says that
the paper is right or wrong.  No survey row is booked.

**`SevenDrift.LowWide` is NOT decided here, neither proved nor refuted.**  Item (1) of the task, a call of `f`, is proved with a stated
loss.  Of item (2), an `Exit`, only one case is removed.  Item (3), the targets older than `s`, is open.

`κ` is the number of colours; heights are in grid units; `row Ξ k = Ξ - k - 1/2`.  `f` is *low* for `l` (`SevenLowWide.Low`): its target
is not above its place, and place and target of `l` are more than `3/4` above its place.  *The premises of a run* are: the start is a frame,
`n ≥ 5`, two colours, `b ≠ 0` (so `n` is even), no clean state and no complete break before the time in question, and at time `s`: `l` leads `b`
and is not outside its base (`offs ≤ 0`), and `f` is a follower of **the half of `l`** and low for `l`.

| source | Lean | status |
|---|---|---|
| the followers' half of `Span`, with free constants | `SevenDrift.LowWide C₁ C₂` | STATED ONLY (there), OPEN for large constants; not used here |
| p. 188, one *Look* of a leader over a low follower of its half: it keeps its height and goes no further inside; or it is on its base column in a last phase; or **every** low follower of its half is exactly on its row under one `Ξ`, and the new way stays in the disc of radius `1/3` about `(b, Ξ)` | `SevenRoundExits.leader_look` | PROVED; premises: the cells (`FCol`), `n ≥ 5`, `b ≠ 0`, `offs ≤ 0` |
| p. 188, one *Look* of a follower: which signal a new target comes from | `SevenRoundExits.follower_signal` | PROVED; premises: the cells, no complete break |
| a leader whose way is held over `B` shows signals only under levels `Ξ ≥ B` | `SevenRoundExits.Held.sig` | PROVED |
| the pair `f`, `l` stays low, and `l` not outside, until a last phase touches the pair (`LastPhase`): of `SevenLevels.Exit`, the signal of the other leader cannot occur for a follower of the own half | `SevenRoundExits.low_own` | PROVED; premises: `Framed` at time 0, `n ≥ 5`, two colours, no complete break, and `l` never outside in a low state (in the theorems below this follows from the new target at `u`) |
| **item (1)**: with `l` at or above `B` and the target of `f` not below its row under `B`, every new target of every follower, `f` included, is at most `1/2 + N (κ - 1)` below the last row under `B`; `N` counts the calls of `f` for a rank larger than its own (`TooLow`); or a last phase has touched the pair | `SevenRoundExits.calls_floor` | PROVED, the premises of a run |
| all other calls of `f` cost nothing | `SevenRoundExits.low_floor` | PROVED, the premises of a run; ways out: `LastPhase`, `TooLow` |
| a follower of the last rank `κ` is never called too low | `SevenRoundExits.last_floor` | PROVED, the premises of a run, and `f` has rank `κ`; way out: `LastPhase` |
| **the loss does not repeat**: if two followers `f ≠ g` of the half are low, `l` is at or above `B + κ - 1`, and the targets of `f`, `g` are not below their rows under `B`, then every new target is at most `1/2` below the last row under `B`, with **any number** of calls and of wrong ranks | `SevenRoundExits.two_low_floor`; for the targets at a later time `two_low_targets` | PROVED, the premises of a run for both `f` and `g`; way out: `LastPhase` of one of the two pairs |
| `SevenSecondRound.no_deep` without its way out "`f` has been called" and without its premise that `f` takes no new target | `SevenRoundExits.no_deep_calls` | PROVED, the premises of a run, `f` at rest on its row under `Ξ₀` at time `s`; the loss is `rk f + 1/4` in place of `1/2`; ways out: `LastPhase`, `TooLow` |
| item (2): what follows a last phase | | NOT PROVED |
| item (3): the targets older than `s` are used up after a stated number of epochs | | NOT PROVED |
| `PhiDrops`, `FewReturns`, `Span`, `FirstTargets`, `LowLooks`, `RowOver`, `SevenRowEven.InsideEnds`, `SevenRowEven.CrossEnds` (all false), `StartEnds`, `StartLength` | | not used here |

No open statement is a hypothesis.  Nothing is assumed about old targets: the theorems speak about targets taken since `s`.

## Why it holds for even `n`

For even `n` a leader inside its base that goes "out" goes towards its base column.  So it does not leave the disc of the level under which
it last moved in a sound view (`SevenLowWide.Kept`), and a signal point in this disc under a level `Ξ' ≤ Ξ` gives `Ξ' = Ξ` and the true
rank (`InDisc.right`).  For odd `n` "out" leads away from the base column and out of the disc; that is the drift of task 7191.

* A call of `f` is a signal of its own leader under some `Ξ`.  While the way of `l` is held over `B`, `Ξ ≥ B`.
* `f` can lose only by a signal for a rank larger than its own, at most `κ - 1` each time.
* A second low follower `g` of the same half stops this.  When `l` moves in a sound view under `Ξ`, both `f` and `g` are exactly on their
  rows under `Ξ`.  A later signal for a wrong rank needs a level above `Ξ`, and for that `g` would have to be raised.

## Search: evidence, not a proof

The program of task 7229 with other numbers: every coordinate is a residue modulo a 61-bit prime (a ring map of the cyclotomic field) with a
double beside it.  Two numbers count as equal only if residue and double agree; signs come from the double, and a state is dropped after a
comparison of unequal numbers closer than `10⁻⁹`.  About 9 CPU-minutes with the first trials; the main batch has 74 runs.

* Tested before the proof: until a last phase every new signal has a level at least `B`, a last signal at least `B - 1/4`.
  `n = 6` with 2 colours (all 14 colourings of the followers) and with 3 colours (10 samples), `n = 8` with 2 colours (8 samples):
  `5.5·10⁶` tests, no violation; about 54 000 of them while `f` was being called, about 57 000 signals for a wrong rank.
* The highest final place of a follower was at most `κ + 3/4` below the planted depth.  No second round was seen.
* **Control, task 7160**: the transient homecoming is found for all 14 colourings, and these 14 runs ended by themselves.
* **Control, odd `n = 5`**: the same program violates the bound and finds the drift of task 7191.
* Limits: 54 of the 74 runs were cut by time; robots stop only at special heights; states with a leader out over a low follower were
  dropped too.

## What is left (a flat list)

1. What follows a last phase that touches the pair (item (2)): the new level of `l` or of `f`, and the loss.
2. The targets that are older than `s` (item (3)).
3. The time before two followers of one half are low for their leader: there `calls_floor` pays `κ - 1` for each wrong rank, and a bound
   for the number `N` of these calls is not proved.
4. `LowWide` for even `n`.
5. The margin `√3/6 - 1/4` of item (3) of `SevenDrift`: not examined.
6. A low follower `f` of the **other** half: `SevenSecondRound.no_deep` allows it, the theorems about runs here do not, so `no_deep_calls`
   does not replace `no_deep` there.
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

namespace SevenRoundExits

open SevenSpan (Look plc tgt)
open SevenLowWide (Low Kept InDisc Fair offs_sign)
open SevenLevels (Rows Signalled)
open SevenSecondRound (New Signal Last)

/-! ## One *Look* -/

section look

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i f l : Fin n} {z p : ℝ × ℝ} {b B Ξ β : ℝ}

/-- **The way of a leader is held over `B`**: its place and its target are not below `B`, or the whole way is in the disc of
some level `Ξ ≥ B` (`SevenLowWide.Kept`). -/
def Held (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (b B : ℝ) (p z : ℝ × ℝ) : Prop :=
  (B ≤ p.2 ∧ B ≤ z.2) ∨ ∃ Ξ, B ≤ Ξ ∧ Kept e col b Ξ p z

theorem Held.mono {B' : ℝ} (h : Held e col b B p z) (hB : B' ≤ B) : Held e col b B' p z :=
  h.imp (fun h => ⟨hB.trans h.1, hB.trans h.2⟩) fun ⟨Ξ, h1, h2⟩ => ⟨Ξ, hB.trans h1, h2⟩

theorem Held.move (h : Held e col b B p z) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Held e col b B (partWay p z β) z :=
  h.imp (fun h => ⟨Settle.le_mix b0 b1 h.1 h.2, h.2⟩) fun ⟨Ξ, h1, h2⟩ => ⟨Ξ, h1, h2.move b0 b1⟩

/-- A new target at the same height that is not further inside keeps the way held. -/
theorem Held.out {z' : ℝ × ℝ} (hb : Base n b) (h0 : b ≠ 0) (h : Held e col b B p z) (e1 : z'.2 = p.2)
    (e2 : offs b p.1 ≤ offs b z'.1) : Held e col b B p z' :=
  h.imp (fun h => ⟨h.1, e1 ▸ h.1⟩) fun ⟨Ξ, h1, h2⟩ => ⟨Ξ, h1, Kept.out hb h0 h2.start e1 e2⟩

/-- **A leader whose way is held over `B` shows signals only under levels `Ξ ≥ B`.** -/
theorem Held.sig {k : ℕ} (hb : Base n b) (h0 : b ≠ 0) (h : Held e col b B p z) (hf : Foll n ((e i : ℕ) - half n))
    (ho : Own b ((e i : ℕ) - half n)) (k1 : 1 ≤ k) (k2 : k ≤ (palette col).card)
    (hp : p = sig n (palette col).card b Ξ ((e i : ℕ) - half n) k) : B ≤ Ξ := by
  rcases h with ⟨h, -⟩ | ⟨Ξ₀, h1, h2⟩
  · have := (SevenLowWide.sig_circle (Ξ := Ξ) hb ⟨e i, (e i).isLt, rfl⟩ ho hf k1 k2).2.2
    rw [← hp] at this; linarith
  · rcases le_total Ξ Ξ₀ with h | h
    · rw [(h2.start.right hb h0 hf ho k1 k2 hp h).1]; exact h1
    · exact h1.trans h

/-- The abscissa of a follower is that of its column. -/
theorem col_of (hc : ∀ j, FCol n (e j) (x j).1) {j : Fin n} (hj : Inner n (x j).1) : (x j).1 = (e j : ℕ) - half n :=
  ((hc j).resolve_left fun h => hj _ h.1 h.2).2

/-- **One *Look* of a leader over a low follower of its own half**, `b ≠ 0`, not outside.  It keeps its height and does not go
further inside; or it is on its base column in a last phase; or there is one level `Ξ` such that **every** low follower of its half is exactly on its
row under `Ξ` and the new way is kept in the disc of `Ξ`. -/
theorem leader_look (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x b l) (h0 : b ≠ 0) (hin : offs b (x l).1 ≤ 0)
    (hf : Inner n (x f).1) (ho : Own b (x f).1) (hlow : (x f).2 + 3 / 4 < (x l).2) (hL : Look col x l z) :
    (z.2 = (x l).2 ∧ offs b (x l).1 ≤ offs b z.1) ∨ ((x l).1 = b ∧ Rows col x) ∨
      ∃ Ξ, (∀ g, Inner n (x g).1 → Own b (x g).1 → (x g).2 + 3 / 4 < (x l).2 → (x g).2 = row Ξ (rk (palette col) (col g))) ∧
        Kept e col b Ξ (x l) z := by
  obtain ⟨Q, σ, β, t, hQ, hs, b0, b1, rfl⟩ := hL
  have hne : ∀ {g}, Inner n (x g).1 → g ≠ l := fun hg h => SevenSpan.not_lead hg (h ▸ hl)
  have hm : ∀ {g}, Inner n (x g).1 → (lower (x l).2 x g, col g) ∈ Q := fun hg => hQ.mem (hne hg)
  have low2 : ∀ {g}, (x g).2 + 3 / 4 < (x l).2 → (lower (x l).2 x g).2 < -(3 / 4) := fun {g} h => by
    show (x g).2 - (x l).2 < _; linarith
  have stay : t = ((x l).1, 0) → ((partWay (x l) (t.1, t.2 + (x l).2) β).2 = (x l).2 ∧
      offs b (x l).1 ≤ offs b (partWay (x l) (t.1, t.2 + (x l).2) β).1) := fun h => by
    rw [h, SevenSpan.way_self]; exact ⟨rfl, le_rfl⟩
  rcases hs with ⟨-, H, hH, -⟩ | ⟨-, ⟨-, g, -, ht⟩ | ⟨-, ht⟩⟩
  · exfalso
    have h1 := hH.2.1 _ (mem_pts.2 (.inl rfl)) b hl.1 hl.2
    have h2 : (lower (x l).2 x f).2 = H := hH.1 _ (mem_pts.2 (.inr ⟨_, hm hf, rfl⟩)) hf
    have h1' : (0 : ℝ) = H + offs b (x l).1 / 4 := h1.2
    have h3 : 0 ≤ offs b (x l).1 := h1.1.1
    have := low2 hlow
    linarith
  · rcases ht with ⟨hu, -⟩ | ⟨-, ht⟩
    · exact absurd hl (SevenSpan.not_lead hu)
    · exact .inl (stay ht)
  rcases ht with ⟨hu, -⟩ | ⟨-, b', hb', hw', ht⟩
  · exact absurd hl (SevenSpan.not_lead hu)
  obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
  rcases ht with ⟨⟨c, hcK, hS⟩, ht⟩ | ⟨-, w, ⟨-, hw⟩, hB⟩
  swap
  · -- a view that is not sound: the leader goes out
    have hwφ : w ≤ (lower (x l).2 x f).2 := hw _ (inner_tidy (hm hf) hf) hf.foll
    have := low2 hlow
    have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
    rcases hB with ⟨h, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨h, -⟩⟩⟩
    · exfalso; linarith
    · exfalso; linarith
    · left
      have o : offs b' t.1 = 1 / 2 := by
        rw [ht, offs_sign h0]; unfold outward; rw [ite_eq_right h0]; simp only
        rcases sign_cases h0 with h | h <;> rw [h] <;> ring
      refine ⟨by rw [ht]; unfold partWay; simp only; ring, ?_⟩
      rw [SevenLevels.offs_part h0]
      show _ ≤ _ + β * (offs b' t.1 - _)
      rw [o]
      nlinarith [mul_nonneg b0 (by linarith : 0 ≤ 1 / 2 - offs b' (x l).1)]
    · exact absurd ⟨by linarith, by linarith⟩ h
  -- a sound view
  have near : ∀ q ∈ Q, ∀ b₁, Base n b₁ → Wide q.1.1 b₁ → Near q.1.1 b₁ := fun q hq b₁ h1 h2 =>
    (hS.1 b₁ h1 q (Finset.mem_insert_of_mem hq) h2).1
  have hT : tidy n Q = Q := tidy_eq near
  have rob : ∀ q ∈ Q, ∃ j, j ≠ l ∧ q = (lower (x l).2 x j, col j) := fun q hq => (hQ q).1 hq
  have hinn : ∀ j, j ≠ l → Foll n (x j).1 → Inner n (x j).1 := fun j hjl hj b₁ h1 h2 => hj _ h1 (near _ (hQ.mem hjl) _ h1 h2)
  have hOn : ∀ q ∈ Q, Foll n q.1.1 → OnCol n q.1.1 := fun q hq hqf => by
    obtain ⟨j, hj, rfl⟩ := rob q hq
    exact ⟨e j, (e j).isLt, col_of hc (hinn j hj hqf)⟩
  have hK : ∀ q ∈ Q, q.2 ∈ palette col := fun q hq => by obtain ⟨j, -, rfl⟩ := rob q hq; exact mem_palette col j
  have hinj : ∀ q ∈ Q, ∀ q' ∈ Q, Foll n q.1.1 → q.1.1 = q'.1.1 → q.1 = q'.1 := fun q hq q' hq' hqf h => by
    obtain ⟨j, hj, rfl⟩ := rob q hq
    obtain ⟨j', hj', rfl⟩ := rob q' hq'
    have h : (x j).1 = (x j').1 := h
    have a := col_of hc (hinn j hj hqf)
    have a' := col_of hc (hinn j' hj' (h ▸ hqf))
    have : ((e j : ℕ) : ℝ) = (e j' : ℕ) := by linarith
    have : j = j' := e.injective (Fin.ext (by exact_mod_cast this))
    subst this; rfl
  have r1 : ∀ q ∈ Q, (1 : ℝ) ≤ rk (palette col) q.2 := fun q hq => by exact_mod_cast rk_pos (hK q hq)
  have hself : (((x l).1, (0 : ℝ)), c) ∈ insert (((x l).1, (0 : ℝ)), c) Q := Finset.mem_insert_self _ _
  have qQ : ∀ q ∈ insert (((x l).1, (0 : ℝ)), c) Q, Foll n q.1.1 → q ∈ Q := fun q hq hqf =>
    (Finset.mem_insert.1 hq).resolve_left fun h => by
      subst h; exact hqf b' hb' (hS.1 b' hb' _ hself hw').1
  have rows : ∀ Ξ, (∀ q ∈ Q, Foll n q.1.1 → |off (palette col) Ξ q| ≤ 1 / 4) → Rows col x := fun Ξ h => by
    refine ⟨Ξ + (x l).2, fun g hg => ?_⟩
    have := h _ (hm hg) hg.foll
    unfold off row at this
    unfold row
    have e1 : (x g).2 - (Ξ + (x l).2 - ((rk (palette col) (col g) : ℝ) + 1 / 2)) =
        (lower (x l).2 x g).2 - (Ξ - ((rk (palette col) (col g) : ℝ) + 1 / 2)) := by
      show _ = (x g).2 - (x l).2 - _; ring
    rw [e1]; exact this
  -- the level `Ξ'` of the places, or a last phase
  have lev : ((x l).1 = b' ∧ Rows col x) ∨ ∃ Ξ', Reach n (palette col) (insert (((x l).1, (0 : ℝ)), c) Q) b' Ξ' ((x l).1, 0) ∧
      ∀ q ∈ Q, Foll n q.1.1 → Good (palette col) Ξ' q ∨ Descends n (palette col) (insert (((x l).1, (0 : ℝ)), c) Q) Ξ' q := by
    obtain ⟨-, Ξ', hI | ⟨hoff, hlead⟩⟩ := id hS
    · exact .inr ⟨Ξ', hI.2.2 b' hb' _ hself hw', fun q hq hqf => hI.2.1 q (Finset.mem_insert_of_mem hq) hqf⟩
    by_cases hx : (x l).1 = b'
    · exact .inl ⟨hx, rows Ξ' fun q hq hqf => (hoff q (Finset.mem_insert_of_mem hq) hqf).1⟩
    rcases hlead b' hb' _ hself hw' with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨hall, h | ⟨-, h, -⟩⟩
    · exact absurd h hx
    · exact absurd (congrArg Prod.fst h) hx
    · exact absurd h hx
    · exact .inr ⟨Ξ', h, fun q hq hqf => .inl (.inr (hall q (Finset.mem_insert_of_mem hq) hqf))⟩
    · exact absurd h hx
  rcases lev with h | ⟨Ξ', hR, hall⟩
  · exact .inr (.inl h)
  -- the shape of the place
  have shape : ((x l).1 = b' ∧ 0 = Ξ') ∨ ∃ q ∈ Q, Foll n q.1.1 ∧ Own b' q.1.1 ∧ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧
      (x l).1 - b' = s * ((sigOf n (palette col) b' Ξ' q).1 - b') ∧ 0 - Ξ' = s * ((sigOf n (palette col) b' Ξ' q).2 - Ξ') := by
    rcases hR with h | ⟨q, hq, hqf, hqo, ⟨s, s0, s1, a1, a2⟩, -⟩
    · exact .inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · exact .inr ⟨q, qQ q hq hqf, hqf, hqo, s, s0, s1, a1, a2⟩
  have circ : ∀ q ∈ Q, Foll n q.1.1 → Own b' q.1.1 → ∀ Ξ, ((sigOf n (palette col) b' Ξ q).1 - b') ^ 2 +
      ((sigOf n (palette col) b' Ξ q).2 - Ξ) ^ 2 = 1 / 9 ∧ (sigOf n (palette col) b' Ξ q).2 < Ξ := fun q hq hqf hqo Ξ => by
    have := SevenLowWide.sig_circle (Ξ := Ξ) hb' (hOn q hq hqf) hqo hqf (rk_pos (hK q hq)) (rk_le _ q.2)
    exact ⟨this.1, this.2.2⟩
  have r0 : (0 : ℝ) ≤ Ξ' := by
    rcases shape with ⟨-, h⟩ | ⟨q, hq, hqf, hqo, s, s0, -, -, a2⟩
    · exact h.le
    · nlinarith [(circ q hq hqf hqo Ξ').2]
  have disc : ((x l).1 - b') ^ 2 + (0 - Ξ') ^ 2 ≤ 1 / 9 := by
    rcases shape with ⟨h, h'⟩ | ⟨q, hq, hqf, hqo, s, s0, s1, a1, a2⟩
    · rw [h, ← h']; norm_num
    · have c1 := (circ q hq hqf hqo Ξ').1
      have : ((x l).1 - b') ^ 2 + (0 - Ξ') ^ 2 = s ^ 2 * (1 / 9) := by rw [← c1, a1, a2]; ring
      rw [this]; nlinarith
  -- the signal point of a follower in absolute heights is fair
  have fair : ∀ q ∈ Q, Foll n q.1.1 → Own b' q.1.1 → ∀ Ξ, Fair e col b' (Ξ + (x l).2)
      ((sigOf n (palette col) b' Ξ q).1, (sigOf n (palette col) b' Ξ q).2 + (x l).2) := fun q hq hqf hqo Ξ => by
    obtain ⟨j, hj, rfl⟩ := rob q hq
    have a := col_of hc (hinn j hj hqf)
    have hqf : Foll n (x j).1 := hqf
    have hqo : Own b' (x j).1 := hqo
    refine ⟨j, a ▸ hqf, a ▸ hqo, ?_⟩
    rw [← a, SevenSecondRound.sig_shift]
    rfl
  have indisc : InDisc e col b' (Ξ' + (x l).2) (x l) := by
    refine ⟨by linarith, ?_⟩
    rcases shape with ⟨h, -⟩ | ⟨q, hq, hqf, hqo, s, s0, s1, a1, a2⟩
    · left; rw [h, offs_sign h0, sub_self, mul_zero]
    · right
      have c1 := (circ q hq hqf hqo Ξ').1
      rcases s1.eq_or_lt with rfl | s1
      · right
        have := fair q hq hqf hqo Ξ'
        rwa [show ((sigOf n (palette col) b' Ξ' q).1, (sigOf n (palette col) b' Ξ' q).2 + (x l).2) = x l from
          Prod.ext (by simp only; linarith) (by simp only; linarith)] at this
      · left
        have : ((x l).1 - b') ^ 2 + ((x l).2 - (Ξ' + (x l).2)) ^ 2 = s ^ 2 * (1 / 9) := by
          rw [← c1, show (x l).2 - (Ξ' + (x l).2) = 0 - Ξ' by ring, a1, a2]; ring
        rw [this]; nlinarith
  -- a leader that descends for a follower has a live signal
  have desc : ∀ q ∈ Q, Foll n q.1.1 → Descends n (palette col) (insert (((x l).1, (0 : ℝ)), c) Q) Ξ' q →
      (∃ Ξ, Two.Live n (palette col) Q b' ((x l).1, 0) Ξ) ∨ (¬ Own b' q.1.1 ∧ ∃ Ξ, OtherLive n (palette col) Q b' Ξ) := by
    rintro q hq hqf ⟨b₁, hb₁, ho₁, hr, l₁, hl₁, hw₁, he₁⟩
    have b₁0 : b₁ ≠ 0 := fun h => by
      rw [h] at hb₁
      by_cases hodd : Odd n
      · exact h0 ((base_odd hodd).1 hb')
      · rw [base_even hodd] at hb₁ hb'
        rcases hb₁ with h1 | h1 <;> rcases hb' with h2 | h2 <;> exact h0 (by linarith)
    have lead : ∀ l₂ ∈ insert (((x l).1, (0 : ℝ)), c) Q, Wide l₂.1.1 b₁ → ∃ j, l₂.1 = lower (x l).2 x j ∧ Leads x b₁ j := by
      intro l₂ h2 h3
      rcases Finset.mem_insert.1 h2 with rfl | h2
      · exact ⟨l, Prod.ext rfl (sub_self _).symm, hb₁, h3⟩
      · obtain ⟨j, -, rfl⟩ := rob l₂ h2
        exact ⟨j, rfl, hb₁, h3⟩
    have uniq : ∀ l₂ ∈ insert (((x l).1, (0 : ℝ)), c) Q, Wide l₂.1.1 b₁ → l₂.1 = l₁.1 := by
      intro l₂ h2 h3
      obtain ⟨j, e1, a1⟩ := lead l₂ h2 h3
      obtain ⟨j', e2, a2⟩ := lead l₁ hl₁ hw₁
      rw [e1, e2, SevenSpan.lead_one hn hc a1 a2]
    have live := SevenLowWide.descends_live hb₁ b₁0 hOn hK hinj uniq hq hqf ho₁ hr he₁ hall
    rcases Finset.mem_insert.1 hl₁ with rfl | hl₁
    · obtain rfl := wide_unique hn hb₁ hb' hw₁ hw'
      exact .inl ⟨Ξ', live⟩
    · have hbb : b₁ ≠ b' := fun h => by
        subst h
        obtain ⟨j, hj, rfl⟩ := rob l₁ hl₁
        exact hj (SevenSpan.lead_one hn hc ⟨hb₁, hw₁⟩ hl)
      exact .inr ⟨fun ho' => hbb (SevenLowWide.own_one hb' h0 hb₁ (hOn q hq hqf) ho' ho₁),
        Ξ', b₁, hb₁, hbb, l₁, hl₁, near l₁ hl₁ b₁ hb₁ hw₁, live⟩
  unfold Three.LeaderStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ht⟩ | ⟨n1, ht⟩
  · exact .inl (stay ht)
  -- the low followers of the half are on their rows under `Ξ'`
  have right : ∀ g, Inner n (x g).1 → Own b' (x g).1 → (x g).2 + 3 / 4 < (x l).2 →
      Right (palette col) Ξ' (lower (x l).2 x g, col g) := fun g hg hgo hgl => by
    have a := (hall _ (hm hg) hg.foll).resolve_right fun h => (desc _ (hm hg) hg.foll h).elim n1 fun h => h.1 hgo
    refine a.resolve_left fun a => ?_
    have a : (lower (x l).2 x g).2 = Ξ' := a
    have := low2 hgl
    linarith
  have goal : Kept e col b' (Ξ' + (x l).2) (x l) (partWay (x l) (t.1, t.2 + (x l).2) β) →
      (∃ Ξ, (∀ g, Inner n (x g).1 → Own b' (x g).1 → (x g).2 + 3 / 4 < (x l).2 → (x g).2 = row Ξ (rk (palette col) (col g))) ∧
        Kept e col b' Ξ (x l) (partWay (x l) (t.1, t.2 + (x l).2) β)) := fun h => by
    refine ⟨_, fun g hg hgo hgl => ?_, h⟩
    have a : (x g).2 - (x l).2 = row Ξ' (rk (palette col) (col g)) := right g hg hgo hgl
    rw [SevenSecondRound.row_shift]; linarith
  have home : t = (b', Ξ') → Kept e col b' (Ξ' + (x l).2) (x l) (partWay (x l) (t.1, t.2 + (x l).2) β) := fun h => by
    rw [h]; exact Kept.home hb' h0 indisc b0 b1
  have fr := right f hf ho hlow
  have fr' : (lower (x l).2 x f).2 = Ξ' - ((rk (palette col) (col f) : ℝ) + 1 / 2) := fr
  have f1 := r1 _ (hm hf)
  have f2 := low2 hlow
  simp only at f1
  have same : ∀ Ξ, Right (palette col) Ξ (lower (x l).2 x f, col f) → Ξ = Ξ' := fun Ξ h => by
    have h : (lower (x l).2 x f).2 = Ξ - ((rk (palette col) (col f) : ℝ) + 1 / 2) := h
    linarith
  -- the service under `Ξ'`
  have serve : SignalStep σ n (palette col) Q b' (x l).1 Ξ' t →
      t = ((x l).1, 0) ∨ Kept e col b' (Ξ' + (x l).2) (x l) (partWay (x l) (t.1, t.2 + (x l).2) β) := by
    rintro (⟨⟨h1, h2⟩, ⟨-, q, hq, ⟨hqf, hqo, -⟩, -, ht⟩ | ⟨-, ht⟩⟩ | ⟨-, ⟨-, q, hq, ⟨hqf, hqo, -⟩, ⟨s, s0, a1, a2⟩, ht⟩ | ⟨-, ht⟩⟩)
    · right
      have K0 := Kept.ray (β := β) hb' (fair q hq hqf hqo Ξ') le_rfl zero_le_one b0 b1
      rw [show partWay (b', Ξ' + (x l).2) ((sigOf n (palette col) b' Ξ' q).1, (sigOf n (palette col) b' Ξ' q).2 + (x l).2) 0 = x l from
        Prod.ext (by unfold partWay; simp only; linarith) (by unfold partWay; simp only; linarith)] at K0
      rw [ht]; exact K0
    · exact .inl ht
    · right
      have c1 := (circ q hq hqf hqo Ξ').1
      have s1 : s ≤ 1 := by
        have : ((x l).1 - b') ^ 2 + (0 - Ξ') ^ 2 = s ^ 2 * (1 / 9) := by rw [← c1, a1, a2]; ring
        rw [this] at disc
        nlinarith
      have K0 := Kept.ray (β := β) hb' (fair q hq hqf hqo Ξ') s0.le s1 b0 b1
      rw [show partWay (b', Ξ' + (x l).2) ((sigOf n (palette col) b' Ξ' q).1, (sigOf n (palette col) b' Ξ' q).2 + (x l).2) s = x l from
        Prod.ext (by unfold partWay; simp only; linarith) (by unfold partWay; simp only; linarith)] at K0
      rw [ht]; exact K0
    · exact .inr (home ht)
  have serve' := fun h => (serve h).imp stay fun h => Or.inr (a := (x l).1 = b' ∧ Rows col x) (goal h)
  rcases ht with ⟨⟨-, h⟩, -⟩ | ⟨-, ht⟩
  · -- no leader is outside in a sound view
    exfalso
    rcases h with h | ⟨l', hl', b₂, hb₂, -, hw₂, h⟩
    · exact (hS.1 b' hb' _ hself hw').2 h
    · exact (hS.1 b₂ hb₂ l' (Finset.mem_insert_of_mem hl') hw₂).2 h
  rcases ht with ⟨-, ⟨-, Ξ, ⟨-, hO⟩, ht⟩ | ⟨-, ht⟩⟩ | ⟨n2, ht⟩
  · -- service together with the other leader
    have a := (hO.1 _ (hm hf) hf.foll ho).resolve_left fun h => by
      have h : (lower (x l).2 x f).2 = Ξ := h
      have : (0 : ℝ) ≤ Ξ := hO.2.1
      linarith
    obtain rfl := same Ξ a
    exact serve' ht
  · exact .inl (stay ht)
  have allgood : ∀ q ∈ Q, Foll n q.1.1 → Good (palette col) Ξ' q := fun q hq hqf =>
    (hall q hq hqf).resolve_right fun h => (desc q hq hqf h).elim n1 fun h => n2 h.2
  -- a reading has the level `Ξ'`
  have read : ∀ Ξ, Reading n (palette col) Q Ξ → Ξ = Ξ' := fun Ξ h => by
    obtain ⟨⟨⟨⟨v, hv, hvf, hvr⟩, hoff, -⟩, -⟩, -⟩ := h
    have a := abs_le.1 (hoff _ (hm hf) hf.foll).1
    unfold off row at a
    simp only at a
    have hv1 := r1 v hv
    have hvr : v.1.2 = Ξ - ((rk (palette col) v.2 : ℝ) + 1 / 2) := hvr
    rcases allgood v hv hvf with h | h
    · exfalso; linarith [a.1, a.2]
    · have h : v.1.2 = Ξ' - ((rk (palette col) v.2 : ℝ) + 1 / 2) := h
      linarith
  rcases ht with ⟨-, Ξ, ⟨hRd, -⟩, ht⟩ | ⟨n3, ht⟩
  · by_cases hx : (x l).1 = b'
    · exact .inr (.inl ⟨hx, rows Ξ fun q hq hqf => (hRd.1.1.2.1 q hq hqf).1⟩)
    obtain rfl := read Ξ hRd
    rcases ht with ⟨-, ht⟩ | ⟨h, -⟩
    · exact .inr (.inr (goal (home ht)))
    · exact absurd (.inl hx) h
  rcases ht with ⟨⟨n4, -⟩, Ξ, hG, ht⟩ | ⟨n4, -⟩
  · have a := (hG.1 _ (hm hf) hf.foll).resolve_left fun h => by
      have h : (lower (x l).2 x f).2 = Ξ := h
      refine n4 ⟨Ξ', SevenLowWide.reading_right ⟨_, hm hf, hf.foll⟩ fun q hq hqf => (allgood q hq hqf).resolve_left fun a => ?_⟩
      have q1 := r1 q hq
      rcases hG.1 q hq hqf with h' | h'
      · linarith
      · have h' : q.1.2 = Ξ - ((rk (palette col) q.2 : ℝ) + 1 / 2) := h'
        linarith
    obtain rfl := same Ξ a
    rcases ht with ⟨-, ht⟩ | ⟨-, ht⟩
    · exact serve' ht
    · exact .inr (.inr (goal (home ht)))
  · -- the break of the third revision does not occur
    exfalso
    by_cases hr : ∀ q ∈ Q, Foll n q.1.1 → Right (palette col) Ξ' q
    · refine n3 ⟨Ξ', SevenLowWide.reading_right ⟨_, hm hf, hf.foll⟩ hr, fun q hq hqf b₁ hC => ?_⟩
      have o : off (palette col) Ξ' q = 0 := by
        have h := hr q hq hqf; unfold Right at h; unfold off; rw [h, sub_self]
      rcases hC.2.2 with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [o] at a <;> exact absurd a (lt_irrefl _)
    · push Not at hr
      obtain ⟨q, hq, hqf, hqr⟩ := hr
      refine n4 ⟨?_, Ξ', allgood, q, hq, hqf, hqr⟩
      rintro ⟨Ξ, hRd⟩
      obtain rfl := read Ξ hRd
      have a := abs_le.1 (hRd.1.1.2.1 q hq hqf).1
      unfold off row at a
      have q1 := r1 q hq
      have h : q.1.2 = Ξ := (allgood q hq hqf).resolve_right hqr
      linarith [a.2]

/-- **One *Look* of a follower**: it stays, or all leaders are on their base columns, or the leader of its half stands on the
signal point under some `Ξ` for its column and a rank `k`; then all other followers of this half are on their rows under `Ξ` or
on `Ξ`, and the new target is not below the row of `k`. -/
theorem follower_signal (hc : ∀ j, FCol n (e j) (x j).1) (hi : Inner n (x i).1) (hL : Look col x i z)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) :
    z = x i ∨ (∀ b l, Leads x b l → (x l).1 = b) ∨
      ∃ b l Ξ k, Leads x b l ∧ Own b (x i).1 ∧ 1 ≤ k ∧ k ≤ (palette col).card ∧ x l = sig n (palette col).card b Ξ (x i).1 k ∧
        (∀ g, g ≠ i → Inner n (x g).1 → Own b (x g).1 → (x g).2 = Ξ ∨ (x g).2 = row Ξ (rk (palette col) (col g))) ∧
        row Ξ k ≤ z.2 := by
  obtain ⟨Q, σ, β, t, hQ, hs, b0, b1, rfl⟩ := hL
  have hA := SevenSpan.pts_iff hQ
  have stay : t = ((x i).1, 0) → partWay (x i) (t.1, t.2 + (x i).2) β = x i := fun h => by
    rw [h]; exact SevenSpan.way_self (x i) β
  have ez : (partWay (x i) (t.1, t.2 + (x i).2) β).2 = (x i).2 + β * t.2 := by unfold partWay; simp only; ring
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
  · exact .inl (stay ht)
  · exact absurd hi hu
  · exfalso
    obtain ⟨h1, h2⟩ := (SevenSpan.wait_iff hA).1 hW'
    refine hW ⟨h + (x i).2, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2 ⟨fun b j hl => ⟨(h1 b j hl).1, ?_⟩, fun j hj => ?_⟩⟩
    · linarith [(h1 b j hl).2]
    · linarith [h2 j hj]
  rcases hs with ⟨-, hs⟩ | ⟨hu, -⟩
  swap
  · exact absurd hi hu
  rcases hs with ⟨⟨c, hcK, f, -, hS⟩, ht⟩ | ⟨-, ht⟩
  swap
  · exact .inl (stay ht)
  have hin : ∀ q ∈ Q, (q.1, if Inner n q.1.1 then q.2 else f q.1) ∈ Paint n f (insert (((x i).1, (0 : ℝ)), c) Q) :=
    fun q hq => Finset.mem_image_of_mem (fun q : (ℝ × ℝ) × Fin m => (q.1, if Inner n q.1.1 then q.2 else f q.1))
      (Finset.mem_insert_of_mem hq)
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb hw => (hS.1 b hb _ (hin q hq) hw).1
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b, hb, l, hl, hnear, Ξ, k, ⟨hsig, k1, k2, hO, hfo, hgood⟩, hr, h0, ht⟩ | ⟨-, ht⟩⟩ |
    ⟨-, ⟨-, ht⟩ | ⟨hno, -⟩⟩
  · obtain ⟨j, -, rfl⟩ := (hQ l).1 hl
    refine .inr (.inr ⟨b, j, Ξ + (x i).2, k, ⟨hb, wide_of_near hnear⟩, hO, k1, k2, ?_, fun g hg hgi hgo => ?_, ?_⟩)
    · rw [SevenSecondRound.sig_shift]
      have hsig : lower (x i).2 x j = sig n (palette col).card b Ξ (x i).1 k := hsig
      rw [← hsig]
      exact Prod.ext rfl (by unfold lower; simp only; ring)
    · have hne : (lower (x i).2 x g) ≠ ((x i).1, (0 : ℝ)) := fun h => hg (by
        have h := congrArg Prod.fst h
        have h : (x g).1 = (x i).1 := h
        rw [col_of hc hgi, col_of hc hi] at h
        have : ((e g : ℕ) : ℝ) = (e i : ℕ) := by linarith
        exact e.injective (Fin.ext (by exact_mod_cast this)))
      rcases hgood _ (hQ.mem hg) hgi.foll hgo hne with a | a
      · have a : (x g).2 - (x i).2 = Ξ := a
        left; linarith
      · have a : (x g).2 - (x i).2 = row Ξ (rk (palette col) (col g)) := a
        right; rw [SevenSecondRound.row_shift]; linarith
    · rw [ez, ht, SevenSecondRound.row_shift]; simp only; nlinarith
  · exact .inl (stay ht)
  · exact .inl (stay ht)
  · refine .inr (.inl fun b l hl => ?_)
    by_contra hne
    exact hno ⟨b, hl.1, _, hQ.mem (fun h => SevenSpan.not_lead hi (h ▸ hl)), hl.2, hne⟩

end look

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- **A last phase touches the pair** of the leader `l` and its follower `f` at time `u`: `l` takes a new target from its base column while all
followers are within `1/4` of their rows; or `f` takes a new target while all leaders are on their base columns. -/
def LastPhase (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l f : Fin w.1.n) (u : ℕ) : Prop :=
  (New r α c l u ∧ (plc r α c u l).1 = b ∧ Rows w.1.col (plc r α c u)) ∨
    ((∀ b' l', Leads (plc r α c u) b' l' → (plc r α c u l').1 = b') ∧ New r α c f u)

/-- **`f` is called too low** at time `u`: it takes a new target while its leader `l` stands on the signal point for the column
of `f` and a rank **larger** than that of `f`. -/
def TooLow (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l f : Fin w.1.n) (u : ℕ) : Prop :=
  New r α c f u ∧ ∃ Ξ k, rk (palette w.1.col) (w.1.col f) < k ∧ k ≤ (palette w.1.col).card ∧
    plc r α c u l = sig w.1.n (palette w.1.col).card b Ξ (plc r α c u f).1 k

variable (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
  (hF : Framed α c (r.posAt 0) (aimAt r 0)) {b : ℝ} (h0 : b ≠ 0) {f g l : Fin w.1.n} {e : Fin w.1.n ≃ Fin w.1.n}
  (he : ∀ t j, FCol w.1.n (e j) (plc r α c t j).1)
include hδ hr hn h2 hF h0 he

/-- **The low state of a pair in one half** stays until a last phase touches the pair, as long as the leader has not gone outside
in a low state. -/
theorem low_own {s : ℕ} (hl : Leads (plc r α c s) b l) (hf : Inner w.1.n (plc r α c s f).1) (ho : Own b (plc r α c s f).1)
    (hin : offs b (plc r α c s l).1 ≤ 0) (h : Low (plc r α c s) (tgt r α c s) f l) : ∀ t ≥ s,
      (∀ u, s ≤ u → u < t → ¬ SevenSpan.Complete r α c u) → (∀ u, s ≤ u → u < t → ¬ LastPhase r α c b l f u) →
      (∀ u, s ≤ u → u ≤ t → ¬ (0 < offs b (plc r α c u l).1 ∧ 0 < offs b (tgt r α c u l).1 ∧ Low (plc r α c u) (tgt r α c u) f l)) →
      Low (plc r α c t) (tgt r α c t) f l ∧ offs b (plc r α c t l).1 ≤ 0 := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ _ _ => ⟨h, hin⟩
  | succ t ht ih =>
    intro hE' hE hO
    obtain ⟨i1, i2⟩ := ih (fun u h1 h2 => hE' u h1 (by omega)) (fun u h1 h2 => hE u h1 (by omega)) fun u h1 h2 => hO u h1 (by omega)
    have hl' := SevenSpan.lead_same hn (he s) (he t) hl
    have hf' := SevenSpan.inner_same hn (he s) (he t) hf
    have ho' : Own b (plc r α c t f).1 := by rw [col_of (he t) hf', ← col_of (he s) hf]; exact ho
    -- a leader that rests and takes no new target changes nothing, unless `f` is raised
    have keep : tgt r α c t l = plc r α c t l → tgt r α c (t + 1) l = tgt r α c t l →
        Low (plc r α c (t + 1)) (tgt r α c (t + 1)) f l ∧ offs b (plc r α c (t + 1) l).1 ≤ 0 := fun hi hN => by
      have hFr := p2_frame δ hδ w r hr hn h2 α c 0 hF t t.zero_le
      rcases SevenSpan.run_units hr hn h2 hFr with ⟨hx, hy⟩ | ⟨i, β, β0, β1, hp, hj, hy⟩ | ⟨i, -, hx, hj, -⟩
      · rw [hx, hy]; exact ⟨i1, i2⟩
      · have pl : plc r α c (t + 1) l = plc r α c t l := by
          by_cases h : l = i
          · subst h; rw [hp, hi]; unfold partWay; refine Prod.ext ?_ ?_ <;> simp only <;> ring
          · exact hj l h
        have pf : (tgt r α c t f).2 ≤ (plc r α c (t + 1) f).2 ∧ (plc r α c (t + 1) f).2 ≤ (plc r α c t f).2 := by
          by_cases h : f = i
          · subst h; rw [hp]; exact ⟨Settle.le_mix β0 β1 i1.1 le_rfl, Settle.mix_le β0 β1 le_rfl i1.1⟩
          · rw [hj f h]; exact ⟨i1.1, le_rfl⟩
        unfold Low
        rw [hy, pl]
        exact ⟨⟨pf.1, by linarith [pf.2, i1.2.1], by linarith [pf.2, i1.2.2]⟩, i2⟩
      · unfold Low
        rw [hx, hN]
        refine ⟨⟨not_lt.1 fun h => ?_, i1.2⟩, i2⟩
        have hW := hE' t ht t.lt_succ_self
        have hR : New r α c f t := fun h' => by rw [h'] at h; exact absurd i1.1 (not_le.2 h)
        exact hE t ht t.lt_succ_self (.inr ⟨SevenSecondRound.raised_last hr hn (fun ho => h0 ((base_odd ho).1 hl.1)) h2 hFr hW hf'
          ⟨hR, h⟩, hR⟩)
    rcases SevenLevels.low_or hδ hr hn h2 hF h0 hl' hf' i2 i1 (t + 1) t.le_succ with h | ⟨u, u1, u2, h⟩ | ⟨u, u1, u2, h⟩
    · exact h
    · exact absurd h (hO u (ht.trans u1) u2)
    · by_contra hC
      obtain rfl : u = t := by omega
      refine hE u ht u.lt_succ_self ?_
      rcases h with ⟨hi, h | ⟨b', l', Ξ, k, hne, hl₁, ho₁, -⟩⟩ | ⟨h, h'⟩
      · exact .inl ⟨fun hN => hC (keep hi hN), h⟩
      · exact absurd (SevenLowWide.own_one hl.1 h0 hl₁.1 ⟨e f, (e f).isLt, col_of (he u) hf'⟩ ho' ho₁) hne
      · refine .inr ⟨h, fun h'' => ?_⟩
        rw [h''] at h'
        exact absurd i1.1 (not_le.2 h')

/-- What a new target of the follower `f` comes from, if no last phase touches the pair: its own leader `l` stands on a signal
point under some `Ξ`. -/
theorem new_signal {u : ℕ} (hW : ¬ SevenSpan.Complete r α c u) (hl : Leads (plc r α c u) b l) (hf : Inner w.1.n (plc r α c u f).1)
    (ho : Own b (plc r α c u f).1) (hE : ¬ LastPhase r α c b l f u) (hN : New r α c f u) :
    ∃ Ξ k, 1 ≤ k ∧ k ≤ (palette w.1.col).card ∧
      plc r α c u l = sig w.1.n (palette w.1.col).card b Ξ ((e f : ℕ) - half w.1.n) k ∧
      (∀ g, g ≠ f → Inner w.1.n (plc r α c u g).1 → Own b (plc r α c u g).1 → (plc r α c u g).2 = Ξ ∨
        (plc r α c u g).2 = row Ξ (rk (palette w.1.col) (w.1.col g))) ∧ row Ξ k ≤ (tgt r α c (u + 1) f).2 := by
  obtain ⟨h1, -, hK⟩ := hN.look hr hn h2 (p2_frame δ hδ w r hr hn h2 α c 0 hF u u.zero_le)
  have hx := col_of (he u) hf
  rcases follower_signal (he u) hf hK hW with h | h | ⟨b', l', Ξ, k, hl', ho', k1, k2, hs, hg, hz⟩
  · exact absurd (h.trans h1.symm) hN
  · exact absurd (.inr ⟨h, hN⟩) hE
  · obtain rfl := SevenLowWide.own_one hl.1 h0 hl'.1 ⟨e f, (e f).isLt, hx⟩ ho ho'
    obtain rfl := SevenSpan.lead_one hn (he u) hl hl'
    exact ⟨Ξ, k, k1, k2, by rw [hs, hx], hg, hz⟩

/-- **The floor of one new target.**  If the way of `l` is held over `B`, the target of its low follower `f` is not below its row
under `B`, and no last phase touches the pair, then no new target of any follower is more than `1/2` below the last row under `B`;
and not below it if a leader is off its base column.  It does not matter whether `f` is being called. -/
theorem new_floor (ho2 : ¬ Odd w.1.n) {u : ℕ} {B : ℝ} (hW : ¬ SevenSpan.Complete r α c u) (hl : Leads (plc r α c u) b l)
    (hf : Inner w.1.n (plc r α c u f).1) (ho : Own b (plc r α c u f).1) (hlow : Low (plc r α c u) (tgt r α c u) f l)
    (hH : Held e w.1.col b B (plc r α c u l) (tgt r α c u l))
    (hB : row B (rk (palette w.1.col) (w.1.col f)) ≤ (tgt r α c u f).2) (hE : ¬ LastPhase r α c b l f u) {h : Fin w.1.n}
    (hh : Inner w.1.n (plc r α c u h).1) (hN : New r α c h u) :
    row B (palette w.1.col).card - 1 / 2 ≤ (tgt r α c (u + 1) h).2 ∧
      ((∃ b' l', Leads (plc r α c u) b' l' ∧ (plc r α c u l').1 ≠ b') → row B (palette w.1.col).card ≤ (tgt r α c (u + 1) h).2) := by
  have hx := col_of (he u) hf
  have hfo : Foll w.1.n ((e f : ℕ) - half w.1.n) := hx ▸ hf.foll
  have hoo : Own b ((e f : ℕ) - half w.1.n) := hx ▸ ho
  have key : ∀ {Ξ : ℝ} {k : ℕ} {z : ℝ}, B ≤ Ξ → k ≤ (palette w.1.col).card → row Ξ k ≤ z → row B (palette w.1.col).card ≤ z :=
    fun h1 h2 h3 => by
      have a := SevenSecondRound.row_anti h2 B
      unfold row at a h3 ⊢; linarith
  have both : row B (palette w.1.col).card ≤ (tgt r α c (u + 1) h).2 → row B (palette w.1.col).card - 1 / 2 ≤ (tgt r α c (u + 1) h).2 ∧
      ((∃ b' l', Leads (plc r α c u) b' l' ∧ (plc r α c u l').1 ≠ b') → row B (palette w.1.col).card ≤ (tgt r α c (u + 1) h).2) :=
    fun h => ⟨by linarith, fun _ => h⟩
  by_cases hhf : h = f
  · subst hhf
    obtain ⟨Ξ, k, k1, k2, hs, -, hz⟩ := new_signal hδ hr hn h2 hF h0 he hW hl hf ho hE hN
    exact both (key (hH.sig hl.1 h0 hfo hoo k1 k2 hs) k2 hz)
  have hpf := hB.trans hlow.1
  obtain ⟨Ξ, h1 | h1⟩ := SevenSecondRound.level_run hr hn ho2 h2 (p2_frame δ hδ w r hr hn h2 α c 0 hF u u.zero_le) hW hh hN
  · obtain ⟨-, -, ⟨k, -, k2, hz⟩, -, hall⟩ := h1
    refine both (key ?_ k2 hz)
    rcases hall f (Ne.symm hhf) hf with a | ⟨a, a'⟩ | ⟨-, -, b', l', hl', ho', hs⟩
    · rw [a] at hpf; unfold row at hpf; linarith
    · have := (a' b l hl).2
      linarith [hlow.2.1]
    · obtain rfl := SevenLowWide.own_one hl.1 h0 hl'.1 ⟨e f, (e f).isLt, hx⟩ ho ho'
      obtain rfl := SevenSpan.lead_one hn (he u) hl hl'
      rw [hx] at hs
      exact hH.sig hl.1 h0 hfo hoo (rk_pos (mem_palette _ f)) (rk_le _ _) hs
  · refine ⟨?_, fun ⟨b', l', hl', hne⟩ => absurd (h1.1 b' l' hl') hne⟩
    have a := (abs_le.1 (h1.2.2 f (Ne.symm hhf) hf)).2
    have hz := h1.2.1
    unfold row at a hz hpf ⊢
    linarith

/-- **One step with one low follower** `f`, not a last phase of the pair: the way of `l` stays held over `B`; the target of `f` stays at or
above its row under `B`, or `f` was called too low and its target is not below the last row under `B`. -/
theorem held_step {t : ℕ} {B : ℝ} (hl : Leads (plc r α c t) b l) (hf : Inner w.1.n (plc r α c t f).1) (ho : Own b (plc r α c t f).1)
    (low : Low (plc r α c t) (tgt r α c t) f l) (hin : offs b (plc r α c t l).1 ≤ 0) (hW : ¬ SevenSpan.Complete r α c t)
    (hP : ¬ LastPhase r α c b l f t) (i1 : Held e w.1.col b B (plc r α c t l) (tgt r α c t l))
    (i2 : row B (rk (palette w.1.col) (w.1.col f)) ≤ (tgt r α c t f).2) :
    Held e w.1.col b B (plc r α c (t + 1) l) (tgt r α c (t + 1) l) ∧
      (row B (rk (palette w.1.col) (w.1.col f)) ≤ (tgt r α c (t + 1) f).2 ∨
        TooLow r α c b l f t ∧ row B (palette w.1.col).card ≤ (tgt r α c (t + 1) f).2) := by
  have hx := col_of (he t) hf
  refine ⟨?_, ?_⟩
  swap
  · by_cases hN : New r α c f t
    · obtain ⟨Ξ, k, k1, k2, hs, -, hz⟩ := new_signal hδ hr hn h2 hF h0 he hW hl hf ho hP hN
      have h1 := i1.sig hl.1 h0 (hx ▸ hf.foll) (hx ▸ ho) k1 k2 hs
      rcases le_or_gt k (rk (palette w.1.col) (w.1.col f)) with hk | hk
      · have := SevenSecondRound.row_anti hk B
        left; unfold row at this hz ⊢; linarith
      · have := SevenSecondRound.row_anti k2 B
        refine .inr ⟨⟨hN, Ξ, k, hk, k2, by rw [hs, hx]⟩, ?_⟩
        unfold row at this hz ⊢; linarith
    · rw [not_not.1 hN]; exact .inl i2
  rcases SevenSpan.run_units hr hn h2 (p2_frame δ hδ w r hr hn h2 α c 0 hF t t.zero_le) with
    ⟨hx', hy⟩ | ⟨i, β, β0, β1, hi, hj, hy⟩ | ⟨i, hi, hx', hj, hK⟩
  · rw [hx', hy]; exact i1
  · rw [hy]
    by_cases h1 : l = i
    · subst h1; rw [hi]; exact i1.move β0 β1
    · rw [hj l h1]; exact i1
  · rw [hx']
    by_cases h1 : l = i
    · subst h1
      by_cases hN : New r α c l t
      swap
      · rw [not_not.1 hN]; exact i1
      rcases leader_look hn (he t) hl h0 hin hf ho low.2.1 hK with ⟨a1, a2⟩ | h | ⟨Ξ, a1, a2⟩
      · exact i1.out hl.1 h0 a1 a2
      · exact absurd (.inl ⟨hN, h⟩) hP
      · refine .inr ⟨Ξ, ?_, a2⟩
        have a := (i2.trans low.1).trans (a1 f hf ho low.2.1).le
        unfold row at a; linarith
    · rw [hj l h1]; exact i1

/-- **How often `f` is called too low** at the times `v` with `s ≤ v < t`. -/
def calls (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l f : Fin w.1.n) (s t : ℕ) : ℕ :=
  ((Finset.Ico s t).filter fun v => TooLow r α c b l f v).card

/-- **One low follower.**  While `f` is low for the leader `l` of its half and no last phase touches the pair, the way of `l` stays
held over `B`, and the target of `f` stays at or above its row under `B`, where `B` falls by `κ - 1` each time `f` is called too low. -/
theorem held_run {s : ℕ} {B : ℝ} (hl : Leads (plc r α c s) b l) (hf : Inner w.1.n (plc r α c s f).1)
    (ho : Own b (plc r α c s f).1) (hH : Held e w.1.col b B (plc r α c s l) (tgt r α c s l))
    (hB : row B (rk (palette w.1.col) (w.1.col f)) ≤ (tgt r α c s f).2) : ∀ t ≥ s,
      (∀ u, s ≤ u → u < t → Low (plc r α c u) (tgt r α c u) f l ∧ offs b (plc r α c u l).1 ≤ 0) →
      (∀ u, s ≤ u → u < t → ¬ SevenSpan.Complete r α c u ∧ ¬ LastPhase r α c b l f u) →
      Held e w.1.col b (B - calls r α c b l f s t * ((palette w.1.col).card - 1)) (plc r α c t l) (tgt r α c t l) ∧
        row (B - calls r α c b l f s t * ((palette w.1.col).card - 1)) (rk (palette w.1.col) (w.1.col f)) ≤ (tgt r α c t f).2 := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => intro _ _; simpa [calls] using ⟨hH, hB⟩
  | succ t ht ih =>
    intro hL hE
    obtain ⟨i1, i2⟩ := ih (fun u h1 h2 => hL u h1 (by omega)) fun u h1 h2 => hE u h1 (by omega)
    obtain ⟨low, hin⟩ := hL t ht t.lt_succ_self
    obtain ⟨hW, hP⟩ := hE t ht t.lt_succ_self
    have hf' := SevenSpan.inner_same hn (he s) (he t) hf
    obtain ⟨a1, a2⟩ := held_step hδ hr hn h2 hF h0 he (SevenSpan.lead_same hn (he s) (he t) hl) hf'
      (by rw [col_of (he t) hf', ← col_of (he s) hf]; exact ho) low hin hW hP i1 i2
    have r1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_palette _ f)
    have k1 : (1 : ℝ) ≤ (palette w.1.col).card := by
      exact_mod_cast le_trans (rk_pos (mem_palette w.1.col f)) (rk_le _ _)
    have cs : calls r α c b l f s (t + 1) = calls r α c b l f s t + if TooLow r α c b l f t then 1 else 0 := by
      unfold calls
      rw [← Finset.insert_Ico_right_eq_Ico_add_one ht, Finset.filter_insert]
      split_ifs with h
      · rw [Finset.card_insert_of_notMem (by simp)]
      · rfl
    rw [cs]
    split_ifs with h
    · push_cast
      refine ⟨a1.mono (by nlinarith), ?_⟩
      rcases a2 with a2 | ⟨-, a2⟩ <;> unfold row at a2 ⊢ <;> nlinarith
    · rw [Nat.add_zero]
      exact ⟨a1, a2.resolve_right fun h' => h h'.1⟩

/-- The state of two low followers `f` and `g` of the leader `l`.  Either the leader has not yet moved under a level below
`B + κ - 1`; or its way is kept under one `Ξ ≥ B`, and both followers are not above their rows under this `Ξ`. -/
def Pair (e : Fin w.1.n ≃ Fin w.1.n) (r : SepERun (axesAt δ) program w.1 w.junk) (α c b B : ℝ) (l f g : Fin w.1.n) (t : ℕ) : Prop :=
  Held e w.1.col b (B + (palette w.1.col).card - 1) (plc r α c t l) (tgt r α c t l) ∨
    ∃ Ξ, B ≤ Ξ ∧ Kept e w.1.col b Ξ (plc r α c t l) (tgt r α c t l) ∧
      (plc r α c t f).2 ≤ row Ξ (rk (palette w.1.col) (w.1.col f)) ∧ (plc r α c t g).2 ≤ row Ξ (rk (palette w.1.col) (w.1.col g))

/-- A new target of one of two low followers is not below its row under `B`, whatever rank the signal has. -/
theorem pair_target {t : ℕ} {B : ℝ} (hW : ¬ SevenSpan.Complete r α c t) (hl : Leads (plc r α c t) b l) (hfg : g ≠ f)
    (hf : Inner w.1.n (plc r α c t f).1) (ho : Own b (plc r α c t f).1) (hg : Inner w.1.n (plc r α c t g).1)
    (hgo : Own b (plc r α c t g).1) (lowg : Low (plc r α c t) (tgt r α c t) g l) (hP : ¬ LastPhase r α c b l f t)
    (h : Pair e r α c b B l f g t) (hB : row B (rk (palette w.1.col) (w.1.col f)) ≤ (tgt r α c t f).2) :
    row B (rk (palette w.1.col) (w.1.col f)) ≤ (tgt r α c (t + 1) f).2 := by
  by_cases hN : New r α c f t
  swap
  · rw [not_not.1 hN]; exact hB
  obtain ⟨Ξ, k, k1, k2, hs, hgood, hz⟩ := new_signal hδ hr hn h2 hF h0 he hW hl hf ho hP hN
  have hx := col_of (he t) hf
  have hfo : Foll w.1.n ((e f : ℕ) - half w.1.n) := hx ▸ hf.foll
  have hoo : Own b ((e f : ℕ) - half w.1.n) := hx ▸ ho
  rcases h with h | ⟨Ξ₀, h1, h3, -, h4⟩
  · have a := h.sig hl.1 h0 hfo hoo k1 k2 hs
    have r1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_palette _ f)
    have k2' : (k : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast k2
    unfold row at hz ⊢; linarith
  · have hle : Ξ ≤ Ξ₀ := by
      rcases hgood g hfg hg hgo with a | a
      · have := (SevenLowWide.sig_circle (Ξ := Ξ) hl.1 ⟨e f, (e f).isLt, rfl⟩ hoo hfo k1 k2).2.2
        rw [← hs] at this
        linarith [lowg.2.1]
      · rw [a] at h4; unfold row at h4; linarith
    obtain ⟨rfl, rfl⟩ := h3.start.right hl.1 h0 hfo hoo k1 k2 hs hle
    unfold row at hz ⊢; linarith

/-- **Two low followers of one half**: the state `Pair` stays, and so do the floors of both targets, until a last phase touches one
of the two pairs.  Signals for a wrong rank are allowed. -/
theorem pair_run {s : ℕ} {B : ℝ} (hl : Leads (plc r α c s) b l) (hfg : g ≠ f) (hf : Inner w.1.n (plc r α c s f).1)
    (ho : Own b (plc r α c s f).1) (hg : Inner w.1.n (plc r α c s g).1) (hgo : Own b (plc r α c s g).1)
    (hH : Pair e r α c b B l f g s) (hB : row B (rk (palette w.1.col) (w.1.col f)) ≤ (tgt r α c s f).2)
    (hB' : row B (rk (palette w.1.col) (w.1.col g)) ≤ (tgt r α c s g).2) : ∀ t ≥ s,
      (∀ u, s ≤ u → u < t → Low (plc r α c u) (tgt r α c u) f l ∧ Low (plc r α c u) (tgt r α c u) g l ∧
        offs b (plc r α c u l).1 ≤ 0) →
      (∀ u, s ≤ u → u < t → ¬ SevenSpan.Complete r α c u ∧ ¬ LastPhase r α c b l f u ∧ ¬ LastPhase r α c b l g u) →
      Pair e r α c b B l f g t ∧ row B (rk (palette w.1.col) (w.1.col f)) ≤ (tgt r α c t f).2 ∧
        row B (rk (palette w.1.col) (w.1.col g)) ≤ (tgt r α c t g).2 := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ _ => ⟨hH, hB, hB'⟩
  | succ t ht ih =>
    intro hL hE
    obtain ⟨i1, i2, i3⟩ := ih (fun u h1 h2 => hL u h1 (by omega)) fun u h1 h2 => hE u h1 (by omega)
    obtain ⟨low, low', hin⟩ := hL t ht t.lt_succ_self
    obtain ⟨hW, hP, hP'⟩ := hE t ht t.lt_succ_self
    have hl' := SevenSpan.lead_same hn (he s) (he t) hl
    have hf' := SevenSpan.inner_same hn (he s) (he t) hf
    have hg' := SevenSpan.inner_same hn (he s) (he t) hg
    have ho' : Own b (plc r α c t f).1 := by rw [col_of (he t) hf', ← col_of (he s) hf]; exact ho
    have hgo' : Own b (plc r α c t g).1 := by rw [col_of (he t) hg', ← col_of (he s) hg]; exact hgo
    have i1' : Pair e r α c b B l g f t := i1.imp_right fun ⟨Ξ, a1, a2, a3, a4⟩ => ⟨Ξ, a1, a2, a4, a3⟩
    refine ⟨?_, pair_target hδ hr hn h2 hF h0 he hW hl' hfg hf' ho' hg' hgo' low' hP i1 i2,
      pair_target hδ hr hn h2 hF h0 he hW hl' hfg.symm hg' hgo' hf' ho' low hP' i1' i3⟩
    unfold Pair
    rcases SevenSpan.run_units hr hn h2 (p2_frame δ hδ w r hr hn h2 α c 0 hF t t.zero_le) with
      ⟨hx', hy⟩ | ⟨i, β, β0, β1, hi, hj, hy⟩ | ⟨i, hi, hx', hj, hK⟩
    · rw [hx', hy]; exact i1
    · have down : ∀ {j : Fin w.1.n} {v : ℝ}, (tgt r α c t j).2 ≤ (plc r α c t j).2 → (plc r α c t j).2 ≤ v →
          (plc r α c (t + 1) j).2 ≤ v := fun {j v} h1 h2 => by
        by_cases h : j = i
        · subst h; rw [hi]; exact Settle.mix_le β0 β1 h2 (h1.trans h2)
        · rw [hj j h]; exact h2
      rw [hy]
      refine i1.imp (fun h => ?_) fun ⟨Ξ, a1, a2, a3, a4⟩ => ⟨Ξ, a1, ?_, down low.1 a3, down low'.1 a4⟩
      · by_cases h1 : l = i
        · subst h1; rw [hi]; exact h.move β0 β1
        · rw [hj l h1]; exact h
      · by_cases h1 : l = i
        · subst h1; rw [hi]; exact a2.move β0 β1
        · rw [hj l h1]; exact a2
    · rw [hx']
      by_cases h1 : l = i
      swap
      · rw [hj l h1]; exact i1
      subst h1
      by_cases hN : New r α c l t
      swap
      · rw [not_not.1 hN]; exact i1
      rcases leader_look hn (he t) hl' h0 hin hf' ho' low.2.1 hK with ⟨a1, a2⟩ | h | ⟨Ξ, a1, a2⟩
      · exact i1.imp (fun h => h.out hl.1 h0 a1 a2) fun ⟨Ξ, c1, c2, c3⟩ => ⟨Ξ, c1, Kept.out hl.1 h0 c2.start a1 a2, c3⟩
      · exact absurd (.inl ⟨hN, h⟩) hP
      · have ef := a1 f hf' ho' low.2.1
        have eg := a1 g hg' hgo' low'.2.1
        refine .inr ⟨Ξ, ?_, a2, ef.le, eg.le⟩
        have a := (i2.trans low.1).trans ef.le
        unfold row at a; linarith

end runs

/-! ## The floors, in runs from a frame -/

section floors

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b B : ℝ} {f g l h : Fin w.1.n} {s t u : ℕ}

/-- A new target of a follower at time `u` shows that no leader was outside in a low state up to `u`. -/
theorem not_out (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (h0 : b ≠ 0) (hB : SevenLevels.Before r α c (u + 1))
    (hl : Leads (plc r α c s) b l) (hf : Inner w.1.n (plc r α c s f).1) (hh : Inner w.1.n (plc r α c u h).1) (hN : New r α c h u) :
    ∀ v, s ≤ v → v ≤ u → ¬ (0 < offs b (plc r α c v l).1 ∧ 0 < offs b (tgt r α c v l).1 ∧ Low (plc r α c v) (tgt r α c v) f l) := by
  obtain ⟨e, he⟩ := SevenLateLooks.cells_run hδ hr hn h2 (SevenLevels.framed_run hr hn hF)
  rintro v - hv ⟨h1, h3, h4⟩
  exact SevenLevels.not_out_before hδ hr hn h2 hF h0 hv hB (SevenSpan.inner_same hn (he u) (he v) hh) hN
    (SevenSpan.lead_same hn (he s) (he v) hl) (SevenSpan.inner_same hn (he s) (he v) hf) h1 h3 h4

/-- **The bound across calls of `f`, with its loss** (item (1) of task 7240), even `n`, in a run from a frame, before the first clean
state and the first complete break.  At time `s` the follower `f` is low for the leader `l` of **its own half**, `l` is not outside and is
with its place and its target at or above `B`, and the target of `f` is not below its row under `B`.  Then up to `u` a last phase has touched
the pair; or the new target of any follower `h` at time `u` is at most `1/2 + N (κ - 1)` below the last row under `B`, where `N` is the
number of times before `u` at which `f` was called for a rank larger than its own.  Other calls of `f` cost nothing, and nothing is
assumed about old targets of others. -/
theorem calls_floor (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (h0 : b ≠ 0) (hsu : s ≤ u) (hB : SevenLevels.Before r α c (u + 1))
    (hl : Leads (plc r α c s) b l) (hin : offs b (plc r α c s l).1 ≤ 0) (hf : Inner w.1.n (plc r α c s f).1)
    (ho : Own b (plc r α c s f).1) (hlow : Low (plc r α c s) (tgt r α c s) f l)
    (hlB : B ≤ (plc r α c s l).2 ∧ B ≤ (tgt r α c s l).2)
    (hfB : row B (rk (palette w.1.col) (w.1.col f)) ≤ (tgt r α c s f).2)
    (hh : Inner w.1.n (plc r α c u h).1) (hN : New r α c h u) :
    (∃ v, s ≤ v ∧ v ≤ u ∧ LastPhase r α c b l f v) ∨
      row B (palette w.1.col).card - (1 / 2 + calls r α c b l f s u * ((palette w.1.col).card - 1)) ≤ (tgt r α c (u + 1) h).2 := by
  by_cases hE : ∃ v, s ≤ v ∧ v ≤ u ∧ LastPhase r α c b l f v
  · exact .inl hE
  right
  have hF0 := SevenLevels.framed_run hr hn hF
  obtain ⟨e, he⟩ := SevenLateLooks.cells_run hδ hr hn h2 hF0
  have hO := not_out hδ hr hn h2 hF h0 hB hl hf hh hN
  have low : ∀ v, s ≤ v → v ≤ u → _ := fun v v1 v2 => low_own hδ hr hn h2 hF0 h0 he hl hf ho hin hlow v v1
    (fun u' _ h2 => (hB u' (by omega)).2) (fun u' h1 h2 h3 => hE ⟨u', h1, by omega, h3⟩) fun u' h1 h2 => hO u' h1 (h2.trans v2)
  obtain ⟨i1, i2⟩ := held_run hδ hr hn h2 hF0 h0 he hl hf ho (.inl hlB) hfB u hsu (fun v v1 v2 => low v v1 v2.le)
    fun v v1 v2 => ⟨(hB v (by omega)).2, fun h3 => hE ⟨v, v1, v2.le, h3⟩⟩
  have hf' := SevenSpan.inner_same hn (he s) (he u) hf
  have a := (new_floor hδ hr hn h2 hF0 h0 he (fun ho => h0 ((base_odd ho).1 hl.1)) (hB u u.lt_succ_self).2
    (SevenSpan.lead_same hn (he s) (he u) hl) hf' (by rw [col_of (he u) hf', ← col_of (he s) hf]; exact ho)
    (low u hsu le_rfl).1 i1 i2 (fun h3 => hE ⟨u, hsu, le_rfl, h3⟩) hh hN).1
  unfold row at a ⊢
  linarith

/-- **A call of `f` for a rank that is not larger than its own costs nothing**: `calls_floor` without such calls. -/
theorem low_floor (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (h0 : b ≠ 0) (hsu : s ≤ u) (hB : SevenLevels.Before r α c (u + 1))
    (hl : Leads (plc r α c s) b l) (hin : offs b (plc r α c s l).1 ≤ 0) (hf : Inner w.1.n (plc r α c s f).1)
    (ho : Own b (plc r α c s f).1) (hlow : Low (plc r α c s) (tgt r α c s) f l)
    (hlB : B ≤ (plc r α c s l).2 ∧ B ≤ (tgt r α c s l).2)
    (hfB : row B (rk (palette w.1.col) (w.1.col f)) ≤ (tgt r α c s f).2)
    (hh : Inner w.1.n (plc r α c u h).1) (hN : New r α c h u) :
    (∃ v, s ≤ v ∧ v ≤ u ∧ (LastPhase r α c b l f v ∨ TooLow r α c b l f v)) ∨
      row B (palette w.1.col).card - 1 / 2 ≤ (tgt r α c (u + 1) h).2 := by
  by_cases hE : ∃ v, s ≤ v ∧ v ≤ u ∧ (LastPhase r α c b l f v ∨ TooLow r α c b l f v)
  · exact .inl hE
  have h0' : calls r α c b l f s u = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun v hv h3 =>
    hE ⟨v, (Finset.mem_Ico.1 hv).1, (Finset.mem_Ico.1 hv).2.le, .inr h3⟩)
  refine (calls_floor hδ hr hn h2 hF h0 hsu hB hl hin hf ho hlow hlB hfB hh hN).imp
    (fun ⟨v, v1, v2, h3⟩ => ⟨v, v1, v2, .inl h3⟩) fun a => ?_
  rw [h0'] at a
  push_cast at a
  linarith

/-- **A follower of the last rank cannot be called too low**: `low_floor` with a last phase as the only way out. -/
theorem last_floor (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (h0 : b ≠ 0) (hsu : s ≤ u) (hB : SevenLevels.Before r α c (u + 1))
    (hl : Leads (plc r α c s) b l) (hin : offs b (plc r α c s l).1 ≤ 0) (hf : Inner w.1.n (plc r α c s f).1)
    (ho : Own b (plc r α c s f).1) (hlow : Low (plc r α c s) (tgt r α c s) f l)
    (hlB : B ≤ (plc r α c s l).2 ∧ B ≤ (tgt r α c s l).2)
    (hfB : row B (rk (palette w.1.col) (w.1.col f)) ≤ (tgt r α c s f).2)
    (hlast : rk (palette w.1.col) (w.1.col f) = (palette w.1.col).card)
    (hh : Inner w.1.n (plc r α c u h).1) (hN : New r α c h u) :
    (∃ v, s ≤ v ∧ v ≤ u ∧ LastPhase r α c b l f v) ∨ row B (palette w.1.col).card - 1 / 2 ≤ (tgt r α c (u + 1) h).2 :=
  (low_floor hδ hr hn h2 hF h0 hsu hB hl hin hf ho hlow hlB hfB hh hN).imp_left fun ⟨v, v1, v2, h3⟩ =>
    ⟨v, v1, v2, h3.resolve_right fun ⟨_, _, _, k1, k2, _⟩ => absurd (hlast ▸ k1) (not_lt.2 k2)⟩

/-- **The loss does not repeat** (item (1) of task 7240, the handing over between two followers).  At time `s` two different
followers `f` and `g` of one half are low for their leader `l`, which is not outside; `l` is with its place and its target at or above `B + κ - 1`, and the
targets of `f` and `g` are not below their rows under `B`.  Then up to `u` a last phase has touched one of the two pairs; or the new target of any
follower of either half at time `u` is at most `1/2` below the last row under `B`.  Calls of `f` and `g` and signals for wrong ranks
are all allowed, in any number. -/
theorem two_low_floor (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (h0 : b ≠ 0) (hsu : s ≤ u) (hB : SevenLevels.Before r α c (u + 1))
    (hl : Leads (plc r α c s) b l) (hin : offs b (plc r α c s l).1 ≤ 0) (hfg : g ≠ f) (hf : Inner w.1.n (plc r α c s f).1)
    (ho : Own b (plc r α c s f).1) (hlow : Low (plc r α c s) (tgt r α c s) f l) (hg : Inner w.1.n (plc r α c s g).1)
    (hgo : Own b (plc r α c s g).1) (hlow' : Low (plc r α c s) (tgt r α c s) g l)
    (hlB : B + (palette w.1.col).card - 1 ≤ (plc r α c s l).2 ∧ B + (palette w.1.col).card - 1 ≤ (tgt r α c s l).2)
    (hfB : row B (rk (palette w.1.col) (w.1.col f)) ≤ (tgt r α c s f).2)
    (hgB : row B (rk (palette w.1.col) (w.1.col g)) ≤ (tgt r α c s g).2)
    (hh : Inner w.1.n (plc r α c u h).1) (hN : New r α c h u) :
    (∃ v, s ≤ v ∧ v ≤ u ∧ (LastPhase r α c b l f v ∨ LastPhase r α c b l g v)) ∨
      row B (palette w.1.col).card - 1 / 2 ≤ (tgt r α c (u + 1) h).2 := by
  by_cases hE : ∃ v, s ≤ v ∧ v ≤ u ∧ (LastPhase r α c b l f v ∨ LastPhase r α c b l g v)
  · exact .inl hE
  right
  have hF0 := SevenLevels.framed_run hr hn hF
  obtain ⟨e, he⟩ := SevenLateLooks.cells_run hδ hr hn h2 hF0
  have hO := not_out hδ hr hn h2 hF h0 hB hl hf hh hN
  have hO' := not_out hδ hr hn h2 hF h0 hB hl hg hh hN
  have low : ∀ v, s ≤ v → v ≤ u → _ := fun v v1 v2 => low_own hδ hr hn h2 hF0 h0 he hl hf ho hin hlow v v1
    (fun u' _ h2 => (hB u' (by omega)).2) (fun u' h1 h2 h3 => hE ⟨u', h1, by omega, .inl h3⟩) fun u' h1 h2 => hO u' h1 (h2.trans v2)
  have low' : ∀ v, s ≤ v → v ≤ u → _ := fun v v1 v2 => low_own hδ hr hn h2 hF0 h0 he hl hg hgo hin hlow' v v1
    (fun u' _ h2 => (hB u' (by omega)).2) (fun u' h1 h2 h3 => hE ⟨u', h1, by omega, .inr h3⟩) fun u' h1 h2 => hO' u' h1 (h2.trans v2)
  obtain ⟨i1, i2, -⟩ := pair_run hδ hr hn h2 hF0 h0 he hl hfg hf ho hg hgo (.inl (.inl hlB)) hfB hgB u hsu
    (fun v v1 v2 => ⟨(low v v1 v2.le).1, low' v v1 v2.le⟩)
    fun v v1 v2 => ⟨(hB v (by omega)).2, fun h3 => hE ⟨v, v1, v2.le, .inl h3⟩, fun h3 => hE ⟨v, v1, v2.le, .inr h3⟩⟩
  have k1 : (1 : ℝ) ≤ (palette w.1.col).card := by
    exact_mod_cast le_trans (rk_pos (mem_palette w.1.col f)) (rk_le _ _)
  have i1 : Held e w.1.col b B (plc r α c u l) (tgt r α c u l) :=
    i1.elim (fun h => h.mono (by linarith)) fun ⟨Ξ, a1, a2, _⟩ => .inr ⟨Ξ, a1, a2⟩
  have hf' := SevenSpan.inner_same hn (he s) (he u) hf
  exact (new_floor hδ hr hn h2 hF0 h0 he (fun ho => h0 ((base_odd ho).1 hl.1)) (hB u u.lt_succ_self).2
    (SevenSpan.lead_same hn (he s) (he u) hl) hf' (by rw [col_of (he u) hf', ← col_of (he s) hf]; exact ho)
    (low u hsu le_rfl).1 i1 i2 (fun h3 => hE ⟨u, hsu, le_rfl, .inl h3⟩) hh hN).1

/-- **`SevenSecondRound.no_deep` across calls of `f`.**  At `s` the follower `f` rests on its row under `Ξ₀` and is low for the
leader `l` of its half.  Up to `t` a last phase has touched the pair, or `f` was called for a rank larger than its own; or every
follower, `f` included, still has the target of the time `s` or one that is at most `rk f + 1/4` below the last row under `Ξ₀`. -/
theorem no_deep_calls (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (h0 : b ≠ 0) {Ξ₀ : ℝ} (hst : s ≤ t) (hB : SevenLevels.Before r α c t)
    (hl : Leads (plc r α c s) b l) (hin : offs b (plc r α c s l).1 ≤ 0) (hf : Inner w.1.n (plc r α c s f).1)
    (ho : Own b (plc r α c s f).1) (hlow : Low (plc r α c s) (tgt r α c s) f l) (hrest : tgt r α c s f = plc r α c s f)
    (hrow : (plc r α c s f).2 = row Ξ₀ (rk (palette w.1.col) (w.1.col f))) :
    (∃ v, s ≤ v ∧ v < t ∧ (LastPhase r α c b l f v ∨ TooLow r α c b l f v)) ∨
      ∀ h, Inner w.1.n (plc r α c s h).1 → tgt r α c t h = tgt r α c s h ∨
        row Ξ₀ (palette w.1.col).card - (rk (palette w.1.col) (w.1.col f) + 1 / 4) ≤ (tgt r α c t h).2 := by
  by_cases hE : ∃ v, s ≤ v ∧ v < t ∧ (LastPhase r α c b l f v ∨ TooLow r α c b l f v)
  · exact .inl hE
  refine .inr fun h hh => SevenSecondRound.old_or t hst fun u u1 u2 hN => ?_
  obtain ⟨e, he⟩ := SevenLateLooks.cells_run hδ hr hn h2 (SevenLevels.framed_run hr hn hF)
  have r1 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f) := by exact_mod_cast rk_pos (mem_palette _ f)
  have a := (low_floor (B := (plc r α c s f).2 + 3 / 4) hδ hr hn h2 hF h0 u1 (fun v hv => hB v (by omega)) hl hin hf ho hlow
    ⟨hlow.2.1.le, hlow.2.2.le⟩ (by rw [hrest]; unfold row; linarith) (SevenSpan.inner_same hn (he s) (he u) hh) hN).resolve_left
    fun ⟨v, v1, v2, h3⟩ => hE ⟨v, v1, by omega, h3⟩
  rw [hrow] at a
  unfold row at a ⊢
  linarith

/-- **Targets at a later time**, two low followers: every follower still has the target of the time `s`, or one that is at most
`1/2` below the last row under `B`, until a last phase touches one of the two pairs. -/
theorem two_low_targets (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (h0 : b ≠ 0) (hst : s ≤ t) (hB : SevenLevels.Before r α c t)
    (hl : Leads (plc r α c s) b l) (hin : offs b (plc r α c s l).1 ≤ 0) (hfg : g ≠ f) (hf : Inner w.1.n (plc r α c s f).1)
    (ho : Own b (plc r α c s f).1) (hlow : Low (plc r α c s) (tgt r α c s) f l) (hg : Inner w.1.n (plc r α c s g).1)
    (hgo : Own b (plc r α c s g).1) (hlow' : Low (plc r α c s) (tgt r α c s) g l)
    (hlB : B + (palette w.1.col).card - 1 ≤ (plc r α c s l).2 ∧ B + (palette w.1.col).card - 1 ≤ (tgt r α c s l).2)
    (hfB : row B (rk (palette w.1.col) (w.1.col f)) ≤ (tgt r α c s f).2)
    (hgB : row B (rk (palette w.1.col) (w.1.col g)) ≤ (tgt r α c s g).2) :
    (∃ v, s ≤ v ∧ v < t ∧ (LastPhase r α c b l f v ∨ LastPhase r α c b l g v)) ∨
      ∀ h, Inner w.1.n (plc r α c s h).1 → tgt r α c t h = tgt r α c s h ∨
        row B (palette w.1.col).card - 1 / 2 ≤ (tgt r α c t h).2 := by
  by_cases hE : ∃ v, s ≤ v ∧ v < t ∧ (LastPhase r α c b l f v ∨ LastPhase r α c b l g v)
  · exact .inl hE
  refine .inr fun h hh => SevenSecondRound.old_or t hst fun u u1 u2 hN => ?_
  obtain ⟨e, he⟩ := SevenLateLooks.cells_run hδ hr hn h2 (SevenLevels.framed_run hr hn hF)
  exact (two_low_floor hδ hr hn h2 hF h0 u1 (fun v hv => hB v (by omega)) hl hin hfg hf ho hlow hg hgo hlow' hlB hfB hgB
    (SevenSpan.inner_same hn (he s) (he u) hh) hN).resolve_left fun ⟨v, v1, v2, h3⟩ => hE ⟨v, v1, by omega, h3⟩

end floors

end SevenRoundExits

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

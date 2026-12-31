module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyHuesSmall

/-!
# Even teams, `n = 8`, three or more colours: what ends the start after case C1, and the join for every palette

Our own seventh revision of the program for Theorem 2 of [Flocchini2025Separation] (two leaders and followers on a ring of base columns, all robots with colours, asynchronous scheduler).  This file continues `SevenLastManyHuesSmall`
(`EightLeft`: what is left for eight robots) and `SevenLastManyLeader` (two colours).

## Result

1. **The join** (`over_or_left_many`), every even `n ≥ 8`, any palette: from a rest the start is over in time, or `LeaderLeft`, or `EightLeft` **with three or more colours**.
2. **An extra condition that ends the start** (`over_of_held`).  `Held` at a time `s`: some leader rests on its base column at a height `X`; two followers are, with their targets, more than `1/4` under their rows for `X`; and some
   height `Y` separates two followers and their targets.  Then the start is over in `N + 4` epochs.  This needs no `EightLeft`: it holds for every even `n ≥ 5`, any palette and any place of the other leader.
3. **Together** (`over_or_never_held`, `start_never_held`): the start is over in time, or `LeaderLeft` or `EightLeft` with three or more colours holds **and** the state is never `Held`, at any time with `N + 4` epochs left.

So item (1) of the task, "from `EightLeft` with three or more colours the start is over in time", is proved only under the extra condition `Held` at some later time.  Without it the item is OPEN.

## The proof

* **A leader at the top blinds the others** (`top_blind`).  In places of a service or of a final phase under `Ξ` no leader is above `Ξ` (`top_le`).  So with a leader at `(β, X)` every level that a view fits has `X ≤ Ξ`.  A follower more
  than `1/4` under its row for `X` is then more than `1/4` under its row for `Ξ`, and it fits neither a service nor a final phase.  The colour that a robot guesses for itself plays no role, and that of the other leader neither.
* **Every follower stays** (`top_stay`, `foll_stay`).  A follower that looks does not know its own colour, but one of the two low followers is another robot.
* **The leader goes level outwards** (`lead_out`).  It has no sound view, there is no home line since two followers are at different heights, and a follower is more than `3/4` lower.
* **This lasts** (`both_next`): once the leader is strictly outside, no view at all is sound.  After one epoch the followers have reached their targets, after the next one the leader is outside, and `SevenLastHeld.outside_ends` ends the
  start in `N + 2` more epochs (`leaves_ends`).

## What is missing for `EightLeft`, by hand and by simulation, not in Lean

At the last step `t` of `EightLeft` three followers or more have old targets.  If a leader stands at `(β, X)` until two of them are more than `1/4` under their rows, the state is `Held` as soon as a height separates two followers.  The
scheduler can prevent this: `g`, a quarter off its row, calls one leader down, then the other leader is called, and both are under `X` before two old targets are under way.  From then on views with levels under `X` can be sound, and
followers can go down after the pending ones.  This case is not treated.  The other way to miss `Held` is that no height separates two followers.

Simulation: the scripted run of `SevenLastManyRoot.root_reached` for `n = 8` and three colours ends in C1 in 308 cases.  In 280 of them two followers have targets `1/2` or more under their rows and a height separates two followers and
their targets; in the other 28 this test fails.  The simulation says nothing about other runs, and it was not checked how often a leader stays at the top long enough.  This is evidence and no proof.

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Open* is `O : Opn`: Duo, `IsFrame`, and the start is not over up to `T`; so what has it is a step of a proof by contradiction.
*Low* is `hH : Low` (`H` bounds the heights of the leaders over the robots at time `0`).  *Sizes* are `hN : H + 6κ + 9 + 2δ/α ≤ Nδ/α` and `hJ : H + 8κ + 10 ≤ Jδ/α`, `κ` the number of colours.  *State* is `Leaves` (the leader is at
`(b', X)` and stays or goes level outwards, or it is outside with its target) and `Apart` (the two low followers and the separating height) at the time.

| Theorem | Hypotheses | Status |
|---|---|---|
| **`over_of_held`** | Duo, `hF : IsFrame`, Low, `hN`, `S : Held` at `s`, `N + 4` epochs from `s` | PROVED here, over time |
| **`over_or_left_many`** | Duo, `8 ≤ n`, `hF : IsFrame`, Low, Sizes, `K : RestRooted` at `s`, `statesEpochs` epochs | PROVED here, over time, from `over_or_left_eight` and `over_or_left_leader`; `LeaderLeft` and `EightLeft` are OPEN |
| **`over_or_never_held`** | the same with `N + 4` epochs more | PROVED here, over time; the second alternative is OPEN |
| **`start_never_held`** | Duo, `8 ≤ n`, `hF : IsFrame`, Low, Sizes, `W` (no leader outside at time `0`), as many epochs from `0` | PROVED here, over time; the second alternative is OPEN |
| `leaves_ends` | Open, Low, `hN`, State at `s`, `N + 4` epochs; the conclusion is `False` | PROVED here, over time |
| `both_next`, `foll_stay` | Open, `t ≤ T`, State at `t` | PROVED here, one event |
| `lead_out` | Open, `t ≤ T`, State at `t`, the leader looks at `t` | PROVED here, one event |
| `height_ev`, `mix_gt`, `mix_lt` | Duo and a kept target; numbers | PROVED here |
| `top_stay` | `tm : Team`, `n` even, a leader at `(β, X)`, two low followers, no waiting line, no home line, `hT : Turn` | PROVED here, one look |
| `top_blind`, `top_not_snd`, `top_le` | `tm : Team`, `n` even, a leader at `(β, X)` and one low follower seen with its colour; for `top_le` only a leader | PROVED here, one state |
| `card_ge`, `hues_le`, `Apart.no_home` | Duo; none; `Apart` | PROVED here |

`Held`, `Apart` and `Leaves` are definitions.  That an admitted run reaches `Held` is not shown in Lean.

## Not covered here

* **`EightLeft` with three or more colours when the state is never `Held`**: OPEN, see above.  So the statement "over in time or `LeaderLeft`" for every even `n ≥ 8` and any palette is **not** proved; for `n ≥ 10` it is
  `SevenLastManyHuesSmall.over_or_left_small`, for two colours `SevenLastManyLeader.over_or_left_leader`.
* **An admitted three-colour run that is never over**, item (3) of the task: none is given.
* `LeaderLeft`: nothing more is proved about it than that the state is never `Held`.
* Runs that start with a leader outside, or from a state that is not `RestRooted`; odd teams; even teams of 4 or 6 robots, but for `over_of_held`, which covers 6; and what comes after the start is over (`Over` is not separation).
* So neither the whole start of the program nor Theorem 2 for the revision is proved.  The printed program of the paper is not formalised here.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program), of which this is a revision.
-/

@[expose] public section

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

namespace SevenLastManyEight

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenReturns (offs_mix)
open SevenMixed (Duo Turn Snd out_not_snd)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le)
open SevenLastBadInside (Shown gate)
open SevenLastMono (out_stay)
open SevenLastOutsideOld (RestRooted)
open SevenLastManyStates (statesEpochs)
open SevenLastManyHues (huesEpochs)
open SevenLastManyLeader (LeaderLeft)
open SevenLastManyHuesSmall (EightLeft)

/-! ## 1. One state: a leader at the waiting line of `X`, and followers under their rows for `X` -/

section state

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col c : Fin n → Fin m} {e : Fin n ≃ Fin n} {f f₁ f₂ p q i : Fin n} {β v X Ξ ρ : ℝ} {z : ℝ × ℝ}

/-- In places of a service or of a final phase under `Ξ`, no leader is above `Ξ`. -/
theorem top_le (tm : Team x col e) (ho : ¬ Odd n) (hq : Leads x β q) (hc : ∀ j, c j ∈ palette col)
    (h : InService n (palette col) (Shown x c v) Ξ ∨ InFinal n (palette col) (Shown x c v) Ξ) : (x q).2 - v ≤ Ξ := by
  have hw : Wide (((x q).1, (x q).2 - v), c q).1.1 β := hq.2
  rcases h with h | h
  · exact SevenLastManyStates.reach_le tm ho hq.1 hc (h.2.2 β hq.1 _ (Shown.mem q) hw)
  rcases h.2 β hq.1 _ (Shown.mem q) hw with ⟨-, -, h1⟩ | h1 | ⟨-, -, h1, -⟩ | ⟨-, h1 | ⟨-, -, -, h1⟩⟩
  · have h1 : (x q).2 - v = Ξ - ((rk (palette col) (c q) : ℝ) + 1 / 2) := h1
    have : (0 : ℝ) ≤ rk (palette col) (c q) := Nat.cast_nonneg _
    linarith
  · exact le_of_eq (congrArg Prod.snd h1)
  · exact h1
  · exact SevenLastManyStates.reach_le tm ho hq.1 hc h1
  · exact h1

/-- **A leader at `(β, X)` and a follower more than `1/4` under its row for `X`, seen with its colour, fit no service and no final phase**, whatever the other colours are. -/
theorem top_blind (tm : Team x col e) (ho : ¬ Odd n) (hq : Leads x β q) (hx : x q = (β, X)) (hc : ∀ j, c j ∈ palette col)
    (hf : Foll n (x f).1) (cf : c f = col f) (low : (x f).2 < rowOf col X f - 1 / 4) :
    ¬ (InService n (palette col) (Shown x c v) Ξ ∨ InFinal n (palette col) (Shown x c v) Ξ) := by
  intro h
  have h1 := top_le tm ho hq hc h
  rw [hx] at h1
  simp only at h1
  have k0 : (0 : ℝ) ≤ rk (palette col) (col f) := Nat.cast_nonneg _
  have low : (x f).2 < X - ((rk (palette col) (col f) : ℝ) + 1 / 2) - 1 / 4 := low
  rcases h with h | h
  · rcases h.2.1 _ (Shown.mem f) hf with (h2 | h2) | ⟨-, -, -, ⟨h2, -⟩, -⟩
    · have h2 : (x f).2 - v = Ξ := h2
      linarith
    · have h2 : (x f).2 - v = Ξ - ((rk (palette col) (c f) : ℝ) + 1 / 2) := h2
      rw [cf] at h2; linarith
    · have h2 : Ξ - ((rk (palette col) (c f) : ℝ) + 1 / 2) < (x f).2 - v := h2
      rw [cf] at h2; linarith
  · have h2 : |(x f).2 - v - (Ξ - ((rk (palette col) (c f) : ℝ) + 1 / 2))| ≤ 1 / 4 := (h.1 _ (Shown.mem f) hf).1
    rw [cf] at h2
    linarith [(abs_le.1 h2).1]

/-- So no view of a robot other than `f` is sound. -/
theorem top_not_snd (tm : Team x col e) (ho : ¬ Odd n) (hq : Leads x β q) (hx : x q = (β, X)) (hf : Foll n (x f).1) (fp : f ≠ p)
    (low : (x f).2 < rowOf col X f - 1 / 4) : ¬ Snd col x p := by
  rintro ⟨a, ha, -, Ξ, h⟩
  have e1 : Shown x (fun j => if j = p then a else col j) 0 = Finset.univ.image fun j => (x j, if j = p then a else col j) := by
    unfold Shown; simp only [sub_zero]
  rw [← e1] at h
  refine top_blind tm ho hq hx (fun j => ?_) hf (ite_eq_right fp) low h
  show (if j = p then a else col j) ∈ _
  split_ifs
  · exact ha
  · exact Finset.mem_image_of_mem _ (Finset.mem_univ j)

/-- **With two such followers every follower that looks stays**: one of the two is not the robot that looks. -/
theorem top_stay (tm : Team x col e) (ho : ¬ Odd n) (hq : Leads x β q) (hx : x q = (β, X)) (h1 : Foll n (x f₁).1) (h2 : Foll n (x f₂).1) (ne : f₁ ≠ f₂)
    (l1 : (x f₁).2 < rowOf col X f₁ - 1 / 4) (l2 : (x f₂).2 < rowOf col X f₂ - 1 / 4) (hW : ¬ ∃ H, WaitX x H) (hH : ¬ ∃ H, HomeX x H)
    (hi : Foll n (x i).1) (hT : Turn col x i ρ z) : z = x i := by
  refine (gate tm hW hH hi hT).resolve_right ?_
  rintro ⟨c, hc, cf, Ξ, h⟩
  by_cases h3 : f₁ = i
  · exact top_blind tm ho hq hx hc h2 (cf f₂ (fun h4 => ne (h3.trans h4.symm)) h2) l2 h
  · exact top_blind tm ho hq hx hc h1 (cf f₁ h3 h1) l1 h

end state

/-! ## 2. Over time -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β H X Y : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f₁ f₂ i j : Fin w.1.n}
  {s t T N J : ℕ}

/-- The places and the targets of the followers: `f₁` and `f₂` more than `1/4` under their rows for `X`, `i` over the height `Y` and `j` under it. -/
structure Apart (r : SepERun (axesAt δ) program w.1 w.junk) (α c X Y : ℝ) (f₁ f₂ i j : Fin w.1.n) (t : ℕ) : Prop where
  ne : f₁ ≠ f₂
  foll₁ : Inner w.1.n (plc r α c t f₁).1
  foll₂ : Inner w.1.n (plc r α c t f₂).1
  folli : Inner w.1.n (plc r α c t i).1
  follj : Inner w.1.n (plc r α c t j).1
  low₁ : (plc r α c t f₁).2 < rowOf w.1.col X f₁ - 1 / 4 ∧ (tgt r α c t f₁).2 < rowOf w.1.col X f₁ - 1 / 4
  low₂ : (plc r α c t f₂).2 < rowOf w.1.col X f₂ - 1 / 4 ∧ (tgt r α c t f₂).2 < rowOf w.1.col X f₂ - 1 / 4
  above : Y < (plc r α c t i).2 ∧ Y < (tgt r α c t i).2
  beneath : (plc r α c t j).2 < Y ∧ (tgt r α c t j).2 < Y

/-- **The extra condition at `t`**: some leader rests on its base column at a height `X`, two followers are with their targets more than `1/4` under their rows for `X`, and some height separates two followers and their targets. -/
def Held (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop :=
  ∃ β p X Y f₁ f₂ i j, Leads (plc r α c t) β p ∧ plc r α c t p = (β, X) ∧ tgt r α c t p = plc r α c t p ∧ Apart r α c X Y f₁ f₂ i j t

/-- The leader is at `(b', X)` and stays or goes level outwards, or it is outside with its target. -/
def Leaves (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' X : ℝ) (l' : Fin w.1.n) (t : ℕ) : Prop :=
  (plc r α c t l' = (b', X) ∧ (tgt r α c t l' = (b', X) ∨ (0 < offs b' (tgt r α c t l').1 ∧ (tgt r α c t l').2 = X))) ∨
    (0 < offs b' (plc r α c t l').1 ∧ 0 < offs b' (tgt r α c t l').1)

theorem Apart.no_home (A : Apart r α c X Y f₁ f₂ i j t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨H', h, -⟩
  have h1 := h i A.folli
  have h2 := h j A.follj
  linarith [A.above.1, A.beneath.1]

/-- **While the leader leaves, every follower that looks stays.** -/
theorem foll_stay (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (L : Leaves r α c b' X l' t) (A : Apart r α c X Y f₁ f₂ i j t) {k : Fin w.1.n}
    (hk : Inner w.1.n (plc r α c t k).1) : tgt r α c (t + 1) k = tgt r α c t k := by
  have D := O.duo
  rcases D.one t k with ⟨-, -, -, -, e2⟩ | ⟨-, e0, -, hT⟩
  · exact e2
  rw [e0]
  rcases L with ⟨hx, -⟩ | ⟨h, -⟩
  swap
  · exact out_stay O ht hk hT (D.lead' t) h
  by_cases hl : 0 < offs b (plc r α c t l).1
  · exact out_stay O ht hk hT (D.lead t) hl
  have tm : Team (plc r α c t) w.1.col e := team_le D fun γ p hp => by
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact not_lt.1 hl
    · rw [hx, SevenOver.offs_self]
  exact top_stay tm D.even (D.lead' t) hx A.foll₁.foll A.foll₂.foll A.ne A.low₁.1 A.low₂.1 (O.no_wait ht) A.no_home hk.foll hT

/-- **A look of the leader sends it outside.** -/
theorem lead_out (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (L : Leaves r α c b' X l' t) (A : Apart r α c X Y f₁ f₂ i j t) (hl : r.Looks t l') :
    0 < offs b' (tgt r α c (t + 1) l').1 ∧ (plc r α c t l' = (b', X) → (tgt r α c (t + 1) l').2 = X) := by
  have D := O.duo
  obtain ⟨-, -, hT⟩ := D.look hl
  have f0 := O.no_leader A.foll₁
  by_cases h : 0 < offs b' (plc r α c t l').1
  · refine ⟨(lt_min (by norm_num) h).trans_le (D.bad_mono hl ⟨A.no_home, out_not_snd (D.lead' t) h D.b0' l'⟩).1, fun hx => ?_⟩
    rw [hx, SevenOver.offs_self] at h
    exact absurd h (lt_irrefl _)
  have hx : plc r α c t l' = (b', X) := by
    rcases L with ⟨hx, -⟩ | ⟨h', -⟩
    · exact hx
    · exact absurd h' h
  have o0 : offs b' (plc r α c t l').1 = 0 := by rw [hx]; exact SevenOver.offs_self b'
  have hS : ¬ Snd w.1.col (plc r α c t) l' := by
    by_cases hl : 0 < offs b (plc r α c t l).1
    · exact out_not_snd (D.lead t) hl D.b0 l'
    have tm : Team (plc r α c t) w.1.col e := team_le D fun γ p hp => by
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact not_lt.1 hl
      · exact o0.le
    exact top_not_snd tm D.even (D.lead' t) hx A.foll₁.foll f0 A.low₁.1
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have k0 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col f₁) := by exact_mod_cast rk_pos (Finset.mem_image_of_mem _ (Finset.mem_univ f₁))
  have low : (plc r α c t f₁).2 < X - 7 / 4 := by
    have h1 : (plc r α c t f₁).2 < X - ((rk (palette w.1.col) (w.1.col f₁) : ℝ) + 1 / 2) - 1 / 4 := A.low₁.1
    linarith
  have hX : (plc r α c t l').2 = X := by rw [hx]
  have level : (tgt r α c (t + 1) l').2 = X := by
    obtain ⟨W, ⟨-, hm⟩, h1⟩ := SevenLooseHalves.break_in D.n5 (D.lead' t) D.b0' hT (by rw [o0]; norm_num) A.no_home (O.no_wait ht) hS
    have := hm f₁ A.foll₁
    rcases h1 with h1 | ⟨h1, -⟩ | ⟨-, -, h1⟩
    · linarith
    · rw [h1, hX]
    · linarith
  refine ⟨?_, fun _ => level⟩
  have hρ := D.step_pos
  rcases SevenMixed.rule_lead D.n5 (D.cells t) (D.lead' t) D.b0' hT with ⟨H', hH, -⟩ | ⟨hW, -⟩ | ⟨h1, -⟩ | ⟨-, -, W, -, hm, t', γ, g0, g1, hz, hd, hG⟩
  · exact absurd ⟨H', hH⟩ A.no_home
  · exact absurd hW (O.no_wait ht)
  · exact absurd h1 hS
  have := hm f₁ A.foll₁
  rcases SevenMixed.goes_far D.b0' hρ hG g0 g1 o0.le hz hd with ⟨h1, -⟩ | ⟨-, -, h1⟩ | ⟨-, h1⟩
  · linarith
  · rw [o0, hX, level] at h1; linarith
  · linarith

theorem mix_gt {u v y γ : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 1) (h1 : y < u) (h2 : y < v) : y < u + γ * (v - u) := by
  rcases g1.eq_or_lt with rfl | g1
  · linarith
  · nlinarith [mul_nonneg g0 (sub_pos.2 h2).le, mul_pos (sub_pos.2 g1) (sub_pos.2 h1)]

theorem mix_lt {u v y γ : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 1) (h1 : u < y) (h2 : v < y) : u + γ * (v - u) < y := by
  have := mix_gt (u := -u) (v := -v) (y := -y) g0 g1 (by linarith) (by linarith)
  linarith

/-- The height of a follower after one event, if its target is kept. -/
theorem height_ev (D : Duo r α c e b b' l l') {k : Fin w.1.n} (P : ℝ → Prop) (mix : ∀ u v γ : ℝ, 0 ≤ γ → γ ≤ 1 → P u → P v → P (u + γ * (v - u)))
    (keep : tgt r α c (t + 1) k = tgt r α c t k) (h : P (plc r α c t k).2 ∧ P (tgt r α c t k).2) :
    P (plc r α c (t + 1) k).2 ∧ P (tgt r α c (t + 1) k).2 := by
  rw [keep]
  refine ⟨?_, h.2⟩
  rcases D.one t k with ⟨γ, g0, g1, e1, -⟩ | ⟨-, -, e1, -⟩
  · rw [e1]; exact mix _ _ γ g0 g1 h.1 h.2
  · rw [e1]; exact h.1

/-- **One event.** -/
theorem both_next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (L : Leaves r α c b' X l' t) (A : Apart r α c X Y f₁ f₂ i j t) :
    Leaves r α c b' X l' (t + 1) ∧ Apart r α c X Y f₁ f₂ i j (t + 1) := by
  have D := O.duo
  have keep : ∀ {k}, Inner w.1.n (plc r α c t k).1 → tgt r α c (t + 1) k = tgt r α c t k := fun hk => foll_stay O ht L A hk
  have lt : ∀ {k y}, Inner w.1.n (plc r α c t k).1 → (plc r α c t k).2 < y ∧ (tgt r α c t k).2 < y → (plc r α c (t + 1) k).2 < y ∧ (tgt r α c (t + 1) k).2 < y :=
    fun {k y} hk h => height_ev D (· < y) (fun _ _ _ g0 g1 h1 h2 => mix_lt g0 g1 h1 h2) (keep hk) h
  refine ⟨?_, A.ne, D.inner _ A.foll₁, D.inner _ A.foll₂, D.inner _ A.folli, D.inner _ A.follj, lt A.foll₁ A.low₁, lt A.foll₂ A.low₂,
    height_ev D (Y < ·) (fun _ _ _ g0 g1 h1 h2 => mix_gt g0 g1 h1 h2) (keep A.folli) A.above, lt A.follj A.beneath⟩
  rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
  · have e3 : offs b' (plc r α c (t + 1) l').1 = offs b' (plc r α c t l').1 + γ * (offs b' (tgt r α c t l').1 - offs b' (plc r α c t l').1) := by
      rw [e1]; exact offs_mix D.b0' _ _ _
    unfold Leaves
    rw [e2]
    rcases L with ⟨hx, hy | ⟨hy, hh⟩⟩ | ⟨h1, h2⟩
    · refine .inl ⟨?_, .inl hy⟩
      rw [e1, hx, hy]; exact mix_self _ _
    · rcases g0.eq_or_lt with rfl | g0
      · refine .inl ⟨?_, .inr ⟨hy, hh⟩⟩
        rw [e1, hx]; unfold partWay; simp
      · refine .inr ⟨?_, hy⟩
        rw [e3, hx]
        show 0 < offs b' b' + γ * (_ - offs b' b')
        rw [SevenOver.offs_self, zero_add, sub_zero]
        exact mul_pos g0 hy
    · exact .inr ⟨by rw [e3]; exact mix_gt g0 g1 h1 h2, h2⟩
  · obtain ⟨h1, h2⟩ := lead_out O ht L A hl
    unfold Leaves
    rw [e1]
    rcases L with ⟨hx, -⟩ | ⟨h, -⟩
    · exact .inl ⟨hx, .inr ⟨h1, h2 hx⟩⟩
    · exact .inr ⟨h, h1⟩

/-- **From a state in which the leader leaves, the start does not stay open for `N + 4` epochs.** -/
theorem leaves_ends (O : Opn r α c e b b' l l' T) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (L : Leaves r α c b' X l' s) (A : Apart r α c X Y f₁ f₂ i j s) (hE : r.EpochsBetween (N + 2 + 1 + 1) s T) : False := by
  have D := O.duo
  obtain ⟨u, E₁, u', E₂, E₃⟩ := hE
  have t2 := epochs_le E₃
  have t1 : u ≤ u' := E₂.1
  have run : ∀ t, s ≤ t → t ≤ T → Leaves r α c b' X l' t ∧ Apart r α c X Y f₁ f₂ i j t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨L, A⟩
    | succ t ht ih => intro hT; obtain ⟨h1, h2⟩ := ih (by omega); exact both_next O (by omega) h1 h2
  -- a follower that has reached its target rests for ever
  have rest : ∀ {k}, Inner w.1.n (plc r α c s k).1 → ∀ t, u ≤ t → t ≤ T → tgt r α c t k = plc r α c t k := by
    intro k hk
    obtain ⟨v, v1, v2, -, v4, v5⟩ := SevenLooseCut.next_look D E₁ k
    have key : ∀ t, v ≤ t → t ≤ T → tgt r α c t k = plc r α c t k := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact fun _ => by rw [v4, v5]
      | succ t ht ih =>
        intro hT
        have h1 := ih (by omega)
        obtain ⟨h2, h3⟩ := run t (by omega) (by omega)
        rw [foll_stay O (by omega) h2 h3 (D.inner t hk), h1]
        rcases D.one t k with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
        · rw [e1, h1]; exact (mix_self _ _).symm
        · rw [e1]
    exact fun t h1 h2 => key t (by omega) h2
  -- the leader has a target outside from its first look on
  have out : 0 < offs b' (tgt r α c u l').1 := by
    obtain ⟨v, v1, v2, v3, -, -⟩ := SevenLooseCut.next_look D E₁ l'
    have key : ∀ t, v + 1 ≤ t → t ≤ T → 0 < offs b' (tgt r α c t l').1 := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => intro hT; obtain ⟨h1, h2⟩ := run v v1 (by omega); exact (lead_out O (by omega) h1 h2 v3).1
      | succ t ht ih =>
        intro hT
        rcases D.one t l' with ⟨-, -, -, -, e2⟩ | ⟨hl, -⟩
        · rw [e2]; exact ih (by omega)
        · obtain ⟨h1, h2⟩ := run t (by omega) (by omega); exact (lead_out O (by omega) h1 h2 hl).1
    exact key u (by omega) (by omega)
  obtain ⟨v, v1, v2, -, v4, v5⟩ := SevenLooseCut.next_look D E₂ l'
  have sv : s ≤ v := E₁.1.trans v1
  have A' := (run v sv (by omega)).2
  exact SevenLastHeld.outside_ends O hH hN (s := v) (f := i) (f' := j) ⟨by rw [v4]; exact out, by rw [v5]; exact out⟩ A'.folli A'.follj
    (rest A.folli v v1 (by omega)) (rest A.follj v v1 (by omega)) (ne_of_gt (A'.beneath.1.trans A'.above.1)) (epochs_earlier v2.le E₃)

/-- **From `Held` the start is over in time**: every even `n ≥ 5`, any number of colours, any place of the other leader. -/
theorem over_of_held (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (S : Held r α c s) (hE : r.EpochsBetween (N + 4) s T) : ∃ u ≤ T, Over r α c u := by
  by_contra hO
  push Not at hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  obtain ⟨β, p, X, Y, f₁, f₂, i, j, hp, hx, hy, A⟩ := S
  have L : Leaves r α c β X p s := .inl ⟨hx, .inl (hy.trans hx)⟩
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact leaves_ends O.symm hH.symm hN L A hE
  · exact leaves_ends O hH hN L A hE

/-! ## 3. Any number of colours, every even `n ≥ 8` -/

/-- The team has at least two colours. -/
theorem card_ge (D : Duo r α c e b b' l l') : 2 ≤ (palette w.1.col).card := by
  obtain ⟨i, j, h⟩ := D.two
  exact Finset.one_lt_card.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ i), _, Finset.mem_image_of_mem _ (Finset.mem_univ j), h⟩

theorem hues_le (n κ : ℕ) (ρ H : ℝ) (J N S : ℕ) : huesEpochs n κ ρ H J N S ≤ statesEpochs n κ ρ H J N S := by
  unfold huesEpochs statesEpochs; omega

/-- **From a rest, every even `n ≥ 8`, any number of colours: over in time, or `LeaderLeft`, or `EightLeft` with three or more colours.** -/
theorem over_or_left_many (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ LeaderLeft r α c s T ∨ (3 ≤ (palette w.1.col).card ∧ EightLeft r α c l l' s T) := by
  rcases (card_ge D).eq_or_lt with h | h
  · exact (SevenLastManyLeader.over_or_left_leader D n8 hF hH hN hJ h.symm K hE).imp_right .inl
  · exact (SevenLastManyHuesSmall.over_or_left_eight D n8 hF hH hN hJ K (epochs_fewer hE (hues_le ..))).imp_right (.imp_right fun h1 => ⟨h, h1⟩)

/-- **The same, `N + 4` epochs later**: over in time, or one of the two alternatives, and at no time with `N + 4` epochs before `T` is the state `Held`. -/
theorem over_or_never_held (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + (N + 4)) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ((∀ τ, r.EpochsBetween (N + 4) τ T → ¬ Held r α c τ) ∧
      ∃ T', r.EpochsBetween (N + 4) T' T ∧ (LeaderLeft r α c s T' ∨ (3 ≤ (palette w.1.col).card ∧ EightLeft r α c l l' s T'))) := by
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  refine .inr ⟨fun τ h1 h2 => hO (over_of_held D hF hH hN h2 h1), ?_⟩
  obtain ⟨T', h1, h2⟩ := epochs_add _ hE
  refine ⟨T', h2, (over_or_left_many D n8 hF hH hN hJ K h1).resolve_left ?_⟩
  rintro ⟨u, h3, h4⟩
  exact hO ⟨u, h3.trans (epochs_le h2), h4⟩

/-- **From the start of a run** in a frame with no leader outside. -/
theorem start_never_held (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0)
    (hE : r.EpochsBetween (statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) + (N + 4)) 0 T) :
    (∃ u ≤ T, Over r α c u) ∨ ((∀ τ, r.EpochsBetween (N + 4) τ T → ¬ Held r α c τ) ∧
      ∃ T', r.EpochsBetween (N + 4) T' T ∧ (LeaderLeft r α c 0 T' ∨ (3 ≤ (palette w.1.col).card ∧ EightLeft r α c l l' 0 T'))) := by
  have left := over_or_never_held D n8 hF hH hN hJ (SevenLastOutsideOld.restRooted_rest D (by omega) (by unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 hF).2]) W) (T := T)
  generalize statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L at hE left
  exact left hE

end runs

end SevenLastManyEight

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

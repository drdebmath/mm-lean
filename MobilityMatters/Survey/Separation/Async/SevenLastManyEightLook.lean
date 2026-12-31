module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyEightCommon


/-!
# Even teams, C1 with three or more colours: the first look before the landing at the common height

Hub task 7828, after 7819 (`SevenLastManyEightCommon.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous
scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: for one pattern of colours (`Cast`) and with the followers on their way to one height `H`
(`Sinks`), the start is over in time, or some later state is `Aligned`.  `Aligned` is defined below and is NOT excluded.  That a run from `EightLeft` reaches `Cast` and `Sinks` is NOT proved.**

## The state

* **`Cast`**: both leaders have the last colour `a` (the highest rank), at least two followers have it too, and the other followers have at least two colours, all of lower rank.
* **`Sides`**: no leader is, or goes, strictly inside its base column.
* **`Early`** at `H`: every follower of another colour heads for `H`, from `H` or above, and from at most its row for the level whose row of `a` is `H`; the followers of the colour `a` are, with their targets, at most `1/4` above `H`, and
  not more than `1/4` lower than the rows of the others allow.
* **`Late`** at `H`: one follower `u` of another colour has taken `a` for its own; `u` is from `1` under `H` to `1/4` above it, and the others go on to `H`.
* **`Sinks`** is `Early` or `Late`.  Nothing is asked of the two halves: a half with followers of one colour only is allowed (item 3 of the task, inside `Cast`; there is no separate theorem for it).

## Which level is read, and does it sink more than once?

Let `ρ` be the height of the row of `a` for the level that is read.  In Lean:

* Only a follower that takes the colour `a` for its own changes its height (`foll_ev`).  In `Early` its level has `H - lag g ≤ ρ ≤ H` for every other follower `g` of another colour, `lag g` being the difference of the ranks (`Early.band`).
* If a follower of another colour does so, the state becomes `Late`, and the others had sunk by at most `1/4` (`Early.next`).  From then on nobody but `u` does so (`Late.none`), with `H - 3/4 ≤ ρ ≤ H - σ` (`Late.band`).
* After the landing of the others (`Down`) nobody does so (`Down.none`).

By hand, with no theorem: while the others are still in flight the level can sink more than once, since the followers of the colour `a` can follow it down in steps of at most `1/4`.  It is held by the bounds above.

## The proof of `over_or_aligned`

`Sinks` and `Sides` last while no state is `Aligned` (`Early.next`, `Late.next`, `side_ev`): a leader's good view is a final phase (`Sinks.final`), and that sends it to its base column.  After one epoch the others have landed (`lands`,
`Down`).  Then no follower changes its height, and no leader has a good view (`Down.not_snd`), as two followers of different colours are too close for a final phase (`final_apart`).  After a second epoch all followers rest, and
`SevenLastAloneAfter.dark_over` ends the start.

**`Aligned`, the residual**: all followers are at one height `Ξ`, every leader is on its home line to `Ξ` (on the base column at `Ξ`, or at most `2/5` outside it), and some robot still has another target.  With all robots at rest the start is
over (`no_home`).  In `Sinks` the height has `H ≤ Ξ ≤ H + 1/4` (`Sinks.height`).

**Simulation, evidence and no proof** (exact arithmetic, rules of the revision, `n = 8`, two runs, at most 6 CPU-minutes together).  Of the 308 sampled C1 states with three colours 28 satisfy `Cast`, `Sides` and `Early`; of 5944 with four colours, 72.
All 198581 and 73608 random continuations from them got over, in at most 9 epochs; in 12828 and 4704 of them a follower of another colour than `a` left its way to `H`.  No `Aligned` state occurred.

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Open* is `O : Opn`: Duo, `IsFrame`, and the start is not over up to `T`; so what has it is a step of a proof by contradiction.
*Low* is `hH : Low` (`Hₗ` bounds the heights of the leaders over the robots at time `0`).  *Sizes* are `hN : Hₗ + 6κ + 9 + 2δ/α ≤ Nδ/α` and `hJ : Hₗ + 8κ + 10 ≤ Jδ/α`.  *Cast* is `C`, *Sides* is `S`, *no residual* is `A : ¬ Aligned` at `t`.

| Theorem | Hypotheses | Status |
|---|---|---|
| **`over_or_aligned`** | Duo, `hF : IsFrame`, Low, Sizes, Cast, Sides at `s`, `F : Sinks` at `s`, `1 + restEpochs` epochs | PROVED here, over time: over, or some state is `Aligned` |
| **`over_or_never_sinks`** | Duo, `8 ≤ n`, `hF : IsFrame`, Low, Sizes, `K : RestRooted` at `s`, `statesEpochs + (1 + restEpochs)` epochs | PROVED here, over time, from `over_or_never_common`; `LeaderLeft` and `EightLeft` are OPEN |
| `Early.next`, `Late.next` | Open, `t ≤ T`, Cast, Sides, `F : Early` or `F : Late` | PROVED here, one event |
| `foll_ev` | Open, `t ≤ T`, Cast, Sides, `hi` (a follower) | PROVED here, one event |
| `side_ev` | Open, `t ≤ T`, Cast, Sides, `F : Sinks`, no residual | PROVED here, one event |
| `Down.next`; `Down.keep` | Open, `t ≤ T`, Cast, Sides, `F : Down`; for `keep` also `hi` (a follower) | PROVED here, one event |
| `Down.not_snd` | Open, `t ≤ T`, Cast, Sides, `F : Down`, no residual, `hp` (the robot is a leader) | PROVED here, one state |
| `Sinks.final` | Open, `t ≤ T`, Cast, Sides, `F : Sinks`, no residual, `hp` (a leader), `hS` (its good view) | PROVED here, one state |
| `no_home` | Open, `t ≤ T`, no residual | PROVED here, one state |
| `Early.band`, `Late.band`, `Late.none` | Duo, Cast, `F : Early` or `F : Late`, `V : Takes` (a follower takes `a` for its own) | PROVED here, one state |
| `Down.none` | Duo, Cast, `F : Down`, `hi` (a follower) | PROVED here, one state |
| `Takes.foe`, `Takes.kin` | Duo, `V : Takes`, another follower: `hg`, `gi` (of another colour than `a`; also Cast) or `hh`, `hi` (of the colour `a`) | PROVED here, one state |
| `Sinks.level` | Cast, `F : Sinks`, `hex` (a follower at `Ξ`), `all` (every follower at `Ξ` or on its row under `Ξ`) | PROVED here, one state |
| `Sinks.height` | Cast, `F : Sinks`, `all` (all followers at `Ξ`) | PROVED here, one state |
| `lands` | Duo, `E` (an epoch), `h` (the target of `i` keeps the height `y`) | PROVED here, over time |
| `look_kin` | `tm : Team`, `n` even, `hi` (a follower), `hT` (its look), `home` (leaders on their base columns), `hl` (leaders have the colour `a`) | PROVED here, one look |
| `lead_view` | `tm : Team`, `n` even, `hp` (a leader), `side` (no leader strictly inside), `hS` (its good view) | PROVED here, one view |
| `foe_row`, `kin_row` | `V : Views`, `fi`, `hf` (another follower), `hc` (its colour is not `a`, or is `a`); for `foe_row` also `hl` (leaders have the colour `a`) | PROVED here, one view |
| `final_apart` | `hF : InFinal`, `fp`, `gp`, `hf`, `hg` (two followers, not the robot that looks), `ne` (different colours) | PROVED here, one view |
| `Cast.lag_ge`, `Cast.foe`, `Cast.kin'`, `Cast.leads`, `Cast.symm`, `Sides.symm`, `Down.sinks`, `Foe.ne` | the state itself; for `lag_ge` also `hg : Foe`; for `leads` also Duo; `Foe.ne` has `Foe` and `Kin` | PROVED here |
| `mix_ge`, `mix_le` | `0 ≤ γ ≤ 1` and the bound at both ends | PROVED here |
| `lag`, `Foe`, `Kin`, `Cast`, `Sides`, `Early`, `Late`, `Takes`, `Sinks`, `Aligned`, `Down` | | DEFINED |
| No state after `Sinks` is `Aligned`, or the start is over in time after such a state | | OPEN |
| From `EightLeft` with three or more colours `Cast` with `Sides` and `Sinks`, or `Common`, or one of the four states of task 7812 is reached in time | | OPEN |

No run that reaches `Sinks` is given in Lean.

## Not covered here

* **`Aligned`**: it is neither excluded nor shown to lead to the end of the start.
* **Colours outside `Cast`**: leaders of different colours, or of a colour that is not the last; fewer than two followers of the colour of the leaders; other followers of one colour only.
* **Positions outside `Sinks` or `Sides`**: a follower of another colour that starts above its row or under `H`, or has another target than `H` (but for the one follower `u` of `Late`); a leader strictly inside its base column.
* **That `EightLeft` with three or more colours leads to `Cast` with `Sides` and `Sinks`, to `Common`, or to one of the four states** (item 4 of the task), and so the join without alternatives.
* `LeaderLeft`; starts that are not `RestRooted`.
* An admitted run with three colours that is never over: none was found and none is claimed.
* Odd teams; for `n = 4` and `n = 6` only `over_or_aligned` applies, the join needs `n ≥ 8`; what happens after the start is over.
* The printed program.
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

namespace SevenLastManyEightLook

open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenReturns (offs_mix)
open SevenMixed (Duo Turn Snd)
open SevenLooseBreak (Low Opn)
open SevenLoosePending (team_le)
open SevenLastBadInside (Shown)
open SevenLastMono (out_stay)
open SevenLastManyEightRest (restEpochs)
open SevenLastManyEightCommon (mem_pal no_final lead_in_service foll_in_service)
open SevenLastAloneAfter (darkEpochs dark_over)
open SevenLastFalls (Views look_read)

/-! ## 1. One view -/

section state

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {f i p : Fin n} {a a' : Fin m} {β Ξ X ρ : ℝ} {z : ℝ × ℝ}

theorem mix_ge {A y t γ : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 1) (h : A ≤ y) (h' : A ≤ t) : A ≤ y + γ * (t - y) := by
  nlinarith [mul_nonneg g0 (sub_nonneg.2 h'), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h)]

theorem mix_le {A y t γ : ℝ} (g0 : 0 ≤ γ) (g1 : γ ≤ 1) (h : y ≤ A) (h' : t ≤ A) : y + γ * (t - y) ≤ A := by
  nlinarith [mul_nonneg g0 (sub_nonneg.2 h'), mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h)]

/-- How many rows the colour of `g` is above the row of the colour `a`. -/
def lag (col : Fin n → Fin m) (a : Fin m) (g : Fin n) : ℝ := (rk (palette col) a : ℝ) - rk (palette col) (col g)

/-- If both leaders have the colour `a`, a view shows a follower of another colour exactly on its row. -/
theorem foe_row (V : Views col x i a' X) (hl : ∀ β p, Leads x β p → col p = a) (fi : f ≠ i) (hf : Foll n (x f).1) (hc : col f ≠ a) :
    row X (rk (palette col) a) = (x f).2 - lag col a f := by
  have h0 : gap col x X f = 0 := by
    by_contra h0
    obtain ⟨β, p, hp, h1, -⟩ := (V.others f fi hf).2 h0
    exact hc (h1.symm.trans (hl β p hp))
  rw [SevenLastFalls.gap_eq] at h0
  unfold row lag; linarith

/-- A follower of the colour `a` is shown at most `1/4` off its row. -/
theorem kin_row (V : Views col x i a' X) (fi : f ≠ i) (hf : Foll n (x f).1) (hc : col f = a) : |(x f).2 - row X (rk (palette col) a)| ≤ 1 / 4 := by
  have h0 := (V.others f fi hf).1
  rw [SevenLastFalls.gap_eq, hc] at h0
  rwa [show (x f).2 - row X (rk (palette col) a) = (x f).2 + rk (palette col) a + 1 / 2 - X by unfold row; ring]

/-- **Only a follower that takes the colour of the leaders for its own changes its height.** -/
theorem look_kin (tm : Team x col e) (ho : ¬ Odd n) (hi : Foll n (x i).1) (hT : Turn col x i ρ z) (home : ∀ b l, Leads x b l → (x l).1 = b)
    (hl : ∀ β p, Leads x β p → col p = a) :
    z.2 = (x i).2 ∨ ∃ X, Views col x i a X ∧ ∃ γ s : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ z.2 = (x i).2 + γ * (row X (rk (palette col) a) + s - (x i).2) ∧ |s| ≤ 1 / 4 := by
  rcases look_read tm ho hi hT home with rfl | ⟨a', X, V, γ, s, g0, g1, hz, hs, hs'⟩
  · exact .inl rfl
  by_cases ha : a' = a
  · subst ha; exact .inr ⟨X, V, γ, s, g0, g1, hz, hs⟩
  refine .inl ?_
  have s0 : s = 0 := by
    by_contra h0
    obtain ⟨β, p, hp, h1, -⟩ := hs' h0
    exact ha (h1.symm.trans (hl β p hp))
  have o0 : (x i).2 - row X (rk (palette col) a') = 0 := by
    by_contra h0
    obtain ⟨β, p, hp, h1, -⟩ := V.own.2 h0
    exact ha (h1.symm.trans (hl β p hp))
  rw [hz, s0, show row X (rk (palette col) a') = (x i).2 by linarith]; ring

/-- **A good view of a leader**, no leader strictly inside: a final phase, or a service in which every leader is at the level. -/
theorem lead_view (tm : Team x col e) (ho : ¬ Odd n) (hp : Leads x ρ p) (side : ∀ β q, Leads x β q → 0 ≤ offs β (x q).1) (hS : Snd col x p) :
    ∃ a ∈ palette col, ∃ Ξ, InFinal n (palette col) (SevenSeenInside.seenBy col x p a) Ξ ∨
      ((∀ β q, Leads x β q → x q = (β, Ξ)) ∧ (∃ f, f ≠ p ∧ Foll n (x f).1 ∧ (x f).2 = Ξ) ∧
        ∀ f, f ≠ p → Foll n (x f).1 → (x f).2 = Ξ ∨ (x f).2 = Ξ - ((rk (palette col) (col f) : ℝ) + 1 / 2)) := by
  obtain ⟨a, ha, -, Ξ, h | h⟩ := hS
  swap
  · exact ⟨a, ha, Ξ, .inl h⟩
  refine ⟨a, ha, Ξ, ?_⟩
  obtain ⟨cc, hcc⟩ : ∃ cc : Fin n → Fin m, cc = fun j => if j = p then a else col j := ⟨_, rfl⟩
  have hc : ∀ j, cc j ∈ palette col := fun j => by
    rw [hcc]; show (if j = p then a else col j) ∈ _
    split_ifs
    · exact ha
    · exact mem_pal col j
  have cf : ∀ f, f ≠ p → cc f = col f := fun f hf => by rw [hcc]; exact ite_eq_right hf
  have e1 : Shown x cc 0 = SevenSeenInside.seenBy col x p a := by
    rw [hcc]; unfold Shown SevenSeenInside.seenBy; simp only [sub_zero]
  have h : InService n (palette col) (SevenSeenInside.seenBy col x p a) Ξ := h
  rw [← e1] at h ⊢
  have L : ∀ β q, Leads x β q → x q = (β, Ξ) := fun β q hq => by
    have := lead_in_service tm ho hq (side β q hq) hc h
    rwa [add_zero] at this
  have F : ∀ f, Foll n (x f).1 → (x f).2 = Ξ ∨ (x f).2 = Ξ - ((rk (palette col) (cc f) : ℝ) + 1 / 2) := fun f hf => by
    have := foll_in_service tm ho side hc hf h
    rwa [add_zero] at this
  by_cases hex : ∃ f, f ≠ p ∧ Foll n (x f).1 ∧ (x f).2 = Ξ
  · exact .inr ⟨L, hex, fun f fp hf => by rw [← cf f fp]; exact F f hf⟩
  refine .inl ⟨fun q hq hf => ?_, fun β hβ q hq hw => ?_⟩
  · obtain ⟨j, rfl⟩ := Shown.ex hq
    have o : off (palette col) Ξ (((x j).1, (x j).2 - 0), cc j) = 0 := by
      have h1 : (x j).2 = Ξ - ((rk (palette col) (cc j) : ℝ) + 1 / 2) := by
        refine (F j hf).resolve_left fun h1 => ?_
        exact hex ⟨j, fun h' => tm.not_foll hp (h' ▸ hf), hf, h1⟩
      show (x j).2 - 0 - (Ξ - ((rk (palette col) (cc j) : ℝ) + 1 / 2)) = 0
      linarith
    exact ⟨by rw [o, abs_zero]; norm_num, fun h => absurd o h⟩
  · obtain ⟨j, rfl⟩ := Shown.ex hq
    refine .inr (.inl ?_)
    show ((x j).1, (x j).2 - 0) = (β, Ξ)
    rw [sub_zero]; exact L β j ⟨hβ, hw⟩

/-- In a final view of a leader two followers of different colours, one shown `d` rows above the other, are at least `d - 1/4` apart. -/
theorem final_apart {g : Fin n} (hF : InFinal n (palette col) (SevenSeenInside.seenBy col x p a') Ξ) (fp : f ≠ p) (gp : g ≠ p) (hf : Foll n (x f).1) (hg : Foll n (x g).1)
    (ne : col f ≠ col g) : (rk (palette col) (col g) : ℝ) - rk (palette col) (col f) - 1 / 4 ≤ (x f).2 - (x g).2 := by
  have mem : ∀ {k}, k ≠ p → (x k, col k) ∈ SevenSeenInside.seenBy col x p a' := fun {k} hk =>
    Finset.mem_image.2 ⟨k, Finset.mem_univ _, by simp only [hk, ite_false]⟩
  obtain ⟨f1, f2⟩ := hF.1 _ (mem fp) hf
  obtain ⟨g1, -⟩ := hF.1 _ (mem gp) hg
  have ef : off (palette col) Ξ (x f, col f) = (x f).2 - (Ξ - ((rk (palette col) (col f) : ℝ) + 1 / 2)) := rfl
  have eg : off (palette col) Ξ (x g, col g) = (x g).2 - (Ξ - ((rk (palette col) (col g) : ℝ) + 1 / 2)) := rfl
  have h1 := abs_le.1 f1
  have h2 := abs_le.1 g1
  by_cases h0 : off (palette col) Ξ (x f, col f) = 0
  · linarith [h2.2]
  by_cases h3 : off (palette col) Ξ (x g, col g) = 0
  · linarith [h1.1]
  · exact absurd ((f2 h0).1 _ (mem gp) hg h3).symm ne

end state

/-! ## 2. The state while the followers are on their way, and one event -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H Hₗ σ : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g h i k u : Fin w.1.n} {a : Fin w.1.m}
  {s t T N J k' : ℕ}

/-- `g` is a follower of another colour than `a`. -/
def Foe (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (a : Fin w.1.m) (g : Fin w.1.n) : Prop := Inner w.1.n (plc r α c 0 g).1 ∧ w.1.col g ≠ a

/-- `h` is a follower of the colour `a`. -/
def Kin (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (a : Fin w.1.m) (h : Fin w.1.n) : Prop := Inner w.1.n (plc r α c 0 h).1 ∧ w.1.col h = a

/-- **The colours**: both leaders have the last colour `a`, two followers have it too, and the other followers have at least two colours. -/
structure Cast (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (l l' : Fin w.1.n) (a : Fin w.1.m) : Prop where
  lead : w.1.col l = a ∧ w.1.col l' = a
  last : ∀ g, Foe r α c a g → rk (palette w.1.col) (w.1.col g) < rk (palette w.1.col) a
  kin : ∃ h h', (Kin r α c a h ∧ Kin r α c a h') ∧ h ≠ h'
  hues : ∃ f g, (Foe r α c a f ∧ Foe r α c a g) ∧ w.1.col f ≠ w.1.col g

theorem Cast.lag_ge (C : Cast r α c l l' a) (hg : Foe r α c a g) : 1 ≤ lag w.1.col a g := by
  have h1 : (rk (palette w.1.col) (w.1.col g) : ℝ) + 1 ≤ rk (palette w.1.col) a := by exact_mod_cast C.last g hg
  unfold lag; linarith

theorem Cast.foe (C : Cast r α c l l' a) (i : Fin w.1.n) : ∃ g, Foe r α c a g ∧ g ≠ i := by
  obtain ⟨f, g, ⟨hf, hg⟩, ne⟩ := C.hues
  by_cases h : f = i
  · exact ⟨g, hg, fun h' => ne (by rw [h, h'])⟩
  · exact ⟨f, hf, h⟩

theorem Cast.kin' (C : Cast r α c l l' a) (i : Fin w.1.n) : ∃ h, Kin r α c a h ∧ h ≠ i := by
  obtain ⟨f, g, ⟨hf, hg⟩, ne⟩ := C.kin
  by_cases h : f = i
  · exact ⟨g, hg, fun h' => ne (h.trans h'.symm)⟩
  · exact ⟨f, hf, h⟩

theorem Cast.leads (C : Cast r α c l l' a) (D : Duo r α c e b b' l l') : ∀ β p, Leads (plc r α c t) β p → w.1.col p = a := fun β p hp => by
  rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact C.lead.1
  · exact C.lead.2

theorem Foe.ne (hg : Foe r α c a g) (hh : Kin r α c a h) : h ≠ g := fun e => hg.2 (e ▸ hh.2)

/-- No leader is, or goes, strictly inside its base column. -/
def Sides (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  (0 ≤ offs b (plc r α c t l).1 ∧ 0 ≤ offs b (tgt r α c t l).1) ∧ 0 ≤ offs b' (plc r α c t l').1 ∧ 0 ≤ offs b' (tgt r α c t l').1

/-- **Nobody has left the way to `H`**: every follower of another colour than `a` goes down to `H`, from at most its row for the level whose row of `a` is `H`; the followers of the colour `a` are, with their targets, not more than
`1/4` above `H`, and not more than `1/4` lower than any of the others would allow, if it is on its row. -/
structure Early (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (a : Fin w.1.m) (t : ℕ) : Prop where
  foe : ∀ g, Foe r α c a g → (H ≤ (plc r α c t g).2 ∧ (plc r α c t g).2 ≤ H + lag w.1.col a g) ∧ (tgt r α c t g).2 = H
  kin : ∀ h, Kin r α c a h → ((plc r α c t h).2 ≤ H + 1 / 4 ∧ (tgt r α c t h).2 ≤ H + 1 / 4) ∧
    ∀ g, Foe r α c a g → (plc r α c t g).2 - lag w.1.col a g - 1 / 4 ≤ (plc r α c t h).2 ∧ (plc r α c t g).2 - lag w.1.col a g - 1 / 4 ≤ (tgt r α c t h).2

/-- **One follower `u` has taken the colour `a` for its own**, when all others had sunk by `σ ≤ 1/4`: it is at most `1` under `H`; the other followers of other colours than `a` still go to `H`. -/
structure Late (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (a : Fin w.1.m) (u : Fin w.1.n) (σ : ℝ) (t : ℕ) : Prop where
  mem : Foe r α c a u
  sunk : 0 ≤ σ ∧ σ ≤ 1 / 4
  foe : ∀ g, Foe r α c a g → g ≠ u → (H ≤ (plc r α c t g).2 ∧ (plc r α c t g).2 ≤ H + lag w.1.col a g - σ) ∧ (tgt r α c t g).2 = H
  off : (H - 1 ≤ (plc r α c t u).2 ∧ (plc r α c t u).2 ≤ H - σ + 1 / 4) ∧ H - 1 ≤ (tgt r α c t u).2 ∧ (tgt r α c t u).2 ≤ H - σ + 1 / 4
  kin : ∀ h, Kin r α c a h → (H - σ - 1 / 4 ≤ (plc r α c t h).2 ∧ (plc r α c t h).2 ≤ H + 1 / 4) ∧ H - σ - 1 / 4 ≤ (tgt r α c t h).2 ∧ (tgt r α c t h).2 ≤ H + 1 / 4

/-- A follower that looks at `t` takes the colour `a` for its own and reads the level `X`. -/
def Takes (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (a : Fin w.1.m) (i : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  Views w.1.col (plc r α c t) i a X ∧ ∃ γ s : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ (tgt r α c (t + 1) i).2 = (plc r α c t i).2 + γ * (row X (rk (palette w.1.col) a) + s - (plc r α c t i).2) ∧ |s| ≤ 1 / 4

/-- **One event for a follower**: it goes on, or it looks and keeps its height, or it takes the colour `a` for its own. -/
theorem foll_ev (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (S : Sides r α c b b' l l' t) (hi : Inner w.1.n (plc r α c 0 i).1) :
    (∃ γ : ℝ, 0 ≤ γ ∧ γ ≤ 1 ∧ (plc r α c (t + 1) i).2 = (plc r α c t i).2 + γ * ((tgt r α c t i).2 - (plc r α c t i).2) ∧ (tgt r α c (t + 1) i).2 = (tgt r α c t i).2) ∨
    ((tgt r α c t i).2 = (plc r α c t i).2 ∧ (plc r α c (t + 1) i).2 = (plc r α c t i).2 ∧
      ((tgt r α c (t + 1) i).2 = (plc r α c t i).2 ∨ ∃ X, Takes r α c a i X t)) := by
  have D := O.duo
  have hi := D.inner t hi
  rcases D.one t i with ⟨γ, g0, g1, e1, e2⟩ | ⟨-, e0, e1, hT⟩
  · exact .inl ⟨γ, g0, g1, by rw [e1]; rfl, by rw [e2]⟩
  refine .inr ⟨by rw [e0], by rw [e1], ?_⟩
  by_cases out : ∃ β p, Leads (plc r α c t) β p ∧ 0 < offs β (plc r α c t p).1
  · obtain ⟨β, p, hp, h⟩ := out
    exact .inl (by rw [out_stay O ht hi hT hp h])
  have hin : ∀ β p, Leads (plc r α c t) β p → offs β (plc r α c t p).1 ≤ 0 := fun β p hp => not_lt.1 fun h1 => out ⟨β, p, hp, h1⟩
  have home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := by
    intro β p hp
    have h4 := hin β p hp
    rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact SevenHaltSix.base_of_offs D.b0 (le_antisymm h4 S.1.1)
    · exact SevenHaltSix.base_of_offs D.b0' (le_antisymm h4 S.2.1)
  exact look_kin (team_le D hin) D.even hi.foll hT home (C.leads D)

theorem Takes.foe (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) {X : ℝ} (V : Takes r α c a i X t) (hg : Foe r α c a g) (gi : g ≠ i) :
    row X (rk (palette w.1.col) a) = (plc r α c t g).2 - lag w.1.col a g :=
  foe_row V.1 (C.leads D) gi (D.inner t hg.1).foll hg.2

theorem Takes.kin (D : Duo r α c e b b' l l') {X : ℝ} (V : Takes r α c a i X t) (hh : Kin r α c a h) (hi : h ≠ i) :
    |(plc r α c t h).2 - row X (rk (palette w.1.col) a)| ≤ 1 / 4 :=
  kin_row V.1 hi (D.inner t hh.1).foll hh.2

/-- After one follower has taken the colour `a` for its own, **no other follower does so**. -/
theorem Late.none (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (F : Late r α c H a u σ t) {X : ℝ} (V : Takes r α c a i X t) : i = u := by
  by_contra iu
  obtain ⟨h, hh, hi⟩ := C.kin' i
  have h1 := V.foe D C F.mem (Ne.symm iu)
  have h2 := abs_le.1 (V.kin D hh hi)
  have h3 := C.lag_ge F.mem
  linarith [F.off.1.2, (F.kin h hh).1.1, h2.2]

theorem Late.next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (S : Sides r α c b b' l l' t) (F : Late r α c H a u σ t) : Late r α c H a u σ (t + 1) := by
  have D := O.duo
  obtain ⟨s0, s1⟩ := F.sunk
  refine ⟨F.mem, F.sunk, fun g hg gu => ?_, ?_, fun h hh => ?_⟩
  · obtain ⟨⟨h1, h2⟩, h3⟩ := F.foe g hg gu
    rcases foll_ev O ht C S hg.1 with ⟨γ, g0, g1, e1, e2⟩ | ⟨e0, e1, e2 | ⟨X, V⟩⟩
    · rw [e1, e2, h3]
      exact ⟨⟨mix_ge g0 g1 h1 le_rfl, mix_le g0 g1 h2 (h1.trans h2)⟩, rfl⟩
    · rw [e1, e2, ← e0, h3]; rw [← e0, h3] at h2; exact ⟨⟨le_rfl, h2⟩, rfl⟩
    · exact absurd (F.none D C V) gu
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := F.off
    rcases foll_ev O ht C S F.mem.1 with ⟨γ, g0, g1, e1, e2⟩ | ⟨e0, e1, e2 | ⟨X, V⟩⟩
    · rw [e1, e2]
      exact ⟨⟨mix_ge g0 g1 h1 h3, mix_le g0 g1 h2 h4⟩, h3, h4⟩
    · rw [e1, e2]; exact ⟨⟨h1, h2⟩, h1, h2⟩
    · obtain ⟨g, hg, gu⟩ := C.foe u
      obtain ⟨h, hh, hu⟩ := C.kin' u
      have r1 := V.foe D C hg gu
      have r2 := abs_le.1 (V.kin D hh hu)
      have r3 := (F.foe g hg gu).1.2
      have r4 := (F.kin h hh).1.1
      obtain ⟨-, γ, s, g0, g1, e2, hs⟩ := V
      have hs := abs_le.1 hs
      rw [e1, e2]
      exact ⟨⟨h1, h2⟩, mix_ge g0 g1 h1 (by linarith [r2.2, hs.1]), mix_le g0 g1 h2 (by linarith [hs.2])⟩
  · obtain ⟨⟨h1, h2⟩, h3, h4⟩ := F.kin h hh
    rcases foll_ev O ht C S hh.1 with ⟨γ, g0, g1, e1, e2⟩ | ⟨e0, e1, e2 | ⟨X, V⟩⟩
    · rw [e1, e2]
      exact ⟨⟨mix_ge g0 g1 h1 h3, mix_le g0 g1 h2 h4⟩, h3, h4⟩
    · rw [e1, e2]; exact ⟨⟨h1, h2⟩, h1, h2⟩
    · exact absurd (F.none D C V) (F.mem.ne hh)

/-- **One event while nobody has left**: this lasts, or one follower takes the colour `a` for its own, and then all others had sunk by at most `1/4`. -/
theorem Early.next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (S : Sides r α c b b' l l' t) (F : Early r α c H a t) :
    Early r α c H a (t + 1) ∨ ∃ u σ, Late r α c H a u σ (t + 1) := by
  have D := O.duo
  by_cases W : ∃ u, Foe r α c a u ∧ (tgt r α c t u).2 = (plc r α c t u).2 ∧ (plc r α c (t + 1) u).2 = (plc r α c t u).2 ∧ ∃ X, Takes r α c a u X t
  · obtain ⟨u, hu, u0, u1, X, V⟩ := W
    obtain ⟨g₀, hg₀, gu⟩ := C.foe u
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = row X (rk (palette w.1.col) a) := ⟨_, rfl⟩
    have uH : (plc r α c t u).2 = H := u0.symm.trans (F.foe u hu).2
    have own := abs_le.1 V.1.own.1
    have low : ∀ g, Foe r α c a g → g ≠ u → ρ = (plc r α c t g).2 - lag w.1.col a g := fun g hg h => hρ.trans (V.foe D C hg h)
    have r0 := low g₀ hg₀ gu
    have r1 := (F.foe g₀ hg₀).1.2
    rw [← hρ, uH] at own
    refine .inr ⟨u, H - ρ, hu, ⟨by linarith, by linarith [own.2]⟩, fun g hg gu => ?_, ?_, fun h hh => ?_⟩
    · obtain ⟨⟨h1, h2⟩, h3⟩ := F.foe g hg
      have h4 := low g hg gu
      rcases foll_ev O ht C S hg.1 with ⟨γ, g0, g1, e1, e2⟩ | ⟨e0, e1, e2 | ⟨X', V'⟩⟩
      · rw [e1, e2, h3]
        exact ⟨⟨mix_ge g0 g1 h1 le_rfl, mix_le g0 g1 (by linarith) (by linarith)⟩, rfl⟩
      · rw [e1, e2, ← e0, h3]; rw [← e0, h3] at h4; exact ⟨⟨le_rfl, by linarith⟩, rfl⟩
      · exfalso
        have q1 := V'.foe D C hu (Ne.symm gu)
        have q2 := abs_le.1 V'.1.own.1
        rw [q1, uH, ← e0, h3] at q2
        linarith [C.lag_ge hu, q2.2]
    · obtain ⟨-, γ, s, g0, g1, e2, hs⟩ := V
      have hs := abs_le.1 hs
      rw [u1, e2, uH, ← hρ]
      exact ⟨⟨by linarith, by linarith [own.2]⟩, mix_ge g0 g1 (by linarith) (by linarith [hs.1, own.2]), mix_le g0 g1 (by linarith [own.2]) (by linarith [hs.2])⟩
    · obtain ⟨⟨h1, h2⟩, h3⟩ := F.kin h hh
      obtain ⟨h3, h4⟩ := h3 g₀ hg₀
      rcases foll_ev O ht C S hh.1 with ⟨γ, g0, g1, e1, e2⟩ | ⟨e0, e1, e2 | ⟨X', V'⟩⟩
      · rw [e1, e2]
        exact ⟨⟨mix_ge g0 g1 (by linarith) (by linarith), mix_le g0 g1 h1 h2⟩, by linarith, h2⟩
      · rw [e1, e2]; exact ⟨⟨by linarith, h1⟩, by linarith, h1⟩
      · have q1 := V'.foe D C hg₀ (hg₀.ne hh).symm
        obtain ⟨-, γ, s, g0, g1, e2, hs⟩ := V'
        have hs := abs_le.1 hs
        rw [e1, e2, q1, ← r0]
        exact ⟨⟨by linarith, h1⟩, mix_ge g0 g1 (by linarith) (by linarith [hs.1]), mix_le g0 g1 h1 (by linarith [hs.2])⟩
  push Not at W
  have foe : ∀ g, Foe r α c a g → ((H ≤ (plc r α c (t + 1) g).2 ∧ (plc r α c (t + 1) g).2 ≤ H + lag w.1.col a g) ∧ (tgt r α c (t + 1) g).2 = H) ∧ (plc r α c (t + 1) g).2 ≤ (plc r α c t g).2 := by
    intro g hg
    obtain ⟨⟨h1, h2⟩, h3⟩ := F.foe g hg
    rcases foll_ev O ht C S hg.1 with ⟨γ, g0, g1, e1, e2⟩ | ⟨e0, e1, e2 | ⟨X, V⟩⟩
    · rw [e1, e2, h3]
      exact ⟨⟨⟨mix_ge g0 g1 h1 le_rfl, mix_le g0 g1 h2 (h1.trans h2)⟩, rfl⟩, mix_le g0 g1 le_rfl h1⟩
    · rw [e1, e2, ← e0, h3]; rw [← e0, h3] at h2; exact ⟨⟨⟨le_rfl, h2⟩, rfl⟩, le_rfl⟩
    · exact absurd V (W g hg e0 e1 X)
  refine .inl ⟨fun g hg => (foe g hg).1, fun h hh => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := F.kin h hh
  rcases foll_ev O ht C S hh.1 with ⟨γ, g0, g1, e1, e2⟩ | ⟨e0, e1, e2 | ⟨X, V⟩⟩
  · rw [e1, e2]
    refine ⟨⟨mix_le g0 g1 h1 h2, h2⟩, fun g hg => ?_⟩
    have := (foe g hg).2
    obtain ⟨h3, h4⟩ := h3 g hg
    exact ⟨mix_ge g0 g1 (by linarith) (by linarith), by linarith⟩
  · rw [e1, e2]
    refine ⟨⟨h1, h1⟩, fun g hg => ?_⟩
    have := (foe g hg).2
    have := (h3 g hg).1
    constructor <;> linarith
  · have q := fun g hg => V.foe D C (g := g) hg (Foe.ne hg hh).symm
    obtain ⟨-, γ, s, g0, g1, e2, hs⟩ := V
    have hs := abs_le.1 hs
    obtain ⟨g₀, hg₀, -⟩ := C.foe h
    have := (F.foe g₀ hg₀).1.2
    rw [e1, e2]
    refine ⟨⟨h1, mix_le g0 g1 h1 (by linarith [q g₀ hg₀, hs.2])⟩, fun g hg => ?_⟩
    have := (foe g hg).2
    have := (h3 g hg).1
    exact ⟨by linarith, mix_ge g0 g1 (by linarith) (by linarith [q g hg, hs.1])⟩

/-! ## 3. The views of the leaders -/

/-- The state of section 2. -/
def Sinks (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (a : Fin w.1.m) (t : ℕ) : Prop := Early r α c H a t ∨ ∃ u σ, Late r α c H a u σ t

/-- **The residual**: all followers are at one height `Ξ`, every leader is on its home line to `Ξ` (at `offs / 4` above `Ξ`, at most `2/5` outside its base column, or on it), and **some robot still has another target**. -/
def Aligned (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (t : ℕ) : Prop :=
  (∃ Ξ, (∀ f, Inner w.1.n (plc r α c t f).1 → (plc r α c t f).2 = Ξ) ∧
    ∀ β p, Leads (plc r α c t) β p → (0 ≤ offs β (plc r α c t p).1 ∧ offs β (plc r α c t p).1 ≤ 2 / 5) ∧ (plc r α c t p).2 = Ξ + offs β (plc r α c t p).1 / 4) ∧
  tgt r α c t ≠ plc r α c t

theorem no_home (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (A : ¬ Aligned r α c t) : ¬ ∃ H, HomeX (plc r α c t) H := by
  rintro ⟨Ξ, h1, h2, h3⟩
  by_cases rest : tgt r α c t = plc r α c t
  · refine O.opn t ht (.inr (.inr ?_))
    refine ⟨Ξ, (SevenOver.homeAt_iff (SevenSpan.image_iff (plc r α c t))).2 (by rw [add_zero]; exact ⟨h1, h2, h3⟩), fun f hf => ?_, fun β p hp => ?_⟩
    · show (tgt r α c t f).2 = Ξ
      rw [rest]; exact h1 f hf
    · show (0 ≤ offs β (tgt r α c t p).1 ∧ offs β (tgt r α c t p).1 ≤ offs β (plc r α c t p).1) ∧ (tgt r α c t p).2 = Ξ + offs β (tgt r α c t p).1 / 4
      rw [rest]; exact ⟨⟨(h2 β p hp).1.1, le_rfl⟩, (h2 β p hp).2⟩
  · exact A ⟨⟨Ξ, h1, h2⟩, rest⟩

/-- If a service shows some follower at the level, then all followers are there. -/
theorem Sinks.level (C : Cast r α c l l' a) (F : Sinks r α c H a t) {Ξ : ℝ} (hex : ∃ f, Inner w.1.n (plc r α c 0 f).1 ∧ (plc r α c t f).2 = Ξ)
    (all : ∀ f, Inner w.1.n (plc r α c 0 f).1 → (plc r α c t f).2 = Ξ ∨ (plc r α c t f).2 = Ξ - ((rk (palette w.1.col) (w.1.col f) : ℝ) + 1 / 2)) :
    ∀ f, Inner w.1.n (plc r α c 0 f).1 → (plc r α c t f).2 = Ξ := by
  obtain ⟨f, hf, ef⟩ := hex
  have k1 : ∀ g : Fin w.1.n, (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g) := fun g => by exact_mod_cast rk_pos (mem_pal w.1.col g)
  rcases F with F | ⟨u, σ, F⟩
  · have kin : ∀ g, Foe r α c a g → (plc r α c t g).2 = Ξ → ∀ h, Kin r α c a h → (plc r α c t h).2 = Ξ := by
      intro g hg eg h hh
      refine (all h hh.1).resolve_right fun h1 => ?_
      have h2 := ((F.kin h hh).2 g hg).1
      rw [hh.2] at h1
      unfold lag at h2
      linarith [k1 g]
    have foe : ∀ h, Kin r α c a h → (plc r α c t h).2 = Ξ → ∀ g, Foe r α c a g → (plc r α c t g).2 = Ξ := by
      intro h hh eh g hg
      refine (all g hg.1).resolve_right fun h1 => ?_
      linarith [(F.kin h hh).1.1, (F.foe g hg).1.1, k1 g]
    obtain ⟨h₀, -, ⟨hh₀, -⟩, -⟩ := C.kin
    obtain ⟨g₀, hg₀, -⟩ := C.foe f
    have base : (plc r α c t h₀).2 = Ξ := by
      by_cases hc : w.1.col f = a
      · exact kin g₀ hg₀ (foe f ⟨hf, hc⟩ ef g₀ hg₀) h₀ hh₀
      · exact kin f ⟨hf, hc⟩ ef h₀ hh₀
    intro g hg
    by_cases hc : w.1.col g = a
    · exact kin g₀ hg₀ (foe h₀ hh₀ base g₀ hg₀) g ⟨hg, hc⟩
    · exact foe h₀ hh₀ base g ⟨hg, hc⟩
  · obtain ⟨s0, s1⟩ := F.sunk
    have top : Ξ ≤ H + 1 / 4 := by
      by_cases hc : w.1.col f = a
      · rw [← ef]; exact (F.kin f ⟨hf, hc⟩).1.2
      by_cases fu : f = u
      · subst fu; linarith [F.off.1.2]
      obtain ⟨h, hh, -⟩ := C.kin' f
      rcases all h hh.1 with h1 | h1
      · rw [← h1]; exact (F.kin h hh).1.2
      rcases all u F.mem.1 with h2 | h2
      · rw [← h2]; linarith [F.off.1.2]
      · have := C.lag_ge F.mem
        unfold lag at this
        rw [hh.2] at h1
        linarith [F.off.1.2, (F.kin h hh).1.1]
    intro g hg
    refine (all g hg).resolve_right fun h1 => ?_
    have h2 : H - 1 ≤ (plc r α c t g).2 := by
      by_cases hc : w.1.col g = a
      · linarith [(F.kin g ⟨hg, hc⟩).1.1]
      by_cases gu : g = u
      · subst gu; exact F.off.1.1
      · linarith [(F.foe g ⟨hg, hc⟩ gu).1.1]
    linarith [k1 g]

/-- **A good view of a leader is a final phase**, unless the state is `Aligned` or the start is over. -/
theorem Sinks.final (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (S : Sides r α c b b' l l' t) (F : Sinks r α c H a t) (A : ¬ Aligned r α c t) {p : Fin w.1.n} {β : ℝ}
    (hp : Leads (plc r α c t) β p) (hS : Snd w.1.col (plc r α c t) p) :
    ∃ a' ∈ palette w.1.col, ∃ Ξ, InFinal w.1.n (palette w.1.col) (SevenSeenInside.seenBy w.1.col (plc r α c t) p a') Ξ := by
  have D := O.duo
  have tm := team_le D (SevenLooseHalt.inside_of D hS)
  have side : ∀ β q, Leads (plc r α c t) β q → 0 ≤ offs β (plc r α c t q).1 := by
    intro β q hq
    rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact S.1.1
    · exact S.2.1
  obtain ⟨a', ha, Ξ, h | ⟨L, ⟨f, -, hf, ef⟩, all⟩⟩ := lead_view tm D.even hp side hS
  · exact ⟨a', ha, Ξ, h⟩
  exfalso
  have lev := F.level C ⟨f, D.inner 0 (SevenLooseHalt.inner_of tm hf), ef⟩ fun g hg => all g (fun h => D.inner t hg β hp.1 (h ▸ hp.2)) (D.inner t hg).foll
  by_cases rest : tgt r α c t = plc r α c t
  · rcases SevenLooseHalt.final_or_over D rest hp hS with h | ⟨a₁, -, Ξ', h⟩
    · exact O.opn t ht h
    obtain ⟨f, g, ⟨hf, hg⟩, ne⟩ := C.hues
    have np : ∀ {k}, Inner w.1.n (plc r α c 0 k).1 → k ≠ p := fun hk h => D.inner t hk β hp.1 (h ▸ hp.2)
    have h1 := final_apart h (np hf.1) (np hg.1) (D.inner t hf.1).foll (D.inner t hg.1).foll ne
    have h2 := final_apart h (np hg.1) (np hf.1) (D.inner t hg.1).foll (D.inner t hf.1).foll ne.symm
    rw [lev f hf.1, lev g hg.1] at h1 h2
    refine ne (SevenLastFalls.rk_close (mem_pal _ f) (mem_pal _ g) (abs_lt.2 ⟨by linarith, by linarith⟩))
  · refine A ⟨⟨Ξ, fun g hg => lev g (D.inner 0 hg), fun β q hq => ?_⟩, rest⟩
    rw [L β q hq]
    have : offs β β = 0 := SevenOver.offs_self β
    show (0 ≤ offs β β ∧ offs β β ≤ 2 / 5) ∧ Ξ = Ξ + offs β β / 4
    rw [this]; exact ⟨⟨le_rfl, by norm_num⟩, by ring⟩

theorem Sides.symm (S : Sides r α c b b' l l' t) : Sides r α c b' b l' l t := ⟨S.2, S.1⟩

theorem Cast.symm (C : Cast r α c l l' a) : Cast r α c l' l a := ⟨C.lead.symm, C.last, C.kin, C.hues⟩

/-- **One event for a leader**: it does not go strictly inside. -/
theorem side_ev (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (S : Sides r α c b b' l l' t) (F : Sinks r α c H a t) (A : ¬ Aligned r α c t) :
    0 ≤ offs b' (plc r α c (t + 1) l').1 ∧ 0 ≤ offs b' (tgt r α c (t + 1) l').1 := by
  have D := O.duo
  by_cases hS : r.Looks t l' ∧ Snd w.1.col (plc r α c t) l'
  · obtain ⟨hl, hS⟩ := hS
    obtain ⟨-, e1, hT⟩ := D.look hl
    refine ⟨by rw [e1]; exact S.2.1, ?_⟩
    obtain ⟨a', ha, Ξ, hF⟩ := F.final O ht C S A (D.lead' t) hS
    have hin := SevenLooseHalt.inside_of D hS
    have tm := team_le D hin
    have home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β := by
      intro β p hp
      have h4 := hin β p hp
      rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact SevenHaltSix.base_of_offs D.b0 (le_antisymm h4 S.1.1)
      · exact SevenHaltSix.base_of_offs D.b0' (le_antisymm h4 S.2.1)
    have hex : ∃ f, Foll w.1.n (plc r α c t f).1 ∧ gap w.1.col (plc r α c t) Ξ f = 0 := by
      obtain ⟨f, g, ⟨hf, hg⟩, ne⟩ := C.hues
      have hf := (D.inner t hf.1).foll
      have hg := (D.inner t hg.1).foll
      by_contra h
      push Not at h
      exact ne (SevenLooseHalt.one_colour tm (D.lead' t) hF hg hf (fun h' => h g hg (by rw [← SevenSeenOver.lev_gap, h', sub_self])) (fun h' => h f hf (by rw [← SevenSeenOver.lev_gap, h', sub_self])))
    rw [(SevenHaltSix.final_look tm D.even (D.lead' t) home hT (O.no_wait ht) ha hF hex).1]
    exact (SevenOver.offs_self b').ge
  · have hH := no_home O ht A
    rcases D.one t l' with ⟨γ, g0, g1, e1, e2⟩ | ⟨hl, -, e1, -⟩
    · rw [e2, e1]
      refine ⟨?_, S.2.2⟩
      show 0 ≤ offs b' (_ + γ * (_ - _))
      rw [offs_mix D.b0']
      nlinarith [S.2.1, S.2.2, mul_nonneg g0 S.2.2, mul_nonneg (sub_nonneg.2 g1) S.2.1]
    · rw [e1]
      exact ⟨S.2.1, (le_min (by norm_num) S.2.1).trans (D.bad_mono hl ⟨hH, fun h => hS ⟨hl, h⟩⟩).1⟩

/-! ## 4. The level that is read, and the epochs -/

/-- **The level that a follower reads when it changes its height**, given by the height `ρ` of the row of `a` under it: `ρ` is at most `H`, and at most `lag g` under `H` for every other follower `g` of another colour. -/
theorem Early.band (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (F : Early r α c H a t) {X : ℝ} (V : Takes r α c a i X t) :
    row X (rk (palette w.1.col) a) ≤ H ∧ ∀ g, Foe r α c a g → g ≠ i → H - lag w.1.col a g ≤ row X (rk (palette w.1.col) a) := by
  obtain ⟨g₀, hg₀, h0⟩ := C.foe i
  refine ⟨?_, fun g hg gi => ?_⟩
  · linarith [V.foe D C hg₀ h0, (F.foe g₀ hg₀).1.2]
  · linarith [V.foe D C hg gi, (F.foe g hg).1.1]

/-- After `u` has left, only `u` reads a level, and the row of `a` under it is at most `3/4` under `H`. -/
theorem Late.band (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (F : Late r α c H a u σ t) {X : ℝ} (V : Takes r α c a i X t) :
    i = u ∧ H - 3 / 4 ≤ row X (rk (palette w.1.col) a) ∧ row X (rk (palette w.1.col) a) ≤ H - σ := by
  have iu := F.none D C V
  subst iu
  obtain ⟨g, hg, gi⟩ := C.foe i
  obtain ⟨h, hh, hi⟩ := C.kin' i
  refine ⟨rfl, ?_, ?_⟩
  · linarith [(abs_le.1 (V.kin D hh hi)).2, (F.kin h hh).1.1, F.sunk.2]
  · linarith [V.foe D C hg gi, (F.foe g hg gi).1.2]

/-- A follower whose target keeps its height for an epoch is there at the end. -/
theorem lands (D : Duo r α c e b b' l l') (E : r.Epoch s k') {y : ℝ} (h : ∀ t, s ≤ t → t ≤ k' → (tgt r α c t i).2 = y) : (plc r α c k' i).2 = y := by
  obtain ⟨v, v1, v2, -, v4, -⟩ := SevenLooseCut.next_look D E i
  have : ∀ t, v ≤ t → t ≤ k' → (plc r α c t i).2 = y := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => by rw [v4]; exact h s le_rfl E.1
    | succ t ht ih =>
      intro h1
      have h2 := ih (by omega)
      rcases D.one t i with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1, SevenOver.part_snd, h2, h t (by omega) (by omega)]; ring
      · rw [e1]; exact h2
  exact this k' v2.le le_rfl

/-- The followers of other colours than `a` have landed at `H`, but for the one that has left. -/
def Down (r : SepERun (axesAt δ) program w.1 w.junk) (α c H : ℝ) (a : Fin w.1.m) (t : ℕ) : Prop :=
  (Early r α c H a t ∧ ∀ g, Foe r α c a g → (plc r α c t g).2 = H) ∨ ∃ u σ, Late r α c H a u σ t ∧ ∀ g, Foe r α c a g → g ≠ u → (plc r α c t g).2 = H

theorem Down.sinks (F : Down r α c H a t) : Sinks r α c H a t := by
  rcases F with ⟨F, -⟩ | ⟨u, σ, F, -⟩
  · exact .inl F
  · exact .inr ⟨u, σ, F⟩

/-- After the landing no follower takes the colour `a` for its own and changes its height. -/
theorem Down.none (D : Duo r α c e b b' l l') (C : Cast r α c l l' a) (F : Down r α c H a t) (hi : Inner w.1.n (plc r α c 0 i).1) {X : ℝ} : ¬ Takes r α c a i X t := by
  intro V
  rcases F with ⟨F, land⟩ | ⟨u, σ, F, land⟩
  · by_cases hc : w.1.col i = a
    · obtain ⟨f, g, ⟨hf, hg⟩, ne⟩ := C.hues
      have q1 := V.foe D C hf fun h => hf.2 (h ▸ hc)
      have q2 := V.foe D C hg fun h => hg.2 (h ▸ hc)
      rw [land f hf] at q1; rw [land g hg, q1] at q2
      unfold lag at q2
      exact ne (SevenLastFalls.rk_close (mem_pal _ f) (mem_pal _ g) (abs_lt.2 ⟨by linarith, by linarith⟩))
    · obtain ⟨g, hg, gi⟩ := C.foe i
      have q1 := V.foe D C hg gi
      have q2 := abs_le.1 V.1.own.1
      rw [q1, land g hg, land i ⟨hi, hc⟩] at q2
      linarith [C.lag_ge hg, q2.2]
  · have iu := F.none D C V
    subst iu
    obtain ⟨g, hg, gi⟩ := C.foe i
    obtain ⟨-, h1, -⟩ := F.band D C V
    rw [V.foe D C hg gi, land g hg gi] at h1
    linarith [C.lag_ge hg]

theorem Down.keep (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (S : Sides r α c b b' l l' t) (F : Down r α c H a t) (hi : Inner w.1.n (plc r α c 0 i).1) :
    (tgt r α c (t + 1) i).2 = (tgt r α c t i).2 := by
  rcases foll_ev O ht C S hi with ⟨-, -, -, -, e2⟩ | ⟨e0, -, e2 | ⟨X, V⟩⟩
  · exact e2
  · rw [e2, e0]
  · exact absurd V (F.none O.duo C hi)

theorem Down.next (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (S : Sides r α c b b' l l' t) (F : Down r α c H a t) : Down r α c H a (t + 1) := by
  have stay : ∀ g, Foe r α c a g → (plc r α c t g).2 = H → (tgt r α c t g).2 = H → (plc r α c (t + 1) g).2 = H := by
    intro g hg h1 h2
    rcases foll_ev O ht C S hg.1 with ⟨γ, -, -, e1, -⟩ | ⟨-, e1, -⟩
    · rw [e1, h1, h2]; ring
    · rw [e1, h1]
  rcases F with ⟨F, land⟩ | ⟨u, σ, F, land⟩
  · have h := fun g hg => stay g hg (land g hg) (F.foe g hg).2
    rcases F.next O ht C S with F' | ⟨u, σ, F'⟩
    · exact .inl ⟨F', h⟩
    · exact .inr ⟨u, σ, F', fun g hg _ => h g hg⟩
  · exact .inr ⟨u, σ, F.next O ht C S, fun g hg gu => stay g hg (land g hg gu) (F.foe g hg gu).2⟩

/-- **After the landing no leader has a good view**, unless the state is `Aligned`. -/
theorem Down.not_snd (O : Opn r α c e b b' l l' T) (ht : t ≤ T) (C : Cast r α c l l' a) (S : Sides r α c b b' l l' t) (F : Down r α c H a t) (A : ¬ Aligned r α c t) {p : Fin w.1.n} {β : ℝ}
    (hp : Leads (plc r α c t) β p) : ¬ Snd w.1.col (plc r α c t) p := by
  intro hS
  have D := O.duo
  obtain ⟨a₁, -, Ξ', h⟩ := F.sinks.final O ht C S A hp hS
  have np : ∀ {k}, Inner w.1.n (plc r α c 0 k).1 → k ≠ p := fun hk h => D.inner t hk β hp.1 (h ▸ hp.2)
  rcases F with ⟨F, land⟩ | ⟨u, σ, F, land⟩
  · obtain ⟨f, g, ⟨hf, hg⟩, ne⟩ := C.hues
    have h1 := final_apart h (np hf.1) (np hg.1) (D.inner t hf.1).foll (D.inner t hg.1).foll ne
    have h2 := final_apart h (np hg.1) (np hf.1) (D.inner t hg.1).foll (D.inner t hf.1).foll ne.symm
    rw [land f hf, land g hg] at h1 h2
    exact ne (SevenLastFalls.rk_close (mem_pal _ f) (mem_pal _ g) (abs_lt.2 ⟨by linarith, by linarith⟩))
  · obtain ⟨k, -, ⟨hk, -⟩, -⟩ := C.kin
    have h1 := final_apart h (np F.mem.1) (np hk.1) (D.inner t F.mem.1).foll (D.inner t hk.1).foll fun h => F.mem.2 (h.trans hk.2)
    have h2 := C.lag_ge F.mem
    unfold lag at h2
    rw [hk.2] at h1
    linarith [F.off.1.2, (F.kin k hk).1.1]

/-- **The first look before the landing**: every even team, both leaders and two followers of the last colour `a`, the other followers of two or more colours and on their way to `H`.  Then the start is over within `1 + restEpochs` epochs, or
some state on the way is `Aligned`. -/
theorem over_or_aligned (D : Duo r α c e b b' l l') (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (C : Cast r α c l l' a) (S : Sides r α c b b' l l' s) (F : Sinks r α c H a s) (hE : r.EpochsBetween (1 + restEpochs J N) s T) :
    (∃ u ≤ T, Over r α c u) ∨ ∃ t, s ≤ t ∧ t ≤ T ∧ Aligned r α c t ∧ Sinks r α c H a t ∧ Sides r α c b b' l l' t := by
  by_contra hO
  push Not at hO
  obtain ⟨hO, A⟩ := hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, hO⟩
  obtain ⟨k₁, ⟨k₁', E₁, h1⟩, hE⟩ := epochs_add 1 hE
  have h1 : k₁' ≤ k₁ := h1
  have hE : r.EpochsBetween (1 + darkEpochs J N) k₁ T := hE
  obtain ⟨k₂, ⟨k₂', E₂, h2⟩, hE⟩ := epochs_add 1 hE
  have h2 : k₂' ≤ k₂ := h2
  have kT := epochs_le hE
  have s1 := E₁.1
  have s2 := E₂.1
  -- the state lasts
  have run : ∀ t, s ≤ t → t ≤ T → (Sides r α c b b' l l' t ∧ Sinks r α c H a t) ∧
      ((∀ τ, s ≤ τ → τ ≤ t → Early r α c H a τ) ∨ ∃ u σ, Late r α c H a u σ t ∧ ∀ τ, s ≤ τ → τ ≤ t → ∀ g, Foe r α c a g → g ≠ u → (tgt r α c τ g).2 = H) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      refine fun _ => ⟨⟨S, F⟩, ?_⟩
      rcases F with F | ⟨u, σ, F⟩
      · exact .inl fun τ h1 h2 => by obtain rfl := le_antisymm h2 h1; exact F
      · exact .inr ⟨u, σ, F, fun τ h1 h2 g hg gu => by obtain rfl := le_antisymm h2 h1; exact (F.foe g hg gu).2⟩
    | succ t ht ih =>
      intro h
      obtain ⟨⟨S, F⟩, his⟩ := ih (by omega)
      have nA : ¬ Aligned r α c t := fun h1 => A t ht (by omega) h1 F S
      have S' : Sides r α c b b' l l' (t + 1) := ⟨side_ev O.symm (by omega) C.symm S.symm F nA, side_ev O (by omega) C S F nA⟩
      have his' : (∀ τ, s ≤ τ → τ ≤ t + 1 → Early r α c H a τ) ∨ ∃ u σ, Late r α c H a u σ (t + 1) ∧ ∀ τ, s ≤ τ → τ ≤ t + 1 → ∀ g, Foe r α c a g → g ≠ u → (tgt r α c τ g).2 = H := by
        rcases his with his | ⟨u, σ, F, his⟩
        · rcases (his t ht le_rfl).next O (by omega) C S with F' | ⟨u, σ, F'⟩
          · refine .inl fun τ h1 h2 => ?_
            rcases Nat.lt_or_ge t τ with h3 | h3
            · obtain rfl : τ = t + 1 := by omega
              exact F'
            · exact his τ h1 h3
          · refine .inr ⟨u, σ, F', fun τ h1 h2 g hg gu => ?_⟩
            rcases Nat.lt_or_ge t τ with h3 | h3
            · obtain rfl : τ = t + 1 := by omega
              exact (F'.foe g hg gu).2
            · exact ((his τ h1 h3).foe g hg).2
        · have F' := F.next O (by omega) C S
          refine .inr ⟨u, σ, F', fun τ h1 h2 g hg gu => ?_⟩
          rcases Nat.lt_or_ge t τ with h3 | h3
          · obtain rfl : τ = t + 1 := by omega
            exact (F'.foe g hg gu).2
          · exact his τ h1 h3 g hg gu
      refine ⟨⟨S', ?_⟩, his'⟩
      rcases his' with h1 | ⟨u, σ, F', -⟩
      · exact .inl (h1 _ (by omega) le_rfl)
      · exact .inr ⟨u, σ, F'⟩
  have nA : ∀ t, s ≤ t → t ≤ T → ¬ Aligned r α c t := fun t h1 h2 h3 => A t h1 h2 h3 (run t h1 h2).1.2 (run t h1 h2).1.1
  -- after the first epoch the others have landed
  have down₁ : Down r α c H a k₁' := by
    rcases (run k₁' s1 (by omega)).2 with his | ⟨u, σ, F', his⟩
    · exact .inl ⟨his _ s1 le_rfl, fun g hg => lands D E₁ fun t h1 h2 => ((his t h1 h2).foe g hg).2⟩
    · exact .inr ⟨u, σ, F', fun g hg gu => lands D E₁ fun t h1 h2 => his t h1 h2 g hg gu⟩
  have down : ∀ t, k₁' ≤ t → t ≤ T → Down r α c H a t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => down₁
    | succ t ht ih => exact fun h => (ih (by omega)).next O (by omega) C (run t (by omega) (by omega)).1.1
  -- after the second epoch all followers rest
  have aim : ∀ i, Inner w.1.n (plc r α c 0 i).1 → ∀ t, k₁ ≤ t → t ≤ T → (tgt r α c t i).2 = (tgt r α c k₁ i).2 := by
    intro i hi t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ t ht ih => exact fun h => ((down t (by omega) (by omega)).keep O (by omega) C (run t (by omega) (by omega)).1.1 hi).trans (ih (by omega))
  have rest : ∀ i, Inner w.1.n (plc r α c 0 i).1 → ∀ t, k₂' ≤ t → t ≤ T → (plc r α c t i).2 = (tgt r α c k₁ i).2 := by
    intro i hi t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => lands D E₂ fun t h1 h2 => aim i hi t h1 (by omega)
    | succ t ht ih =>
      intro h
      have h3 := ih (by omega)
      rcases D.one t i with ⟨γ, -, -, e1, -⟩ | ⟨-, -, e1, -⟩
      · rw [e1, SevenOver.part_snd, h3, aim i hi t (by omega) (by omega)]; ring
      · rw [e1]; exact h3
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image (Finset.univ.filter fun g => Inner w.1.n (plc r α c 0 g).1) (fun g => (tgt r α c k₁ g).2)
    (by obtain ⟨g, hg, -⟩ := C.foe l; exact ⟨g, Finset.mem_filter.2 ⟨Finset.mem_univ _, hg.1⟩⟩)
  have hj := (Finset.mem_filter.1 hj).2
  obtain ⟨-, hrel⟩ := O.rels hH
  obtain ⟨⟨r1, r2⟩, r3, r4⟩ := (hrel k₂ kT).2 j (D.inner _ hj)
  have ej := rest j hj k₂ h2 kT
  obtain ⟨u₀, h3, h4⟩ := dark_over (k := j) (y := (tgt r α c k₁ j).2) (F := (tgt r α c k₁ j).2) D hF hH hN hJ hj
    ⟨fun τ h1 h2 => no_home O h2 (nA τ (by omega) h2),
      fun τ h1 h2 => (down τ (by omega) h2).not_snd O h2 C (run τ (by omega) h2).1.1 (nA τ (by omega) h2) (D.lead' τ),
      fun τ h1 h2 i hi => by
        rw [rest i (D.inner 0 hi) τ (by omega) h2]
        exact hmin i (Finset.mem_filter.2 ⟨Finset.mem_univ _, D.inner 0 hi⟩),
      fun τ h1 h2 => ⟨rest j hj τ (by omega) h2, aim j hj τ (by omega) h2⟩⟩
    ⟨by linarith, by linarith⟩ hE
  exact hO u₀ h3 h4

/-- In the state of section 2 the common height of an `Aligned` state is `H`, or at most `1/4` above it. -/
theorem Sinks.height (C : Cast r α c l l' a) (F : Sinks r α c H a t) {Ξ : ℝ} (all : ∀ f, Inner w.1.n (plc r α c 0 f).1 → (plc r α c t f).2 = Ξ) : H ≤ Ξ ∧ Ξ ≤ H + 1 / 4 := by
  obtain ⟨h, -, ⟨hh, -⟩, -⟩ := C.kin
  rcases F with F | ⟨u, σ, F⟩
  · obtain ⟨g, hg, -⟩ := C.foe h
    rw [← all h hh.1]
    exact ⟨by rw [all h hh.1, ← all g hg.1]; exact (F.foe g hg).1.1, (F.kin h hh).1.1⟩
  · obtain ⟨g, hg, gu⟩ := C.foe u
    rw [← all h hh.1]
    exact ⟨by rw [all h hh.1, ← all g hg.1]; exact (F.foe g hg gu).1.1, (F.kin h hh).1.2⟩

/-- **The join, from a rest**, `n ≥ 8`: over in time; or `LeaderLeft`, or `EightLeft` with three or more colours, and then none of the states of tasks 7812 and 7819 occurs in time, and after every state of section 2 that occurs in time
some state is `Aligned`. -/
theorem over_or_never_sinks (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c Hₗ l l')
    (hN : Hₗ + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : Hₗ + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : SevenLastOutsideOld.RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (SevenLastManyStates.statesEpochs w.1.n (palette w.1.col).card (δ / α) Hₗ J N (SevenStartEnds.size δ w.1) + (1 + restEpochs J N)) s T) :
    (∃ u ≤ T, Over r α c u) ∨
      ((∀ τ, r.EpochsBetween (1 + restEpochs J N) τ T →
          (¬ SevenLastManyEightRest.Ready r α c b b' l l' τ ∧ ¬ SevenLastManyEightRest.Ready r α c b' b l' l τ ∧ ∀ H, ¬ SevenLastManyEightCommon.Common r α c b b' H l l' τ) ∧
          ∀ a H, Cast r α c l l' a → Sides r α c b b' l l' τ → Sinks r α c H a τ → ∃ t, τ ≤ t ∧ t ≤ T ∧ Aligned r α c t ∧ Sinks r α c H a t ∧ Sides r α c b b' l l' t) ∧
        ∃ T', r.EpochsBetween (1 + restEpochs J N) T' T ∧
          (SevenLastManyLeader.LeaderLeft r α c s T' ∨ (3 ≤ (palette w.1.col).card ∧ SevenLastManyHuesSmall.EightLeft r α c l l' s T'))) := by
  rcases SevenLastManyEightCommon.over_or_never_common D n8 hF hH hN hJ K hE with h | ⟨h1, h2⟩
  · exact .inl h
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  exact .inr ⟨fun τ hτ => ⟨h1 τ hτ, fun a H C S F => (over_or_aligned D hF hH hN hJ C S F hτ).resolve_left hO⟩, h2⟩

end runs

end SevenLastManyEightLook

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

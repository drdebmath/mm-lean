module

public import MobilityMatters.Survey.Separation.Async.SevenOddShort

/-!
# Seventh revision, five robots, two colours: the two followers of the leader's colour equally far out

`SevenOddShort.pair` ends a run after one wrong call if the leader does not have the colour of the called follower `a`, with one alternative: `n = 5`, and two followers `f`, `g` of the leader's colour
are equally far out.  This file proves that case, so the alternative goes.

**Result** (`five`, `pair`): the hypotheses of `SevenOddShort.pair`.  Then the start is over or all robots rest, near a height at most `2` below the old row, within `time n (δ / α)` epochs, where
`time n ρ = 6 + 2 (24 (n (⌊3 / (2 ρ)⌋ + 4) + 1) + 1)`.  By `time_le` this is at most `252 * epochs δ w` for a spacing as after an entry (`Entry.size`), so it fits the budget of `SevenOddExact.LooseAny`.

**Two conclusions are weaker than in `SevenOddShort.pair`.**  The height is `ρ'` with `ρ - 2 ≤ ρ' ≤ ρ`, not `ρ - 1/4 ≤ ρ'`, because the level can really fall (below).  `LooseAny` asks for some height only.
And the number of epochs is larger.

Sources: [Flocchini2025Separation], Theorem 2, pp. 186-189, for the claim that all robots separate; pp. 187-188 for the signals and the final phase.  The program is our seventh revision (`RevisedSeven`),
not the program of the paper.  The invariants, the counting argument and the numbers of epochs are ours and are not in the paper.

## Why

The team (`Duo`): `a` and its mate `c` have the first rank and are on different sides, equally far out; `f`, `g` and the leader have the last rank.  Only `c` is fixed, so `SevenOddMate.Crew0` fails and the
level of a view is not always `v`: `f` and `g` can both go down by a last signal, and then `c` is called under a lower level while `a` is still pending.

* **Main state** (`Ma`): `c` rests on its row under `v`.  Every other call has the level `v` (`Bs.called`, `Ma.foll`).  Three regimes in a fixed order, as in `SevenOddShort`: `a` goes up and the others down;
  all go down; the leader is low and all go up.  The number `Po` falls with every new target of a follower.
* **A call of `c`** (`Ma.call`) has a level `Ξ` with `v - 1/4 ≤ Ξ ≤ v`, and `a`, `f`, `g` are exactly on their rows for `Ξ`.  If `a` goes down, then `Ξ = v` or `Ξ = v - 1/4` and `f`, `g` rest (`P1`).  If the
  called rank is `2`, the leader never has a good view again (`Cl.at_`).
* **After the call** (`Te`) only `c` gets new targets, and every view has the level `Ξ`.  If the rank was `1`, the leader can go home once all are on their rows for `Ξ`: this is the main state again, with `Ξ`
  for `v` (`Te.lead`).
* **The level falls at most five times.**  While `a` goes down each fall is `1/4`, and the target of `a` is not below its first target, which is at least `v - 5/2`: at most four falls.  If `a` does not go down, it is
  on its row or above it after the fall, and no further call of `c` for the right rank is possible (`S2`).
* `Wt` puts all this into one number, at most `24 (n (⌊3 / (2 ρ)⌋ + 4) + 1)`.  It never grows, and it falls with every new target of a follower.  `count` then bounds the epochs.

One start needs care: when the leader is served it can already be ordered outwards.  Then it goes to the signal point of `a` (`first_out`, `Ou`), and it stays on the side of `a`, where `c` cannot be called (`Sa`).

## Status

`Fix` is: odd `n ≥ 5`, two colours or more, no colour occurs once, a frame, `l` leads.  "A *Look*" is one with no complete break.

| statement | status | hypotheses |
|---|---|---|
| `duo_of` | PROVED | `Fix`, `n = 5`, exactly two colours, `a ≠ l` of rank `1`, `l` of rank `2`, two followers `f ≠ g` of rank `2` equally far out |
| `Bs.move`, `Bs.lead_brk`, `Bs.mid_brk`, `Bs.called`, `Bs.serve` | PROVED | the bounds `Bs`, `Fix`, and `Duo` (not for `move`); a move, or a *Look* of the leader or of a follower; the leader on the middle column for `mid_brk`, beside it for the other *Looks*; its view is good for `serve` and not good for `lead_brk`, `mid_brk`; `0 < ρ` and a new target for `called` |
| `Ma.move`, `Ma.lead`, `Ma.foll`, `Ma.call` | PROVED | `Ma`, `Duo`, `Fix`; a move, or a *Look* of a robot at rest; for `foll` and `call`: `0 < ρ`, a new target; for `foll`: the leader is on the middle column or the follower is not `c`; for `call`: the follower is `c`, the leader is beside the middle column, `P1` or `S2` |
| `Te.move`, `Te.lead`, `Te.foll` | PROVED | `Te`, `Duo`, `Fix`; as above |
| `first` | PROVED | `Duo`, `Fix`, `u` gives the abscissae of the followers, `SevenOddPending.Pe`, `Served`, `SevenOddSingle.Up`, `Ou` |
| `count` | PROVED | `Going` (admitted run, odd `n ≥ 5`, two colours or more, a frame and a leader from `s` on), never at rest up to `T`, a number that never grows and falls with every new target of a follower |
| `pending` | PROVED | `0 < δ`, admitted run, odd `n ≥ 5`, two colours or more, a frame at `s`, `l` leads, the places of a service under `v`, `v ≤ ρ ≤ v + 1/4`, all but `a` rest, lowest row `≤` target of `a` `≤` its place, target below its right row, `Duo`, `time n (δ / α)` epochs from `s` |
| `five` | PROVED | `0 < δ`, admitted run, `n = 5`, a frame at `s`, `Held`, `s ≤ t₁`, at `t₁` the places of a service under `v` and all but `a ≠ l` rest, lowest row `≤` target of `a` `<` its right row, exactly two colours, the leader does not have the colour of `a`, two followers `f ≠ g` of the leader's colour equally far out at `t₁`, `time n (δ / α)` epochs from `t₁` |
| `pair` | PROVED | those of `five` for any odd `n ≥ 5`, without `f`, `g`; **no alternative in the conclusion** |
| `time_le` | PROVED | `0 < δ`, `0 < α`, `n ≥ 5`, `2 α half n ≤ width + 2 height` |
| the leader has the colour of `a` and the target of `a` is at most `1/4` below its right row | OPEN, not treated here | |
| rule W: after an `Entry`, no state with the leader at home, all followers on their rows, and both followers of one colour with old targets more than `1/4` below | OPEN, no attempt here | |
| three colours or more, the leader of the last rank | OPEN, no attempt here | |
| `SevenOddExact.LooseAny`, `SevenOddHeld.LooseEnds`, also for `n = 5` | OPEN | |

Limits.  "All robots rest" is said of one moment.  The conclusion of `five` and `pair` counts from the time `s` of the frame.  Exactly one follower is pending at `t₁`.  Nothing here says that a run reaches the
hypotheses.  Even teams are not treated.

## Search before the proof (evidence, not a proof)

A C++ port of the rules (long double, tolerance `1e-11`, **not exact arithmetic**; the least move `δ` is not enforced) was run for the two teams with colours `2, 1, L, 1, 2` (A) and `1, 2, L, 2, 1` (B) of
the columns, where `L` is the leader of colour `2`.  It started with the leader at home and only `a` pending, 60 CPU-seconds and one seed for each team.

| team | starts | not ended | most epochs | falls of the level seen |
|---|---|---|---|---|
| A | 2174016 | 0 | 3 | one, by `1/4` |
| B | 2229652 | 0 | 3 | one, by `1/4` |

A second search, restarted from stored states (both teams, seeds 1 and 2, 50 CPU-seconds each), saw up to two successive falls, each by `1/4`.  A schedule written by hand, run with the same port, gives a fall of
`0.1` (team A) and of `0.07` (team B) while `a` goes up.  So the level falls in the model as ported, also by other amounts than `1/4`; this is not proved in Lean.

Import closure: 126 library modules.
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

namespace SevenOddEqual

open SevenSpan (Look plc tgt)
open SevenSpanOdd (Out foll_iff sig_facts own_mid offs_mid mix_abs Srv)
open SevenSpanMid (rr row_eq rr_one Gd Pat Mv foll_zero)
open SevenMixed (Snd Turn)
open SevenOddHeld (Brk Fix rad lead_see way_ray out_step Sd)
open SevenOddPending (Pe Served no_three)
open SevenOddServed (mv_lt)
open SevenOddExact (Go Hm)
open SevenOddMate (Hh Bd mid_kin last_place breaks_low place sig_five cos_five)
open SevenOddShort (goal ends dnc upc dnc_lt upc_lt floor_step card_ends Off)
open SevenOddShort renaming Down → Dw

/-! ## The team -/

section states

variable {n m : ℕ} {x y x' y' : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a c f g h q : Fin n} {u : Fin n → ℝ}
  {v Ξ M ρ A : ℝ} {k : ℕ}

/-- **The teams of this file**: `a` and `c` are the followers of the first rank, on different sides; all other robots have the last rank, and at least two of these are
followers. -/
structure Duo (col : Fin n → Fin m) (u : Fin n → ℝ) (l a c : Fin n) : Prop where
  k2 : (palette col).card = 2
  al : a ≠ l
  cl : c ≠ l
  ca : c ≠ a
  ra : rr col a = 1
  rc : rr col c = 1
  rl : rr col l = 2
  ot : ∀ j, j ≠ l → j ≠ a → j ≠ c → rr col j = 2
  h2 : ∀ i, ∃ h, h ≠ l ∧ h ≠ i ∧ rr col h = 2
  ds : ∀ h, h ≠ l → rr col h = 2 → |u h| ≠ |u c|
  op : ∀ k k', k ≤ 2 → k' ≤ 2 → (sig n 2 0 0 (u a) k).1 * (sig n 2 0 0 (u c) k').1 < 0

/-- **Five robots, two colours, two followers of the leader's colour equally far out**: such a team. -/
theorem duo_of (C : Fix col x y e l) (h5 : n = 5) (k2 : (palette col).card = 2) (al : a ≠ l) (ra : rr col a = 1) (rl : rr col l = 2)
    (hf : f ≠ l) (hg : g ≠ l) (hfg : f ≠ g) (rf : rr col f = 2) (rg : rr col g = 2) (hd : |(x f).1| = |(x g).1|) :
    ∃ c, Duo col (fun j => (x j).1) l a c := by
  subst h5
  obtain ⟨c, c1, c2⟩ := C.tw a
  have rc : rr col c = 1 := by rw [← ra]; unfold rr; rw [c2]
  have cl : c ≠ l := fun h => by rw [h, rl] at rc; omega
  have af : a ≠ f := fun h => by rw [h, rf] at ra; omega
  have ag : a ≠ g := fun h => by rw [h, rg] at ra; omega
  have cf : c ≠ f := fun h => by rw [h, rf] at rc; omega
  have cg : c ≠ g := fun h => by rw [h, rg] at rc; omega
  have all : ∀ j, j ≠ l → j ≠ a → j ≠ c → j = f ∨ j = g := fun j j1 j2 j3 => by
    have hu : ({l, a, c, f, g} : Finset (Fin 5)) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Fintype.card_fin, Finset.card_insert_of_notMem (by simp [al.symm, cl.symm, hf.symm, hg.symm]), Finset.card_insert_of_notMem (by simp [c1.symm, af, ag]),
        Finset.card_insert_of_notMem (by simp [cf, cg]), Finset.card_insert_of_notMem (by simp [hfg]), Finset.card_singleton]
    have hj := Finset.mem_univ j
    rw [← hu] at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with h | h | h | h
    · exact absurd h j1
    · exact absurd h j2
    · exact absurd h j3
    · exact h
  have place : ∀ j, j ≠ l → |(x j).1| = 1 ∨ |(x j).1| = 2 := fun j hj => by
    have h1 := SevenSpanOdd.col_at C.hc (C.inn hj)
    have h3 := foll_zero C.ho C.hn C.hc C.hl hj
    have h4 : half 5 = 2 := by unfold half; norm_num
    rw [h4] at h1
    have h5 := (e j).isLt
    generalize ((e j : Fin 5) : ℕ) = p at h1 h5
    interval_cases p <;> norm_num at h1
    · right; rw [h1]; norm_num
    · left; rw [h1]; norm_num
    · exact absurd h1 h3
    · left; rw [h1]; norm_num
    · right; rw [h1]; norm_num
  have dc : |(x f).1| ≠ |(x c).1| := fun h => no_three (a := a) C cl fun j j1 j2 j3 => by
    rcases all j j1 j2 j3 with rfl | rfl
    · exact h
    · rw [← hd]; exact h
  have da : |(x f).1| ≠ |(x a).1| := fun h => no_three (a := c) C al fun j j1 j2 j3 => by
    rcases all j j1 j3 j2 with rfl | rfl
    · exact h
    · rw [← hd]; exact h
  have eac : |(x a).1| = |(x c).1| := by
    rcases place f hf with p | p <;> rcases place a al with p' | p' <;> rcases place c cl with p'' | p'' <;>
      first
        | exact absurd (p.trans p'.symm) da
        | exact absurd (p.trans p''.symm) dc
        | exact p'.trans p''.symm
  have opp : (x a).1 = -(x c).1 :=
    (SevenSpanMid.abs_cases C.ho C.hn C.hc C.hl al cl eac).resolve_left (Ne.symm c1)
  refine ⟨c, k2, al, cl, c1, ra, rc, rl, fun j j1 j2 j3 => ?_, fun i => ?_, fun h h1 h3 => ?_, fun k k' q1 q2 => ?_⟩
  · rcases all j j1 j2 j3 with rfl | rfl
    · exact rf
    · exact rg
  · by_cases h : f = i
    · exact ⟨g, hg, fun h' => hfg (h.trans h'.symm), rg⟩
    · exact ⟨f, hf, h, rf⟩
  · rcases all h h1 (fun h' => by rw [h', ra] at h3; omega) (fun h' => by rw [h', rc] at h3; omega) with rfl | rfl
    · exact dc
    · show |(x h).1| ≠ _; rw [← hd]; exact dc
  · show (sig 5 2 0 0 (x a).1 k).1 * (sig 5 2 0 0 (x c).1 k').1 < 0
    have z : (x c).1 ≠ 0 := foll_zero C.ho C.hn C.hc C.hl cl
    have pc : ∀ k : ℕ, k ≤ 2 → 0 < Real.cos (((|(x c).1| - 1) * 2 + k) * (Real.pi / 10)) := fun k hk => by
      have e1 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
      have e2 : (k : ℝ) ≤ 2 := by exact_mod_cast hk
      refine cos_five ?_ ?_ <;> rcases place c cl with p | p <;> rw [p] <;> linarith
    rw [sig_five, sig_five, opp, abs_neg]
    have p1 := div_pos (pc k q1) three_pos
    have p2 := div_pos (pc k' q2) three_pos
    rcases lt_or_gt_of_ne z with hz | hz
    · rw [Real.sign_of_neg hz, Real.sign_of_pos (neg_pos.2 hz)]; nlinarith [mul_pos p1 p2]
    · rw [Real.sign_of_pos hz, Real.sign_of_neg (neg_neg_of_pos hz)]; nlinarith [mul_pos p1 p2]

namespace Duo

variable (D : Duo col u l a c)
include D

theorem kc : ((palette col).card : ℝ) = 2 := by rw [D.k2]; norm_num

theorem num (j : Fin n) : (rr col j = 1 ∧ ((rr col j : ℕ) : ℝ) = 1) ∨ (rr col j = 2 ∧ ((rr col j : ℕ) : ℝ) = 2) := by
  have h1 : 1 ≤ rr col j := rk_pos (mem_palette col j)
  have h3 : rr col j ≤ 2 := by rw [← D.k2]; exact rk_le _ _
  have : rr col j = 1 ∨ rr col j = 2 := by omega
  rcases this with h | h
  · exact .inl ⟨h, by rw [h]; norm_num⟩
  · exact .inr ⟨h, by rw [h]; norm_num⟩

theorem a1 : ((rr col a : ℕ) : ℝ) = 1 := by rw [D.ra]; norm_num

theorem c1 : ((rr col c : ℕ) : ℝ) = 1 := by rw [D.rc]; norm_num

/-- A signal point for `a` and one for `c` are on different sides. -/
theorem side {Ξ Ξ' : ℝ} {k k' : ℕ} (k2 : k ≤ 2) (k2' : k' ≤ 2) : (sig n 2 0 Ξ (u a) k).1 * (sig n 2 0 Ξ' (u c) k').1 < 0 := D.op k k' k2 k2'

end Duo

/-! ## The bounds that hold at every time -/

/-- **Bounds on the places and targets**: the followers are at most `11/4` and at least `5/4` below the level, those of the last rank not above their row; the leader
goes outwards, or down the middle column, or home.  `a` may be above its right row.  A follower goes up only if the leader is on the lowest row or below it, or it is `a`,
less than `1/4` below its right row or higher. -/
structure Bs (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (u : Fin n → ℝ) (l : Fin n) (v : ℝ) (a : Fin n) : Prop where
  ab : ∀ j, j ≠ l → (x j).1 = u j
  fx : ∀ j, j ≠ l → v - 11 / 4 ≤ (x j).2 ∧ (x j).2 ≤ v - 5 / 4
  fy : ∀ j, j ≠ l → v - 11 / 4 ≤ (y j).2 ∧ (y j).2 ≤ v - 5 / 4
  lo : ∀ j, j ≠ l → rr col j = 2 → (x j).2 ≤ v - 5 / 2 ∧ (y j).2 ≤ v - 5 / 2
  xl : v - 35 / 4 ≤ (x l).2 ∧ (x l).2 ≤ v
  yl : v - 35 / 4 ≤ (y l).2 ∧ (y l).2 ≤ v
  hh : Hh x y l v
  up : (x l).1 = 0 → (y l).2 ≤ (x l).2 ∨ v - 5 / 2 < (x l).2
  rs : ∀ j, j ≠ l → (x j).2 < (y j).2 → Dw x y l v ∨ (j = a ∧ v - 7 / 4 ≤ (x a).2)
  ld : Go x y l ∨ Hm col x y l v

namespace Bs

variable (I : Bs col x y u l v a) (D : Duo col u l a c) (C : Fix col x y e l)
include I D

theorem last : ∃ g, g ≠ l ∧ rr col g = 2 ∧ v - 11 / 4 ≤ (x g).2 ∧ (x g).2 ≤ v - 5 / 2 ∧ (y g).2 ≤ v - 5 / 2 := by
  obtain ⟨g, g1, -, g2⟩ := D.h2 a
  exact ⟨g, g1, g2, (I.fx g g1).1, (I.lo g g1 g2).1, (I.lo g g1 g2).2⟩

include C

/-- **No homecoming.** -/
theorem no_home (H : ℝ) : ¬ SevenOver.HomeX x H := fun ⟨h1, h2, b', l', hl', hne⟩ => by
  obtain ⟨rfl, rfl⟩ := C.ld hl'
  obtain ⟨g, g1, -, hx1, hx2, -⟩ := I.last D
  obtain ⟨⟨-, h4⟩, h5⟩ := h2 0 l' C.hl
  rw [offs_mid] at h4 h5
  have hf := h1 g (C.inn g1)
  have := abs_nonneg (x l').1
  rcases I.hh (.inl hne) (.inl h4) with ⟨p, -⟩ | ⟨-, -, j, j1, p, -⟩ | ⟨p, -, -⟩
  · linarith
  · linarith [h1 j (C.inn j1)]
  · linarith

/-- **A complete break is settled.** -/
theorem settled (h : ∃ h, WaitAt n (Finset.univ.image x) h) : Settled x y := by
  obtain ⟨h, h1, h3⟩ := SevenMixed.wait_x.1 h
  obtain ⟨h1, h2⟩ := h1 0 l C.hl
  rw [offs_mid] at h1
  obtain ⟨g, g1, -, g2, g3, -⟩ := I.last D
  have hg := h3 g (C.inn g1)
  have h0 : (x l).1 ≠ 0 := fun h => by rw [h, abs_zero] at h1; norm_num at h1
  have key : |(y l).1| = 2 / 5 ∧ (x l).2 ≤ v - 13 / 4 := by
    rcases I.hh (.inl h0) (.inl h1.le) with ⟨p, -⟩ | ⟨-, p, -⟩ | ⟨p, -, q⟩
    · linarith
    · linarith
    refine ⟨le_antisymm (q h1.le) ?_, p⟩
    rcases I.ld with (⟨-, o⟩ | ⟨h, -⟩) | ⟨q, hq, t, t', t0, t1, t2, p1, -⟩
    · exact o.far h1.ge
    · exact absurd h h0
    · linarith [(C.ray hq (t0.trans t1) t2 p1).2.2.2]
  intro b' l' hb
  obtain ⟨rfl, rfl⟩ := C.ld hb
  refine ⟨⟨by rw [offs_mid]; exact h1, by rw [offs_mid]; exact key.1⟩, fun f hf => ⟨by rw [h2]; exact h3 f hf, ?_⟩⟩
  linarith [(I.fy f ((foll_iff C.ho C.hn C.hc C.hl).1 hf)).1, key.2]

omit D in
/-- **A move keeps the bounds.** -/
theorem move (h : Mv x y x') (C' : Fix col x' y e l) : Bs col x' y u l v a := by
  obtain ⟨β, b0, b1, hβ⟩ := h l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  have e2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hβ]; rfl
  have sg : ∀ {q}, q ≠ l → signalFor col x' 0 v q = signalFor col x 0 v q := fun hq => by unfold signalFor; rw [C.same C' hq]
  have hm : Hm col x y l v → Hm col x' y l v ∧ v - 1 / 3 ≤ (x' l).2 ∧ v - 1 / 3 ≤ (y l).2 := fun ⟨q, hq, t, t', t0, t1, t2, p1, p2⟩ => by
    have e3 : x' l = onWay 0 v (signalFor col x 0 v q) (t + β * (t' - t)) := by rw [hβ, p1, p2, way_ray]
    have s0 : t' ≤ t + β * (t' - t) := by nlinarith
    have s1 : t + β * (t' - t) ≤ t := by nlinarith
    exact ⟨⟨q, hq, _, t', t0, s0, s1.trans t2, by rw [sg hq]; exact e3, by rw [sg hq]; exact p2⟩,
      (C.ray hq (t0.trans s0) (s1.trans t2) e3).2.1, (C.ray hq t0 (t1.trans t2) p2).2.1⟩
  have hh : (((x l).1 ≠ 0 ∧ Out (x l) (y l) (fun _ : Fin n => False) x) ∨ (x l).1 = 0) → Hh x' y l v := fun G hne hx => by
    have hne' : (x l).1 ≠ 0 ∨ (y l).1 ≠ 0 := by
      by_contra hno
      push Not at hno
      rcases hne with h | h
      · exact h (by rw [e1, hno.1, hno.2]; ring)
      · exact h hno.2
    have hx' : |(x l).1| ≤ 2 / 5 ∨ |(y l).1| ≤ 2 / 5 := by
      rcases G with ⟨-, h1⟩ | h0
      swap
      · left; rw [h0, abs_zero]; norm_num
      by_contra hno
      push Not at hno
      obtain ⟨n1, n2⟩ := hno
      have hx := hx.resolve_right (not_le.2 n2)
      rw [e1, (mix_abs h1.side b0 b1).1] at hx
      nlinarith [mul_nonneg b0 (sub_nonneg.2 n2.le), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 n1.le)]
    rcases I.hh hne' hx' with ⟨p1, p2⟩ | ⟨p1, p2, j, j1, j2, j3⟩ | ⟨p1, p2, p3⟩
    · exact .inl ⟨h.ge p1 p2, p2⟩
    · have e4 : (x' l).2 = (x l).2 := by rw [e2, p1]; ring
      exact .inr (.inl ⟨by rw [e4]; exact p1, by rw [e4]; exact p2, j, j1, by rw [e4]; exact mv_lt h j2 j3, by rw [e4]; exact j3⟩)
    · refine .inr (.inr ⟨h.le p1 p2, p2, fun h5 => ?_⟩)
      by_contra h6
      rcases G with ⟨-, h1⟩ | h0
      · by_cases h7 : |(x l).1| ≤ 2 / 5
        · exact h6 (p3 h7)
        · rw [not_le] at h6 h7
          rw [e1, (mix_abs h1.side b0 b1).1] at h5
          nlinarith [mul_nonneg b0 (sub_nonneg.2 h6.le), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h7.le)]
      · exact h6 (p3 (by rw [h0, abs_zero]; norm_num))
  refine ⟨fun j hj => (C.same C' hj).trans (I.ab j hj), fun j hj => ⟨h.ge (I.fx j hj).1 (I.fy j hj).1, h.le (I.fx j hj).2 (I.fy j hj).2⟩,
    I.fy, fun j hj hr => ⟨h.le (I.lo j hj hr).1 (I.lo j hj hr).2, (I.lo j hj hr).2⟩,
    ⟨h.ge I.xl.1 I.yl.1, h.le I.xl.2 I.yl.2⟩, I.yl, ?_, fun h0 => ?_, fun j hj hlt => ?_, ?_⟩
  · rcases I.ld with (G | ⟨h0, -⟩) | H
    · exact hh (.inl G)
    · exact hh (.inr h0)
    · exact fun _ _ => .inl (hm H).2
  · by_cases hx0 : (x l).1 = 0
    · rcases I.up hx0 with h1 | h1
      · exact .inl (by rw [e2]; nlinarith)
      · rcases le_or_gt (y l).2 (x l).2 with h3 | h3
        · exact .inl (by rw [e2]; nlinarith)
        · exact .inr (by rw [e2]; nlinarith)
    · rcases I.ld with (⟨-, o⟩ | ⟨h1, -⟩) | H
      · have := (out_step (x := x) o b0 b1).side
        rw [← hβ, h0, mul_zero] at this; exact absurd this (lt_irrefl _)
      · exact absurd h1 hx0
      · exact .inr (by linarith [(hm H).2.1])
  · have hlt' := not_le.1 fun h' => absurd (h.ge h' le_rfl) (not_le.2 hlt)
    rcases I.rs j hj hlt' with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · exact .inl ⟨h.le h1 h3, h3⟩
    · rw [h1] at hlt'
      exact .inr ⟨h1, h.ge h3 (h3.trans hlt'.le)⟩
  · exact I.ld.imp (fun G => G.move h) fun H => (hm H).1

omit C in
/-- Follower `i` with a new target. -/
theorem put (hi : i ≠ l) (hy : ∀ j, j ≠ i → y' j = y j) (h1 : v - 11 / 4 ≤ (y' i).2 ∧ (y' i).2 ≤ v - 5 / 4)
    (h3 : rr col i = 2 → (y' i).2 ≤ v - 5 / 2) (h4 : (y' i).2 ≤ (x i).2 ∨ Dw x y l v ∨ (i = a ∧ v - 7 / 4 ≤ (x a).2)) : Bs col x y' u l v a := by
  have hl := hy l hi.symm
  refine ⟨I.ab, I.fx, fun j hj => ?_, fun j hj hr => ?_, I.xl, by rw [hl]; exact I.yl, fun hne hx => ?_, by rw [hl]; exact I.up, fun j hj hlt => ?_, ?_⟩
  · by_cases h : j = i
    · subst h; exact h1
    · rw [hy j h]; exact I.fy j hj
  · by_cases h : j = i
    · subst h; exact ⟨(I.lo j hj hr).1, h3 hr⟩
    · rw [hy j h]; exact I.lo j hj hr
  · rw [hl] at hne hx ⊢
    refine (I.hh hne hx).imp_right (Or.imp_left fun ⟨p1, p2, j, j1, j2, j3⟩ => ⟨p1, p2, ?_⟩)
    by_cases h : j = i
    · subst h
      rcases h4 with h4 | ⟨h4, -⟩ | ⟨h4, h4'⟩
      · exact ⟨j, j1, j2, by linarith⟩
      · linarith
      · obtain ⟨g, g1, g2, -, g4, g5⟩ := I.last D
        have hg : g ≠ j := fun h => by have := D.ra; rw [← h4, ← h, g2] at this; omega
        rw [← h4] at h4'
        exact ⟨g, g1, by linarith, by rw [hy g hg]; linarith⟩
    · exact ⟨j, j1, j2, by rw [hy j h]; exact j3⟩
  · unfold Dw
    rw [hl]
    by_cases h : j = i
    · subst h; exact h4.resolve_left (not_le.2 hlt)
    · rw [hy j h] at hlt; exact I.rs j hj hlt
  · have := I.ld
    unfold Go Hm at this ⊢
    rw [hl]; exact this

omit D C in
/-- The leader with a new target. -/
theorem steer (hy : ∀ j, j ≠ l → y' j = y j) (h1 : v - 35 / 4 ≤ (y' l).2 ∧ (y' l).2 ≤ v) (h2 : Hh x y' l v)
    (h3 : (x l).1 = 0 → (y' l).2 ≤ (x l).2 ∨ v - 5 / 2 < (x l).2) (h4 : (x l).2 ≤ v - 5 / 2 → (y' l).2 ≤ v - 5 / 2)
    (h5 : Go x y' l ∨ Hm col x y' l v) : Bs col x y' u l v a :=
  ⟨I.ab, I.fx, fun j hj => by rw [hy j hj]; exact I.fy j hj, fun j hj hr => by rw [hy j hj]; exact I.lo j hj hr,
    I.xl, h1, h2, h3, fun j hj hlt => by rw [hy j hj] at hlt; exact (I.rs j hj hlt).imp_left fun h => ⟨h.1, h4 h.1⟩, h5⟩

omit D C in
/-- The leader stays. -/
theorem stay (hy : ∀ j, j ≠ l → y' j = y j) (h : y' l = x l) (hyl : y l = x l) : Bs col x y' u l v a := by
  have : y' = y := funext fun j => by
    by_cases hj : j = l
    · rw [hj, h, hyl]
    · exact hy j hj
  rw [this]; exact I

omit D C in
/-- **The rule of the break beside the middle column, while a follower is more than `3/4` below the leader**: outwards at the same height. -/
theorem flat (hy : ∀ j, j ≠ l → y' j = y j) (h0 : (x l).1 ≠ 0) (hlt : |(x l).1| < 2 / 5) (hg : ∃ g, g ≠ l ∧ (x g).2 < (x l).2 - 3 / 4) (K : Brk col x l (y' l)) :
    Bs col x y' u l v a ∧ Out (x l) (y' l) (fun _ : Fin n => False) x ∧ (y' l).2 = (x l).2 := by
  obtain ⟨g, g1, g2⟩ := hg
  have z2 : (y' l).2 = (x l).2 := le_antisymm K.le (not_lt.1 fun h => by linarith [K.dn hlt h g g1])
  have hO : Out (x l) (y' l) (fun _ : Fin n => False) x := (K.out h0).mono fun j hj => hj.elim
  have hg := (I.fx g g1).1
  refine ⟨I.steer hy (by rw [z2]; exact I.xl) (fun _ _ => ?_) (fun h => absurd h h0) (fun h => by rw [z2]; exact h) (.inl (.inl ⟨h0, hO⟩)), hO, z2⟩
  rcases I.hh (.inl h0) (.inl hlt.le) with ⟨p1, -⟩ | ⟨-, p2, j, j1, j2, j3⟩ | ⟨p1, -, -⟩
  · exact .inl ⟨p1, by rw [z2]; exact p1⟩
  · exact .inr (.inl ⟨z2, p2, j, j1, j2, by rw [hy j j1]; exact j3⟩)
  · linarith

/-- **The leader breaks beside the middle column.** -/
theorem lead_brk (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hy : ∀ j, j ≠ l → y' j = y j) (h0 : (x l).1 ≠ 0) (hS : ¬ Snd col x l)
    (hT : Turn col x l ρ (y' l)) :
    Bs col x y' u l v a ∧ Out (x l) (y' l) (fun _ : Fin n => False) x ∧ (y' l).2 ≤ (x l).2 ∧
      (|(x l).1| < 2 / 5 → v - 1 / 3 ≤ (x l).2 → (y' l).2 = (x l).2) := by
  have K' : Brk col x l (y' l) := by
    rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, V, h1, h2, h3⟩ | K' | ⟨h, -⟩
    · exfalso
      refine I.no_home D C V ⟨fun f hf => h1 f ((foll_iff C.ho C.hn C.hc C.hl).1 hf), fun b' l' hb => ?_, 0, l, C.hl, h0⟩
      obtain ⟨rfl, rfl⟩ := C.ld hb
      rw [offs_mid]
      exact ⟨⟨abs_nonneg _, h2⟩, h3⟩
    · exact K'
    · exact absurd h hS
  obtain ⟨g, g1, -, g2, g3, -⟩ := I.last D
  by_cases low : |(x l).1| < 2 / 5 ∧ ∃ g, g ≠ l ∧ (x g).2 < (x l).2 - 3 / 4
  · obtain ⟨h1, h3, h4⟩ := I.flat hy h0 low.1 low.2 K'
    exact ⟨h1, h3, h4.le, fun _ _ => h4⟩
  have hO : Out (x l) (y' l) (fun _ : Fin n => False) x := (K'.out h0).mono fun j hj => hj.elim
  refine ⟨?_, hO, K'.le, fun h1 h3 => absurd ⟨h1, g, g1, by linarith⟩ low⟩
  obtain ⟨β, s, w, t, ⟨b0, b1⟩, hs, ⟨⟨j, j1, jw⟩, hw⟩, ⟨e1, e2⟩, -, hB⟩ := breaks_low C hS hW (I.no_home D C) hT
  have hwg := hw g g1
  have hj := I.fx j j1
  rw [D.kc] at hB
  have as : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hge := K'.ge (v - 11 / 4) (fun j hj => (I.fx j hj).1) (by rw [D.kc]; linarith [I.xl.1])
  rw [D.kc] at hge
  refine I.steer hy ⟨by linarith, K'.le.trans I.xl.2⟩ (fun _ hp => ?_) (fun h => absurd h h0) (fun h => K'.le.trans h) (.inl (.inl ⟨h0, hO⟩))
  have hx : |(x l).1| = 2 / 5 → (y' l).2 = (x l).2 := fun h => by
    rcases hB with ⟨-, h'⟩ | ⟨h', -⟩
    · rw [e2, h', mul_zero, add_zero]
    · exact absurd h h'
  by_cases hx1 : |(x l).1| ≤ 2 / 5
  · rcases I.hh (.inl h0) (.inl hx1) with ⟨p1, -⟩ | ⟨-, p2, i, i1, i2, i3⟩ | ⟨p1, -, -⟩
    · have h : |(x l).1| = 2 / 5 := le_antisymm hx1 (not_lt.1 fun h => low ⟨h, g, g1, by linarith⟩)
      exact .inl ⟨p1, by rw [hx h]; exact p1⟩
    · have h : |(x l).1| = 2 / 5 := le_antisymm hx1 (not_lt.1 fun h => low ⟨h, i, i1, i2⟩)
      exact .inr (.inl ⟨hx h, p2, i, i1, i2, by rw [hy i i1]; exact i3⟩)
    · refine .inr (.inr ⟨p1, K'.le.trans p1, fun _ => ?_⟩)
      rcases hB with ⟨h, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, ⟨⟨-, h⟩, -⟩ | ⟨-, rfl⟩⟩⟩
      · exfalso
        refine hW (SevenMixed.wait_x.2 ⟨(x l).2, fun b' l' hb => ?_, fun q hq => ?_⟩)
        · obtain ⟨rfl, rfl⟩ := C.ld hb
          exact ⟨by rw [offs_mid]; exact h, rfl⟩
        · linarith [(I.fx q ((foll_iff C.ho C.hn C.hc C.hl).1 hq)).1]
      · have := SevenOddHeld.abs_mix (X := (x l).1) (Y := 0 + s * (2 / 5)) b0 b1
        rw [← e1] at this
        have h5 : |0 + s * (2 / 5)| = 2 / 5 := by rw [zero_add, abs_mul, as, one_mul]; norm_num
        rw [h5] at this
        nlinarith
      · linarith
      · simp only [sub_self, mul_zero, add_zero] at e1
        rw [e1]; exact hx1
  · have hz := hp.resolve_left hx1
    rw [not_le] at hx1
    rcases hB with ⟨h, -⟩ | ⟨-, ⟨h, rfl⟩ | ⟨-, ⟨⟨h, -⟩, -⟩ | ⟨-, rfl⟩⟩⟩
    · linarith
    · have h3 : (y' l).2 = (x l).2 := by rw [e2]; simp
      exact .inr (.inr ⟨by linarith, by linarith, fun h => absurd h (not_le.2 hx1)⟩)
    · linarith
    · simp only [sub_self, mul_zero, add_zero] at e1
      rw [e1] at hz; linarith

/-- **The leader breaks on the middle column.** -/
theorem mid_brk (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hy : ∀ j, j ≠ l → y' j = y j) (h0 : (x l).1 = 0) (hS : ¬ Snd col x l)
    (hT : Turn col x l ρ (y' l)) : Bs col x y' u l v a ∧ (y' l).2 ≤ (x l).2 ∧ (v - 1 / 3 ≤ (x l).2 → (y' l).2 = (x l).2) := by
  obtain ⟨X1, X2⟩ := I.xl
  obtain ⟨β, s, w, t, ⟨b0, b1⟩, hs, ⟨⟨j, j1, jw⟩, hw⟩, ⟨e1, e2⟩, -, hB⟩ := breaks_low C hS hW (I.no_home D C) hT
  obtain ⟨g, g1, -, g2, g3, -⟩ := I.last D
  have hwg := hw g g1
  have hj := I.fx j j1
  rw [h0] at e1
  rw [D.kc, h0, abs_zero] at hB
  have as : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  rcases hB with ⟨h, -⟩ | ⟨-, ⟨h, rfl⟩ | ⟨h, ⟨⟨-, h'⟩, rfl⟩ | ⟨h', rfl⟩⟩⟩
  · norm_num at h
  · -- far below
    simp only at e1 e2
    have z2 : (y' l).2 = (x l).2 := by rw [e2]; ring
    have z1 : (y' l).1 = β * s * (2 / 5) := by rw [e1]; ring
    have za : |(y' l).1| ≤ 2 / 5 := by rw [z1, abs_mul, abs_mul, as, abs_of_nonneg b0, abs_of_pos (by norm_num : (0 : ℝ) < 2 / 5)]; linarith
    exact ⟨I.steer hy (by rw [z2]; exact I.xl) (fun _ _ => .inr (.inr ⟨by linarith, by linarith, fun _ => za⟩)) (fun _ => .inl z2.le) (fun h => by rw [z2]; exact h)
      (.inl (.inr ⟨h0, .inr z2.le⟩)), z2.le, fun _ => z2⟩
  · -- sideways
    simp only at e1 e2
    have z2 : (y' l).2 = (x l).2 := by rw [e2]; ring
    have hv : v - 2 < (x l).2 := by linarith
    have wit : ∃ g, g ≠ l ∧ (x g).2 < (x l).2 - 3 / 4 ∧ (y g).2 < (x l).2 - 3 / 4 := by
      by_cases hge : (y j).2 < (x l).2 - 3 / 4
      · exact ⟨j, j1, by linarith, hge⟩
      rcases I.rs j j1 (by linarith [not_lt.1 hge]) with ⟨h, -⟩ | ⟨h, h3⟩
      · linarith
      · rw [← h] at h3
        obtain ⟨q, q1, q2, -, q4, q5⟩ := I.last D
        exact ⟨q, q1, by linarith, by linarith⟩
    obtain ⟨q, q1, q2, q3⟩ := wit
    exact ⟨I.steer hy (by rw [z2]; exact I.xl) (fun _ _ => .inr (.inl ⟨z2, hv, q, q1, q2, by rw [hy q q1]; exact q3⟩)) (fun _ => .inl z2.le) (fun h => by rw [z2]; exact h)
      (.inl (.inr ⟨h0, .inr z2.le⟩)), z2.le, fun _ => z2⟩
  · -- straight down
    simp only at e1 e2
    have z1 : (y' l).1 = 0 := by rw [e1]; ring
    have hw6 : w < 6 := by linarith [not_le.1 h]
    have hwl : -(3 / 4) ≤ w := by
      by_contra hlt
      exact h' ⟨by norm_num, by linarith [not_le.1 hlt]⟩
    have z2 : (y' l).2 ≤ (x l).2 := by rw [e2]; nlinarith
    have z3 : v - 35 / 4 ≤ (y' l).2 := by rw [e2]; nlinarith
    exact ⟨I.steer hy ⟨z3, z2.trans X2⟩ (fun h => absurd h (by push Not; exact ⟨h0, z1⟩)) (fun _ => .inl z2) (fun h => z2.trans h)
      (.inl (.inr ⟨h0, .inr z2⟩)), z2, fun h => by linarith⟩

end Bs

namespace Bs

variable (I : Bs col x y u l v a) (D : Duo col u l a c) (C : Fix col x y e l)
include I D C

omit D C in
/-- **The heights at which a leader near the middle column can be.** -/
theorem gap (h0 : (x l).1 ≠ 0) (h1 : |(x l).1| ≤ 2 / 5) (h3 : v - 13 / 4 < (x l).2) : v - 2 < (x l).2 := by
  rcases I.hh (.inl h0) (.inl h1) with ⟨p, -⟩ | ⟨-, p, -⟩ | ⟨p, -, -⟩ <;> linarith

omit D C in
/-- **The level of a view beside the middle column** is at most `1/4` below `v`, and all followers that are good for it are on their rows. -/
theorem level (hi : ∃ h, h ≠ l ∧ h ≠ i ∧ rr col h = 2) (h0 : (x l).1 ≠ 0) (h1 : |(x l).1| ≤ 1 / 3) (h3 : Ξ - 1 / 3 ≤ (x l).2 ∧ (x l).2 ≤ Ξ)
    (hG : ∀ j, j ≠ l → j ≠ i → Gd col x Ξ j) : (v - 1 / 4 ≤ Ξ ∧ Ξ ≤ v) ∧ ∀ j, j ≠ l → j ≠ i → (x j).2 = Ξ - rr col j - 1 / 2 := by
  obtain ⟨h, g1, g2, g3⟩ := hi
  have hx := (I.fx h g1).1
  have hx' := (I.lo h g1 g3).1
  have key : v - 1 / 4 ≤ Ξ ∧ Ξ ≤ v := by
    rcases hG h g1 g2 with p | p
    · have := I.gap h0 (by linarith) (by linarith)
      linarith
    · rw [row_eq, g3] at p; push_cast at p
      exact ⟨by linarith, by linarith⟩
  refine ⟨key, fun j j1 j2 => ?_⟩
  rcases hG j j1 j2 with p | p
  · linarith [(I.fx j j1).2]
  · rw [row_eq] at p; exact p

/-- **A follower that is called.** -/
theorem called (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (h0 : (x l).1 ≠ 0) (hρ : 0 < ρ) (hT : Turn col x i ρ (y' i)) (hz : y' i ≠ x i) :
    ∃ (Ξ : ℝ) (k : ℕ), (1 ≤ k ∧ k ≤ 2) ∧ (v - 1 / 4 ≤ Ξ ∧ Ξ ≤ v) ∧ x l = sig n 2 0 Ξ (u i) k ∧ (∀ j, j ≠ l → j ≠ i → (x j).2 = Ξ - rr col j - 1 / 2) ∧
      Ξ - k - 1 / 2 ≤ (y' i).2 ∧ (y' i).2 < (x i).2 ∧ ((y' i).2 = Ξ - k - 1 / 2 ∨ ρ ≤ (x i).2 - (y' i).2) := by
  have hL : Look col x i (y' i) := by
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  obtain ⟨-, Ξ, k, k1, k2, hs, hd⟩ := (goal C hi hW hT hz).resolve_left fun h => h0 h.1
  obtain ⟨Ξ', k', p1, p2, p3, hG, r1, r2, z1, z2, z3⟩ := (SevenSpanMid.call_look C.ho C.hn C.hc C.hl h0 hi hW hL).resolve_left hz
  obtain ⟨d1, d2, d3, -, d5⟩ := C.facts hi p1 p2 p3
  obtain ⟨-, ek⟩ := C.dec hi hi k1 k2 p1 p2 hs p3
  have eΞ : Ξ = Ξ' := by
    rw [ek] at hs
    have := congrArg Prod.snd (hs.symm.trans p3)
    unfold sig at this; simp only at this; linarith
  subst eΞ
  subst ek
  have hlt : (y' i).2 < (x i).2 := lt_of_le_of_ne z3 fun h => hz (Prod.ext z1 h)
  obtain ⟨hv, hR⟩ := I.level (D.h2 i) h0 d5.le ⟨d3.le, d2.le⟩ hG
  rw [D.k2] at k2 p3
  unfold row at z2 hd
  exact ⟨Ξ, k, ⟨k1, k2⟩, hv, by rw [p3, I.ab i hi], hR, by linarith, hlt, hd.imp (fun h => by linarith)
    fun h => (sq_le_sq₀ hρ.le (by linarith)).1 (by nlinarith [h])⟩

/-- **A good view of the leader beside the middle column**: it stays; or it breaks, at the same height; or all followers are on their rows for a level `Ξ`, and then it
goes home or outwards. -/
theorem serve (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hy : ∀ j, j ≠ l → y' j = y j) (h0 : (x l).1 ≠ 0) (hS : Snd col x l)
    (hT : Turn col x l ρ (y' l)) : v - 7 / 12 ≤ (x l).2 ∧ (y' l = x l ∨ (Bs col x y' u l v a ∧ Out (x l) (y' l) (fun _ : Fin n => False) x ∧ (y' l).2 = (x l).2) ∨
      ∃ Ξ, (v - 1 / 4 ≤ Ξ ∧ Ξ ≤ v) ∧ (∀ j, j ≠ l → (x j).2 = Ξ - rr col j - 1 / 2) ∧
        ∃ q, q ≠ l ∧ ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ x l = onWay 0 Ξ (signalFor col x 0 Ξ q) t ∧
          (Ξ = v → Bs col x y' u l v a ∧ (v - 1 / 3 ≤ (x l).2 ∧ v - 1 / 3 ≤ (y' l).2) ∧ (y' l = x l ∨ Out (x l) (y' l) (fun _ : Fin n => False) x ∨ Hm col x y' l v))) := by
  obtain ⟨-, Ξ, hSr⟩ := SevenOdd.seen_off C.ho C.hn C.hc C.hl h0 hS
  obtain ⟨q, hq, ⟨t, t0, t1, ht⟩, -, hf⟩ := id hSr
  obtain ⟨r0, r1, r2, r3⟩ := C.ray hq t0 t1 ht
  -- a follower of the last rank that is not between
  have hlev : v - 1 / 4 ≤ Ξ ∧ Ξ ≤ v := by
    obtain ⟨g, g1, -, g3⟩ := D.h2 l
    obtain ⟨h, h1, h2, h3⟩ := D.h2 g
    have key : ∀ j, j ≠ l → rr col j = 2 → Gd col x Ξ j → v - 1 / 4 ≤ Ξ ∧ Ξ ≤ v := fun j j1 j2 p => by
      have hx := (I.fx j j1).1
      have hx' := (I.lo j j1 j2).1
      rcases p with p | p
      · have := I.gap h0 (by linarith) (by linarith)
        linarith
      · rw [row_eq, j2] at p; push_cast at p
        exact ⟨by linarith, by linarith⟩
    rcases or_assoc.2 (hf g g1) with p | ⟨-, -, p⟩
    · exact key g g1 g3 p
    rcases or_assoc.2 (hf h h1) with p' | ⟨-, -, p'⟩
    · exact key h h1 h3 p'
    · exact absurd (C.dec h1 g1 (rk_pos (mem_palette col h)) (rk_le _ _) (rk_pos (mem_palette col g)) (rk_le _ _) p' p).1 h2
  obtain ⟨g, g1, -, g2, g3, -⟩ := I.last D
  refine ⟨by linarith, ?_⟩
  rcases lead_see C.ho C.hn C.hc C.hl hW hT with ⟨-, V, h1, h2, h3⟩ | K' | ⟨-, hD⟩
  · exfalso
    refine I.no_home D C V ⟨fun f hf => h1 f ((foll_iff C.ho C.hn C.hc C.hl).1 hf), fun b' l' hb => ?_, 0, l, C.hl, h0⟩
    obtain ⟨rfl, rfl⟩ := C.ld hb
    rw [offs_mid]
    exact ⟨⟨abs_nonneg _, h2⟩, h3⟩
  · exact .inr (.inl (I.flat hy h0 (by linarith) ⟨g, g1, by linarith⟩ K'))
  rcases hD with h | ⟨hG, hD⟩
  · exact .inl h
  right; right
  have hG := hG Ξ h0 hSr
  have hR : ∀ j, j ≠ l → (x j).2 = Ξ - rr col j - 1 / 2 := fun j hj => by
    rcases hG j hj with p | p
    · linarith [(I.fx j hj).2]
    · rw [row_eq] at p; exact p
  refine ⟨Ξ, hlev, hR, q, hq, t, t0, t1, ht, ?_⟩
  rintro rfl
  have hab : ∀ p : ℝ × ℝ, Ξ - 1 / 3 ≤ p.2 → y' l = p → Hh x y' l Ξ := fun p hp h _ _ => .inl ⟨r1, by rw [h]; exact hp⟩
  have fin : Ξ - 1 / 3 ≤ (y' l).2 → (y' l).2 ≤ Ξ → (Go x y' l ∨ Hm col x y' l Ξ) → Bs col x y' u l Ξ a := fun h1 h2 h3 =>
    I.steer hy ⟨by linarith, h2⟩ (hab _ h1 rfl) (fun h => absurd h h0) (fun h => by linarith) h3
  have home : ∀ β, 0 ≤ β → β ≤ 1 → y' l = partWay (x l) (0, Ξ) β → Bs col x y' u l Ξ a ∧ (Ξ - 1 / 3 ≤ (x l).2 ∧ Ξ - 1 / 3 ≤ (y' l).2) ∧
      (y' l = x l ∨ Out (x l) (y' l) (fun _ : Fin n => False) x ∨ Hm col x y' l Ξ) := fun β b0 b1 h => by
    have e0 : ((0 : ℝ), Ξ) = onWay 0 Ξ (signalFor col x 0 Ξ q) 0 := by unfold onWay; simp
    have h : y' l = onWay 0 Ξ (signalFor col x 0 Ξ q) (t + β * (0 - t)) := by rw [h, e0]; nth_rw 1 [ht]; rw [way_ray]
    have s0 : 0 ≤ t + β * (0 - t) := by nlinarith
    have s1 : t + β * (0 - t) ≤ t := by nlinarith
    obtain ⟨-, q1, q2, -⟩ := C.ray hq s0 (s1.trans t1) h
    have H : Hm col x y' l Ξ := ⟨q, hq, t, _, s0, s1, t1, ht, h⟩
    exact ⟨fin q1 q2 (.inr H), ⟨r1, q1⟩, .inr (.inr H)⟩
  have two : ∀ {M : ℝ}, (∀ j, j ≠ l → Gd col x M j) → M = Ξ := fun {M} hM => by
    have e1 := hR g g1
    have e3 := hR a D.al
    have d1 := hM g g1
    have d3 := hM a D.al
    have g4 : rr col g = 2 := by
      rcases D.num g with ⟨-, h⟩ | ⟨h, -⟩
      · rw [h] at e1; linarith
      · exact h
    simp only [Gd, row_eq] at d1 d3
    rw [g4] at e1 d1; rw [D.ra] at e3 d3; push_cast at e1 d1 e3 d3
    rcases d1 with d1 | d1 <;> rcases d3 with d3 | d3 <;> linarith
  rcases hD with ⟨M, hP, h⟩ | ⟨Ξ', hG', β, b0, b1, h⟩
  · obtain ⟨β, b0, b1, h⟩ := h h0
    have hM : M = Ξ - 1 / 2 := by
      obtain ⟨g, g1, -, g3⟩ := (hP.mono (F' := fun j => j ≠ l ∧ j ≠ a) fun j hj => hj.1).exact C.ho C.hn C.hc C.hl D.al
      linarith [hR g g1]
    exact home β b0 b1 (by rw [h, hM, sub_add_cancel])
  obtain rfl := two hG'
  rcases h with ⟨h, -⟩ | ⟨-, g, hg, s, s0, p1, h⟩ | ⟨-, h⟩
  · exact absurd h h0
  swap
  · exact home β b0 b1 h
  obtain ⟨c1, c2, -, -, c5⟩ := C.facts (p := signalFor col x 0 Ξ' g) (Ξ := Ξ') hg (rk_pos (mem_palette col g)) (rk_le _ _) rfl
  have e1 : (x l).1 = s * (signalFor col x 0 Ξ' g).1 := by rw [p1]; unfold onWay; simp only; ring
  have e2 : (x l).2 = Ξ' + s * ((signalFor col x 0 Ξ' g).2 - Ξ') := by rw [p1]; rfl
  have s1 : s ≤ 1 := by
    have : rad Ξ' (x l) = s ^ 2 * (1 / 9) := by rw [← c1]; unfold rad; rw [e1, e2]; ring
    rw [r0] at this
    nlinarith
  have h : y' l = onWay 0 Ξ' (signalFor col x 0 Ξ' g) (s + β * (1 - s)) := by
    rw [h, p1]; unfold partWay onWay; ext <;> simp only <;> ring
  have u0 : s ≤ s + β * (1 - s) := by nlinarith
  have u1 : s + β * (1 - s) ≤ 1 := by nlinarith
  generalize s + β * (1 - s) = w at h u0 u1
  obtain ⟨-, q1, q2, -⟩ := C.ray hg (s0.le.trans u0) u1 h
  have e4 : (y' l).1 = w * (signalFor col x 0 Ξ' g).1 := by rw [h]; unfold onWay; simp only; ring
  have e5 : (y' l).2 = Ξ' + w * ((signalFor col x 0 Ξ' g).2 - Ξ') := by rw [h]; rfl
  have hO : Out (x l) (y' l) (fun _ : Fin n => False) x := by
    refine ⟨?_, fun _ => ⟨?_, by rw [e2, e5]; nlinarith, fun _ _ h => h.elim⟩, fun h' => by linarith⟩
    · have : 0 < (signalFor col x 0 Ξ' g).1 ^ 2 := sq_pos_of_ne_zero fun h' => h0 (by rw [e1, h', mul_zero])
      have := mul_pos (mul_pos s0 (s0.trans_le u0)) this
      rw [e1, e4]; linarith
    · rw [e1, e4, abs_mul, abs_mul, abs_of_pos s0, abs_of_pos (s0.trans_le u0)]
      exact mul_le_mul_of_nonneg_right u0 (abs_nonneg _)
  exact ⟨fin q1 q2 (.inl (.inl ⟨h0, hO⟩)), ⟨r1, q1⟩, .inr (.inl hO)⟩

/-- **A low leader stays low.** -/
theorem low (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hy : ∀ j, j ≠ l → y' j = y j) (hT : Turn col x l ρ (y' l)) (J : Bs col x y' u l v a)
    (h : (x l).2 ≤ v - 5 / 2) : Dw x y' l v := by
  refine ⟨h, ?_⟩
  by_cases h0 : (x l).1 = 0
  · rcases J.up h0 with h' | h' <;> linarith
  · by_cases hS : Snd col x l
    · linarith [(I.serve D C hW hy h0 hS hT).1]
    · linarith [(I.lead_brk D C hW hy h0 hS hT).2.2.1]

end Bs

/-- **A follower `c` has been called for the rank `k`**, and since then the leader goes outwards from the signal point of this call. -/
structure Cl (n : ℕ) (x y : Fin n → ℝ × ℝ) (u : Fin n → ℝ) (l : Fin n) (v : ℝ) (c : Fin n) (k : ℕ) : Prop where
  h0 : (x l).1 ≠ 0
  out : Out (x l) (y l) (fun _ : Fin n => False) x
  bd : Bd (sig n 2 0 v (u c) k) (x l)

theorem sig_of (I : Bs col x y u l v a) (D : Duo col u l a c) (C : Fix col x y e l) (hi : i ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ 2) :
    rad Ξ (sig n 2 0 Ξ (u i) k) = 1 / 9 ∧ (sig n 2 0 Ξ (u i) k).2 < Ξ ∧ |(sig n 2 0 Ξ (u i) k).1| < 1 / 3 := by
  obtain ⟨h1, h2, -, -, h5⟩ := C.facts (p := sig n 2 0 Ξ (u i) k) (Ξ := Ξ) (j := i) (k := k) hi k1 (by rw [D.k2]; exact k2) (by rw [I.ab i hi, D.k2])
  exact ⟨h1, h2, h5⟩

theorem dec_of (I : Bs col x y u l v a) (D : Duo col u l a c) (C : Fix col x y e l) (hi : i ≠ l) (hj : j ≠ l) {k k' : ℕ} (k1 : 1 ≤ k) (k2 : k ≤ 2)
    (k1' : 1 ≤ k') (k2' : k' ≤ 2) (h : sig n 2 0 Ξ (u i) k = sig n 2 0 Ξ (u j) k') : i = j ∧ k = k' :=
  C.dec (p := sig n 2 0 Ξ (u i) k) hi hj k1 (by rw [D.k2]; exact k2) k1' (by rw [D.k2]; exact k2') (by rw [I.ab i hi, D.k2]) (by rw [h, I.ab j hj, D.k2])

theorem Cl.move (F : Cl n x y u l v i k) (I : Bs col x y u l v a) (D : Duo col u l a c) (C : Fix col x y e l) (hi : i ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ 2)
    (h : Mv x y x') : Cl n x' y u l v i k := by
  obtain ⟨β, b0, b1, hβ⟩ := h l
  have hs := out_step (x := x) F.out b0 b1
  have hm := F.out.move b0 b1
  rw [← hβ] at hs hm
  exact ⟨fun h' => by have := hs.side; rw [h', mul_zero] at this; exact lt_irrefl _ this, hm.mono fun j hj => hj.elim,
    F.bd.out (sig_of I D C hi k1 k2).2.2 hs⟩

/-- **The only place of the leader in a good view after a call** is the signal point of the call. -/
theorem Cl.at_ (F : Cl n x y u l v i k) (I : Bs col x y u l v a) (D : Duo col u l a c) (C : Fix col x y e l) (hi : i ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ 2)
    (hq : q ≠ l) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) (ht : x l = onWay 0 v (signalFor col x 0 v q) t) : q = i ∧ rr col i = k := by
  obtain ⟨c1, c2, -⟩ := sig_of (Ξ := v) I D C hi k1 k2
  obtain ⟨hr, -, -, r3⟩ := C.ray hq t0 t1 ht
  have e1 := F.bd.eq c1 c2 (by rw [hr]; nlinarith) r3
  have : t = 1 := by
    rw [e1, c1] at hr
    nlinarith
  have ht' : x l = signalFor col x 0 v q := by rw [ht, this]; unfold onWay; ext <;> simp
  obtain ⟨h5, h6⟩ := C.dec hq hi (rk_pos (mem_palette col q)) (rk_le _ _) k1 (by rw [D.k2]; exact k2) ht' (by rw [e1, I.ab i hi, D.k2])
  subst h5
  exact ⟨rfl, h6⟩

/-- Nobody else can be called after a call. -/
theorem Cl.one (F : Cl n x y u l v i k) (I : Bs col x y u l v a) (D : Duo col u l a c) (C : Fix col x y e l) (hi : i ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ 2)
    (hj : j ≠ l) {k' : ℕ} (k1' : 1 ≤ k') (k2' : k' ≤ 2) (h : x l = sig n 2 0 v (u j) k') : j = i ∧ k' = k := by
  obtain ⟨c1, c2, -⟩ := sig_of (Ξ := v) I D C hi k1 k2
  obtain ⟨d1, -, d5⟩ := sig_of (Ξ := v) I D C hj k1' k2'
  have := F.bd.eq c1 c2 (by rw [h]; exact d1.le) (by rw [h]; exact d5.le)
  exact dec_of (Ξ := v) I D C hj hi k1' k2' k1 k2 (by rw [← h, this])

/-- **At a call the leader goes outwards**, if the level is below `v` or the called rank is not the right one: it is not on the way home under `v`. -/
theorem out_of (I : Bs col x y u l v a) (D : Duo col u l a c) (C : Fix col x y e l) (hi : i ≠ l) (k1 : 1 ≤ k) (k2 : k ≤ 2) (hv : Ξ ≤ v)
    (hr : Ξ = v → rr col i ≠ k) (h0 : (x l).1 ≠ 0) (hs : x l = sig n 2 0 Ξ (u i) k) : Out (x l) (y l) (fun _ : Fin n => False) x := by
  rcases I.ld with (⟨-, o⟩ | ⟨h, -⟩) | ⟨q, hq, t, t', t0, t1, t2, p1, -⟩
  · exact o
  · exact absurd h h0
  · exfalso
    have hr' := (C.ray hq (t0.trans t1) t2 p1).1
    obtain ⟨c1, c2, -⟩ := sig_of (Ξ := Ξ) I D C hi k1 k2
    rw [← hs] at c1 c2
    have e : Ξ = v := by
      by_contra hne
      have hlt := lt_of_le_of_ne hv hne
      have : rad v (x l) = rad Ξ (x l) + (v - Ξ) * ((v - Ξ) + 2 * (Ξ - (x l).2)) := by unfold rad; ring
      have h3 := mul_pos (sub_pos.2 hlt) (show 0 < (v - Ξ) + 2 * (Ξ - (x l).2) by linarith)
      rw [this, c1] at hr'
      nlinarith [t0.trans t1]
    subst e
    have ht : t = 1 := by rw [c1] at hr'; nlinarith
    have p1 : x l = signalFor col x 0 Ξ q := by rw [p1, ht]; unfold onWay; ext <;> simp
    obtain ⟨h5, h6⟩ := C.dec hq hi (rk_pos (mem_palette col q)) (rk_le _ _) k1 (by rw [D.k2]; exact k2) p1 (by rw [hs, I.ab i hi, D.k2])
    rw [h5] at h6
    exact hr rfl h6

theorem Cl.of (h0 : (x l).1 ≠ 0) (o : Out (x l) (y l) (fun _ : Fin n => False) x) (hs : x l = sig n 2 0 v (u i) k) : Cl n x y u l v i k :=
  ⟨h0, o, by rw [← hs]; exact ⟨by have := sq_pos_of_ne_zero h0; nlinarith, le_rfl, fun _ => le_rfl⟩⟩

/-! ## `c` rests on its row under `v` -/

/-- **The main state**: the bounds, `c` rests on its row, and `a` is on or below its row, or on or above it, or it has been called for the last rank. -/
structure Ma (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (u : Fin n → ℝ) (l : Fin n) (v : ℝ) (a c : Fin n) : Prop where
  bs : Bs col x y u l v a
  cx : (x c).2 = v - 3 / 2
  cy : y c = x c
  wa : Cl n x y u l v a 2 ∨ ((x a).2 ≤ v - 3 / 2 ∧ (y a).2 ≤ v - 3 / 2) ∨ (v - 3 / 2 ≤ (x a).2 ∧ v - 3 / 2 ≤ (y a).2)

/-- The leader is far out. -/
def Fa (x y : Fin n → ℝ × ℝ) (l : Fin n) : Prop := 2 / 5 ≤ |(x l).1| ∧ 2 / 5 ≤ |(y l).1|

/-- **The leader never comes back.** -/
def Dead (n : ℕ) (x y : Fin n → ℝ × ℝ) (u : Fin n → ℝ) (l : Fin n) (v : ℝ) (a : Fin n) : Prop := Cl n x y u l v a 2 ∨ Dw x y l v ∨ Fa x y l

/-- The abscissa of a signal point of `a`. -/
def ax (n : ℕ) (u : Fin n → ℝ) (a : Fin n) : ℝ := (sig n 2 0 0 (u a) 1).1

/-- The leader is on the side of `a`, or on `(0, v)`. -/
def Sa (n : ℕ) (x y : Fin n → ℝ × ℝ) (u : Fin n → ℝ) (l : Fin n) (v : ℝ) (a : Fin n) : Prop :=
  (0 ≤ ax n u a * (x l).1 ∧ ((x l).1 = 0 → (x l).2 = v)) ∧ 0 ≤ ax n u a * (y l).1 ∧ ((y l).1 = 0 → (y l).2 = v)

/-- **The leader is near the level**, and the followers of the last rank rest on their row, or the leader is at the height `v`, or it is on the side of `a`. -/
def Br (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (u : Fin n → ℝ) (l : Fin n) (v : ℝ) (a : Fin n) : Prop :=
  (v - 1 / 3 ≤ (x l).2 ∧ v - 1 / 3 ≤ (y l).2) ∧
    ((((x l).1 = 0 → (x l).2 ≤ (y l).2) ∧ ∀ h, h ≠ l → rr col h = 2 → y h = x h ∧ (x h).2 = v - 5 / 2) ∨ ((x l).2 = v ∧ (y l).2 = v) ∨ Sa n x y u l v a)

theorem Duo.ax_ne (D : Duo col u l a c) : ax n u a ≠ 0 := fun h => by
  have := D.op 1 1 one_le_two one_le_two
  unfold ax at h
  rw [h, zero_mul] at this; exact lt_irrefl _ this

theorem Sa.out (S : Sa n x y u l v a) (h0 : (x l).1 ≠ 0) (o : Out (x l) (y' l) (fun _ : Fin n => False) x) : Sa n x y' u l v a := by
  have h := o.side
  refine ⟨S.1, not_lt.1 fun hlt => ?_, fun h' => by rw [h', mul_zero] at h; exact absurd h (lt_irrefl _)⟩
  have h3 := sq_pos_of_ne_zero h0
  have e : ax n u a * (y' l).1 * (x l).1 ^ 2 = ax n u a * (x l).1 * ((x l).1 * (y' l).1) := by ring
  have h4 := mul_nonneg S.1.1 h.le
  have h5 := mul_neg_of_neg_of_pos hlt h3
  linarith

theorem Sa.home (S : Sa n x y u l v a) (C : Fix col x y e l) (h0 : (x l).1 ≠ 0) (H : Hm col x y' l v) : Sa n x y' u l v a := by
  obtain ⟨q, hq, t, t', t0, t1, t2, p1, p2⟩ := H
  obtain ⟨-, -, -, c4, -⟩ := C.facts (p := signalFor col x 0 v q) (Ξ := v) hq (rk_pos (mem_palette col q)) (rk_le _ _) rfl
  have e1 : (x l).1 = t * (signalFor col x 0 v q).1 := by rw [p1]; unfold onWay; simp only; ring
  have e2 : (y' l).1 = t' * (signalFor col x 0 v q).1 := by rw [p2]; unfold onWay; simp only; ring
  have ht : 0 < t := lt_of_le_of_ne (t0.trans t1) fun h => h0 (by rw [e1, ← h, zero_mul])
  have h1 := S.1.1
  rw [e1] at h1
  have h3 : 0 ≤ ax n u a * (signalFor col x 0 v q).1 := by
    by_contra hlt
    have := mul_neg_of_pos_of_neg ht (not_le.1 hlt)
    linarith
  refine ⟨S.1, by rw [e2]; have := mul_nonneg t0 h3; linarith, fun h => ?_⟩
  rw [e2] at h
  rw [p2, (mul_eq_zero.1 h).resolve_right c4]; unfold onWay; simp

theorem Sa.move (S : Sa n x y u l v a) (hP : ax n u a ≠ 0) (h : Mv x y x') : Sa n x' y u l v a := by
  obtain ⟨β, b0, b1, hβ⟩ := h l
  have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
  have e2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hβ]; rfl
  obtain ⟨⟨s1, s2⟩, s3, s4⟩ := S
  have g1 := mul_nonneg (sub_nonneg.2 b1) s1
  have g2 := mul_nonneg b0 s3
  have e : ax n u a * (x' l).1 = (1 - β) * (ax n u a * (x l).1) + β * (ax n u a * (y l).1) := by rw [e1]; ring
  refine ⟨⟨by rw [e]; linarith, fun h0 => ?_⟩, s3, s4⟩
  rw [h0, mul_zero] at e
  have k1 : (1 - β) * (ax n u a * (x l).1) = 0 := by linarith
  have k2 : β * (ax n u a * (y l).1) = 0 := by linarith
  have z1 : 1 - β = 0 ∨ (x l).2 = v := (mul_eq_zero.1 k1).imp_right fun h => s2 ((mul_eq_zero.1 h).resolve_left hP)
  have z2 : β = 0 ∨ (y l).2 = v := (mul_eq_zero.1 k2).imp_right fun h => s4 ((mul_eq_zero.1 h).resolve_left hP)
  rw [e2]
  rcases z1 with z1 | z1 <;> rcases z2 with z2 | z2
  · linarith
  · have : β = 1 := by linarith
    rw [this, z2]; ring
  · rw [z2, z1]; ring
  · rw [z1, z2]; ring

/-- **`a` is not above its row.**  Its target is at least the first one, `A`, or `a` cannot take part in a service; and while it goes down and is less than `1/4` below
its row, a last signal is complete, or the leader never comes back, or it is near the level. -/
structure P1 (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (u : Fin n → ℝ) (l : Fin n) (v : ℝ) (a : Fin n) (A : ℝ) : Prop where
  le : (x a).2 ≤ v - 3 / 2 ∧ (y a).2 ≤ v - 3 / 2
  oa : A ≤ (y a).2 ∨ ((x a).2 < v - 7 / 4 ∧ (y a).2 < v - 7 / 4) ∨ Cl n x y u l v a 2 ∨ Dw x y l v
  un : (y a).2 < (x a).2 → v - 7 / 4 < (x a).2 → (∃ h, h ≠ l ∧ rr col h = 2 ∧ (x h).2 = v - 11 / 4) ∨ Dead n x y u l v a ∨ Br col x y u l v a

/-- **`a` is on its row or above it**, or it has been called for the last rank. -/
def S2 (n : ℕ) (x y : Fin n → ℝ × ℝ) (u : Fin n → ℝ) (l : Fin n) (v : ℝ) (a : Fin n) : Prop :=
  Cl n x y u l v a 2 ∨ (v - 3 / 2 ≤ (x a).2 ∧ v - 3 / 2 ≤ (y a).2)

namespace Ma

variable (I : Ma col x y u l v a c) (D : Duo col u l a c) (C : Fix col x y e l)
include I D

theorem pin (hi : i ≠ c) (h : Pat col x (fun j => j ≠ l ∧ j ≠ i) M) : M = v - 1 / 2 := by
  have h1 := (h.1 c ⟨D.cl, Ne.symm hi⟩).2
  rw [I.cx, D.rc] at h1; push_cast at h1
  obtain ⟨g, g1, g2, g3⟩ := D.h2 i
  have hg := (I.bs.lo g g1 g3).1
  by_cases hc : (x c).2 = M - rr col c
  · rw [I.cx, D.rc] at hc; push_cast at hc; linarith
  by_cases hg' : (x g).2 = M - rr col g
  · rw [g3] at hg'; push_cast at hg'; linarith
  · have := h.2 g c ⟨g1, g2⟩ ⟨D.cl, Ne.symm hi⟩ hg' hc
    rw [I.bs.ab g g1, I.bs.ab c D.cl] at this
    exact absurd this (D.ds g g1 g3)

theorem lev_mid (hG : ∀ j, j ≠ l → Gd col x Ξ j) : Ξ = v ∧ ∀ j, j ≠ l → (x j).2 = v - rr col j - 1 / 2 := by
  obtain ⟨g, g1, -, g3⟩ := D.h2 a
  have hg := hG g g1
  have hq := hG c D.cl
  have h3 := (I.bs.lo g g1 g3).1
  have h4 := (I.bs.fx g g1).1
  simp only [Gd, row_eq] at hg hq
  rw [g3] at hg; rw [D.rc, I.cx] at hq; push_cast at hg hq
  have hv : Ξ = v := by rcases hq with hq | hq <;> rcases hg with hg | hg <;> linarith
  subst hv
  refine ⟨rfl, fun j hj => ?_⟩
  rcases hG j hj with h | h
  · linarith [(I.bs.fx j hj).2]
  · rw [row_eq] at h; exact h

omit I in
theorem side (h : x l = sig n 2 0 Ξ (u c) k) (k2 : k ≤ 2) : ¬ Cl n x y u l v a 2 := fun F => by
  have h1 := F.bd.1
  rw [h] at h1
  have := D.side (n := n) (Ξ := v) (Ξ' := Ξ) (k := 2) (k' := k) le_rfl k2
  linarith

include C

/-- **The leader looks on the middle column.** -/
theorem lead_mid (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hy : ∀ j, j ≠ l → y' j = y j) (h0 : (x l).1 = 0) (hT : Turn col x l ρ (y' l)) :
    Bs col x y' u l v a ∧ (v - 1 / 3 ≤ (x l).2 → (∀ j, j ≠ l → (x j).2 ≠ v - rr col j - 3 / 4) → (x l).2 ≤ (y' l).2) := by
  have J := I.bs
  have hL : Look col x l (y' l) := by
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  obtain ⟨X1, X2⟩ := J.xl
  by_cases hS : Snd col x l
  swap
  · obtain ⟨h1, -, h3⟩ := J.mid_brk D C hW hy h0 hS hT
    exact ⟨h1, fun h _ => (h3 h).ge⟩
  have hlow : v - 5 / 2 ≤ (x l).2 ∧ ((x a).2 = v - 7 / 4 → v - 3 / 2 ≤ (x l).2) := by
    rcases place C h0 hS with hG | ⟨Ξ, h1, h2, h3⟩
    · have := (I.lev_mid D hG).1
      exact ⟨by linarith, fun _ => by linarith⟩
    · have h5 := (h1 c D.cl).2
      have h6 := h3 a D.al
      rw [D.ra] at h6; rw [D.kc] at h2; rw [D.rc, I.cx] at h5; push_cast at h5 h6
      exact ⟨by linarith, fun h => by linarith [h6 (by rw [h]; intro h'; linarith)]⟩
  have fin : (y' l).1 = 0 → v - 5 / 2 ≤ (y' l).2 → (y' l).2 ≤ v → ((y' l).2 ≤ (x l).2 ∨ v - 5 / 2 < (x l).2) → Bs col x y' u l v a :=
    fun z1 z2 z3 z4 => J.steer hy ⟨by linarith, z3⟩ (fun h => absurd h (by push Not; exact ⟨h0, z1⟩)) (fun _ => z4)
      (fun h => by rcases z4 with h' | h' <;> linarith) (.inl (.inr ⟨h0, .inl z1⟩))
  rcases SevenOddMate.mid_good C h0 hS hL with h | ⟨Ξ, hG, j, j1, j2⟩ | ⟨z1, M, hP, β, T, b0, b1, hz, hT'⟩
  · exact ⟨fin (by rw [h]; exact h0) (by rw [h]; exact hlow.1) (by rw [h]; exact X2) (.inl (by rw [h])), fun _ _ => by rw [h]⟩
  · exfalso
    obtain ⟨rfl, h⟩ := I.lev_mid D hG
    exact j2 (by rw [row_eq]; exact h j j1)
  · obtain rfl := I.pin D (Ne.symm D.ca) (hP.mono fun j hj => hj.1)
    rw [D.kc] at hT'
    have hT2 : v - 5 / 2 ≤ T ∧ T ≤ v ∧ (T ≤ (x l).2 ∨ v - 5 / 2 < (x l).2) ∧ ((∀ j, j ≠ l → (x j).2 ≠ v - rr col j - 3 / 4) → (x l).2 ≤ T) := by
      rcases hT' with ⟨h, h'⟩ | h | ⟨j, j1, j2, h⟩
      · exact ⟨by linarith, by linarith, .inr (lt_of_le_of_ne hlow.1 fun h => h' (by linarith)), fun _ => by linarith⟩
      · rw [h]; exact ⟨hlow.1, X2, .inl le_rfl, fun _ => le_rfl⟩
      · have no : (∀ j, j ≠ l → (x j).2 ≠ v - rr col j - 3 / 4) → (x l).2 ≤ T := fun hno => absurd (by linarith) (hno j j1)
        rcases D.num j with ⟨e, e'⟩ | ⟨-, e'⟩
        · have hj : j = a := by
            by_contra hja
            have hjc : j = c := by
              by_contra hjc
              have := D.ot j j1 hja hjc
              omega
            rw [e', hjc, I.cx] at j2
            linarith
          rw [e'] at h j2
          rw [hj] at j2
          have := hlow.2 (by linarith)
          exact ⟨by linarith, by linarith, .inl (by linarith), no⟩
        · rw [e'] at h
          exact ⟨by linarith, by linarith, .inl (by linarith [hlow.1]), no⟩
    obtain ⟨t1, t2, t3, t4⟩ := hT2
    exact ⟨fin z1 (by rw [hz]; nlinarith [hlow.1]) (by rw [hz]; nlinarith) (t3.imp_left fun h => by rw [hz]; nlinarith),
      fun _ h => by rw [hz]; nlinarith [t4 h]⟩

/-- **The leader looks beside the middle column.** -/
theorem lead_off (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hy : ∀ j, j ≠ l → y' j = y j) (hyl : y l = x l) (h0 : (x l).1 ≠ 0) (hT : Turn col x l ρ (y' l)) :
    Bs col x y' u l v a ∧ ((Out (x l) (y' l) (fun _ : Fin n => False) x ∧ (|(x l).1| < 2 / 5 → v - 1 / 3 ≤ (x l).2 → (y' l).2 = (x l).2)) ∨
      ((v - 1 / 3 ≤ (x l).2 ∧ v - 1 / 3 ≤ (y' l).2) ∧ (y' l = x l ∨ Out (x l) (y' l) (fun _ : Fin n => False) x ∨ Hm col x y' l v) ∧ ∃ q, q ≠ l ∧ ∃ t, 0 ≤ t ∧ t ≤ 1 ∧ x l = onWay 0 v (signalFor col x 0 v q) t)) := by
  have J := I.bs
  by_cases hS : Snd col x l
  swap
  · obtain ⟨h1, h3, -, h4⟩ := J.lead_brk D C hW hy h0 hS hT
    exact ⟨h1, .inl ⟨h3, h4⟩⟩
  rcases (J.serve D C hW hy h0 hS hT).2 with h | ⟨h1, h3, h4⟩ | ⟨Ξ, -, hR, q, hq, t, t0, t1, ht, hB⟩
  · exact ⟨J.stay hy h hyl, .inl ⟨by rw [h]; exact Out.self h0, fun _ _ => by rw [h]⟩⟩
  · exact ⟨h1, .inl ⟨h3, fun _ _ => h4⟩⟩
  · have hc := hR c D.cl
    rw [I.cx, D.rc] at hc; push_cast at hc
    obtain rfl : Ξ = v := by linarith
    obtain ⟨h1, h3, h4⟩ := hB rfl
    exact ⟨h1, .inr ⟨h3, h4, q, hq, t, t0, t1, ht⟩⟩

/-- **What the leader does when it looks.** -/
theorem lead (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hy : ∀ j, j ≠ l → y' j = y j) (hyl : y l = x l) (hT : Turn col x l ρ (y' l)) :
    Ma col x y' u l v a c ∧ (Cl n x y u l v a 2 → Cl n x y' u l v a 2) ∧ (Dw x y l v → Dw x y' l v) ∧
      (P1 col x y u l v a A → P1 col x y' u l v a A) ∧ (S2 n x y u l v a → S2 n x y' u l v a) := by
  have J := I.bs
  have hya := hy a D.al
  have key : Bs col x y' u l v a ∧ (Cl n x y u l v a 2 → Cl n x y' u l v a 2) ∧ (Fa x y l → Fa x y' l) ∧
      (Br col x y u l v a → (∃ h, h ≠ l ∧ rr col h = 2 ∧ (x h).2 = v - 11 / 4) ∨ (x a).2 ≤ v - 7 / 4 ∨ Fa x y' l ∨ Br col x y' u l v a) := by
    by_cases h0 : (x l).1 = 0
    · obtain ⟨h1, h3⟩ := I.lead_mid D C hW hy h0 hT
      refine ⟨h1, fun F => absurd h0 F.h0, fun F => by have := F.1; rw [h0, abs_zero] at this; norm_num at this, fun ⟨⟨B1, B2⟩, B4⟩ => ?_⟩
      by_cases hh : ∃ h, h ≠ l ∧ rr col h = 2 ∧ (x h).2 = v - 11 / 4
      · exact .inl hh
      by_cases hxa : (x a).2 ≤ v - 7 / 4
      · exact .inr (.inl hxa)
      have h4 := h3 B1 fun j j1 h => by
        rcases D.num j with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e'] at h
        · by_cases hja : j = a
          · rw [hja] at h; exact hxa (by linarith)
          by_cases hjc : j = c
          · rw [hjc, I.cx] at h; linarith
          · have := D.ot j j1 hja hjc
            omega
        · exact hh ⟨j, j1, e, by linarith⟩
      have top : (x l).2 = v → (x l).2 = v ∧ (y' l).2 = v := fun h => ⟨h, le_antisymm h1.yl.2 (by rw [← h]; exact h4)⟩
      refine .inr (.inr (.inr ⟨⟨B1, B1.trans h4⟩, ?_⟩))
      rcases B4 with h | h | h
      · exact .inl ⟨fun _ => h4, fun j j1 j2 => by rw [hy j j1]; exact h.2 j j1 j2⟩
      · exact .inr (.inl (top h.1))
      · exact .inr (.inl (top (h.1.2 h0)))
    · obtain ⟨h1, ⟨h3, h4⟩ | ⟨h3, h4, q, hq, t, t0, t1, ht⟩⟩ := I.lead_off D C hW hy hyl h0 hT
      · refine ⟨h1, fun F => ⟨h0, h3, F.bd⟩, fun F => ⟨F.1, h3.far F.1⟩, fun ⟨⟨B1, B2⟩, B4⟩ => ?_⟩
        by_cases hf : |(x l).1| < 2 / 5
        · have h4 := h4 hf B1
          exact .inr (.inr (.inr ⟨⟨B1, by rw [h4]; exact B1⟩,
            B4.imp (fun h => ⟨fun h => absurd h h0, fun j j1 j2 => by rw [hy j j1]; exact h.2 j j1 j2⟩) (Or.imp (fun h => ⟨h.1, by rw [h4]; exact h.1⟩) fun h => h.out h0 h3)⟩))
        · exact .inr (.inr (.inl ⟨not_lt.1 hf, h3.far (not_lt.1 hf)⟩))
      · refine ⟨h1, fun F => ?_, fun F => ?_, fun ⟨⟨B1, B2⟩, B4⟩ => ?_⟩
        · have := (F.at_ J D C D.al one_le_two le_rfl hq t0 t1 ht).2
          rw [D.ra] at this; omega
        · linarith [F.1, (C.ray hq t0 t1 ht).2.2.2]
        · refine .inr (.inr (.inr ⟨h3, B4.imp (fun h => ⟨fun h => absurd h h0, fun j j1 j2 => by rw [hy j j1]; exact h.2 j j1 j2⟩) (Or.imp (fun h => ?_) fun h => ?_)⟩))
          swap
          · rcases h4 with h4 | h4 | h4
            · exact ⟨h.1, by rw [h4]; exact h.1⟩
            · exact h.out h0 h4
            · exact h.home C h0 h4
          exfalso
          obtain ⟨-, d2, -, -, -⟩ := C.facts (p := signalFor col x 0 v q) (Ξ := v) hq (rk_pos (mem_palette col q)) (rk_le _ _) rfl
          have e2 : (x l).2 = v + t * ((signalFor col x 0 v q).2 - v) := by rw [ht]; rfl
          have e4 : t = 0 := (mul_eq_zero.1 (by linarith [h.1] : t * ((signalFor col x 0 v q).2 - v) = 0)).resolve_right fun h => by linarith
          exact h0 (by rw [ht, e4]; unfold onWay; simp)
  obtain ⟨h1, h3, h4, h5⟩ := key
  have h6 : Dw x y l v → Dw x y' l v := fun F => J.low D C hW hy hT h1 F.1
  refine ⟨⟨h1, I.cx, by rw [hy c D.cl]; exact I.cy, by rw [hya]; exact I.wa.imp_left h3⟩, h3, h6, fun P => ?_, fun S => ?_⟩
  · refine ⟨by rw [hya]; exact P.le, by rw [hya]; exact P.oa.imp_right (Or.imp_right (Or.imp h3 h6)), fun g1 g2 => ?_⟩
    rw [hya] at g1
    rcases P.un g1 g2 with h | (h | h | h) | h
    · exact .inl h
    · exact .inr (.inl (.inl (h3 h)))
    · exact .inr (.inl (.inr (.inl (h6 h))))
    · exact .inr (.inl (.inr (.inr (h4 h))))
    · rcases h5 h with h | h | h | h
      · exact .inl h
      · linarith
      · exact .inr (.inl (.inr (.inr h)))
      · exact .inr (.inr h)
  · unfold S2; rw [hya]; exact S.imp_left h3

/-- **A move.** -/
theorem move (h : Mv x y x') (C' : Fix col x' y e l) :
    Ma col x' y u l v a c ∧ (Cl n x y u l v a 2 → Cl n x' y u l v a 2) ∧ (Dw x y l v → Dw x' y l v) ∧
      (P1 col x y u l v a A → P1 col x' y u l v a A) ∧ (S2 n x y u l v a → S2 n x' y u l v a) := by
  have J := I.bs
  have h3 : Cl n x y u l v a 2 → Cl n x' y u l v a 2 := fun F => F.move J D C D.al one_le_two le_rfl h
  have h6 : Dw x y l v → Dw x' y l v := fun F => ⟨h.le F.1 F.2, F.2⟩
  have hc : x' c = x c := h.fix I.cy
  have h4 : Fa x y l → Fa x' y l := fun F => by
    refine ⟨?_, F.2⟩
    obtain ⟨β, b0, b1, hβ⟩ := h l
    have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hβ]; rfl
    rcases J.ld with (⟨-, o⟩ | ⟨h0, -⟩) | ⟨q, hq, t, t', t0, t1, t2, p1, -⟩
    · rw [e1, (mix_abs o.side b0 b1).1]
      nlinarith [F.1, F.2]
    · have := F.1; rw [h0, abs_zero] at this; norm_num at this
    · linarith [F.1, (C.ray hq (t0.trans t1) t2 p1).2.2.2]
  refine ⟨⟨J.move C h C', by rw [hc]; exact I.cx, by rw [hc]; exact I.cy,
    I.wa.imp h3 (Or.imp (fun g => ⟨h.le g.1 g.2, g.2⟩) fun g => ⟨h.ge g.1 g.2, g.2⟩)⟩, h3, h6, fun P => ⟨⟨h.le P.le.1 P.le.2, P.le.2⟩,
    P.oa.imp_right (Or.imp (fun g => ⟨mv_lt h g.1 g.2, g.2⟩) (Or.imp h3 h6)), fun g1 g2 => ?_⟩, fun S => S.imp h3 fun g => ⟨h.ge g.1 g.2, g.2⟩⟩
  have k1 : (y a).2 < (x a).2 := not_le.1 fun h' => absurd (h.le h' le_rfl) (not_le.2 g1)
  have k2 : v - 7 / 4 < (x a).2 := not_le.1 fun h' => absurd (h.le h' (k1.le.trans h')) (not_le.2 g2)
  rcases P.un k1 k2 with ⟨j, j1, j2, j3⟩ | (h' | h' | h') | ⟨⟨B1, B2⟩, B4⟩
  · have hj := (J.fy j j1).1
    rcases hj.eq_or_lt with g | g
    · exact .inl ⟨j, j1, j2, le_antisymm (h.le j3.le g.ge) (h.ge j3.ge g.le)⟩
    · refine (J.rs j j1 (by linarith)).elim (fun g => .inr (.inl (.inr (.inl (h6 g))))) fun g => ?_
      rw [g.1, D.ra] at j2; omega
  · exact .inr (.inl (.inl (h3 h')))
  · exact .inr (.inl (.inr (.inl (h6 h'))))
  · exact .inr (.inl (.inr (.inr (h4 h'))))
  · refine .inr (.inr ⟨⟨h.ge B1 B2, B2⟩, B4.imp (fun g => ⟨fun h0 => ?_, fun j j1 j2 => ?_⟩)
      (Or.imp (fun g => ⟨le_antisymm (h.le g.1.le g.2.le) (h.ge g.1.ge g.2.ge), g.2⟩) fun g => g.move (D.ax_ne (n := n)) h)⟩)
    · refine h.le ?_ le_rfl
      by_cases hx0 : (x l).1 = 0
      · exact g.1 hx0
      rcases J.ld with (⟨-, o⟩ | ⟨h1, -⟩) | ⟨q, hq, t, t', t0, t1, t2, p1, p2⟩
      · obtain ⟨β, b0, b1, hβ⟩ := h l
        have := (out_step (x := x) o b0 b1).side
        rw [← hβ, h0, mul_zero] at this; exact absurd this (lt_irrefl _)
      · exact absurd h1 hx0
      · obtain ⟨-, d2, -, -, -⟩ := C.facts (p := signalFor col x 0 v q) (Ξ := v) hq (rk_pos (mem_palette col q)) (rk_le _ _) rfl
        have e2 : (x l).2 = v + t * ((signalFor col x 0 v q).2 - v) := by rw [p1]; rfl
        have e3 : (y l).2 = v + t' * ((signalFor col x 0 v q).2 - v) := by rw [p2]; rfl
        rw [e2, e3]; nlinarith
    · rw [h.fix (g.2 j j1 j2).1]; exact g.2 j j1 j2

end Ma

namespace Ma

variable (I : Ma col x y u l v a c) (D : Duo col u l a c) (C : Fix col x y e l)
include I D C

/-- **A last signal of a follower**: it is not `c`; down from the lowest row, with the leader at the level or on the first row; or up. -/
theorem signal (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (h0 : (x l).1 = 0) (hρ : 0 < ρ) (hT : Turn col x i ρ (y' i)) (hz : y' i ≠ x i) :
    i ≠ c ∧ (((y' i).2 < (x i).2 ∧ ((y' i).2 ∈ ends v ∨ ρ ≤ (x i).2 - (y' i).2) ∧ (x i).2 ≤ v - 5 / 2 ∧ v - 11 / 4 ≤ (y' i).2 ∧
        ((x l).2 = v ∨ (x l).2 = v - 3 / 2)) ∨
      ((x i).2 < (y' i).2 ∧ ((y' i).2 ∈ ends v ∨ ρ ≤ (y' i).2 - (x i).2) ∧
        ((i = a ∧ v - 7 / 4 ≤ (x a).2 ∧ (y' a).2 ≤ v - 3 / 2) ∨ ((x l).2 = v - 5 / 2 ∧ (y' i).2 ≤ v - 5 / 2)))) := by
  have J := I.bs
  have hL : Look col x i (y' i) := by
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  obtain ⟨M', k', hs⟩ := (SevenSpanMid.last_look C.ho C.hn C.hc C.hl h0 hi hW hL).resolve_left hz
  have hz2 : (y' i).2 ≠ (x i).2 := fun h => hz (Prod.ext hs.side h)
  have two : ∀ {k : ℕ}, 1 ≤ k → k ≤ 2 → (k = 1 ∧ ((k : ℕ) : ℝ) = 1) ∨ (k = 2 ∧ ((k : ℕ) : ℝ) = 2) := fun {k} k1 k2 => by
    have : k = 1 ∨ k = 2 := by omega
    rcases this with h | h
    · exact .inl ⟨h, by rw [h]; norm_num⟩
    · exact .inr ⟨h, by rw [h]; norm_num⟩
  have p1 := hs.k1
  have p2 := hs.k2
  rw [D.k2] at p2
  have hic : i ≠ c := by
    rintro rfl
    have hall : ∀ h, h ≠ l → rr col h = 2 → M' ≤ v - 1 / 4 := fun h h1 h2 => by
      have := (hs.pat.1 h ⟨h1, fun h' => by have := D.rc; rw [← h', h2] at this; omega⟩).1
      rw [h2] at this; push_cast at this
      linarith [(J.lo h h1 h2).1]
    obtain ⟨g, g1, g2, g3⟩ := D.h2 i
    have hM := hall g g1 g3
    obtain ⟨o1, o2⟩ := hs.own
    obtain ⟨z1, z2⟩ := hs.new
    rw [I.cx] at o1 o2
    rcases two p1 p2 with ⟨hk, hk'⟩ | ⟨-, hk'⟩ <;> rw [hk'] at o1 o2 z1 z2
    swap
    · linarith
    rcases lt_or_gt_of_ne hz2 with h | h
    · have := (hs.down h).1
      rw [D.rl] at this; omega
    · rw [I.cx] at h
      have hne : (x i).2 ≠ M' - k' := by rw [I.cx, hk']; intro h'; linarith
      have hg : (x g).2 = M' - rr col g := by
        by_contra hg
        have := hs.pair hne g g1 g2 hg
        rw [J.ab g g1, J.ab i hi] at this
        exact D.ds g g1 g3 this
      rw [g3] at hg; push_cast at hg
      linarith [(J.lo g g1 g3).1]
  refine ⟨hic, ?_⟩
  obtain rfl := I.pin D hic hs.pat
  obtain ⟨-, M, k, k1, k2, hP, ⟨o1, o2⟩, -, hd⟩ := (goal C hi hW hT hz).resolve_right fun h => h.1 h0
  obtain rfl := I.pin D hic hP
  obtain ⟨M, k'', q1, q2, q3, hP', hup, hdn⟩ := last_place C.ho C.hn C.hc C.hl h0 hi hW hL hz2
  obtain rfl := I.pin D hic hP'
  obtain ⟨p3, p4⟩ := hs.own
  obtain ⟨n1, n2⟩ := hs.new
  rw [D.k2] at k2 q2
  have ek : k' = k := by
    rcases two k1 k2 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases two p1 p2 with ⟨g, g'⟩ | ⟨g, g'⟩ <;> first | omega | (exfalso; rw [h'] at o1 o2; rw [g'] at p3 p4; linarith)
  have ek' : k'' = k := by
    rcases two k1 k2 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases two q1 q2 with ⟨g, g'⟩ | ⟨g, g'⟩ <;> first | omega | (exfalso; rw [h'] at o1 o2; rw [g'] at q3; linarith [q3.1, q3.2])
  rw [ek'] at hup hdn
  rw [ek] at n1 n2
  have far : ∀ {p : ℝ}, 0 ≤ p → ρ ^ 2 ≤ p ^ 2 → ρ ≤ p := fun h h' => (sq_le_sq₀ hρ.le h).1 h'
  have hmem : (y' i).2 ∈ ends v ∨ ρ ^ 2 ≤ ((y' i).2 - (x i).2) ^ 2 := by
    rw [← or_assoc] at hd
    refine hd.imp_left fun hd => ?_
    unfold ends
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases two k1 k2 with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] at hd <;> rcases hd with hd | hd
    · exact .inl (by linarith)
    · exact .inr (.inl (by linarith))
    · exact .inr (.inr (.inl (by linarith)))
    · exact .inr (.inr (.inr (by linarith)))
  rcases lt_or_gt_of_ne hz2 with h | h
  · left
    have hk : k = 2 := by rw [← ek, (hs.down h).1]; exact D.rl
    rw [hk] at o1 o2 hdn n1; push_cast at o1 o2 n1
    refine ⟨h, hmem.imp_right fun h' => far (by linarith) (by nlinarith [h']), by linarith, by linarith, ?_⟩
    rcases hdn h with h' | ⟨k₀, a1, a2, a3, a4⟩
    · left; linarith
    · rw [D.k2] at a2
      have : k₀ = 1 := by omega
      rw [this] at a4; push_cast at a4; right; linarith
  · right
    refine ⟨h, hmem.imp_right fun h' => far (by linarith) h', ?_⟩
    rcases two k1 k2 with ⟨-, hk'⟩ | ⟨hk, hk'⟩
    · left
      rw [hk'] at o1 n2
      have hia : i = a := by
        by_contra hia
        linarith [(J.lo i hi (D.ot i hi hia hic)).1]
      subst hia
      exact ⟨rfl, by linarith, by linarith⟩
    · right
      have h3 := (hup h).2 (by rw [hk]; exact D.rl.symm)
      rw [hk'] at h3 n2
      exact ⟨by linarith, by linarith⟩

end Ma

/-! ## The numbers that count the new targets -/

/-- The sum of the numbers `f` of the followers. -/
def Su (l : Fin n) (f : Fin n → ℝ → ℕ) (y : Fin n → ℝ × ℝ) : ℕ := ∑ i, if i = l then 0 else f i (y i).2

theorem su_lt {f : Fin n → ℝ → ℕ} (hi : i ≠ l) (hy : ∀ j, j ≠ i → y' j = y j) (h : f i (y' i).2 < f i (y i).2) : Su l f y' < Su l f y := by
  refine Finset.sum_lt_sum (fun j _ => ?_) ⟨i, Finset.mem_univ i, by rw [ite_eq_right hi, ite_eq_right hi]; exact h⟩
  by_cases hj : j = i
  · rw [hj, ite_eq_right hi, ite_eq_right hi]; exact h.le
  · rw [hy j hj]

theorem su_eq {f : Fin n → ℝ → ℕ} (hy : ∀ j, j ≠ l → y' j = y j) : Su l f y' = Su l f y :=
  Finset.sum_congr rfl fun j _ => by
    by_cases hj : j = l
    · rw [ite_eq_left hj, ite_eq_left hj]
    · rw [hy j hj]

/-- The bound for one follower. -/
def top (ρ : ℝ) : ℕ := ⌊3 / 2 / ρ⌋₊ + 4

/-- More than the sum of these numbers can be. -/
def Nn (n : ℕ) (ρ : ℝ) : ℕ := n * top ρ + 1

theorem dnc_top (hρ : 0 < ρ) {p : ℝ} (h : p ≤ v - 5 / 4) : dnc ρ v p ≤ top ρ :=
  add_le_add (Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hρ.le)) ((Finset.card_filter_le _ _).trans (card_ends v))

theorem upc_top (hρ : 0 < ρ) {p : ℝ} (h : v - 11 / 4 ≤ p) : upc ρ v p ≤ top ρ :=
  add_le_add (Nat.floor_le_floor (div_le_div_of_nonneg_right (by linarith) hρ.le)) ((Finset.card_filter_le _ _).trans (card_ends v))

/-- `a` goes up, others go down. -/
def mix (ρ v : ℝ) (a : Fin n) : Fin n → ℝ → ℕ := fun i => if i = a then upc ρ v else dnc ρ v

theorem su_lt_nn (I : Bs col x y u l v a) (hρ : 0 < ρ) {f : Fin n → ℝ → ℕ} (hf : ∀ i, f i = dnc ρ v ∨ f i = upc ρ v) : Su l f y < Nn n ρ := by
  refine Nat.lt_succ_of_le ?_
  calc Su l f y ≤ ∑ _i : Fin n, top ρ := Finset.sum_le_sum fun i _ => by
        by_cases hi : i = l
        · rw [ite_eq_left hi]; exact Nat.zero_le _
        rw [ite_eq_right hi]
        obtain ⟨h1, h3⟩ := I.fy i hi
        rcases hf i with h | h <;> rw [h]
        · exact dnc_top hρ h3
        · exact upc_top hρ h1
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- `a` is less than `1/4` below its row and has not arrived there. -/
def Sh (n : ℕ) (x y : Fin n → ℝ × ℝ) (u : Fin n → ℝ) (l : Fin n) (v : ℝ) (a : Fin n) : Prop :=
  (v - 7 / 4 ≤ (x a).2 ∧ v - 7 / 4 ≤ (y a).2 ∧ (y a).2 < v - 3 / 2) ∧ ¬ Cl n x y u l v a 2

/-- **The number of a main state**: low leader, all go up; `a` goes up and the others go down; all go down. -/
def Po (n : ℕ) (ρ : ℝ) (x y : Fin n → ℝ × ℝ) (u : Fin n → ℝ) (l : Fin n) (v : ℝ) (a : Fin n) : ℕ :=
  if Dw x y l v then Su l (fun _ => upc ρ v) y else if Sh n x y u l v a then 2 * Nn n ρ + Su l (mix ρ v a) y else Nn n ρ + Su l (fun _ => dnc ρ v) y

theorem mix_or (ρ v : ℝ) (a i : Fin n) : mix ρ v a i = dnc ρ v ∨ mix ρ v a i = upc ρ v := by
  unfold mix; by_cases h : i = a
  · exact .inr (ite_eq_left h)
  · exact .inl (ite_eq_right h)

theorem po_lt (I : Bs col x y u l v a) (hρ : 0 < ρ) : Po n ρ x y u l v a < 3 * Nn n ρ := by
  have h1 := su_lt_nn I hρ (f := fun _ => upc ρ v) fun _ => .inr rfl
  have h2 := su_lt_nn I hρ (f := fun _ => dnc ρ v) fun _ => .inl rfl
  have h3 := su_lt_nn I hρ (mix_or ρ v a)
  unfold Po; split_ifs <;> omega

/-- The number does not grow if no follower gets a new target. -/
theorem po_le (I : Bs col x' y' u l v a) (hρ : 0 < ρ) (hy : ∀ j, j ≠ l → y' j = y j) (h1 : Dw x y l v → Dw x' y' l v)
    (h2 : ¬ Dw x' y' l v → Sh n x' y' u l v a → Sh n x y u l v a) : Po n ρ x' y' u l v a ≤ Po n ρ x y u l v a := by
  have k1 := su_lt_nn I hρ (f := fun _ => upc ρ v) fun _ => .inr rfl
  have k2 := su_lt_nn I hρ (f := fun _ => dnc ρ v) fun _ => .inl rfl
  have k3 := su_lt_nn I hρ (mix_or ρ v a)
  rw [su_eq hy] at k1 k2 k3
  unfold Po
  rw [su_eq hy, su_eq hy, su_eq hy]
  by_cases a1 : Dw x' y' l v
  · rw [ite_eq_left a1]; split_ifs <;> omega
  rw [ite_eq_right a1, ite_eq_right fun h => a1 (h1 h)]
  by_cases a2 : Sh n x' y' u l v a
  · rw [ite_eq_left a2, ite_eq_left (h2 a1 a2)]
  · rw [ite_eq_right a2]; split_ifs <;> omega

namespace Ma

variable (I : Ma col x y u l v a c) (D : Duo col u l a c) (C : Fix col x y e l)
include I D C

theorem lead_po (hρ : 0 < ρ) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hy : ∀ j, j ≠ l → y' j = y j) (hyl : y l = x l) {ρ' : ℝ} (hT : Turn col x l ρ' (y' l)) :
    Po n ρ x y' u l v a ≤ Po n ρ x y u l v a := by
  obtain ⟨J, h1, h3, -⟩ := I.lead (A := 0) D C hW hy hyl hT
  refine po_le J.bs hρ hy h3 fun _ h => ⟨?_, fun F => h.2 (h1 F)⟩
  have := h.1; rw [hy a D.al] at this; exact this

theorem move_po (hρ : 0 < ρ) (h : Mv x y x') (C' : Fix col x' y e l) : Po n ρ x' y u l v a ≤ Po n ρ x y u l v a := by
  obtain ⟨J, h1, h3, -⟩ := I.move (A := 0) D C h C'
  refine po_le J.bs hρ (fun _ _ => rfl) h3 fun hD g => ⟨⟨not_lt.1 fun hlt => ?_, g.1.2⟩, fun F => g.2 (h1 F)⟩
  rcases I.bs.rs a D.al (hlt.trans_le g.1.2.1) with h | h
  · exact hD (h3 h)
  · linarith [h.2]

/-- **A follower looks and gets a new target**, and it is not a call of `c`: the main state stays, and the number falls. -/
theorem foll (hρ : 0 < ρ) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j)
    (hT : Turn col x i ρ (y' i)) (hz : y' i ≠ x i) (hno : (x l).1 = 0 ∨ i ≠ c) :
    Ma col x y' u l v a c ∧ Po n ρ x y' u l v a < Po n ρ x y u l v a ∧ (P1 col x y u l v a A → P1 col x y' u l v a A) ∧ (S2 n x y u l v a → S2 n x y' u l v a) := by
  have J := I.bs
  have hl := hy l hi.symm
  have eD : Dw x y' l v ↔ Dw x y l v := by unfold Dw; rw [hl]
  have eC : ∀ j k, Cl n x y' u l v j k ↔ Cl n x y u l v j k := fun j k =>
    ⟨fun F => ⟨F.h0, by have := F.out; rw [hl] at this; exact this, F.bd⟩, fun F => ⟨F.h0, by rw [hl]; exact F.out, F.bd⟩⟩
  have eF : Fa x y' l ↔ Fa x y l := by unfold Fa; rw [hl]
  have eX : Dead n x y' u l v a ↔ Dead n x y u l v a := by unfold Dead; rw [eC, eD, eF]
  by_cases h0 : (x l).1 = 0
  · obtain ⟨hic, h⟩ := I.signal D C hW hi h0 hρ hT hz
    have nC : ∀ j k, ¬ Cl n x y u l v j k := fun j k F => F.h0 h0
    have hcy : y' c = x c := by rw [hy c (Ne.symm hic)]; exact I.cy
    rcases h with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3⟩
    · -- down
      have nD : ¬ Dw x y l v := fun h => by rcases h5 with h5 | h5 <;> linarith [h.1]
      have hB : Bs col x y' u l v a := J.put D hi hy ⟨h4, by linarith⟩ (fun _ => by linarith) (.inl h1.le)
      have hd : dnc ρ v (y' i).2 < dnc ρ v (y i).2 := by rw [hyi]; exact dnc_lt hρ h4 h1 h2
      have hwa : i = a → (x a).2 ≤ v - 5 / 2 ∧ (y a).2 ≤ v - 5 / 2 ∧ (y' a).2 < v - 5 / 2 := fun h => by
        subst h; rw [hyi]; exact ⟨h3, h3, by linarith⟩
      refine ⟨⟨hB, I.cx, hcy, ?_⟩, ?_, fun P => ?_, fun S => ?_⟩
      · by_cases hia : i = a
        · obtain ⟨g1, g2, g3⟩ := hwa hia
          exact .inr (.inl ⟨by linarith, by linarith⟩)
        · rw [hy a (Ne.symm hia), eC]; exact I.wa
      · unfold Po
        rw [ite_eq_right (eD.not.2 nD), ite_eq_right nD]
        by_cases hia : i = a
        · obtain ⟨g1, g2, g3⟩ := hwa hia
          rw [ite_eq_right fun h : Sh n x y' u l v a => by linarith [h.1.1], ite_eq_right fun h : Sh n x y u l v a => by linarith [h.1.1]]
          exact Nat.add_lt_add_left (su_lt (f := fun _ => dnc ρ v) hi hy hd) _
        · have eS : Sh n x y' u l v a ↔ Sh n x y u l v a := by unfold Sh; rw [hy a (Ne.symm hia), eC]
          by_cases hS : Sh n x y u l v a
          · rw [ite_eq_left hS, ite_eq_left (eS.2 hS)]
            exact Nat.add_lt_add_left (su_lt hi hy (by unfold mix; rw [ite_eq_right hia]; exact hd)) _
          · rw [ite_eq_right hS, ite_eq_right (eS.not.2 hS)]
            exact Nat.add_lt_add_left (su_lt (f := fun _ => dnc ρ v) hi hy hd) _
      · by_cases hia : i = a
        · obtain ⟨g1, g2, g3⟩ := hwa hia
          exact ⟨⟨by linarith, by linarith⟩, .inr (.inl ⟨by linarith, by linarith⟩), fun _ h => by linarith⟩
        · refine ⟨by rw [hy a (Ne.symm hia)]; exact P.le, by rw [hy a (Ne.symm hia), eC, eD]; exact P.oa, fun g1 g2 => ?_⟩
          rw [hy a (Ne.symm hia)] at g1
          rw [eX]
          refine (P.un g1 g2).imp_right (Or.imp_right fun ⟨⟨B1, B2⟩, B4⟩ => ?_)
          have hv : (x l).2 = v := h5.resolve_right fun h => by linarith
          refine ⟨⟨B1, by rw [hl]; exact B2⟩, .inr ?_⟩
          rcases B4 with h | h | h
          · exact .inl ⟨hv, by rw [hl]; exact le_antisymm J.yl.2 (by have := h.1 h0; rw [hv] at this; exact this)⟩
          · exact .inl (by rw [hl]; exact h)
          · exact .inr (by unfold Sa; rw [hl]; exact h)
      · by_cases hia : i = a
        · obtain ⟨g1, -⟩ := hwa hia
          rcases S with S | S
          · exact absurd S (nC _ _)
          · linarith [S.1]
        · unfold S2; rw [hy a (Ne.symm hia), eC]; exact S
    · -- up
      have hlow : (x l).2 = v - 5 / 2 → Dw x y l v := fun h => ⟨h.le, by rcases J.up h0 with h' | h' <;> linarith⟩
      have hyv : (y' i).2 ≤ v - 3 / 2 := by
        rcases h3 with ⟨rfl, -, h⟩ | ⟨-, h⟩ <;> linarith
      have hB : Bs col x y' u l v a := by
        refine J.put D hi hy ⟨by linarith [(J.fx i hi).1], by linarith⟩ (fun h => ?_) (.inr ?_)
        · rcases h3 with ⟨rfl, -, -⟩ | ⟨-, h3⟩
          · rw [D.ra] at h; omega
          · exact h3
        · rcases h3 with ⟨h3, h4, -⟩ | ⟨h3, -⟩
          · exact .inr ⟨h3, h4⟩
          · exact .inl (hlow h3)
      have hd : upc ρ v (y' i).2 < upc ρ v (y i).2 := by rw [hyi]; exact upc_lt hρ hyv h1 h2
      refine ⟨⟨hB, I.cx, hcy, ?_⟩, ?_, fun P => ?_, fun S => ?_⟩
      · by_cases hia : i = a
        · subst hia; exact .inr (.inl ⟨by linarith, hyv⟩)
        · rw [hy a (Ne.symm hia), eC]; exact I.wa
      · unfold Po
        by_cases hD : Dw x y l v
        · rw [ite_eq_left hD, ite_eq_left (eD.2 hD)]
          exact su_lt (f := fun _ => upc ρ v) hi hy hd
        rw [ite_eq_right hD, ite_eq_right (eD.not.2 hD)]
        obtain ⟨hia, h4, h5⟩ := h3.resolve_right fun h => hD (hlow h.1)
        subst hia
        have hS : Sh n x y u l v i := ⟨⟨h4, by rw [hyi]; exact h4, by rw [hyi]; linarith⟩, nC _ _⟩
        rw [ite_eq_left hS]
        by_cases hS' : Sh n x y' u l v i
        · rw [ite_eq_left hS']
          exact Nat.add_lt_add_left (su_lt hi hy (by unfold mix; rw [ite_eq_left rfl]; exact hd)) _
        · rw [ite_eq_right hS']
          have := su_lt_nn hB hρ (f := fun _ => dnc ρ v) fun _ => .inl rfl
          omega
      · rcases h3 with ⟨hia, h4, h5⟩ | ⟨h4, h5⟩
        · subst hia
          refine ⟨⟨P.le.1, h5⟩, ?_, fun g => by linarith⟩
          rcases P.oa with g | g | g
          · exact .inl (by rw [hyi] at g; linarith)
          · linarith [g.1]
          · rw [eC, eD]; exact .inr (.inr g)
        · have hD := hlow h4
          refine ⟨⟨P.le.1, ?_⟩, .inr (.inr (.inr (eD.2 hD))), fun _ _ => .inr (.inl (.inr (.inl (eD.2 hD))))⟩
          by_cases hia : i = a
          · subst hia; exact hyv
          · rw [hy a (Ne.symm hia)]; exact P.le.2
      · by_cases hia : i = a
        · subst hia
          rcases S with S | S
          · exact absurd S (nC _ _)
          · linarith [S.1]
        · unfold S2; rw [hy a (Ne.symm hia), eC]; exact S
  · -- a call of `a`
    have hic := hno.resolve_left h0
    obtain ⟨Ξ, k, ⟨k1, k2⟩, -, hs, hR, z1, z2, z3⟩ := J.called D C hW hi h0 hρ hT hz
    have hcv := hR c D.cl (Ne.symm hic)
    rw [I.cx, D.rc] at hcv; push_cast at hcv
    obtain rfl : Ξ = v := by linarith
    have hk : ((k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast k2
    have hia : i = a := by
      by_contra hia
      linarith [(J.lo i hi (D.ot i hi hia hic)).1]
    subst hia
    obtain ⟨-, -, d3, -, -⟩ := C.facts (p := x l) (Ξ := Ξ) (j := i) (k := k) hi k1 (by rw [D.k2]; exact k2) (by rw [hs, J.ab i hi, D.k2])
    have nD : ¬ Dw x y l Ξ := fun h => by linarith [h.1]
    have hB : Bs col x y' u l Ξ i := J.put D hi hy ⟨by linarith, by linarith [(J.fx i hi).2]⟩ (fun h => by rw [D.ra] at h; omega) (.inl z2.le)
    have hk' : (k = 1 ∧ ((k : ℕ) : ℝ) = 1) ∨ (k = 2 ∧ ((k : ℕ) : ℝ) = 2) := by
      have : k = 1 ∨ k = 2 := by omega
      rcases this with h | h
      · exact .inl ⟨h, by rw [h]; norm_num⟩
      · exact .inr ⟨h, by rw [h]; norm_num⟩
    have hd : dnc ρ Ξ (y' i).2 < dnc ρ Ξ (y i).2 := by
      rw [hyi]
      refine dnc_lt hρ (by linarith) z2 (z3.imp_left fun h => ?_)
      unfold ends
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hk' with ⟨-, h'⟩ | ⟨-, h'⟩ <;> rw [h'] at h
      · exact .inl (by linarith)
      · exact .inr (.inr (.inl (by linarith)))
    have hcy : y' c = x c := by rw [hy c (Ne.symm hic)]; exact I.cy
    -- the two ranks that can be called
    have key : (Ξ - 3 / 2 ≤ (y' i).2 ∧ Ξ - 3 / 2 < (x i).2) ∨ Cl n x y' u l Ξ i 2 := by
      rcases hk' with ⟨-, h'⟩ | ⟨h, -⟩
      · rw [h'] at z1; exact .inl ⟨by linarith, by linarith⟩
      · subst h
        exact .inr ((eC _ _).2 (Cl.of h0 (out_of J D C hi k1 k2 le_rfl (fun _ => by rw [D.ra]; omega) h0 hs) hs))
    refine ⟨⟨hB, I.cx, hcy, key.elim (fun h => .inr (.inr ⟨h.2.le, h.1⟩)) .inl⟩, ?_, fun P => ?_, fun _ => key.elim (fun h => .inr ⟨h.2.le, h.1⟩) .inl⟩
    · have hS' : ¬ Sh n x y' u l Ξ i := fun h => key.elim (fun g => by linarith [h.1.2.2, g.1]) h.2
      unfold Po
      rw [ite_eq_right nD, ite_eq_right (eD.not.2 nD), ite_eq_right hS']
      have h1 := su_lt_nn hB hρ (f := fun _ => dnc ρ Ξ) fun _ => .inl rfl
      have h3 := su_lt (f := fun _ => dnc ρ Ξ) hi hy hd
      split_ifs <;> omega
    · have F := key.resolve_left fun h => by linarith [P.le.1, h.2]
      exact ⟨⟨P.le.1, by linarith [P.le.1]⟩, .inr (.inr (.inl F)), fun _ _ => .inr (.inl (.inl F))⟩

end Ma

/-! ## `c` has been called -/

/-- **The level and the first target of `a` after a call of `c`, while `a` goes down.** -/
def Al (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (l : Fin n) (v : ℝ) (a : Fin n) (A : ℝ) : Prop :=
  (∀ h, h ≠ l → rr col h = 2 → y h = x h ∧ (x h).2 = v - 5 / 2) ∧ ((x a).2 ≤ v - 3 / 2 ∧ (y a).2 ≤ v - 3 / 2) ∧ A ≤ (y a).2

/-- **`a` is on its row or above it and does not go down.** -/
def Ar (x y : Fin n → ℝ × ℝ) (v : ℝ) (a : Fin n) : Prop := v - 3 / 2 ≤ (x a).2 ∧ (x a).2 ≤ (y a).2

/-- **`c` has been called for the rank `k` under `v`.** -/
structure Te (col : Fin n → Fin m) (x y : Fin n → ℝ × ℝ) (u : Fin n → ℝ) (l : Fin n) (v : ℝ) (a c : Fin n) (k : ℕ) (A : ℝ) : Prop where
  bs : Bs col x y u l v a
  k1 : 1 ≤ k
  k2 : k ≤ 2
  cl : Cl n x y u l v c k
  cy : v - k - 1 / 2 ≤ (y c).2 ∧ (y c).2 ≤ (x c).2
  al : Al col x y l v a A ∨ Ar x y v a

/-- `Al` and `Ar` depend on the places and on the targets of the followers but `c`. -/
theorem al_same (D : Duo col u l a c) (hy : ∀ j, j ≠ l → j ≠ c → y' j = y j) : (Al col x y l v a A → Al col x y' l v a A) ∧ (Ar x y v a → Ar x y' v a) := by
  unfold Al Ar
  rw [hy a D.al (Ne.symm D.ca)]
  exact ⟨fun g => ⟨fun j j1 j2 => by rw [hy j j1 fun h => by have := D.rc; rw [← h, j2] at this; omega]; exact g.1 j j1 j2, g.2⟩, id⟩

theorem al_move (h : Mv x y x') : (Al col x y l v a A → Al col x' y l v a A) ∧ (Ar x y v a → Ar x' y v a) :=
  ⟨fun g => ⟨fun j j1 j2 => by rw [h.fix (g.1 j j1 j2).1]; exact g.1 j j1 j2, ⟨h.le g.2.1.1 g.2.1.2, g.2.1.2⟩, g.2.2⟩,
    fun g => ⟨h.ge g.1 (g.1.trans g.2), h.le g.2 le_rfl⟩⟩

namespace Te

variable (I : Te col x y u l v a c k A) (D : Duo col u l a c) (C : Fix col x y e l)
include I D

/-- Nobody but `c` has a level different from `v`. -/
theorem level (hi : i ≠ a) (hR : ∀ j, j ≠ l → j ≠ i → (x j).2 = Ξ - rr col j - 1 / 2) (hv : Ξ ≤ v) : Ξ = v := by
  rcases I.al with h | h
  · obtain ⟨g, g1, g2, g3⟩ := D.h2 i
    have := hR g g1 g2
    rw [(h.1 g g1 g3).2, g3] at this; push_cast at this; linarith
  · have := hR a D.al (Ne.symm hi)
    rw [D.ra] at this; push_cast at this; linarith [h.1]

include C

/-- **A move.** -/
theorem move (h : Mv x y x') (C' : Fix col x' y e l) : Te col x' y u l v a c k A :=
  ⟨I.bs.move C h C', I.k1, I.k2, I.cl.move I.bs D C D.cl I.k1 I.k2 h, ⟨I.cy.1, h.ge I.cy.2 le_rfl⟩, I.al.imp (al_move h).1 (al_move (col := col) (l := l) (A := A) h).2⟩

/-- **The leader looks**: the state stays, or `c` was called for its right rank and all followers are on their rows. -/
theorem lead (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hy : ∀ j, j ≠ l → y' j = y j) (hyl : y l = x l) (hT : Turn col x l ρ (y' l)) :
    Te col x y' u l v a c k A ∨ (k = 1 ∧ Ma col x y' u l v a c ∧ (Al col x y l v a A → P1 col x y' u l v a A) ∧ (Ar x y v a → S2 n x y' u l v a)) := by
  have J := I.bs
  have h0 := I.cl.h0
  have mk : Bs col x y' u l v a → Out (x l) (y' l) (fun _ : Fin n => False) x → Te col x y' u l v a c k A := fun B o =>
    ⟨B, I.k1, I.k2, ⟨h0, o, I.cl.bd⟩, by rw [hy c D.cl]; exact I.cy,
      I.al.imp (al_same D fun j j1 _ => hy j j1).1 (al_same (v := v) (A := A) D fun j j1 _ => hy j j1).2⟩
  by_cases hS : Snd col x l
  swap
  · obtain ⟨h1, h3, -⟩ := J.lead_brk D C hW hy h0 hS hT
    exact .inl (mk h1 h3)
  rcases (J.serve D C hW hy h0 hS hT).2 with h | ⟨h1, h3, -⟩ | ⟨Ξ, ⟨-, hv⟩, hR, q, hq, t, t0, t1, ht, hB⟩
  · exact .inl (mk (J.stay hy h hyl) (by rw [h]; exact Out.self h0))
  · exact .inl (mk h1 h3)
  obtain rfl := I.level D (i := l) (Ne.symm D.al) (fun j j1 _ => hR j j1) hv
  obtain ⟨h1, h3, h4⟩ := hB rfl
  right
  have hk := (I.cl.at_ J D C D.cl I.k1 I.k2 hq t0 t1 ht).2
  have hk : k = 1 := by rw [← hk]; exact D.rc
  subst hk
  have hxc := hR c D.cl
  rw [D.rc] at hxc; push_cast at hxc
  have hxa := hR a D.al
  rw [D.ra] at hxa; push_cast at hxa
  have hyc := I.cy
  push_cast at hyc
  have eyc : (y c).1 = (x c).1 := by rw [C.yx D.cl]
  have hcy : y' c = x c := by rw [hy c D.cl]; exact Prod.ext eyc (by linarith)
  have hya := hy a D.al
  have al1 := fun g : Al col x y l Ξ a A => (show P1 col x y' u l Ξ a A from ⟨by rw [hya]; exact g.2.1, .inl (by rw [hya]; exact g.2.2), fun _ _ =>
      .inr (.inr ⟨h3, .inl ⟨fun h => absurd h h0, fun j j1 j2 => by rw [hy j j1]; exact g.1 j j1 j2⟩⟩)⟩)
  have ar1 := fun g : Ar x y Ξ a => (show Ξ - 3 / 2 ≤ (x a).2 ∧ Ξ - 3 / 2 ≤ (y' a).2 by rw [hya]; exact ⟨g.1, g.1.trans g.2⟩)
  exact ⟨rfl, ⟨h1, by linarith, hcy, I.al.elim (fun g => .inr (.inl (al1 g).le)) fun g => .inr (.inr (ar1 g))⟩, al1, fun g => .inr (ar1 g)⟩

/-- **A follower looks and gets a new target**: it is `c`, and its number falls. -/
theorem foll (hρ : 0 < ρ) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j)
    (hT : Turn col x i ρ (y' i)) (hz : y' i ≠ x i) : i = c ∧ Te col x y' u l v a c k A ∧ dnc ρ v (y' c).2 < dnc ρ v (y c).2 := by
  have J := I.bs
  have h0 := I.cl.h0
  obtain ⟨Ξ, k', ⟨k1, k2⟩, ⟨-, hv⟩, hs, hR, z1, z2, z3⟩ := J.called D C hW hi h0 hρ hT hz
  have hia : i ≠ a := by
    rintro rfl
    have h1 := I.cl.bd.1
    rw [hs] at h1
    have := D.side (n := n) (Ξ := Ξ) (Ξ' := v) (k := k') (k' := k) k2 I.k2
    linarith
  obtain rfl := I.level D hia hR hv
  obtain ⟨rfl, rfl⟩ := I.cl.one J D C D.cl I.k1 I.k2 hi k1 k2 hs
  have hl := hy l hi.symm
  have hk : ((k' : ℕ) : ℝ) ≤ 2 := by exact_mod_cast k2
  refine ⟨rfl, ⟨J.put D hi hy ⟨by linarith, by linarith [(J.fx i hi).2]⟩ (fun h => by rw [D.rc] at h; omega) (.inl z2.le), k1, k2,
    ⟨h0, by rw [hl]; exact I.cl.out, I.cl.bd⟩, ⟨by linarith, z2.le⟩, I.al.imp (al_same D fun j _ j2 => hy j j2).1 (al_same (A := A) D fun j _ j2 => hy j j2).2⟩, ?_⟩
  · rw [hyi]
    refine dnc_lt hρ (by linarith) z2 (z3.imp_left fun h => ?_)
    unfold ends
    simp only [Finset.mem_insert, Finset.mem_singleton]
    have : k' = 1 ∨ k' = 2 := by omega
    rcases this with h' | h' <;> rw [h'] at h <;> push_cast at h
    · exact .inl (by linarith)
    · exact .inr (.inr (.inl (by linarith)))

end Te

/-- **The bounds for a lower level**, if all others are on their rows for it and the leader is on the signal point of a call. -/
theorem Bs.drop (I : Bs col x y u l v a) (D : Duo col u l a c) (C : Fix col x y e l) (hv : v - 1 / 4 ≤ Ξ ∧ Ξ ≤ v) (k1 : 1 ≤ k) (k2 : k ≤ 2)
    (hs : x l = sig n 2 0 Ξ (u c) k) (hR : ∀ j, j ≠ l → j ≠ c → (x j).2 = Ξ - rr col j - 1 / 2) (o : Out (x l) (y l) (fun _ : Fin n => False) x)
    (hcx : (x c).2 = v - 3 / 2) (hcy : y c = x c) (hya : (y a).2 ≤ Ξ - 5 / 4) : ¬ Dw x y l v ∧ Bs col x y u l Ξ a := by
  obtain ⟨-, d2, d3, d4, d5⟩ := C.facts (p := x l) (Ξ := Ξ) (j := c) (k := k) D.cl k1 (by rw [D.k2]; exact k2) (by rw [hs, I.ab c D.cl, D.k2])
  have nD : ¬ Dw x y l v := fun h => by linarith [h.1]
  have hn := o.near (by linarith)
  have hyl : Ξ - 1 / 3 ≤ (y l).2 := by
    rcases I.hh (.inl d4) (.inl (by linarith)) with ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> linarith
  have lo : ∀ j, j ≠ l → rr col j = 2 → (x j).2 ≤ Ξ - 5 / 2 ∧ (y j).2 ≤ Ξ - 5 / 2 := fun j j1 j2 => by
    have h := hR j j1 fun h => by have := D.rc; rw [← h, j2] at this; omega
    rw [j2] at h; push_cast at h
    refine ⟨by linarith, not_lt.1 fun hlt => ?_⟩
    rcases I.rs j j1 (by linarith) with g | g
    · exact nD g
    · rw [g.1, D.ra] at j2; omega
  have fx : ∀ j, j ≠ l → Ξ - 11 / 4 ≤ (x j).2 ∧ (x j).2 ≤ Ξ - 5 / 4 := fun j j1 => by
    refine ⟨by linarith [(I.fx j j1).1], ?_⟩
    by_cases h : j = c
    · rw [h, hcx]; linarith
    · have := rr_one col j
      linarith [hR j j1 h]
  refine ⟨nD, I.ab, fx, fun j j1 => ⟨by linarith [(I.fy j j1).1], ?_⟩, lo, ⟨by linarith, d2.le⟩, ⟨by linarith, by linarith [hn.2.1]⟩,
    fun _ _ => .inl ⟨d3.le, hyl⟩, fun h => absurd h d4, fun j j1 hlt => ?_, .inl (.inl ⟨d4, o⟩)⟩
  · by_cases hja : j = a
    · rw [hja]; exact hya
    by_cases hjc : j = c
    · rw [hjc, hcy]; exact (fx c D.cl).2
    · linarith [(lo j j1 (D.ot j j1 hja hjc)).2]
  · rcases I.rs j j1 hlt with g | g
    · exact absurd g nD
    · exact .inr ⟨g.1, by linarith [g.2]⟩

/-- **A call of `c` from the main state.**  The level of the call is at most `1/4` below `v`.  If `a` goes down, the level is `v` or exactly `1/4` below. -/
theorem Ma.call (I : Ma col x y u l v a c) (D : Duo col u l a c) (C : Fix col x y e l) (hρ : 0 < ρ) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h)
    (h0 : (x l).1 ≠ 0) (hy : ∀ j, j ≠ c → y' j = y j) (hT : Turn col x c ρ (y' c)) (hz : y' c ≠ x c)
    (hS : P1 col x y u l v a A ∨ S2 n x y u l v a) :
    ∃ Ξ k, (v - 1 / 4 ≤ Ξ ∧ Ξ ≤ v) ∧ Te col x y' u l Ξ a c k A ∧
      (S2 n x y u l v a → k = 2) ∧ (k = 2 ∨ Ar x y' Ξ a ∨ (Ξ = v - 1 / 4 ∧ Al col x y' l Ξ a A)) := by
  have J := I.bs
  obtain ⟨Ξ, k, ⟨k1, k2⟩, hv, hs, hR, z1, z2, z3⟩ := J.called D C hW D.cl h0 hρ hT hz
  have hk : ((k : ℕ) : ℝ) ≤ 2 := by exact_mod_cast k2
  have hl := hy l (Ne.symm D.cl)
  have hya := hy a (Ne.symm D.ca)
  have hxa := hR a D.al (Ne.symm D.ca)
  rw [D.ra] at hxa; push_cast at hxa
  have hcx := I.cx
  have nC : ¬ Cl n x y u l v a 2 := Ma.side D hs k2
  have hkv : Ξ = v → k = 2 := fun h => by
    by_contra hk'
    have : k = 1 := by omega
    rw [this] at z1; push_cast at z1; linarith
  have o := out_of J D C D.cl k1 k2 hv.2 (fun h => by rw [D.rc, hkv h]; omega) h0 hs
  have hya5 : (y a).2 ≤ Ξ - 5 / 4 := by
    rcases I.wa with h | h | h
    · exact absurd h nC
    · linarith [h.2]
    · linarith [h.1, (J.fy a D.al).2]
  obtain ⟨nD, B⟩ := J.drop D C hv k1 k2 hs hR o hcx I.cy hya5
  obtain ⟨-, d2, d3, d4, d5⟩ := C.facts (p := x l) (Ξ := Ξ) (j := c) (k := k) D.cl k1 (by rw [D.k2]; exact k2) (by rw [hs, J.ab c D.cl, D.k2])
  have h2c : ∀ {j}, rr col j = 2 → j ≠ c := fun {j} j2 h => by have := D.rc; rw [← h, j2] at this; omega
  have mk : (Al col x y' l Ξ a A ∨ Ar x y' Ξ a) → Te col x y' u l Ξ a c k A := fun g =>
    ⟨B.put D D.cl hy ⟨by linarith, by linarith⟩ (fun h => by rw [D.rc] at h; omega) (.inl z2.le), k1, k2,
      Cl.of h0 (by rw [hl]; exact o) hs, ⟨by linarith, z2.le⟩, g⟩
  have hr : (x a).2 ≤ (y a).2 → Ar x y' Ξ a := fun h => ⟨by linarith, by rw [hya]; exact h⟩
  have hS2 : S2 n x y u l v a → Ξ = v := fun S => by
    rcases S with S | S
    · exact absurd S nC
    · linarith [S.1]
  have h2S : S2 n x y u l v a → k = 2 := fun S => hkv (hS2 S)
  rcases hS with P | S
  swap
  · have := hS2 S
    have := (S.resolve_left nC).2
    exact ⟨Ξ, k, hv, mk (.inr (hr (by linarith))), h2S, .inl (h2S S)⟩
  by_cases hup : (x a).2 ≤ (y a).2
  · exact ⟨Ξ, k, hv, mk (.inr (hr hup)), h2S, .inr (.inl (hr hup))⟩
  rw [not_le] at hup
  have hA : A ≤ (y a).2 := by
    rcases P.oa with h | h | h | h
    · exact h
    · linarith [h.1]
    · exact absurd h nC
    · exact absurd h nD
  -- the followers of the last rank rest
  have key : (∀ h, h ≠ l → rr col h = 2 → y h = x h) ∧ (Ξ = v ∨ Ξ = v - 1 / 4) := by
    have low : Ξ = v - 1 / 4 → ∀ h, h ≠ l → rr col h = 2 → y h = x h := fun e h h1 h2 => by
      have h3 := hR h h1 (h2c h2)
      rw [h2] at h3; push_cast at h3
      refine Prod.ext (by rw [C.yx h1]) (le_antisymm (not_lt.1 fun hlt => ?_) (by linarith [(J.fy h h1).1]))
      rcases J.rs h h1 hlt with g | g
      · exact nD g
      · rw [g.1, D.ra] at h2; omega
    by_cases hx : v - 7 / 4 < (x a).2
    · rcases P.un hup hx with ⟨h, h1, h2, h3⟩ | (h | h | h) | ⟨-, h | h | h⟩
      · have h4 := hR h h1 (h2c h2)
        rw [h2] at h4; push_cast at h4; linarith
      · exact absurd h nC
      · exact absurd h nD
      · linarith [h.1]
      · obtain ⟨g, g1, -, g3⟩ := D.h2 a
        have h4 := hR g g1 (h2c g3)
        rw [g3, (h.2 g g1 g3).2] at h4; push_cast at h4
        exact ⟨fun j j1 j2 => (h.2 j j1 j2).1, .inl (by linarith)⟩
      · linarith [h.1]
      · have h5 := h.1.1
        rw [hs] at h5
        have := D.side (n := n) (Ξ := 0) (Ξ' := Ξ) (k := 1) (k' := k) one_le_two k2
        unfold ax at h5
        linarith
    · have e : Ξ = v - 1 / 4 := by linarith [not_lt.1 hx]
      exact ⟨low e, .inr e⟩
  have hAl : Al col x y' l Ξ a A := by
    refine ⟨fun j j1 j2 => ⟨by rw [hy j (h2c j2)]; exact key.1 j j1 j2, ?_⟩, by rw [hya]; exact ⟨by linarith, by linarith⟩, by rw [hya]; exact hA⟩
    have := hR j j1 (h2c j2)
    rw [j2] at this; push_cast at this; linarith
  refine ⟨Ξ, k, hv, mk (.inl hAl), h2S, ?_⟩
  rcases key.2 with e | e
  · exact .inl (hkv e)
  · exact .inr (.inr ⟨e, hAl⟩)

/-! ## One number for the whole run -/

/-- **The state has the number `N`.**  `v₀` is the first level and `A` the first target of `a`.  Main state with `a` not above its row: at most `j` falls of the level by
`1/4` are left.  Main state with `a` on its row or above it.  `c` has been called: for the wrong rank; or for its right rank while `a` does not go down; or for its right
rank while `a` goes down. -/
def Wt (n : ℕ) (ρ : ℝ) (col : Fin n → Fin m) (u : Fin n → ℝ) (l a c : Fin n) (v₀ A : ℝ) (N : ℕ) (x y : Fin n → ℝ × ℝ) : Prop :=
  ∃ v, v ≤ v₀ ∧
    ((∃ j : ℕ, v₀ - (4 - j) / 4 ≤ v ∧ j ≤ 4 ∧ v - 3 / 2 - A ≤ j / 4 ∧ Ma col x y u l v a c ∧ P1 col x y u l v a A ∧
        5 * Nn n ρ + 4 * (Nn n ρ * j) + Po n ρ x y u l v a ≤ N) ∨
      (v₀ - 5 / 4 ≤ v ∧ Ma col x y u l v a c ∧ S2 n x y u l v a ∧ Nn n ρ + Po n ρ x y u l v a ≤ N) ∨
      ∃ k, Te col x y u l v a c k A ∧
        ((k = 2 ∧ v₀ - 3 / 2 ≤ v ∧ dnc ρ v (y c).2 ≤ N) ∨ (v₀ - 5 / 4 ≤ v ∧ Ar x y v a ∧ 4 * Nn n ρ + dnc ρ v (y c).2 ≤ N) ∨
          ∃ j : ℕ, v₀ - (4 - j) / 4 ≤ v ∧ j ≤ 4 ∧ v - 3 / 2 - A ≤ j / 4 ∧ Al col x y l v a A ∧ 8 * Nn n ρ + 4 * (Nn n ρ * j) + dnc ρ v (y c).2 ≤ N))

namespace Wt

variable {v₀ : ℝ} {N : ℕ} (I : Wt n ρ col u l a c v₀ A N x y) (D : Duo col u l a c) (C : Fix col x y e l)
include I

theorem bs : ∃ v, v₀ - 3 / 2 ≤ v ∧ v ≤ v₀ ∧ Bs col x y u l v a := by
  obtain ⟨v, hv, ⟨j, h1, -, -, h2, -⟩ | ⟨h1, h2, -⟩ | ⟨k, h2, ⟨-, h1, -⟩ | ⟨h1, -⟩ | ⟨j, h1, -⟩⟩⟩ := I
  · have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
    exact ⟨v, by linarith, hv, h2.bs⟩
  · exact ⟨v, by linarith, hv, h2.bs⟩
  · exact ⟨v, h1, hv, h2.bs⟩
  · exact ⟨v, by linarith, hv, h2.bs⟩
  · have := (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
    exact ⟨v, by linarith, hv, h2.bs⟩

theorem mono {N' : ℕ} (h : N ≤ N') : Wt n ρ col u l a c v₀ A N' x y := by
  obtain ⟨v, hv, ⟨j, h1, h2, h3, M, P, hN⟩ | ⟨h1, M, S, hN⟩ | ⟨k, E, hE⟩⟩ := I
  · exact ⟨v, hv, .inl ⟨j, h1, h2, h3, M, P, hN.trans h⟩⟩
  · exact ⟨v, hv, .inr (.inl ⟨h1, M, S, hN.trans h⟩)⟩
  · refine ⟨v, hv, .inr (.inr ⟨k, E, hE.imp (fun g => ⟨g.1, g.2.1, g.2.2.trans h⟩) (Or.imp (fun g => ⟨g.1, g.2.1, g.2.2.trans h⟩) ?_)⟩)⟩
    exact fun ⟨j, h1, h2, h3, h4, h5⟩ => ⟨j, h1, h2, h3, h4, h5.trans h⟩

include D C

theorem move (hρ : 0 < ρ) (h : Mv x y x') (C' : Fix col x' y e l) : Wt n ρ col u l a c v₀ A N x' y := by
  obtain ⟨v, hv, ⟨j, h1, h2, h3, M, P, hN⟩ | ⟨h1, M, S, hN⟩ | ⟨k, E, hE⟩⟩ := I
  · obtain ⟨M', -, -, P', -⟩ := M.move (A := A) D C h C'
    exact ⟨v, hv, .inl ⟨j, h1, h2, h3, M', P' P, (Nat.add_le_add_left (M.move_po D C hρ h C') _).trans hN⟩⟩
  · obtain ⟨M', -, -, -, S'⟩ := M.move (A := A) D C h C'
    exact ⟨v, hv, .inr (.inl ⟨h1, M', S' S, (Nat.add_le_add_left (M.move_po D C hρ h C') _).trans hN⟩)⟩
  · refine ⟨v, hv, .inr (.inr ⟨k, E.move D C h C', hE.imp_right (Or.imp ?_ ?_)⟩)⟩
    · exact fun ⟨h1, h2, h3⟩ => ⟨h1, (al_move (col := col) (l := l) (A := A) h).2 h2, h3⟩
    · exact fun ⟨j, h1, h2, h3, h4, h5⟩ => ⟨j, h1, h2, h3, (al_move h).1 h4, h5⟩

theorem lead (hρ : 0 < ρ) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hy : ∀ j, j ≠ l → y' j = y j) (hyl : y l = x l) {ρ' : ℝ} (hT : Turn col x l ρ' (y' l)) :
    Wt n ρ col u l a c v₀ A N x y' := by
  obtain ⟨v, hv, ⟨j, h1, h2, h3, M, P, hN⟩ | ⟨h1, M, S, hN⟩ | ⟨k, E, hE⟩⟩ := I
  · obtain ⟨M', -, -, P', -⟩ := M.lead (A := A) D C hW hy hyl hT
    exact ⟨v, hv, .inl ⟨j, h1, h2, h3, M', P' P, (Nat.add_le_add_left (M.lead_po D C hρ hW hy hyl hT) _).trans hN⟩⟩
  · obtain ⟨M', -, -, -, S'⟩ := M.lead (A := A) D C hW hy hyl hT
    exact ⟨v, hv, .inr (.inl ⟨h1, M', S' S, (Nat.add_le_add_left (M.lead_po D C hρ hW hy hyl hT) _).trans hN⟩)⟩
  · have hc := hy c D.cl
    rcases E.lead D C hW hy hyl hT with E' | ⟨rfl, M, P, S⟩
    · refine ⟨v, hv, .inr (.inr ⟨k, E', ?_⟩)⟩
      rw [hc]
      refine hE.imp_right (Or.imp ?_ ?_)
      · exact fun ⟨h1, h2, h3⟩ => ⟨h1, (al_same (col := col) (A := A) D fun j j1 _ => hy j j1).2 h2, h3⟩
      · exact fun ⟨j, h1, h2, h3, h4, h5⟩ => ⟨j, h1, h2, h3, (al_same D fun j j1 _ => hy j j1).1 h4, h5⟩
    · have hp := po_lt M.bs hρ
      rcases hE with ⟨h, -⟩ | ⟨h1, h2, h3⟩ | ⟨j, h1, h2, h3, h4, h5⟩
      · omega
      · exact ⟨v, hv, .inr (.inl ⟨h1, M, S h2, by omega⟩)⟩
      · exact ⟨v, hv, .inl ⟨j, h1, h2, h3, M, P h4, by omega⟩⟩

theorem foll (hρ : 0 < ρ) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hi : i ≠ l) (hyi : y i = x i) (hy : ∀ j, j ≠ i → y' j = y j)
    (hT : Turn col x i ρ (y' i)) (hz : y' i ≠ x i) : ∃ N', N' < N ∧ Wt n ρ col u l a c v₀ A N' x y' := by
  obtain ⟨v, hv, I⟩ := I
  -- a main state
  have main : ∀ M : Ma col x y u l v a c, (P1 col x y u l v a A ∨ S2 n x y u l v a) → ¬ ((x l).1 = 0 ∨ i ≠ c) →
      ∃ Ξ k, (v - 1 / 4 ≤ Ξ ∧ Ξ ≤ v) ∧ Te col x y' u l Ξ a c k A ∧ dnc ρ Ξ (y' c).2 < Nn n ρ ∧
        (S2 n x y u l v a → k = 2) ∧ (k = 2 ∨ Ar x y' Ξ a ∨ (Ξ = v - 1 / 4 ∧ Al col x y' l Ξ a A)) := fun M hS hno => by
    push Not at hno
    obtain ⟨h0, rfl⟩ := hno
    obtain ⟨Ξ, k, h1, E, h2⟩ := M.call D C hρ hW h0 hy hT hz hS
    refine ⟨Ξ, k, h1, E, ?_, h2⟩
    have h3 := Finset.single_le_sum (f := fun j => if j = l then 0 else dnc ρ Ξ (y' j).2) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [ite_eq_right hi] at h3
    exact h3.trans_lt (su_lt_nn E.bs hρ (f := fun _ => dnc ρ Ξ) fun _ => .inl rfl)
  rcases I with ⟨j, h1, h2, h3, M, P, hN⟩ | ⟨h1, M, S, hN⟩ | ⟨k, E, hE⟩
  · by_cases hno : (x l).1 = 0 ∨ i ≠ c
    · obtain ⟨M', h4, P', -⟩ := M.foll (A := A) D C hρ hW hi hyi hy hT hz hno
      exact ⟨5 * Nn n ρ + 4 * (Nn n ρ * j) + Po n ρ x y' u l v a, by omega, v, hv, .inl ⟨j, h1, h2, h3, M', P' P, le_rfl⟩⟩
    obtain ⟨Ξ, k, ⟨g1, g2⟩, E, g3, -, g4⟩ := main M (.inl P) hno
    have hj := (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
    rcases g4 with g4 | g4 | ⟨g4, g5⟩
    · exact ⟨dnc ρ Ξ (y' c).2, by omega, Ξ, by linarith, .inr (.inr ⟨k, E, .inl ⟨g4, by linarith, le_rfl⟩⟩)⟩
    · exact ⟨4 * Nn n ρ + dnc ρ Ξ (y' c).2, by omega, Ξ, by linarith, .inr (.inr ⟨k, E, .inr (.inl ⟨by linarith, g4, le_rfl⟩)⟩)⟩
    · have h5 : (1 : ℝ) ≤ j := by linarith [g5.2.1.2, g5.2.2]
      obtain ⟨i', rfl⟩ : ∃ i', j = i' + 1 := Nat.exists_eq_add_of_le' (by exact_mod_cast h5)
      push_cast at h1 h3
      have e : Nn n ρ * (i' + 1) = Nn n ρ * i' + Nn n ρ := Nat.mul_succ _ _
      exact ⟨8 * Nn n ρ + 4 * (Nn n ρ * i') + dnc ρ Ξ (y' c).2, by omega, Ξ, by linarith,
        .inr (.inr ⟨k, E, .inr (.inr ⟨i', by linarith, by omega, by linarith, g5, le_rfl⟩)⟩)⟩
  · by_cases hno : (x l).1 = 0 ∨ i ≠ c
    · obtain ⟨M', h4, -, S'⟩ := M.foll (A := A) D C hρ hW hi hyi hy hT hz hno
      exact ⟨Nn n ρ + Po n ρ x y' u l v a, by omega, v, hv, .inr (.inl ⟨h1, M', S' S, le_rfl⟩)⟩
    obtain ⟨Ξ, k, ⟨g1, g2⟩, E, g3, g4, -⟩ := main M (.inr S) hno
    exact ⟨dnc ρ Ξ (y' c).2, by omega, Ξ, by linarith, .inr (.inr ⟨k, E, .inl ⟨g4 S, by linarith, le_rfl⟩⟩)⟩
  · obtain ⟨rfl, E', h4⟩ := E.foll D C hρ hW hi hyi hy hT hz
    rcases hE with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨j, h1, h2, h3, h5, h6⟩
    · exact ⟨dnc ρ v (y' i).2, by omega, v, hv, .inr (.inr ⟨k, E', .inl ⟨h1, h2, le_rfl⟩⟩)⟩
    · exact ⟨4 * Nn n ρ + dnc ρ v (y' i).2, by omega, v, hv, .inr (.inr ⟨k, E', .inr (.inl ⟨h1, (al_same (col := col) (A := A) D fun j _ j2 => hy j j2).2 h2, le_rfl⟩)⟩)⟩
    · exact ⟨8 * Nn n ρ + 4 * (Nn n ρ * j) + dnc ρ v (y' i).2, by omega, v, hv,
        .inr (.inr ⟨k, E', .inr (.inr ⟨j, h1, h2, h3, (al_same D fun j _ j2 => hy j j2).1 h5, le_rfl⟩)⟩)⟩

end Wt

/-! ## The first main state -/

/-- **A leader that is ordered away from the middle column in a good view goes to the signal point of a follower that is not on its row.** -/
theorem first_out {z : ℝ × ℝ} (C : Fix col x y e l) (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (h0 : (x l).1 = 0) (hT : Turn col x l ρ z) :
    z.1 = 0 ∨ z.2 = (x l).2 ∨ ∃ Ξ j, j ≠ l ∧ (∀ i, i ≠ l → Gd col x Ξ i) ∧ (x l).2 = Ξ ∧ (x j).2 ≠ rowOf col Ξ j ∧
      ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ z = onWay 0 Ξ (signalFor col x 0 Ξ j) β := by
  have ho := C.ho
  have hn := C.hn
  have hc := C.hc
  have hl := C.hl
  rcases lead_see ho hn hc hl hW hT with ⟨h, -⟩ | K' | ⟨hS', -⟩
  · exact absurd h0 h
  · exact (K'.mid h0).imp_right .inl
  have hL : Look col x l z := by
    obtain ⟨Q, σ, β, s, -, hQ, hs, b0, b1, hz, -⟩ := hT
    exact ⟨Q, σ, β, s, hQ, hs, b0, b1, hz⟩
  obtain ⟨Q, σ, β, t, hQ, hs, b0, b1, hz⟩ := hL
  have hA := SevenSpan.pts_iff hQ
  have inn : ∀ {j}, j ≠ l → Inner n (x j).1 := fun hj => (foll_iff ho hn hc hl).2 hj
  have e1 : z.1 = β * t.1 := by rw [hz]; unfold partWay; simp only; rw [h0]; ring
  have e2 : z.2 = (x l).2 + β * t.2 := by rw [hz]; unfold partWay; simp only; ring
  rcases hs with ⟨-, H, hH, -⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
  · exfalso
    obtain ⟨b, j, hj, hne⟩ := ((SevenSpan.home_iff hA).1 hH).2.2
    obtain ⟨rfl, rfl⟩ := C.ld hj
    exact hne h0
  · exfalso
    have := (((SevenSpan.wait_iff hA).1 hW').1 0 l hl).1
    rw [offs_mid, h0, abs_zero] at this
    norm_num at this
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', -, hs⟩
  · exact absurd hl (SevenSpan.not_lead hu)
  obtain rfl := (base_odd ho).1 hb'
  rcases hs with ⟨⟨c, -, hS⟩, hT⟩ | ⟨hno, -⟩
  swap
  · exfalso
    obtain ⟨c, hcK, hS⟩ := hS'
    refine hno ⟨c, hcK, ?_⟩
    rw [Length.sight_insert _ hQ rfl]
    exact Length.sound_down _ hS
  have hO : ¬ Outside 0 (x l).1 := by unfold Outside; rw [ite_eq_left rfl, h0, abs_zero]; norm_num
  obtain ⟨-, Ξ₀, hS⟩ := hS
  have hgood : ∃ Ξ₀, InFinal n (palette col) (insert (((x l).1, (0 : ℝ)), c) Q) Ξ₀ ∨ ∀ q ∈ Q, Foll n q.1.1 → Good (palette col) Ξ₀ q := by
    rcases hS with ⟨-, hg, -⟩ | h
    · refine ⟨Ξ₀, .inr fun q hq hf => (hg q (Finset.mem_insert_of_mem hq) hf).resolve_right ?_⟩
      rintro ⟨b, hb, -, -, q', hq', hw, e'⟩
      obtain rfl := (base_odd ho).1 hb
      obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
      rcases Finset.mem_insert.1 hq' with rfl | hq'
      · exact (sig_facts ho (C.onc hj) (inn hj).foll (rk_pos (mem_palette col j)) (rk_le _ _) Ξ₀).2.2.2.1
          ((congrArg Prod.fst e').symm.trans h0)
      · obtain ⟨g, hg, rfl⟩ := (hQ q').1 hq'
        exact inn hg 0 hl.1 hw
    · exact ⟨Ξ₀, .inl h⟩
  have still : t = ((x l).1, 0) → z.1 = 0 := fun h => by rw [e1, h, h0]; ring
  rcases SevenSpanMid.sound_step ho hn hc hl hQ hO hgood hT with ht | ⟨Ξ, hP, ht⟩ | ⟨Ξ, hSv, ht⟩
  · exact .inl (still ht)
  · left
    rcases ht with ⟨-, ht⟩ | ⟨-, ⟨-, k, -, ht⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ht⟩⟩⟩
    · rw [e1, ht]; ring
    · rw [e1, ht]; ring
    · rw [e1, ht]; ring
    · exact still ht
  · have hgd := (SevenSpanMid.serves ho hn hc hl hQ hSv).1
    rcases ht with ⟨-, ⟨⟨-, h0'⟩, ⟨-, q, hq, hTd, -, ht⟩ | ⟨-, ht⟩⟩ | ⟨-, ⟨-, q, hq, -, ⟨s, s0, s1, -⟩, -⟩ | ⟨-, ht⟩⟩⟩ | ⟨-, ht⟩
    · right; right
      obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
      refine ⟨Ξ + (x l).2, j, hj, hgd, by rw [← h0', zero_add], fun hr => hTd.2.2 ?_, β, b0, b1, ?_⟩
      · show (x j).2 - (x l).2 = row Ξ (rk (palette col) (col j))
        rw [hr, row_eq]; unfold row; ring
      · have up : signalFor col x 0 (Ξ + (x l).2) j =
            ((sigOf n (palette col) 0 Ξ (lower (x l).2 x j, col j)).1, (sigOf n (palette col) 0 Ξ (lower (x l).2 x j, col j)).2 + (x l).2) :=
          SevenSpanOdd.sig_up _ _ _ _ _
        rw [hz, ht, up]
        unfold partWay onWay
        refine Prod.ext ?_ ?_ <;> simp only
        · rw [h0]
        · rw [← h0']; ring
    · exact .inl (still ht)
    · exfalso
      obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
      have hne := (sig_facts ho (C.onc hj) (inn hj).foll (rk_pos (mem_palette col j)) (rk_le _ _) Ξ).2.2.2.1
      have s1 : (x l).1 - 0 = _ := s1
      rw [h0, sub_self, sub_zero] at s1
      exact (mul_ne_zero s0.ne' hne) s1.symm
    · left; rw [e1, ht]; ring
    · left; rw [e1, ht]; ring

/-- **A leader on the middle column that is ordered outwards goes to the side of `a`**, or another follower is still on `v`. -/
def Ou (n : ℕ) (x y : Fin n → ℝ × ℝ) (u : Fin n → ℝ) (l : Fin n) (v : ℝ) (a : Fin n) : Prop :=
  (x l).1 = 0 → (y l).1 = 0 ∨ (y l).2 = (x l).2 ∨ 0 < ax n u a * (y l).1 ∨ ∃ j, (j ≠ l ∧ j ≠ a) ∧ (x j).2 = v

variable {θ : ℝ}

theorem Ou.move (U : Ou n x y u l v a) (I : Pe col x y l v a θ) (C : Fix col x y e l) (H : Mv x y x') : Ou n x' y u l v a := by
  intro h0
  obtain ⟨β, b0, b1, hβ⟩ := id H l
  have pin : (x l).1 = 0 → ∀ j, j ≠ l → j ≠ a → x' j = x j := fun g j j1 j2 => H.fix (I.gd C g j1 j2).1
  rcases I.ld with ⟨-, o⟩ | ⟨q, hq, t, t', t0, t1, t0', t1', p1, p2, -⟩ | ⟨g0, g1 | g1⟩
  · exfalso
    have hm := (o.move b0 b1).side
    rw [← hβ, h0, zero_mul] at hm
    exact lt_irrefl _ hm
  · obtain ⟨-, -, -, c4, -⟩ := C.facts (p := signalFor col x 0 v q) (Ξ := v) hq (rk_pos (mem_palette col q)) (rk_le _ _) rfl
    have ex : x' l = onWay 0 v (signalFor col x 0 v q) (t + β * (t' - t)) := by rw [hβ, p1, p2, way_ray]
    have e1 : (x' l).1 = (t + β * (t' - t)) * (signalFor col x 0 v q).1 := by rw [ex]; unfold onWay; simp only; ring
    rw [h0] at e1
    have e3 := (mul_eq_zero.1 e1.symm).resolve_right c4
    have k1 := mul_nonneg (sub_nonneg.2 b1) t0
    have k2 := mul_nonneg b0 t0'
    have k3 : β * t' = 0 := by linarith
    have k4 : (1 - β) * t = 0 := by linarith
    rcases mul_eq_zero.1 k4 with h | h
    · left
      have : β = 1 := by linarith
      rw [this, one_mul] at k3
      rw [p2, k3]; unfold onWay; simp
    · have ez : x' l = x l := by rw [ex, p1, e3, h]
      have hx : (x l).1 = 0 := by rw [← ez]; exact h0
      rw [ez]
      exact (U hx).imp_right (Or.imp_right (Or.imp_right fun ⟨j, j1, j2⟩ => ⟨j, j1, by rw [pin hx j j1.1 j1.2]; exact j2⟩))
  · exact .inl g1
  · exact .inr (.inl (le_antisymm (H.ge g1.le le_rfl) (H.le g1.ge le_rfl)))

theorem Ou.lead (D : Duo col u l a c) (I : Pe col x y l v a θ) (C : Fix col x y e l) (hu : ∀ j, j ≠ l → (x j).1 = u j) (hS : ¬ Served col x y l v a)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hT : Turn col x l ρ (y' l)) : Ou n x y' u l v a := by
  intro h0
  have hg : ∀ j, j ≠ l → j ≠ a → Gd col x v j := fun j h1 h3 => (I.gd C h0 h1 h3).2
  rcases first_out C hW h0 hT with h | h | ⟨Ξ, j, hj, hG, -, hr, β, b0, b1, h⟩
  · exact .inl h
  · exact .inr (.inl h)
  obtain rfl := SevenOddPending.same_level C.hn (I.kin C) I.al hg (I.ba.fo a I.al).2.2 (I.high C hS h0) hG
  have hv := (hG j hj).resolve_right hr
  by_cases hja : j = a
  swap
  · exact .inr (.inr (.inr ⟨j, ⟨hj, hja⟩, hv⟩))
  subst hja
  have es : (signalFor col x 0 Ξ j).1 = ax n u j := by
    show (sig n (palette col).card 0 Ξ (x j).1 (rr col j)).1 = _
    rw [D.k2, D.ra, hu j hj]; rfl
  have e1 : (y' l).1 = β * ax n u j := by rw [h, ← es]; unfold onWay; simp only; ring
  rcases b0.eq_or_lt with hb | hb
  · left; rw [e1, ← hb, zero_mul]
  · right; right; left
    have := mul_pos hb (sq_pos_of_ne_zero (D.ax_ne (n := n)))
    rw [e1]
    have e : ax n u j * (β * ax n u j) = β * ax n u j ^ 2 := by ring
    rw [e]; exact this

theorem Ou.foll (U : Ou n x y u l v a) (hi : i ≠ l) (hy : ∀ j, j ≠ i → y' j = y j) : Ou n x y' u l v a := by
  unfold Ou; rw [hy l hi.symm]; exact U

/-- **From `Served` to the main state.** -/
theorem first (D : Duo col u l a c) (C : Fix col x y e l) (hu : ∀ j, j ≠ l → (x j).1 = u j) (I : Pe col x y l v a θ) (hS : Served col x y l v a)
    (U : SevenOddSingle.Up col x y l v a) (O : Ou n x y u l v a) : Ma col x y u l v a c ∧ P1 col x y u l v a (y a).2 := by
  obtain ⟨h0, hD, hle⟩ := hS
  have hwr := I.wr0
  rw [row_eq, D.ra] at hle hwr; push_cast at hle hwr
  have hcD := hD c D.cl D.ca
  obtain ⟨d1, d3⟩ := I.dp ⟨c, ⟨D.cl, D.ca⟩, .inl hcD⟩ (by rw [h0, abs_zero]; norm_num)
  have dn : ∀ j, j ≠ l → j ≠ a → y j = x j ∧ (x j).2 = v - rr col j - 1 / 2 := fun j j1 j2 => ⟨(hD j j1 j2).1, by rw [(hD j j1 j2).2, row_eq]⟩
  have hya : (y a).2 ≤ (x a).2 := (I.ba.fo a D.al).2.1
  have fo : ∀ j, j ≠ l → v - 11 / 4 ≤ (y j).2 ∧ (y j).2 ≤ (x j).2 ∧ (x j).2 ≤ v - 3 / 2 := fun j hj => by
    have := (I.ba.fo j hj).1
    rw [D.kc] at this
    refine ⟨by linarith, (I.ba.fo j hj).2.1, ?_⟩
    by_cases h : j = a
    · rw [h]; linarith
    · have := rr_one col j
      rw [(dn j hj h).2]; linarith
  have x1 := I.ba.xl
  have y1 := I.ba.yl
  rw [D.kc] at x1 y1
  have hne : ∀ j, rr col j = 2 → j ≠ a := fun j j2 h => by rw [h, D.ra] at j2; omega
  -- the leader
  have hv : (∃ q, q ≠ l ∧ ∃ t, x l = onWay 0 v (signalFor col x 0 v q) t) → (x l).2 = v := fun ⟨q, hq, t, h1⟩ => by
    obtain ⟨-, -, -, c4, -⟩ := C.facts (p := signalFor col x 0 v q) (Ξ := v) hq (rk_pos (mem_palette col q)) (rk_le _ _) rfl
    have e1 : (x l).1 = t * (signalFor col x 0 v q).1 := by rw [h1]; unfold onWay; simp only; ring
    rw [h0] at e1
    rw [h1, (mul_eq_zero.1 e1.symm).resolve_right c4]; unfold onWay; simp
  have hld : (y l).1 = 0 ∨ (y l).2 ≤ (x l).2 := by
    rcases I.ld with ⟨h, -⟩ | ⟨q, hq, t, t', -, -, -, -, h1, -, -⟩ | ⟨-, h⟩
    · exact absurd h0 h
    · right; rw [hv ⟨q, hq, t, h1⟩]; exact y1.2
    · exact h.imp_right le_of_eq
  have hrs : ∀ h, h ≠ l → rr col h = 2 → y h = x h ∧ (x h).2 = v - 5 / 2 := fun h h1 h2 => by
    obtain ⟨g1, g2⟩ := dn h h1 (hne h h2)
    rw [h2] at g2; push_cast at g2
    exact ⟨g1, by linarith⟩
  have hB : Br col x y u l v a := by
    refine ⟨⟨d1, d3⟩, ?_⟩
    have k1 : ((y l).1 = 0 ∨ (y l).2 = (x l).2) → (x l).2 ≤ (y l).2 := fun k => U h0 k ⟨c, ⟨D.cl, D.ca⟩, hcD⟩
    rcases O h0 with h | h | h | ⟨j, ⟨j1, j2⟩, j3⟩
    · exact .inl ⟨fun _ => k1 (.inl h), hrs⟩
    · exact .inl ⟨fun _ => k1 (.inr h), hrs⟩
    · rcases I.ld with ⟨h', -⟩ | ⟨q, hq, t, t', -, -, -, -, h1, -, -⟩ | ⟨-, h'⟩
      · exact absurd h0 h'
      · exact .inr (.inr ⟨⟨by rw [h0, mul_zero], fun _ => hv ⟨q, hq, t, h1⟩⟩, h.le, fun h' => by rw [h', mul_zero] at h; exact absurd h (lt_irrefl _)⟩)
      · exact .inl ⟨fun _ => k1 h', hrs⟩
    · have := rr_one col j
      linarith [(dn j j1 j2).2]
  refine ⟨⟨⟨hu, fun j hj => ⟨(fo j hj).1.trans (fo j hj).2.1, by linarith [(fo j hj).2.2]⟩, fun j hj => ⟨(fo j hj).1, by linarith [(fo j hj).2.1, (fo j hj).2.2]⟩,
    fun j hj j2 => ?_, ⟨by linarith [x1.1], x1.2⟩, ⟨by linarith [y1.1], y1.2⟩, fun _ _ => .inl ⟨d1, d3⟩, fun _ => .inr (by linarith),
    fun j hj hlt => absurd (fo j hj).2.1 (not_le.2 hlt), .inl (.inr ⟨h0, hld⟩)⟩, ?_, (dn c D.cl D.ca).1, .inr (.inl ⟨by linarith, by linarith⟩)⟩,
    ⟨by linarith, by linarith⟩, .inl le_rfl, fun _ _ => .inr (.inr hB)⟩
  · obtain ⟨g1, g2⟩ := hrs j hj j2
    exact ⟨g2.le, by rw [g1]; exact g2.le⟩
  · have := (dn c D.cl D.ca).2
    rw [D.rc] at this; push_cast at this; linarith

end states

/-! ## Runs -/

section runs

open SevenOddHeld (event Going)
open SevenOddEnter (Soon Held NearRow near_of_close rests_of_units)
open SevenOddPending (PeAt ServedAt short keeps_pe start_pe held_level pe_step gone_run)
open SevenOddShort (quiet)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c ρ v : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {u : Fin w.1.n → ℝ}
  {l i j a b : Fin w.1.n} {s T t t₁ : ℕ}

/-- **The counting argument, with one number for the state**: if the number does not grow, and falls when a follower gets a new target, a run that is never at rest has
fewer than `2 (N + 1)` epochs. -/
theorem count (G : Going r α c v e l (fun j => j ≠ l) s T) (H : ∀ t, s ≤ t → t ≤ T → tgt r α c t ≠ plc r α c t) (W : ℕ → ℕ → Prop)
    (h1 : ∀ t N, s ≤ t → t < T → W N t → W N (t + 1))
    (h2 : ∀ t N, s ≤ t → t < T → W N t → ∀ i, i ≠ l → tgt r α c (t + 1) i ≠ tgt r α c t i → ∃ N', N' < N ∧ W N' (t + 1)) :
    ∀ (N s' : ℕ), s ≤ s' → W N s' → r.EpochsBetween (2 * (N + 1)) s' T → False := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro s' hs hW hE
    have hE' : r.EpochsBetween (2 + 2 * N) s' T := epochs_fewer hE (by omega)
    obtain ⟨q, e1, e2⟩ := epochs_add _ hE'
    have l1 := epochs_le e1
    have l2 := epochs_le e2
    have keep : ∀ t, s' ≤ t → t ≤ T → W N t := fun t t1 => by
      induction t, t1 using Nat.le_induction with
      | base => exact fun _ => hW
      | succ t t1 ih' => exact fun t2 => h1 t N (by omega) (by omega) (ih' (by omega))
    refine quiet G H hs l2 e1 fun t t1 t2 i hi => ?_
    by_contra hne
    obtain ⟨N', g1, g2⟩ := h2 t N (by omega) (by omega) (keep t t1 (by omega)) i hi hne
    exact ih N' g1 (t + 1) (by omega) g2 (epochs_earlier (show t + 1 ≤ q by omega) (epochs_fewer e2 (by omega)))

/-- The number of epochs for `n` robots and `ρ = δ / α`; `Nn n ρ = n (⌊3 / (2 ρ)⌋ + 4) + 1`. -/
def time (n : ℕ) (ρ : ℝ) : ℕ := 6 + 2 * (24 * Nn n ρ + 1)

/-- **Until the leader is served**: a start with one wrong call that is not over soon reaches the main state within six epochs. -/
theorem reach (G : Going r α c v e l (fun j => j ≠ l) s T) (D : Duo w.1.col u l a b) (hu : ∀ j, j ≠ l → (plc r α c s j).1 = u j)
    (I : PeAt r α c v 0 l a s) (hyl : tgt r α c s l = plc r α c s l) {q : ℕ} (hq : q ≤ T) (hE : r.EpochsBetween 6 s q) :
    ∃ t, s ≤ t ∧ t ≤ q ∧ ∃ A, v - 5 / 2 ≤ A ∧ Ma w.1.col (plc r α c t) (tgt r α c t) u l v a b ∧ P1 w.1.col (plc r α c t) (tgt r α c t) u l v a A := by
  have hS : ∃ t, s ≤ t ∧ t ≤ q ∧ PeAt r α c v 0 l a t ∧ ServedAt r α c v l a t := by
    by_contra h
    push Not at h
    have G' : Going r α c v e l (fun j => j ≠ l) s q :=
      ⟨G.pos, G.adm, G.n5, G.odd, G.two, G.stay, G.lead, G.crew, fun t t1 t2 B => G.goes t t1 (by omega) B⟩
    exact short G' (keeps_pe G' h) D.al I hE
  obtain ⟨t, ⟨t1, t2, J, hS⟩, hmin⟩ : ∃ t, (s ≤ t ∧ t ≤ q ∧ PeAt r α c v 0 l a t ∧ ServedAt r α c v l a t) ∧
      ∀ p, p < t → ¬ (s ≤ p ∧ p ≤ q ∧ PeAt r α c v 0 l a p ∧ ServedAt r α c v l a p) :=
    ⟨Nat.find hS, Nat.find_spec hS, fun p => Nat.find_min hS⟩
  have hmin' : ∀ p, s ≤ p → p < t → ¬ (PeAt r α c v 0 l a p ∧ ServedAt r α c v l a p) := fun p p1 p2 h => hmin p p2 ⟨p1, by omega, h⟩
  have U := SevenOddSingle.up_first G I (fun _ _ _ => by rw [hyl]) t1 (by omega) hS hmin'
  have hu' : ∀ p, s ≤ p → ∀ j, j ≠ l → (plc r α c p j).1 = u j := fun p p1 j hj => ((G.fix le_rfl).same (G.fix p1) hj).trans (hu j hj)
  have key : ∀ p, s ≤ p → p ≤ t → PeAt r α c v 0 l a p ∧ Ou w.1.n (plc r α c p) (tgt r α c p) u l v a := fun p p1 => by
    induction p, p1 using Nat.le_induction with
    | base => exact fun _ => ⟨I, fun _ => .inr (.inl (by rw [hyl]))⟩
    | succ p p1 ih =>
      intro p2
      obtain ⟨J, V⟩ := ih (by omega)
      have hS' : ¬ ServedAt r α c v l a p := fun h => hmin' p p1 (by omega) ⟨J, h⟩
      have C := G.fix p1
      have J' : PeAt r α c v 0 l a (p + 1) := by
        rcases pe_step G p1 (by omega) J hS' with h | h
        · exact h.1
        · obtain ⟨g, b, d, E⟩ := gone_run G (by omega) h p2 (by omega)
          exact absurd hS.1 E.o0
      refine ⟨J', ?_⟩
      have hW := (G.goes p p1 (by omega) J.ba).2
      rcases event G.pos G.adm G.n5 G.two (G.stay p p1) with ⟨g1, g3⟩ | ⟨i, g1, g3, g4, hT⟩
      · rw [g1]; exact V.move J C g3
      · rw [g3]
        by_cases hi : i = l
        · subst hi; exact Ou.lead D J C (hu' p p1) hS' hW hT
        · exact V.foll hi g4
  obtain ⟨M, P⟩ := first D (G.fix t1) (hu' t t1) J hS U (key t t1 le_rfl).2
  have := (J.ba.fo a D.al).1
  rw [D.kc] at this
  exact ⟨t, t1, t2, _, by linarith, M, P⟩

/-- **One wrong call is pending, two colours, the leader of the last rank, for a team as in `Duo`**: within `time n (δ / α)` epochs the start is over or all robots rest,
near a height at most `7/4` below the old row. -/
theorem pending (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hl : Leads (plc r α c s) 0 l) (hSr : Srv w.1.col (plc r α c s) l v)
    (hρ : v ≤ ρ ∧ ρ ≤ v + 1 / 4) (hrest : ∀ j, j ≠ a → tgt r α c s j = plc r α c s j)
    (hw : row v (palette w.1.col).card ≤ (tgt r α c s a).2 ∧ (tgt r α c s a).2 ≤ (plc r α c s a).2 ∧ (tgt r α c s a).2 < rowOf w.1.col v a)
    (D : Duo w.1.col (fun j => (plc r α c s j).1) l a b) (hE : r.EpochsBetween (time w.1.n (δ / α)) s T) :
    ∃ ρ', ρ - 7 / 4 ≤ ρ' ∧ ρ' ≤ ρ ∧ Soon r α c (ρ' * α) s T := by
  by_contra hno
  push Not at hno
  have hno0 := hno ρ (by linarith) le_rfl
  obtain ⟨q, e1, e2⟩ := epochs_add 6 (b := 2 * (24 * Nn w.1.n (δ / α) + 1)) hE
  have l2 := epochs_le e2
  obtain ⟨e, G, I⟩ := start_pe (θ := 0) hδ hr ho hn h2 hFr hl hSr ⟨hρ.1, by linarith [hρ.2]⟩ D.al hrest le_rfl ⟨hw.1, hw.2.1, by linarith [hw.2.2]⟩ hno0
  have hα := (G.stay s le_rfl).1
  have hρ' : 0 < δ / α := div_pos G.pos hα
  obtain ⟨t, t1, t2, A, hA, M, P⟩ := reach G D (fun _ _ => rfl) I (hrest l D.al.symm) l2 e1
  have G' : Going r α c v e l (fun j => j ≠ l) t T :=
    ⟨G.pos, G.adm, G.n5, G.odd, G.two, fun q hq => G.stay q (by omega), (G.fix t1).hl, G.crew, fun q q1 q2 B => G.goes q (by omega) q2 B⟩
  let W : ℕ → ℕ → Prop := fun N p => Wt w.1.n (δ / α) w.1.col (fun j => (plc r α c s j).1) l a b v A N (plc r α c p) (tgt r α c p)
  have goes : ∀ N p, t ≤ p → p ≤ T → W N p → tgt r α c p ≠ plc r α c p ∧ ¬ ∃ h, WaitAt w.1.n (Finset.univ.image (plc r α c p)) h := fun N p p1 p2 hW => by
    obtain ⟨z, z1, z2, S⟩ := Wt.bs hW
    have hN : NearRow r α (z * α) p := near_of_close (c := c) hα fun i => by
      change |(plc r α c p i).2 - z| ≤ 3 * ((palette w.1.col).card : ℝ) + 3 ∧ |(tgt r α c p i).2 - z| ≤ 3 * ((palette w.1.col).card : ℝ) + 3
      rw [D.kc]
      have key : ∀ {y : ℝ}, z - 35 / 4 ≤ y → y ≤ z → |y - z| ≤ 3 * 2 + 3 := fun h1 h3 => abs_le.2 ⟨by linarith, by linarith⟩
      by_cases hi : i = l
      · rw [hi]; exact ⟨key S.xl.1 S.xl.2, key S.yl.1 S.yl.2⟩
      · exact ⟨key (by linarith [(S.fx i hi).1]) (by linarith [(S.fx i hi).2]), key (by linarith [(S.fy i hi).1]) (by linarith [(S.fy i hi).2])⟩
    have hz := hno z (by linarith [hρ.2]) (by linarith [hρ.1])
    exact ⟨fun h => hz ⟨p, by omega, p2, .inr (rests_of_units (c := c) G.odd hα h), hN⟩,
      fun h => hz ⟨p, by omega, p2, .inl (.inr (.inl (S.settled D (G.fix (by omega)) h))), hN⟩⟩
  have start : W (24 * Nn w.1.n (δ / α)) t := by
    refine ⟨v, le_rfl, .inl ⟨4, by norm_num, le_rfl, by norm_num; linarith, M, P, ?_⟩⟩
    have := po_lt M.bs hρ'
    omega
  -- one event
  have one : ∀ p N, t ≤ p → p < T → W N p →
      W N (p + 1) ∧ ∀ i, i ≠ l → tgt r α c (p + 1) i ≠ tgt r α c p i → ∃ N', N' < N ∧ W N' (p + 1) := fun p N p1 p2 hW => by
    have hWt := (goes N p p1 p2.le hW).2
    have C := G'.fix p1
    have C' := G'.fix (t := p + 1) (by omega)
    rcases event G.pos G.adm G.n5 G.two (G'.stay p p1) with ⟨g1, g3⟩ | ⟨i, g1, g3, g4, hT⟩
    · refine ⟨?_, fun i _ h => absurd (by rw [g1]) h⟩
      show Wt _ _ _ _ _ _ _ _ _ _ (plc r α c (p + 1)) (tgt r α c (p + 1))
      rw [g1] at C' ⊢
      exact Wt.move hW D C hρ' g3 C'
    · have e : ∀ N', W N' (p + 1) = Wt w.1.n (δ / α) w.1.col (fun j => (plc r α c s j).1) l a b v A N' (plc r α c p) (tgt r α c (p + 1)) := fun N' => by
        show Wt _ _ _ _ _ _ _ _ _ _ (plc r α c (p + 1)) _ = _
        rw [g3]
      by_cases hi : i = l
      · subst hi
        exact ⟨by rw [e]; exact Wt.lead hW D C hρ' hWt g4 g1 hT, fun j hj h => absurd (g4 j hj) h⟩
      by_cases hz : tgt r α c (p + 1) i = plc r α c p i
      · have h : tgt r α c (p + 1) = tgt r α c p := funext fun j => by
          by_cases hj : j = i
          · rw [hj, hz, g1]
          · exact g4 j hj
        exact ⟨by rw [e, h]; exact hW, fun j _ h' => absurd (by rw [h]) h'⟩
      · obtain ⟨N', n1, n2⟩ := Wt.foll hW D C hρ' hWt hi g1 g4 hT hz
        have n3 : W N' (p + 1) := by rw [e]; exact n2
        exact ⟨Wt.mono n3 n1.le, fun _ _ _ => ⟨N', n1, n3⟩⟩
  have all : ∀ p, t ≤ p → p ≤ T → W (24 * Nn w.1.n (δ / α)) p := fun p p1 => by
    induction p, p1 using Nat.le_induction with
    | base => exact fun _ => start
    | succ p p1 ih => exact fun p2 => (one p _ p1 p2 (ih (by omega))).1
  exact count G' (fun p p1 p2 => (goes _ p p1 p2 (all p p1 p2)).1) W (fun p N p1 p2 hW => (one p N p1 p2 hW).1)
    (fun p N p1 p2 hW => (one p N p1 p2 hW).2) _ t le_rfl start (epochs_earlier t2 e2)

/-! ## From a state `Held` -/

/-- **Five robots, two followers of the leader's colour equally far out**: the case that `SevenOddShort.pair` leaves.  From a state `Held` with exactly one pending follower,
two colours, a leader without the colour of `a`, the target of `a` anywhere below its right row and not below the lowest row: within `time 5 (δ / α)` epochs the start is
over or all robots rest, near a height at most `2` below the old row. -/
theorem five {f g : Fin w.1.n} (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (h5 : w.1.n = 5) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hκ : (palette w.1.col).card = 2) (hla : w.1.col l ≠ w.1.col a)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (H : Held r α c ρ s t₁ l) (hst : s ≤ t₁) (hSr : Srv w.1.col (plc r α c t₁) l v)
    (hal : a ≠ l) (hrest : ∀ j, j ≠ a → tgt r α c t₁ j = plc r α c t₁ j)
    (hw : row v (palette w.1.col).card ≤ (tgt r α c t₁ a).2 ∧ (tgt r α c t₁ a).2 < rowOf w.1.col v a)
    (hf : f ≠ l) (hg : g ≠ l) (hfg : f ≠ g) (cf : w.1.col f = w.1.col l) (cg : w.1.col g = w.1.col l)
    (hd : |(plc r α c t₁ f).1| = |(plc r α c t₁ g).1|) (hE : r.EpochsBetween (time w.1.n (δ / α)) t₁ T) :
    ∃ ρ', ρ - 2 ≤ ρ' ∧ ρ' ≤ ρ ∧ Soon r α c (ρ' * α) s T := by
  have hn : 5 ≤ w.1.n := h5.ge
  rcases held_level hδ hr ho hn h2 hFr H hst hSr hal hrest hw.2 (epochs_le hE) with h | ⟨hl, ⟨h1, h3⟩, hle⟩
  · exact ⟨ρ, by linarith, le_rfl, h⟩
  have k1 : 1 ≤ rr w.1.col a := rk_pos (mem_palette w.1.col a)
  have hlt : rr w.1.col a < 2 := by
    have h1 := hw.1
    have h3 := hw.2
    rw [row_eq] at h3
    unfold row at h1
    rw [hκ] at h1
    push_cast at h1
    have : ((rr w.1.col a : ℕ) : ℝ) < 2 := by linarith
    exact_mod_cast this
  have ra : rr w.1.col a = 1 := by omega
  have rl : rr w.1.col l = 2 := by
    have h1 : 1 ≤ rr w.1.col l := rk_pos (mem_palette w.1.col l)
    have h3 : rr w.1.col l ≤ 2 := by rw [← hκ]; exact rk_le _ _
    have : rr w.1.col l ≠ 1 := fun h => hla (SevenSpanMid.rr_col (h.trans ra.symm))
    omega
  have rf : rr w.1.col f = 2 := by rw [← rl]; unfold rr; rw [cf]
  have rg : rr w.1.col g = 2 := by rw [← rl]; unfold rr; rw [cg]
  have hFr' := p2_frame δ hδ w r hr hn h2 α c s hFr t₁ hst
  obtain ⟨-, e, he⟩ := id hFr'
  have C : Fix w.1.col (plc r α c t₁) (tgt r α c t₁) e l := ⟨ho, hn, h2, w.2.2.2, fun j => (he j).1, fun j => (he j).2, hl⟩
  obtain ⟨b, D⟩ := duo_of C h5 hκ hal ra rl hf hg hfg rf rg hd
  obtain ⟨ρ', g1, g2, q, u1, u2, h⟩ := pending (ρ := max v (ρ - 1 / 4)) hδ hr ho hn h2 hFr' hl hSr
    ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩ hrest ⟨hw.1, hle, hw.2⟩ D hE
  exact ⟨ρ', by linarith [le_max_right v (ρ - 1 / 4)], g2.trans (max_le h1 (by linarith)), q, by omega, u2, h⟩

/-- **`SevenOddShort.time` is smaller.** -/
theorem time_mono (n : ℕ) {ρ : ℝ} (hρ : 0 < ρ) : SevenOddShort.time n ρ ≤ time n ρ := by
  have h : SevenOddShort.cap ρ ≤ top ρ := Nat.add_le_add_right (Nat.floor_le_floor (div_le_div_of_nonneg_right (by norm_num) hρ.le)) 4
  have := Nat.mul_le_mul_left n h
  unfold SevenOddShort.time time Nn
  omega

/-- **`SevenOddShort.pair` without an alternative.**  Any odd `n ≥ 5`, two colours, a leader without the colour of `a`, exactly one pending follower `a`, its target
anywhere below its right row and not below the lowest row: the start is over or all robots rest, near a height at most `2` below the old row. -/
theorem pair (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hκ : (palette w.1.col).card = 2) (hla : w.1.col l ≠ w.1.col a)
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (H : Held r α c ρ s t₁ l) (hst : s ≤ t₁) (hSr : Srv w.1.col (plc r α c t₁) l v)
    (hal : a ≠ l) (hrest : ∀ j, j ≠ a → tgt r α c t₁ j = plc r α c t₁ j)
    (hw : row v (palette w.1.col).card ≤ (tgt r α c t₁ a).2 ∧ (tgt r α c t₁ a).2 < rowOf w.1.col v a)
    (hE : r.EpochsBetween (time w.1.n (δ / α)) t₁ T) : ∃ ρ', ρ - 2 ≤ ρ' ∧ ρ' ≤ ρ ∧ Soon r α c (ρ' * α) s T := by
  rcases SevenOddShort.pair hδ hr ho hn h2 hκ hla hFr H hst hSr hal hrest hw (epochs_fewer hE (time_mono _ (div_pos hδ hFr.1))) with
    ⟨ρ', h1, h3, h⟩ | ⟨h5, f, g, hf, hg, hfg, cf, cg, hd⟩
  · exact ⟨ρ', by linarith, h3, h⟩
  · exact five hδ hr ho h5 h2 hκ hla hFr H hst hSr hal hrest hw hf hg hfg cf cg hd hE

/-- **The bound fits the budget of `SevenOddExact.LooseAny`**, for `n = 5` and for any `n`: `252` times `epochs`, if the spacing is as after an entry (`Entry.size`). -/
theorem time_le {α : ℝ} (hδ : 0 < δ) (hα : 0 < α) (hn : 5 ≤ w.1.n) (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1) :
    time w.1.n (δ / α) ≤ 252 * epochs δ w.1 := by
  have hnr : (5 : ℝ) ≤ w.1.n := by exact_mod_cast hn
  have hh : half w.1.n = ((w.1.n : ℝ) - 1) / 2 := rfl
  have h1 := Nat.le_ceil (height w.1 / δ)
  have h3 := Nat.le_ceil (width w.1 / δ)
  set A := ⌈height w.1 / δ⌉₊ with hA
  set B := ⌈width w.1 / δ⌉₊ with hB
  have ha : 4 * α ≤ width w.1 + 2 * height w.1 := by rw [hh] at hsp; nlinarith
  have h4 : α / δ ≤ (B + 2 * A) / 4 := by
    have : 4 * (α / δ) ≤ width w.1 / δ + 2 * (height w.1 / δ) := by
      have := div_le_div_of_nonneg_right ha hδ.le
      calc 4 * (α / δ) = 4 * α / δ := by ring
        _ ≤ _ := this
        _ = _ := by ring
    linarith
  have hpos : 0 < α / δ := div_pos hα hδ
  have hS : 1 ≤ A + B := by
    by_contra h0
    have hA0 : A = 0 := by omega
    have hB0 : B = 0 := by omega
    rw [hA0, hB0] at h4
    norm_num at h4; linarith
  have hf : ⌊3 / 2 / (δ / α)⌋₊ ≤ A + B := by
    have e : 3 / 2 / (δ / α) = 3 / 2 * (α / δ) := by field_simp
    have h5 : 3 / 2 / (δ / α) ≤ ((A + B : ℕ) : ℝ) := by
      rw [e]; push_cast
      have := (Nat.cast_nonneg A : (0 : ℝ) ≤ A)
      have := (Nat.cast_nonneg B : (0 : ℝ) ≤ B)
      linarith
    exact (Nat.floor_le_floor h5).trans (Nat.floor_natCast _).le
  have he : epochs δ w.1 = w.1.n * (A + B) := rfl
  rw [he]
  unfold time Nn top
  have h6 : w.1.n * (⌊3 / 2 / (δ / α)⌋₊ + 4) ≤ w.1.n * (5 * (A + B)) := Nat.mul_le_mul_left _ (by omega)
  have h7 : 5 * 1 ≤ w.1.n * (A + B) := Nat.mul_le_mul hn hS
  have h8 : w.1.n * (5 * (A + B)) = 5 * (w.1.n * (A + B)) := by ring
  omega

end runs

end SevenOddEqual

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

module

public import MobilityMatters.Survey.Separation.Async.SevenCalledEnds

@[expose] public section

/-!
# Seventh revision for `separation/async`: `LevelEnds`, a level row with old targets of followers, odd `n`

Hub task 7191.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**`SevenCalledEnds.LevelEnds` is neither proved nor refuted here.**  It is reduced to one narrower statement, `PartedEnds`,
which keeps the history since the *Look* of the leader on the level row.  Everything is for odd `n`.

| source | Lean | status |
|---|---|---|
| ours, on pp. 187-188: a level row with the leader on its base is a service in order | `SevenLevelEnds.level_order` | PROVED |
| ours: in a service in order all heights are close to the row | `SevenLevelEnds.order_close` | PROVED |
| ours: a service in which old targets of followers on the row `h` are still pending (`Kept`): an event keeps it, or an old move takes one follower off `h` | `SevenLevelEnds.kept_step` | PROVED |
| ours: a *Look* of the leader in it sends the leader off the middle column, or a follower is on its row; later events keep this | `SevenLevelEnds.look_sent`, `SevenLevelEnds.sent_step` | PROVED |
| ours: from a level row on which the leader looks, in one epoch: the start is over near the row, or `Parted` | `SevenLevelEnds.kept_ends` | PROVED |
| ours: from `Halted`, `97` times `epochs` epochs: the start is over near the row, or the leader has a good *Look* on a level row with old targets | `SevenLevelEnds.halted_called` | PROVED |
| ours: from `Parted` the start is over in time | `SevenLevelEnds.PartedEnds` | STATED ONLY, **OPEN** |
| ours, task 7182 | `LevelEnds` by `SevenLevelEnds.levelEnds_of` | PROVED (CONDITIONAL: `PartedEnds`) |
| ours, task 7172 | `CalledEnds` by `SevenLevelEnds.calledEnds_of_parted` | PROVED (CONDITIONAL: `PartedEnds`, `SevenCalledEnds.SideEnds`) |
| ours, S5 for all odd `n` | `RowOverFor Odd` by `SevenLevelEnds.rowOver_odd_of_parted` | PROVED (CONDITIONAL: `PartedEnds`, `SevenCalledEnds.SideEnds`) |

## Why

A leader that rests on the middle column and never has a good *Look* on a level row stays in the break of
`SevenCalledEnds.Column`, also if the row is level for a while; after two epochs no old target is left that can make a level
row unsound.  So there is a good *Look* on a level row, or the start is over.  From this *Look* on, the service runs as in a
clean state: put the places for the old targets, and places and targets are in order (`Six.Service.InOrder`).  Views show places
only, so every *Look* follows the accepted lemmas of the service.  If no old move takes a follower off the row, all old targets
are gone after one epoch and the state is clean.

## What is left (a flat list)

1. `PartedEnds`: an old move takes a follower off the row `h` while the leader is sent out, or some followers are served.
2. `SevenCalledEnds.SideEnds` (task 7192), untouched here.
3. Even `n`, untouched here.

## The bound `1/10` on the old targets matters (found by hand, rule calls checked by program, no Lean statement)

**A fair drift.**  `n = 5`, two colours, `τ = π/10`; the followers `±1` have rank `1`, `±2` rank `2`.  State: the leader rests on
`(0, Ξ)`, the followers `±1` are at `Ξ - 3/2`, the followers `±2` at `Ξ`, and those of one side have lower targets.  One half
round: (1) the leader goes to the signal point of the follower `2`, which gets a target below; (2) all but the follower `1`
sink on by `(sin 4τ - sin 2τ)/3`; the leader finds nothing sound and goes sideways; (3) on its way it is on the signal point of
the follower `1` for the **wrong** rank `2`, for the new height; the follower `1` obeys; (4) all sink on by
`cos 2τ (tan 2τ - tan τ)/3` and pass their right heights at one moment; the leader looks, finds all sound, and goes home.
This is the first state again, reflected and `0.229` lower.  All robots look and move in each round, so the start is never over
and the heights have no bound.

So a service with *any* old targets of followers does not end.  From a level row this drift is entered if the old targets may be
`0.31` below the row.  `Halted` allows `1/10`, and by hand each wrong signal needs at least `0.07` for `n = 5`, too much for
the two that the drift needs; for `n ≥ 7` the followers at distance `2` cannot get a target below their rows first.  This is why
we expect `LevelEnds` to be true, and it is **not** a proof.  A proof of `PartedEnds` has to use the number `1/10`.

## Search: no evidence for the statement

Own Python program with the literal grid rules, **doubles, tolerance `10⁻⁹`, not exact arithmetic**, about 12 CPU-minutes.  A
random adversary that aims at coincidences found no long run from `Halted` (`n = 5` and `7`, two and three colours, `1.6·10⁵`
runs, at most `4` epochs).  **Control failed**: with old targets down to `0.4` the same adversary does not find the drift, which
exists there; so its silence says nothing.  The rule calls themselves agree with the two *Looks* of `SevenPhi.bad_run`, and the
planted drift was checked call by call for `20` rounds.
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

namespace SevenLevelEnds

open Five (OrdAt)
open Settle (Cells lead_iff same_lead inner_iff same_inner inner_at inner_or lead_one lead_ex inner_ex)
open SevenOver (Toward completes_aims coming_clean offs_self part_fst part_snd unit_event Looking)
open SevenRow (Close)
open SevenRowRest (Far CalledEnds)
open SevenCalledEnds
open Six.Service (InOrder NotLow OffRow Obeys UnitDest inOrder_move inOrder_look inOrder_shift team_shift serve_dest_lead sqDist
  LookAt run_event)

/-! ## States in order, in folded units -/

section units

variable {n m : ℕ} {x y : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {ρ h : ℝ} {l f : Fin n} {col : Fin n → Fin m}

theorem own_mid (u : ℝ) : Own 0 u := by show 0 ≤ u * 0; rw [mul_zero]

theorem foll_of (hf : Inner n (x f).1) : Foll n (x f).1 := fun b hb hN => hf b hb (wide_of_near hN)

theorem row_low (col : Fin n → Fin m) (h : ℝ) (f : Fin n) :
    h - (palette col).card - 1 / 2 ≤ rowOf col h f ∧ rowOf col h f ≤ h - 1 / 2 := by
  have h1 : ((rk (palette col) (col f) : ℕ) : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
  have h0 : (0 : ℝ) ≤ (rk (palette col) (col f) : ℕ) := Nat.cast_nonneg _
  have e1 : rowOf col h f = h - ((rk (palette col) (col f) : ℕ) + 1 / 2) := rfl
  rw [e1]
  constructor <;> linarith

/-- A signal point is not on the middle column. -/
theorem signal_ne (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hf : Inner n (x f).1) (h : ℝ) : (signalFor col x 0 h f).1 ≠ 0 :=
  (SevenRow.sig_circle ho ⟨e f, (e f).isLt, inner_at hn hc hf⟩ (foll_of hf) (rk_pos (mem_palette col f)) (rk_le _ _) h).2.2

/-- **A level row with the leader on its base is a service in order.** -/
theorem level_order (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x 0 l) (h0 : (x l).1 = 0)
    (h2 : ∃ f f', f ≠ l ∧ f' ≠ l ∧ col f ≠ col f') (hx : ∀ j, (x j).2 = h) : InOrder col x x h := by
  have foll : ∀ {f}, f ≠ l → Foll n (x f).1 := fun hf => foll_of ((inner_ne ho hn hc hl).2 hf)
  have xl : x l = (0, h) := Prod.ext h0 (hx l)
  have one : ∀ {b l'}, Leads x b l' → b = 0 ∧ l' = l := fun {b l'} hl' => by
    obtain rfl := (base_odd ho).1 hl'.1
    exact ⟨rfl, lead_one hn hc hl' hl⟩
  have inn : ∀ {g}, Foll n (x g).1 → Inner n (x g).1 := fun {g} hg => (inner_ne ho hn hc hl).2 fun hgl => by
    refine hg 0 hl.1 ?_
    unfold Near; rw [hgl, h0, sub_zero, abs_zero]; norm_num
  obtain ⟨f, f', hf, hf', hcc⟩ := h2
  have ord : OrdAt col x 0 h (0, h) := by
    intro g hg _ s s0 _ hz
    exfalso
    have h1 : (0 : ℝ) = 0 + s * ((signalFor col x 0 h g).1 - 0) := congrArg Prod.fst hz
    rw [zero_add, sub_zero] at h1
    exact mul_ne_zero s0.ne' (signal_ne ho hn hc (inn hg) h) h1.symm
  refine ⟨.inl ⟨⟨⟨f, f', foll hf, foll hf', hcc⟩, fun g _ => ⟨rfl, .inl ⟨rfl, .inl (hx g)⟩⟩, fun b l' hl' => ?_⟩, fun b l' hl' => ?_⟩,
    fun b l' hl' _ _ => ?_⟩
  · obtain ⟨rfl, rfl⟩ := one hl'
    have e1 : x l' = onWay 0 h (signalFor col x 0 h f) 0 := by rw [xl]; unfold onWay; simp
    exact ⟨f, foll hf, own_mid _, 0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, e1, e1, fun a => absurd a (lt_irrefl _),
      fun a => absurd a (lt_irrefl _)⟩
  · obtain ⟨rfl, rfl⟩ := one hl'
    rw [xl]; exact ⟨ord, ord⟩
  · rw [hx l']
    show h - (((palette col).card : ℕ) + 1 / 2 : ℝ) ≤ h
    have : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
    linarith

/-- With a follower on `h` an orderly state is a service. -/
theorem serve_of_high (hC : InOrder col x y h) (hf : Foll n (x f).1) (hx : (x f).2 = h) : Serve col x y h := by
  rcases hC.1 with a | a
  · exact a.1
  · exfalso
    have h1 := (abs_le.1 (a.foll f hf).2.1).2
    have h1 : (x f).2 - rowOf col h f ≤ 1 / 4 := h1
    linarith [(row_low col h f).2]

/-- In an orderly state under `h`, at most `1/10` below `ρ`, all heights are close to `ρ`. -/
theorem order_close (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hC : InOrder col x y h) (h1 : ρ - 1 / 10 ≤ h) (h2 : h ≤ ρ) :
    Close (palette col).card x y ρ := by
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  suffices key : ∀ i, (h - (palette col).card - 3 / 4 ≤ (x i).2 ∧ (x i).2 ≤ h + 1 / 3) ∧
      h - (palette col).card - 3 / 4 ≤ (y i).2 ∧ (y i).2 ≤ h + 1 / 3 by
    intro i
    obtain ⟨⟨a, b⟩, a', b'⟩ := key i
    constructor <;> rw [abs_le] <;> constructor <;> linarith
  have ray : ∀ (f : Fin n) (s : ℝ), 0 ≤ s → s ≤ 1 → h - 1 / 3 ≤ (onWay 0 h (signalFor col x 0 h f) s).2 ∧
      (onWay 0 h (signalFor col x 0 h f) s).2 ≤ h + 1 / 3 := by
    intro f s s0 s1
    have d : ((signalFor col x 0 h f).1 - 0) ^ 2 + ((signalFor col x 0 h f).2 - h) ^ 2 ≤ 1 / 9 :=
      SevenRow.sig_disc (n := n) (palette col).card 0 h (x f).1 (rk (palette col) (col f))
    have d : ((signalFor col x 0 h f).2 - h) ^ 2 ≤ (1 / 3) ^ 2 := by nlinarith [sq_nonneg ((signalFor col x 0 h f).1 - 0)]
    obtain ⟨d1, d2⟩ := abs_le_of_sq_le_sq' d (by norm_num)
    show h - 1 / 3 ≤ h + s * ((signalFor col x 0 h f).2 - h) ∧ h + s * ((signalFor col x 0 h f).2 - h) ≤ h + 1 / 3
    constructor <;> nlinarith
  intro i
  obtain ⟨r1, r2⟩ := row_low col h i
  rcases inner_or hn hc i with hi | ⟨b, hl⟩
  · have hf := foll_of hi
    rcases hC.1 with ⟨hS, -⟩ | hF
    · rcases (hS.foll i hf).2 with ⟨a, b | b⟩ | ⟨a, a1, a2, -⟩
      · rw [a, b]; constructor <;> constructor <;> linarith
      · rw [a, b]; constructor <;> constructor <;> linarith
      · constructor <;> constructor <;> linarith
    · obtain ⟨-, a, b⟩ := hF.foll i hf
      obtain ⟨a1, a2⟩ := abs_le.1 a
      obtain ⟨b1, b2⟩ := abs_le.1 b
      have a1 : -(1 / 4) ≤ (x i).2 - rowOf col h i := a1
      have a2 : (x i).2 - rowOf col h i ≤ 1 / 4 := a2
      have b1 : -(1 / 4) ≤ (y i).2 - rowOf col h i := b1
      have b2 : (y i).2 - rowOf col h i ≤ 1 / 4 := b2
      constructor <;> constructor <;> linarith
  · obtain rfl := (base_odd ho).1 hl.1
    rcases hC.1 with ⟨hS, -⟩ | hF
    · obtain ⟨f, -, -, s, s', s0, s1, s0', s1', a, b, -⟩ := hS.lead 0 i hl
      obtain ⟨c1, c2⟩ := ray f s s0 s1
      obtain ⟨d1, d2⟩ := ray f s' s0' s1'
      rw [a, b]; constructor <;> constructor <;> linarith
    · rcases hF.lead 0 i hl with ⟨-, a, b⟩ | ⟨a, b⟩ | ⟨-, -, a, b, d, -⟩ | ⟨-, ⟨f, -, -, s, s', s0', s1, s2, a, b⟩ | ⟨a, a1, -, b, d⟩⟩
      · rw [b, a]
        show (h - (palette col).card - 3 / 4 ≤ rowOf col h i ∧ rowOf col h i ≤ h + 1 / 3) ∧ _
        constructor <;> constructor <;> linarith
      · rw [b, a]
        show (h - (palette col).card - 3 / 4 ≤ h ∧ h ≤ h + 1 / 3) ∧ _
        constructor <;> constructor <;> linarith
      · constructor <;> constructor <;> linarith
      · obtain ⟨c1, c2⟩ := ray f s (s0'.trans s1) s2
        obtain ⟨d1, d2⟩ := ray f s' s0' (s1.trans s2)
        rw [a, b]; constructor <;> constructor <;> linarith
      · have : h - (((palette col).card : ℕ) + 1 / 2 : ℝ) ≤ (x i).2 := hC.2 0 i hl a a1
        constructor <;> constructor <;> linarith

end units

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- **The follower `i` has an old target** at time `t`: it is on `h`, it has not been at its target since time `s`, and the
target is at most `1/10` below `ρ` and not above it. -/
def Old (r : SepERun (axesAt δ) program w.1 w.junk) (α c ρ h : ℝ) (s t : ℕ) (i : Fin w.1.n) : Prop :=
  Inner w.1.n (placesAt r α c t i).1 ∧ (placesAt r α c t i).2 = h ∧
    (ρ - 1 / 10 ≤ (aimsAt r α c t i).2 ∧ (aimsAt r α c t i).2 ≤ ρ) ∧
    ∀ v, s ≤ v → v ≤ t → aimsAt r α c v i ≠ placesAt r α c v i

/-- **A service under `h` in which some pending targets are wrong**: the places and the targets are in order, if the old
targets of followers that are still on `h` are replaced by the places. -/
def Kept (r : SepERun (axesAt δ) program w.1 w.junk) (α c ρ h : ℝ) (s t : ℕ) : Prop :=
  (∀ b l, Leads (placesAt r α c t) b l → Near (placesAt r α c t l).1 b) ∧
    ∃ y' : Fin w.1.n → ℝ × ℝ, InOrder w.1.col (placesAt r α c t) y' h ∧
      ∀ i, aimsAt r α c t i = y' i ∨ Old r α c ρ h s t i ∧ y' i = placesAt r α c t i

/-- **The leader has been sent out**: its target is off the middle column, or a follower is on its row under `h`. -/
def Sent (r : SepERun (axesAt δ) program w.1 w.junk) (α c h : ℝ) (t : ℕ) (l : Fin w.1.n) : Prop :=
  (aimsAt r α c t l).1 ≠ 0 ∨ ∃ f, Inner w.1.n (placesAt r α c t f).1 ∧ (placesAt r α c t f).2 = rowOf w.1.col h f

/-- **An old move breaks the service** at time `e`, less than one epoch after `s`: up to `e` the state is a service in order
except for old targets, the leader has been sent out, and then one follower leaves the height `h` by its old move. -/
def Parted (r : SepERun (axesAt δ) program w.1 w.junk) (α c ρ h : ℝ) (s e : ℕ) : Prop :=
  s < e ∧ (∀ u, r.Epoch s u → e < u) ∧ (∀ t, s ≤ t → t ≤ e → Kept r α c ρ h s t) ∧
    (∀ l, Leads (placesAt r α c e) 0 l → Sent r α c h e l) ∧
    ∃ j, Old r α c ρ h s e j ∧ (placesAt r α c (e + 1) j).2 ≠ h ∧ aimsAt r α c (e + 1) = aimsAt r α c e ∧
      ∀ i, i ≠ j → placesAt r α c (e + 1) i = placesAt r α c e i

theorem kept_team (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {ρ h : ℝ} {s t : ℕ} {e : Fin w.1.n ≃ Fin w.1.n}
    (hc : Cells (placesAt r α c t) e) (hK : Kept r α c ρ h s t) : Team (placesAt r α c t) w.1.col e :=
  team_of hn h2 w.2.2.2 hc hK.1

/-- **One event keeps a service with old targets**, or an old move takes a follower off the height `h`. -/
theorem kept_step (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {ρ h : ℝ} {s t : ℕ} (hst : s ≤ t) (hFr : Framed α c (r.posAt t) (aimAt r t)) (hK : Kept r α c ρ h s t) :
    Kept r α c ρ h s (t + 1) ∨ ∃ j, Old r α c ρ h s t j ∧ (placesAt r α c (t + 1) j).2 ≠ h ∧
      aimsAt r α c (t + 1) = aimsAt r α c t ∧ ∀ i, i ≠ j → placesAt r α c (t + 1) i = placesAt r α c t i := by
  obtain ⟨-, e, he⟩ := id hFr
  have hc : Cells (placesAt r α c t) e := fun j => (he j).1
  have hcy : Cells (aimsAt r α c t) e := fun j => (he j).2
  have hT := kept_team hn h2 hc hK
  obtain ⟨hN, y', hC, hy⟩ := hK
  have keep : ∀ {i}, placesAt r α c (t + 1) i = placesAt r α c t i → aimsAt r α c (t + 1) i = aimsAt r α c t i →
      Old r α c ρ h s t i → Old r α c ρ h s (t + 1) i := by
    rintro i e1 e2 ⟨a, b, d, f⟩
    refine ⟨by rw [e1]; exact a, by rw [e1]; exact b, by rw [e2]; exact d, fun v sv vt => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le vt) with a | rfl
    · exact f v sv (by omega)
    · rw [e1, e2]; exact f t hst le_rfl
  have same : placesAt r α c (t + 1) = placesAt r α c t → aimsAt r α c (t + 1) = aimsAt r α c t → Kept r α c ρ h s (t + 1) := by
    intro h1 h3
    refine ⟨by rw [h1]; exact hN, y', by rw [h1]; exact hC, fun i => ?_⟩
    rcases hy i with a | ⟨a, b⟩
    · left; rw [h3]; exact a
    · exact .inr ⟨keep (by rw [h1]) (by rw [h3]) a, by rw [h1]; exact b⟩
  rcases (unit_event hδ hr hn h2 hFr).2.1 with ⟨h1, h3⟩ | ⟨i, β, b0, b1, hi, hne, h3⟩ | ⟨i, h1, hr0, hne, Q, σ, z, hQ, hs, hTo⟩
  · exact .inl (same h1 h3)
  · by_cases hio : aimsAt r α c t i = y' i
    · left
      obtain ⟨hT2, hC2⟩ := inOrder_move hT hC b0 b1 (by rw [← hio]; exact hi) hne
      refine ⟨fun b l hl => hT2.lead_near hl, y', hC2, fun j => ?_⟩
      by_cases hj : j = i
      · subst hj; left; rw [h3]; exact hio
      · rcases hy j with a | ⟨a, b⟩
        · left; rw [h3]; exact a
        · exact .inr ⟨keep (hne j hj) (by rw [h3]) a, by rw [hne j hj]; exact b⟩
    · obtain ⟨hO, -⟩ := (hy i).resolve_left hio
      by_cases hh : (placesAt r α c (t + 1) i).2 = h
      · refine .inl (same (funext fun j => ?_) h3)
        by_cases hj : j = i
        · subst hj
          refine Prod.ext ?_ (hh.trans hO.2.1.symm)
          rw [hi, part_fst, inner_at hn hcy (same_inner hn hc hcy hO.1), inner_at hn hc hO.1]; ring
        · exact hne j hj
      · exact .inr ⟨i, hO, hh, h3, hne⟩
  · left
    have hold : aimsAt r α c t i = y' i := (hy i).resolve_right fun ⟨a, _⟩ => a.2.2.2 t hst le_rfl hr0
    obtain ⟨β, b0, b1, hz, -⟩ := hTo
    have hTl := team_shift hT (placesAt r α c t i).2
    have hv0 : (lower (placesAt r α c t i).2 (placesAt r α c t) i).2 = 0 := sub_self _
    have hs6 := (look_six hTl (inOrder_shift _ hC) hQ hv0).1 hs
    have hl := inOrder_look (y' := lower (placesAt r α c t i).2 (Function.update y' i (aimsAt r α c (t + 1) i))) (σ := σ)
      (t := z) (β := β) hTl (inOrder_shift _ hC) hQ hv0 hs6 (by unfold lower; rw [← hold, hr0]) b0 b1
      (by unfold lower; rw [Function.update_self, hz]; unfold partWay; exact Prod.ext rfl (by simp only; ring))
      (fun j hj => by unfold lower; rw [Function.update_of_ne hj])
    have hnow := inOrder_shift (-(placesAt r α c t i).2) hl
    rw [lower_lower, lower_lower, sub_neg_eq_add, sub_add_cancel] at hnow
    refine ⟨by rw [h1]; exact hN, _, by rw [h1]; exact hnow, fun j => ?_⟩
    by_cases hj : j = i
    · subst hj; left; rw [Function.update_self]
    · rw [Function.update_of_ne hj, hne j hj]
      rcases hy j with a | ⟨a, b⟩
      · exact .inl a
      · exact .inr ⟨keep (by rw [h1]) (hne j hj) a, by rw [h1]; exact b⟩

/-- **A *Look* of the leader in a service with a follower on `h` sends it out**, or a follower is on its row. -/
theorem look_sent (hδ : 0 < δ) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    {ρ h : ℝ} {s t : ℕ} (hFr : Framed α c (r.posAt t) (aimAt r t)) (hK : Kept r α c ρ h s t)
    {j l : Fin w.1.n} (hj : Old r α c ρ h s t j) (hl : Leads (placesAt r α c t) 0 l) (hE : Eye r α c t l) :
    Sent r α c h (t + 1) l := by
  have hq : 0 < δ / α := div_pos hδ hFr.1
  obtain ⟨-, e, he⟩ := id hFr
  have hc : Cells (placesAt r α c t) e := fun j => (he j).1
  have hT := kept_team hn h2 hc hK
  obtain ⟨-, y', hC, -⟩ := hK
  have hS := serve_of_high hC (foll_of hj.1) hj.2.1
  have todo : OffRow w.1.col (placesAt r α c t) h j := ⟨foll_of hj.1, by
    rw [hj.2.1]; linarith [(row_low w.1.col h j).2]⟩
  have inn : ∀ {g}, Foll w.1.n (placesAt r α c t g).1 → Inner w.1.n (placesAt r α c t g).1 := fun {g} hg => by
    rcases inner_or hn hc g with a | ⟨b, a⟩
    · exact a
    · exact absurd (hT.lead_near a) (hg b a.1)
  obtain ⟨h1, -, -, Q, σ, z, hσ, hQ, hs, β, b0, b1, hz, hd⟩ := hE
  have hTl := team_shift hT (placesAt r α c t l).2
  have hv0 : (lower (placesAt r α c t l).2 (placesAt r α c t) l).2 = 0 := sub_self _
  have hs6 := (look_six hTl (inOrder_shift _ hC) hQ hv0).1 hs
  have hs3 := (Six.Service.look_same hTl (inOrder_shift _ hC) hQ hv0).1 hs6
  have hu : UnitDest w.1.col (placesAt r α c t) l (z.1, z.2 + (placesAt r α c t l).2) := ⟨Q, σ, z, hσ, hQ, hs3, rfl⟩
  rcases serve_dest_lead hT hS ⟨j, todo⟩ hl hu with ⟨e1, ⟨g, hg, -, -, -, hx⟩ | hno⟩ | ⟨f, hf, -, a, a0, a1, hx, ⟨e1, -⟩ | ⟨-, -, hrow⟩⟩
  · left
    rw [hz, e1, part_fst, sub_self, mul_zero, add_zero, hx]
    exact signal_ne ho hn hc (inn hg) h
  · exact absurd (own_mid _) (hno j todo)
  · left
    have hS0 := signal_ne (col := w.1.col) ho hn hc (inn hf) h
    have x1 : (placesAt r α c t l).1 = a * (signalFor w.1.col (placesAt r α c t) 0 h f).1 := by
      have : (placesAt r α c t l).1 = 0 + a * ((signalFor w.1.col (placesAt r α c t) 0 h f).1 - 0) := congrArg Prod.fst hx
      rw [this]; ring
    intro h0
    have h0' := h0
    rw [hz, e1, part_fst, x1] at h0'
    have h3 : (a + β * (1 - a)) * (signalFor w.1.col (placesAt r α c t) 0 h f).1 = 0 := by linear_combination h0'
    have h3 := (mul_eq_zero.1 h3).resolve_right hS0
    have p1 := mul_nonneg b0 (sub_nonneg.2 a1)
    have ha : a = 0 := by linarith
    have hβ : β = 0 := by rw [ha] at h3; linarith
    rcases hd with hd | hd
    · linarith
    · have e2 : aimsAt r α c (t + 1) l = placesAt r α c t l := by rw [hz, hβ]; unfold partWay; simp
      rw [e2] at hd
      unfold sqDist at hd
      nlinarith [mul_pos hq hq]
  · exact .inr ⟨f, by rw [h1]; exact inn hf, by rw [h1]; exact hrow⟩

/-- **An event keeps the leader sent out.** -/
theorem sent_step (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {ρ h : ℝ} {s t : ℕ} (hFr : Framed α c (r.posAt t) (aimAt r t))
    (hK : Kept r α c ρ h s t) {j l : Fin w.1.n} (hj : Old r α c ρ h s t j) (hl : Leads (placesAt r α c t) 0 l)
    (hS : Sent r α c h t l) : Sent r α c h (t + 1) l := by
  have hx := hFr.inj hn
  obtain ⟨-, e, he⟩ := id hFr
  have hc : Cells (placesAt r α c t) e := fun j => (he j).1
  obtain ⟨-, y', hC, hy⟩ := id hK
  have hS' := serve_of_high hC (foll_of hj.1) hj.2.1
  rcases (run_event hr (fun a b e => hx (congrArg (fun q : P => q 0) e))).1 with ⟨hp, hg⟩ | ⟨i, z, hz, hp, hg⟩ | ⟨i, hk⟩
  · unfold Sent placesAt aimsAt; rw [hp, hg]; exact hS
  · rcases hS with hS | ⟨f, hf, hrow⟩
    · left; unfold aimsAt; rw [hg]; exact hS
    · right
      refine ⟨f, ?_⟩
      by_cases hfi : f = i
      · subst hfi
        have ey : aimsAt r α c t f = y' f := (hy f).resolve_right fun ⟨a, _⟩ => by
          have := a.2.1; linarith [(row_low w.1.col h f).2]
        obtain ⟨y1, y3⟩ := hS'.foll f (foll_of hf)
        have y2 : (y' f).2 = (placesAt r α c t f).2 := by
          rcases y3 with ⟨a, -⟩ | ⟨a, b, -⟩
          · rw [a]
          · linarith
        have ex : aimsAt r α c t f = placesAt r α c t f := ey.trans (Prod.ext y1 y2)
        obtain ⟨β, b0, b1, eq⟩ := Two.Pre.seg hz
        have e1 : placesAt r α c (t + 1) f = partWay (placesAt r α c t f) (aimsAt r α c t f) β := by
          unfold placesAt aimsAt shape
          rw [hp, Function.update_self]
          exact shape_mix hn (e f).isLt (he f).1 (he f).2 b0 b1 eq
        have e1 : placesAt r α c (t + 1) f = placesAt r α c t f := by rw [e1, ex]; unfold partWay; simp
        rw [e1]; exact ⟨hf, hrow⟩
      · have e1 : placesAt r α c (t + 1) f = placesAt r α c t f := by
          unfold placesAt shape; rw [hp, Function.update_of_ne hfi]
        rw [e1]; exact ⟨hf, hrow⟩
  · have hE := eye_of hδ hn h2 hFr hk
    by_cases hi : i = l
    · exact look_sent hδ ho hn h2 hFr hK hj hl (hi ▸ hE)
    · rcases hS with hS | ⟨f, hf, hrow⟩
      · left; rw [hE.2.2.1 l (Ne.symm hi)]; exact hS
      · exact .inr ⟨f, by rw [hE.1]; exact ⟨hf, hrow⟩⟩

/-- Without old targets a service in order is a clean state near the row. -/
theorem kept_over (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {ρ h : ℝ} {s t : ℕ}
    (hFr : Framed α c (r.posAt t) (aimAt r t)) (hK : Kept r α c ρ h s t) (hno : ∀ j, ¬ Old r α c ρ h s t j)
    (h1 : ρ - 1 / 10 ≤ h) (h3 : h ≤ ρ) :
    Over r α c t ∧ Close (palette w.1.col).card (placesAt r α c t) (aimsAt r α c t) ρ := by
  obtain ⟨-, e, he⟩ := id hFr
  obtain ⟨hN, y', hC, hy⟩ := hK
  have ey : aimsAt r α c t = y' := funext fun i => (hy i).resolve_right fun a => hno i a.1
  rw [← ey] at hC
  exact ⟨.inl ((Six.Service.clean_iff hn h2 w.2.2.2).2 ⟨hFr, hN, h, hC⟩), order_close ho hn (fun j => (he j).1) hC h1 h3⟩

/-- **From a level row with old targets on which the leader looks**, in one epoch: the start is over near the row, or an old
move breaks the service (`Parted`). -/
theorem kept_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {ρ h : ℝ} {s u : ℕ} {l : Fin w.1.n} (hFr : Framed α c (r.posAt s) (aimAt r s))
    (hl : Leads (placesAt r α c s) 0 l) (hK : Kept r α c ρ h s s) (hE : Eye r α c s l) (h1 : ρ - 1 / 10 ≤ h) (h3 : h ≤ ρ)
    (hu : r.Epoch s u) :
    (∃ t, s ≤ t ∧ t ≤ u ∧ Over r α c t ∧ Close (palette w.1.col).card (placesAt r α c t) (aimsAt r α c t) ρ) ∨
      ∃ e, e < u ∧ Parted r α c ρ h s e := by
  by_contra hcon
  push Not at hcon
  obtain ⟨noOver, noPart⟩ := hcon
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr hn h2 α c s hFr
  obtain ⟨e, hc⟩ := SevenRowRest.cells_run hδ hr hn h2 hFr
  have hl₀ : ∀ t ≥ s, Leads (placesAt r α c t) 0 l := fun t ht => same_lead hn (hc s le_rfl) (hc t ht) hl
  -- after an epoch no target is old
  have fresh : ∀ u' t, r.Epoch s u' → u' ≤ t → ∀ j, ¬ Old r α c ρ h s t j := by
    intro u' t hu' ht j hO
    obtain ⟨a, b, sa, ab, bu, hk, -⟩ := hu'.2 j
    exact hO.2.2.2 a sa (by omega) ((unit_event hδ hr hn h2 (fr a sa)).2.2 j hk).2.1
  have old : ∀ t, s ≤ t → t ≤ u → Kept r α c ρ h s t → ∃ j, Old r α c ρ h s t j := by
    intro t ht htu hKt
    by_contra hno
    push Not at hno
    obtain ⟨a, b⟩ := kept_over ho hn h2 (fr t ht) hKt hno h1 h3
    exact noOver t ht htu a b
  have key : ∀ t, s ≤ t → t ≤ u → (∀ t', s ≤ t' → t' ≤ t → Kept r α c ρ h s t') ∧ (s < t → Sent r α c h t l) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨fun t' a b => by obtain rfl := le_antisymm a b; exact hK, fun a => absurd a (lt_irrefl _)⟩
    | succ t ht ih =>
      intro htu
      obtain ⟨hKs, hS⟩ := ih (by omega)
      have hKt := hKs t ht le_rfl
      obtain ⟨j, hj⟩ := old t ht (by omega) hKt
      have hK' : Kept r α c ρ h s (t + 1) := by
        rcases kept_step hδ hr hn h2 ht (fr t ht) hKt with a | ⟨i, a, a1, a2, a3⟩
        · exact a
        · exfalso
          rcases ht.eq_or_lt with rfl | hlt
          · exact a1 (by rw [hE.1]; exact a.2.1)
          · refine noPart t (by omega) ⟨hlt, fun u' hu' => ?_, hKs, fun l' hl' => ?_, i, a, a1, a2, a3⟩
            · by_contra hge
              exact fresh u' t hu' (not_lt.1 hge) j hj
            · rw [lead_one hn (hc t ht) hl' (hl₀ t ht)]; exact hS hlt
      refine ⟨fun t' a b => ?_, fun _ => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le b) with b | rfl
        · exact hKs t' a (by omega)
        · exact hK'
      · rcases ht.eq_or_lt with rfl | hlt
        · exact look_sent hδ ho hn h2 (fr s ht) hKt hj (hl₀ s ht) hE
        · exact sent_step hδ hr ho hn h2 (fr t ht) hKt hj (hl₀ t ht) (hS hlt)
  obtain ⟨j, hj⟩ := old u hu.1 le_rfl ((key u hu.1 le_rfl).1 u hu.1 le_rfl)
  exact fresh u u hu le_rfl j hj

/-! ## Up to the *Look* on the level row -/

/-- A leader that has a good *Look* is at its target, and its view is that of `Eye`. -/
theorem good_eye (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ}
    (hFr : Framed α c (r.posAt t) (aimAt r t)) {l : Fin w.1.n} (hG : SevenRowRest.Good r α c t l) : Eye r α c t l := by
  have hx := hFr.inj hn
  have hev := run_event hr (fun a b e => hx (congrArg (fun q : P => q 0) e))
  rcases hG.1 with hk | hk
  · exact eye_of hδ hn h2 hFr (hev.2 l hk)
  · rcases hev.1 with ⟨-, hg⟩ | ⟨i, z, -, -, hg⟩ | ⟨i, z, hz⟩
    · exact absurd (by rw [hg]) hk
    · exact absurd (by rw [hg]) hk
    · by_cases hi : l = i
      · subst hi; exact eye_of hδ hn h2 hFr ⟨z, hz⟩
      · obtain ⟨-, -, -, -, -, -, hg, -⟩ := hz
        exact absurd (by rw [hg, Function.update_of_ne hi]) hk

/-- **A leader on the middle column with a good view and at rest**: the start is over near the row, or the state is
`Halted`. -/
theorem column_sees (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ} {ρ : ℝ} {l : Fin w.1.n}
    (hFr : Framed α c (r.posAt t) (aimAt r t)) (hl : Leads (placesAt r α c t) 0 l)
    (hC : Column w.1.col (placesAt r α c t) (aimsAt r α c t) ρ l) (hy : aimsAt r α c t l = placesAt r α c t l)
    (hS : Sees r α c t l) : (Over r α c t ∧ Close (palette w.1.col).card (placesAt r α c t) (aimsAt r α c t) ρ) ∨
      Halted r α c ρ t := by
  obtain ⟨-, e, he⟩ := id hFr
  have hc : Cells (placesAt r α c t) e := fun j => (he j).1
  have lev := sees_level ho hn hc hl hC.mid (two_foll h2 w.2.2.2 l) hC.band hS
  have lev' : ∀ f, (placesAt r α c t f).2 = (placesAt r α c t l).2 := fun f => by
    by_cases hf : f = l
    · rw [hf]
    · exact lev f hf
  by_cases hall : ∀ f, (aimsAt r α c t f).2 = (placesAt r α c t f).2
  · refine .inl ⟨.inl (coming_clean hn h2 hFr (H := (placesAt r α c t l).2) ⟨fun f _ => ?_, fun b l' hl' => ?_⟩
      fun b l' hl' => ?_), hC.close⟩
    · exact ⟨lev' f, (hall f).trans (lev' f)⟩
    · obtain rfl := (base_odd ho).1 hl'.1
      obtain rfl := lead_one hn hc hl' hl
      rw [hy, hC.mid, offs_self]
      exact ⟨⟨le_rfl, le_rfl, by norm_num⟩, ⟨by ring, by ring⟩, fun _ => by rw [mul_zero]⟩
    · obtain rfl := (base_odd ho).1 hl'.1
      obtain rfl := lead_one hn hc hl' hl
      exact hC.mid
  · push Not at hall
    exact .inr ⟨l, hl, hC.mid, hy, lev', fun f hf => ⟨(hC.foll f hf).1, (hC.foll f hf).2, hC.down f hf⟩, hall⟩

/-- **One event while the leader is on the middle column and has no good *Look***; the state itself may be a level row. -/
theorem column_next (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ} (hFr : Framed α c (r.posAt t) (aimAt r t)) {ρ : ℝ} {l : Fin w.1.n}
    (hl : Leads (placesAt r α c t) 0 l) (h : Column w.1.col (placesAt r α c t) (aimsAt r α c t) ρ l)
    (hno : ¬ SevenRowRest.Good r α c t l) :
    Next w.1.col (δ / α) l (placesAt r α c t) (aimsAt r α c t) (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) := by
  have hq : 0 < δ / α := div_pos hδ hFr.1
  have hx := hFr.inj hn
  obtain ⟨-, e, he⟩ := id hFr
  have hc : Cells (placesAt r α c t) e := fun j => (he j).1
  have same : placesAt r α c (t + 1) = placesAt r α c t → aimsAt r α c (t + 1) = aimsAt r α c t →
      Next w.1.col (δ / α) l (placesAt r α c t) (aimsAt r α c t) (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) := by
    intro hp hg
    refine .inl ⟨hg, l, 0, le_rfl, zero_le_one, ?_, fun j _ => by rw [hp]⟩
    rw [hp]; unfold partWay; simp
  rcases (run_event hr (fun a b e => hx (congrArg (fun q : P => q 0) e))).1 with ⟨hp, hg⟩ | ⟨i, z, hz, hp, hg⟩ | ⟨i, hk⟩
  · exact same (by unfold placesAt; rw [hp]) (by unfold aimsAt; rw [hg])
  · obtain ⟨β, b0, b1, eq⟩ := Two.Pre.seg hz
    refine .inl ⟨by unfold aimsAt; rw [hg], i, β, b0, b1, ?_, fun j hj => ?_⟩
    · unfold placesAt aimsAt shape
      rw [hp, Function.update_self]
      exact shape_mix hn (e i).isLt (he i).1 (he i).2 b0 b1 eq
    · unfold placesAt shape; rw [hp, Function.update_of_ne hj]
  · have hE := eye_of hδ hn h2 hFr hk
    obtain ⟨h1, h3, h4, Q, σ, s, hσ, hQ, hs, hT⟩ := id hE
    by_cases hi : i = l
    · subst hi
      by_cases hg : aimAt r (t + 1) i = aimAt r t i
      · refine same h1 (funext fun j => ?_)
        by_cases hj : j = i
        · subst hj; unfold aimsAt shape; rw [hg]
        · exact h4 j hj
      · refine .inr ⟨h1, i, h3, h4, .inr ⟨rfl, ?_⟩⟩
        exact leadLook_of hq ho hn hc hl h hσ hQ hs (fun hS => hno ⟨.inr hg, hS⟩) hT
    · exact .inr ⟨h1, i, h3, h4, .inl ⟨hi, follLook_of ho hn hc hl h (two_foll h2 w.2.2.2 l) w.2.2.2 hQ hs hi hT⟩⟩

/-- A level row with old targets is a state of the break on the middle column. -/
theorem column_of_halted (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) {e : Fin w.1.n ≃ Fin w.1.n} {ρ : ℝ} {s : ℕ}
    (hc : Cells (placesAt r α c s) e) (h : Halted r α c ρ s) :
    ∃ l, Leads (placesAt r α c s) 0 l ∧ Column w.1.col (placesAt r α c s) (aimsAt r α c s) ρ l := by
  have k0 : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨l, hl, h0, hy, hlev, hf, -⟩ := h
  obtain ⟨g, -, -, hg, -, ig, -⟩ := SevenRow.two_other ho hn hc l
  obtain ⟨⟨a, b⟩, -⟩ := hf g hg
  rw [hlev g] at a b
  exact ⟨l, hl, h0, ⟨by linarith, b⟩, fun f hfl => ⟨(hf f hfl).1, (hf f hfl).2.1⟩, fun f hfl => (hf f hfl).2.2,
    .inl ⟨by rw [hy]; exact h0, by rw [hy]; linarith, by rw [hy]⟩⟩

/-- **From a level row with old targets**, in `97` times `epochs` epochs: the start is over near the row, or the leader has a
good *Look* on a level row with old targets. -/
theorem halted_called (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {s T : ℕ} (hFr : Framed α c (r.posAt s) (aimAt r s)) {ρ : ℝ}
    (hH : Halted r α c ρ s) (hsp : 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1)
    (hT : r.EpochsBetween (97 * epochs δ w.1) s T) :
    (∃ u, s ≤ u ∧ u ≤ T ∧ Over r α c u ∧ Close (palette w.1.col).card (placesAt r α c u) (aimsAt r α c u) ρ) ∨
      ∃ t l, s ≤ t ∧ t ≤ T ∧ Halted r α c ρ t ∧ Leads (placesAt r α c t) 0 l ∧ SevenRowRest.Good r α c t l := by
  by_contra hcon
  push Not at hcon
  obtain ⟨noOver, noCall⟩ := hcon
  obtain ⟨hE, hN⟩ := SevenRowRest.budget hδ hFr.1 hn hsp
  set N := 30 * epochs δ w.1 with hNd
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr hn h2 α c s hFr
  obtain ⟨e, hc⟩ := SevenRowRest.cells_run hδ hr hn h2 hFr
  obtain ⟨l, hl, hC⟩ := column_of_halted ho hn (hc s le_rfl) hH
  have hl₀ : ∀ t ≥ s, Leads (placesAt r α c t) 0 l := fun t ht => same_lead hn (hc s le_rfl) (hc t ht) hl
  obtain ⟨B, hB, hBT⟩ := epochs_add (2 + (2 + (N + 2))) (epochs_fewer hT (a' := 2 + (2 + (N + 2)) + (1 + N + N)) (by omega))
  obtain ⟨A, hA, hAB⟩ := epochs_add 2 hB
  have sA := epochs_le hA
  have AB := epochs_le hAB
  have BT := epochs_le hBT
  have noFar : ∀ t, s ≤ t → t ≤ B → ¬ Far (palette w.1.col).card (placesAt r α c t) (aimsAt r α c t) (ρ - 1 / 10) ρ := by
    intro t st tB hF
    obtain ⟨u, tu, uT, h4, h5⟩ := SevenRowRest.far_ends hδ hr ho hn h2 (N := N) (fr t st) (by linarith) hF hN
      (epochs_earlier tB hBT)
    exact noOver u (by omega) uT (.inr (.inl h4)) (h5.close ho hn (hc u (by omega)))
  have key : ∀ t, s ≤ t → t ≤ B → Column w.1.col (placesAt r α c t) (aimsAt r α c t) ρ l ∧
      ∀ v, s ≤ v → v < t → Next w.1.col (δ / α) l (placesAt r α c v) (aimsAt r α c v) (placesAt r α c (v + 1)) (aimsAt r α c (v + 1)) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => ⟨hC, fun v a b => by omega⟩
    | succ t ht ih =>
      intro htB
      obtain ⟨hCt, hnx⟩ := ih (by omega)
      have hno : ¬ SevenRowRest.Good r α c t l := fun hG => by
        rcases column_sees ho hn h2 (fr t ht) (hl₀ t ht) hCt (good_eye hδ hr hn h2 (fr t ht) hG).2.1 hG.2 with ⟨a, b⟩ | a
        · exact noOver t ht (by omega) a b
        · exact noCall t l ht (by omega) a (hl₀ t ht) hG
      have hx := column_next hδ hr ho hn h2 (fr t ht) (hl₀ t ht) hCt hno
      refine ⟨(next_column ho hn (hc t ht) (hc (t + 1) (by omega)) (hl₀ t ht) hCt hx).resolve_right
        (noFar (t + 1) (by omega) htB), fun v a b => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 b with b | rfl
      · exact hnx v a b
      · exact hx
  rcases column_ends hδ hr ho hn h2 (fr A sA) (hl₀ A sA) (key A sA AB).1 hN hAB with
    ⟨t, a, b, hF⟩ | ⟨t, a, b, hO, hCl⟩ | ⟨t, a, b, -, hH'⟩
  · exact noFar t (by omega) b hF
  · exact noOver t (by omega) (by omega) hO hCl
  · obtain ⟨-, held⟩ := settles ho hn hc hl₀ hA a
      (fun v hv i hk => ((unit_event hδ hr hn h2 (fr v hv)).2.2 i hk).2.1) (key t (by omega) b).2
    obtain ⟨l', hl', -, hy, hlev, -, f, hf⟩ := hH'
    obtain rfl := lead_one hn (hc t (by omega)) hl' (hl₀ t (by omega))
    have hfl : f ≠ l' := fun h' => hf (by rw [h', hy])
    obtain ⟨g, -, -, hB⟩ := held f hfl
    rw [hlev g, hlev f] at hB
    refine hf ?_
    rw [hlev f]
    rcases hB with ⟨a, b⟩ | ⟨a, b⟩ <;> exact le_antisymm (by assumption) (by assumption)

/-- On a level row with old targets the service with old targets begins. -/
theorem kept_of_halted (ho : Odd w.1.n) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {ρ : ℝ} {s : ℕ}
    (hFr : Framed α c (r.posAt s) (aimAt r s)) (hH : Halted r α c ρ s) :
    ∃ h, (ρ - 1 / 10 ≤ h ∧ h ≤ ρ) ∧ Kept r α c ρ h s s := by
  obtain ⟨-, e, he⟩ := id hFr
  have hc : Cells (placesAt r α c s) e := fun j => (he j).1
  obtain ⟨l, hl, h0, hy, hlev, hf, -⟩ := hH
  obtain ⟨g, -, -, hg, -, -, -⟩ := SevenRow.two_other ho hn hc l
  refine ⟨(placesAt r α c s l).2, by rw [← hlev g]; exact (hf g hg).1, fun b l' hl' => ?_, placesAt r α c s,
    level_order ho hn hc hl h0 (two_foll h2 w.2.2.2 l) hlev, fun i => ?_⟩
  · obtain rfl := (base_odd ho).1 hl'.1
    rw [lead_one hn hc hl' hl, h0]
    unfold Near; rw [sub_zero, abs_zero]; norm_num
  · by_cases hi : aimsAt r α c s i = placesAt r α c s i
    · exact .inl hi
    · have hil : i ≠ l := fun h' => hi (by rw [h', hy])
      refine .inr ⟨⟨(inner_ne ho hn hc hl).2 hil, hlev i, (hf i hil).2.1, fun v a b => ?_⟩, rfl⟩
      obtain rfl := le_antisymm a b
      exact hi

end runs

/-! ## What is left of `LevelEnds` -/

section final

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- **The rest of `LevelEnds`**, STATED ONLY, for odd `n`: at time `s` the leader has a good *Look* on a level row with old
targets, and less than one epoch later an old move breaks the service that this *Look* began (`Parted`, with the whole history
since `s`).  Then the start is over in time, near the row `ρ`.  It is equivalent to `LevelEnds` (`levelEnds_of`, and
`LevelEnds` has fewer hypotheses): the gain is the history in the hypotheses, not a weaker statement. -/
def PartedEnds : Prop := ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c ρ s,
  Framed α c (r.posAt s) (aimAt r s) → Halted r α c ρ s → (∃ l, Leads (placesAt r α c s) 0 l ∧ SevenRowRest.Good r α c s l) →
  ∀ h e, Parted r α c ρ h s e → 2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1 →
  ∀ T, r.EpochsBetween (C * epochs δ w.1) s T →
    ∃ u, s ≤ u ∧ u ≤ T ∧ Over r α c u ∧ Close (palette w.1.col).card (placesAt r α c u) (aimsAt r α c u) ρ

/-- **`LevelEnds` from its rest.** -/
theorem levelEnds_of (h : PartedEnds) : LevelEnds := by
  obtain ⟨C, h⟩ := h
  refine ⟨98 + C, fun δ hδ w hn ho h2 r hr α c ρ s hFr hH hsp T hT => ?_⟩
  have hE := (SevenRowRest.budget hδ hFr.1 hn hsp).1
  obtain ⟨A, hA, hAT⟩ := epochs_add (97 * epochs δ w.1) (epochs_fewer hT
    (a' := 97 * epochs δ w.1 + (1 + C * epochs δ w.1)) (by nlinarith))
  have AT := epochs_le hAT
  rcases halted_called hδ hr ho hn h2 hFr hH hsp hA with ⟨u, su, uA, hO, hC⟩ | ⟨t, l, st, tA, hHt, hl, hG⟩
  · exact ⟨u, su, by omega, hO, hC⟩
  have hFt := p2_frame δ hδ w r hr hn h2 α c s hFr t st
  have htT := epochs_earlier tA hAT
  obtain ⟨u, hu, huT⟩ := epochs_add 1 htT
  obtain ⟨u', he, hu'⟩ := hu
  have hu' : u' ≤ u := hu'
  have uT := epochs_le huT
  obtain ⟨η, ⟨h1, h3⟩, hK⟩ := kept_of_halted ho hn h2 hFt hHt
  rcases kept_ends hδ hr ho hn h2 hFt hl hK (good_eye hδ hr hn h2 hFt hG) h1 h3 he with ⟨v, tv, vu, hO, hC⟩ | ⟨e, -, hP⟩
  · exact ⟨v, by omega, by omega, hO, hC⟩
  · obtain ⟨v, tv, vT, hO, hC⟩ := h δ hδ w hn ho h2 r hr α c ρ t hFt hHt ⟨l, hl, hG⟩ η e hP hsp T (epochs_fewer htT (by omega))
    exact ⟨v, by omega, vT, hO, hC⟩

/-- **`CalledEnds` from the two rests**: `PartedEnds` for a leader on the middle column, `SideEnds` for the others. -/
theorem calledEnds_of_parted (h : PartedEnds) (h' : SideEnds) : CalledEnds := calledEnds_of (levelEnds_of h) h'

/-- **`RowOver` for all odd `n` from the two rests.** -/
theorem rowOver_odd_of_parted (h : PartedEnds) (h' : SideEnds) : SevenRowRest.RowOverFor Odd :=
  rowOver_odd_of (levelEnds_of h) h'

end final

end SevenLevelEnds

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

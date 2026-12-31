module

public import MobilityMatters.Survey.Separation.Async.SevenStillSignals
public import MobilityMatters.Survey.Separation.Async.SevenOwnRank

@[expose] public section

/-!
# Seventh revision for `separation/async`: who obeys a last signal under its own rank, and what is pending then.  Even `n ≥ 8`

Hub task 7308, which continues 7273 (`Async/SevenSameHalf.lean`) and 7274 (`Async/SevenTwoLifts.lean`).  Source: [Flocchini2025Separation],
"Asynchronous Separation of Unconscious Colored Robots", Theorem 2 with its algorithm and proof, pp. 186-189; the signals and the final phase
are on pp. 187-188, LAST SIGNAL on p. 188.  **The program is our own seventh revision, "our revised program"** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  The paper has no statement of this form; all statements
below are ours.  No survey row is booked.

This file holds what `Async/SevenRecentSignal.lean` and `Async/SevenRecentCaller.lean` share.

| source | Lean (`SevenRecentMover.`) | status |
|---|---|---|
| p. 188, LAST SIGNAL: under its own rank only the closest follower of the colour of a leader moves | `caller_look` | PROVED, one *Look* (CONDITIONAL: no waiting view, no homecoming, all leaders on their base columns, the own rank) |
| ours: one leader has one caller | `one_caller` | PROVED |
| ours: the same in a run | `caller_of` | PROVED (CONDITIONAL: `Field`, the own rank) |
| ours: at most two followers obey last signals under their own ranks | `two_movers` | PROVED (CONDITIONAL: `Field`, the own rank) |
| ours: the reader of a last signal and a follower with an old target have `Near` levels | `near_reader` | PROVED (CONDITIONAL: `Field`, own ranks) |
| ours: after a last signal at which nothing is pending no leader leaves its base column | `stays_clear` | PROVED (CONDITIONAL: `Field`, own ranks; one epoch) |
| ours: a leader that leaves after a last signal needs something `Pending` at it | `pending_of` | PROVED (CONDITIONAL: `Field`, own ranks; one epoch) |

**The hypotheses.**  `Field` (`SevenHeldSignals.lean`): even `n ≥ 8`, two leaders near their bases and not outside, no waiting state, no
homecoming, every view of a leader a service or a final phase; `field_of` gives it from `Seen` (`SevenStartEnds.lean`) and `Inside`
(`SevenSeen.lean`) on the stretch, in an admitted run whose start has the frame `(α, c)`, with two colours or more.  That these two hold late is
not proved here.  "Own ranks": every last signal in question is an `OwnRank` (`SevenLateClear.lean`), the text of the open statement `LateOwn` on
this stretch.  "Right" is `RightSignal` (`SevenLateSignals.lean`).

## Why

1. A follower that takes its own rank is off its row, or on it.  Off its row it calls a leader, and a legitimate call has the colour of this leader.  On its
   row it moves only if a leader needs its last signal, and only the closest follower of the colour of this leader answers.
2. `stays_clear`: let a leader leave after the last signal at the time `t`, and let `v` be its last *Look* before.  With no target off the base column at `t`
   we have `v ≥ t`.  It saw a service, with a follower on `Y` and all others on `Y` or on their rows.  Since `t` only last signals were obeyed; compare
   everyone with the reader of the latest one (`near_reader`): all are on `Y` and have one colour.  But a service has two colours.

`SevenStillSignals.Still.stays` has the same conclusion.  It asks that all signals of the stretch are right and held (`AllHeld`), and nothing of the time `t`;
here nothing is asked of the earlier signals, but at the time `t` nothing may be pending.

**Not proved here:** that nothing is pending at some late last signal.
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

namespace SevenRecentMover

open SevenSpan (plc tgt)
open SevenSeenService
open SevenLateSignals (half_three last_look)
open SevenHeldSignals (Field sigA_ne)
open SevenHeldService (OnSignal way_on still foll_at look_view point_off rest_or)
open SevenNoSink (looks_same Moves)
open SevenApartTwo (Old drift Takes)
open SevenLastThenSignal (last_such)
open SevenLateClear (LastReads OwnRank)
open SevenStillSignals (takes_right takes_own lv near_top)
open SevenOwnRank (own_look same_far)

/-! ## One *Look* -/

section look

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i : Fin n} {ρ Ξ₀ : ℝ} {z : ℝ × ℝ}

/-- **Under its own rank only a caller moves**: if the follower `i` obeys a last signal and takes its own rank, then `i` is the closest
follower of the colour of some leader.  Even `n ≥ 8`; no waiting view, no homecoming, all leaders on their base columns. -/
theorem caller_look (h : Team x col e) (hn : ¬ Odd n) (h8 : 8 ≤ n) (hld : ∀ b, Base n b → ∃ p, Leads x b p)
    (hW : ¬ ∃ H, SevenOver.WaitX x H) (hH : ¬ ∃ H, SevenOver.HomeX x H)
    (hi : Foll n (x i).1) (hT : SevenMixed.Turn col x i ρ z) (hz : z ≠ x i) (hon : ∀ β p, Leads x β p → (x p).1 = β)
    (L : LastReads col x i z Ξ₀ (rk (palette col) (col i))) : ∃ b p, Leads x b p ∧ Caller col x b p i := by
  obtain ⟨Q, k, Ξ, β, t, hQ, hk, hR, hLg, hRep, stay, -, -, -⟩ := own_look h hn hW hH hi hT hz hon
  have hu : ∀ b, Base n b → ¬ Wide (x i).1 b := fun b hb hw => h.not_foll ⟨hb, hw⟩ hi
  have mem : ∀ {g}, g ≠ i → (((x g).1, (x g).2 - (x i).2), col g) ∈ insert ((((x i).1, 0) : ℝ × ℝ), k) Q := fun {g} hg =>
    Finset.mem_insert_of_mem (hQ.mem hg)
  have self : ((((x i).1, 0) : ℝ × ℝ), k) ∈ insert ((((x i).1, 0) : ℝ × ℝ), k) Q := Finset.mem_insert_self _ _
  have offg : ∀ g, off (palette col) Ξ (((x g).1, (x g).2 - (x i).2), col g) = (x g).2 - (Ξ + (x i).2 - below col g) := fun g => by
    unfold off row below; simp only; ring
  have offi : off (palette col) Ξ ((((x i).1, 0) : ℝ × ℝ), k) = -row Ξ (rk (palette col) k) := by unfold off; simp only; ring
  -- the colour that `i` takes is its own
  obtain ⟨β₀, hβ, hno⟩ : ∃ β₀, Base n β₀ ∧ ¬ Own β₀ (x i).1 := by
    by_contra hx
    push Not at hx
    have b1 : Base n (half n) := (base_even hn).2 (.inl rfl)
    have b2 : Base n (-half n) := (base_even hn).2 (.inr rfl)
    have h9 : (8 : ℝ) ≤ n := by exact_mod_cast h8
    have h0 : half n = ((n : ℝ) - 1) / 2 := rfl
    linarith [own_unique b1 b2 (h.onCol hi) (hx _ b1) (hx _ b2)]
  obtain ⟨Ξ₁, k₁, K, g, g1, g2, g3⟩ := takes_right h hW hH hi hT hz hon hn hβ (half_three h hn h8 hβ) fun g hg => by
    obtain ⟨a1, a2⟩ := mem_half.1 hg
    exact ⟨a1, a2, fun e' => hno (e' ▸ a2)⟩
  have K' := takes_own K ⟨g, g1, g2, g3⟩ L
  obtain rfl : k = col i := by
    have a1 := (hR.1.1.2.1 _ (mem g2) g1).1
    rw [offg, g3] at a1
    have a1 := abs_le.1 a1
    have a2 := (hR.1.1.2.1 _ self hi).1
    rw [offi, abs_neg] at a2
    have a2 := abs_le.1 a2
    have a3 := abs_le.1 K'.own
    unfold row at a2
    refine rk_inj hk (mem_palette _ _) ?_
    have e1 : rk (palette col) k < rk (palette col) (col i) + 1 := by
      have : (rk (palette col) k : ℝ) < rk (palette col) (col i) + 1 := by linarith
      exact_mod_cast this
    have e2 : rk (palette col) (col i) < rk (palette col) k + 1 := by
      have : (rk (palette col) (col i) : ℝ) < rk (palette col) k + 1 := by linarith
      exact_mod_cast this
    omega
  -- the closest one of its colour, in the words of `Caller`
  have goal : ∀ {b p}, Leads x b p → col p = col i → Closest n (insert ((((x i).1, 0) : ℝ × ℝ), col i) Q) (((x i).1, 0), col i) b →
      ∃ b p, Leads x b p ∧ Caller col x b p i := fun {b p} hp hc hC =>
    ⟨b, p, hp, hi, hc.symm, fun j f1 f2 => by
      by_cases hj : j = i
      · rw [hj]
      · exact hC _ (mem hj) f1 (f2.trans hc)⟩
  by_cases h0 : row Ξ (rk (palette col) (col i)) = 0
  swap
  · -- off its row it calls a leader, and that leader has its colour
    obtain ⟨b, hC⟩ := (hR.1.1.2.1 _ self hi).2 (by rw [offi]; exact neg_ne_zero.2 h0)
    obtain ⟨p, hp⟩ := hld b hC.1
    have hpi : p ≠ i := fun e' => hu b hp.1 (e' ▸ hp.2)
    exact goal hp (hLg _ self hi b hC _ (mem hpi) (h.lead_near hp)) hC.2.1
  -- on its row it moves only if a leader needs its last signal
  unfold Reply at hRep
  have need : (∃ b, Needs n (palette col) (insert ((((x i).1, 0) : ℝ × ℝ), col i) Q) Ξ (x i).1 (col i) b) →
      ∃ b p, Leads x b p ∧ Caller col x b p i := by
    rintro ⟨b, hB, hC, l₀, hl₀, l1, l2, -⟩
    rcases Finset.mem_insert.1 hl₀ with rfl | hq
    · simp only at l1
      exact absurd (l1 ▸ hi) (fun hf => hf b hB (by unfold Near; simp))
    · obtain ⟨p', -, rfl⟩ := (hQ _).1 hq
      simp only at l2
      exact goal ⟨hB, wide_of_near (by unfold Near; rw [show (x p').1 = b from l1]; simp)⟩ l2 hC
  rcases hRep with ⟨-, ht⟩ | ⟨-, ⟨⟨hN, -⟩, -⟩ | ⟨-, ht⟩⟩
  · exact absurd ht stay
  · exact need hN
  · exact absurd (by rw [ht, h0]) stay

/-- **One leader has one caller**, even `n`. -/
theorem one_caller (h : Team x col e) (hn : ¬ Odd n) {b : ℝ} (hb : Base n b) {p f f' : Fin n} (hf : Caller col x b p f)
    (hf' : Caller col x b p f') : f = f' :=
  same_far h hn hb hf.1 hf'.1 (le_antisymm (hf.2.2 f' hf'.1 hf'.2.1) (hf'.2.2 f hf.1 hf.2.1))

end look

/-! ## In a run -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n} {s T : ℕ}

/-- **Who obeys a last signal under its own rank is the caller of `l` or of `l'`**, at every time `t` of the stretch: `caller_look` in a run. -/
theorem caller_of (F : Field r α c e b b' l l' s T) {u t : ℕ} (h1 : s ≤ u) (h2 : u ≤ T) (t1 : s ≤ t) (t2 : t ≤ T) {i : Fin w.1.n}
    (L : LastSignal r α c u i) (O : OwnRank r α c u i) :
    Caller w.1.col (plc r α c t) b l i ∨ Caller w.1.col (plc r α c t) b' l' i := by
  have D := F.duo
  have h := F.team h1 h2
  obtain ⟨q1, q2⟩ := F.quiet u h1 h2
  obtain ⟨Ξ, O⟩ := O
  obtain ⟨β, p, hp, hC⟩ := caller_look h D.even F.n8 (fun β hβ => by
    have hb := (D.lead u).1
    have hb' := (D.lead' u).1
    have hne := D.ne
    rw [base_even D.even] at hb hb' hβ
    by_cases h : β = b
    · exact ⟨l, h ▸ D.lead u⟩
    · have : β = b' := by
        rcases hb with hb | hb <;> rcases hb' with hb' | hb' <;> rcases hβ with hβ | hβ <;>
          first | exact absurd (hb.trans hb'.symm) hne | exact absurd (hβ.trans hb.symm) h | exact hβ.trans hb'.symm
      exact ⟨l', this ▸ D.lead' u⟩) q1 q2 L.1 (D.look L.2.1.1).2.2 L.2.1.2 L.2.2 O
  have C := h.same_caller (F.team t1 t2) hC
  rcases D.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact .inl C
  · exact .inr C

/-- **At most two followers obey last signals under their own ranks**, in the whole stretch: of three such followers two are equal. -/
theorem two_movers (F : Field r α c e b b' l l' s T) {q : Fin 3 → Fin w.1.n} {u : Fin 3 → ℕ}
    (h : ∀ j, s ≤ u j ∧ u j ≤ T ∧ LastSignal r α c (u j) (q j) ∧ OwnRank r α c (u j) (q j)) :
    q 0 = q 1 ∨ q 0 = q 2 ∨ q 1 = q 2 := by
  have sT : s ≤ T := (h 0).1.trans (h 0).2.1
  have hs := F.team le_rfl sT
  have C := fun j => caller_of F (h j).1 (h j).2.1 le_rfl sT (h j).2.2.1 (h j).2.2.2
  have o := fun {f f'} => one_caller (f := f) (f' := f') hs F.duo.even (F.duo.lead s).1 (p := l)
  have o' := fun {f f'} => one_caller (f := f) (f' := f') hs F.duo.even (F.duo.lead' s).1 (p := l')
  rcases C 0 with c0 | c0 <;> rcases C 1 with c1 | c1 <;> rcases C 2 with c2 | c2 <;>
    first | exact .inl (o c0 c1) | exact .inl (o' c0 c1) | exact .inr (.inl (o c0 c2)) | exact .inr (.inl (o' c0 c2)) |
      exact .inr (.inr (o c1 c2)) | exact .inr (.inr (o' c1 c2))

/-! ## A last signal at which nothing is pending -/

/-- **The reader of a last signal and another follower with an old target**: as long as neither gets a new target their levels are `Near`.  This is
`SevenStillSignals.Still.pair_after` without `AllHeld`: only the ranks are asked for. -/
theorem near_reader (F : Field r α c e b b' l l' s T) (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g) {u k : ℕ}
    {i y : Fin w.1.n} (h1 : s ≤ u) (h2 : u < k) (h3 : k ≤ T) (hy : y ≠ i) (L : LastSignal r α c u i) (fy : Foll w.1.n (plc r α c u y).1)
    (Oy : Old r α c s u y) (ni : ∀ j, u < j → j < k → ¬ Moves r α c j i) (ny : ∀ j, u ≤ j → j < k → ¬ Moves r α c j y) :
    SevenStillSignals.Near r α c k i y := by
  have takes : ∀ {u g}, s ≤ u → u < T → LastSignal r α c u g →
      ∃ Ξ, Takes w.1.col (plc r α c u) g (tgt r α c (u + 1) g) Ξ (rk (palette w.1.col) (w.1.col g)) := fun {u g} h1 h2 L => by
    have h := F.team h1 h2.le
    obtain ⟨-, -, hT⟩ := F.duo.look L.2.1.1
    obtain ⟨q1, q2⟩ := F.quiet u h1 h2.le
    obtain ⟨β, hβ, hn⟩ : ∃ β, Base w.1.n β ∧ ¬ Own β (plc r α c u g).1 := by
      by_contra hno
      push Not at hno
      exact F.duo.ne (own_unique (F.duo.lead u).1 (F.duo.lead' u).1 (h.onCol L.1) (hno b (F.duo.lead u).1) (hno b' (F.duo.lead' u).1))
    obtain ⟨Ξ, k, K, hg⟩ := takes_right h q1 q2 L.1 hT L.2.1.2 L.2.2 F.duo.even hβ (half_three h F.duo.even F.n8 hβ) fun g' hg' => by
      obtain ⟨a1, a2⟩ := mem_half.1 hg'
      exact ⟨a1, a2, fun e' => hn (e' ▸ a2)⟩
    obtain ⟨Ξ', L'⟩ := hO u g h1 h2 L
    exact ⟨Ξ, takes_own K hg L'⟩
  -- `y` moves by `1/2` at most
  have hs : |(plc r α c u y).2 - (plc r α c k y).2| ≤ 1 / 2 := by
    rcases Oy with h | ⟨v, v1, v2, hL, v4⟩
    · obtain ⟨⟨β, -, -, i1⟩, -⟩ := drift F.duo h2.le ny
      rw [i1, h]; norm_num
    · obtain ⟨Ξ, K⟩ := takes v1 (by omega) hL
      have no : ∀ j, v < j → j < k → ¬ Moves r α c j y := fun j a1 a2 hM => by
        rcases Nat.lt_or_ge j u with h | h
        · exact v4 j a1 h hM.1
        · exact ny j h a2 hM
      have q1 := abs_le.1 (SevenApartTwo.band F hL.2.1.1 K v2 fun j a1 a2 => no j a1 (by omega))
      have q2 := abs_le.1 (SevenApartTwo.band F hL.2.1.1 K (show v < k by omega) no)
      rw [abs_le]; constructor <;> linarith [q1.1, q1.2, q2.1, q2.2]
  obtain ⟨Ξ, K⟩ := takes h1 (by omega) L
  have q1 := abs_le.1 (SevenApartTwo.band F L.2.1.1 K h2 ni)
  have q2 := abs_le.1 hs
  have q3 := abs_le.1 (K.near y fy hy)
  have e1 : below w.1.col i = rk (palette w.1.col) (w.1.col i) + 1 / 2 := rfl
  unfold SevenStillSignals.Near lv
  refine ⟨abs_le.2 ⟨by linarith [q1.1, q2.1, q3.2], by linarith [q1.2, q2.2, q3.1]⟩, fun hc => ?_⟩
  have := K.exact' y fy hy fun e' => hc (rk_inj (mem_palette _ _) (mem_palette _ _) e'.symm)
  exact abs_le.2 ⟨by linarith [q1.1, q2.1], by linarith [q1.2, q2.2]⟩

/-- **After a last signal at which nothing is pending no signal is given any more**: at the time `t` no follower is on its way from a signal, and no
leader has a target off its base column; every last signal of the stretch is read under the own rank.  Then both leaders stay on their base columns.
Unlike `SevenStillSignals.Still.stays` nothing is asked of the signals before `t`: they may be wrong, or let go. -/
theorem stays_clear (F : Field r α c e b b' l l' s T) (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g) {m t : ℕ}
    (E : r.Epoch s m) (h1 : m ≤ t) {i : Fin w.1.n} (L : LastSignal r α c t i)
    (hc : ∀ g, Foll w.1.n (plc r α c t g).1 → ¬ OnSignal r α c s t g) (ha : ∀ β p, Leads (plc r α c t) β p → (tgt r α c t p).1 = β) :
    ∀ k, t ≤ k → k ≤ T → ∀ β p, Leads (plc r α c k) β p → (plc r α c k p).1 = β := by
  have e1 := E.1
  intro k k1 k2
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  have on : ∀ j, t ≤ j → j < k → ∀ β p, Leads (plc r α c j) β p → (plc r α c j p).1 = β := fun j j1 j2 => ih j j2 j1 (by omega)
  have main : ∀ {b b' l l'}, Field r α c e b b' l l' s T → (plc r α c k l).1 = b := by
    intro b b' l l' F
    have D := F.duo
    by_contra hne
    -- the last *Look* of `l` is not before `t`
    obtain ⟨v, v1, v2, v3, v4⟩ : ∃ v, t ≤ v ∧ v < k ∧ r.Looks v l ∧ ∀ j, v < j → j < k → ¬ r.Looks j l := by
      by_contra hx
      have nl : ∀ j, t ≤ j → j < k → ¬ r.Looks j l := fun j j1 j2 hj => by
        obtain ⟨v, q⟩ := last_look (k := k) ⟨j, j1, j2, hj⟩
        exact hx ⟨v, q⟩
      obtain ⟨-, β, -, -, h⟩ := way_on D (i := l) k1 nl
      refine hne ?_
      rw [h]; unfold partWay; simp only
      rw [L.2.2 b l (D.lead t), ha b l (D.lead t)]; ring
    have hv := F.team (show s ≤ v by omega) (by omega)
    have cv := on v v1 v2 b l (D.lead v)
    obtain ⟨-, β, -, -, y2⟩ := way_on D (i := l) (show v + 1 ≤ k from v2) fun j a1 a2 => v4 j (by omega) a2
    rw [(D.look v3).2.1] at y2
    have d1 : (tgt r α c (v + 1) l).1 ≠ b := fun h => hne (by rw [y2]; unfold partWay; simp only; rw [cv, h]; ring)
    -- it saw a service with a follower on `Y`
    obtain ⟨Y, hR, V1, g₁, hg₁, σ, σ', s0, -, s0', -, o1, o2, c1, -⟩ :=
      (look_view F (show s ≤ v by omega) (by omega) v3).resolve_right fun h => d1 (sub_eq_zero.1 h.2)
    obtain ⟨g1, g2⟩ := mem_half.1 hg₁
    have hA := sigA_ne (col := w.1.col) hv (D.lead v).1 g1 g2
    have p1 := o1.1
    have p2 := o2.1
    have hσ : σ = 0 := (mul_eq_zero.1 (by rw [← p1, cv, sub_self])).resolve_right hA
    have hσ' : 0 < σ' := lt_of_le_of_ne s0' fun h => d1 (by rw [← h, zero_mul] at p2; linarith)
    have hY : (plc r α c v g₁).2 = Y := by
      rcases V1 g₁ hg₁ with h | h | ⟨-, -, h⟩
      · exact h
      · exact absurd h (c1 (by rw [hσ]; exact hσ'))
      · have := h.1
        rw [cv, sub_self, one_mul] at this
        exact absurd this.symm hA
    have Sv : Serve w.1.col (plc r α c v) (plc r α c v) Y := by
      rcases hR with ⟨a, hI⟩ | ⟨a, -, hI⟩
      · exact (serve_of hv (D.lead v) hI).1
      · exfalso
        have := SevenSeenInside.final_near hI (SevenHeldService.inner_of F (by omega) (by omega) g1) fun e' => hv.not_foll (D.lead v) (e' ▸ g1)
        unfold SevenSeenInside.lev at this
        rw [hY] at this
        have h3 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col g₁) := by exact_mod_cast rk_pos (mem_palette w.1.col g₁)
        linarith [(abs_le.1 this).2]
    have place : ∀ q, Foll w.1.n (plc r α c v q).1 → (plc r α c v q).2 = Y ∨ (plc r α c v q).2 = Y - below w.1.col q := fun q hq => by
      rcases (Sv.foll q hq).2 with ⟨-, h9⟩ | ⟨-, -, -, β, p, hp, hop, h9, -⟩
      · exact h9
      · exact absurd (by rw [← h9]; exact on v v1 v2 β p hp) (point_off (Ξ := Y) hv hp.1 hq hop)
    -- the last move of a follower before `v`: a last signal, not before `t`
    have fo : ∀ {j j' g}, t ≤ j → j ≤ v → t ≤ j' → j' ≤ v → Foll w.1.n (plc r α c j g).1 → Foll w.1.n (plc r α c j' g).1 :=
      fun a1 a2 a3 a4 hg => foll_at F (by omega) (by omega) (by omega) (by omega) hg
    have hvt : t < v := lt_of_le_of_ne v1 fun e' => hv.not_foll (D.lead v) (looks_same (e' ▸ L.2.1.1) v3 ▸ e' ▸ L.1)
    obtain ⟨u, u1, u2, ⟨q, hq, hM⟩, u4⟩ := last_such (P := fun j => ∃ g, Foll w.1.n (plc r α c j g).1 ∧ Moves r α c j g)
      ⟨t, le_rfl, hvt, i, L.1, L.2.1⟩
    have Lq : LastSignal r α c u q := ⟨hq, hM, on u u1 (by omega)⟩
    have nm : ∀ j, u < j → j < v → ∀ g, Foll w.1.n (plc r α c v g).1 → ¬ Moves r α c j g := fun j a1 a2 g hg h =>
      u4 j a1 a2 ⟨g, fo v1 le_rfl (by omega) a2.le hg, h⟩
    have N : ∀ y, Foll w.1.n (plc r α c v y).1 → y ≠ q → SevenStillSignals.Near r α c v q y := fun y hy hyq => by
      refine near_reader F hO (by omega) u2 (by omega) hyq Lq (fo v1 le_rfl u1 u2.le hy) ?_
        (fun j a1 a2 => nm j a1 a2 q (fo u1 u2.le v1 le_rfl hq)) fun j a1 a2 h => ?_
      · refine (rest_or F E (show m ≤ u by omega) y).imp_right fun h => h.resolve_left ?_
        rintro ⟨x, x1, x2, x3, x4, x5, x6⟩
        have fx : Foll w.1.n (plc r α c x y).1 := foll_at F (show s ≤ v by omega) (by omega) x1 (by omega) hy
        rcases Nat.lt_or_ge x t with h | h
        · refine hc y (fo v1 le_rfl le_rfl v1 hy) ⟨x, x1, h, x3, x4, fun j a1 a2 => x5 j a1 (by omega), fun h9 => x6 ?_⟩
          obtain ⟨z1, z2⟩ := still D u1 h9 fun j a1 a2 h8 => x5 j (by omega) a2 h8.1
          rw [z1, z2]
        · exact x4 ⟨fx, x3, on x h (by omega)⟩
      · rcases a1.eq_or_lt with rfl | a1
        · exact hyq (looks_same h.1 hM.1)
        · exact nm j a1 a2 y hy h
    -- so all followers are on `Y` and have one colour
    have hqv := fo u1 u2.le v1 le_rfl hq
    have qY : (plc r α c v q).2 = Y := by
      by_cases h : g₁ = q
      · rw [← h]; exact hY
      · exact (near_top (N g₁ g1 h).symm hY (place q hqv)).1
    have one : ∀ y, Foll w.1.n (plc r α c v y).1 → w.1.col q = w.1.col y := fun y hy => by
      by_cases h : y = q
      · rw [h]
      · exact (near_top (N y hy h) qY (place y hy)).2
    obtain ⟨x, x', a1, a2, a3⟩ := Sv.two
    exact a3 ((one x a1).symm.trans (one x' a2))
  intro β p hp
  rcases F.duo.third hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact main F
  · exact main F.symm

/-- **What is pending** at the time `t`, counted from `s`: a follower on its way from a signal, or a leader with a target off its base column. -/
def Pending (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s t : ℕ) : Prop :=
  (∃ g, Foll w.1.n (plc r α c t g).1 ∧ OnSignal r α c s t g) ∨ ∃ β p, Leads (plc r α c t) β p ∧ (tgt r α c t p).1 ≠ β

/-- **A leader that leaves its base column after a last signal needs something pending at this last signal**, under own ranks, one epoch after `s`. -/
theorem pending_of (F : Field r α c e b b' l l' s T) (hO : ∀ u g, s ≤ u → u < T → LastSignal r α c u g → OwnRank r α c u g) {m t t' : ℕ}
    (E : r.Epoch s m) (h1 : m ≤ t) (h2 : t < t') (h3 : t' ≤ T) {i : Fin w.1.n} (L : LastSignal r α c t i)
    (hoff : ∃ β p, Leads (plc r α c t') β p ∧ (plc r α c t' p).1 ≠ β) : Pending r α c s t := by
  by_contra hx
  unfold Pending at hx
  push Not at hx
  obtain ⟨β, p, hp, hne⟩ := hoff
  exact hne (stays_clear F hO E h1 L hx.1 hx.2 t' h2.le h3 β p hp)

end runs

end SevenRecentMover

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

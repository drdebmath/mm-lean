module

public import MobilityMatters.Survey.Separation.Async.SevenDrift

@[expose] public section

/-!
# Seventh revision for `separation/async`: `Span` for odd `n`, runs whose leader starts off the middle column

Hub task 7202.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**The question of the task, `SevenQuiet.SpanOdd`, is NOT decided here**: neither proved nor refuted.  Proved are its exact
bounds for all odd `n ≥ 5` and all runs in which the leader does not start exactly on the middle column.

`κ` is the number of colours; heights are in grid units.

| source | Lean | status |
|---|---|---|
| ours, S2 of task 7113 for odd `n` (`SevenQuiet.SpanOdd`): before the first clean state no target is more than `3 κ + 3` below the start or `κ + 1` above it, **if no robot starts on the middle column** | `SevenSpanOdd.span_side` | PROVED; hypothesis: `∀ i, (shape n α c start i).1 ≠ 0` (only the leader can be there) |
| the same bounds, if one robot starts on the middle column | `SevenSpanOdd.SpanMid` | STATED ONLY here; PROVED later (`SevenSpanMid.spanMid`, task 7207) |
| the text of `SpanOdd` holds if and only if `SpanMid` does | `SevenSpanOdd.span_iff_mid` | PROVED, no hypothesis (`SevenQuiet` is not imported, its text is repeated) |
| ours, on the rules of p. 188: one *Look* of a leader beside the middle column | `SevenSpanOdd.leader_look` | PROVED, no hypothesis on the run |
| ours, on the rules of p. 188: one *Look* of a follower while the leader is beside the middle column | `SevenSpanOdd.call_look` | PROVED, no hypothesis on the run |
| an idle state with sound places and the leader beside the middle column is clean | `SevenSpanOdd.srv_clean` | PROVED |
| at most one follower has been called before the first clean state and the first complete break | `SevenSpanOdd.Inv`, `SevenSpanOdd.inv_step`, `SevenSpanOdd.inv_run` | PROVED (leader starts beside the middle column) |
| `PhiDrops`, `FewReturns`, `Span`, `FirstTargets`, `LowLooks`, `RowOver`, `InsideEnds`, `StartEnds`, `StartLength` | | not used |

## The idea

For odd `n` there is one leader and its base is the middle column.  Every move of a break goes away from the point
`(0, Ξ)`: down, or outwards.  So a leader that has stood on the signal point `P` of a call under `Ξ` is from then on not
nearer to the middle column and not higher than `P`, and the disc of radius `1/3` about `(0, Ξ)` contains no other such
point.  A second call, or a sound view, needs the leader in this disc again, because the other followers have not moved and
fix `Ξ`.  So the leader calls at most one follower, all others stay at their start, and `SevenFirstTargets.low_of_top` bounds
the targets of the followers by `κ + 4/5`; `SevenDrift.span_run` gives `κ + 4/5 + 2 κ + 21/10 ≤ 3 κ + 3`.

## Search: evidence, not a proof

Own C++ port of the literal rule, long double, tolerance `10⁻¹²`, **not exact arithmetic**, 16 CPU-minutes, idle starts on
levels, `(n, κ) = (5, 2)` (two seeds), `(7, 2)`, `(7, 3)`: `22.5` million steps, no violation of `SpanOdd`; the highest
follower was never below the start, the lowest target of a follower was `κ + 1/2` below it.  **The control on the fault of
task 7160 was not run.**

## What is left (a flat list)

1. (Done since, task 7207, `SevenSpanMid.lean`.) `SpanMid`: the leader starts exactly on the middle column.  The missing step: last signals (at most `1/4`) that are
   still pending when the leader leaves the middle column.  By hand every follower then stays within `1/4` of its start as
   long as the leader is on the middle column; not in Lean.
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

namespace SevenSpanOdd

open SevenSpan (Look Event Calm Back plc tgt)

/-! ## Real numbers -/

section reals

/-- A point between two numbers on one side of `0`. -/
theorem mix_abs {a z β : ℝ} (h : 0 < a * z) (b0 : 0 ≤ β) (b1 : β ≤ 1) :
    |a + β * (z - a)| = |a| + β * (|z| - |a|) ∧ 0 < (a + β * (z - a)) * z := by
  have pos : ∀ {p q : ℝ}, 0 < p → 0 < q → 0 < p + β * (q - p) := fun {p q} hp hq => by
    rcases eq_or_lt_of_le b0 with h | h
    · rw [← h]; linarith
    · nlinarith [mul_pos h hq, mul_nonneg (sub_nonneg.2 b1) hp.le]
  rcases mul_pos_iff.1 h with ⟨ha, hz⟩ | ⟨ha, hz⟩
  · have := pos ha hz
    rw [abs_of_pos this, abs_of_pos ha, abs_of_pos hz]
    exact ⟨rfl, mul_pos this hz⟩
  · have := pos (neg_pos.2 ha) (neg_pos.2 hz)
    have h' : a + β * (z - a) < 0 := by linarith
    rw [abs_of_neg h', abs_of_neg ha, abs_of_neg hz]
    exact ⟨by ring, mul_pos_of_neg_of_neg h' hz⟩

/-- A point `X` of the disc of radius `1/3` about `(0, Ξ)` that is not nearer to the middle and not higher than the point `P`
of the circle below `Ξ` is `P`. -/
theorem pt_eq {P X : ℝ × ℝ} {Ξ : ℝ} (hP : P.1 ^ 2 + (P.2 - Ξ) ^ 2 = 1 / 9) (hX : X.1 ^ 2 + (X.2 - Ξ) ^ 2 ≤ 1 / 9)
    (hlow : P.2 < Ξ) (h2 : X.2 ≤ P.2) (h1 : |P.1| ≤ |X.1|) (hs : 0 < P.1 * X.1) : X = P := by
  have q1 : P.1 ^ 2 ≤ X.1 ^ 2 := sq_le_sq.2 h1
  have e2 : X.2 = P.2 := by
    refine le_antisymm h2 (not_lt.1 fun hlt => ?_)
    nlinarith [mul_pos (sub_pos.2 hlt) (by linarith : 0 < 2 * Ξ - X.2 - P.2)]
  rw [e2] at hX
  have e1 : |X.1| = |P.1| := le_antisymm (sq_le_sq.1 (by linarith)) h1
  refine Prod.ext ?_ e2
  rcases abs_eq_abs.1 e1 with h | h
  · exact h
  · rw [h] at hs; nlinarith [sq_nonneg P.1]

/-- A follower on a height that is good for `Ξ` and for `Ξ'` fixes `Ξ`. -/
theorem same_xi {X2 P2 Ξ Ξ' h r : ℝ} (h2 : X2 ≤ P2) (hlev : h ≠ Ξ → X2 = P2) (p1 : Ξ - 1 / 3 < P2) (p2 : P2 < Ξ)
    (x1 : Ξ' - 1 / 3 ≤ X2) (x2 : X2 ≤ Ξ') (hr : 1 ≤ r) (g : h = Ξ ∨ h = Ξ - (r + 1 / 2)) (g' : h = Ξ' ∨ h = Ξ' - (r + 1 / 2)) :
    Ξ' = Ξ := by
  rcases g with g | g
  · rcases g' with g' | g' <;> linarith
  · have := hlev (by intro h'; linarith)
    rcases g' with g' | g' <;> linarith

end reals

/-! ## Robots for odd `n` -/

section states

variable {n m : ℕ} {x y x' y' s : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i j l a : Fin n} {z : ℝ × ℝ}

theorem own_mid (u : ℝ) : Own 0 u := by show 0 ≤ u * 0; rw [mul_zero]

theorem foll_iff (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l) : Inner n (x j).1 ↔ j ≠ l := by
  refine ⟨fun h e' => SevenSpan.not_lead (e' ▸ h) hl, fun h => (SevenSpan.lead_or x j).resolve_right ?_⟩
  rintro ⟨b, hb⟩
  obtain rfl := (base_odd ho).1 hb.1
  exact h (SevenSpan.lead_one hn hc hb hl)

theorem col_at (hc : ∀ j, FCol n (e j) (x j).1) (h : Inner n (x j).1) : (x j).1 = ((e j : ℕ) : ℝ) - half n := by
  rcases hc j with ⟨hb, hw⟩ | ⟨-, h'⟩
  · exact absurd hw (h _ hb)
  · exact h'

theorem on_col (hc : ∀ j, FCol n (e j) (x j).1) (h : Inner n (x j).1) : OnCol n (x j).1 := ⟨e j, (e j).isLt, col_at hc h⟩

theorem same_col (hc : ∀ j, FCol n (e j) (x j).1) (hi : Inner n (x i).1) (hj : Inner n (x j).1) (h : (x i).1 = (x j).1) :
    i = j := by
  rw [col_at hc hi, col_at hc hj] at h
  have : ((e i : ℕ) : ℝ) = (e j : ℕ) := by linarith
  exact e.injective (Fin.ext (by exact_mod_cast this))

/-- There are followers besides three robots. -/
theorem fourth (hn : 5 ≤ n) (a b c : Fin n) : ∃ j, j ≠ a ∧ j ≠ b ∧ j ≠ c := by
  have h : (({a, b, c} : Finset (Fin n))).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Finset.card_le_three (by omega)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  exact ⟨j, hj⟩

/-- A signal point for the middle base. -/
theorem sig_facts (ho : Odd n) {u : ℝ} (hu : OnCol n u) (hf : Foll n u) {κ k : ℕ} (k1 : 1 ≤ k) (k2 : k ≤ κ) (Ξ : ℝ) :
    (sig n κ 0 Ξ u k).1 ^ 2 + ((sig n κ 0 Ξ u k).2 - Ξ) ^ 2 = 1 / 9 ∧ (sig n κ 0 Ξ u k).2 < Ξ ∧
      Ξ - 1 / 3 < (sig n κ 0 Ξ u k).2 ∧ (sig n κ 0 Ξ u k).1 ≠ 0 ∧ |(sig n κ 0 Ξ u k).1| < 1 / 3 := by
  obtain ⟨s, θ, hs, ⟨t0, t1⟩, h⟩ := SevenFirstTargets.signal_form ((base_odd ho).2 rfl) hu (own_mid u) hf k1 k2 Ξ
  have c0 : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, t1⟩
  have d0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi t0 (by linarith [Real.pi_pos])
  have cs := Real.sin_sq_add_cos_sq θ
  have c1 : Real.cos θ < 1 := by nlinarith
  have d1 : Real.sin θ < 1 := by nlinarith
  rw [h]
  simp only
  refine ⟨?_, by linarith, by linarith, ?_, ?_⟩
  · rcases hs with rfl | rfl <;> nlinarith
  · rcases hs with rfl | rfl <;> intro h' <;> linarith
  · rw [abs_lt]; rcases hs with rfl | rfl <;> constructor <;> linarith

/-- A signal point tells its row, its column and its rank. -/
theorem sig_dec (ho : Odd n) {u u' Ξ Ξ' : ℝ} (hu : OnCol n u) (hf : Foll n u) (hu' : OnCol n u') (hf' : Foll n u') {κ k k' : ℕ}
    (h1 : 1 ≤ k) (h2 : k ≤ κ) (h1' : 1 ≤ k') (h2' : k' ≤ κ) (h : sig n κ 0 Ξ u k = sig n κ 0 Ξ' u' k') :
    u = u' ∧ k = k' := by
  have hb : Base n 0 := (base_odd ho).2 rfl
  obtain ⟨i, s, hi, hin, hs, e1⟩ := col_offset hb hu (own_mid _) hf
  obtain ⟨i', s', hi', hin', hs', e1'⟩ := col_offset hb hu' (own_mid _) hf'
  rw [e1, e1'] at h
  obtain ⟨-, rfl, rfl, c4⟩ := p4_decode n κ 0 Ξ Ξ' i i' k k' s s' hi hi' hin hin' h1 h2 h1' h2' hs hs' h
  exact ⟨e1.trans e1'.symm, c4⟩

theorem sig_up (κ : ℕ) (Ξ u v : ℝ) (k : ℕ) : sig n κ 0 (Ξ + v) u k = ((sig n κ 0 Ξ u k).1, (sig n κ 0 Ξ u k).2 + v) := by
  unfold sig; exact Prod.ext rfl (by simp only; ring)

theorem offs_mid (u : ℝ) : offs 0 u = |u| := by unfold offs; rw [ite_eq_left rfl]

/-! ## Sound places with the leader beside the middle column -/

/-- **The places of a service under `Ξ`**, for the middle base, without the colour of the leader `l`: it is on the ray to the
signal point of a follower `q`, all nearer followers are on their rows, and every follower is on `Ξ`, on its row, or between
them while the leader is on its signal point. -/
def Srv (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (l : Fin n) (Ξ : ℝ) : Prop :=
  ∃ q, q ≠ l ∧ (∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x l = onWay 0 Ξ (signalFor col x 0 Ξ q) t) ∧
    (∀ j, j ≠ l → |(x j).1| < |(x q).1| → (x j).2 = rowOf col Ξ j) ∧
    ∀ j, j ≠ l → (x j).2 = Ξ ∨ (x j).2 = rowOf col Ξ j ∨
      (rowOf col Ξ j < (x j).2 ∧ (x j).2 < Ξ ∧ x l = signalFor col x 0 Ξ j)

/-- **An idle state with such places is clean**, if the leader is beside the middle column. -/
theorem srv_clean (ho : Odd n) (hn : 5 ≤ n) (h2 : ∃ i j, col i ≠ col j) (htw : ∀ i, ∃ j, j ≠ i ∧ col j = col i) {α c : ℝ}
    {p g : Fin n → P} (hFr : Framed α c p g) (hg : shape n α c g = shape n α c p) (hl : Leads (shape n α c p) 0 l)
    (h0 : (shape n α c p l).1 ≠ 0) (hN : Near (shape n α c p l).1 0) {Ξ : ℝ} (h : Srv col (shape n α c p) l Ξ) :
    Clean α c p g col := by
  obtain ⟨-, e, he⟩ := id hFr
  have hc : ∀ j, FCol n (e j) (shape n α c p j).1 := fun j => (he j).1
  have inn : ∀ {j}, j ≠ l → Foll n (shape n α c p j).1 := fun hj => ((foll_iff ho hn hc hl).2 hj).foll
  have ld : ∀ {b l'}, Leads (shape n α c p) b l' → b = 0 ∧ l' = l := fun {b l'} hb => by
    obtain rfl := (base_odd ho).1 hb.1
    exact ⟨rfl, SevenSpan.lead_one hn hc hb hl⟩
  refine (Six.Service.clean_iff hn h2 htw).2 ⟨hFr, fun b l' hb => ?_, Ξ, .inl ?_, fun b l' hb _ e1 => ?_⟩
  · obtain ⟨rfl, rfl⟩ := ld hb; exact hN
  · rw [hg]
    obtain ⟨q, hq, ⟨t, t0, t1, ht⟩, hnear, hall⟩ := h
    have nl : ∀ {f}, Foll n (shape n α c p f).1 → f ≠ l := fun hf h' => hf 0 hl.1 (h' ▸ hN)
    have hT := team_of (col := col) hn h2 htw hc (fun b l' hb => by obtain ⟨rfl, rfl⟩ := ld hb; exact hN)
    have ord : OrdAt col (shape n α c p) 0 Ξ (shape n α c p l) := fun f hf _ t' h0' h1' e' g hg _ hlt => by
      obtain ⟨-, rfl⟩ := ray_one hT hl.1 hf (own_mid _) (inn hq) (own_mid _) h0' h1' t0 t1 (e'.symm.trans ht)
      rw [sub_zero, sub_zero] at hlt
      exact hnear g (nl hg) hlt
    refine ⟨⟨?_, fun f hf => ⟨rfl, ?_⟩, fun b l' hb => ?_⟩, fun b l' hb => by obtain ⟨rfl, rfl⟩ := ld hb; exact ⟨ord, ord⟩⟩
    · have key : ∀ i, ∃ j, j ≠ l ∧ col j = col i := fun i => by
        by_cases h : i = l
        · obtain ⟨j, a, b⟩ := htw i
          exact ⟨j, h ▸ a, b⟩
        · exact ⟨i, h, rfl⟩
      obtain ⟨a, b, hab⟩ := h2
      obtain ⟨a', h1, e1⟩ := key a
      obtain ⟨b', h3, e3⟩ := key b
      exact ⟨a', b', inn h1, inn h3, by rw [e1, e3]; exact hab⟩
    · have hfl : f ≠ l := nl hf
      rcases hall f hfl with a | a | ⟨a1, a2, a3⟩
      · exact .inl ⟨rfl, .inl a⟩
      · exact .inl ⟨rfl, .inr a⟩
      · exact .inr ⟨a1.le, le_rfl, a2.le, 0, l, hl, own_mid _, a3, rfl⟩
    · obtain ⟨rfl, rfl⟩ := ld hb
      exact ⟨q, inn hq, own_mid _, t, t, t0, t1, t0, t1, ht, ht, fun h => absurd h (lt_irrefl _),
        fun h => absurd h (lt_irrefl _)⟩
  · obtain ⟨rfl, rfl⟩ := ld hb; exact absurd e1 h0

/-! ## Outwards or down -/

/-- **A target `z` of a break** for a leader at `a`: on the same side of the middle column; from less than `2/5` not further
in and not higher, and down only if no follower of `F` is more than `3/4` below `a`; from `2/5` or more not to less. -/
structure Out (a z : ℝ × ℝ) (F : Fin n → Prop) (s : Fin n → ℝ × ℝ) : Prop where
  side : 0 < a.1 * z.1
  near : |a.1| < 2 / 5 → |a.1| ≤ |z.1| ∧ z.2 ≤ a.2 ∧ (z.2 < a.2 → ∀ j, F j → a.2 - 3 / 4 ≤ (s j).2)
  far : 2 / 5 ≤ |a.1| → 2 / 5 ≤ |z.1|

variable {F F' : Fin n → Prop} {b c : ℝ × ℝ} {β : ℝ}

theorem Out.mono (h : Out b c F x) (hF : ∀ j, F' j → F j ∧ s j = x j) : Out b c F' s :=
  ⟨h.side, fun hb => ⟨(h.near hb).1, (h.near hb).2.1, fun hz j hj => by
    rw [(hF j hj).2]; exact (h.near hb).2.2 hz j (hF j hj).1⟩, h.far⟩

theorem Out.self (h : b.1 ≠ 0) : Out b b F s :=
  ⟨by have := sq_pos_of_ne_zero h; nlinarith, fun _ => ⟨le_rfl, le_rfl, fun h => absurd h (lt_irrefl _)⟩, id⟩

/-- The leader is on its way: how far out it is. -/
theorem Out.way (h : Out b c F s) (b0 : 0 ≤ β) (b1 : β ≤ 1) :
    (|(partWay b c β).1| < 2 / 5 → |b.1| < 2 / 5 ∧ |b.1| ≤ |(partWay b c β).1| ∧ (partWay b c β).2 ≤ b.2) ∧
      (2 / 5 ≤ |b.1| → 2 / 5 ≤ |(partWay b c β).1|) := by
  have hm : |(partWay b c β).1| = |b.1| + β * (|c.1| - |b.1|) := (mix_abs h.side b0 b1).1
  have hh : (partWay b c β).2 = b.2 + β * (c.2 - b.2) := rfl
  have far : 2 / 5 ≤ |b.1| → 2 / 5 ≤ |(partWay b c β).1| := fun hb => by
    rw [hm]; nlinarith [mul_nonneg b0 (sub_nonneg.2 (h.far hb)), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hb)]
  refine ⟨fun hlt => ?_, far⟩
  have hb : |b.1| < 2 / 5 := not_le.1 fun hb => absurd (far hb) (not_le.2 hlt)
  obtain ⟨n1, n2, -⟩ := h.near hb
  exact ⟨hb, by rw [hm]; nlinarith, by rw [hh]; nlinarith⟩

theorem Out.move (h : Out b c F s) (b0 : 0 ≤ β) (b1 : β ≤ 1) : Out (partWay b c β) c F s := by
  have hm : |(partWay b c β).1| = |b.1| + β * (|c.1| - |b.1|) := (mix_abs h.side b0 b1).1
  have hh : (partWay b c β).2 = b.2 + β * (c.2 - b.2) := rfl
  refine ⟨(mix_abs h.side b0 b1).2, fun hlt => ?_, fun hge => ?_⟩
  · obtain ⟨hb, w1, w2⟩ := (h.way b0 b1).1 hlt
    obtain ⟨n1, n2, n3⟩ := h.near hb
    refine ⟨by rw [hm]; nlinarith, by rw [hh]; nlinarith, fun hz j hj => ?_⟩
    have := n3 (hz.trans_le w2) j hj
    linarith
  · by_cases hb : |b.1| < 2 / 5
    · obtain ⟨n1, -, -⟩ := h.near hb
      rw [hm] at hge; nlinarith
    · exact h.far (not_lt.1 hb)

/-- Sideways to the distance `ρ ≥ 2/5`. -/
theorem Out.sideways (h : b.1 ≠ 0) {ρ : ℝ} (hρ : 2 / 5 ≤ ρ) (b0 : 0 ≤ β) (b1 : β ≤ 1) :
    Out b (partWay b (0 + Real.sign b.1 * ρ, 0 + b.2) β) F s := by
  have hsg : 0 < b.1 * (0 + Real.sign b.1 * ρ) ∧ |0 + Real.sign b.1 * ρ| = ρ := by
    rcases lt_or_gt_of_ne h with h | h
    · rw [Real.sign_of_neg h]
      exact ⟨by nlinarith, by rw [abs_of_neg (by linarith)]; ring⟩
    · rw [Real.sign_of_pos h]
      exact ⟨by nlinarith, by rw [abs_of_pos (by linarith)]; ring⟩
  obtain ⟨m1, m2⟩ := mix_abs (β := 1 - β) (a := 0 + Real.sign b.1 * ρ) (z := b.1) (by rw [mul_comm]; exact hsg.1)
    (by linarith) (by linarith)
  have e1 : (partWay b (0 + Real.sign b.1 * ρ, 0 + b.2) β).1 =
      0 + Real.sign b.1 * ρ + (1 - β) * (b.1 - (0 + Real.sign b.1 * ρ)) := by unfold partWay; simp only; ring
  have e2 : (partWay b (0 + Real.sign b.1 * ρ, 0 + b.2) β).2 = b.2 := by unfold partWay; simp only; ring
  rw [hsg.2] at m1
  refine ⟨by rw [e1, mul_comm]; exact m2, fun hb => ⟨?_, e2.le, fun hz => absurd e2 hz.ne⟩, fun hb => ?_⟩
  · rw [e1, m1]; nlinarith
  · rw [e1, m1]; nlinarith [mul_nonneg b0 (sub_nonneg.2 hρ), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 hb)]

/-! ## One *Look* -/

/-- **One *Look* of a leader beside the middle column**, every rule: the places are those of a homecoming, or of a complete
break, or of a service; or the new target is outwards or down. -/
theorem leader_look (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l) (h0 : (x l).1 ≠ 0)
    (hL : Look col x l z) :
    (∃ V, (∀ j, j ≠ l → (x j).2 = V) ∧ |(x l).1| ≤ 2 / 5 ∧ (x l).2 = V + |(x l).1| / 4) ∨
      (∃ h, WaitAt n (Finset.univ.image x) h) ∨ (Near (x l).1 0 ∧ ∃ Ξ, Srv col x l Ξ) ∨ Out (x l) z (fun j => j ≠ l) x := by
  obtain ⟨Q, σ, β, t, hQ, hs, b0, b1, rfl⟩ := hL
  have hA := SevenSpan.pts_iff hQ
  have hb0 : Base n 0 := hl.1
  have inn : ∀ {j}, j ≠ l → Inner n (x j).1 := fun hj => (foll_iff ho hn hc hl).2 hj
  obtain ⟨v, hv⟩ : ∃ v, v = (x l).2 := ⟨_, rfl⟩
  rcases hs with ⟨-, H, hH, -⟩ | ⟨-, ⟨⟨h, hW⟩, -⟩ | ⟨-, hs⟩⟩
  · obtain ⟨h1, h3, -⟩ := (SevenSpan.home_iff hA).1 hH
    have := h3 0 l hl
    rw [offs_mid] at this
    exact .inl ⟨H + (x l).2, fun j hj => by linarith [h1 j (inn hj)], this.1.2, by linarith [this.2]⟩
  · obtain ⟨h1, h3⟩ := (SevenSpan.wait_iff hA).1 hW
    exact .inr (.inl ⟨h + (x l).2, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2
      ⟨fun b j hj => ⟨(h1 b j hj).1, by linarith [(h1 b j hj).2]⟩, fun j hj => by linarith [h3 j hj]⟩⟩)
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', -, hs⟩
  · exact absurd hl (SevenSpan.not_lead hu)
  obtain rfl := (base_odd ho).1 hb'
  rcases hs with ⟨⟨c, -, hS⟩, -⟩ | ⟨-, w, ⟨-, hmin⟩, hB⟩
  · -- sound places
    refine .inr (.inr (.inl ?_))
    have hlS := Finset.mem_insert_self (((x l).1, (0 : ℝ)), c) Q
    have near := (hS.1 0 hb0 _ hlS hl.2).1
    refine ⟨near, ?_⟩
    have hin : ∀ {j}, j ≠ l → (lower (x l).2 x j, col j) ∈ insert (((x l).1, (0 : ℝ)), c) Q := fun hj =>
      Finset.mem_insert_of_mem (hQ.mem hj)
    have hout : ∀ q ∈ insert (((x l).1, (0 : ℝ)), c) Q, Foll n q.1.1 → ∃ j, j ≠ l ∧ q = (lower (x l).2 x j, col j) := by
      intro q hq hf
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact absurd near (hf 0 hb0)
      · exact (hQ q).1 hq
    have up : ∀ (Ξ : ℝ) j, signalFor col x 0 (Ξ + v) j =
        ((sigOf n (palette col) 0 Ξ (lower (x l).2 x j, col j)).1, (sigOf n (palette col) 0 Ξ (lower (x l).2 x j, col j)).2 + v) :=
      fun Ξ j => sig_up _ _ _ _ _
    have ups : ∀ (Ξ : ℝ) j, rowOf col (Ξ + v) j = row Ξ (rk (palette col) (col j)) + v := fun Ξ j => by
      unfold rowOf row; ring
    obtain ⟨-, Ξ, hS⟩ := hS
    refine ⟨Ξ + v, ?_⟩
    have key : Reach n (palette col) (insert (((x l).1, (0 : ℝ)), c) Q) 0 Ξ ((x l).1, 0) →
        (∀ j, j ≠ l → Good (palette col) Ξ (lower (x l).2 x j, col j) ∨
          Descends n (palette col) (insert (((x l).1, (0 : ℝ)), c) Q) Ξ (lower (x l).2 x j, col j)) → Srv col x l (Ξ + v) := by
      intro hR hG
      rcases hR with h | ⟨q₀, hq₀, hf₀, -, ⟨t, t0, t1, e1, e2⟩, hcl⟩
      · exact absurd (congrArg Prod.fst h) h0
      obtain ⟨q, hq, rfl⟩ := hout q₀ hq₀ hf₀
      refine ⟨q, hq, ⟨t, t0, t1, ?_⟩, fun j hj hlt => ?_, fun j hj => ?_⟩
      · rw [up]
        refine Prod.ext ?_ ?_
        · have e1 : (x l).1 - 0 = _ := e1
          unfold onWay; simp only; linarith
        · have e2 : (0 : ℝ) - Ξ = _ := e2
          unfold onWay; simp only
          linear_combination e2 - hv
      · have : (x j).2 - (x l).2 = row Ξ (rk (palette col) (col j)) := hcl _ (hin hj) (inn hj).foll (own_mid _) (by
          show |(x j).1 - 0| < |(x q).1 - 0|
          rwa [sub_zero, sub_zero])
        rw [ups]; linarith
      · rw [ups]
        rcases hG j hj with (h | h) | ⟨b', hb', -, ⟨d1, d2⟩, l', hl', hw', e'⟩
        · have h : (x j).2 - (x l).2 = Ξ := h
          exact .inl (by linarith)
        · have h : (x j).2 - (x l).2 = row Ξ (rk (palette col) (col j)) := h
          exact .inr (.inl (by linarith))
        · change _ < (x j).2 - (x l).2 at d1
          change (x j).2 - (x l).2 < _ at d2
          change row Ξ (rk (palette col) (col j)) < _ at d1
          refine .inr (.inr ⟨by linarith, by linarith, ?_⟩)
          obtain rfl := (base_odd ho).1 hb'
          rcases Finset.mem_insert.1 hl' with rfl | hl'
          · rw [up, ← e']
            exact Prod.ext rfl (by simp only; linarith)
          · obtain ⟨g, hg, rfl⟩ := (hQ l').1 hl'
            exact absurd hw' (inn hg 0 hb0)
    rcases hS with ⟨-, hg, hr⟩ | ⟨-, hr⟩
    · exact key (hr 0 hb0 _ hlS hl.2) fun j hj => hg _ (hin hj) (inn hj).foll
    · rcases hr 0 hb0 _ hlS hl.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨ha, h | ⟨-, h, -⟩⟩
      · exact absurd h h0
      · exact absurd (congrArg Prod.fst h) h0
      · exact absurd h h0
      · exact key h fun j hj => .inl (.inr (ha _ (hin hj) (inn hj).foll))
      · exact absurd h h0
  · -- the break
    refine .inr (.inr (.inr ?_))
    have hw : ∀ j, j ≠ l → w ≤ (x j).2 - (x l).2 := fun j hj => hmin _ (inner_tidy (hQ.mem hj) (inn hj)) (inn hj).foll
    have hout : outward σ 0 (x l).1 = Real.sign (x l).1 := by unfold outward; rw [ite_eq_left rfl, ite_eq_right h0]
    have hκ : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
    unfold BreakAt at hB
    rw [hout, offs_mid] at hB
    have half : t = (0 + Real.sign (x l).1 / 2, 0) → Out (x l) (partWay (x l) (t.1, t.2 + (x l).2) β) (fun j => j ≠ l) x :=
      fun ht => by
        have := Out.sideways (F := fun j => j ≠ l) (s := x) h0 (ρ := 1 / 2) (by norm_num) b0 b1
        rw [mul_one_div] at this
        rw [ht]; exact this
    have stay : t = ((x l).1, 0) → Out (x l) (partWay (x l) (t.1, t.2 + (x l).2) β) (fun j => j ≠ l) x := fun ht => by
      rw [ht]
      have := SevenSpan.way_self (x l) β
      simp only
      rw [this]; exact Out.self h0
    rcases hB with ⟨-, ⟨-, l', -, ⟨b'', hb'', hne, -⟩, -⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ht⟩⟩⟩ | ⟨-, ⟨-, ht⟩ | ⟨hd, ⟨-, ht⟩ | ⟨hnd, ht⟩⟩⟩
    · exact absurd ((base_odd ho).1 hb'') hne
    · exact stay ht
    · exact half ht
    · rw [ht]; exact Out.sideways h0 le_rfl b0 b1
    · exact half ht
    · rw [not_le] at hd
      have e1 : (partWay (x l) (t.1, t.2 + (x l).2) β).1 = (x l).1 := by rw [ht]; unfold partWay; simp only; ring
      have e2 : (partWay (x l) (t.1, t.2 + (x l).2) β).2 = (x l).2 + β * (w - 2 * (palette col).card - 2) := by
        rw [ht]; unfold partWay; simp only; ring
      refine ⟨by rw [e1]; have := sq_pos_of_ne_zero h0; nlinarith, fun hlt => ⟨by rw [e1], ?_, fun _ j hj => ?_⟩, fun h => by rwa [e1]⟩
      · rw [e2]; nlinarith
      · have : ¬ w + 3 / 4 < 0 := fun h => hnd ⟨hlt, h⟩
        linarith [hw j hj]

/-- **One *Look* of a follower while the leader is beside the middle column**: it keeps its place as target, or the leader is on
the signal point for its column, and all other followers are good for the `Ξ` of this signal. -/
theorem call_look (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l) (h0 : (x l).1 ≠ 0) (hi : i ≠ l)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h) (hL : Look col x i z) :
    z = x i ∨ ∃ Ξ k, 1 ≤ k ∧ k ≤ (palette col).card ∧ x l = sig n (palette col).card 0 Ξ (x i).1 k ∧
      (∀ j, j ≠ l → j ≠ i → (x j).2 = Ξ ∨ (x j).2 = rowOf col Ξ j) ∧ row Ξ k ≤ (x i).2 ∧ (x i).2 ≤ Ξ := by
  obtain ⟨Q, σ, β, t, hQ, hs, b0, b1, rfl⟩ := hL
  have hA := SevenSpan.pts_iff hQ
  have hb0 : Base n 0 := hl.1
  have inn : ∀ {j}, j ≠ l → Inner n (x j).1 := fun hj => (foll_iff ho hn hc hl).2 hj
  have stay : t = ((x i).1, 0) → partWay (x i) (t.1, t.2 + (x i).2) β = x i := fun h => by
    rw [h]; exact SevenSpan.way_self (x i) β
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
  · exact .inl (stay ht)
  · exact absurd (inn hi) hu
  · obtain ⟨h1, h3⟩ := (SevenSpan.wait_iff hA).1 hW'
    exact absurd ⟨h + (x i).2, (SevenSpan.wait_iff (SevenSpan.image_iff x)).2
      ⟨fun b j hj => ⟨(h1 b j hj).1, by linarith [(h1 b j hj).2]⟩, fun j hj => by linarith [h3 j hj]⟩⟩ hW
  rcases hs with ⟨-, hs⟩ | ⟨hu, -⟩
  swap
  · exact absurd (inn hi) hu
  rcases hs with ⟨⟨c, hcK, f, -, hS⟩, ht⟩ | ⟨-, ht⟩
  swap
  · exact .inl (stay ht)
  have hin : ∀ q ∈ Q, (q.1, if Inner n q.1.1 then q.2 else f q.1) ∈ Paint n f (insert (((x i).1, (0 : ℝ)), c) Q) :=
    fun q hq => Finset.mem_image_of_mem (fun q : (ℝ × ℝ) × Fin m => (q.1, if Inner n q.1.1 then q.2 else f q.1))
      (Finset.mem_insert_of_mem hq)
  have hT : tidy n Q = Q := tidy_eq fun q hq b hb hw => (hS.1 b hb _ (hin q hq) hw).1
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b, hb, l', hl', hnear, Ξ, k, ⟨hsig, k1, k2, -, hfo, hgood⟩, hr, h00, -⟩ | ⟨-, ht⟩⟩ |
    ⟨-, ⟨-, ht⟩ | ⟨hno, -⟩⟩
  · right
    obtain rfl := (base_odd ho).1 hb
    obtain ⟨j, -, rfl⟩ := (hQ l').1 hl'
    obtain rfl : j = l := SevenSpan.lead_one hn hc ⟨hb0, wide_of_near hnear⟩ hl
    refine ⟨Ξ + (x i).2, k, k1, k2, ?_, fun g hg hgi => ?_, ?_, by linarith⟩
    · rw [sig_up]
      have hsig : lower (x i).2 x j = sig n (palette col).card 0 Ξ (x i).1 k := hsig
      rw [← hsig]
      exact Prod.ext rfl (by unfold lower; simp only; ring)
    · rcases hgood _ (hQ.mem hgi) (inn hg).foll (own_mid _) (fun h => hgi (same_col hc (inn hg) (inn hi)
          (by have h' := congrArg Prod.fst h; exact h'))) with h | h
      · have h : (x g).2 - (x i).2 = Ξ := h
        exact .inl (by linarith)
      · have h : (x g).2 - (x i).2 = row Ξ (rk (palette col) (col g)) := h
        refine .inr ?_
        unfold rowOf
        unfold row at h ⊢
        linarith
    · unfold row at hr ⊢; linarith
  · exact .inl (stay ht)
  · exact .inl (stay ht)
  · exact absurd ⟨0, hb0, _, hQ.mem (Ne.symm hi), hl.2, h0⟩ hno

/-! ## The invariant: at most one follower has been called -/

/-- **No call yet**: all followers are at their start `s`, and the leader `l` goes outwards or down. -/
def Silent (x y s : Fin n → ℝ × ℝ) (l : Fin n) : Prop :=
  (∀ j, j ≠ l → x j = s j ∧ y j = s j) ∧ Out (x l) (y l) (fun j => j ≠ l) s

/-- **One call**, of the follower `a`, under `Ξ` and for the rank `k`, from the signal point `P`: all other followers are at
their start, on `Ξ` or on their rows; the leader is beyond `P`; and if it stays on `P` the places are not those of a
service. -/
structure Called1 (col : Fin n → Fin m) (x y s : Fin n → ℝ × ℝ) (l a : Fin n) (Ξ : ℝ) (k : ℕ) (P : ℝ × ℝ) : Prop where
  al : a ≠ l
  k1 : 1 ≤ k
  k2 : k ≤ (palette col).card
  hP : P = sig n (palette col).card 0 Ξ (s a).1 k
  rest : ∀ j, j ≠ l → j ≠ a → (x j = s j ∧ y j = s j) ∧ ((s j).2 = Ξ ∨ (s j).2 = rowOf col Ξ j)
  out : Out (x l) (y l) (fun j => j ≠ l ∧ j ≠ a) s
  side : 0 < P.1 * (x l).1
  far : |P.1| ≤ |(x l).1|
  low : |(x l).1| < 2 / 5 → (x l).2 ≤ P.2
  lev : ∀ j, j ≠ l → j ≠ a → (s j).2 ≠ Ξ → |(x l).1| < 2 / 5 → (x l).2 = P.2 ∧ (y l).2 = P.2
  ns : y l = P → ¬ (k = rk (palette col) (col a) ∧
    ∀ j, j ≠ l → j ≠ a → |(s j).1| < |(s a).1| → (s j).2 = rowOf col Ξ j)

/-- **The invariant** before the first clean state and the first complete break; `L` is a height below the start. -/
def Inv (col : Fin n → Fin m) (x y s : Fin n → ℝ × ℝ) (l : Fin n) (L : ℝ) : Prop :=
  (∃ V, L ≤ V ∧ Calm V x y) ∨ Silent x y s l ∨ ∃ a Ξ k P, Called1 col x y s l a Ξ k P

variable {Ξ Ξ' L : ℝ} {k : ℕ} {P : ℝ × ℝ}

/-- Only the called follower changes. -/
theorem Called1.same (h : Called1 col x y s l a Ξ k P) (h1 : x' l = x l) (h2 : y' l = y l)
    (h3 : ∀ j, j ≠ l → j ≠ a → x' j = x j ∧ y' j = y j) : Called1 col x' y' s l a Ξ k P :=
  ⟨h.al, h.k1, h.k2, h.hP, fun j hj hja => by rw [(h3 j hj hja).1, (h3 j hj hja).2]; exact h.rest j hj hja,
    by rw [h1, h2]; exact h.out, by rw [h1]; exact h.side, by rw [h1]; exact h.far, by rw [h1]; exact h.low,
    by rw [h1, h2]; exact h.lev, by rw [h2]; exact h.ns⟩

theorem rank_pos (col : Fin n → Fin m) (j : Fin n) : (1 : ℝ) ≤ rk (palette col) (col j) := by
  exact_mod_cast rk_pos (mem_palette col j)

/-- **The leader is back in a disc of `1/3`**: then the `Ξ` and the place are those of the call. -/
theorem Called1.back (h : Called1 col x y s l a Ξ k P) (hPf : P.1 ^ 2 + (P.2 - Ξ) ^ 2 = 1 / 9 ∧ P.2 < Ξ ∧ Ξ - 1 / 3 < P.2)
    (hd : (x l).1 ^ 2 + ((x l).2 - Ξ') ^ 2 ≤ 1 / 9) (hle : (x l).2 ≤ Ξ') (hj : j ≠ l) (hja : j ≠ a)
    (hg : (x j).2 = Ξ' ∨ (x j).2 = rowOf col Ξ' j) : Ξ' = Ξ ∧ x l = P := by
  have hu : |(x l).1| < 2 / 5 := by rw [abs_lt]; constructor <;> nlinarith [sq_nonneg ((x l).2 - Ξ')]
  have hr := rank_pos col j
  obtain ⟨⟨e1, -⟩, g⟩ := h.rest j hj hja
  rw [e1] at hg
  obtain rfl : Ξ' = Ξ := same_xi (h.low hu) (fun hne => (h.lev j hj hja hne hu).1) hPf.2.2 hPf.2.1
    (by nlinarith [sq_nonneg (x l).1]) hle hr g hg
  exact ⟨rfl, pt_eq hPf.1 hd hPf.2.1 (h.low hu) h.far h.side⟩

/-- **One event keeps the invariant**, if the state is neither clean nor a complete break. -/
theorem inv_step (ho : Odd n) (hn : 5 ≤ n) (hc : ∀ j, FCol n (e j) (x j).1) (hl : Leads x 0 l)
    (hs : ∀ j, j ≠ l → (x j).1 = (s j).1) (hL : ∀ j, j ≠ l → L ≤ (s j).2)
    (hW : ¬ ∃ h, WaitAt n (Finset.univ.image x) h)
    (hC : y = x → (x l).1 ≠ 0 → Near (x l).1 0 → ∀ Ξ, ¬ Srv col x l Ξ)
    (h : Silent x y s l ∨ ∃ a Ξ k P, Called1 col x y s l a Ξ k P) (hE : Event col x y x' y') : Inv col x' y' s l L := by
  have inn : ∀ {j}, j ≠ l → Inner n (x j).1 := fun hj => (foll_iff ho hn hc hl).2 hj
  have h0 : (x l).1 ≠ 0 := by
    rcases h with h | ⟨a, Ξ, k, P, h⟩
    · exact left_ne_zero_of_mul h.2.side.ne'
    · exact left_ne_zero_of_mul h.out.side.ne'
  have near_of : |(x l).1| < 1 / 3 → Near (x l).1 0 := fun h => by unfold Near; rwa [sub_zero]
  rcases hE with ⟨rfl, rfl⟩ | ⟨i, β, b0, b1, hx, hj, rfl⟩ | ⟨i, hi, rfl, hy, hK⟩
  · exact .inr h
  · -- a move
    refine .inr ?_
    have keep : ∀ j, j ≠ l → x j = s j ∧ y' j = s j → x' j = s j ∧ y' j = s j := fun j _ hjs => by
      refine ⟨?_, hjs.2⟩
      by_cases hji : j = i
      · subst hji; rw [hx, hjs.1, hjs.2]; exact mix_self _ _
      · rw [hj j hji]; exact hjs.1
    by_cases hil : i = l
    · subst hil
      rcases h with h | ⟨a, Ξ, k, P, h⟩
      · exact .inl ⟨fun j hj => keep j hj (h.1 j hj), by rw [hx]; exact h.2.move b0 b1⟩
      · refine .inr ⟨a, Ξ, k, P, h.al, h.k1, h.k2, h.hP, fun j hj hja => ⟨keep j hj (h.rest j hj hja).1, (h.rest j hj hja).2⟩,
          by rw [hx]; exact h.out.move b0 b1, ?_, ?_, fun hlt => ?_, fun j hj hja hne hlt => ?_, h.ns⟩
        · have p1 := h.side
          have p2 := (mix_abs h.out.side b0 b1).2
          have e1 : (x' i).1 = (x i).1 + β * ((y' i).1 - (x i).1) := by rw [hx]; rfl
          have p3 := h.out.side
          rw [← e1] at p2
          rcases mul_pos_iff.1 p1 with ⟨q1, q2⟩ | ⟨q1, q2⟩
          · have q3 : 0 < (y' i).1 := by
              rcases mul_pos_iff.1 p3 with ⟨-, a2⟩ | ⟨a1, -⟩
              · exact a2
              · linarith
            rcases mul_pos_iff.1 p2 with ⟨a1, -⟩ | ⟨-, a2⟩
            · exact mul_pos q1 a1
            · linarith
          · have q3 : (y' i).1 < 0 := by
              rcases mul_pos_iff.1 p3 with ⟨a1, -⟩ | ⟨-, a2⟩
              · linarith
              · exact a2
            rcases mul_pos_iff.1 p2 with ⟨-, a2⟩ | ⟨a1, -⟩
            · linarith
            · exact mul_pos_of_neg_of_neg q1 a1
        · have hw := h.out.way b0 b1
          rw [← hx] at hw
          have hf := h.far
          by_cases hlt : |(x' i).1| < 2 / 5
          · exact hf.trans (hw.1 hlt).2.1
          · have hfa := sig_facts ho (hs a h.al ▸ on_col hc (inn h.al)) (hs a h.al ▸ (inn h.al).foll) h.k1 h.k2 Ξ
            rw [← h.hP] at hfa
            linarith [hfa.2.2.2.2, not_lt.1 hlt]
        · rw [hx] at hlt ⊢
          obtain ⟨w1, -, w3⟩ := (h.out.way b0 b1).1 hlt
          exact w3.trans (h.low w1)
        · rw [hx] at hlt ⊢
          obtain ⟨w1, -, -⟩ := (h.out.way b0 b1).1 hlt
          obtain ⟨l1, l2⟩ := h.lev j hj hja hne w1
          exact ⟨by unfold partWay; simp only; rw [l1, l2]; ring, l2⟩
    · have hxl : x' l = x l := hj l (Ne.symm hil)
      rcases h with h | ⟨a, Ξ, k, P, h⟩
      · exact .inl ⟨fun j hj => keep j hj (h.1 j hj), by rw [hxl]; exact h.2⟩
      · refine .inr ⟨a, Ξ, k, P, h.same hxl rfl fun j hj hja => ⟨?_, rfl⟩⟩
        rw [(keep j hj (h.rest j hj hja).1).1, (h.rest j hj hja).1.1]
  -- a *Look*
  by_cases hil : i = l
  · -- of the leader
    subst hil
    have hlook := leader_look ho hn hc hl h0 hK
    rcases h with h | ⟨a, Ξ, k, P, h⟩
    · have hyx : y = x' := funext fun j => by
        by_cases hj : j = i
        · rw [hj, hi]
        · rw [(h.1 j hj).1, (h.1 j hj).2]
      rcases hlook with ⟨V, v1, v2, v3⟩ | hw | ⟨hN, Ξ, hS⟩ | hO
      · -- the leader comes home
        obtain ⟨j, hj, -⟩ := fourth hn i i i
        have hB : Back V x' y := by
          rw [hyx]
          refine ⟨fun f hf => ?_, fun b l' hb => ?_⟩
          · have := v1 f ((foll_iff ho hn hc hl).1 hf); exact ⟨this, this⟩
          · obtain rfl := (base_odd ho).1 hb.1
            obtain rfl := SevenSpan.lead_one hn hc hb hl
            rw [offs_mid]
            exact ⟨1, zero_le_one, le_rfl, ⟨abs_nonneg _, v2⟩, v3, by ring, by rw [one_mul]; exact v3⟩
        refine .inl ⟨V, ?_, (SevenSpan.back_look hn hc hB hi hy hK ⟨0, i, hl, h0⟩).1⟩
        rw [← v1 j hj, (h.1 j hj).1]; exact hL j hj
      · exact absurd hw hW
      · exact absurd hS (hC hyx h0 hN Ξ)
      · exact .inr (.inl ⟨fun j hj => ⟨(h.1 j hj).1, by rw [hy j hj]; exact (h.1 j hj).2⟩,
          hO.mono fun j hj => ⟨hj, (h.1 j hj).1.symm⟩⟩)
    · have ca : OnCol n (s a).1 := hs a h.al ▸ on_col hc (inn h.al)
      have fa : Foll n (s a).1 := hs a h.al ▸ (inn h.al).foll
      have hfa := sig_facts ho ca fa h.k1 h.k2 Ξ
      rw [← h.hP] at hfa
      obtain ⟨p1, p2, p3, p4, p5⟩ := hfa
      rcases hlook with ⟨V, v1, v2, v3⟩ | hw | ⟨hN, Ξ', hS⟩ | hO
      · -- no homecoming
        exfalso
        obtain ⟨j, hj, hja, -⟩ := fourth hn i a a
        have hr := rank_pos col j
        rcases v2.lt_or_eq with hlt | heq
        · have k1 := h.low hlt
          have k3 := abs_nonneg (x' i).1
          have k4 := v1 j hj
          rw [(h.rest j hj hja).1.1] at k4
          rcases (h.rest j hj hja).2 with g | g
          · linarith
          · have k5 := (h.lev j hj hja (by rw [g]; unfold rowOf row; intro h'; linarith) hlt).1
            unfold rowOf row at g
            linarith
        · refine hW ⟨V + 1 / 10, (SevenSpan.wait_iff (SevenSpan.image_iff x')).2 ⟨fun b l' hb => ?_, fun f hf => ?_⟩⟩
          · obtain rfl := (base_odd ho).1 hb.1
            obtain rfl := SevenSpan.lead_one hn hc hb hl
            rw [offs_mid]
            exact ⟨heq, by rw [v3, heq]; norm_num⟩
          · rw [v1 f ((foll_iff ho hn hc hl).1 hf)]; linarith
      · exact absurd hw hW
      · -- no sound places
        exfalso
        obtain ⟨q, hq, ⟨t, t0, t1, ht⟩, hnear, hall⟩ := hS
        have rq := rk_pos (mem_palette col q)
        have sq := sig_facts ho (on_col hc (inn hq)) (inn hq).foll rq (rk_le (palette col) (col q)) Ξ'
        obtain ⟨S, hSS⟩ : ∃ S, S = signalFor col x' 0 Ξ' q := ⟨_, rfl⟩
        change (signalFor col x' 0 Ξ' q).1 ^ 2 + ((signalFor col x' 0 Ξ' q).2 - Ξ') ^ 2 = 1 / 9 ∧
          (signalFor col x' 0 Ξ' q).2 < Ξ' ∧ _ at sq
        rw [← hSS] at sq ht
        have e1 : (x' i).1 = t * S.1 := by rw [ht]; unfold onWay; simp only; ring
        have e2 : (x' i).2 - Ξ' = t * (S.2 - Ξ') := by rw [ht]; unfold onWay; simp only; ring
        have hdisc : (x' i).1 ^ 2 + ((x' i).2 - Ξ') ^ 2 = t ^ 2 / 9 := by
          rw [e1, e2]; linear_combination t ^ 2 * sq.1
        obtain ⟨j₁, hj₁, hja₁, -⟩ := fourth hn i a a
        obtain ⟨j₂, hj₂, hja₂, h12⟩ := fourth hn i a j₁
        have good : ∃ j, j ≠ i ∧ j ≠ a ∧ ((x' j).2 = Ξ' ∨ (x' j).2 = rowOf col Ξ' j) := by
          rcases hall j₁ hj₁ with g | g | ⟨-, -, g₁⟩
          · exact ⟨j₁, hj₁, hja₁, .inl g⟩
          · exact ⟨j₁, hj₁, hja₁, .inr g⟩
          rcases hall j₂ hj₂ with g | g | ⟨-, -, g₂⟩
          · exact ⟨j₂, hj₂, hja₂, .inl g⟩
          · exact ⟨j₂, hj₂, hja₂, .inr g⟩
          exact absurd (same_col hc (inn hj₂) (inn hj₁) (sig_dec ho (on_col hc (inn hj₂)) (inn hj₂).foll (on_col hc (inn hj₁))
            (inn hj₁).foll (rk_pos (mem_palette col j₂)) (rk_le _ _) (rk_pos (mem_palette col j₁)) (rk_le _ _)
            (g₂.symm.trans g₁)).1) h12
        obtain ⟨j, hj, hja, hg⟩ := good
        obtain ⟨rfl, hXP⟩ := h.back ⟨p1, p2, p3⟩ (by rw [hdisc]; nlinarith) (by nlinarith [sq.2.1]) hj hja hg
        rw [hXP, p1] at hdisc
        have t1' : t = 1 := by nlinarith
        rw [t1', onWay_one, hXP, hSS, h.hP] at ht
        obtain ⟨d1, d2⟩ := sig_dec ho ca fa (on_col hc (inn hq)) (inn hq).foll h.k1 h.k2 rq (rk_le (palette col) (col q)) ht
        obtain rfl : q = a := same_col hc (inn hq) (inn h.al) (by rw [← d1, hs a h.al])
        refine h.ns (hi.trans hXP) ⟨d2, fun g hg hga hlt => ?_⟩
        rw [← (h.rest g hg hga).1.1]
        refine hnear g hg ?_
        rw [hs g hg, hs q h.al]; exact hlt
      · refine .inr (.inr ⟨a, Ξ, k, P, h.al, h.k1, h.k2, h.hP, fun j hj hja => ?_, hO.mono fun j hj =>
          ⟨hj.1, (h.rest j hj.1 hj.2).1.1.symm⟩, h.side, h.far, h.low, fun j hj hja hne hlt => ?_, fun hz => h.ns ?_⟩)
        · rw [hy j hj]; exact h.rest j hj hja
        · have l1 := (h.lev j hj hja hne hlt).1
          obtain ⟨-, n2, n3⟩ := hO.near hlt
          refine ⟨l1, le_antisymm (n2.trans l1.le) (not_lt.1 fun hz => ?_)⟩
          have n4 := n3 (hz.trans_eq l1.symm) j hj
          have hr := rank_pos col j
          have g := (h.rest j hj hja).2.resolve_left hne
          rw [(h.rest j hj hja).1.1, g] at n4
          unfold rowOf row at n4
          linarith
        · rw [hi]
          have hlt : |(x' i).1| < 2 / 5 := not_le.1 fun hge => by
            have := hO.far hge
            rw [hz] at this
            linarith
          obtain ⟨n1, n2, -⟩ := hO.near hlt
          rw [hz] at n1 n2
          have a1 : (x' i).2 = P.2 := le_antisymm (h.low hlt) n2
          have a2 : |(x' i).1| = |P.1| := le_antisymm n1 h.far
          refine Prod.ext ?_ a1
          rcases abs_eq_abs.1 a2 with a3 | a3
          · exact a3
          · have := h.side
            rw [a3] at this; nlinarith [sq_nonneg P.1]
  · -- of a follower
    have hyl : y' l = y l := hy l (Ne.symm hil)
    have hlook := call_look ho hn hc hl h0 hil hW hK
    rcases h with h | ⟨a, Ξ, k, P, h⟩
    · rcases hlook with hz | ⟨Ξ, k, k1, k2, hX, hG, r1, r2⟩
      · refine .inr (.inl ⟨fun j hj => ⟨(h.1 j hj).1, ?_⟩, by rw [hyl]; exact h.2⟩)
        by_cases hji : j = i
        · rw [hji, hz]; exact (h.1 i hil).1
        · rw [hy j hji]; exact (h.1 j hj).2
      · -- the call
        have hfa := sig_facts ho (on_col hc (inn hil)) (inn hil).foll k1 k2 Ξ
        rw [← hX] at hfa
        obtain ⟨p1, p2, p3, p4, p5⟩ := hfa
        refine .inr (.inr ⟨i, Ξ, k, x' l, hil, k1, k2, by rw [← hs i hil]; exact hX, fun j hj hji => ⟨⟨(h.1 j hj).1, by
          rw [hy j hji]; exact (h.1 j hj).2⟩, by rw [← (h.1 j hj).1]; exact hG j hj hji⟩, ?_, ?_, le_rfl, fun _ => le_rfl,
          fun j hj hji hne hlt => ⟨rfl, ?_⟩, fun hz => ?_⟩)
        · rw [hyl]
          exact h.2.mono fun j hj => ⟨hj.1, rfl⟩
        · have := sq_pos_of_ne_zero h0; nlinarith
        · rw [hyl]
          obtain ⟨-, n2, n3⟩ := h.2.near hlt
          refine le_antisymm n2 (not_lt.1 fun hz => ?_)
          have n4 := n3 hz j hj
          have hr := rank_pos col j
          have g := (hG j hj hji).resolve_left (by rw [(h.1 j hj).1]; exact hne)
          rw [← (h.1 j hj).1, g] at n4
          unfold rowOf row at n4
          linarith
        · rintro ⟨hk, hnear⟩
          have hyx : y = x' := funext fun j => by
            by_cases hj : j = l
            · rw [hj, ← hyl]; exact hz
            · rw [(h.1 j hj).1, (h.1 j hj).2]
          have hX' : x' l = signalFor col x' 0 Ξ i := by unfold signalFor; rw [← hk]; exact hX
          have hr' : rowOf col Ξ i ≤ (x' i).2 := by unfold rowOf; rw [← hk]; exact r1
          refine hC hyx h0 (near_of p5) Ξ ⟨i, hil, ⟨1, zero_le_one, le_rfl, by rw [onWay_one]; exact hX'⟩,
            fun j hj hlt => ?_, fun j hj => ?_⟩
          · have hji : j ≠ i := fun h' => by rw [h'] at hlt; exact lt_irrefl _ hlt
            rw [(h.1 j hj).1]
            exact hnear j hj hji (by rw [← hs j hj, ← hs i hil]; exact hlt)
          · by_cases hji : j = i
            · rw [hji]
              rcases r2.lt_or_eq with a2 | a2
              · rcases hr'.lt_or_eq with a1 | a1
                · exact .inr (.inr ⟨a1, a2, hX'⟩)
                · exact .inr (.inl a1.symm)
              · exact .inl a2
            · exact (hG j hj hji).imp_right .inl
    · by_cases hia : i = a
      · subst hia
        exact .inr (.inr ⟨i, Ξ, k, P, h.same rfl hyl fun j _ hji => ⟨rfl, hy j hji⟩⟩)
      rcases hlook with hz | ⟨Ξ', k', k1, k2, hX, hG, -, -⟩
      · refine .inr (.inr ⟨a, Ξ, k, P, h.same rfl hyl fun j _ _ => ⟨rfl, ?_⟩⟩)
        by_cases hji : j = i
        · rw [hji, hz, hi]
        · exact hy j hji
      · -- no second call
        exfalso
        have ca : OnCol n (s a).1 := hs a h.al ▸ on_col hc (inn h.al)
        have fa : Foll n (s a).1 := hs a h.al ▸ (inn h.al).foll
        have hfa := sig_facts ho ca fa h.k1 h.k2 Ξ
        rw [← h.hP] at hfa
        have hfi := sig_facts ho (on_col hc (inn hil)) (inn hil).foll k1 k2 Ξ'
        rw [← hX] at hfi
        obtain ⟨j, hj, hja, hji⟩ := fourth hn l a i
        obtain ⟨-, hXP⟩ := h.back ⟨hfa.1, hfa.2.1, hfa.2.2.1⟩ hfi.1.le hfi.2.1.le hj hja (hG j hj hji)
        have d := sig_dec ho (on_col hc (inn hil)) (inn hil).foll ca fa k1 k2 h.k1 h.k2 (hX.symm.trans (hXP.trans h.hP))
        exact hia (same_col hc (inn hil) (inn h.al) (by rw [d.1, hs a h.al]))

end states

/-! ## Runs -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- **The invariant along a run** whose leader `l` starts beside the middle column. -/
theorem inv_run (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (ho : Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : Framed α c (r.posAt 0) (aimAt r 0)) (hg0 : aimAt r 0 = r.posAt 0)
    {l : Fin w.1.n} (hl : Leads (plc r α c 0) 0 l) (h0 : (plc r α c 0 l).1 ≠ 0) {L : ℝ} (hL : ∀ j, L ≤ (plc r α c 0 j).2) (T : ℕ)
    (hT : ∀ s < T, ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col ∧ ¬ SevenSpan.Complete r α c s) :
    Leads (plc r α c T) 0 l ∧ (∀ j, j ≠ l → (plc r α c T j).1 = (plc r α c 0 j).1) ∧
      Inv w.1.col (plc r α c T) (tgt r α c T) (plc r α c 0) l L := by
  induction T with
  | zero =>
    have ta : tgt r α c 0 = plc r α c 0 := by unfold tgt plc; rw [hg0]
    refine ⟨hl, fun _ _ => rfl, .inr (.inl ⟨fun j _ => ⟨rfl, by rw [ta]⟩, ?_⟩)⟩
    rw [ta]; exact Out.self h0
  | succ T ih =>
    obtain ⟨hl', hs, hI⟩ := ih fun s hs => hT s (by omega)
    have hFr := p2_frame δ hδ w r hr hn h2 α c 0 hF T (Nat.zero_le T)
    obtain ⟨-, e, he⟩ := id hFr
    have hc : ∀ j, FCol w.1.n (e j) (plc r α c T j).1 := fun j => (he j).1
    have hc' := SevenSpan.cells_succ hr hn hFr he
    refine ⟨SevenSpan.lead_same hn hc hc' hl', fun j hj => ?_, ?_⟩
    · have hin := (foll_iff ho hn hc hl').2 hj
      rw [← hs j hj, col_at hc hin, col_at hc' (SevenSpan.inner_same hn hc hc' hin)]
    · obtain ⟨hC, hW⟩ := hT T (by omega)
      rcases hI with ⟨V, hV, hcalm⟩ | hI
      · exact .inl ⟨V, hV, (SevenSpan.calm_succ hr hn h2 hFr hcalm hC).1⟩
      · exact inv_step ho hn hc hl' hs (fun j _ => hL j) hW
          (fun hyx h0' hN Ξ hS => hC (srv_clean ho hn h2 w.2.2.2 hFr hyx hl' h0' hN hS)) hI (SevenSpan.run_units hr hn h2 hFr)

/-- **`Span` for odd `n`, if no robot starts on the middle column**: before the first clean state no target is more than
`3 κ + 3` grid units below the start, or more than `κ + 1` above it. -/
theorem span_side (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (ho : Odd w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start))
    (hoff : ∀ i, (shape w.1.n α c w.1.start i).1 ≠ 0) {lo hi : ℝ} (h0 : ∀ i, lo ≤ w.1.start i 1 ∧ w.1.start i 1 ≤ hi) (T : ℕ)
    (hC : ∀ s < T, ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col) (i : Fin w.1.n) :
    lo - (3 * (palette w.1.col).card + 3) * α ≤ aimAt r T i 1 ∧ aimAt r T i 1 ≤ hi + ((palette w.1.col).card + 1) * α := by
  have hα := hF.1
  obtain ⟨hF0, h00⟩ := SevenFirstTargets.start_framed hr hn hF
  obtain ⟨-, e, he⟩ := id hF0
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨l, hl⟩ := SevenLateLooks.leader_at (x := plc r α c 0) hn (fun j => (he j).1) ((base_odd ho).2 rfl)
  have hl0 : (plc r α c 0 l).1 ≠ 0 := by
    have := hoff l
    rw [← start_at hr] at this
    exact this
  have pl : ∀ t j, (plc r α c t j).2 = r.posAt t j 1 / α := fun t j => SevenDrift.unit_height _ _ _ _
  have hL : ∀ j, lo / α ≤ (plc r α c 0 j).2 := fun j => by
    rw [pl, start_at hr, div_le_div_iff_of_pos_right hα]; exact (h0 j).1
  have key := SevenDrift.span_run hδ hr hn h2 hF h0 (D := (palette w.1.col).card + 4 / 5) (by linarith) (T := T)
    (fun t _ ht f hf => SevenFirstTargets.low_of_top hδ hr hn h2 hF (fun i => (h0 i).1) ht (fun s hst => by
      obtain ⟨hls, -, hI⟩ := inv_run hδ hr hn ho h2 hF0 h00 hl hl0 hL s fun u hu => ht u (by omega)
      obtain ⟨-, e', he'⟩ := id (p2_frame δ hδ w r hr hn h2 α c 0 hF0 s (Nat.zero_le s))
      have fin : ∀ g, g ≠ l → lo / α ≤ (plc r α c s g).2 →
          ∃ f, Inner w.1.n (plc r α c s f).1 ∧ lo - 3 / 10 * α ≤ r.posAt s f 1 := fun g hg hh => by
        refine ⟨g, (foll_iff ho hn (fun j => (he' j).1) hls).2 hg, ?_⟩
        rw [pl, div_le_div_iff_of_pos_right hα] at hh
        linarith
      rcases hI with ⟨V, hV, hcalm⟩ | h | ⟨a, Ξ, k, P, h⟩
      · obtain ⟨g, hg, -⟩ := fourth hn l l l
        exact fin g hg (hV.trans (hcalm.floor g).1)
      · obtain ⟨g, hg, -⟩ := fourth hn l l l
        exact fin g hg (by rw [(h.1 g hg).1]; exact hL g)
      · obtain ⟨g, hg, hga, -⟩ := fourth hn l a a
        exact fin g hg (by rw [(h.rest g hg hga).1.1]; exact hL g)) f hf) hC i
  refine ⟨le_trans ?_ key.1, key.2⟩
  nlinarith

end runs

/-! ## What is left -/

/-- **The rest of `SevenQuiet.SpanOdd`**, stated only here and proved later (`SevenSpanMid.spanMid`, task 7207): the same bounds for the runs in which a robot (the leader)
starts exactly on the middle column. -/
def SpanMid : Prop := ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → (∃ i, (shape w.1.n α c w.1.start i).1 = 0) →
  ∀ lo hi : ℝ, (∀ i, lo ≤ w.1.start i 1 ∧ w.1.start i 1 ≤ hi) →
  ∀ t, (∀ s < t, ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col) → ∀ i,
    lo - (3 * (palette w.1.col).card + 3) * α ≤ aimAt r t i 1 ∧ aimAt r t i 1 ≤ hi + ((palette w.1.col).card + 1) * α

/-- **`SevenQuiet.SpanOdd`, word by word, if and only if `SpanMid`**: only the starts with the leader exactly on the middle
column are open. -/
theorem span_iff_mid : (∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
    ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ lo hi : ℝ, (∀ i, lo ≤ w.1.start i 1 ∧ w.1.start i 1 ≤ hi) →
    ∀ t, (∀ s < t, ¬ Clean α c (r.posAt s) (aimAt r s) w.1.col) → ∀ i,
      lo - (3 * (palette w.1.col).card + 3) * α ≤ aimAt r t i 1 ∧
        aimAt r t i 1 ≤ hi + ((palette w.1.col).card + 1) * α) ↔ SpanMid := by
  constructor
  · intro h δ hδ w hn ho h2 r hr α c hF _
    exact h δ hδ w hn ho h2 r hr α c hF
  · intro h δ hδ w hn ho h2 r hr α c hF lo hi h0 t hC
    by_cases hm : ∃ i, (shape w.1.n α c w.1.start i).1 = 0
    · exact h δ hδ w hn ho h2 r hr α c hF hm lo hi h0 t hC
    · exact span_side hδ hr hn ho h2 hF (fun i hi => hm ⟨i, hi⟩) h0 t hC

end SevenSpanOdd

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

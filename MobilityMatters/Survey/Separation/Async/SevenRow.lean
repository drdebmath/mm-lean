module

public import MobilityMatters.Survey.Separation.Async.SevenOver

@[expose] public section

/-!
# Seventh revision for `separation/async`: from a level row to the end of the start

Hub task 7164.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

| source | Lean | status |
|---|---|---|
| ours, on p. 188: a leader on a ray of a service under `Ξ` is in the disc of radius `1/3` about `(b, Ξ)` | `SevenRow.reach_disc` | PROVED |
| ours, `n` odd: with the leader outside that disc and two followers on the row, the places are not sound | `SevenRow.unsound` | PROVED |
| ours, `n` odd: then every follower stays | `SevenRow.out_follower` | PROVED |
| ours, `n` odd: then the leader breaks | `SevenRow.out_leader` | PROVED |
| ours, `n` odd: from the state `Way` (leader out of reach) to a settled break in `2 N + 1` epochs | `SevenRow.way_ends` | PROVED |
| ours, `n` odd: a sound view of the leader on its way down is an orderly state | `SevenRow.in_order` | PROVED |
| ours, S5 for `n` odd, `C = 92`, **if no old move of the leader passes the place `2/5`** | `SevenRow.rowOver_odd` | PROVED, a special case of `RowOver` |
| ours, S5: from a level row the start is over in time | `RowOver` | **OPEN**: neither proved nor refuted here |

## What is left of `RowOver`

* **`n` odd, an old move of the leader passes `2/5` on the row.**  At that moment the places are a complete break (rule W):
  followers that look go down by `1/10`, and the leader moves on.  Then the followers are not on one height, and the leader
  may end on its base column.  `rowOver_odd` excludes this by a hypothesis; the paper has no such rule, so this is a gap of
  our proof and no restriction of the paper.
* **`n` even.**  The two leaders are the ends of the row.  While one makes an old move down it can pass places that make the
  view of the other sound, so sound views can come back.  A bound for this is missing.

## The proof for odd `n`

`In`: the leader is at most `1/3` from `(0, ρ)`, `ρ` the height of the row.  A vertical line and an outward move meet the
circle of the signals once, so at most one follower takes an old signal (`sig_one`).  If the leader looks and its view is
sound, the state is clean.  `Way`: the leader is outside the disc; no view is sound any more (`unsound`), all followers
stay, and the leader goes down and then sideways to `2/5`.  No search was made for this file.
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

namespace SevenRow

open Settle (Cells lead_iff same_lead inner_iff same_inner inner_at inner_or lead_one lead_ex inner_ex)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts)
open Five (OrdAt)
open Six.Service (InOrder)

variable {n m : ℕ}

/-! ## No view is sound with the leader outside the disc of the signals -/

theorem sig_disc (κ : ℕ) (b Ξ u : ℝ) (k : ℕ) :
    ((sig n κ b Ξ u k).1 - b) ^ 2 + ((sig n κ b Ξ u k).2 - Ξ) ^ 2 ≤ 1 / 9 := by
  have h := Real.sin_sq_add_cos_sq (ang n κ b u k)
  have hs : Real.sign (u - b) ^ 2 ≤ 1 := by
    rcases Real.sign_apply_eq (u - b) with e | e | e <;> rw [e] <;> norm_num
  have e : ((sig n κ b Ξ u k).1 - b) ^ 2 + ((sig n κ b Ξ u k).2 - Ξ) ^ 2 =
      (Real.sign (u - b) ^ 2 * Real.cos (ang n κ b u k) ^ 2 + Real.sin (ang n κ b u k) ^ 2) / 9 := by
    unfold sig; ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_right hs (sq_nonneg (Real.cos (ang n κ b u k)))]

/-- A leader in a place of a service under `Ξ` is at most `1/3` from `(b, Ξ)`. -/
theorem reach_disc {K : Finset (Fin m)} {S : GridView m} {b Ξ : ℝ} {l : ℝ × ℝ} (h : Reach n K S b Ξ l) :
    (l.1 - b) ^ 2 + (l.2 - Ξ) ^ 2 ≤ 1 / 9 := by
  rcases h with rfl | ⟨q, -, -, -, ⟨s, s0, s1, h1, h2⟩, -⟩
  · norm_num
  · have h := sig_disc (n := n) K.card b Ξ q.1.1 (rk K q.2)
    have h : ((sigOf n K b Ξ q).1 - b) ^ 2 + ((sigOf n K b Ξ q).2 - Ξ) ^ 2 ≤ 1 / 9 := h
    rw [h1, h2]
    have hs : s ^ 2 ≤ 1 := pow_le_one₀ s0 s1
    have h0 := add_nonneg (sq_nonneg ((sigOf n K b Ξ q).1 - b)) (sq_nonneg ((sigOf n K b Ξ q).2 - Ξ))
    nlinarith [mul_le_mul_of_nonneg_right hs h0]

/-- **Outside the disc nothing is sound**, for odd `n`: the leader is off its base column, not above the row `ρ`, and more
than `1/3` from `(0, ρ)`; two followers are on `ρ`. -/
theorem unsound (ho : Odd n) {K : Finset (Fin m)} {S : GridView m} {ρ : ℝ}
    (hK : ∀ q ∈ S, q.2 ∈ K) {l : (ℝ × ℝ) × Fin m} (hl : l ∈ S) (hw : Wide l.1.1 0)
    (hone : ∀ l' ∈ S, Wide l'.1.1 0 → l'.1 = l.1) (hx : l.1.1 ≠ 0) (hy : l.1.2 ≤ ρ)
    (hd : 1 / 9 < l.1.1 ^ 2 + (l.1.2 - ρ) ^ 2) {q q' : (ℝ × ℝ) × Fin m} (hq : q ∈ S) (hq' : q' ∈ S)
    (hf : Foll n q.1.1) (hf' : Foll n q'.1.1) (hc : OnCol n q.1.1) (hc' : OnCol n q'.1.1) (hne : q.1.1 ≠ q'.1.1)
    (h1 : q.1.2 = ρ) (h2 : q'.1.2 = ρ) : ¬ Sound n K S := by
  have hb : Base n 0 := (base_odd ho).2 rfl
  have own : ∀ u : ℝ, Own 0 u := fun u => by show 0 ≤ u * 0; rw [mul_zero]
  -- a leader on a ray under `Ξ` is not far below `Ξ`
  have high : ∀ {Ξ}, Reach n K S 0 Ξ l.1 → Ξ ≤ ρ + 1 / 3 ∧ Ξ ≠ ρ := by
    intro Ξ h
    have h := reach_disc h
    rw [sub_zero] at h
    refine ⟨?_, fun e => by rw [e] at h; linarith⟩
    have : (l.1.2 - Ξ) ^ 2 ≤ (1 / 3) ^ 2 := by nlinarith [sq_nonneg l.1.1]
    have := abs_le_of_sq_le_sq' this (by norm_num)
    linarith [this.1]
  -- so no follower on `ρ` is on its row
  have off_row : ∀ {Ξ}, Ξ ≤ ρ + 1 / 3 → ∀ p : (ℝ × ℝ) × Fin m, p.1.2 = ρ → ¬ Right K Ξ p := by
    intro Ξ h p hp hr
    have hr : p.1.2 = Ξ - ((rk K p.2 : ℕ) + 1 / 2) := hr
    have : (0 : ℝ) ≤ (rk K p.2 : ℕ) := Nat.cast_nonneg _
    linarith
  rintro ⟨-, Ξ, ⟨-, hs, hr⟩ | ⟨-, hr⟩⟩
  · obtain ⟨a, a'⟩ := high (hr 0 hb l hl hw)
    have down : ∀ p ∈ S, Foll n p.1.1 → p.1.2 = ρ → l.1 = sigOf n K 0 Ξ p := by
      intro p hp hpf hpρ
      rcases hs p hp hpf with (h | h) | ⟨b, hb', -, -, l', hl', hw', h⟩
      · exact absurd (h.symm.trans hpρ) a'
      · exact absurd h (off_row a p hpρ)
      · obtain rfl := (base_odd ho).1 hb'
        rw [← hone l' hl' hw', h]
    have e := (down q hq hf h1).symm.trans (down q' hq' hf' h2)
    obtain ⟨i, s, hi, hin, hs1, e1⟩ := col_offset hb hc (own _) hf
    obtain ⟨i', s', hi', hin', hs1', e1'⟩ := col_offset hb hc' (own _) hf'
    unfold sigOf at e
    rw [e1, e1'] at e
    obtain ⟨-, rfl, rfl, -⟩ := p4_decode n K.card 0 Ξ Ξ i i' _ _ s s' hi hi' hin hin' (rk_pos (hK q hq)) (rk_le K _)
      (rk_pos (hK q' hq')) (rk_le K _) hs1 hs1' e
    exact hne (e1.trans e1'.symm)
  · rcases hr 0 hb l hl hw with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨hall, h | ⟨-, h, -⟩⟩
    · exact hx h
    · exact hx (congrArg Prod.fst h)
    · exact hx h
    · exact off_row (high h).1 q h1 (hall q hq hf)
    · exact hx h

/-! ## What the robots do then -/

variable {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {ρ : ℝ}

/-- **The leader is out of reach** of the row `ρ` (for odd `n`): off its base column, not above `ρ`, more than `1/3` from
`(0, ρ)`; two followers are on `ρ`. -/
structure Out (x : Fin n → ℝ × ℝ) (ρ : ℝ) : Prop where
  lead : ∀ l, Leads x 0 l → (x l).1 ≠ 0 ∧ (x l).2 ≤ ρ ∧ 1 / 9 < (x l).1 ^ 2 + ((x l).2 - ρ) ^ 2
  two : ∃ f f', f ≠ f' ∧ (Inner n (x f).1 ∧ (x f).2 = ρ) ∧ Inner n (x f').1 ∧ (x f').2 = ρ

theorem Out.not_home (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Out x ρ) : ¬ ∃ H, HomeX x H := by
  rintro ⟨H, h1, h2, -⟩
  obtain ⟨b, l, hl⟩ := lead_ex hn hc
  obtain rfl := (base_odd ho).1 hl.1
  obtain ⟨f, -, -, ⟨hf, e1⟩, -⟩ := h.two
  obtain ⟨a, a1, -⟩ := h.lead l hl
  obtain ⟨⟨c1, -⟩, c2⟩ := h2 0 l hl
  have h0 : 0 < offs 0 (x l).1 := lt_of_le_of_ne c1 fun e => a (SevenOver.offs_zero e.symm)
  linarith [h1 f hf]

/-- The places in the view of robot `i`, with any colours of `K` for the robots, are not sound. -/
theorem Out.not_sound (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Out x ρ) {K : Finset (Fin m)} {S : GridView m}
    {v : ℝ} (hK : ∀ q ∈ S, q.2 ∈ K) (hS : ∀ q ∈ S, ∃ j, q.1 = ((x j).1, (x j).2 - v))
    (hS' : ∀ j, ∃ c, (((x j).1, (x j).2 - v), c) ∈ S) : ¬ Sound n K S := by
  obtain ⟨b, l, hl⟩ := lead_ex hn hc
  obtain rfl := (base_odd ho).1 hl.1
  obtain ⟨f, f', hne, ⟨hf, e1⟩, hf', e1'⟩ := h.two
  obtain ⟨a, a1, a2⟩ := h.lead l hl
  obtain ⟨cl, hcl⟩ := hS' l
  obtain ⟨cf, hcf⟩ := hS' f
  obtain ⟨cf', hcf'⟩ := hS' f'
  have foll : ∀ {u : ℝ}, Inner n u → Foll n u := fun hu b hb hN => hu b hb (wide_of_near hN)
  have col : ∀ {g}, Inner n (x g).1 → OnCol n (x g).1 := fun {g} hg => ⟨e g, (e g).isLt, inner_at hn hc hg⟩
  refine unsound ho (ρ := ρ - v) hK hcl hl.2 (fun l' hl' hw' => ?_) a (by show (x l).2 - v ≤ ρ - v; linarith) ?_ hcf hcf'
    (foll hf) (foll hf') (col hf) (col hf') (fun h => hne ?_) (by show (x f).2 - v = _; rw [e1])
    (by show (x f').2 - v = _; rw [e1'])
  · obtain ⟨j, hj⟩ := hS l' hl'
    rw [hj] at hw' ⊢
    rw [lead_one hn hc (show Leads x 0 j from ⟨hl.1, hw'⟩) hl]
  · show 1 / 9 < (x l).1 ^ 2 + ((x l).2 - v - (ρ - v)) ^ 2
    rw [sub_sub_sub_cancel_right]; exact a2
  · have h : (x f).1 = (x f').1 := h
    rw [inner_at hn hc hf, inner_at hn hc hf'] at h
    have : ((e f : ℕ) : ℝ) = (e f' : ℕ) := by linarith
    exact e.injective (Fin.ext (by exact_mod_cast this))

section views

variable {col : Fin n → Fin m} {σ : ℝ} {i : Fin n} {Q : GridView m} {s : ℝ × ℝ}

/-- **A follower stays** when the leader is out of reach, if the break is not complete. -/
theorem out_follower (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Out x ρ) (hW : ¬ ∃ h, WaitX x h)
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) (hi : Inner n (x i).1) :
    s = ((x i).1, 0) := by
  have hv := view_pts hQ
  rcases hs with ⟨⟨H, hH⟩, -⟩ | ⟨-, ⟨⟨h', hh⟩, -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hi', -⟩⟩⟩
  · exact absurd ⟨_, (homeAt_iff hv).1 hH⟩ (h.not_home ho hn hc)
  · exact absurd ⟨_, (waitAt_iff hv).1 hh⟩ hW
  · rcases hs with ⟨⟨c, hcK, f, hf, hS⟩, -⟩ | ⟨-, hs⟩
    · exfalso
      refine h.not_sound ho hn hc (v := (x i).2) (fun q hq => ?_) (fun q hq => ?_) (fun j => ?_) hS
      · obtain ⟨q, hp, rfl⟩ := Finset.mem_image.1 hq
        show (if Inner n q.1.1 then q.2 else f q.1) ∈ _
        split_ifs
        · rcases Finset.mem_insert.1 hp with rfl | hp
          · exact hcK
          · obtain ⟨j, -, rfl⟩ := (hQ q).1 hp
            exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
        · exact hf _
      · obtain ⟨q, hp, rfl⟩ := Finset.mem_image.1 hq
        rcases Finset.mem_insert.1 hp with rfl | hp
        · exact ⟨i, by rw [sub_self]⟩
        · obtain ⟨j, -, rfl⟩ := (hQ q).1 hp
          exact ⟨j, rfl⟩
      · by_cases hj : j = i
        · subst hj
          rw [sub_self]
          exact ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_insert_self _ _, rfl⟩⟩
        · exact ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_insert_of_mem (hQ.mem hj), rfl⟩⟩
    · exact hs
  · exact absurd hi hi'

/-- **The leader breaks** when it is out of reach, if the break is not complete. -/
theorem out_leader (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : Out x ρ) (hW : ¬ ∃ h, WaitX x h)
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) (hi : Leads x 0 i) :
    BreakMove σ n (palette col).card Q 0 (x i).1 s := by
  have hv := view_pts hQ
  rcases hs with ⟨⟨H, hH⟩, -⟩ | ⟨-, ⟨⟨h', hh⟩, -⟩ | ⟨-, ⟨hi', -⟩ | ⟨-, b, hb, -, hs⟩⟩⟩
  · exact absurd ⟨_, (homeAt_iff hv).1 hH⟩ (h.not_home ho hn hc)
  · exact absurd ⟨_, (waitAt_iff hv).1 hh⟩ hW
  · exact absurd hi.2 (hi' 0 hi.1)
  · obtain rfl := (base_odd ho).1 hb
    rcases hs with ⟨⟨c, hcK, hS⟩, -⟩ | ⟨-, hs⟩
    · exfalso
      refine h.not_sound ho hn hc (v := (x i).2) (fun q hq => ?_) (fun q hq => ?_) (fun j => ?_) hS
      · rcases Finset.mem_insert.1 hq with rfl | hq
        · exact hcK
        · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
          exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      · rcases Finset.mem_insert.1 hq with rfl | hq
        · exact ⟨i, by rw [sub_self]⟩
        · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
          exact ⟨j, rfl⟩
      · by_cases hj : j = i
        · subst hj
          exact ⟨c, by rw [sub_self]; exact Finset.mem_insert_self _ _⟩
        · exact ⟨_, Finset.mem_insert_of_mem (hQ.mem hj)⟩
    · exact hs

end views

/-! ## The way down and out, for one leader -/

theorem offs_mid (u : ℝ) : offs 0 u = |u| := by unfold offs; rw [ite_eq_left rfl]

theorem abs_mix {u v β : ℝ} (hs : 0 ≤ u * v) (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    |u + β * (v - u)| = |u| + β * (|v| - |u|) := by
  have := SevenOver.offs_mix (b := 0) (fun _ => hs) h0 h1
  simpa only [offs_mid] using this

theorem side_mix {u v β : ℝ} (hs : 0 ≤ u * v) (h0 : 0 ≤ β) (h1 : β ≤ 1) :
    0 ≤ (u + β * (v - u)) * v ∧ 0 ≤ u * (u + β * (v - u)) := by
  have a := mul_nonneg (sub_nonneg.2 h1) hs
  have b := mul_nonneg h0 (mul_self_nonneg v)
  have c := mul_nonneg h0 hs
  have d := mul_nonneg (sub_nonneg.2 h1) (mul_self_nonneg u)
  constructor <;> nlinarith

/-- A sideways target on the same side of the middle base at distance `r`. -/
theorem toward_side {q r T : ℝ} {a z : ℝ × ℝ} (_hq : 0 ≤ q) (h : SevenOver.Toward q a z (T, 0)) (hs : 0 ≤ a.1 * T)
    (hT : |T| = r) : z.2 = a.2 ∧ 0 ≤ a.1 * z.1 ∧
      (|a.1| ≤ r → |a.1| ≤ |z.1| ∧ |z.1| ≤ r ∧ r - |z.1| ≤ max 0 (r - |a.1| - q)) ∧
      (r ≤ |a.1| → r ≤ |z.1| ∧ |z.1| ≤ |a.1| ∧ |z.1| - r ≤ max 0 (|a.1| - r - q)) := by
  obtain ⟨β, b0, b1, rfl, hd⟩ := h
  have e1 : (partWay a (T, 0 + a.2) β).1 = a.1 + β * (T - a.1) := rfl
  have e2 : (partWay a (T, 0 + a.2) β).2 = a.2 := by rw [SevenOver.part_snd]; ring
  have e3 := abs_mix hs b0 b1
  rw [hT] at e3
  have hd : β = 1 ∨ q ≤ |β * (r - |a.1|)| := by
    refine hd.imp id fun hd => ?_
    unfold Six.Service.sqDist at hd
    rw [e2, e1] at hd
    have k : (T - a.1) ^ 2 = (r - |a.1|) ^ 2 := by
      have k1 : T ^ 2 = r ^ 2 := by rw [← hT, sq_abs]
      have k2 : |a.1| ^ 2 = a.1 ^ 2 := sq_abs _
      have k3 : r * |a.1| = a.1 * T := by rw [← hT, ← abs_mul, mul_comm T, abs_of_nonneg hs]
      nlinarith
    refine le_abs_self q |>.trans (sq_le_sq.1 ?_)
    rw [mul_pow, ← k]
    refine hd.trans (le_of_eq ?_)
    ring
  rw [e1, e2, e3]
  refine ⟨rfl, (side_mix hs b0 b1).2, fun h => ?_, fun h => ?_⟩
  · have p1 := mul_nonneg b0 (sub_nonneg.2 h)
    have p2 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h)
    refine ⟨by linarith, by linarith, ?_⟩
    rcases hd with rfl | hd
    · exact le_max_of_le_left (by linarith)
    · rw [abs_of_nonneg p1] at hd
      exact le_max_of_le_right (by linarith)
  · have p1 := mul_nonneg b0 (sub_nonneg.2 h)
    have p2 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 h)
    refine ⟨by linarith, by linarith, ?_⟩
    rcases hd with rfl | hd
    · exact le_max_of_le_left (by linarith)
    · rw [abs_of_nonpos (by linarith)] at hd
      exact le_max_of_le_right (by linarith)

/-- The outward place at distance `r` for a robot that is off the middle base. -/
theorem out_place {σ u r : ℝ} (hu : u ≠ 0) (hr : 0 ≤ r) : 0 ≤ u * (0 + outward σ 0 u * r) ∧ |0 + outward σ 0 u * r| = r := by
  have e : outward σ 0 u = Real.sign u := by unfold outward; rw [ite_eq_left rfl, ite_eq_right hu]
  rw [e, zero_add]
  rcases lt_or_gt_of_ne hu with h | h
  · rw [Real.sign_of_neg h]
    exact ⟨by nlinarith, by rw [neg_one_mul, abs_neg, abs_of_nonneg hr]⟩
  · rw [Real.sign_of_pos h, one_mul]
    exact ⟨mul_nonneg h.le hr, abs_of_nonneg hr⟩

/-- **The destinations of a break**, for odd `n` and a leader off its base; `W` is the least height of a follower. -/
theorem break_dest {col : Fin n → Fin m} {σ : ℝ} {i : Fin n} {Q : GridView m} {s : ℝ × ℝ} (ho : Odd n) (hn : 5 ≤ n)
    (hc : Cells x e) (hu : (x i).1 ≠ 0) (hW : ¬ ∃ h, WaitX x h)
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : BreakMove σ n (palette col).card Q 0 (x i).1 s) (hi : Leads x 0 i) :
    ∃ W, (∃ f, Inner n (x f).1 ∧ (x f).2 = W) ∧ (∀ f, Inner n (x f).1 → W ≤ (x f).2) ∧
      ((|(x i).1| ≤ 2 / 5 ∧ W + 1 / 10 < (x i).2 ∧ ∃ T, 0 ≤ (x i).1 * T ∧ |T| = 1 / 2 ∧ s = (T, 0)) ∨
       ((x i).2 + 2 * ((palette col).card : ℝ) + 2 ≤ W ∧ ∃ T, 0 ≤ (x i).1 * T ∧ |T| = 2 / 5 ∧ s = (T, 0)) ∨
       (|(x i).1| ≠ 2 / 5 ∧ W < (x i).2 + 2 * ((palette col).card : ℝ) + 2 ∧
         s = ((x i).1, W - 2 * ((palette col).card : ℝ) - 2 - (x i).2))) := by
  obtain ⟨w, ⟨⟨q, hq, hf, hw⟩, hmin⟩, hB⟩ := hs
  obtain ⟨h1, h2⟩ := tidy_inner hn hq hf
  obtain ⟨j, -, rfl⟩ := (hQ q).1 h1
  have hw : (x j).2 - (x i).2 = w := hw
  have low : ∀ f, Inner n (x f).1 → w + (x i).2 ≤ (x f).2 := fun f hf => by
    have hne : f ≠ i := fun e => (e ▸ hf) 0 hi.1 hi.2
    have hm : (((x f).1, (x f).2 - (x i).2), col f) ∈ tidy n Q := by
      refine Finset.mem_image.2 ⟨_, hQ.mem hne, Prod.ext ?_ rfl⟩
      show snap n ((x f).1, (x f).2 - (x i).2) = _
      unfold snap
      refine ite_eq_right fun hh => ?_
      have := hh.1
      unfold home at this
      rw [ite_eq_left ho] at this
      exact hf 0 hi.1 this
    have : w ≤ (x f).2 - (x i).2 := hmin _ hm fun b hb hN => hf b hb (wide_of_near hN)
    linarith
  refine ⟨w + (x i).2, ⟨j, h2, by linarith⟩, low, ?_⟩
  have half : ∃ T, 0 ≤ (x i).1 * T ∧ |T| = 1 / 2 ∧ (0 + outward σ 0 (x i).1 / 2, (0 : ℝ)) = (T, 0) := by
    obtain ⟨a, a'⟩ := out_place (σ := σ) (r := 1 / 2) hu (by norm_num)
    exact ⟨_, a, a', by rw [div_eq_mul_one_div]⟩
  unfold BreakAt at hB
  rw [offs_mid] at hB
  rcases hB with ⟨h0, ⟨⟨l, -, b', hb', hne, -⟩, -⟩ | ⟨-, ⟨h3, -⟩ | ⟨h3, rfl⟩⟩⟩ | ⟨h0, ⟨h3, rfl⟩ | ⟨h3, ⟨h4, rfl⟩ | ⟨h4, rfl⟩⟩⟩
  · exact absurd ((base_odd ho).1 hb') hne
  · refine absurd ⟨(x i).2, fun b l hl => ?_, fun f hf => by linarith [low f hf]⟩ hW
    obtain rfl := (base_odd ho).1 hl.1
    rw [lead_one hn hc hl hi, offs_mid]
    exact ⟨h0, rfl⟩
  · exact .inl ⟨h0.le, by linarith, half⟩
  · refine .inr (.inl ⟨by linarith, ?_⟩)
    obtain ⟨a, a'⟩ := out_place (σ := σ) (r := 2 / 5) hu (by norm_num)
    exact ⟨_, a, a', rfl⟩
  · exact .inl ⟨h4.1.le, by linarith [h4.2], half⟩
  · exact .inr (.inr ⟨h0, by linarith, Prod.ext rfl (by show w - _ - _ = _; ring)⟩)

/-- **The destinations of the leader out of reach**; `W` is the least height of a follower. -/
theorem out_dest {col : Fin n → Fin m} {σ : ℝ} {i : Fin n} {Q : GridView m} {s : ℝ × ℝ} (ho : Odd n) (hn : 5 ≤ n)
    (hc : Cells x e) (h : Out x ρ) (hW : ¬ ∃ h, WaitX x h)
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) (hi : Leads x 0 i) :
    ∃ W, (∃ f, Inner n (x f).1 ∧ (x f).2 = W) ∧ (∀ f, Inner n (x f).1 → W ≤ (x f).2) ∧
      ((|(x i).1| ≤ 2 / 5 ∧ W + 1 / 10 < (x i).2 ∧ ∃ T, 0 ≤ (x i).1 * T ∧ |T| = 1 / 2 ∧ s = (T, 0)) ∨
       ((x i).2 + 2 * ((palette col).card : ℝ) + 2 ≤ W ∧ ∃ T, 0 ≤ (x i).1 * T ∧ |T| = 2 / 5 ∧ s = (T, 0)) ∨
       (|(x i).1| ≠ 2 / 5 ∧ W < (x i).2 + 2 * ((palette col).card : ℝ) + 2 ∧
         s = ((x i).1, W - 2 * ((palette col).card : ℝ) - 2 - (x i).2))) :=
  break_dest ho hn hc (h.lead i hi).1 hW hQ (out_leader ho hn hc h hW hQ hs hi) hi

/-- The pending move of the leader from `a` to `z`: down; or out, while a follower is more than `1/10` below; or sideways to
`2/5`, deep below the row. -/
def Mode (κ : ℕ) (x : Fin n → ℝ × ℝ) (ρ : ℝ) (a z : ℝ × ℝ) : Prop :=
  (z.1 = a.1 ∧ |a.1| ≠ 2 / 5 ∧ z.2 ≤ a.2) ∨
  (z.2 = a.2 ∧ 0 ≤ a.1 * z.1 ∧ |a.1| ≤ |z.1| ∧ ∃ f, Inner n (x f).1 ∧ (x f).2 + 1 / 10 < a.2) ∨
  (z.2 = a.2 ∧ a.2 ≤ ρ - 2 * κ - 2 ∧ 0 ≤ a.1 * z.1 ∧
    ((|a.1| ≤ |z.1| ∧ |z.1| ≤ 2 / 5) ∨ (2 / 5 ≤ |z.1| ∧ |z.1| ≤ |a.1|)))

/-- **The leader is on its way** to a settled break: it is out of reach of the row `ρ`; followers only fall, not below
`ρ - κ - 1/2`; two followers rest on `ρ`. -/
structure Way (κ : ℕ) (x y : Fin n → ℝ × ℝ) (ρ : ℝ) : Prop where
  lead : ∀ l, Leads x 0 l → ((x l).1 ≠ 0 ∧ (x l).2 ≤ ρ ∧ 1 / 9 < (x l).1 ^ 2 + ((x l).2 - ρ) ^ 2) ∧
    (ρ - 3 * κ - 5 / 2 ≤ (x l).2 ∧ ρ - 3 * κ - 5 / 2 ≤ (y l).2) ∧ Mode κ x ρ (x l) (y l)
  two : ∃ f f', f ≠ f' ∧ (Inner n (x f).1 ∧ (x f).2 = ρ ∧ (y f).2 = ρ) ∧ Inner n (x f').1 ∧ (x f').2 = ρ ∧ (y f').2 = ρ
  foll : ∀ f, Inner n (x f).1 → (x f).2 ≤ ρ ∧ (y f).2 ≤ (x f).2 ∧ ρ - κ - 1 / 2 ≤ (y f).2

variable {y y' x' : Fin n → ℝ × ℝ} {κ : ℕ}

theorem Way.out (h : Way κ x y ρ) : Out x ρ :=
  ⟨fun l hl => (h.lead l hl).1, by
    obtain ⟨f, f', hne, ⟨a, a1, -⟩, b, b1, -⟩ := h.two
    exact ⟨f, f', hne, ⟨a, a1⟩, b, b1⟩⟩

/-- **On the way a complete break is a settled one.** -/
theorem Way.settled (ho : Odd n) (h : Way κ x y ρ) (hW : ∃ h, WaitX x h) : Settled x y := by
  obtain ⟨k, h1, h2⟩ := hW
  intro b l hl
  obtain ⟨a, a'⟩ := h1 b l hl
  obtain rfl := (base_odd ho).1 hl.1
  obtain ⟨-, -, hM⟩ := h.lead l hl
  unfold Waits
  rw [offs_mid] at a ⊢
  rw [offs_mid]
  have h0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  rcases hM with ⟨-, c, -⟩ | ⟨-, -, -, f, hf, c⟩ | ⟨-, c, -, c1⟩
  · exact absurd a c
  · linarith [h2 f hf]
  · refine ⟨⟨a, ?_⟩, fun f hf => ?_⟩
    · rcases c1 with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;> linarith
    · obtain ⟨d1, d2, d3⟩ := h.foll f hf
      constructor <;> linarith

/-- A move keeps the way. -/
theorem way_move (_ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hc' : Cells x' e) (h : Way κ x y ρ) {i : Fin n} {β : ℝ}
    (b0 : 0 ≤ β) (b1 : β ≤ 1) (hi : x' i = partWay (x i) (y i) β) (hne : ∀ j, j ≠ i → x' j = x j) : Way κ x' y ρ := by
  have fol : ∀ f, Inner n (x f).1 → (x' f).2 ≤ (x f).2 ∧ (y f).2 ≤ (x' f).2 := fun f hf => by
    obtain ⟨a, a1, -⟩ := h.foll f hf
    by_cases hj : f = i
    · subst hj
      rw [hi, SevenOver.part_snd]
      constructor <;> nlinarith [mul_nonneg b0 (sub_nonneg.2 a1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a1)]
    · rw [hne f hj]; exact ⟨le_rfl, a1⟩
  refine ⟨fun l hl => ?_, ?_, fun f hf => ?_⟩
  · have hl := same_lead hn hc' hc hl
    obtain ⟨⟨a, a1, a2⟩, ⟨a3, a4⟩, hM⟩ := h.lead l hl
    by_cases hj : l = i
    · subst hj
      have e1 : (x' l).1 = (x l).1 + β * ((y l).1 - (x l).1) := by rw [hi, SevenOver.part_fst]
      have e2 : (x' l).2 = (x l).2 + β * ((y l).2 - (x l).2) := by rw [hi, SevenOver.part_snd]
      have hpos : 0 < |(x l).1| := abs_pos.2 a
      rcases hM with ⟨c, c1, c2⟩ | ⟨c, c1, c2, f, hf, c3⟩ | ⟨c, c1, c2, c3⟩
      · have p1 := mul_nonneg b0 (sub_nonneg.2 c2)
        have p2 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 c2)
        rw [c, sub_self, mul_zero, add_zero] at e1
        have k1 : (x' l).2 ≤ (x l).2 := by rw [e2]; linarith
        have k2 : (y l).2 ≤ (x' l).2 := by rw [e2]; linarith
        refine ⟨⟨by rw [e1]; exact a, k1.trans a1, ?_⟩, ⟨a4.trans k2, a4⟩, .inl ⟨by rw [e1]; exact c, by rw [e1]; exact c1, k2⟩⟩
        rw [e1]
        nlinarith
      · rw [c, sub_self, mul_zero, add_zero] at e2
        have e3 : |(x' l).1| = |(x l).1| + β * (|(y l).1| - |(x l).1|) := by rw [e1]; exact abs_mix c1 b0 b1
        have p1 := mul_nonneg b0 (sub_nonneg.2 c2)
        have p2 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 c2)
        have k1 : |(x l).1| ≤ |(x' l).1| := by linarith
        refine ⟨⟨abs_pos.1 (hpos.trans_le k1), by rw [e2]; exact a1, ?_⟩, ⟨by rw [e2]; exact a3, a4⟩,
          .inr (.inl ⟨by rw [e2]; exact c, by rw [e1]; exact (side_mix c1 b0 b1).1, by linarith, f,
            same_inner hn hc hc' hf, by rw [e2]; linarith [(fol f hf).1]⟩)⟩
        rw [e2]
        have := sq_le_sq.2 k1
        linarith
      · rw [c, sub_self, mul_zero, add_zero] at e2
        have h0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
        have e3 : |(x' l).1| = |(x l).1| + β * (|(y l).1| - |(x l).1|) := by rw [e1]; exact abs_mix c2 b0 b1
        refine ⟨⟨abs_pos.1 ?_, by rw [e2]; exact a1, by rw [e2]; nlinarith [sq_nonneg (x' l).1]⟩, ⟨by rw [e2]; exact a3, a4⟩,
          .inr (.inr ⟨by rw [e2]; exact c, by rw [e2]; exact c1, by rw [e1]; exact (side_mix c2 b0 b1).1, ?_⟩)⟩
        · rw [e3]
          rcases c3 with ⟨c3, -⟩ | ⟨c3, c4⟩
          · linarith [mul_nonneg b0 (sub_nonneg.2 c3)]
          · linarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 c4)]
        · rw [e3]
          rcases c3 with ⟨c3, c4⟩ | ⟨c3, c4⟩
          · exact .inl ⟨by linarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 c3)], c4⟩
          · exact .inr ⟨c3, by linarith [mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 c4)]⟩
    · rw [hne l hj]
      refine ⟨⟨a, a1, a2⟩, ⟨a3, a4⟩, hM.imp id (Or.imp ?_ id)⟩
      rintro ⟨c, c1, c2, f, hf, c3⟩
      exact ⟨c, c1, c2, f, same_inner hn hc hc' hf, by linarith [(fol f hf).1]⟩
  · obtain ⟨f, f', hff, ⟨a, a1, a2⟩, b, b2, b3⟩ := h.two
    have k := fol f a
    have k' := fol f' b
    exact ⟨f, f', hff, ⟨same_inner hn hc hc' a, by linarith, a2⟩, same_inner hn hc hc' b, by linarith, b3⟩
  · have hf := same_inner hn hc' hc hf
    obtain ⟨a, a1, a2⟩ := h.foll f hf
    obtain ⟨k, k'⟩ := fol f hf
    exact ⟨k.trans a, k', a2⟩

/-- A *Look* keeps the way, if the break is not complete. -/
theorem way_look {q : ℝ} (hq : 0 ≤ q) (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) {col : Fin n → Fin m}
    (h : Way (palette col).card x y ρ) (hW : ¬ ∃ h, WaitX x h) {σ : ℝ} {i : Fin n} {Q : GridView m} {s : ℝ × ℝ}
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s)
    (hT : SevenOver.Toward q (x i) (y' i) s) (hne : ∀ j, j ≠ i → y' j = y j) : Way (palette col).card x y' ρ := by
  have stay : Inner n (x i).1 → (y' i).2 = (x i).2 := fun hi => by
    rw [out_follower ho hn hc h.out hW hQ hs hi] at hT
    obtain ⟨-, c2, c3, -⟩ := SevenOver.Toward.vert (k := (x i).2) hq (by rwa [sub_self]) le_rfl
    exact le_antisymm c3 c2
  refine ⟨fun l hl => ?_, ?_, fun f hf => ?_⟩
  · obtain ⟨a, ⟨a3, a4⟩, hM⟩ := h.lead l hl
    by_cases hj : l = i
    · subst hj
      obtain ⟨W, ⟨f, hf, e1⟩, -, hd⟩ := out_dest ho hn hc h.out hW hQ hs hl
      obtain ⟨f1, f2, f3⟩ := h.foll f hf
      refine ⟨a, ?_⟩
      rcases hd with ⟨d, d1, T, t1, t2, rfl⟩ | ⟨d, T, t1, t2, rfl⟩ | ⟨d, d1, rfl⟩
      · obtain ⟨g1, g2, g3, -⟩ := toward_side hq hT t1 t2
        exact ⟨⟨a3, by rw [g1]; exact a3⟩, .inr (.inl ⟨g1, g2, (g3 (by linarith)).1, f, hf, by linarith⟩)⟩
      · obtain ⟨g1, g2, g3, g4⟩ := toward_side hq hT t1 t2
        refine ⟨⟨a3, by rw [g1]; exact a3⟩, .inr (.inr ⟨g1, by linarith, g2, ?_⟩)⟩
        rcases le_total |(x l).1| (2 / 5) with k | k
        · exact .inl ⟨(g3 k).1, (g3 k).2.1⟩
        · exact .inr ⟨(g4 k).1, (g4 k).2.1⟩
      · obtain ⟨g1, g2, g3, -⟩ := hT.vert hq (by linarith)
        exact ⟨⟨a3, by linarith⟩, .inl ⟨g1, d, g3⟩⟩
    · rw [hne l hj]; exact ⟨a, ⟨a3, a4⟩, hM⟩
  · obtain ⟨f, f', hff, ⟨a, a1, a2⟩, b, b2, b3⟩ := h.two
    have key : ∀ g, Inner n (x g).1 → (x g).2 = ρ → (y g).2 = ρ → (y' g).2 = ρ := fun g h1 h2 h3 => by
      by_cases hj : g = i
      · subst hj; rw [stay h1, h2]
      · rw [hne g hj, h3]
    exact ⟨f, f', hff, ⟨a, a1, key f a a1 a2⟩, b, b2, key f' b b2 b3⟩
  · obtain ⟨a, a1, a2⟩ := h.foll f hf
    by_cases hj : f = i
    · subst hj; rw [stay hf]; exact ⟨a, le_rfl, by linarith⟩
    · rw [hne f hj]; exact ⟨a, a1, a2⟩

/-! ## Inside the disc of the signals -/

/-- For odd `n` there are two followers other than `g`. -/
theorem two_other (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (g : Fin n) :
    ∃ f f', f ≠ f' ∧ f ≠ g ∧ f' ≠ g ∧ Inner n (x f).1 ∧ Inner n (x f').1 := by
  have inn : ∀ k : Fin n, 2 * (k : ℕ) + 1 ≠ n → Inner n (x (e.symm k)).1 := fun k hk => by
    refine (inner_iff hn hc).2 fun hb => hk ?_
    rw [Equiv.apply_symm_apply] at hb
    have h1 := (base_odd ho).1 hb
    have h2 : half n = ((n : ℝ) - 1) / 2 := rfl
    rw [h2] at h1
    have : 2 * ((k : ℕ) : ℝ) + 1 = n := by linarith
    exact_mod_cast this
  have a := inn ⟨0, by omega⟩ (by simp only; omega)
  have b := inn ⟨1, by omega⟩ (by simp only; omega)
  have d := inn ⟨n - 1, by omega⟩ (by simp only; omega)
  have ne : ∀ {k k' : Fin n}, (k : ℕ) ≠ k' → e.symm k ≠ e.symm k' := fun h h' => h (congrArg _ (e.symm.injective h'))
  have n1 := ne (k := ⟨0, by omega⟩) (k' := ⟨1, by omega⟩) (by simp only; omega)
  have n2 := ne (k := ⟨0, by omega⟩) (k' := ⟨n - 1, by omega⟩) (by simp only; omega)
  have n3 := ne (k := ⟨1, by omega⟩) (k' := ⟨n - 1, by omega⟩) (by simp only; omega)
  by_cases h1 : e.symm ⟨0, by omega⟩ = g
  · exact ⟨_, _, n3, fun h => n1 (h1.trans h.symm), fun h => n2 (h1.trans h.symm), b, d⟩
  · by_cases h2 : e.symm ⟨1, by omega⟩ = g
    · exact ⟨_, _, n2, h1, fun h => n3 (h2.trans h.symm), a, d⟩
    · exact ⟨_, _, n1, h1, h2, a, b⟩

/-- A signal point for a follower, for the middle base: on the circle, below `Ξ`, not on the base column. -/
theorem sig_circle (ho : Odd n) {u : ℝ} (hu : OnCol n u) (hf : Foll n u) {κ k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ κ) (Ξ : ℝ) :
    (sig n κ 0 Ξ u k).1 ^ 2 + ((sig n κ 0 Ξ u k).2 - Ξ) ^ 2 = 1 / 9 ∧ (sig n κ 0 Ξ u k).2 < Ξ ∧
      (sig n κ 0 Ξ u k).1 ≠ 0 := by
  obtain ⟨s, a, d, hs, ha, hd, had, -, h⟩ := sig_form ((base_odd ho).2 rfl) hu (by show 0 ≤ u * 0; rw [mul_zero]) hf h1 h2
  rw [h Ξ]
  have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  refine ⟨by show (0 + s * a) ^ 2 + (Ξ - d - Ξ) ^ 2 = _; nlinarith, by show Ξ - d < Ξ; linarith, ?_⟩
  show 0 + s * a ≠ 0
  rcases hs with rfl | rfl <;> intro h <;> linarith

/-- One signal point is for one follower and one rank. -/
theorem sig_one (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) {f g : Fin n} (hf : Inner n (x f).1) (hg : Inner n (x g).1)
    {κ k k' : ℕ} {Ξ Ξ' : ℝ} (h1 : 1 ≤ k) (h2 : k ≤ κ) (h1' : 1 ≤ k') (h2' : k' ≤ κ)
    (h : sig n κ 0 Ξ (x f).1 k = sig n κ 0 Ξ' (x g).1 k') : f = g ∧ k = k' ∧ Ξ = Ξ' := by
  have foll : ∀ {u : ℝ}, Inner n u → Foll n u := fun hu b hb hN => hu b hb (wide_of_near hN)
  have col : ∀ {g}, Inner n (x g).1 → OnCol n (x g).1 := fun {g} hg => ⟨e g, (e g).isLt, inner_at hn hc hg⟩
  have own : ∀ u : ℝ, Own 0 u := fun u => by show 0 ≤ u * 0; rw [mul_zero]
  have hb : Base n 0 := (base_odd ho).2 rfl
  obtain ⟨i, s, hi, hin, hs1, e1⟩ := col_offset hb (col hf) (own _) (foll hf)
  obtain ⟨i', s', hi', hin', hs1', e1'⟩ := col_offset hb (col hg) (own _) (foll hg)
  rw [e1, e1'] at h
  obtain ⟨a, rfl, rfl, b⟩ := p4_decode n κ 0 Ξ Ξ' i i' k k' s s' hi hi' hin hin' h1 h2 h1' h2' hs1 hs1' h
  refine ⟨?_, b, a⟩
  have h := e1.trans e1'.symm
  rw [inner_at hn hc hf, inner_at hn hc hg] at h
  have : ((e f : ℕ) : ℝ) = (e g : ℕ) := by linarith
  exact e.injective (Fin.ext (by exact_mod_cast this))

/-- **The leader is in the disc of the signals** of the row `ρ` on its way: every follower rests on `ρ`, or the leader is on
its signal point for some rank `k`, and it has a target between `ρ` and the row `k`. -/
structure In (κ : ℕ) (x y : Fin n → ℝ × ℝ) (ρ : ℝ) : Prop where
  lead : ∀ l, Leads x 0 l → (x l).1 ≠ 0 ∧ (x l).2 ≤ ρ ∧ (x l).1 ^ 2 + ((x l).2 - ρ) ^ 2 ≤ 1 / 9
  way : ∀ l, Leads x 0 l → (ρ - 3 * κ - 5 / 2 ≤ (x l).2 ∧ ρ - 3 * κ - 5 / 2 ≤ (y l).2) ∧ Mode κ x ρ (x l) (y l)
  foll : ∀ f, Inner n (x f).1 → ((x f).2 = ρ ∧ (y f).2 = ρ) ∨ (((x f).2 ≤ ρ ∧ (y f).2 ≤ (x f).2) ∧
    ∃ k, 1 ≤ k ∧ k ≤ κ ∧ row ρ k ≤ (y f).2 ∧ ∀ l, Leads x 0 l → x l = sig n κ 0 ρ (x f).1 k)

/-- Two followers rest. -/
theorem In.two (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : In κ x y ρ) :
    ∃ f f', f ≠ f' ∧ (Inner n (x f).1 ∧ (x f).2 = ρ ∧ (y f).2 = ρ) ∧ Inner n (x f').1 ∧ (x f').2 = ρ ∧ (y f').2 = ρ := by
  obtain ⟨b, l, hl⟩ := lead_ex hn hc
  obtain rfl := (base_odd ho).1 hl.1
  by_cases hg : ∃ g, Inner n (x g).1 ∧ ¬ ((x g).2 = ρ ∧ (y g).2 = ρ)
  · obtain ⟨g, hg, hr⟩ := hg
    obtain ⟨-, k, k1, k2, -, k3⟩ := (h.foll g hg).resolve_left hr
    obtain ⟨f, f', a, a1, a2, b1, b2⟩ := two_other ho hn hc g
    have key : ∀ f, f ≠ g → Inner n (x f).1 → (x f).2 = ρ ∧ (y f).2 = ρ := fun f hne hf => by
      by_contra hr'
      obtain ⟨-, k', k1', k2', -, k3'⟩ := (h.foll f hf).resolve_left hr'
      exact hne (sig_one ho hn hc hf hg k1' k2' k1 k2 ((k3' l hl).symm.trans (k3 l hl))).1
    exact ⟨f, f', a, ⟨b1, key f a1 b1⟩, b2, key f' a2 b2⟩
  · push Not at hg
    obtain ⟨f, f', a, -, -, b1, b2⟩ := two_other ho hn hc l
    exact ⟨f, f', a, ⟨b1, hg f b1⟩, b2, hg f' b2⟩

section views

variable {col : Fin n → Fin m} {σ : ℝ} {i : Fin n} {Q : GridView m} {s : ℝ × ℝ}

theorem no_home (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h0 : ∀ l, Leads x 0 l → (x l).1 ≠ 0 ∧ (x l).2 ≤ ρ)
    (hr : ∃ f, Inner n (x f).1 ∧ (x f).2 = ρ) : ¬ ∃ H, HomeX x H := by
  rintro ⟨H, h1, h2, -⟩
  obtain ⟨b, l, hl⟩ := lead_ex hn hc
  obtain rfl := (base_odd ho).1 hl.1
  obtain ⟨f, hf, e1⟩ := hr
  obtain ⟨a, a1⟩ := h0 l hl
  obtain ⟨⟨c1, -⟩, c2⟩ := h2 0 l hl
  have h0 : 0 < offs 0 (x l).1 := lt_of_le_of_ne c1 fun e => a (SevenOver.offs_zero e.symm)
  linarith [h1 f hf]

/-- **Destinations of a follower** while the leader is off its base column and not above the row, and another follower is on
the row: it stays, or the leader is on its signal point under `ρ`, and it goes down to the row of the signal. -/
theorem in_follower (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h0 : ∀ l, Leads x 0 l → (x l).1 ≠ 0 ∧ (x l).2 ≤ ρ)
    {g : Fin n} (hg : Inner n (x g).1) (hgi : g ≠ i) (hgρ : (x g).2 = ρ) (hW : ¬ ∃ h, WaitX x h)
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) (hi : Inner n (x i).1) :
    s = ((x i).1, 0) ∨ ∃ k, 1 ≤ k ∧ k ≤ (palette col).card ∧ s = ((x i).1, row ρ k - (x i).2) ∧ row ρ k ≤ (x i).2 ∧
      ∀ l, Leads x 0 l → x l = sig n (palette col).card 0 ρ (x i).1 k := by
  have hv := view_pts hQ
  have hb : Base n 0 := (base_odd ho).2 rfl
  obtain ⟨b, l, hl⟩ := lead_ex hn hc
  obtain rfl := (base_odd ho).1 hl.1
  obtain ⟨l0, l1⟩ := h0 l hl
  have hli : l ≠ i := fun e => hi 0 hb (e ▸ hl.2)
  rcases hs with ⟨⟨H, hH⟩, -⟩ | ⟨-, ⟨⟨h', hh⟩, -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hi', -⟩⟩⟩
  · exact absurd ⟨_, (homeAt_iff hv).1 hH⟩ (no_home ho hn hc h0 ⟨g, hg, hgρ⟩)
  · exact absurd ⟨_, (waitAt_iff hv).1 hh⟩ hW
  · rcases hs with ⟨-, ⟨-, ⟨-, ht⟩ | ⟨-, ht⟩⟩ | ⟨-, ⟨-, ht⟩ | ⟨ha, -⟩⟩⟩ | ⟨-, ht⟩
    · obtain ⟨b, hb', q, hq, hN, Ξ, k, ⟨e1, k1, k2, -, -, hgood⟩, r1, r2, rfl⟩ := ht
      obtain rfl := (base_odd ho).1 hb'
      have onc : OnCol n (x i).1 := ⟨e i, (e i).isLt, inner_at hn hc hi⟩
      have fi : Foll n (x i).1 := fun b hb hN => hi b hb (wide_of_near hN)
      obtain ⟨c1, c2, c3⟩ := sig_circle ho onc fi k1 k2 Ξ
      -- the robot that shows the signal is the leader
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨j, -, rfl⟩ := (hQ p).1 hp
      have e1 : snap n ((x j).1, (x j).2 - (x i).2) = sig n (palette col).card 0 Ξ (x i).1 k := e1
      have hN : Near (snap n ((x j).1, (x j).2 - (x i).2)).1 0 := hN
      have ex : ((x j).1, (x j).2 - (x i).2) = sig n (palette col).card 0 Ξ (x i).1 k ∧ Near (x j).1 0 := by
        unfold snap at e1 hN
        split_ifs at e1 hN with hh
        · exfalso
          apply c3
          rw [← e1]
          show home n (x j).1 = 0
          unfold home
          rw [ite_eq_left ho]
        · exact ⟨e1, hN⟩
      obtain rfl := lead_one hn hc (show Leads x 0 j from ⟨hb, wide_of_near ex.2⟩) hl
      have ex := ex.1
      have ex2 : (x j).2 - (x i).2 = (sig n (palette col).card 0 Ξ (x i).1 k).2 := congrArg Prod.snd ex
      -- the resting follower gives the height of the signal
      have hm : (((x g).1, (x g).2 - (x i).2), col g) ∈ tidy n Q := by
        refine Finset.mem_image.2 ⟨_, hQ.mem hgi, Prod.ext ?_ rfl⟩
        show snap n ((x g).1, (x g).2 - (x i).2) = _
        unfold snap
        refine ite_eq_right fun hh => ?_
        have := hh.1
        unfold home at this
        rw [ite_eq_left ho] at this
        exact hg 0 hb this
      have hne : ((x g).1, (x g).2 - (x i).2) ≠ ((x i).1, (0 : ℝ)) := fun h => by
        have h : (x g).1 = (x i).1 := (Prod.mk.injEq _ _ _ _ ▸ h).1
        rw [inner_at hn hc hg, inner_at hn hc hi] at h
        have : ((e g : ℕ) : ℝ) = (e i : ℕ) := by linarith
        exact hgi (e.injective (Fin.ext (by exact_mod_cast this)))
      have hΞ : ρ - (x i).2 = Ξ := by
        rcases hgood _ hm (fun b hb hN => hg b hb (wide_of_near hN)) (by show 0 ≤ _ * (0 : ℝ); rw [mul_zero]) hne with h | h
        · have h : (x g).2 - (x i).2 = Ξ := h
          rw [← hgρ]; exact h
        · exfalso
          have h : (x g).2 - (x i).2 = Ξ - ((rk (palette col) (col g) : ℕ) + 1 / 2) := h
          have h1 : (1 : ℝ) ≤ (rk (palette col) (col g) : ℕ) := by exact_mod_cast rk_pos (mem_palette col g)
          nlinarith [sq_nonneg (sig n (palette col).card 0 Ξ (x i).1 k).1]
      refine .inr ⟨k, k1, k2, Prod.ext rfl ?_, ?_, fun l' hl' => ?_⟩
      · show Ξ - _ = ρ - _ - _; rw [← hΞ]; ring
      · have r1 : Ξ - ((k : ℝ) + 1 / 2) ≤ 0 := r1
        show ρ - ((k : ℝ) + 1 / 2) ≤ _; linarith
      · rw [lead_one hn hc hl' hl]
        refine Prod.ext ((congrArg Prod.fst ex).trans rfl) ?_
        have : (sig n (palette col).card 0 Ξ (x i).1 k).2 - Ξ = (sig n (palette col).card 0 ρ (x i).1 k).2 - ρ := by
          unfold sig; ring
        linarith
    · exact .inl ht
    · exact .inl ht
    · exact absurd ⟨0, hb, _, hQ.mem hli, hl.2, l0⟩ ha
    · exact .inl ht
  · exact absurd hi hi'

/-- **What the leader does** while it is off its base column: its view is sound for some own colour, or it breaks. -/
theorem lead_cases (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h0 : ∀ l, Leads x 0 l → (x l).1 ≠ 0 ∧ (x l).2 ≤ ρ)
    (hr : ∃ f, Inner n (x f).1 ∧ (x f).2 = ρ) (hW : ¬ ∃ h, WaitX x h)
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) (hi : Leads x 0 i) :
    (∃ c ∈ palette col, Sound n (palette col) (insert (((x i).1, 0), c) Q)) ∨
      BreakMove σ n (palette col).card Q 0 (x i).1 s := by
  have hv := view_pts hQ
  rcases hs with ⟨⟨H, hH⟩, -⟩ | ⟨-, ⟨⟨h', hh⟩, -⟩ | ⟨-, ⟨hi', -⟩ | ⟨-, b, hb, -, hs⟩⟩⟩
  · exact absurd ⟨_, (homeAt_iff hv).1 hH⟩ (no_home ho hn hc h0 hr)
  · exact absurd ⟨_, (waitAt_iff hv).1 hh⟩ hW
  · exact absurd hi.2 (hi' 0 hi.1)
  · obtain rfl := (base_odd ho).1 hb
    rcases hs with ⟨h, -⟩ | ⟨-, h⟩
    · exact .inl h
    · exact .inr h

/-- **A sound view on the way is an orderly state**: the leader looks (so it rests) and finds the places sound for some own
colour. -/
theorem in_order (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h2 : ∃ i j, col i ≠ col j)
    (hcol : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hcy : Cells y e) (h : In (palette col).card x y ρ)
    (hQ : Sight (lower (x i).2 x) col i Q) (hi : Leads x 0 i) (hy : y i = x i)
    {c : Fin m} (hS : Sound n (palette col) (insert (((x i).1, 0), c) Q)) :
    Near (x i).1 0 ∧ InOrder col x y ρ := by
  have hb : Base n 0 := (base_odd ho).2 rfl
  have own : ∀ u : ℝ, Own 0 u := fun u => by show 0 ≤ u * 0; rw [mul_zero]
  have foll : ∀ {u : ℝ}, Inner n u → Foll n u := fun hu b hb hN => hu b hb (wide_of_near hN)
  have onc : ∀ {g}, Inner n (x g).1 → OnCol n (x g).1 := fun {g} hg => ⟨e g, (e g).isLt, inner_at hn hc hg⟩
  obtain ⟨u0, u1, u2⟩ := h.lead i hi
  obtain ⟨hnear, hS⟩ := hS
  have near : Near (x i).1 0 := (hnear 0 hb _ (Finset.mem_insert_self _ _) hi.2).1
  have inner : ∀ {j}, Foll n (x j).1 → Inner n (x j).1 := fun {j} hf => by
    rcases inner_or hn hc j with a | ⟨b, a⟩
    · exact a
    · obtain rfl := (base_odd ho).1 a.1
      rw [lead_one hn hc a hi] at hf
      exact absurd near (hf 0 hb)
  have mem : ∀ {j}, Inner n (x j).1 → (((x j).1, (x j).2 - (x i).2), col j) ∈ insert (((x i).1, (0 : ℝ)), c) Q := fun {j} hj =>
    Finset.mem_insert_of_mem (hQ.mem fun e => hj 0 hb (e ▸ hi.2))
  have back : ∀ q ∈ insert (((x i).1, (0 : ℝ)), c) Q, Foll n q.1.1 →
      ∃ j, Inner n (x j).1 ∧ q = (((x j).1, (x j).2 - (x i).2), col j) := fun q hq hf => by
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact absurd near (hf 0 hb)
    · obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
      exact ⟨j, inner hf, rfl⟩
  refine ⟨near, ?_⟩
  obtain ⟨f, f', hff, ⟨hf, f1, -⟩, hf', f1', -⟩ := h.two ho hn hc
  have k1 : ∀ j, (1 : ℝ) ≤ (rk (palette col) (col j) : ℕ) := fun j => by exact_mod_cast rk_pos (mem_palette col j)
  have shift : ∀ (Ξ v : ℝ) (k : ℕ), (sig n (palette col).card 0 Ξ v k).1 = (sig n (palette col).card 0 ρ v k).1 ∧
      (sig n (palette col).card 0 Ξ v k).2 - Ξ = (sig n (palette col).card 0 ρ v k).2 - ρ := fun Ξ v k =>
    ⟨rfl, by unfold sig; ring⟩
  have high : ∀ {Ξ}, Reach n (palette col) (insert (((x i).1, (0 : ℝ)), c) Q) 0 Ξ ((x i).1, 0) → Ξ ≤ 1 / 3 := by
    intro Ξ h
    have h : ((x i).1 - 0) ^ 2 + (0 - Ξ) ^ 2 ≤ 1 / 9 := reach_disc h
    nlinarith [sq_nonneg ((x i).1 - 0)]
  have off_row : ∀ {Ξ j}, Ξ ≤ 1 / 3 → (x j).2 = ρ →
      ¬ Right (palette col) Ξ (((x j).1, (x j).2 - (x i).2), col j) := by
    intro Ξ j h hj hr
    have hr : (x j).2 - (x i).2 = Ξ - ((rk (palette col) (col j) : ℕ) + 1 / 2) := hr
    linarith [k1 j]
  obtain ⟨Ξ, ⟨htwo, hs, hr⟩ | ⟨-, hr⟩⟩ := hS
  swap
  · exfalso
    rcases hr 0 hb _ (Finset.mem_insert_self _ _) hi.2 with ⟨-, h, -⟩ | h | ⟨h, -⟩ | ⟨hall, h | ⟨-, h, -⟩⟩
    · exact u0 h
    · exact u0 (congrArg Prod.fst h)
    · exact u0 h
    · exact off_row (high h) f1 (hall _ (mem hf) (foll hf))
    · exact u0 h
  have hR := hr 0 hb _ (Finset.mem_insert_self _ _) hi.2
  have hle := high hR
  have hΞ : Ξ = ρ - (x i).2 := by
    by_contra hne
    have down : ∀ j, Inner n (x j).1 → (x j).2 = ρ →
        ((x i).1, (0 : ℝ)) = sig n (palette col).card 0 Ξ (x j).1 (rk (palette col) (col j)) := by
      intro j hj hjρ
      rcases hs _ (mem hj) (foll hj) with (h | h) | ⟨b, hb', -, -, l', hl', hw', h⟩
      · have h : (x j).2 - (x i).2 = Ξ := h
        exact absurd (by rw [← h, hjρ]) hne
      · exact absurd h (off_row hle hjρ)
      · obtain rfl := (base_odd ho).1 hb'
        rcases Finset.mem_insert.1 hl' with rfl | hl'
        · exact h
        · obtain ⟨j', hj', rfl⟩ := (hQ l').1 hl'
          exact absurd (lead_one hn hc (show Leads x 0 j' from ⟨hb, hw'⟩) hi) hj'
    exact hff (sig_one ho hn hc hf hf' (rk_pos (mem_palette col f)) (rk_le _ _) (rk_pos (mem_palette col f'))
      (rk_le _ _) ((down f hf f1).symm.trans (down f' hf' f1'))).1
  -- the ray of the leader
  rcases hR with h | ⟨q, hq, hqf, -, ⟨s, s0, s1, e1, e2⟩, hclear⟩
  · exact absurd (congrArg Prod.fst h) u0
  obtain ⟨j, hj, rfl⟩ := back q hq hqf
  have e1 : (x i).1 - 0 = s * ((sig n (palette col).card 0 Ξ (x j).1 (rk (palette col) (col j))).1 - 0) := e1
  have e2 : 0 - Ξ = s * ((sig n (palette col).card 0 Ξ (x j).1 (rk (palette col) (col j))).2 - Ξ) := e2
  rw [(shift _ _ _).1] at e1
  rw [(shift _ _ _).2] at e2
  have ray : x i = onWay 0 ρ (signalFor col x 0 ρ j) s := by
    refine Prod.ext ?_ ?_
    · show (x i).1 = 0 + s * ((sig n (palette col).card 0 ρ (x j).1 (rk (palette col) (col j))).1 - 0); linarith
    · show (x i).2 = ρ + s * ((sig n (palette col).card 0 ρ (x j).1 (rk (palette col) (col j))).2 - ρ); linarith
  -- a follower that does not rest is the one of this ray
  have busy : ∀ g, Inner n (x g).1 → ¬ ((x g).2 = ρ ∧ (y g).2 = ρ) →
      rowOf col ρ g ≤ (y g).2 ∧ x i = signalFor col x 0 ρ g := by
    intro g hg hr
    obtain ⟨-, k, a1, a2, a3, a4⟩ := (h.foll g hg).resolve_left hr
    have a4 := a4 i hi
    obtain ⟨d1, -⟩ := sig_circle ho (onc hg) (foll hg) a1 a2 ρ
    obtain ⟨d2, -⟩ := sig_circle ho (onc hj) (foll hj) (rk_pos (mem_palette col j)) (rk_le _ (col j)) ρ
    have hs2 : s ^ 2 = 1 := by
      rw [← a4] at d1
      have k1 : (x i).1 = s * (sig n (palette col).card 0 ρ (x j).1 (rk (palette col) (col j))).1 := by linarith
      have k2 : (x i).2 - ρ = s * ((sig n (palette col).card 0 ρ (x j).1 (rk (palette col) (col j))).2 - ρ) := by linarith
      rw [k1, k2] at d1
      linear_combination 9 * d1 - 9 * s ^ 2 * d2
    have hs1 : s = 1 := by nlinarith
    rw [hs1, onWay_one] at ray
    obtain ⟨rfl, rfl, -⟩ := sig_one ho hn hc hg hj a1 a2 (rk_pos (mem_palette col j)) (rk_le _ _) (a4.symm.trans ray)
    exact ⟨a3, ray⟩
  have hx1 : ∀ g, Inner n (x g).1 → (y g).1 = (x g).1 := fun g hg => by
    rw [inner_at hn hc hg, inner_at hn hcy (same_inner hn hc hcy hg)]
  have hT : Team x col e := ⟨hn, fun j => by
    rcases inner_or hn hc j with a | ⟨b, a⟩
    · exact .inr ⟨(inner_iff hn hc).1 a, inner_at hn hc a⟩
    · obtain ⟨b1, b2⟩ := (lead_iff hn hc).1 a
      obtain rfl := (base_odd ho).1 b1
      refine .inl ⟨b2 ▸ b1, ?_⟩
      rw [← b2, lead_one hn hc a hi]; exact near, h2, hcol⟩
  have hord : OrdAt col x 0 ρ (x i) := by
    intro g hg hog s' s0' s1' hz
    obtain ⟨-, rfl⟩ := Five.ray_one hT hb hg hog (foll hj) (own _) s0' s1' s0 s1 (hz.symm.trans ray)
    intro f' hf' _ hlt
    have := hclear _ (mem (inner hf')) hf' (own _) hlt
    have this : (x f').2 - (x i).2 = Ξ - ((rk (palette col) (col f') : ℕ) + 1 / 2) := this
    show (x f').2 = ρ - ((rk (palette col) (col f') : ℕ) + 1 / 2)
    rw [hΞ] at this; linarith
  refine ⟨.inl ⟨⟨?_, fun g hg => ?_, fun b l hl => ?_⟩, fun b l hl => ?_⟩, fun b l hl _ hxb => ?_⟩
  · obtain ⟨q, hq, q', hq', a, a', hne⟩ := htwo
    obtain ⟨j, hj, rfl⟩ := back q hq a
    obtain ⟨j', hj', rfl⟩ := back q' hq' a'
    exact ⟨j, j', a, a', hne⟩
  · have hg := inner hg
    refine ⟨hx1 g hg, ?_⟩
    by_cases hr : (x g).2 = ρ ∧ (y g).2 = ρ
    · exact .inl ⟨Prod.ext (hx1 g hg) (hr.2.trans hr.1.symm), .inl hr.1⟩
    · obtain ⟨⟨a, a'⟩, -⟩ := (h.foll g hg).resolve_left hr
      obtain ⟨b1, b2⟩ := busy g hg hr
      exact .inr ⟨b1, a', a, 0, i, hi, own _, b2, hy⟩
  · obtain rfl := (base_odd ho).1 hl.1
    rw [lead_one hn hc hl hi]
    exact ⟨j, foll hj, own _, s, s, s0, s1, s0, s1, ray, hy.trans ray, fun h => absurd h (lt_irrefl _),
      fun h => absurd h (lt_irrefl _)⟩
  · obtain rfl := (base_odd ho).1 hl.1
    rw [lead_one hn hc hl hi, hy]
    exact ⟨hord, hord⟩
  · obtain rfl := (base_odd ho).1 hl.1
    rw [lead_one hn hc hl hi] at hxb
    exact absurd hxb u0

/-- **On a level row followers stay**, if the break is not complete. -/
theorem row_follower (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hr : ∀ j, (x j).2 = ρ) (hW : ¬ ∃ h, WaitX x h)
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) (hi : Inner n (x i).1) :
    s = ((x i).1, 0) := by
  have hv := view_pts hQ
  have hb : Base n 0 := (base_odd ho).2 rfl
  obtain ⟨b, l, hl⟩ := lead_ex hn hc
  obtain rfl := (base_odd ho).1 hl.1
  have foll : ∀ {u : ℝ}, Inner n u → Foll n u := fun hu b hb hN => hu b hb (wide_of_near hN)
  have onc : OnCol n (x i).1 := ⟨e i, (e i).isLt, inner_at hn hc hi⟩
  obtain ⟨g, -, -, hgi, -, hg, -⟩ := two_other ho hn hc i
  by_cases h0 : (x l).1 = 0
  swap
  · rcases in_follower ho hn hc (ρ := ρ) (fun l' hl' => by
      rw [lead_one hn hc hl' hl]; exact ⟨h0, (hr l).le⟩) hg hgi (hr g) hW hQ hs hi with h | ⟨k, k1, k2, -, -, h⟩
    · exact h
    · have := (sig_circle ho onc (foll hi) k1 k2 ρ).2.1
      rw [← h l hl, hr l] at this
      exact absurd this (lt_irrefl _)
  have hli : l ≠ i := fun e => hi 0 hb (e ▸ hl.2)
  rcases hs with ⟨⟨H, hH⟩, -⟩ | ⟨-, ⟨⟨h', hh⟩, -⟩ | ⟨-, ⟨-, hs⟩ | ⟨hi', -⟩⟩⟩
  · obtain ⟨-, -, b, l', hl', hne⟩ := (homeAt_iff hv).1 hH
    obtain rfl := (base_odd ho).1 hl'.1
    rw [lead_one hn hc hl' hl] at hne
    exact absurd h0 hne
  · exact absurd ⟨_, (waitAt_iff hv).1 hh⟩ hW
  · -- every robot of the tidy view is on the row, and a robot near the base is on it
    have flat : ∀ q ∈ tidy n Q, q.1.2 = 0 ∧ (Near q.1.1 0 → q.1.1 = 0) := by
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
      obtain ⟨j, -, rfl⟩ := (hQ p).1 hp
      have hz : (x j).2 - (x i).2 = 0 := by rw [hr j, hr i, sub_self]
      show (snap n ((x j).1, (x j).2 - (x i).2)).2 = 0 ∧
        (Near (snap n ((x j).1, (x j).2 - (x i).2)).1 0 → (snap n ((x j).1, (x j).2 - (x i).2)).1 = 0)
      unfold snap
      split_ifs with hh
      · refine ⟨hz, fun _ => ?_⟩
        show home n (x j).1 = 0
        unfold home; rw [ite_eq_left ho]
      · refine ⟨hz, fun hN => ?_⟩
        show (x j).1 = 0
        rw [lead_one hn hc (show Leads x 0 j from ⟨hb, wide_of_near hN⟩) hl]; exact h0
    rcases hs with ⟨-, ⟨-, ⟨-, ht⟩ | ⟨-, ht⟩⟩ | ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, c, hcK, Ξ, hR, hS⟩ | ⟨-, ht⟩⟩⟩⟩ | ⟨-, ht⟩
    · exfalso
      obtain ⟨b, hb', q, hq, hN, Ξ, k, ⟨e1, k1, k2, -⟩, -⟩ := ht
      obtain rfl := (base_odd ho).1 hb'
      apply (sig_circle ho onc (foll hi) k1 k2 Ξ).2.2
      rw [← e1]
      exact (flat q hq).2 hN
    · exact ht
    · exact ht
    · -- a reading: all followers have one colour in this view, so all are on their row
      obtain ⟨⟨⟨⟨q, hq, hqf, hqr⟩, hoff, -⟩, -⟩, -⟩ := hR
      have flat' : ∀ p ∈ insert (((x i).1, (0 : ℝ)), c) (tidy n Q), p.1.2 = 0 := fun p hp => by
        rcases Finset.mem_insert.1 hp with rfl | hp
        · rfl
        · exact (flat p hp).1
      have h1 := (hoff _ (Finset.mem_insert_self _ _) (foll hi)).1
      have h1 : |0 - (Ξ - ((rk (palette col) c : ℕ) + 1 / 2))| ≤ 1 / 4 := h1
      have hqr : q.1.2 = Ξ - ((rk (palette col) q.2 : ℕ) + 1 / 2) := hqr
      rw [flat' q hq] at hqr
      have hk : rk (palette col) q.2 = rk (palette col) c := by
        have h1 := abs_le.1 h1
        rcases lt_trichotomy (rk (palette col) q.2) (rk (palette col) c) with h | h | h
        · have : ((rk (palette col) q.2 : ℕ) : ℝ) + 1 ≤ (rk (palette col) c : ℕ) := by exact_mod_cast h
          linarith [h1.1, h1.2]
        · exact h
        · have : ((rk (palette col) c : ℕ) : ℝ) + 1 ≤ (rk (palette col) q.2 : ℕ) := by exact_mod_cast h
          linarith [h1.1, h1.2]
      have hrow : row Ξ (rk (palette col) c) = 0 := by rw [← hk]; exact hqr.symm
      rcases hS with ⟨-, ht⟩ | ⟨-, ⟨⟨⟨b, hb', -, l', hl', -, -, hne⟩, -⟩, -⟩ | ⟨-, ht⟩⟩
      · exact ht
      · exact absurd ((flat' l' hl').trans hrow.symm) hne
      · rw [ht, hrow]
    · exact ht
    · exact ht
  · exact absurd hi hi'

end views

/-- The pending move of a leader in the disc: it stays, or it gets farther from `(0, ρ)`. -/
theorem mode_move {a z : ℝ × ℝ} (ha : a.1 ≠ 0) (h1 : a.2 ≤ ρ) (hd : a.1 ^ 2 + (a.2 - ρ) ^ 2 ≤ 1 / 9) (hM : Mode κ x ρ a z)
    {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) : Mode κ x ρ (partWay a z β) z ∧ (partWay a z β).1 ≠ 0 ∧
      (partWay a z β).2 ≤ a.2 ∧ z.2 ≤ (partWay a z β).2 ∧
      (partWay a z β = a ∨ a.1 ^ 2 + (a.2 - ρ) ^ 2 < (partWay a z β).1 ^ 2 + ((partWay a z β).2 - ρ) ^ 2) := by
  have k0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have e1 : (partWay a z β).1 = a.1 + β * (z.1 - a.1) := rfl
  have e2 : (partWay a z β).2 = a.2 + β * (z.2 - a.2) := rfl
  generalize partWay a z β = p at e1 e2 ⊢
  rcases hM with ⟨c, c1, c2⟩ | ⟨c, c1, c2, f, hf, c3⟩ | ⟨c, c1, -⟩
  · have p1 := mul_nonneg b0 (sub_nonneg.2 c2)
    have p2 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 c2)
    rw [c, sub_self, mul_zero, add_zero] at e1
    have l1 : p.2 ≤ a.2 := by linarith
    have l2 : z.2 ≤ p.2 := by linarith
    refine ⟨.inl ⟨by rw [e1]; exact c, by rw [e1]; exact c1, l2⟩, by rw [e1]; exact ha, l1, l2, ?_⟩
    rcases l1.eq_or_lt with h | h
    · exact .inl (Prod.ext e1 h)
    · right; rw [e1]; nlinarith
  · rw [c, sub_self, mul_zero, add_zero] at e2
    have e3 : |p.1| = |a.1| + β * (|z.1| - |a.1|) := by rw [e1]; exact abs_mix c1 b0 b1
    have p1 := mul_nonneg b0 (sub_nonneg.2 c2)
    have p2 := mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 c2)
    have l1 : |a.1| ≤ |p.1| := by linarith
    obtain ⟨s1, s2⟩ := side_mix c1 b0 b1
    rw [← e1] at s1 s2
    refine ⟨.inr (.inl ⟨by rw [e2]; exact c, s1, by linarith, f, hf, by rw [e2]; exact c3⟩),
      abs_pos.1 ((abs_pos.2 ha).trans_le l1), e2.le, by rw [e2, c], ?_⟩
    rcases l1.eq_or_lt with h | h
    · left
      refine Prod.ext ?_ e2
      rcases abs_eq_abs.1 h with h | h
      · exact h.symm
      · exfalso
        have : 0 < a.1 ^ 2 := by positivity
        have : a.1 * p.1 = -(a.1 ^ 2) := by rw [show p.1 = -a.1 by linarith]; ring
        linarith
    · right; rw [e2]; have := sq_lt_sq.2 h; linarith
  · exfalso
    nlinarith [sq_nonneg a.1]

/-- **A move keeps the leader in the disc, or it is on its way.** -/
theorem in_move (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (hc' : Cells x' e) (h : In κ x y ρ) {i : Fin n} {β : ℝ}
    (b0 : 0 ≤ β) (b1 : β ≤ 1) (hi : x' i = partWay (x i) (y i) β) (hne : ∀ j, j ≠ i → x' j = x j) :
    In κ x' y ρ ∨ Way κ x' y ρ := by
  have hb : Base n 0 := (base_odd ho).2 rfl
  have k0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  rcases inner_or hn hc i with hin | ⟨b, hl⟩
  · -- a follower moves
    left
    have lne : ∀ l, Leads x 0 l → x' l = x l := fun l hl => hne l fun e => hin 0 hb (e ▸ hl.2)
    have low : ∀ f, Inner n (x f).1 → (x' f).2 ≤ (x f).2 ∧ (y f).2 ≤ (x' f).2 := fun f hf => by
      have a1 : (y f).2 ≤ (x f).2 := by
        rcases h.foll f hf with ⟨a, a'⟩ | ⟨⟨-, a⟩, -⟩
        · rw [a, a']
        · exact a
      by_cases hj : f = i
      · subst hj
        rw [hi, SevenOver.part_snd]
        constructor <;> nlinarith [mul_nonneg b0 (sub_nonneg.2 a1), mul_nonneg (sub_nonneg.2 b1) (sub_nonneg.2 a1)]
      · rw [hne f hj]; exact ⟨le_rfl, a1⟩
    refine ⟨fun l hl => ?_, fun l hl => ?_, fun f hf => ?_⟩
    · have hl := same_lead hn hc' hc hl
      rw [lne l hl]; exact h.lead l hl
    · have hl := same_lead hn hc' hc hl
      rw [lne l hl]
      obtain ⟨a, hM⟩ := h.way l hl
      refine ⟨a, hM.imp id (Or.imp ?_ id)⟩
      rintro ⟨c, c1, c2, f, hf, c3⟩
      exact ⟨c, c1, c2, f, same_inner hn hc hc' hf, by linarith [(low f hf).1]⟩
    · have hf0 := same_inner hn hc' hc hf
      obtain ⟨a, a'⟩ := low f hf0
      rcases h.foll f hf0 with ⟨d, d'⟩ | ⟨⟨d, d'⟩, k, k1, k2, k3, k4⟩
      · exact .inl ⟨by linarith, d'⟩
      · refine .inr ⟨⟨by linarith, a'⟩, k, k1, k2, k3, fun l hl => ?_⟩
        have hl := same_lead hn hc' hc hl
        rw [lne l hl, inner_at hn hc' hf, ← inner_at hn hc hf0]; exact k4 l hl
  · -- the leader moves
    obtain rfl := (base_odd ho).1 hl.1
    obtain ⟨u0, u1, u2⟩ := h.lead i hl
    obtain ⟨⟨a3, a4⟩, hM⟩ := h.way i hl
    obtain ⟨m1, m2, m3, m4, m5⟩ := mode_move u0 u1 u2 hM b0 b1
    rw [← hi] at m1 m2 m3 m4 m5
    have fne : ∀ f, Inner n (x f).1 → x' f = x f := fun f hf => hne f fun e => hf 0 hb (e ▸ hl.2)
    have md : Mode κ x' ρ (x' i) (y i) := by
      refine m1.imp id (Or.imp ?_ id)
      rintro ⟨c, c1, c2, f, hf, c3⟩
      exact ⟨c, c1, c2, f, by rw [fne f hf]; exact hf, by rw [fne f hf]; exact c3⟩
    by_cases heq : x' i = x i
    · left
      have : x' = x := funext fun j => by
        by_cases hj : j = i
        · rw [hj, heq]
        · exact hne j hj
      rw [this]; exact h
    have hlt := m5.resolve_left heq
    have one : ∀ l, Leads x' 0 l → l = i := fun l hl' => lead_one hn hc (same_lead hn hc' hc hl') hl
    by_cases hdisc : (x' i).1 ^ 2 + ((x' i).2 - ρ) ^ 2 ≤ 1 / 9
    · left
      refine ⟨fun l hl' => ?_, fun l hl' => ?_, fun f hf => ?_⟩
      · rw [one l hl']; exact ⟨m2, m3.trans u1, hdisc⟩
      · rw [one l hl']; exact ⟨⟨a4.trans m4, a4⟩, md⟩
      · have hf0 := same_inner hn hc' hc hf
        rw [fne f hf0]
        rcases h.foll f hf0 with d | ⟨-, k, k1, k2, -, k4⟩
        · exact .inl d
        · exfalso
          have := (sig_circle ho ⟨e f, (e f).isLt, inner_at hn hc hf0⟩ (fun b hb hN => hf0 b hb (wide_of_near hN)) k1 k2 ρ).1
          rw [← k4 i hl] at this
          linarith
    · right
      refine ⟨fun l hl' => ?_, ?_, fun f hf => ?_⟩
      · rw [one l hl']; exact ⟨⟨m2, m3.trans u1, not_le.1 hdisc⟩, ⟨a4.trans m4, a4⟩, md⟩
      · obtain ⟨f, f', hff, ⟨a, a1⟩, b, b2⟩ := h.two ho hn hc
        refine ⟨f, f', hff, ?_, ?_⟩
        · rw [fne f a]; exact ⟨a, a1⟩
        · rw [fne f' b]; exact ⟨b, b2⟩
      · have hf0 := same_inner hn hc' hc hf
        rw [fne f hf0]
        rcases h.foll f hf0 with ⟨d, d'⟩ | ⟨⟨d, d'⟩, k, k1, k2, k3, -⟩
        · exact ⟨d.le, by rw [d, d'], by rw [d']; linarith⟩
        · refine ⟨d, d', le_trans ?_ k3⟩
          have : (k : ℝ) ≤ κ := by exact_mod_cast k2
          show ρ - κ - 1 / 2 ≤ ρ - ((k : ℝ) + 1 / 2); linarith

/-- In the disc the break is not complete. -/
theorem In.not_wait (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) (h : In κ x y ρ) : ¬ ∃ k, WaitX x k := by
  rintro ⟨k, h1, -⟩
  obtain ⟨b, l, hl⟩ := lead_ex hn hc
  obtain rfl := (base_odd ho).1 hl.1
  have a := (h1 0 l hl).1
  rw [offs_mid] at a
  obtain ⟨-, -, a2⟩ := h.lead l hl
  rw [← sq_abs, a] at a2
  nlinarith [sq_nonneg ((x l).2 - ρ)]

/-- **A *Look* keeps the leader in the disc**, if a view of the leader is not sound. -/
theorem in_look {q : ℝ} (hq : 0 ≤ q) (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e) {col : Fin n → Fin m}
    (h : In (palette col).card x y ρ) {σ : ℝ} {i : Fin n} {Q : GridView m} {s : ℝ × ℝ}
    (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s)
    (hT : SevenOver.Toward q (x i) (y' i) s) (hne : ∀ j, j ≠ i → y' j = y j)
    (hno : Leads x 0 i → ¬ ∃ c, Sound n (palette col) (insert (((x i).1, 0), c) Q)) :
    In (palette col).card x y' ρ ∧ (Leads x 0 i →
      (|(x i).1| + min q (1 / 10) ≤ |(y' i).1| ∧ (y' i).2 = (x i).2) ∨
      ((y' i).1 = (x i).1 ∧ ((y' i).2 ≤ ρ - 2 ∨ (y' i).2 ≤ (x i).2 - q))) := by
  have hb : Base n 0 := (base_odd ho).2 rfl
  have hW := h.not_wait ho hn hc
  have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
  obtain ⟨g, g', hgg, ⟨hg, g1, -⟩, hg', g1', -⟩ := h.two ho hn hc
  have h0 : ∀ l, Leads x 0 l → (x l).1 ≠ 0 ∧ (x l).2 ≤ ρ := fun l hl => ⟨(h.lead l hl).1, (h.lead l hl).2.1⟩
  rcases inner_or hn hc i with hin | ⟨b, hl⟩
  · refine ⟨⟨h.lead, fun l hl => ?_, fun f hf => ?_⟩, fun hl => absurd hl.2 (hin 0 hb)⟩
    · rw [hne l fun e => hin 0 hb (e ▸ hl.2)]; exact h.way l hl
    by_cases hj : f = i
    swap
    · rw [hne f hj]; exact h.foll f hf
    subst hj
    have hd : s = ((x f).1, 0) ∨ ∃ k, 1 ≤ k ∧ k ≤ (palette col).card ∧ s = ((x f).1, row ρ k - (x f).2) ∧
        row ρ k ≤ (x f).2 ∧ ∀ l, Leads x 0 l → x l = sig n (palette col).card 0 ρ (x f).1 k := by
      by_cases hgf : g = f
      · exact in_follower ho hn hc h0 hg' (fun e => hgg (hgf.trans e.symm)) g1' hW hQ hs hf
      · exact in_follower ho hn hc h0 hg hgf g1 hW hQ hs hf
    rcases hd with rfl | ⟨k, k1, k2, rfl, k3, k4⟩
    · obtain ⟨-, c2, c3, -⟩ := SevenOver.Toward.vert (k := (x f).2) hq (by rwa [sub_self]) le_rfl
      have c := le_antisymm c3 c2
      rcases h.foll f hf with ⟨d, -⟩ | ⟨⟨d, d'⟩, k, k1, k2, k3, k4⟩
      · exact .inl ⟨d, c.trans d⟩
      · exact .inr ⟨⟨d, c3⟩, k, k1, k2, by linarith, k4⟩
    · obtain ⟨-, c2, c3, -⟩ := hT.vert hq k3
      have : (x f).2 ≤ ρ := by
        rcases h.foll f hf with ⟨d, -⟩ | ⟨⟨d, -⟩, -⟩
        · exact d.le
        · exact d
      exact .inr ⟨⟨this, c3⟩, k, k1, k2, c2, k4⟩
  · obtain rfl := (base_odd ho).1 hl.1
    have hB := (lead_cases ho hn hc h0 ⟨g, hg, g1⟩ hW hQ hs hl).resolve_left fun ⟨c, _, hc⟩ => hno hl ⟨c, hc⟩
    obtain ⟨W, ⟨f, hf, e1⟩, hmin, hd⟩ := break_dest ho hn hc (h0 i hl).1 hW hQ hB hl
    obtain ⟨u0, u1, u2⟩ := h.lead i hl
    obtain ⟨⟨a3, -⟩, -⟩ := h.way i hl
    have hWρ : W ≤ ρ := by rw [← g1]; exact hmin g hg
    have hWl : ρ - (palette col).card - 1 / 2 ≤ W := by
      rw [← e1]
      rcases h.foll f hf with ⟨d, -⟩ | ⟨⟨-, d'⟩, k, k1, k2, k3, -⟩
      · linarith
      · have : (k : ℝ) ≤ (palette col).card := by exact_mod_cast k2
        have k3 : ρ - ((k : ℝ) + 1 / 2) ≤ (y f).2 := k3
        linarith
    have hh : ρ - 1 / 3 ≤ (x i).2 := by nlinarith [sq_nonneg (x i).1]
    have hx3 : |(x i).1| ≤ 1 / 3 := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ((x i).2 - ρ)]) (by norm_num)
    have build : (ρ - 3 * ((palette col).card : ℝ) - 5 / 2 ≤ (y' i).2 ∧ Mode (palette col).card x ρ (x i) (y' i)) →
        In (palette col).card x y' ρ := fun hh => by
      refine ⟨h.lead, fun l hl' => ?_, fun f hf => ?_⟩
      · rw [lead_one hn hc hl' hl]; exact ⟨⟨a3, hh.1⟩, hh.2⟩
      · rw [hne f fun e => hf 0 hb (e ▸ hl.2)]; exact h.foll f hf
    rcases hd with ⟨d, d1, T, t1, t2, rfl⟩ | ⟨d, -⟩ | ⟨d, d1, rfl⟩
    · obtain ⟨g1, g2, g3, -⟩ := toward_side hq hT t1 t2
      obtain ⟨g3, -, g4⟩ := g3 (by linarith)
      refine ⟨build ⟨by rw [g1]; exact a3, .inr (.inl ⟨g1, g2, g3, f, hf, by linarith⟩)⟩, fun _ => .inl ⟨?_, g1⟩⟩
      rcases le_max_iff.1 g4 with g4 | g4
      · linarith [min_le_right q (1 / 10)]
      · linarith [min_le_left q (1 / 10)]
    · linarith
    · obtain ⟨g1, g2, g3, g4⟩ := hT.vert hq (by linarith)
      refine ⟨build ⟨by linarith, .inl ⟨g1, d, g3⟩⟩, fun _ => .inr ⟨g1, ?_⟩⟩
      rcases le_max_iff.1 g4 with g4 | g4
      · left; linarith
      · right; linarith

/-! ## The way ends -/

section runs

open SevenOver (Looking unit_event robot_event completes_aims Sinks Falls epochs_falls part_le_max part_fst part_snd)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ}

/-- Every event keeps the way as long as the break is not complete. -/
theorem way_step (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {t : ℕ} (hFr : Framed α c (r.posAt t) (aimAt r t)) {ρ : ℝ}
    (h : Way (palette w.1.col).card (placesAt r α c t) (aimsAt r α c t) ρ) (hW : ¬ ∃ h, WaitX (placesAt r α c t) h) :
    Way (palette w.1.col).card (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) ρ := by
  obtain ⟨⟨e, hc, hc'⟩, hev, -⟩ := unit_event hδ hr hn h2 hFr
  rcases hev with ⟨h1, h3⟩ | ⟨j, β, b0, b1, hj, hne, h3⟩ | ⟨j, h1, -, hne, Q, σ, s, hQ, hs, hT⟩
  · rw [h1, h3]; exact h
  · rw [h3]; exact way_move ho hn hc hc' h b0 b1 hj hne
  · rw [h1]; exact way_look (div_pos hδ hFr.1).le ho hn hc h hW hQ hs hT hne

/-- **From the way to a settled break**, for odd `n`, in `2 N + 1` epochs if `3 κ + 3` is at most `N` times the lesser of
`1/10` and the least move in grid units. -/
theorem way_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {s T N : ℕ} (hFr : Framed α c (r.posAt s) (aimAt r s)) {ρ : ℝ}
    (h : Way (palette w.1.col).card (placesAt r α c s) (aimsAt r α c s) ρ)
    (hN : 3 * ((palette w.1.col).card : ℝ) + 3 ≤ N * min (δ / α) (1 / 10)) (hT : r.EpochsBetween (1 + N + N) s T) :
    ∃ t, s ≤ t ∧ t ≤ T ∧ Settled (placesAt r α c t) (aimsAt r α c t) ∧
      Way (palette w.1.col).card (placesAt r α c t) (aimsAt r α c t) ρ := by
  have hq : 0 < δ / α := div_pos hδ hFr.1
  set κ := (palette w.1.col).card with hκ
  have k0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  by_contra hno
  push Not at hno
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr hn h2 α c s hFr
  have key : ∀ t, s ≤ t → t ≤ T → Way κ (placesAt r α c t) (aimsAt r α c t) ρ ∧ ¬ ∃ h, WaitX (placesAt r α c t) h := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun hT => ⟨h, fun hW => hno s le_rfl hT (h.settled ho hW) h⟩
    | succ t ht ih =>
      intro hT
      obtain ⟨a, a'⟩ := ih (by omega)
      have b := way_step hδ hr ho hn h2 (fr t ht) a a'
      exact ⟨b, fun hW => hno (t + 1) (by omega) hT (b.settled ho hW) b⟩
  have cells : ∃ e, ∀ t ≥ s, Cells (placesAt r α c t) e := by
    obtain ⟨hα, e, he⟩ := id hFr
    refine ⟨e, fun t ht => ?_⟩
    induction t, ht using Nat.le_induction with
    | base => exact fun j => (he j).1
    | succ t ht ih =>
      obtain ⟨e', h1, h3⟩ := (unit_event hδ hr hn h2 (fr t ht)).1
      have : e' = e := Equiv.ext fun j => Fin.ext ((h1 j).index hn (ih j))
      exact this ▸ h3
  obtain ⟨e, hc⟩ := cells
  obtain ⟨B, hA, hB⟩ := epochs_add (1 + N) hT
  obtain ⟨A, h1A, hAB⟩ := epochs_add 1 hA
  have sA := epochs_le h1A
  have AB := epochs_le hAB
  have BT := epochs_le hB
  -- the leader
  obtain ⟨b, l, hl⟩ := lead_ex hn (hc s le_rfl)
  obtain rfl := (base_odd ho).1 hl.1
  have hl₀ : ∀ t ≥ s, Leads (placesAt r α c t) 0 l := fun t ht => same_lead hn (hc s le_rfl) (hc t ht) hl
  have wide : ∀ t ≥ s, |(placesAt r α c t l).1| ≤ 1 / 2 ∧ |(aimsAt r α c t l).1| ≤ 1 / 2 := fun t ht => by
    obtain ⟨-, e', he⟩ := fr t ht
    have a := (hl₀ t ht).2
    have a' := (same_lead (x' := aimsAt r α c t) hn (fun j => (he j).1) (fun j => (he j).2) (hl₀ t ht)).2
    unfold Wide at a a'
    rw [ite_eq_left rfl] at a a'
    exact ⟨a, a'⟩
  -- after one epoch the followers rest
  have rest : ∀ t, s ≤ t → t < T → ∀ f, Inner w.1.n (placesAt r α c t f).1 →
      (Looking r α c t f ∨ (aimsAt r α c t f).2 = (placesAt r α c t f).2) →
      (aimsAt r α c (t + 1) f).2 = (placesAt r α c (t + 1) f).2 ∧
        ((aimsAt r α c t f).2 = (placesAt r α c t f).2 → (placesAt r α c (t + 1) f).2 = (placesAt r α c t f).2) := by
    intro t ht htT f hf hh
    obtain ⟨a, a'⟩ := key t ht htT.le
    have look : Looking r α c t f → (aimsAt r α c (t + 1) f).2 = (placesAt r α c (t + 1) f).2 ∧
        ((aimsAt r α c t f).2 = (placesAt r α c t f).2 →
          (placesAt r α c (t + 1) f).2 = (placesAt r α c t f).2) := by
      rintro ⟨h1, -, -, Q, σ, z, hQ, hs, hTo⟩
      rw [out_follower ho hn (hc t ht) a.out a' hQ hs hf] at hTo
      obtain ⟨-, c2, c3, -⟩ := SevenOver.Toward.vert (k := (placesAt r α c t f).2) hq.le (by rwa [sub_self]) le_rfl
      rw [h1]
      exact ⟨le_antisymm c3 c2, fun _ => rfl⟩
    rcases robot_event hδ hr hn h2 (fr t ht) f with ⟨β, b0, b1, h1, h3⟩ | hk
    · rcases hh with hk | hh
      · exact look hk
      · have : (placesAt r α c (t + 1) f).2 = (placesAt r α c t f).2 := by rw [h1, part_snd, hh]; ring
        exact ⟨by rw [h3, hh, this], fun _ => this⟩
    · exact look hk
  have inn : ∀ t t', s ≤ t → s ≤ t' → ∀ f, Inner w.1.n (placesAt r α c t f).1 → Inner w.1.n (placesAt r α c t' f).1 :=
    fun t t' h1 h3 f hf => same_inner hn (hc t h1) (hc t' h3) hf
  have still : ∀ t, A ≤ t → t ≤ T → ∀ f, Inner w.1.n (placesAt r α c t f).1 →
      (aimsAt r α c t f).2 = (placesAt r α c t f).2 ∧ (placesAt r α c t f).2 = (placesAt r α c A f).2 := by
    have base : ∀ f, Inner w.1.n (placesAt r α c A f).1 → (aimsAt r α c A f).2 = (placesAt r α c A f).2 := by
      intro f hf
      obtain ⟨u, hu, huA⟩ := h1A
      have huA : u ≤ A := huA
      obtain ⟨a, b, a1, a2, a3, a4, -⟩ := hu.2 f
      have : ∀ t, a + 1 ≤ t → t ≤ A → (aimsAt r α c t f).2 = (placesAt r α c t f).2 := by
        intro t ht
        induction t, ht using Nat.le_induction with
        | base =>
          intro _
          exact (rest a a1 (by omega) f (inn A a sA a1 f hf)
            (.inl ((unit_event hδ hr hn h2 (fr a a1)).2.2 f a4))).1
        | succ t ht ih =>
          intro h3
          exact (rest t (by omega) (by omega) f (inn A t sA (by omega) f hf) (.inr (ih (by omega)))).1
      exact this A (by omega) le_rfl
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ f hf => ⟨base f hf, rfl⟩
    | succ t ht ih =>
      intro h3 f hf
      have hf := inn (t + 1) t (by omega) (by omega) f hf
      obtain ⟨a, a'⟩ := ih (by omega) f hf
      obtain ⟨b, b'⟩ := rest t (by omega) (by omega) f hf (.inr a)
      exact ⟨b, (b' a).trans a'⟩
  -- the least height of a follower
  obtain ⟨g, hg, hmin⟩ : ∃ g, Inner w.1.n (placesAt r α c A g).1 ∧ ∀ f, Inner w.1.n (placesAt r α c A f).1 →
      (placesAt r α c A g).2 ≤ (placesAt r α c A f).2 := by
    obtain ⟨f₀, hf₀⟩ := inner_ex hn (hc A sA)
    obtain ⟨g, hg, hm⟩ := Finset.exists_min_image (Finset.univ.filter fun f => Inner w.1.n (placesAt r α c A f).1)
      (fun f => (placesAt r α c A f).2) ⟨f₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hf₀⟩⟩
    exact ⟨g, (Finset.mem_filter.1 hg).2, fun f hf => hm f (Finset.mem_filter.2 ⟨Finset.mem_univ _, hf⟩)⟩
  set W := (placesAt r α c A g).2 with hWd
  have hWρ : ρ - κ - 1 / 2 ≤ W := by
    obtain ⟨-, a1, a2⟩ := (key A sA (by omega)).1.foll g hg
    exact a2.trans a1
  -- a Look of the leader
  have look : ∀ t, A ≤ t → t < T → Looking r α c t l →
      (|(placesAt r α c t l).1| ≤ 2 / 5 ∧ W + 1 / 10 < (placesAt r α c t l).2 ∧
        (aimsAt r α c (t + 1) l).2 = (placesAt r α c t l).2 ∧
        |(placesAt r α c t l).1| ≤ |(aimsAt r α c (t + 1) l).1| ∧
        1 / 2 - |(aimsAt r α c (t + 1) l).1| ≤ max 0 (1 / 2 - |(placesAt r α c t l).1| - δ / α)) ∨
      ((placesAt r α c t l).2 ≤ W - 2 * κ - 2 ∧ (aimsAt r α c (t + 1) l).2 = (placesAt r α c t l).2 ∧
        |(|(aimsAt r α c (t + 1) l).1| - 2 / 5)| ≤ |(|(placesAt r α c t l).1| - 2 / 5)| ∧
        |(|(aimsAt r α c (t + 1) l).1| - 2 / 5)| ≤ max 0 (|(|(placesAt r α c t l).1| - 2 / 5)| - δ / α)) ∨
      (W - 2 * κ - 2 < (placesAt r α c t l).2 ∧ (aimsAt r α c (t + 1) l).1 = (placesAt r α c t l).1 ∧
        (aimsAt r α c (t + 1) l).2 ≤ (placesAt r α c t l).2 ∧
        (aimsAt r α c (t + 1) l).2 - (W - 2 * κ - 2) ≤ max 0 ((placesAt r α c t l).2 - (W - 2 * κ - 2) - δ / α)) := by
    rintro t ht htT ⟨-, -, -, Q, σ, z, hQ, hs, hTo⟩
    have hst := sA.trans ht
    obtain ⟨a, a'⟩ := key t hst htT.le
    obtain ⟨V, ⟨f, hf, e1⟩, hV, hd⟩ := out_dest ho hn (hc t hst) a.out a' hQ hs (hl₀ t hst)
    have eV : V = W := by
      refine le_antisymm ?_ ?_
      · have h1 := inn A t sA hst g hg
        exact (hV g h1).trans (still t ht htT.le g h1).2.le
      · rw [← e1, (still t ht htT.le f hf).2]
        exact hmin f (inn t A hst sA f hf)
    subst eV
    rcases hd with ⟨d, d1, S, t1, t3, rfl⟩ | ⟨d, S, t1, t3, rfl⟩ | ⟨d, d1, rfl⟩
    · obtain ⟨g1, -, g3, -⟩ := toward_side hq.le hTo t1 t3
      obtain ⟨g3, -, g5⟩ := g3 (by linarith)
      exact .inl ⟨d, d1, g1, g3, g5⟩
    · obtain ⟨g1, -, g3, g4⟩ := toward_side hq.le hTo t1 t3
      refine .inr (.inl ⟨by linarith, g1, ?_⟩)
      rcases le_total |(placesAt r α c t l).1| (2 / 5) with k | k
      · obtain ⟨k1, k2, k3⟩ := g3 k
        rw [abs_of_nonpos (show |(aimsAt r α c (t + 1) l).1| - 2 / 5 ≤ 0 by linarith),
          abs_of_nonpos (show |(placesAt r α c t l).1| - 2 / 5 ≤ 0 by linarith), neg_sub, neg_sub]
        exact ⟨by linarith, k3⟩
      · obtain ⟨k1, k2, k3⟩ := g4 k
        rw [abs_of_nonneg (show 0 ≤ |(aimsAt r α c (t + 1) l).1| - 2 / 5 by linarith),
          abs_of_nonneg (show 0 ≤ |(placesAt r α c t l).1| - 2 / 5 by linarith)]
        exact ⟨by linarith, k3⟩
    · obtain ⟨g1, -, g3, g4⟩ := hTo.vert hq.le (by linarith)
      exact .inr (.inr ⟨by linarith, g1, g3, g4⟩)
  have aim_at : ∀ t, Looking r α c t l → aimsAt r α c t l = placesAt r α c t l := fun t hk => hk.2.1
  -- places and targets of the leader: no move up, one side
  have mode : ∀ t, s ≤ t → t ≤ T → (aimsAt r α c t l).2 ≤ (placesAt r α c t l).2 ∧
      0 ≤ (placesAt r α c t l).1 * (aimsAt r α c t l).1 := by
    intro t ht htT
    obtain ⟨-, -, hM⟩ := (key t ht htT).1.lead l (hl₀ t ht)
    rcases hM with ⟨a, -, a1⟩ | ⟨a, a1, -⟩ | ⟨a, -, a1, -⟩
    · exact ⟨a1, by rw [a]; exact mul_self_nonneg _⟩
    · exact ⟨a.le, a1⟩
    · exact ⟨a.le, a1⟩
  -- the leader comes down
  obtain ⟨u, Au, uB, hu⟩ : ∃ u, A ≤ u ∧ u ≤ B ∧ (aimsAt r α c u l).2 ≤ W - 2 * κ - 2 := by
    by_contra hcon
    push Not at hcon
    have hd0 : 0 ≤ min (δ / α) (1 / 10) := le_min hq.le (by norm_num)
    have f := epochs_falls (i := l) (d := min (δ / α) (1 / 10)) hd0
      (X := fun t => (placesAt r α c t l).2 - (W - 2 * κ - 2) + (1 / 2 - |(placesAt r α c t l).1|))
      (Y := fun t => (aimsAt r α c t l).2 - (W - 2 * κ - 2) + (1 / 2 - |(aimsAt r α c t l).1|)) N hAB
      (fun t h1 h3 => by
        rcases robot_event hδ hr hn h2 (fr t (sA.trans h1)) l with ⟨β, b0, b1, k1, k3⟩ | hk
        · refine ⟨by simp only [k3]; exact le_rfl, ?_⟩
          have m := (mode t (sA.trans h1) (by omega)).2
          show (placesAt r α c (t + 1) l).2 - (W - 2 * κ - 2) + (1 / 2 - |(placesAt r α c (t + 1) l).1|) ≤ _
          rw [k1, part_fst, part_snd, abs_mix m b0 b1]
          refine le_trans (le_of_eq ?_) (part_le_max b0 b1)
          ring
        · refine ⟨?_, le_max_of_le_left (by simp only [hk.1]; exact le_rfl)⟩
          show (aimsAt r α c (t + 1) l).2 - (W - 2 * κ - 2) + (1 / 2 - |(aimsAt r α c (t + 1) l).1|) ≤
            (aimsAt r α c t l).2 - (W - 2 * κ - 2) + (1 / 2 - |(aimsAt r α c t l).1|)
          have c1 := hcon t h1 h3.le
          rw [aim_at t hk] at c1 ⊢
          rcases look t h1 (by omega) hk with ⟨-, -, a1, a3, -⟩ | ⟨a1, -⟩ | ⟨-, a1, a3, -⟩
          · linarith
          · linarith
          · rw [a1]; linarith)
      (fun t h1 h3 => ⟨fun hk => by
        have hk := (unit_event hδ hr hn h2 (fr t (sA.trans h1))).2.2 l hk
        have c1 := hcon t h1 h3.le
        have c3 := hcon (t + 1) (by omega) (by omega)
        rw [aim_at t hk] at c1
        have m1 := min_le_left (δ / α) (1 / 10)
        have m3 := min_le_right (δ / α) (1 / 10)
        refine le_max_of_le_right ?_
        show (aimsAt r α c (t + 1) l).2 - (W - 2 * κ - 2) + (1 / 2 - |(aimsAt r α c (t + 1) l).1|) ≤
          (placesAt r α c t l).2 - (W - 2 * κ - 2) + (1 / 2 - |(placesAt r α c t l).1|) - _
        rcases look t h1 (by omega) hk with ⟨a, -, a1, -, a3⟩ | ⟨a1, -⟩ | ⟨-, a1, -, a3⟩
        · rcases le_max_iff.1 a3 with a3 | a3 <;> linarith
        · linarith
        · rw [a1]
          rcases le_max_iff.1 a3 with a3 | a3 <;> linarith,
        fun hk => by simp only [completes_aims hk]⟩)
    have b1 : max ((placesAt r α c A l).2 - (W - 2 * κ - 2) + (1 / 2 - |(placesAt r α c A l).1|))
        ((aimsAt r α c A l).2 - (W - 2 * κ - 2) + (1 / 2 - |(aimsAt r α c A l).1|)) - N * min (δ / α) (1 / 10) ≤ 0 := by
      have a := ((key A sA (by omega)).1.lead l (hl₀ A sA)).1.2.1
      have a1 := (mode A sA (by omega)).1
      rw [sub_nonpos]
      refine (max_le ?_ ?_).trans hN
      · linarith [abs_nonneg (placesAt r α c A l).1]
      · linarith [abs_nonneg (aimsAt r α c A l).1]
    rw [max_eq_left b1] at f
    have f := (le_max_right _ _).trans f
    have := hcon B AB le_rfl
    linarith [(wide B (sA.trans AB)).2]
  have low : ∀ t, u ≤ t → t ≤ T → (aimsAt r α c t l).2 ≤ W - 2 * κ - 2 := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => hu
    | succ t ht ih =>
      intro h3
      have i1 := ih (by omega)
      rcases robot_event hδ hr hn h2 (fr t (by omega)) l with ⟨β, b0, b1, k1, k3⟩ | hk
      · rw [k3]; exact i1
      · rw [aim_at t hk] at i1
        rcases look t (by omega) (by omega) hk with ⟨-, -, a1, -⟩ | ⟨-, a1, -⟩ | ⟨-, -, a1, -⟩ <;> linarith
  -- then it goes to `2/5`
  have side : ∀ t, B ≤ t → t < T → Looking r α c t l →
      |(|(aimsAt r α c (t + 1) l).1| - 2 / 5)| ≤ |(|(placesAt r α c t l).1| - 2 / 5)| ∧
        |(|(aimsAt r α c (t + 1) l).1| - 2 / 5)| ≤ max 0 (|(|(placesAt r α c t l).1| - 2 / 5)| - δ / α) := by
    intro t h1 h3 hk
    have i1 := low t (by omega) h3.le
    rw [aim_at t hk] at i1
    rcases look t (by omega) h3 hk with ⟨-, a1, -⟩ | ⟨-, -, a1⟩ | ⟨a1, -⟩
    · linarith
    · exact a1
    · linarith
  have f := epochs_falls (i := l) (d := δ / α) hq.le (X := fun t => |(|(placesAt r α c t l).1| - 2 / 5)|)
    (Y := fun t => |(|(aimsAt r α c t l).1| - 2 / 5)|) N hB
    (fun t h1 h3 => by
      rcases robot_event hδ hr hn h2 (fr t (by omega)) l with ⟨β, b0, b1, k1, k3⟩ | hk
      · refine ⟨by simp only [k3]; exact le_rfl, ?_⟩
        have m := (mode t (by omega) h3.le).2
        show |(|(placesAt r α c (t + 1) l).1| - 2 / 5)| ≤ max |(|(placesAt r α c t l).1| - 2 / 5)| |(|(aimsAt r α c t l).1| - 2 / 5)|
        rw [k1, part_fst, abs_mix m b0 b1]
        refine le_trans ?_ (part_le_max b0 b1)
        have e1 : |(placesAt r α c t l).1| + β * (|(aimsAt r α c t l).1| - |(placesAt r α c t l).1|) - 2 / 5 =
            (1 - β) * (|(placesAt r α c t l).1| - 2 / 5) + β * (|(aimsAt r α c t l).1| - 2 / 5) := by ring
        rw [e1]
        refine (abs_add_le _ _).trans (le_of_eq ?_)
        rw [abs_mul, abs_mul, abs_of_nonneg b0, abs_of_nonneg (sub_nonneg.2 b1)]
        ring
      · refine ⟨?_, le_max_of_le_left (by simp only [hk.1]; exact le_rfl)⟩
        show |(|(aimsAt r α c (t + 1) l).1| - 2 / 5)| ≤ |(|(aimsAt r α c t l).1| - 2 / 5)|
        rw [aim_at t hk]
        exact (side t h1 h3 hk).1)
    (fun t h1 h3 => ⟨fun hk => (side t h1 h3 ((unit_event hδ hr hn h2 (fr t (by omega))).2.2 l hk)).2,
      fun hk => by simp only [completes_aims hk]⟩)
  have b1 : max |(|(placesAt r α c B l).1| - 2 / 5)| |(|(aimsAt r α c B l).1| - 2 / 5)| - N * (δ / α) ≤ 0 := by
    obtain ⟨a, a'⟩ := wide B (by omega)
    have m1 := mul_le_mul_of_nonneg_left (min_le_left (δ / α) (1 / 10)) (Nat.cast_nonneg (α := ℝ) N)
    rw [sub_nonpos]
    refine max_le (abs_le.2 ⟨?_, ?_⟩) (abs_le.2 ⟨?_, ?_⟩) <;>
      linarith [abs_nonneg (placesAt r α c B l).1, abs_nonneg (aimsAt r α c B l).1]
  rw [max_eq_left b1] at f
  have f := abs_eq_zero.1 (le_antisymm ((le_max_left _ _).trans f) (abs_nonneg _))
  have sT : s ≤ T := by omega
  obtain ⟨a, a'⟩ := key T sT le_rfl
  have hWT : ∀ f, Inner w.1.n (placesAt r α c T f).1 → W ≤ (placesAt r α c T f).2 := fun f hf => by
    rw [(still T (by omega) le_rfl f hf).2]; exact hmin f (inn T A sT sA f hf)
  have hlow := low T (by omega) le_rfl
  have hh : (placesAt r α c T l).2 ≤ W - 2 * κ - 2 := by
    obtain ⟨-, -, hM⟩ := a.lead l (hl₀ T sT)
    rcases hM with ⟨-, d, -⟩ | ⟨d, -, -, f, hf, d1⟩ | ⟨d, -⟩
    · exact absurd (by linarith) d
    · linarith [hWT f hf]
    · linarith
  refine a' ⟨(placesAt r α c T l).2, fun b l' hl' => ?_, fun f hf => by linarith [hWT f hf]⟩
  obtain rfl := (base_odd ho).1 hl'.1
  rw [lead_one hn (hc T sT) hl' (hl₀ T sT), offs_mid]
  exact ⟨by linarith, rfl⟩

/-! ## From the row to the way -/

theorem mode_le {n κ : ℕ} {x : Fin n → ℝ × ℝ} {ρ : ℝ} {a z : ℝ × ℝ} (h : Mode κ x ρ a z) : z.2 ≤ a.2 := by
  rcases h with ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact h
  · exact h.le
  · exact h.le

/-- All heights are within `3 κ + 3` of the row. -/
def Close {n : ℕ} (κ : ℕ) (x y : Fin n → ℝ × ℝ) (ρ : ℝ) : Prop :=
  ∀ i, |(x i).2 - ρ| ≤ 3 * κ + 3 ∧ |(y i).2 - ρ| ≤ 3 * κ + 3

theorem close_of {n κ : ℕ} {x y : Fin n → ℝ × ℝ} {ρ : ℝ} (h : ∀ i, ρ - 3 * κ - 5 / 2 ≤ (y i).2 ∧ (y i).2 ≤ (x i).2 ∧ (x i).2 ≤ ρ) :
    Close κ x y ρ := fun i => by
  obtain ⟨a, b, d⟩ := h i
  have k0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  constructor <;> rw [abs_le] <;> constructor <;> linarith

theorem Way.close {n κ : ℕ} {x y : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {ρ : ℝ} (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e)
    (h : Way κ x y ρ) : Close κ x y ρ := close_of fun i => by
  have k0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  rcases inner_or hn hc i with hf | ⟨b, hl⟩
  · obtain ⟨a, b, d⟩ := h.foll i hf
    exact ⟨by linarith, b, a⟩
  · obtain rfl := (base_odd ho).1 hl.1
    obtain ⟨⟨-, a, -⟩, ⟨-, b⟩, hM⟩ := h.lead i hl
    exact ⟨b, mode_le hM, a⟩

theorem In.close {n κ : ℕ} {x y : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {ρ : ℝ} (ho : Odd n) (hn : 5 ≤ n) (hc : Cells x e)
    (h : In κ x y ρ) : Close κ x y ρ := close_of fun i => by
  have k0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  rcases inner_or hn hc i with hf | ⟨b, hl⟩
  · rcases h.foll i hf with ⟨a, b⟩ | ⟨⟨a, b⟩, k, -, k2, k3, -⟩
    · exact ⟨by rw [b]; linarith, by rw [a, b], a.le⟩
    · have : (k : ℝ) ≤ κ := by exact_mod_cast k2
      have k3 : ρ - ((k : ℝ) + 1 / 2) ≤ (y i).2 := k3
      exact ⟨by linarith, b, a⟩
  · obtain rfl := (base_odd ho).1 hl.1
    obtain ⟨⟨-, b⟩, hM⟩ := h.way i hl
    exact ⟨b, mode_le hM, (h.lead i hl).2.1⟩

/-- **From a level row the start is over in time**, in folded units, for odd `n`, if an old move of the leader does not pass
`2/5`. -/
theorem row_ends (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (ho : Odd w.1.n) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {s T N : ℕ} (hFr : Framed α c (r.posAt s) (aimAt r s)) {ρ : ℝ}
    (hrow : ∀ j, (placesAt r α c s j).2 = ρ ∧ (aimsAt r α c s j).2 = ρ)
    (hcl : ∀ l, Leads (placesAt r α c s) 0 l → aimsAt r α c s l = placesAt r α c s l ∨
      ∀ β : ℝ, 0 ≤ β → β ≤ 1 → |(partWay (placesAt r α c s l) (aimsAt r α c s l) β).1| ≠ 2 / 5)
    (hN : 3 * ((palette w.1.col).card : ℝ) + 3 ≤ N * min (δ / α) (1 / 10))
    (hT : r.EpochsBetween (1 + N + (1 + N + N)) s T) :
    ∃ u, s ≤ u ∧ u ≤ T ∧ Over r α c u ∧ Close (palette w.1.col).card (placesAt r α c u) (aimsAt r α c u) ρ := by
  have hq : 0 < δ / α := div_pos hδ hFr.1
  set κ := (palette w.1.col).card with hκ
  have k0 : (0 : ℝ) ≤ κ := Nat.cast_nonneg κ
  have hb : Base w.1.n 0 := (base_odd ho).2 rfl
  by_contra hno
  push Not at hno
  have fr : ∀ t ≥ s, Framed α c (r.posAt t) (aimAt r t) := p2_frame δ hδ w r hr hn h2 α c s hFr
  have cells : ∃ e, ∀ t ≥ s, Cells (placesAt r α c t) e := by
    obtain ⟨hα, e, he⟩ := id hFr
    refine ⟨e, fun t ht => ?_⟩
    induction t, ht using Nat.le_induction with
    | base => exact fun j => (he j).1
    | succ t ht ih =>
      obtain ⟨e', h1, h3⟩ := (unit_event hδ hr hn h2 (fr t ht)).1
      have : e' = e := Equiv.ext fun j => Fin.ext ((h1 j).index hn (ih j))
      exact this ▸ h3
  obtain ⟨e, hc⟩ := cells
  have hcy : ∀ t ≥ s, Cells (aimsAt r α c t) e := fun t ht => by
    obtain ⟨-, e', he⟩ := fr t ht
    have : e' = e := Equiv.ext fun j => Fin.ext ((he j).1.index hn (hc t ht j))
    exact this ▸ fun j => (he j).2
  obtain ⟨b, l, hl⟩ := lead_ex hn (hc s le_rfl)
  obtain rfl := (base_odd ho).1 hl.1
  have hl₀ : ∀ t ≥ s, Leads (placesAt r α c t) 0 l := fun t ht => same_lead hn (hc s le_rfl) (hc t ht) hl
  obtain ⟨B, hA, hBT⟩ := epochs_add (1 + N) hT
  obtain ⟨A, h1A, hAB⟩ := epochs_add 1 hA
  have AB := epochs_le hAB
  have BT := epochs_le hBT
  obtain ⟨u, hu, huA⟩ := h1A
  have huA : u ≤ A := huA
  obtain ⟨a, a', a1, a2, a3, a4, -⟩ := hu.2 l
  -- the leader ends its old move on the row
  have old : ∀ t, s ≤ t → t ≤ a →
      ((∀ j, (placesAt r α c t j).2 = ρ ∧ (aimsAt r α c t j).2 = ρ) ∧
        ∀ β : ℝ, 0 ≤ β → β ≤ 1 → |(partWay (placesAt r α c t l) (aimsAt r α c t l) β).1| ≠ 2 / 5) ∨
      ∃ t', s ≤ t' ∧ t' ≤ t ∧ (∀ j, (placesAt r α c t' j).2 = ρ ∧ (aimsAt r α c t' j).2 = ρ) ∧
        aimsAt r α c t' l = placesAt r α c t' l := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _
      rcases hcl l hl with h | h
      · exact .inr ⟨s, le_rfl, le_rfl, hrow, h⟩
      · exact .inl ⟨hrow, h⟩
    | succ t ht ih =>
      intro hta
      rcases ih (by omega) with ⟨h, h'⟩ | ⟨t', h1, h3, h4⟩
      swap
      · exact .inr ⟨t', h1, by omega, h4⟩
      by_cases heq : aimsAt r α c t l = placesAt r α c t l
      · exact .inr ⟨t, ht, by omega, h, heq⟩
      left
      have hW : ¬ ∃ k, WaitX (placesAt r α c t) k := by
        rintro ⟨k, hk, -⟩
        have h1 := (hk 0 l (hl₀ t ht)).1
        rw [offs_mid] at h1
        apply h' 0 le_rfl zero_le_one
        rw [part_fst, zero_mul, add_zero]; exact h1
      rcases (unit_event hδ hr hn h2 (fr t ht)).2.1 with ⟨h1, h3⟩ | ⟨j, β, b0, b1, hj, hne, h3⟩ | ⟨j, hk⟩
      · rw [h1, h3]; exact ⟨h, h'⟩
      · rw [h3]
        refine ⟨fun g => ⟨?_, (h g).2⟩, fun γ g0 g1 => ?_⟩
        · by_cases hg : g = j
          · rw [hg, hj, part_snd, (h j).1, (h j).2]; ring
          · rw [hne g hg]; exact (h g).1
        · by_cases hg : l = j
          · subst hg
            have := h' (β + γ * (1 - β)) (add_nonneg b0 (mul_nonneg g0 (sub_nonneg.2 b1)))
              (by nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 b1)])
            rw [part_fst] at this
            rw [part_fst, hj, part_fst]
            refine fun h0 => this (Eq.trans (congrArg _ ?_) h0)
            ring
          · rw [hne l hg]; exact h' γ g0 g1
      · obtain ⟨h1, h3, hne, Q, σ, z, hQ, hs, hTo⟩ := hk
        have hjl : j ≠ l := fun hj => heq (hj ▸ h3)
        have hj : Inner w.1.n (placesAt r α c t j).1 := by
          rcases inner_or hn (hc t ht) j with hf | ⟨b, hf⟩
          · exact hf
          · obtain rfl := (base_odd ho).1 hf.1
            exact absurd (lead_one hn (hc t ht) hf (hl₀ t ht)) hjl
        rw [row_follower ho hn (hc t ht) (fun g => (h g).1) hW hQ hs hj] at hTo
        obtain ⟨-, c2, c3, -⟩ := SevenOver.Toward.vert (k := (placesAt r α c t j).2) hq.le (by rwa [sub_self]) le_rfl
        rw [h1]
        refine ⟨fun g => ⟨(h g).1, ?_⟩, by rw [hne l hjl.symm]; exact h'⟩
        by_cases hg : g = j
        · rw [hg, le_antisymm c3 c2]; exact (h j).1
        · rw [hne g hg]; exact (h g).2
  obtain ⟨t₀, s0, t0a, hrow, heq⟩ : ∃ t', s ≤ t' ∧ t' ≤ a ∧
      (∀ j, (placesAt r α c t' j).2 = ρ ∧ (aimsAt r α c t' j).2 = ρ) ∧ aimsAt r α c t' l = placesAt r α c t' l := by
    rcases old a a1 le_rfl with ⟨h, -⟩ | h
    · exact ⟨a, a1, le_rfl, h, ((unit_event hδ hr hn h2 (fr a a1)).2.2 l a4).2.1⟩
    · exact h
  have hcl0 : Close κ (placesAt r α c t₀) (aimsAt r α c t₀) ρ :=
    close_of fun j => ⟨by rw [(hrow j).2]; linarith, by rw [(hrow j).1, (hrow j).2], (hrow j).1.le⟩
  have one : ∀ t ≥ s, ∀ {b l'}, Leads (placesAt r α c t) b l' → b = 0 ∧ l' = l := fun t ht {b l'} h => by
    obtain rfl := (base_odd ho).1 h.1
    exact ⟨rfl, lead_one hn (hc t ht) h (hl₀ t ht)⟩
  have x0 : (placesAt r α c t₀ l).1 ≠ 0 := fun h0 => by
    refine hno t₀ s0 (by omega) (.inl (SevenOver.coming_clean hn h2 (fr t₀ s0) (H := ρ)
      ⟨fun f _ => hrow f, fun b l' hl' => ?_⟩ fun b l' hl' => ?_)) hcl0
    · obtain ⟨rfl, rfl⟩ := one t₀ s0 hl'
      rw [heq, h0, SevenOver.offs_self, (hrow l').1]
      norm_num
    · obtain ⟨rfl, rfl⟩ := one t₀ s0 hl'; exact h0
  have x2 : |(placesAt r α c t₀ l).1| ≠ 2 / 5 := fun h0 => by
    refine hno t₀ s0 (by omega) (.inr (.inl fun b l' hl' => ?_)) hcl0
    obtain ⟨rfl, rfl⟩ := one t₀ s0 hl'
    show (offs 0 (placesAt r α c t₀ l').1 = _ ∧ offs 0 (aimsAt r α c t₀ l').1 = _) ∧ ∀ f, Inner _ (placesAt r α c t₀ f).1 →
      (placesAt r α c t₀ l').2 - 1 / 10 ≤ (placesAt r α c t₀ f).2 ∧ (placesAt r α c t₀ l').2 - 1 / 10 ≤ (aimsAt r α c t₀ f).2
    rw [heq, offs_mid]
    refine ⟨⟨h0, h0⟩, fun f _ => ?_⟩
    rw [(hrow l').1, (hrow f).1, (hrow f).2]
    constructor <;> linarith
  have md : Mode κ (placesAt r α c t₀) ρ (placesAt r α c t₀ l) (aimsAt r α c t₀ l) :=
    .inl ⟨by rw [heq], x2, by rw [heq]⟩
  have hbd : ρ - 3 * κ - 5 / 2 ≤ (placesAt r α c t₀ l).2 ∧ ρ - 3 * κ - 5 / 2 ≤ (aimsAt r α c t₀ l).2 := by
    rw [(hrow l).1, (hrow l).2]; constructor <;> linarith
  -- the leader leaves the disc
  obtain ⟨t₁, t01, t1B, hway⟩ : ∃ t, t₀ ≤ t ∧ t ≤ B ∧ Way κ (placesAt r α c t) (aimsAt r α c t) ρ := by
    by_contra hcon
    push Not at hcon
    have hin0 : In κ (placesAt r α c t₀) (aimsAt r α c t₀) ρ := by
      refine ⟨fun l' hl' => ?_, fun l' hl' => ?_, fun f _ => .inl (hrow f)⟩
      · obtain ⟨-, rfl⟩ := one t₀ s0 hl'
        refine ⟨x0, (hrow l').1.le, ?_⟩
        by_contra hd
        refine hcon t₀ le_rfl (by omega) ⟨fun l'' hl'' => ?_, ?_, fun f _ => ?_⟩
        · obtain ⟨-, rfl⟩ := one t₀ s0 hl''
          exact ⟨⟨x0, (hrow l'').1.le, not_le.1 hd⟩, hbd, md⟩
        · obtain ⟨f, f', h1, -, -, h3, h4⟩ := two_other ho hn (hc t₀ s0) l'
          exact ⟨f, f', h1, ⟨h3, hrow f⟩, h4, hrow f'⟩
        · rw [(hrow f).1, (hrow f).2]; exact ⟨le_rfl, le_rfl, by linarith⟩
      · obtain ⟨-, rfl⟩ := one t₀ s0 hl'; exact ⟨hbd, md⟩
    have look : ∀ t, t₀ ≤ t → t ≤ B → In κ (placesAt r α c t) (aimsAt r α c t) ρ → ∀ i, Looking r α c t i →
        In κ (placesAt r α c (t + 1)) (aimsAt r α c (t + 1)) ρ ∧ (i = l →
          (|(placesAt r α c t l).1| + min (δ / α) (1 / 10) ≤ |(aimsAt r α c (t + 1) l).1| ∧
            (aimsAt r α c (t + 1) l).2 = (placesAt r α c t l).2) ∨
          ((aimsAt r α c (t + 1) l).1 = (placesAt r α c t l).1 ∧ ((aimsAt r α c (t + 1) l).2 ≤ ρ - 2 ∨
            (aimsAt r α c (t + 1) l).2 ≤ (placesAt r α c t l).2 - δ / α))) := by
      rintro t ht htB h i ⟨h1, h3, hne, Q, σ, z, hQ, hs, hTo⟩
      have hst := s0.trans ht
      have := in_look hq.le ho hn (hc t hst) h hQ hs hTo hne fun hi ⟨c', hS⟩ => by
        obtain ⟨n1, n2⟩ := in_order ho hn (hc t hst) h2 w.2.2.2 (hcy t hst) h hQ hi h3 hS
        refine hno t hst (by omega) (.inl ((Six.Service.clean_iff hn h2 w.2.2.2).2 ⟨fr t hst, fun b l' hl' => ?_, ρ, n2⟩))
          (h.close ho hn (hc t hst))
        obtain ⟨rfl, rfl⟩ := one t hst hl'
        obtain ⟨-, rfl⟩ := one t hst hi
        exact n1
      rw [h1]
      exact ⟨this.1, fun hi => by subst hi; exact this.2 (hl₀ t hst)⟩
    have key : ∀ t, t₀ ≤ t → t ≤ B → In κ (placesAt r α c t) (aimsAt r α c t) ρ := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => exact fun _ => hin0
      | succ t ht ih =>
        intro htB
        have h := ih (by omega)
        obtain ⟨⟨e', g1, g3⟩, hev, -⟩ := unit_event hδ hr hn h2 (fr t (s0.trans ht))
        rcases hev with ⟨h1, h3⟩ | ⟨j, β, b0, b1, hj, hne, h3⟩ | ⟨j, hk⟩
        · rw [h1, h3]; exact h
        · have := in_move ho hn g1 g3 h b0 b1 hj hne
          rw [← h3] at this
          exact this.resolve_right (hcon (t + 1) (by omega) htB)
        · exact (look t ht (by omega) h j hk).1
    have size : ∀ t, t₀ ≤ t → t ≤ B → |(placesAt r α c t l).1| ≤ 1 / 3 ∧ ρ - 1 / 3 ≤ (placesAt r α c t l).2 ∧
        (placesAt r α c t l).2 ≤ ρ := fun t ht htB => by
      obtain ⟨-, u1, u2⟩ := (key t ht htB).lead l (hl₀ t (s0.trans ht))
      exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ((placesAt r α c t l).2 - ρ)]) (by norm_num),
        by nlinarith [sq_nonneg (placesAt r α c t l).1], u1⟩
    have hd0 : 0 ≤ min (δ / α) (1 / 10) := le_min hq.le (by norm_num)
    have m1 := min_le_left (δ / α) (1 / 10)
    have f := epochs_falls (i := l) (d := min (δ / α) (1 / 10)) hd0
      (X := fun t => (placesAt r α c t l).2 - (ρ - 1 / 3) + (1 / 2 - |(placesAt r α c t l).1|))
      (Y := fun t => (aimsAt r α c t l).2 - (ρ - 1 / 3) + (1 / 2 - |(aimsAt r α c t l).1|)) N hAB
      (fun t h1 h3 => by
        have ht : t₀ ≤ t := by omega
        rcases robot_event hδ hr hn h2 (fr t (s0.trans ht)) l with ⟨β, b0, b1, k1, k3⟩ | hk
        · refine ⟨by simp only [k3]; exact le_rfl, ?_⟩
          have m : 0 ≤ (placesAt r α c t l).1 * (aimsAt r α c t l).1 := by
            rcases ((key t ht h3.le).way l (hl₀ t (s0.trans ht))).2 with ⟨a, -⟩ | ⟨-, a, -⟩ | ⟨-, -, a, -⟩
            · rw [a]; exact mul_self_nonneg _
            · exact a
            · exact a
          show (placesAt r α c (t + 1) l).2 - (ρ - 1 / 3) + (1 / 2 - |(placesAt r α c (t + 1) l).1|) ≤ _
          rw [k1, part_fst, part_snd, abs_mix m b0 b1]
          refine le_trans (le_of_eq ?_) (part_le_max b0 b1)
          ring
        · refine ⟨?_, le_max_of_le_left (by simp only [hk.1]; exact le_rfl)⟩
          show (aimsAt r α c (t + 1) l).2 - (ρ - 1 / 3) + (1 / 2 - |(aimsAt r α c (t + 1) l).1|) ≤
            (aimsAt r α c t l).2 - (ρ - 1 / 3) + (1 / 2 - |(aimsAt r α c t l).1|)
          rw [hk.2.1]
          obtain ⟨-, z1, -⟩ := size t ht h3.le
          rcases (look t ht h3.le (key t ht h3.le) l hk).2 rfl with ⟨a, a'⟩ | ⟨a, a' | a'⟩
          · linarith
          · rw [a]; linarith
          · rw [a]; linarith)
      (fun t h1 h3 => ⟨fun hk => by
        have ht : t₀ ≤ t := by omega
        have hk := (unit_event hδ hr hn h2 (fr t (s0.trans ht))).2.2 l hk
        show (aimsAt r α c (t + 1) l).2 - (ρ - 1 / 3) + (1 / 2 - |(aimsAt r α c (t + 1) l).1|) ≤
          max 0 ((placesAt r α c t l).2 - (ρ - 1 / 3) + (1 / 2 - |(placesAt r α c t l).1|) - _)
        rcases (look t ht h3.le (key t ht h3.le) l hk).2 rfl with ⟨a, a'⟩ | ⟨a, a' | a'⟩
        · exact le_max_of_le_right (by linarith)
        · exact le_max_of_le_left (by linarith [abs_nonneg (aimsAt r α c (t + 1) l).1])
        · rw [a]; exact le_max_of_le_right (by linarith),
        fun hk => by simp only [completes_aims hk]⟩)
    obtain ⟨-, -, z3⟩ := size A (by omega) AB
    have z4 := mode_le ((key A (by omega) AB).way l (hl₀ A (by omega))).2
    have b1 : max ((placesAt r α c A l).2 - (ρ - 1 / 3) + (1 / 2 - |(placesAt r α c A l).1|))
        ((aimsAt r α c A l).2 - (ρ - 1 / 3) + (1 / 2 - |(aimsAt r α c A l).1|)) - N * min (δ / α) (1 / 10) ≤ 0 := by
      rw [sub_nonpos]
      refine (max_le ?_ ?_).trans hN
      · linarith [abs_nonneg (placesAt r α c A l).1]
      · linarith [abs_nonneg (aimsAt r α c A l).1]
    rw [max_eq_left b1] at f
    have f := (le_max_left _ _).trans f
    obtain ⟨y1, y2, -⟩ := size B (by omega) le_rfl
    linarith
  obtain ⟨v, v1, v2, v3, v4⟩ := way_ends hδ hr ho hn h2 (N := N) (fr t₁ (s0.trans t01)) hway hN (epochs_earlier t1B hBT)
  exact hno v (by omega) v2 (.inr (.inl v3)) (v4.close ho hn (hc v (by omega)))

end runs

/-! ## The bound of `RowOver` -/

/-- **`RowOver` for odd `n`, if an old move of the leader does not pass the place `2/5`** (the fourth hypothesis on
the state; it holds if the leader rests).  The rest of `RowOver` is open. -/
theorem rowOver_odd : ∃ C : ℕ, ∀ δ : ℝ, 0 < δ → ∀ (w : SepWorld), 5 ≤ w.1.n → Odd w.1.n → (∃ i j, w.1.col i ≠ w.1.col j) →
    ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r → ∀ α c s,
    Framed α c (r.posAt s) (aimAt r s) → RowPhase (r.posAt s) (aimAt r s) →
    (∀ l, Leads (placesAt r α c s) 0 l → aimsAt r α c s l = placesAt r α c s l ∨
      ∀ β : ℝ, 0 ≤ β → β ≤ 1 → |(partWay (placesAt r α c s l) (aimsAt r α c s l) β).1| ≠ 2 / 5) →
    2 * (α * half w.1.n) ≤ width w.1 + 2 * height w.1 →
    ∀ T, r.EpochsBetween (C * epochs δ w.1) s T → ∃ u, s ≤ u ∧ u ≤ T ∧ Over r α c u ∧
      ∀ i, |r.posAt u i 1 - r.posAt s i 1| ≤ (3 * (palette w.1.col).card + 3) * α ∧
        |aimAt r u i 1 - r.posAt s i 1| ≤ (3 * (palette w.1.col).card + 3) * α := by
  refine ⟨92, fun δ hδ w hn ho h2 r hr α c s hFr hRow hcl hsp T hT => ?_⟩
  have hα := hFr.1
  obtain ⟨L, R, k, hR⟩ := hRow
  have hn' : (5 : ℝ) ≤ w.1.n := by exact_mod_cast hn
  set D : ℕ := ⌈height w.1 / δ⌉₊ + ⌈width w.1 / δ⌉₊ with hD
  have hE : epochs δ w.1 = w.1.n * D := rfl
  have d1 : height w.1 ≤ ⌈height w.1 / δ⌉₊ * δ := (div_le_iff₀ hδ).1 (Nat.le_ceil _)
  have d2 : width w.1 ≤ ⌈width w.1 / δ⌉₊ * δ := (div_le_iff₀ hδ).1 (Nat.le_ceil _)
  have d3 : (0 : ℝ) ≤ ⌈width w.1 / δ⌉₊ * δ := by positivity
  have hDδ : α * ((w.1.n : ℝ) - 1) ≤ 2 * (D * δ) := by
    have : 2 * (α * half w.1.n) = α * ((w.1.n : ℝ) - 1) := by unfold half; ring
    rw [this] at hsp
    rw [hD]; push_cast; linarith
  have hD2 : 2 * α ≤ D * δ := by nlinarith
  have hD1 : 1 ≤ D := by
    by_contra h
    have : D = 0 := by omega
    rw [this, Nat.cast_zero, zero_mul] at hD2
    linarith
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD1
  have hκ : 2 * ((palette w.1.col).card : ℝ) ≤ w.1.n := by exact_mod_cast two_colours_le w
  have hN : 3 * ((palette w.1.col).card : ℝ) + 3 ≤ ((30 * (w.1.n * D) : ℕ) : ℝ) * min (δ / α) (1 / 10) := by
    push_cast
    rcases min_choice (δ / α) (1 / 10) with h | h <;> rw [h]
    · have h1 : 2 ≤ D * (δ / α) := by rw [← mul_div_assoc, le_div_iff₀ hα]; exact hD2
      have : 30 * ((w.1.n : ℝ) * D) * (δ / α) = 30 * w.1.n * (D * (δ / α)) := by ring
      rw [this]; nlinarith
    · nlinarith
  have hrow : ∀ j, (placesAt r α c s j).2 = (r.posAt s ⟨0, by omega⟩ 1) / α ∧
      (aimsAt r α c s j).2 = (r.posAt s ⟨0, by omega⟩ 1) / α := fun j => by
    constructor
    · show (r.posAt s j 1 - 0) / α = _; rw [sub_zero, hR.row j]
    · show (aimAt r s j 1 - 0) / α = _; rw [sub_zero, hR.flat j, hR.row j]
  have hpos : 1 ≤ w.1.n * D := Nat.mul_pos (by omega) hD1
  obtain ⟨u, su, uT, hO, hC⟩ := row_ends hδ hr ho hn h2 hFr hrow hcl hN (epochs_fewer hT (by rw [hE]; omega))
  refine ⟨u, su, uT, hO, fun i => ?_⟩
  have key : ∀ z : ℝ, |(z - 0) / α - (r.posAt s ⟨0, by omega⟩ 1) / α| ≤ 3 * (palette w.1.col).card + 3 →
      |z - r.posAt s i 1| ≤ (3 * (palette w.1.col).card + 3) * α := fun z hz => by
    rw [sub_zero, ← sub_div, abs_div, abs_of_pos hα, div_le_iff₀ hα] at hz
    rw [hR.row i ⟨0, by omega⟩]; exact hz
  exact ⟨key _ (hC i).1, key _ (hC i).2⟩

end SevenRow

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

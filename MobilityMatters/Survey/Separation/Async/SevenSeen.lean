module

public import MobilityMatters.Survey.Separation.Async.SevenStartEnds
public import MobilityMatters.Survey.Separation.Async.SevenTrueBreaks
public import MobilityMatters.Survey.Separation.Shared.DupLooksOfChange

@[expose] public section

/-!
# Seventh revision for `separation/async`: `SeenEnds`, reduced to stretches with all leaders inside

Hub task 7185.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**`SevenStartEnds.SeenEnds` is neither proved nor refuted here.**  It is proved to be equivalent to its inner part
`InsideEnds`: stretches in which no leader has a place or a target outside its base.  All stretches with a leader outside
are settled, for even and odd `n`: they end the start within three epochs.

| source | Lean | status |
|---|---|---|
| ours, case 2 of `StartEnds`, on pp. 187-189 | `SevenStartEnds.SeenEnds` by `SevenSeen.seenEnds_iff` | PROVED (CONDITIONAL: `InsideEnds`), with `C + 3`; the two are equivalent |
| ours: the inner part | `SevenSeen.InsideEnds` | STATED ONLY, **OPEN**, searched |
| ours: three epochs with only good views, and at their end a leader has a place or a target outside: the start is over | `SevenSeen.over_of_outside`, `SevenSeen.Team.over_or_inside` | PROVED, no open statement |
| ours: a leader inside stays inside while its views are good | `SevenSeen.Team.inside_next` | PROVED |
| ours: with all leaders inside, even `n`: every leader looks at sound places in every epoch | `SevenSeen.Team.inside_looks` | PROVED; `Sound` for some own colour; not used by the reduction |
| p. 188, rule S: a leader in a sound view gets no destination outside its base | `SevenSeen.sound_in`, `SevenSeen.sig_not_out` | PROVED |
| one good *Look* of a leader; one *Look* of a follower while a leader is outside | `SevenSeen.good_look`, `SevenSeen.outside_foll` | PROVED |
| p. 188, rows: two followers of different colours that stay fix `Ξ`, up to `1/2` with last signals | `SevenSeen.xi_same`, `SevenSeen.xi_close` | PROVED, about heights only; not used by the reduction |

`Span`, `RowOver`, `OverClean` are not used, nor `PhiDrops`, `FewReturns` (both false), `StartLength`, `StartEnds`.

## Why

A good view is sound, or a homecoming.  In sound places no leader is outside, and the new target is not outside.  So once a
leader is inside it stays there, and a leader that is outside at the end of three epochs was outside all the time.  Then
every *Look* of a leader was at a homecoming or at a complete break, no follower got a new target except at a complete break,
and the leader stayed on **one** home line.  So all homecomings are to one row `M`, and all complete breaks are at the
height `M + 1/10`.  After two epochs every leader is on its home line, and every follower is at its target or goes down to
`M` at most.  In the third epoch either some leader looks at a homecoming, and this state is `Homing`; or all look at
complete breaks, and at its end the state is `Settled`.

**A leader with no *Look* in the stretch** is `Seen` and `Unseen` at once.  An epoch contains a *Look* of every robot, so this
does not occur in a stretch of one epoch; a *Look* at a complete break does not count for `LeadLooks`, and `inside_looks` shows
that there is none when all leaders are inside and `n` is even.

## What is left (a flat list)

1. `InsideEnds`, even `n`.  Every *Look* of a leader is at sound places for **some** own colour, every follower that moves saw
   sound places for some colours of the leaders.  To prove: after the old targets are used up, all pending targets belong to
   one `Ξ`.  `xi_close` is the first step: if `Ξ` changes by more than `1/2`, the followers that kept their heights, and were
   not on their way down, have one colour, so all others moved in between.  Missing: that targets taken in the stretch
   cannot move them so.
2. Then: a state in which all targets come from sound views with one `Ξ` is `Clean`.  The view may be sound only for a wrong
   own colour (final phase); by the search the followers then call the leader and it goes to its row, or its view gets bad.
3. `InsideEnds`, odd `n`: also a homecoming with the leader less than `1/3` from the middle base, which is not outside.

## Search: evidence, not a proof

Own C++ program with the literal rule, about 18 CPU-minutes, **doubles, tolerance `10⁻⁷`, not exact arithmetic**; the least
difference that was taken as different was `10⁻⁷` in the runs with `δ = 1/4`, so a wrong comparison is not excluded there.  Beam
search over stretches with only good views, scored by epochs before `Over`; the first state is **planted** (sound places for
one `Ξ`, with old targets and places of a second `Ξ`; one to four robots disturbed), so a run need not reach it, and more is
allowed than `SeenEnds` asks for.  A *Look* of a leader in a bad view is cut.

* Moves never stopped by the adversary: most epochs `4` (`n = 5`, `κ = 2`), `2` (`n = 6`, `κ = 2, 3`), `4` (`n = 7`, `κ = 3`),
  `1` (`n = 8`, `κ = 3`) and `2` (`n = 8`, `κ = 2`), `2` (`n = 9`).  With `δ = 1/4`: `5` (`n = 5`), `2` (`n = 6`).  No growth with `n`, no loop.
* The longest are final phases: an old last signal of a wrong colour, the leader comes, then the right colour calls.
* No stretch of this kind repeats the returns of task 7173; there one leader has both kinds of views.
* **Control**: the same program without the cut finds the rise of `phi` by `2` from the start of `SevenPhi.bad_run`.
* `n = 8, 9` were searched less; `n > 9` and more than three colours not at all.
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

namespace SevenSeen

open Settle (Cells facts_of le_mix mix_le lt_mix mix_lt out_zero out_side)
open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenReturns (Stay)

/-! ## Outside and not outside -/

section reals

variable {b u v β : ℝ}

theorem out_offs : Outside b u ↔ (b = 0 ∧ 1 / 3 ≤ offs b u) ∨ (b ≠ 0 ∧ 0 < offs b u) := by
  by_cases hb : b = 0
  · simp [Outside, offs, hb]
  · simp [Outside, offs, hb]

/-- Who is not further outside than a robot that is not outside, is not outside. -/
theorem not_out_mono (h : ¬ Outside b u) (h' : offs b v ≤ offs b u) : ¬ Outside b v := by
  rw [out_offs] at h ⊢
  rintro (⟨a, a'⟩ | ⟨a, a'⟩)
  · exact h (.inl ⟨a, a'.trans h'⟩)
  · exact h (.inr ⟨a, a'.trans_le h'⟩)

theorem out_of_wait (h : offs b u = 2 / 5) : Outside b u := by
  rw [out_offs, h]
  by_cases hb : b = 0
  · exact .inl ⟨hb, by norm_num⟩
  · exact .inr ⟨hb, by norm_num⟩

theorem not_out_mix (h0 : 0 ≤ β) (h1 : β ≤ 1) (hu : ¬ Outside b u) (hv : ¬ Outside b v) :
    ¬ Outside b (u + β * (v - u)) := by
  by_cases hb : b = 0
  · subst hb
    rw [out_zero, not_le, abs_lt] at hu hv ⊢
    exact ⟨lt_mix h0 h1 hu.1 hv.1, mix_lt h0 h1 hu.2 hv.2⟩
  · rw [out_side hb, not_lt] at hu hv ⊢
    have e : Real.sign b * (u + β * (v - u) - b) =
        Real.sign b * (u - b) + β * (Real.sign b * (v - b) - Real.sign b * (u - b)) := by ring
    rw [e]; exact mix_le h0 h1 hu hv

/-- **No signal point is outside**: signals are on the side of the own followers, less than `1/3` from the base column. -/
theorem sig_not_out {n κ k : ℕ} {Ξ : ℝ} (hb : Base n b) (hv : OnCol n v) (ho : Own b v) (hf : Foll n v) (k1 : 1 ≤ k)
    (k2 : k ≤ κ) : ¬ Outside b (sig n κ b Ξ v k).1 := by
  obtain ⟨i, s, hi, hi2, hs, rfl⟩ := col_offset hb hv ho hf
  rw [sig_eval n κ b Ξ k hi hs]
  obtain ⟨t0, t1⟩ := theta_mem hi hi2 k1 k2
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith, t1⟩
  have hsin := Real.sin_pos_of_pos_of_lt_pi t0 (by linarith [Real.pi_pos])
  have hsq := Real.sin_sq_add_cos_sq (theta n κ i k)
  have hc1 : Real.cos (theta n κ i k) < 1 := by nlinarith
  show ¬ Outside b (b + s * (Real.cos (theta n κ i k) / 3))
  generalize Real.cos (theta n κ i k) = q at hcos hc1
  by_cases h0 : b = 0
  · subst h0
    rw [out_zero, not_le, abs_lt]
    rcases hs with rfl | rfl <;> constructor <;> linarith
  obtain ⟨j, hj, e⟩ := hv
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have hb' : b = half n ∨ b = -half n := by
    unfold Base at hb
    split_ifs at hb with hodd
    · exact absurd hb h0
    · exact hb
  rw [out_side h0, not_lt]
  rcases hb' with hb' | hb'
  · have hpos : 0 < b := lt_of_le_of_ne (by rw [hb', hh]; linarith) (Ne.symm h0)
    rw [Real.sign_of_pos hpos]
    rcases hs with rfl | rfl
    · exfalso; linarith
    · linarith
  · have hneg : b < 0 := lt_of_le_of_ne (by rw [hb', hh]; linarith) h0
    rw [Real.sign_of_neg hneg]
    rcases hs with rfl | rfl
    · linarith
    · exfalso; linarith

/-- An end base is not the middle. -/
theorem base_ne {n : ℕ} (hn : 5 ≤ n) (ho : ¬ Odd n) (hb : Base n b) : b ≠ 0 := by
  have hr : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  unfold Base at hb
  rw [ite_eq_right ho] at hb
  rcases hb with h | h <;> intro h0 <;> linarith

end reals

/-! ## One *Look* -/

section units

variable {n m : ℕ} {K : Finset (Fin m)} {Q : GridView m} {b u σ β : ℝ} {t : ℝ × ℝ} {a : Fin m}

/-- **In a sound view a leader gets no destination outside its base.** -/
theorem sound_in (hσ : σ = 1 ∨ σ = -1) (h : Facts n K Q u) (hb : Base n b) (hw : Wide u b)
    (hone : ∀ q ∈ Q, ¬ Wide q.1.1 b) (hs : Sound n K (insert ((u, 0), a) Q)) (ht : Three.LeaderStep σ n K Q b u t) :
    ¬ Outside b t.1 := by
  have habs := SevenTrueBreaks.sound_near h hb hw hone hs ht
  have near : ∀ q ∈ Q, ∀ b', Base n b' → Wide q.1.1 b' → Near q.1.1 b' := fun q hq b' hb' hw' =>
    (hs.1 b' hb' q (Finset.mem_insert_of_mem hq) hw').1
  have hT : tidy n Q = Q := tidy_eq near
  have own := (hs.1 b hb _ (Finset.mem_insert_self _ _) hw).2
  have h0 := Settle.not_out_self b
  have sg : ∀ Ξ, ∀ q ∈ Q, Todo n K b Ξ q → ¬ Outside b (sigOf n K b Ξ q).1 := fun Ξ q hq hd => by
    refine sig_not_out hb ?_ hd.2.1 hd.1 (rk_pos (h.colour q hq)) (rk_le K q.2)
    obtain ⟨i, hi, ⟨hb', hw'⟩ | ⟨-, e⟩⟩ := h.col q hq
    · exact absurd (near q hq _ hb' hw') (hd.1 _ hb')
    · exact ⟨i, hi, e⟩
  have step : ∀ Ξ, SignalStep σ n K Q b u Ξ t → ¬ Outside b t.1 := by
    rintro Ξ (⟨-, ⟨-, q, hq, hd, -, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, ⟨-, q, hq, hd, -, rfl⟩ | ⟨-, rfl⟩⟩)
    · exact sg _ _ hq hd
    · exact own
    · exact sg _ _ hq hd
    · exact h0
  have old : Three.BreakMove σ n Q b u t → ¬ Outside b t.1 := by
    have far : ∀ x : ℝ, 1 / 3 < x → ¬ |b + outward σ b u * x - b| ≤ 1 / 3 := fun x hx => by
      rw [Settle.outward_abs hσ (by linarith)]; exact not_le.2 hx
    rintro ⟨w, -, ⟨-, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, ⟨-, l, -, -, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩⟩⟩⟩
    · exact absurd (by rw [mul_one_div]; exact habs) (far (1 / 2) (by norm_num))
    · exact absurd habs (far (2 / 5) (by norm_num))
    · exact own
    · exact own
    · exact own
  unfold Three.LeaderStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, rfl⟩ | ⟨-, ⟨-, hB⟩ | ⟨-, ⟨-, ⟨-, Ξ, -, ht⟩ | ⟨-, rfl⟩⟩ | ⟨-, ⟨-, Ξ, -, ht⟩ |
    ⟨-, ⟨-, Ξ, -, ⟨-, ht⟩ | ⟨-, rfl⟩⟩ | ⟨-, hB⟩⟩⟩⟩⟩
  · exact own
  · exact old hB
  · exact step Ξ ht
  · exact own
  · rcases ht with ⟨-, rfl⟩ | ⟨-, ⟨-, k, -, rfl⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩⟩
    · exact h0
    · exact h0
    · exact h0
    · exact own
  · exact step Ξ ht
  · exact h0
  · exact old hB

variable {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {i : Fin n} {z : ℝ × ℝ} {H : ℝ}

theorem home_iff : (∃ H, HomeAt n (Finset.univ.image x) H) ↔ ∃ H, HomeX x H :=
  ⟨fun ⟨_, h⟩ => ⟨_, (SevenOver.homeAt_iff (SevenSpan.image_iff x)).1 h⟩,
    fun ⟨H, h⟩ => ⟨H, (SevenOver.homeAt_iff (SevenSpan.image_iff x)).2 (by rwa [add_zero])⟩⟩

theorem wait_iff : (∃ h, WaitAt n (Finset.univ.image x) h) ↔ ∃ h, WaitX x h :=
  ⟨fun ⟨_, h⟩ => ⟨_, (SevenOver.waitAt_iff (SevenSpan.image_iff x)).1 h⟩,
    fun ⟨H, h⟩ => ⟨H, (SevenOver.waitAt_iff (SevenSpan.image_iff x)).2 (by rwa [add_zero])⟩⟩

/-- **A good *Look* of a leader**: a homecoming, and it goes home; a complete break, and it stays; or sound places, then no
leader is outside, and its target is not outside either. -/
theorem good_look (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x b i) (hL : SevenTrueBreaks.Sees col x i z)
    (hG : (∃ h, WaitX x h) ∨ (∃ H, HomeX x H) ∨
      ∃ a ∈ palette col, Sound n (palette col) (Finset.univ.image fun j => (x j, if j = i then a else col j))) :
    (∃ H, HomeX x H ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ z = partWay (x i) (b, H) β) ∨
    ((∃ h, WaitX x h) ∧ z = x i) ∨
    ((∀ b' l, Leads x b' l → ¬ Outside b' (x l).1) ∧ ¬ Outside b z.1) := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz⟩ := hL
  have hA := SevenSpan.pts_iff hQ
  have hc' : Cells (lower (x i).2 x) e := hc
  have hF : Facts n (palette col) Q (x i).1 := facts_of (x := lower (x i).2 x) hn hc' hQ
  rcases hs with ⟨-, H, hH, ⟨hu, -⟩ | ⟨-, b', hb', hw', rfl⟩⟩ | ⟨hH, ⟨-, h, hW, ⟨hu, -⟩ | ⟨-, rfl⟩⟩ | ⟨hW, hs⟩⟩
  · exact absurd hl.2 (hu b hl.1)
  · obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
    exact .inl ⟨_, (SevenOver.homeAt_iff hA).1 hH, β, b0, b1, hz⟩
  · exact absurd hl.2 (hu b hl.1)
  · refine .inr (.inl ⟨⟨_, (SevenOver.waitAt_iff hA).1 hW⟩, ?_⟩)
    rw [hz]; exact SevenSpan.way_self (x i) β
  have hW' : ¬ ∃ h, WaitX x h := fun ⟨h, h'⟩ => hW ⟨h - (x i).2, (SevenOver.waitAt_iff hA).2 (by rwa [sub_add_cancel])⟩
  have hH' : ¬ ∃ h, HomeX x h := fun ⟨h, h'⟩ => hH ⟨h - (x i).2, (SevenOver.homeAt_iff hA).2 (by rwa [sub_add_cancel])⟩
  obtain ⟨c₀, hc₀, hS₀⟩ := (hG.resolve_left hW').resolve_left hH'
  rcases hs with ⟨hu, -⟩ | ⟨-, b', hb', hw', hs⟩
  · exact absurd hl.2 (hu b hl.1)
  obtain rfl := wide_unique hn hb' hl.1 hw' hl.2
  have hone : ∀ q ∈ Q, ¬ Wide q.1.1 b' := fun q hq hw => by
    obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
    exact hj (SevenSpan.lead_one hn hc ⟨hb', hw⟩ hl)
  rcases hs with ⟨⟨c, hcK, hS⟩, ht⟩ | ⟨hno, -⟩
  · refine .inr (.inr ⟨fun b₁ l₁ hl₁ => ?_, ?_⟩)
    · by_cases hj : l₁ = i
      · rw [hj] at hl₁ ⊢
        exact (hS.1 b₁ hl₁.1 _ (Finset.mem_insert_self _ _) hl₁.2).2
      · exact (hS.1 b₁ hl₁.1 _ (Finset.mem_insert_of_mem (hQ.mem hj)) hl₁.2).2
    · have ht' := sound_in hσ hF hb' hw' hone hS ht
      rw [hz]
      exact not_out_mix b0 b1 (hS.1 b' hb' _ (Finset.mem_insert_self _ _) hw').2 ht'
  · refine absurd ⟨c₀, hc₀, ?_⟩ hno
    rw [Length.sight_insert _ hQ rfl]
    exact Length.sound_down _ hS₀

/-- **A *Look* of a follower while a leader is outside**: it stays, or the break is complete. -/
theorem outside_foll (hi : Inner n (x i).1) (hL : SevenTrueBreaks.Sees col x i z) (ho : ∃ b l, Leads x b l ∧ Outside b (x l).1) :
    z = x i ∨ ∃ h, WaitX x h ∧ h - 1 / 10 ≤ z.2 ∧ z.2 ≤ (x i).2 := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, rfl⟩ := hL
  have hA := SevenSpan.pts_iff hQ
  rcases hs with ⟨-, H, hH, ⟨-, rfl⟩ | ⟨hu, -⟩⟩ | ⟨-, ⟨-, h, hW, ⟨-, rfl⟩ | ⟨hu, -⟩⟩ | ⟨-, ⟨-, hs⟩ | ⟨hu, -⟩⟩⟩
  · exact .inl (SevenSpan.way_self (x i) β)
  · exact absurd hi hu
  · have hW := (SevenOver.waitAt_iff hA).1 hW
    have h1 := hW.2 i hi
    refine .inr ⟨_, hW, ?_, ?_⟩
    · show _ ≤ (x i).2 + β * (h - 1 / 10 + (x i).2 - (x i).2)
      exact le_mix b0 b1 h1 (by linarith)
    · show (x i).2 + β * (h - 1 / 10 + (x i).2 - (x i).2) ≤ _
      exact mix_le b0 b1 le_rfl (by linarith)
  · exact absurd hi hu
  · rcases hs with ⟨⟨c, -, f, -, hS⟩, -⟩ | ⟨-, rfl⟩
    · exfalso
      obtain ⟨b₀, l₀, hl₀, ho⟩ := ho
      have hne : l₀ ≠ i := fun h => hi b₀ hl₀.1 (h ▸ hl₀.2)
      have hm := Finset.mem_image_of_mem (fun q : (ℝ × ℝ) × Fin m => (q.1, if Inner n q.1.1 then q.2 else f q.1))
        (Finset.mem_insert_of_mem (b := (((x i).1, 0), c)) (hQ.mem hne))
      exact (hS.1 b₀ hl₀.1 _ hm hl₀.2).2 ho
    · exact .inl (SevenSpan.way_self (x i) β)
  · exact absurd hi hu

/-! ## The home line -/

/-- The target `z` of a leader at `a` is on the home line through `a`, not further outside, and not on the other side of
the middle base. -/
def HomeLine (b : ℝ) (a z : ℝ × ℝ) : Prop :=
  (0 ≤ offs b z.1 ∧ offs b z.1 ≤ offs b a.1) ∧ z.2 - offs b z.1 / 4 = a.2 - offs b a.1 / 4 ∧ (b = 0 → 0 ≤ a.1 * z.1)

theorem HomeLine.self {a : ℝ × ℝ} (h : 0 ≤ offs b a.1) : HomeLine b a a := ⟨⟨h, le_rfl⟩, rfl, fun _ => mul_self_nonneg _⟩

theorem HomeLine.move {a z : ℝ × ℝ} (h : HomeLine b a z) (b0 : 0 ≤ β) (b1 : β ≤ 1) :
    HomeLine b (partWay a z β) z ∧
      (partWay a z β).2 - offs b (partWay a z β).1 / 4 = a.2 - offs b a.1 / 4 := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
  have e1 : offs b (partWay a z β).1 = offs b a.1 + β * (offs b z.1 - offs b a.1) := SevenOver.offs_mix h4 b0 b1
  have e2 : (partWay a z β).2 = a.2 + β * (z.2 - a.2) := rfl
  have e3 : (partWay a z β).2 - offs b (partWay a z β).1 / 4 = a.2 - offs b a.1 / 4 := by
    rw [e1, e2]; linear_combination β * h3
  refine ⟨⟨⟨h1, ?_⟩, by rw [e3, h3], fun hb => ?_⟩, e3⟩
  · rw [e1]; exact le_mix b0 b1 h2 le_rfl
  · show 0 ≤ (a.1 + β * (z.1 - a.1)) * z.1
    nlinarith [mul_nonneg (sub_nonneg.2 b1) (h4 hb), mul_nonneg b0 (mul_self_nonneg z.1)]

/-- Who goes home goes on its home line. -/
theorem HomeLine.home (hH : HomeX x H) (hl : Leads x b i) (b0 : 0 ≤ β) (b1 : β ≤ 1) :
    HomeLine b (x i) (partWay (x i) (b, H) β) := by
  obtain ⟨⟨h1, -⟩, h2⟩ := hH.2.1 b i hl
  have hs : b = 0 → 0 ≤ (x i).1 * b := fun h => by rw [h, mul_zero]
  have e1 : offs b (partWay (x i) (b, H) β).1 = offs b (x i).1 + β * (offs b b - offs b (x i).1) := SevenOver.offs_mix hs b0 b1
  rw [SevenOver.offs_self] at e1
  have e2 : (partWay (x i) (b, H) β).2 = (x i).2 + β * (H - (x i).2) := rfl
  refine ⟨⟨?_, ?_⟩, ?_, fun hb => ?_⟩
  · rw [e1]; exact le_mix b0 b1 h1 le_rfl
  · rw [e1]; exact mix_le b0 b1 le_rfl h1
  · rw [e1, e2, h2]; ring
  · show 0 ≤ (x i).1 * ((x i).1 + β * (b - (x i).1))
    rw [hb]
    nlinarith [mul_nonneg (sub_nonneg.2 b1) (mul_self_nonneg (x i).1)]

end units

/-! ## In a run -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}

/-- A robot whose target changes looks. -/
theorem looks_of_new (hr : EAdmitted (axesAt δ) w.1 r) {t : ℕ} {i : Fin w.1.n}
    (h : aimAt r (t + 1) i ≠ aimAt r t i) : r.Looks t i :=
  looks_of_change_of hr h

/-- The setting: an admitted run of a team in a frame, with the cells `e` of the robots. -/
structure Team (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n) : Prop where
  adm : EAdmitted (axesAt δ) w.1 r
  n5 : 5 ≤ w.1.n
  two : ∃ i j, w.1.col i ≠ w.1.col j
  stay : ∀ t, Stay r α c e t

namespace Team

variable (D : Team r α c e)
include D

theorem cells (t : ℕ) : Cells (plc r α c t) e := fun j => ((D.stay t).2 j).1

theorem lead {t : ℕ} (t' : ℕ) {b : ℝ} {l : Fin w.1.n} (h : Leads (plc r α c t) b l) : Leads (plc r α c t') b l :=
  Settle.same_lead D.n5 (D.cells t) (D.cells t') h

theorem inner {t : ℕ} (t' : ℕ) {f : Fin w.1.n} (h : Inner w.1.n (plc r α c t f).1) : Inner w.1.n (plc r α c t' f).1 :=
  Settle.same_inner D.n5 (D.cells t) (D.cells t') h

theorem look {t : ℕ} {i : Fin w.1.n} (h : r.Looks t i) : tgt r α c t i = plc r α c t i ∧
    plc r α c (t + 1) = plc r α c t ∧ SevenTrueBreaks.Sees w.1.col (plc r α c t) i (tgt r α c (t + 1) i) := by
  have hFr := (D.stay t).framed
  have hx := hFr.inj D.n5
  have he := (D.stay t).2
  obtain ⟨z, σ, d, β, O, hi, hp, hg, hv, -, hσ, b0, b1, hz, -, hD⟩ :=
    (run_event D.adm (fun a b e => hx (congrArg (fun q : P => q 0) e))).2 i h
  obtain ⟨Q, s, hQ, hs, eD, hcD⟩ := step_units D.n5 D.two hFr (fun i => (he i).1) hv hσ hD
  refine ⟨by unfold plc tgt shape; rw [hi], by unfold plc; rw [hp], Q, σ, β, s, hσ, hQ, hs, b0, b1, ?_⟩
  have e1 : tgt r α c (t + 1) i = partWay (plc r α c t i) (spot w.1.n α c 0 d) β := by
    unfold plc tgt shape
    rw [hg, Function.update_self]
    exact shape_mix D.n5 (e i).isLt (he i).1 hcD b0 b1 hz
  rw [e1, ← eD]
  congr 1
  unfold plc shape spot
  refine Prod.ext rfl ?_
  simp only; ring

/-- **One event, for one robot**: it goes on towards its target, or it looks. -/
theorem one (t : ℕ) (i : Fin w.1.n) :
    (∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β ∧
      tgt r α c (t + 1) i = tgt r α c t i) ∨ r.Looks t i := by
  by_cases hl : r.Looks t i
  · exact .inr hl
  have ht : tgt r α c (t + 1) i = tgt r α c t i := by
    have : aimAt r (t + 1) i = aimAt r t i := by
      by_contra h; exact hl (looks_of_new D.adm h)
    unfold tgt shape; rw [this]
  have still : plc r α c (t + 1) i = plc r α c t i →
      ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ plc r α c (t + 1) i = partWay (plc r α c t i) (tgt r α c t i) β ∧
        tgt r α c (t + 1) i = tgt r α c t i := fun h =>
    ⟨0, le_rfl, zero_le_one, by rw [h]; unfold partWay; simp, ht⟩
  refine .inl ?_
  rcases SevenTrueBreaks.run_sees D.adm D.n5 D.two (D.stay t).framed with ⟨hx, -⟩ | ⟨j, β, b0, b1, hx, hj, -⟩ | ⟨j, -, hx, -, -⟩
  · exact still (by rw [hx])
  · by_cases hij : i = j
    · subst hij; exact ⟨β, b0, b1, hx, ht⟩
    · exact still (hj i hij)
  · exact still (by rw [hx])

omit D in
/-- What holds after each *Look* of a robot, and is kept, holds at the end of an epoch. -/
theorem after {P : ℕ → Prop} {s u : ℕ} (he : r.Epoch s u) (i : Fin w.1.n)
    (h : ∀ t, s ≤ t → t < u → P t ∨ r.Looks t i → P (t + 1)) : P u := by
  obtain ⟨a, d, sa, ad, du, hl, -⟩ := he.2 i
  have key : ∀ t, a + 1 ≤ t → t ≤ u → P t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact fun _ => h a sa (by omega) (.inr hl)
    | succ t ht ih => exact fun hu => h t (by omega) (by omega) (.inl (ih (by omega)))
  exact key u (by omega) le_rfl

omit D in
theorem keeps {P : ℕ → Prop} {s T : ℕ} (h : ∀ t, s ≤ t → t < T → P t → P (t + 1)) {a : ℕ} (sa : s ≤ a) (h0 : P a) :
    ∀ t, a ≤ t → t ≤ T → P t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact fun _ => h0
  | succ t ht ih => exact fun hT => h t (by omega) (by omega) (ih (by omega))

/-- What a leader does that has only good views. -/
theorem good {s T t : ℕ} {b : ℝ} {l : Fin w.1.n} (hG : ∀ l, SevenStartEnds.Seen r α c s T l) (h1 : s ≤ t) (h2 : t < T)
    (hl : Leads (plc r α c t) b l) (h : r.Looks t l) :
    (∃ H, HomeX (plc r α c t) H ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ tgt r α c (t + 1) l = partWay (plc r α c t l) (b, H) β) ∨
    ((∃ h, WaitX (plc r α c t) h) ∧ tgt r α c (t + 1) l = plc r α c t l) ∨
    ((∀ b' l, Leads (plc r α c t) b' l → ¬ Outside b' (plc r α c t l).1) ∧ ¬ Outside b (tgt r α c (t + 1) l).1) := by
  refine good_look D.n5 (D.cells t) hl (D.look h).2.2 ?_
  by_cases hW : ∃ h, WaitX (plc r α c t) h
  · exact .inl hW
  · refine .inr ((hG l t h1 h2 ⟨h, ⟨b, hl⟩, fun h' => hW (wait_iff.1 h')⟩).imp home_iff.1 id)

omit D in
/-- Place and target of the leader `l` with base `b` are not outside. -/
def _root_.MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven.SevenSeen.Inside
    (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (l : Fin w.1.n) (t : ℕ) : Prop :=
  ¬ Outside b (plc r α c t l).1 ∧ ¬ Outside b (tgt r α c t l).1

/-- **Who is inside stays inside**, as long as its views are good. -/
theorem inside_next {s T t : ℕ} {b : ℝ} {l : Fin w.1.n} (hG : ∀ l, SevenStartEnds.Seen r α c s T l) (h1 : s ≤ t)
    (h2 : t < T) (hl : Leads (plc r α c t) b l) (hI : Inside r α c b l t) : Inside r α c b l (t + 1) := by
  rcases D.one t l with ⟨β, b0, b1, hx, hy⟩ | h
  · refine ⟨?_, by rw [hy]; exact hI.2⟩
    rw [hx]; exact not_out_mix b0 b1 hI.1 hI.2
  · unfold Inside
    rw [(D.look h).2.1]
    refine ⟨hI.1, ?_⟩
    rcases D.good hG h1 h2 hl h with ⟨H, hH, β, b0, b1, hz⟩ | ⟨⟨h', hW⟩, -⟩ | ⟨-, hz⟩
    · rw [hz]; exact not_out_mono hI.1 (HomeLine.home hH hl b0 b1).1.2
    · exact absurd (out_of_wait (hW.1 b l hl).1) hI.1
    · exact hz

/-- After its first *Look* in the stretch a leader is inside, or it goes home on its home line. -/
theorem lead_next {s T t : ℕ} {b : ℝ} {l : Fin w.1.n} (hG : ∀ l, SevenStartEnds.Seen r α c s T l) (h1 : s ≤ t)
    (h2 : t < T) (hl : Leads (plc r α c t) b l)
    (hP : (Inside r α c b l t ∨ HomeLine b (plc r α c t l) (tgt r α c t l)) ∨ r.Looks t l) :
    Inside r α c b l (t + 1) ∨ HomeLine b (plc r α c (t + 1) l) (tgt r α c (t + 1) l) := by
  by_cases h : r.Looks t l
  · rw [(D.look h).2.1]
    rcases D.good hG h1 h2 hl h with ⟨H, hH, β, b0, b1, hz⟩ | ⟨⟨h', hW⟩, hz⟩ | ⟨ha, hz⟩
    · rw [hz]; exact .inr (HomeLine.home hH hl b0 b1)
    · rw [hz]; exact .inr (HomeLine.self (by rw [(hW.1 b l hl).1]; norm_num))
    · refine .inl ⟨?_, hz⟩
      rw [(D.look h).2.1]; exact ha b l hl
  · rcases hP.resolve_right h with hI | hL
    · exact .inl (D.inside_next hG h1 h2 hl hI)
    · obtain ⟨β, b0, b1, hx, hy⟩ := (D.one t l).resolve_right h
      rw [hx, hy]; exact .inr (hL.move b0 b1).1

/-- **Three epochs with only good views: the start is over, or all leaders are inside.** -/
theorem over_or_inside {s t₁ t₂ t₃ T : ℕ} (hG : ∀ l, SevenStartEnds.Seen r α c s T l) (E₁ : r.Epoch s t₁)
    (E₂ : r.Epoch t₁ t₂) (E₃ : r.Epoch t₂ t₃) (hT : t₃ ≤ T) :
    (∃ u ≤ t₃, Over r α c u) ∨ ∀ b l, Leads (plc r α c t₃) b l → Inside r α c b l t₃ := by
  by_cases hin : ∀ b l, Leads (plc r α c t₃) b l → Inside r α c b l t₃
  · exact .inr hin
  push Not at hin
  obtain ⟨b, l, hl₃, hn₃⟩ := hin
  left
  have s1 := E₁.1
  have s2 := E₂.1
  have s3 := E₃.1
  have hl : ∀ t, Leads (plc r α c t) b l := fun t => D.lead t hl₃
  -- the leader `l` is outside all the time, on one home line
  have P₁ := after (P := fun t => Inside r α c b l t ∨ HomeLine b (plc r α c t l) (tgt r α c t l)) E₁ l
    fun t h1 h2 h => D.lead_next hG h1 (by omega) (hl t) h
  have P₂ := keeps (P := fun t => Inside r α c b l t ∨ HomeLine b (plc r α c t l) (tgt r α c t l)) (s := s) (T := t₃)
    (fun t h1 h2 h => D.lead_next hG h1 (by omega) (hl t) (.inl h)) s1 P₁
  have never : ∀ t, t₁ ≤ t → t ≤ t₃ → ¬ Inside r α c b l t := fun t h1 h2 hI => hn₃
    (keeps (P := fun t => Inside r α c b l t) (s := s) (T := t₃) (fun t h1 h2 h => D.inside_next hG h1 (by omega) (hl t) h)
      (s1.trans h1) hI t₃ h2 le_rfl)
  have line : ∀ t, t₁ ≤ t → t ≤ t₃ → HomeLine b (plc r α c t l) (tgt r α c t l) := fun t h1 h2 =>
    (P₂ t h1 h2).resolve_left (never t h1 h2)
  have out : ∀ t, t₁ ≤ t → t ≤ t₃ → Outside b (plc r α c t l).1 := fun t h1 h2 => by
    by_contra ho
    exact never t h1 h2 ⟨ho, not_out_mono ho (line t h1 h2).1.2⟩
  obtain ⟨M, hM⟩ : ∃ M, M = (plc r α c t₁ l).2 - offs b (plc r α c t₁ l).1 / 4 := ⟨_, rfl⟩
  have level : ∀ t, t₁ ≤ t → t ≤ t₃ → (plc r α c t l).2 - offs b (plc r α c t l).1 / 4 = M :=
    keeps (P := fun t => (plc r α c t l).2 - offs b (plc r α c t l).1 / 4 = M) (s := t₁) (T := t₃) (fun t h1 h2 h => by
      rcases D.one t l with ⟨β, b0, b1, hx, -⟩ | hk
      · rw [hx, ((line t h1 h2.le).move b0 b1).2, h]
      · rw [(D.look hk).2.1, h]) le_rfl hM.symm
  have home : ∀ t, t₁ ≤ t → t ≤ t₃ → ∀ H, HomeX (plc r α c t) H → H = M := fun t h1 h2 H hH => by
    have := (hH.2.1 b l (hl t)).2
    linarith [level t h1 h2]
  have wait : ∀ t, t₁ ≤ t → t ≤ t₃ → ∀ h, WaitX (plc r α c t) h → h = M + 1 / 10 := fun t h1 h2 h hW => by
    obtain ⟨a, a'⟩ := hW.1 b l (hl t)
    have := level t h1 h2
    rw [a, a'] at this
    linarith
  -- all leaders look only at homecomings and complete breaks
  have looks : ∀ t, t₁ ≤ t → t < t₃ → ∀ b' l', Leads (plc r α c t) b' l' → r.Looks t l' →
      (∃ H, HomeX (plc r α c t) H ∧ ∃ β, 0 ≤ β ∧ β ≤ 1 ∧ tgt r α c (t + 1) l' = partWay (plc r α c t l') (b', H) β) ∨
        ((∃ h, WaitX (plc r α c t) h) ∧ tgt r α c (t + 1) l' = plc r α c t l') := fun t h1 h2 b' l' hl' hk => by
    rcases D.good hG (by omega) (by omega) hl' hk with h | h | ⟨h, -⟩
    · exact .inl h
    · exact .inr h
    · exact absurd (out t h1 h2.le) (h b l (hl t))
  have lines : ∀ t, t₂ ≤ t → t ≤ t₃ → ∀ b' l', Leads (plc r α c t) b' l' →
      HomeLine b' (plc r α c t l') (tgt r α c t l') := fun t h1 h2 b' l' hl' => by
    have st : ∀ t, t₁ ≤ t → t < t₃ → HomeLine b' (plc r α c t l') (tgt r α c t l') ∨ r.Looks t l' →
        HomeLine b' (plc r α c (t + 1) l') (tgt r α c (t + 1) l') := fun t h1 h2 h => by
      have hl' := D.lead t hl'
      by_cases hk : r.Looks t l'
      · rw [(D.look hk).2.1]
        rcases looks t h1 h2 b' l' hl' hk with ⟨H, hH, β, b0, b1, hz⟩ | ⟨⟨h', hW⟩, hz⟩
        · rw [hz]; exact HomeLine.home hH hl' b0 b1
        · rw [hz]; exact HomeLine.self (by rw [(hW.1 b' l' hl').1]; norm_num)
      · obtain ⟨β, b0, b1, hx, hy⟩ := (D.one t l').resolve_right hk
        rw [hx, hy]; exact ((h.resolve_right hk).move b0 b1).1
    exact keeps (P := fun t => HomeLine b' (plc r α c t l') (tgt r α c t l')) (s := t₁) (T := t₃)
      (fun t h1 h2 h => st t h1 h2 (.inl h)) s2
      (after (P := fun t => HomeLine b' (plc r α c t l') (tgt r α c t l')) E₂ l' fun t h1 h2 h => st t h1 (by omega) h) t h1 h2
  -- the followers stay, or go down to the height `M`
  have folls : ∀ t, t₂ ≤ t → t ≤ t₃ → ∀ f, Inner w.1.n (plc r α c t f).1 →
      tgt r α c t f = plc r α c t f ∨ (M ≤ (tgt r α c t f).2 ∧ (tgt r α c t f).2 ≤ (plc r α c t f).2) :=
      fun t h1 h2 f hf => by
    have st : ∀ t, t₁ ≤ t → t < t₃ →
        (tgt r α c t f = plc r α c t f ∨ (M ≤ (tgt r α c t f).2 ∧ (tgt r α c t f).2 ≤ (plc r α c t f).2)) ∨ r.Looks t f →
        tgt r α c (t + 1) f = plc r α c (t + 1) f ∨
          (M ≤ (tgt r α c (t + 1) f).2 ∧ (tgt r α c (t + 1) f).2 ≤ (plc r α c (t + 1) f).2) := fun t h1 h2 h => by
      by_cases hk : r.Looks t f
      · rw [(D.look hk).2.1]
        rcases outside_foll (D.inner t hf) (D.look hk).2.2 ⟨b, l, hl t, out t h1 h2.le⟩ with hz | ⟨h', hW, hz, hz'⟩
        · exact .inl hz
        · have := wait t h1 h2.le h' hW
          exact .inr ⟨by linarith, hz'⟩
      · obtain ⟨β, b0, b1, hx, hy⟩ := (D.one t f).resolve_right hk
        rw [hx, hy]
        rcases h.resolve_right hk with h | ⟨h, h'⟩
        · left; rw [h, mix_self]
        · exact .inr ⟨h, le_mix b0 b1 h' le_rfl⟩
    exact keeps (P := fun t => tgt r α c t f = plc r α c t f ∨ (M ≤ (tgt r α c t f).2 ∧ (tgt r α c t f).2 ≤ (plc r α c t f).2))
      (s := t₁) (T := t₃) (fun t h1 h2 h => st t h1 h2 (.inl h)) s2
      (after (P := fun t => tgt r α c t f = plc r α c t f ∨
        (M ≤ (tgt r α c t f).2 ∧ (tgt r α c t f).2 ≤ (plc r α c t f).2)) E₂ f fun t h1 h2 h => st t h1 (by omega) h) t h1 h2
  by_cases hh : ∃ a H, t₂ ≤ a ∧ a < t₃ ∧ HomeX (plc r α c a) H
  · -- a homecoming that no pending move spoils
    obtain ⟨a, H, h1, h2, hH⟩ := hh
    have eH := home a (by omega) h2.le H hH
    refine ⟨a, h2.le, .inr (.inr ⟨H, ?_, fun f hf => ?_, fun b' l' hl' => ?_⟩)⟩
    · exact (SevenOver.homeAt_iff (n := w.1.n) (H := H) (v := 0) (SevenSpan.image_iff (plc r α c a))).2 (by rwa [add_zero])
    · have h3 := hH.1 f hf
      rcases folls a h1 h2.le f hf with h | ⟨h, h'⟩
      · exact (congrArg Prod.snd h).trans h3
      · exact le_antisymm (h'.trans h3.le) (eH ▸ h)
    · obtain ⟨h3, h4, -⟩ := lines a h1 h2.le b' l' hl'
      have h5 := (hH.2.1 b' l' hl').2
      exact ⟨h3, by show (tgt r α c a l').2 = H + offs b' (tgt r α c a l').1 / 4; linarith⟩
  · -- all leaders wait
    have waits : ∀ b' l', Leads (plc r α c t₃) b' l' → offs b' (plc r α c t₃ l').1 = 2 / 5 ∧
        tgt r α c t₃ l' = plc r α c t₃ l' ∧ (plc r α c t₃ l').2 = M + 1 / 10 := fun b' l' hl' =>
      after (P := fun t => offs b' (plc r α c t l').1 = 2 / 5 ∧ tgt r α c t l' = plc r α c t l' ∧
        (plc r α c t l').2 = M + 1 / 10) E₃ l' fun t h1 h2 h => by
      have hl' := D.lead t hl'
      by_cases hk : r.Looks t l'
      · rw [(D.look hk).2.1]
        rcases looks t (by omega) h2 b' l' hl' hk with ⟨H, hH, -⟩ | ⟨⟨h', hW⟩, hz⟩
        · exact absurd ⟨t, H, h1, h2, hH⟩ hh
        · obtain ⟨a, a'⟩ := hW.1 b' l' hl'
          exact ⟨a, hz, a'.trans (wait t (by omega) h2.le h' hW)⟩
      · obtain ⟨β, b0, b1, hx, hy⟩ := (D.one t l').resolve_right hk
        obtain ⟨a, a', a''⟩ := h.resolve_right hk
        rw [a', mix_self] at hx
        rw [hx, hy]; exact ⟨a, a', a''⟩
    obtain ⟨a, d, h1, h3, h2, hk, -⟩ := E₃.2 l
    have h2 : a < t₃ := by omega
    obtain ⟨h', hW⟩ : ∃ h, WaitX (plc r α c a) h := by
      rcases looks a (by omega) h2 b l (hl a) hk with ⟨H, hH, -⟩ | ⟨hW, -⟩
      · exact absurd ⟨a, H, h1, h2, hH⟩ hh
      · exact hW
    have eh := wait a (by omega) h2.le h' hW
    have floor : ∀ f, Inner w.1.n (plc r α c t₃ f).1 → M ≤ (plc r α c t₃ f).2 ∧ M ≤ (tgt r α c t₃ f).2 := fun f hf => by
      refine keeps (P := fun t => M ≤ (plc r α c t f).2 ∧ M ≤ (tgt r α c t f).2) (s := a) (T := t₃)
        (fun t g1 g2 h => ?_) le_rfl ?_ t₃ h2.le le_rfl
      · by_cases hk : r.Looks t f
        · rw [(D.look hk).2.1]
          refine ⟨h.1, ?_⟩
          rcases outside_foll (D.inner t hf) (D.look hk).2.2 ⟨b, l, hl t, out t (by omega) g2.le⟩ with hz | ⟨h', hW, hz, -⟩
          · rw [hz]; exact h.1
          · have := wait t (by omega) g2.le h' hW
            linarith
        · obtain ⟨β, b0, b1, hx, hy⟩ := (D.one t f).resolve_right hk
          rw [hx, hy]; exact ⟨le_mix b0 b1 h.1 h.2, h.2⟩
      · have h4 : M ≤ (plc r α c a f).2 := by linarith [hW.2 f (D.inner a hf)]
        refine ⟨h4, ?_⟩
        rcases folls a h1 h2.le f (D.inner a hf) with h | h
        · rw [h]; exact h4
        · exact h.1
    refine ⟨t₃, le_rfl, .inr (.inl fun b' l' hl' => ?_)⟩
    obtain ⟨a1, a2, a3⟩ := waits b' l' hl'
    refine ⟨⟨a1, ?_⟩, fun f hf => ?_⟩
    · show offs b' (tgt r α c t₃ l').1 = 2 / 5
      rw [a2]; exact a1
    · obtain ⟨g1, g2⟩ := floor f hf
      show (plc r α c t₃ l').2 - 1 / 10 ≤ (plc r α c t₃ f).2 ∧ (plc r α c t₃ l').2 - 1 / 10 ≤ (tgt r α c t₃ f).2
      rw [a3]; constructor <;> linarith

/-- **With all leaders inside the break is not complete, and for even `n` the places are no homecoming.** -/
theorem inside_view {t : ℕ} (hI : ∀ b l, Leads (plc r α c t) b l → Inside r α c b l t) :
    (¬ ∃ h, WaitX (plc r α c t) h) ∧ (¬ Odd w.1.n → ¬ ∃ H, HomeX (plc r α c t) H) := by
  constructor
  · rintro ⟨h, hW⟩
    obtain ⟨b, l, hl⟩ := Settle.lead_ex D.n5 (D.cells t)
    exact (hI b l hl).1 (out_of_wait (hW.1 b l hl).1)
  · rintro ho ⟨H, hH⟩
    obtain ⟨b, l, hl, hne⟩ := hH.2.2
    have hb : b ≠ 0 := SevenSeen.base_ne D.n5 ho hl.1
    have h0 := (hH.2.1 b l hl).1.1
    refine hne (SevenOver.offs_zero (le_antisymm ?_ h0))
    by_contra hlt
    exact (hI b l hl).1 (out_offs.2 (.inr ⟨hb, not_le.1 hlt⟩))

/-- **Every leader looks at sound places in every epoch** of a stretch with only good views and all leaders inside, for
even `n`: so no leader is without a *Look* there. -/
theorem inside_looks {s T u v : ℕ} (hG : ∀ l, SevenStartEnds.Seen r α c s T l) (hu : s ≤ u) (hv : v ≤ T) (E : r.Epoch u v)
    (hI : ∀ t, u ≤ t → t ≤ v → ∀ b l, Leads (plc r α c t) b l → Inside r α c b l t) (ho : ¬ Odd w.1.n) {b : ℝ}
    {l : Fin w.1.n} (hl : Leads (plc r α c u) b l) :
    ∃ t, u ≤ t ∧ t < v ∧ LeadLooks r α c t l ∧ ∃ a ∈ palette w.1.col, Sound w.1.n (palette w.1.col)
      (Finset.univ.image fun i => (plc r α c t i, if i = l then a else w.1.col i)) := by
  obtain ⟨a, d, h1, h3, h2, hk, -⟩ := E.2 l
  obtain ⟨g1, g2⟩ := D.inside_view (hI a h1 (by omega))
  have hL : LeadLooks r α c a l := ⟨hk, ⟨b, D.lead a hl⟩, fun h => g1 (wait_iff.1 h)⟩
  exact ⟨a, h1, by omega, hL, (hG l a (by omega) (by omega) hL).resolve_left fun h => g2 ho (home_iff.1 h)⟩

end Team

/-- From a start that is a frame, the setting. -/
theorem team_of (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) : ∃ e, Team r α c e := by
  obtain ⟨e, h⟩ := SevenReturns.stay_start hδ hr hn h2 hF
  exact ⟨e, hr, hn, h2, fun t => SevenReturns.stay_run hr hn h2 h t (Nat.zero_le t)⟩

/-- The size of a start is at least one epoch. -/
theorem size_pos (hδ : 0 < δ) (w : SepWorld) : 1 ≤ SevenStartEnds.size δ w.1 := by
  have h := n_le_epochs hδ w
  have hn := w.2.1
  by_contra h0
  have h0 : ⌈height w.1 / δ⌉₊ + ⌈width w.1 / δ⌉₊ = 0 := by
    have : SevenStartEnds.size δ w.1 = 0 := by omega
    exact this
  unfold epochs at h
  rw [h0, mul_zero] at h
  omega

/-- **Three epochs with only good views while some leader is still outside at their end: the start is over.** -/
theorem over_of_outside (hδ : 0 < δ) (hr : EAdmitted (axesAt δ) w.1 r) (hn : 5 ≤ w.1.n)
    (h2 : ∃ i j, w.1.col i ≠ w.1.col j) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) {s T : ℕ}
    (hE : r.EpochsBetween 3 s T) (hG : ∀ l, SevenStartEnds.Seen r α c s T l)
    (ho : ∃ b l, Leads (plc r α c T) b l ∧ ¬ Inside r α c b l T) : ∃ u ≤ T, Over r α c u := by
  obtain ⟨e, D⟩ := team_of hδ hr hn h2 hF
  obtain ⟨t₁, E₁, t₂, E₂, t₃, E₃, h⟩ := hE
  have h : t₃ ≤ T := h
  rcases D.over_or_inside hG E₁ E₂ E₃ h with ⟨u, hu, hO⟩ | hI
  · exact ⟨u, hu.trans h, hO⟩
  · obtain ⟨b, l, hl, hno⟩ := ho
    have s1 := E₁.1
    have s2 := E₂.1
    have s3 := E₃.1
    exact absurd (Team.keeps (P := fun t => Inside r α c b l t) (s := s) (T := T)
      (fun t h1 h2 h => D.inside_next hG h1 h2 (D.lead t hl) h) (by omega) (hI b l (D.lead t₃ hl)) T h le_rfl) hno

end runs

/-! ## The `Ξ` of two sound views

A follower in sound places is on `Ξ`, or within `1/4` of its row, or on its way down while its leader holds the signal. -/

section xi

variable {m : ℕ} {K : Finset (Fin m)} {Ξ Ξ' : ℝ} {q q' : (ℝ × ℝ) × Fin m}

/-- **One follower at one height under two `Ξ`**: they differ by at most `1/2`, or by the distance of its row, up to `1/4`. -/
theorem xi_one (h : q.1.2 = Ξ ∨ |off K Ξ q| ≤ 1 / 4) (h' : q.1.2 = Ξ' ∨ |off K Ξ' q| ≤ 1 / 4) :
    |Ξ' - Ξ| ≤ 1 / 2 ∨ |(|Ξ' - Ξ|) - (rk K q.2 + 1 / 2)| ≤ 1 / 4 := by
  have hk : (0 : ℝ) ≤ rk K q.2 := Nat.cast_nonneg _
  unfold off row at h h'
  rcases h with h | h <;> rcases h' with h' | h'
  · left; rw [← h, ← h', sub_self, abs_zero]; norm_num
  · right
    obtain ⟨a, a'⟩ := abs_le.1 h'
    rw [abs_of_nonneg (show 0 ≤ Ξ' - Ξ by linarith), abs_le]
    constructor <;> linarith
  · right
    obtain ⟨a, a'⟩ := abs_le.1 h
    rw [abs_of_nonpos (show Ξ' - Ξ ≤ 0 by linarith), abs_le]
    constructor <;> linarith
  · left
    obtain ⟨a, a'⟩ := abs_le.1 h
    obtain ⟨d, d'⟩ := abs_le.1 h'
    rw [abs_le]
    constructor <;> linarith

/-- **Two followers of different colours fix `Ξ` up to `1/2`**: so if `Ξ` changes by more, all followers that kept their
heights, and were not on their way down, have one colour. -/
theorem xi_close (hq : q.2 ∈ K) (hq' : q'.2 ∈ K) (hne : q.2 ≠ q'.2) (h : q.1.2 = Ξ ∨ |off K Ξ q| ≤ 1 / 4)
    (h1 : q.1.2 = Ξ' ∨ |off K Ξ' q| ≤ 1 / 4) (h' : q'.1.2 = Ξ ∨ |off K Ξ q'| ≤ 1 / 4)
    (h1' : q'.1.2 = Ξ' ∨ |off K Ξ' q'| ≤ 1 / 4) : |Ξ' - Ξ| ≤ 1 / 2 := by
  rcases xi_one h h1 with a | a
  · exact a
  rcases xi_one h' h1' with d | d
  · exact d
  exfalso
  have hr : rk K q.2 ≠ rk K q'.2 := fun e => hne (rk_inj hq hq' e)
  obtain ⟨a1, a2⟩ := abs_le.1 a
  obtain ⟨d1, d2⟩ := abs_le.1 d
  rcases lt_or_gt_of_ne hr with hlt | hlt
  · have : (rk K q.2 : ℝ) + 1 ≤ rk K q'.2 := by exact_mod_cast hlt
    linarith
  · have : (rk K q'.2 : ℝ) + 1 ≤ rk K q.2 := by exact_mod_cast hlt
    linarith

/-- **In two services two followers of different colours fix `Ξ` exactly.** -/
theorem xi_same (hq : q.2 ∈ K) (hq' : q'.2 ∈ K) (hne : q.2 ≠ q'.2) (h : Good K Ξ q) (h1 : Good K Ξ' q)
    (h' : Good K Ξ q') (h1' : Good K Ξ' q') : Ξ' = Ξ := by
  have weak : ∀ {X p}, Good K X p → p.1.2 = X ∨ |off K X p| ≤ 1 / 4 := fun h => h.imp id fun h => by
    rw [SevenTrueBreaks.off_zero h, abs_zero]; norm_num
  have hc := abs_le.1 (xi_close hq hq' hne (weak h) (weak h1) (weak h') (weak h1'))
  have hk : (1 : ℝ) ≤ rk K q.2 := by exact_mod_cast rk_pos hq
  unfold Good Right row at h h1
  rcases h with h | h <;> rcases h1 with h1 | h1 <;> linarith [hc.1, hc.2]

end xi

/-! ## The reduction -/

/-- **What is left of `SeenEnds`**, STATED ONLY: stretches in which all leaders have only good views and no leader has a
place or a target outside its base. -/
def InsideEnds : Prop := SevenStartEnds.EndsWhen fun r α c s T => (∀ l, SevenStartEnds.Seen r α c s T l) ∧
  ∀ t, s ≤ t → t ≤ T → ∀ b l, Leads (plc r α c t) b l → Inside r α c b l t

/-- **`SeenEnds` from its inner part**, with the constant `C + 3`. -/
theorem seenEnds_of (h : InsideEnds) : SevenStartEnds.SeenEnds := by
  obtain ⟨C, h⟩ := h
  refine ⟨3 + C, fun δ hδ w hn h2 r hr α c hF s T hE hG => ?_⟩
  obtain ⟨e, D⟩ := team_of hδ hr hn h2 hF
  rw [add_mul] at hE
  obtain ⟨u, h1, h3⟩ := epochs_add _ hE
  have h1 := epochs_fewer h1 (show 3 ≤ 3 * SevenStartEnds.size δ w.1 by have := size_pos hδ w; omega)
  have huT := epochs_le h3
  have hsu := epochs_le h1
  by_cases hin : ∀ b l, Leads (plc r α c u) b l → Inside r α c b l u
  · refine h δ hδ w hn h2 r hr α c hF u T h3 ⟨fun l t a b => hG l t (hsu.trans a) b, fun t a b b' l hl => ?_⟩
    exact Team.keeps (P := fun t => Inside r α c b' l t) (s := s) (T := T)
      (fun t h1 h2 h => D.inside_next hG h1 h2 (D.lead t hl) h) hsu (hin b' l (D.lead u hl)) t a b
  · push Not at hin
    obtain ⟨v, hv, hO⟩ := over_of_outside hδ hr hn h2 hF h1 (fun l t a b => hG l t a (b.trans_le huT)) hin
    exact ⟨v, hv.trans huT, hO⟩

/-- **The inner part is all that is left.** -/
theorem seenEnds_iff : SevenStartEnds.SeenEnds ↔ InsideEnds :=
  ⟨fun ⟨C, h⟩ => ⟨C, fun δ hδ w hn h2 r hr α c hF s T hE hS => h δ hδ w hn h2 r hr α c hF s T hE hS.1⟩, seenEnds_of⟩

end SevenSeen

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

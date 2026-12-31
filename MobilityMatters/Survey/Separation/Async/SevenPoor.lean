module

public import MobilityMatters.Survey.Separation.Async.SevenNotRich

@[expose] public section

/-!
# Even teams that are `Poor`: which height the views read (our revised program, seventh revision)

Hub task 7419, after task 7401 (`SevenNotRich`).  This is about **our** seventh revision (`RevisedSeven.lean`) of the program for
[Flocchini2025Separation], Theorem 2 (pp. 186-189: the algorithm with its signals, p. 188), never about the printed program: nothing here says
that the paper is right or wrong.  No survey row is booked.

`SevenNotRich.poor_fails` refutes the predicate `SevenRowsNear.Reads` for `Poor` teams, but only through a leader that is near the signal points and on
none of them.  Here the question is asked with exact signal points.

## Results (even `n`)

* `Exact`, the weaker predicate: as `Reads`, but in the field `own` the leader is exactly on the signal point that calls the follower `i`, and `i` is
  where it obeys.  `exact_of_reads`: it is weaker.
* `loose_wrong` (item 1), **a robot really reads a wrong height**.  For every `Loose` team of an even number `n ≥ 6` of robots with two colours there is
  an idle start, `OnRows` for the height `0` and open, at which `Exact` fails for `0`: a follower `i` with an open gate is called under the height `1/4`,
  to the row of a colour `c` that is not its own.  In every admitted run from it, if `i` looks while the places are those of the start, its new target is
  on the way to the row of `c` under `1/4`, which is no row under `0` (`wrong_row`).  There is an admitted run in which `i` looks first, so this is also the
  admitted run that follows the wrong height, asked for in item 2.
* `loose_eight`: every team of 6 or 8 robots is `Loose`, whatever the colours are.  So `Exact` fails for all these teams.
* `ten_between` (part of item 3): a team of ten robots that is `Loose` and neither `Mixed` nor `Poor`.  So for some teams between the two classes
  `Exact`, and with it `Reads`, fails too.
* **What `wrong` means here.**  The same start is `OnRows` for `1/4` too, and every sound view of it gives `1/4` (last two clauses of `loose_wrong`).
  This is not an accident:
  * `read_rows`: if a follower is called under `X`, stands where it obeys and has an open gate, the followers are `OnRows` for `X`;
  * `one_height`: while a follower is called under `X`, every sound view, of any robot, gives `X`;
  * `two_called`: if some robot has a sound view, the calls in both halves are under one height.

  So in a start of a `Loose` team the height `Ξ` of `OnRows` need not be unique, and the program may take another one than the `Ξ` in the
  hypothesis.  At one time two robots do not act on calls under different heights.  A proof for these teams should fix `Ξ` by what is read, not by `OnRows`.

## Why

**The start** (`Trap`).  `Loose`: in each half all followers but two are the closest ones of their colour for some base, and `OnRows` lets such a
follower be `1/4` off its row.  Put these on their rows under `1/4`.  One of the two others may be anywhere (`OnRows` allows one exception in each half): put it
on its row under `1/4` too.  The last one, `i` or `i'`, is on `0`.  The leader of `i'` is on the signal point of `i'` under `1/4`.  The leader of `i`
is on the signal point under `1/4` that sends `i` to the row of `c`.
* `Trap.gate`: a follower does not know its colour.  If `i` takes `c` for it, the places are those of a service under `1/4`; so its gate is open.
* `Trap.not_sound`: with the true colours the places are not sound, so the start is open.
* `called_step`: a called follower with an open gate goes to the row of the signal, exactly.

**One height** (`one_height`).  The leader is off its base line, so in a sound view under `Y` it is on a ray, at most `1/3` from `Y`; so `X` and `Y` differ by at
most `2/3`.  A second follower of the half is on `X` or its row, and on `Y` or its row (else the leader would be on its signal point), and these
heights differ by `0`, or by at least `1/2` in a direction that the place of the leader excludes.

## What was checked, and what is assumed

| Statement | Status |
|---|---|
| `loose_wrong` (`hn : 6 ≤ n`, `hodd` (`n` even), `h2` (two colours), `ht` (each colour on two robots, a rule of the model), `hL : Loose`, `hδ : 0 < δ`) | PROVED here, for our revised program |
| `exact_of_reads` (`hn : 5 ≤ n`, `hodd`, `h : Reads`) | PROVED here |
| `loose_eight` (`hn : 5 ≤ n`, `hodd`, `h8 : n ≤ 8`), `ten_between`, `Bright.loose`, `Bright.not_mixed`, `Bright.not_poor` | PROVED here; statements on teams, no run |
| `one_height`, `two_called` (`hn : 6 ≤ n`, `hodd`, `hc : Cells`, `H : Called`, `hV : Shows`, `hP` (colours of the team), `hX` (a service or a final phase)) | PROVED here; places at one time, no run |
| `read_rows` (`hn`, `hodd`, `hc`, `H : Called`, `h1`, `h2` (`i` is where it obeys), `hQ : Sight`, `hG : Gate`) | PROVED here; places at one time, no run |
| `called_step` (as `read_rows`, with `5 ≤ n` and `hs : GridStep`) | PROVED here |
| All calls and sound views of one open run are under one height | NOT PROVED; the search found no exception |
| The runs from these starts get over | NOT PROVED; in the search all did |
| Theorem 2 of the paper | NOT STATED here |

**Search** (C++, all rules of our program literally, idle open `OnRows` starts for `0`, random schedulers, 7 CPU-minutes; `n = 6` with 2 and 3 colours,
`n = 8` with 2, 3, 4, `n = 10` with 2, 4).  For each run the heights were noted under which a robot changed its target while the start was open.  2905824 runs:
in 2100 the only height was not `0`, in **none** were there two heights, and all runs got over, within 11 epochs.  The theorems do not use the search.

## What still separates this from the row

* `Loose` teams: that the height that is read first is kept as long as the start is open, and that the start gets over.  By `read_rows` and the
  search, the statement to try is: from the first call on, `Exact` holds for the height of this call.
* Teams that are neither `Loose` nor `Mixed`.  For two colours and `n = 14, 16` nothing is proved here: `Loose` is a sufficient class for the
  counterexample and is not shown to be the largest.
* Odd `n`, and starts that are not `OnRows`.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program), of which this is a revision.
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

namespace SevenPoor

open Settle (Cells)
open SevenReturns (sign_sq)
open SevenOver (HomeX homeAt_iff waitAt_iff view_pts Looking)
open SevenCalls (Even even_of)
open SevenRowGroups (Fol Far Ex colOf Shows fol_iff at_col on_col half_pos ne_zero foll_far sig_point sig_shift shows_gate offs_base)
open SevenRowCalm (AtRow)
open SevenRowsNear (Reads OnRows at_row rowOf_eq foll_of good_iff desc_one sig_right)
open SevenNotRich (Mixed Poor points fold_points shape_points framed_points points_inj team lead_at)

/-! ## The followers of a half, counted from the base -/

section index

variable {n m : ℕ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {b : ℝ} {f i : Fin n}

/-- `f` is a follower of the half of `b`. -/
def In (e : Fin n ≃ Fin n) (b : ℝ) (f : Fin n) : Prop := Fol e f ∧ Own b (colOf e f)

theorem in_right (hn : 5 ≤ n) (hodd : ¬ Odd n) : In e (half n) f ↔ n ≤ 2 * ((e f : Fin n) : ℕ) ∧ ((e f : Fin n) : ℕ) + 1 < n := by
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have h0 := half_pos hn
  have ev : n % 2 = 0 := by rw [Nat.not_odd_iff_even] at hodd; exact Nat.even_iff.1 hodd
  have hlt := (e f).isLt
  constructor
  · rintro ⟨h1, h2⟩
    have h2 : 0 ≤ (((e f : Fin n) : ℕ) - half n) * half n := h2
    have h3 : half n ≤ ((e f : Fin n) : ℕ) := by nlinarith
    have h4 : n ≤ 2 * ((e f : Fin n) : ℕ) + 1 := by
      exact_mod_cast (show (n : ℝ) ≤ 2 * (((e f : Fin n) : ℕ) : ℝ) + 1 by rw [hh] at h3; linarith)
    refine ⟨by omega, lt_of_le_of_ne hlt fun h => h1 ((base_even hodd).2 (.inl ?_))⟩
    have h5 : (((e f : Fin n) : ℕ) : ℝ) + 1 = n := by exact_mod_cast h
    show (((e f : Fin n) : ℕ) : ℝ) - half n = half n
    rw [hh]; linarith
  · rintro ⟨h1, h2⟩
    have h3 : (n : ℝ) ≤ 2 * (((e f : Fin n) : ℕ) : ℝ) := by exact_mod_cast h1
    have h4 : (((e f : Fin n) : ℕ) : ℝ) + 2 ≤ n := by exact_mod_cast h2
    refine ⟨fun h => ?_, ?_⟩
    · rcases (base_even hodd).1 h with h | h <;> unfold colOf at h <;> rw [hh] at h <;> linarith
    · show 0 ≤ (((e f : Fin n) : ℕ) - half n) * half n
      exact mul_nonneg (by rw [hh]; linarith) h0.le

theorem in_left (hn : 5 ≤ n) (hodd : ¬ Odd n) : In e (-half n) f ↔ 1 ≤ ((e f : Fin n) : ℕ) ∧ 2 * ((e f : Fin n) : ℕ) < n := by
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have h0 := half_pos hn
  have ev : n % 2 = 0 := by rw [Nat.not_odd_iff_even] at hodd; exact Nat.even_iff.1 hodd
  have hlt := (e f).isLt
  constructor
  · rintro ⟨h1, h2⟩
    have h2 : 0 ≤ (((e f : Fin n) : ℕ) - half n) * -half n := h2
    have h3 : (((e f : Fin n) : ℕ) : ℝ) ≤ half n := by nlinarith
    have h4 : 2 * ((e f : Fin n) : ℕ) + 1 ≤ n := by
      exact_mod_cast (show 2 * (((e f : Fin n) : ℕ) : ℝ) + 1 ≤ (n : ℝ) by rw [hh] at h3; linarith)
    refine ⟨Nat.one_le_iff_ne_zero.2 fun h => h1 ((base_even hodd).2 (.inr ?_)), by omega⟩
    show (((e f : Fin n) : ℕ) : ℝ) - half n = -half n
    rw [h]; push_cast; ring
  · rintro ⟨h1, h2⟩
    have h3 : 2 * (((e f : Fin n) : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast h2
    have h4 : (1 : ℝ) ≤ ((e f : Fin n) : ℕ) := by exact_mod_cast h1
    refine ⟨fun h => ?_, ?_⟩
    · rcases (base_even hodd).1 h with h | h <;> unfold colOf at h <;> rw [hh] at h <;> linarith
    · show 0 ≤ (((e f : Fin n) : ℕ) - half n) * -half n
      nlinarith [show (((e f : Fin n) : ℕ) : ℝ) - half n ≤ 0 by rw [hh]; linarith]

/-- **The distance to the base as a number**: the followers of a half are at the distances `1, …, n / 2 - 1`. -/
theorem half_index (e : Fin n ≃ Fin n) (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) :
    ∃ φ : Fin n → ℕ, (∀ f g, φ f = φ g → f = g) ∧ (∀ f, In e b f ↔ 1 ≤ φ f ∧ 2 * φ f < n) ∧ (∀ f, |colOf e f - b| = φ f) ∧
      ∀ d < n, ∃ f, φ f = d := by
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  rcases (base_even hodd).1 hb with rfl | rfl
  · refine ⟨fun f => n - 1 - (e f : Fin n), fun f g h => ?_, fun f => ?_, fun f => ?_, fun d hd => ⟨e.symm ⟨n - 1 - d, by omega⟩, ?_⟩⟩
    · have h : n - 1 - ((e f : Fin n) : ℕ) = n - 1 - ((e g : Fin n) : ℕ) := h
      have h1 := (e f).isLt; have h2 := (e g).isLt
      exact e.injective (Fin.ext (by omega))
    · have h1 := (e f).isLt
      rw [in_right hn hodd]
      show _ ↔ 1 ≤ n - 1 - ((e f : Fin n) : ℕ) ∧ 2 * (n - 1 - ((e f : Fin n) : ℕ)) < n
      have ev : n % 2 = 0 := by rw [Nat.not_odd_iff_even] at hodd; exact Nat.even_iff.1 hodd
      omega
    · have h1 : ((e f : Fin n) : ℕ) ≤ n - 1 := by have := (e f).isLt; omega
      have h2 : (((n - 1 - ((e f : Fin n) : ℕ) : ℕ)) : ℝ) = n - 1 - ((e f : Fin n) : ℕ) := by
        rw [Nat.cast_sub h1, Nat.cast_sub (by omega)]; push_cast; ring
      have h4 : (((e f : Fin n) : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast (e f).isLt
      have h3 : (((e f : Fin n) : ℕ) : ℝ) ≤ n - 1 := by linarith
      show |((e f : Fin n) : ℕ) - half n - half n| = ((n - 1 - ((e f : Fin n) : ℕ) : ℕ) : ℝ)
      rw [h2, abs_of_nonpos (by rw [hh]; linarith), hh]; ring
    · show n - 1 - ((e (e.symm ⟨n - 1 - d, _⟩) : Fin n) : ℕ) = d
      rw [Equiv.apply_symm_apply]
      show n - 1 - (n - 1 - d) = d
      omega
  · refine ⟨fun f => (e f : Fin n), fun f g h => e.injective (Fin.ext h), fun f => in_left hn hodd, fun f => ?_, fun d hd => ⟨e.symm ⟨d, hd⟩, ?_⟩⟩
    · show |((e f : Fin n) : ℕ) - half n - -half n| = (((e f : Fin n) : ℕ) : ℝ)
      rw [sub_neg_eq_add, sub_add_cancel, abs_of_nonneg (Nat.cast_nonneg _)]
    · show ((e (e.symm ⟨d, hd⟩) : Fin n) : ℕ) = d
      rw [Equiv.apply_symm_apply]

/-- From six robots on, a half has a second follower. -/
theorem other_foll (hn : 6 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) (i : Fin n) : ∃ g, g ≠ i ∧ In e b g := by
  obtain ⟨φ, -, h2, -, h4⟩ := half_index e (by omega) hodd hb
  obtain ⟨f, hf⟩ := h4 1 (by omega)
  obtain ⟨g, hg⟩ := h4 2 (by omega)
  by_cases h : f = i
  · exact ⟨g, fun h' => by rw [h', ← h, hf] at hg; omega, (h2 g).2 (by omega)⟩
  · exact ⟨f, h, (h2 f).2 (by omega)⟩

/-- **Loose teams**: in each half all followers but two (`i` and `g`) are for some base the closest ones of their colour. -/
def Loose (e : Fin n ≃ Fin n) (col : Fin n → Fin m) : Prop :=
  ∀ b, Base n b → ∃ i g, i ≠ g ∧ In e b i ∧ In e b g ∧ ∀ f, In e b f → f ≠ i → f ≠ g → ¬ Far e col f

/-- **Every team of 6 or 8 robots is loose**, whatever the colours are. -/
theorem loose_eight (hn : 5 ≤ n) (hodd : ¬ Odd n) (h8 : n ≤ 8) (e : Fin n ≃ Fin n) (col : Fin n → Fin m) : Loose e col := fun b hb => by
  have ev : n % 2 = 0 := by rw [Nat.not_odd_iff_even] at hodd; exact Nat.even_iff.1 hodd
  obtain ⟨φ, h1, h2, h3, h4⟩ := half_index e hn hodd hb
  obtain ⟨i, hi⟩ := h4 2 (by omega)
  obtain ⟨g, hg⟩ := h4 (if n = 6 then 1 else 3) (by split_ifs <;> omega)
  have hg' : (n = 6 ∧ φ g = 1) ∨ (n = 8 ∧ φ g = 3) := by
    split_ifs at hg with h
    · exact .inl ⟨h, hg⟩
    · exact .inr ⟨by omega, hg⟩
  refine ⟨i, g, fun h => by rw [h] at hi; omega, (h2 i).2 (by omega), (h2 g).2 (by omega), fun f hf hfi hfg hF => ?_⟩
  have h5 := (h2 f).1 hf
  have h6 : φ f ≠ 2 := fun h => hfi (h1 _ _ (h.trans hi.symm))
  have h7 : φ f ≠ φ g := fun h => hfg (h1 _ _ h)
  have h8 : φ f = 1 := by omega
  obtain ⟨a, ha, -, hlt⟩ := hF.2 b hb
  rw [h3, h3, h8] at hlt
  have h9 : φ a = 0 := by have : φ a < 1 := by exact_mod_cast hlt
                          omega
  have h10 := h3 a
  rw [h9, Nat.cast_zero, abs_eq_zero, sub_eq_zero] at h10
  exact ha (by rw [h10]; exact hb)

/-- The colours of the followers of a half are different. -/
def Bright (e : Fin n ≃ Fin n) (col : Fin n → Fin m) : Prop := ∀ b, Base n b → ∀ f g, In e b f → In e b g → col f = col g → f = g

theorem Bright.not_far (hn : 5 ≤ n) (hodd : ¬ Odd n) (h : Bright e col) (hb : Base n b) (hf : In e b f) : ¬ Far e col f := fun hF => by
  obtain ⟨φ, -, h2, h3, -⟩ := half_index e hn hodd hb
  obtain ⟨g, hg, hcol, hlt⟩ := hF.2 b hb
  have hlt' := hlt
  rw [h3, h3] at hlt
  have hlt : φ g < φ f := by exact_mod_cast hlt
  have h4 : φ g ≠ 0 := fun h0 => by
    have h10 := h3 g
    rw [h0, Nat.cast_zero, abs_eq_zero, sub_eq_zero] at h10
    exact hg (by rw [h10]; exact hb)
  have h5 := (h2 f).1 hf
  rw [h b hb g f ((h2 g).2 (by omega)) hf hcol] at hlt'
  exact lt_irrefl _ hlt'

/-- Bright teams are loose, for every even `n ≥ 6`. -/
theorem Bright.loose (hn : 6 ≤ n) (hodd : ¬ Odd n) (h : Bright e col) : Loose e col := fun b hb => by
  obtain ⟨φ, -, h2, -, h4⟩ := half_index e (by omega) hodd hb
  obtain ⟨i, hi⟩ := h4 1 (by omega)
  obtain ⟨g, hg⟩ := h4 2 (by omega)
  exact ⟨i, g, fun h => by rw [h] at hi; omega, (h2 i).2 (by omega), (h2 g).2 (by omega), fun f hf _ _ => h.not_far (by omega) hodd hb hf⟩

/-- A bright team is not `Mixed`. -/
theorem Bright.not_mixed (hn : 5 ≤ n) (hodd : ¬ Odd n) (h : Bright e col) : ¬ Mixed e col := fun hM => by
  have hb : Base n (half n) := (base_even hodd).2 (.inl rfl)
  have h1 := hM.far _ hb
  obtain ⟨f, hf⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) h1)
  have hf := (Finset.mem_filter.1 hf).2
  exact h.not_far hn hodd hb ⟨hf.1.1, hf.2⟩ hf.1

/-- From ten robots on, a bright team has no poor half. -/
theorem Bright.not_poor (hn : 10 ≤ n) (hodd : ¬ Odd n) (h : Bright e col) (hb : Base n b) (c : Fin m) : ¬ Poor e col b c := fun hP => by
  obtain ⟨φ, -, h2, -, h4⟩ := half_index e (by omega) hodd hb
  set H := Finset.univ.filter fun f => In e b f with hH
  have c4 : 4 ≤ H.card := by
    have hsub : Finset.Icc 1 4 ⊆ H.image φ := fun d hd => by
      have hd := Finset.mem_Icc.1 hd
      obtain ⟨f, hf⟩ := h4 d (by omega)
      exact Finset.mem_image.2 ⟨f, Finset.mem_filter.2 ⟨Finset.mem_univ _, (h2 f).2 (by omega)⟩, hf⟩
    calc 4 = (Finset.Icc 1 4).card := by simp
      _ ≤ (H.image φ).card := Finset.card_le_card hsub
      _ ≤ H.card := Finset.card_image_le
  have c1 : (H.filter fun f => col f = c).card ≤ 1 := Finset.card_le_one.2 fun f hf g hg => by
    obtain ⟨f1, f2⟩ := Finset.mem_filter.1 hf
    obtain ⟨g1, g2⟩ := Finset.mem_filter.1 hg
    exact h b hb f g (Finset.mem_filter.1 f1).2 (Finset.mem_filter.1 g1).2 (f2.trans g2.symm)
  have c2 : (H.filter fun f => ¬ col f = c).card ≤ 2 := by
    refine (Finset.card_le_card fun f hf => ?_).trans hP
    obtain ⟨f1, f2⟩ := Finset.mem_filter.1 hf
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 f1).2, f2⟩
  have c3 := Finset.card_filter_add_card_filter_not (s := H) (fun f => col f = c)
  omega

/-- Ten robots with four colours; the followers of each half have the four colours. -/
def tint (j : Fin 10) : Fin 4 := ⟨(j : ℕ) % 4, Nat.mod_lt _ (by norm_num)⟩

theorem bright_ten : Bright (Equiv.refl (Fin 10)) tint := fun b hb f g hf hg h => by
  have h : (f : ℕ) % 4 = (g : ℕ) % 4 := congrArg Fin.val h
  rcases (base_even (n := 10) (by decide)).1 hb with rfl | rfl
  · have h1 : 10 ≤ 2 * (f : ℕ) ∧ (f : ℕ) + 1 < 10 := (in_right (by norm_num) (by decide)).1 hf
    have h2 : 10 ≤ 2 * (g : ℕ) ∧ (g : ℕ) + 1 < 10 := (in_right (by norm_num) (by decide)).1 hg
    exact Fin.ext (by omega)
  · have h1 : 1 ≤ (f : ℕ) ∧ 2 * (f : ℕ) < 10 := (in_left (by norm_num) (by decide)).1 hf
    have h2 : 1 ≤ (g : ℕ) ∧ 2 * (g : ℕ) < 10 := (in_left (by norm_num) (by decide)).1 hg
    exact Fin.ext (by omega)

theorem tint_twice : ∀ i : Fin 10, ∃ j, j ≠ i ∧ tint j = tint i := by decide

end index

/-! ## The weaker predicate, and the height that is read -/

section grid

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {σ b b' Ξ X Y Z v : ℝ} {i i' j l : Fin n}
  {Q S : GridView m} {s : ℝ × ℝ} {k k' : ℕ}

/-- **`Reads` with exact signal points.**  As `SevenRowsNear.Reads`, but in `own` the leader stands exactly on the signal point under `X` that sends the
follower `i` to the row of rank `k`, and `i` is where it obeys this signal, between this row and `X`. -/
structure Exact (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (Ξ : ℝ) (x : Fin n → ℝ × ℝ) : Prop where
  xi : ∀ {i : Fin n} {v X : ℝ} {S : GridView m}, Shows col x i v S →
    InService n (palette col) S X ∨ InFinal n (palette col) S X → X = Ξ - v
  own : ∀ {b : ℝ} {i : Fin n} {v X : ℝ}, Base n b →
    (Fol e i → Own b (colOf e i) ∧ ∃ l k, Leads x b l ∧ (1 ≤ k ∧ k ≤ (palette col).card) ∧
      ((x l).1, (x l).2 - v) = sig n (palette col).card b X (colOf e i) k ∧ row X k ≤ (x i).2 - v ∧ (x i).2 - v ≤ X) →
    (∀ g, g ≠ i → Fol e g → Foll n (x g).1 → Own b (x g).1 → Good (palette col) X (((x g).1, (x g).2 - v), col g)) → X = Ξ - v
  pattern : ∀ {i : Fin n} {v X : ℝ} {R : GridView m}, (∀ g, g ≠ i → (((x g).1, (x g).2 - v), col g) ∈ R) →
    OnePattern n (palette col) R X → X = Ξ - v
  home : ∀ {H : ℝ}, HomeX x H → H = Ξ

/-- `Exact` is weaker than `Reads`. -/
theorem exact_of_reads (hn : 5 ≤ n) (hodd : ¬ Odd n) (h : Reads e col Ξ x) : Exact e col Ξ x :=
  ⟨h.xi, fun {b i v X} hb h1 h2 => h.own hb (fun hi => by
    obtain ⟨ho, l, k, hl, hk, he, -⟩ := h1 hi
    obtain ⟨a1, a2, a3, -⟩ := sig_point (Ξ := X) hn hodd hb (on_col i) ho (foll_far hi hb) hk.1 hk.2
    rw [← he] at a1 a2 a3
    exact ⟨l, hl, a1, a3, a2⟩) h2, h.pattern, h.home⟩

/-- **The leader of `b` calls the follower `i` to the row of rank `k` under `X`**: it stands exactly on the signal point, and all other followers of the
half are on `X` or on their rows under `X`. -/
structure Called (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (x : Fin n → ℝ × ℝ) (b : ℝ) (i : Fin n) (X : ℝ) (k : ℕ) : Prop where
  base : Base n b
  mem : In e b i
  pos : 1 ≤ k
  le : k ≤ (palette col).card
  lead : ∃ l, Leads x b l ∧ x l = sig n (palette col).card b X (colOf e i) k
  rest : ∀ g, g ≠ i → In e b g → (x g).2 = X ∨ (x g).2 = rowOf col X g

/-- What a sound view says when a leader is on the inner side of its base line. -/
theorem view_half (hb0 : b ≠ 0) (hl : Leads x b l) (h0 : offs b (x l).1 < 0) (hV : Shows col x j v S)
    (hX : InService n (palette col) S Y ∨ InFinal n (palette col) S Y) :
    |(x l).2 - v - Y| ≤ 1 / 3 ∧ ∀ q ∈ S, Foll n q.1.1 → Good (palette col) Y q ∨ Descends n (palette col) S Y q := by
  obtain ⟨c, hcS, -⟩ := hV.all l
  have hne : (x l).1 ≠ b := fun h => by rw [h, offs_base hb0] at h0; exact lt_irrefl _ h0
  have reach : Reach n (palette col) S b Y ((x l).1, (x l).2 - v) → |(x l).2 - v - Y| ≤ 1 / 3 := by
    rintro (h | ⟨q, -, -, -, ⟨s, s0, s1, -, e2⟩, -⟩)
    · exact absurd (congrArg Prod.fst h) hne
    · have e2 : (x l).2 - v - Y = s * ((sigOf n (palette col) b Y q).2 - Y) := e2
      have e3 : (sigOf n (palette col) b Y q).2 - Y = -(Real.sin (ang n (palette col).card b q.1.1 (rk (palette col) q.2)) / 3) := by
        unfold sigOf sig; ring
      rw [e2, e3, abs_mul, abs_of_nonneg s0, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
      have h1 := Real.abs_sin_le_one (ang n (palette col).card b q.1.1 (rk (palette col) q.2))
      have h2 := abs_nonneg (Real.sin (ang n (palette col).card b q.1.1 (rk (palette col) q.2)))
      nlinarith
  rcases hX with hX | hX
  · exact ⟨reach (hX.2.2 b hl.1 _ hcS hl.2), hX.2.1⟩
  · refine ⟨?_, fun q hq hf => .inl (.inr (sig_right hb0 hV hX hl h0 q hq hf))⟩
    rcases hX.2 b hl.1 _ hcS hl.2 with h | h | h | ⟨-, h | h⟩
    · exact absurd h.2.1 hne
    · exact absurd (congrArg Prod.fst h) hne
    · exact absurd h.1 hne
    · exact reach h
    · exact absurd h.2.1 hne

/-- A follower on its way down has its leader on its signal point. -/
theorem desc_sig (hn : 5 ≤ n) (hc : Cells x e) (hl : Leads x b l) (hi : In e b i) (hV : Shows col x j v S) {q : (ℝ × ℝ) × Fin m}
    (hq : q.1 = ((x i).1, (x i).2 - v)) (hD : Descends n (palette col) S Y q) :
    ((x l).1, (x l).2 - v) = sig n (palette col).card b Y (colOf e i) (rk (palette col) q.2) := by
  obtain ⟨b₁, hb₁, ho, -, p, hp, hw, hs⟩ := hD
  have hs : p.1 = sig n (palette col).card b₁ Y q.1.1 (rk (palette col) q.2) := hs
  rw [hq] at ho hs
  simp only at ho hs
  rw [at_col hn hc hi.1] at ho hs
  obtain rfl := own_unique hb₁ hl.1 (on_col i) ho hi.2
  obtain ⟨a, ha, -⟩ := hV.back p hp
  rw [ha] at hw hs
  obtain rfl := Settle.lead_one hn hc hl ⟨hb₁, hw⟩
  exact hs

/-- Two readings of one signal point: the same follower, height and rank. -/
theorem sig_eq (hb : Base n b) (hi : In e b i) (hj : In e b j) (h1 : 1 ≤ k ∧ k ≤ (palette col).card) (h2 : 1 ≤ k' ∧ k' ≤ (palette col).card)
    (h : sig n (palette col).card b X (colOf e i) k = sig n (palette col).card b Y (colOf e j) k') : X = Y ∧ i = j ∧ k = k' := by
  obtain ⟨a1, a2, a3⟩ := signals_decode (K := palette col) (Q := ∅) (Q' := ∅) (T := (colOf e i, 0)) (T' := (colOf e j, 0)) hb
    (on_col i) (on_col j) ⟨rfl, h1.1, h1.2, hi.2, foll_far hi.1 hb, by simp⟩ ⟨h, h2.1, h2.2, hj.2, foll_far hj.1 hb, by simp⟩
  exact ⟨a1, SevenRowGroups.col_inj a2, a3⟩

/-- **One height at a time.**  If a leader stands exactly on a signal point under `X` and the other followers of its half are on `X` or on their rows
under `X`, then every sound view of these places, of any robot, gives the height `X`. -/
theorem one_height (hn : 6 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (H : Called e col x b i X k) (hV : Shows col x j v S)
    (hP : ∀ q ∈ S, q.2 ∈ palette col) (hX : InService n (palette col) S Y ∨ InFinal n (palette col) S Y) : Y = X - v := by
  have h5 : 5 ≤ n := by omega
  have hb0 := ne_zero h5 hodd H.base
  obtain ⟨l, hl, hlx⟩ := H.lead
  obtain ⟨a1, a2, a3, -⟩ := sig_point (Ξ := X) h5 hodd H.base (on_col i) H.mem.2 (foll_far H.mem.1 H.base) H.pos H.le
  rw [← hlx] at a1 a2 a3
  obtain ⟨hr, hF⟩ := view_half hb0 hl a1 hV hX
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  obtain ⟨g, hgi, hg⟩ := other_foll (e := e) hn hodd H.base i
  obtain ⟨a, haS, -⟩ := hV.all g
  have k1 : (1 : ℝ) ≤ rk (palette col) (col g) := by exact_mod_cast rk_pos (mem_palette col g)
  have k0 : (0 : ℝ) ≤ rk (palette col) a := Nat.cast_nonneg _
  have hT := H.rest g hgi hg
  rw [rowOf_eq] at hT
  rcases hF _ haS (foll_of h5 hc hg.1) with hG | hD
  · have hG : (x g).2 - v = Y ∨ (x g).2 - v = Y - ((rk (palette col) a : ℝ) + 1 / 2) := hG
    rcases hT with h | h <;> rcases hG with h' | h'
    · linarith
    · exfalso; linarith
    · exfalso; linarith
    · rcases lt_trichotomy (rk (palette col) a) (rk (palette col) (col g)) with hk | hk | hk
      · have : (rk (palette col) a : ℝ) + 1 ≤ rk (palette col) (col g) := by exact_mod_cast hk
        exfalso; linarith
      · have : (rk (palette col) a : ℝ) = rk (palette col) (col g) := by exact_mod_cast hk
        linarith
      · have : (rk (palette col) (col g) : ℝ) + 1 ≤ rk (palette col) a := by exact_mod_cast hk
        exfalso; linarith
  · have h1 := desc_sig h5 hc hl hg hV rfl hD
    rw [hlx, ← sig_shift] at h1
    exact absurd (sig_eq H.base H.mem hg ⟨H.pos, H.le⟩ ⟨rk_pos (hP _ haS), rk_le _ _⟩ h1).2.1.symm hgi

/-- **Two calls agree**: if some robot has a sound view, all leaders that call, in both halves, call under one height. -/
theorem two_called (hn : 6 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (H : Called e col x b i X k) (H' : Called e col x b' i' Z k')
    (hV : Shows col x j v S) (hP : ∀ q ∈ S, q.2 ∈ palette col) (hX : InService n (palette col) S Y ∨ InFinal n (palette col) S Y) : X = Z := by
  have h1 := one_height hn hodd hc H hV hP hX
  have h2 := one_height hn hodd hc H' hV hP hX
  linarith

/-- An open gate is a sound view with colours of the team. -/
theorem gate_shows (hQ : Sight (lower (x i).2 x) col i Q) (h : Gate n (palette col) Q (x i).1) :
    ∃ S, Shows col x i (x i).2 S ∧ Sound n (palette col) S ∧ ∀ q ∈ S, q.2 ∈ palette col := by
  obtain ⟨c, hcK, f, hf, hS⟩ := h
  refine ⟨_, ⟨fun q hq => ?_, fun j => ?_⟩, hS, fun q hq => ?_⟩
  · obtain ⟨q, hp, rfl⟩ := Finset.mem_image.1 hq
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact ⟨i, by rw [sub_self], fun _ h => absurd rfl h⟩
    · obtain ⟨j, -, rfl⟩ := (hQ q).1 hp
      exact ⟨j, rfl, fun hin _ => ite_eq_left (show Inner n (lower (x i).2 x j).1 from hin)⟩
  · by_cases hj : j = i
    · subst hj
      rw [sub_self]
      exact ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_insert_self _ _, rfl⟩, fun _ h => absurd rfl h⟩
    · refine ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_insert_of_mem (hQ.mem hj), rfl⟩, fun hin _ => ?_⟩
      exact ite_eq_left (show Inner n (lower (x i).2 x j).1 from hin)
  · obtain ⟨q, hp, rfl⟩ := Finset.mem_image.1 hq
    simp only
    split_ifs
    · rcases Finset.mem_insert.1 hp with rfl | hp
      · exact hcK
      · obtain ⟨j, -, rfl⟩ := (hQ q).1 hp
        exact mem_palette col j
    · exact hf _

/-- **A height that is read is a height of the start**: if the follower `i` is called under `X`, stands where it obeys and has an open gate, the
followers are `OnRows` for `X`. -/
theorem read_rows (hn : 6 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (H : Called e col x b i X k) (h1 : row X k ≤ (x i).2) (h2 : (x i).2 ≤ X)
    (hQ : Sight (lower (x i).2 x) col i Q) (hG : Gate n (palette col) Q (x i).1) : OnRows e col X x := by
  have h5 : 5 ≤ n := by omega
  have hb0 := ne_zero h5 hodd H.base
  obtain ⟨S, hV, ⟨-, Y, hX⟩, hP⟩ := gate_shows hQ hG
  obtain rfl := one_height hn hodd hc H hV hP hX
  obtain ⟨l, hl, hlx⟩ := H.lead
  obtain ⟨a1, -⟩ := sig_point (Ξ := X) h5 hodd H.base (on_col i) H.mem.2 (foll_far H.mem.1 H.base) H.pos H.le
  rw [← hlx] at a1
  obtain ⟨-, hF⟩ := view_half hb0 hl a1 hV hX
  have kk : (k : ℝ) ≤ (palette col).card := by exact_mod_cast H.le
  refine ⟨fun b' hb' => ?_, fun f hf => ?_⟩
  · by_cases hbb : b' = b
    · subst hbb
      exact ⟨i, fun f hf ho hfi => (H.rest f hfi ⟨hf, ho⟩).imp_right at_row⟩
    · have hne : ∀ f, Own b' (colOf e f) → f ≠ i := fun f ho h => hbb (own_unique hb' H.base (on_col i) (h ▸ ho) H.mem.2)
      by_cases hall : ∀ f, Fol e f → Own b' (colOf e f) → Good (palette col) (X - (x i).2) (((x f).1, (x f).2 - (x i).2), col f)
      · exact ⟨i, fun f hf ho _ => (good_iff.1 (hall f hf ho)).imp_right at_row⟩
      · push Not at hall
        obtain ⟨g, hg, hgo, hgn⟩ := hall
        refine ⟨g, fun f hf ho hfg => ?_⟩
        refine (good_iff.1 (show Good (palette col) (X - (x i).2) (((x f).1, (x f).2 - (x i).2), col f) from by_contra fun hfn => ?_)).imp_right at_row
        rcases hX with hX | hX
        · exact hfg (desc_one h5 hc hb' hV hX hf (hne f ho) ho hfn hg (hne g hgo) hgo hgn)
        · exact hfn (.inr (sig_right hb0 hV hX hl a1 _ (SevenRowsNear.shown h5 hc hV hf (hne f ho)) (foll_of h5 hc hf)))
  · by_cases hfi : f = i
    · subst hfi
      unfold row at h1
      constructor <;> linarith
    · have k1 : (1 : ℝ) ≤ rk (palette col) (col f) := by exact_mod_cast rk_pos (mem_palette col f)
      have k2 : (rk (palette col) (col f) : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
      rcases hF _ (SevenRowsNear.shown h5 hc hV hf hfi) (foll_of h5 hc hf) with h | ⟨-, -, -, ⟨h, h'⟩, -⟩
      · have h := good_iff.1 h
        rw [rowOf_eq] at h
        rcases h with h | h <;> constructor <;> linarith
      · have h : X - (x i).2 - ((rk (palette col) (col f) : ℝ) + 1 / 2) < (x f).2 - (x i).2 := h
        have h' : (x f).2 - (x i).2 < X - (x i).2 := h'
        constructor <;> linarith

/-- **A called follower obeys**: with an open gate its destination is the row of the signal, exactly. -/
theorem called_step (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (H : Called e col x b i X k) (h1 : row X k ≤ (x i).2) (h2 : (x i).2 ≤ X)
    (hQ : Sight (lower (x i).2 x) col i Q) (hG : Gate n (palette col) Q (x i).1) (hs : GridStep σ n (palette col) Q (x i).1 s) :
    s = ((x i).1, row X k - (x i).2) := by
  have hv := view_pts hQ
  have hu : Inner n (x i).1 := (fol_iff hn hc).1 H.mem.1
  have eu := at_col hn hc H.mem.1
  have hb := H.base
  obtain ⟨l, hl, hlx⟩ := H.lead
  obtain ⟨a1, -⟩ := sig_point (Ξ := X) hn hodd hb (on_col i) H.mem.2 (foll_far H.mem.1 hb) H.pos H.le
  rw [← hlx] at a1
  have hli : l ≠ i := fun h => hu b hl.1 (h ▸ hl.2)
  obtain ⟨S, hV, hS, -⟩ := gate_shows hQ hG
  have near : ∀ b' j, Leads x b' j → Near (x j).1 b' := fun b' j hj => by
    obtain ⟨c, hcS, -⟩ := hV.all j
    exact (hS.1 b' hj.1 _ hcS hj.2).1
  rcases hs with ⟨⟨H', hH⟩, -⟩ | ⟨-, ⟨⟨h', hW⟩, -⟩ | ⟨-, ⟨-, hs⟩ | ⟨h, -⟩⟩⟩
  · exact absurd (((homeAt_iff hv).1 hH).2.1 b l hl).1.1 (not_le.2 a1)
  · have := (((waitAt_iff hv).1 hW).1 b l hl).1
    linarith
  swap
  · exact absurd hu h
  rcases hs with ⟨-, ht⟩ | ⟨h, -⟩
  swap
  · exact absurd hG h
  have hT : tidy n Q = Q := tidy_eq fun q hq b' hb' hw => by
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    exact near b' j ⟨hb', hw⟩
  have hr : row (X - (x i).2) k = row X k - (x i).2 := by unfold row; ring
  have ho : Own b (x i).1 := by rw [eu]; exact H.mem.2
  have hcol : OnCol n (x i).1 := by rw [eu]; exact on_col i
  have sg : Signals n (palette col) Q b ((x l).1, (x l).2 - (x i).2) (X - (x i).2) ((x i).1, 0) k := by
    refine ⟨?_, H.pos, H.le, ho, hu.foll, fun q hq hf ho' hne => ?_⟩
    · show _ = sig n _ b (X - (x i).2) (x i).1 k
      rw [eu, sig_shift, ← hlx]
    · obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
      have hjf : Fol e j := fun hbj => hf _ hbj (near _ j ((Settle.lead_iff hn hc).2 ⟨hbj, rfl⟩))
      have ho' : Own b (x j).1 := ho'
      rw [at_col hn hc hjf] at ho'
      exact good_iff.2 (H.rest j hj ⟨hjf, ho'⟩)
  have mem : (((x l).1, (x l).2 - (x i).2), col l) ∈ Q := hQ.mem hli
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  have hO : ∃ t', Obey n (palette col) Q (x i).1 t' := ⟨_, b, hb, _, mem, near b l hl, _, k, sg, rfl⟩
  have hH : ∃ t', Two.Heed n (palette col) Q (x i).1 t' :=
    ⟨_, b, hb, _, mem, near b l hl, _, k, sg, by rw [hr]; linarith, by linarith, rfl⟩
  rcases ht with ⟨-, ⟨-, b₁, hb₁, q, hq, hnq, X₁, k₁, sg₁, -, -, h⟩ | ⟨h, -⟩⟩ | ⟨h, -⟩
  · obtain ⟨l₁, -, rfl⟩ := (hQ q).1 hq
    obtain rfl := own_unique hb₁ hb hcol sg₁.2.2.2.1 ho
    obtain rfl := Settle.lead_one hn hc hl ⟨hb₁, wide_of_near hnq⟩
    obtain ⟨e1, -, e3⟩ := signals_decode (T := ((x i).1, 0)) (T' := ((x i).1, 0)) hb hcol hcol sg₁ sg
    rw [h, e1, e3, hr]
  · exact absurd hH h
  · exact absurd hO h

end grid

/-! ## The start -/

section trap

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col : Fin n → Fin m} {σ b : ℝ} {i g i' g' : Fin n} {c : Fin m}
  {Q S : GridView m} {s : ℝ × ℝ}

/-- **The robots of the example** in a loose team: `i` (called under the foreign colour `c`) and `g` in the half of `b`, `i'` and `g'` in the other one. -/
structure Fit (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (b : ℝ) (i g i' g' : Fin n) (c : Fin m) : Prop where
  base : Base n b
  mi : In e b i
  mi' : In e (-b) i'
  near : ∀ f, In e b f → f ≠ i → f ≠ g → ¬ Far e col f
  near' : ∀ f, In e (-b) f → f ≠ i' → f ≠ g' → ¬ Far e col f
  mem : c ∈ palette col
  ne : c ≠ col i
  two : ∃ f, Fol e f ∧ f ≠ i ∧ col f ≠ c

theorem base_neg (hodd : ¬ Odd n) (hb : Base n b) : Base n (-b) := by
  rcases (base_even hodd).1 hb with rfl | rfl
  · exact (base_even hodd).2 (.inr rfl)
  · exact (base_even hodd).2 (.inl (neg_neg _))

theorem base_or (hodd : ¬ Odd n) (hb : Base n b) {b' : ℝ} (hb' : Base n b') : b' = b ∨ b' = -b := by
  rcases (base_even hodd).1 hb with rfl | rfl <;> rcases (base_even hodd).1 hb' with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl
  · exact .inr (neg_neg _).symm
  · exact .inl rfl

theorem halves (hn : 5 ≤ n) (hodd : ¬ Odd n) (hb : Base n b) {f f' : Fin n} (h : In e b f) (h' : In e (-b) f') : f ≠ f' := by
  rintro rfl
  have h1 := own_unique hb (base_neg hodd hb) (on_col f) h.2 h'.2
  exact ne_zero hn hodd hb (by linarith)

/-- **Such robots exist** in every loose team with two colours. -/
theorem fit_exists (hn : 5 ≤ n) (hodd : ¬ Odd n) (h2 : ∃ i j, col i ≠ col j) (hL : Loose e col) : ∃ b i g i' g' c, Fit e col b i g i' g' c := by
  have hb : Base n (half n) := (base_even hodd).2 (.inl rfl)
  have hb' := base_neg hodd hb
  obtain ⟨i, g, hig, mi, mg, h3⟩ := hL _ hb
  obtain ⟨i', g', hig', mi', mg', h3'⟩ := hL _ hb'
  obtain ⟨c, hc, hci⟩ : ∃ c ∈ palette col, c ≠ col i := by
    obtain ⟨a, a', ha⟩ := h2
    by_cases h : col a = col i
    · exact ⟨col a', mem_palette col a', fun h' => ha (h.trans h'.symm)⟩
    · exact ⟨col a, mem_palette col a, h⟩
  by_cases hA : ∃ f, Fol e f ∧ f ≠ i ∧ col f ≠ c
  · exact ⟨_, i, g, i', g', c, hb, mi, mi', h3, h3', hc, hci, hA⟩
  · push Not at hA
    have e1 := hA i' mi'.1 (halves hn hodd hb mi mi').symm
    have e2 := hA g mg.1 hig.symm
    refine ⟨_, i', g', i, g, col i, hb', mi', by rw [neg_neg]; exact mi, h3', by rw [neg_neg]; exact h3, mem_palette col i, ?_, g, mg.1,
      halves hn hodd hb mg mi', by rw [e2]; exact hci⟩
    rw [e1]; exact hci.symm

/-- **The places of the example.**  `i` and `i'` are on `0`, all other followers `1/4` above their rows under `0`, that is, on their rows under `1/4`.
The leader of `b` is on the signal point under `1/4` that sends `i` to the row of `c`, the other one on the signal point of `i'` for its own row. -/
structure Trap (e : Fin n ≃ Fin n) (col : Fin n → Fin m) (b : ℝ) (i g i' g' : Fin n) (c : Fin m) (x : Fin n → ℝ × ℝ) : Prop where
  fit : Fit e col b i g i' g' c
  cells : Cells x e
  zero : (x i).2 = 0
  zero' : (x i').2 = 0
  rows : ∀ f, Fol e f → f ≠ i → f ≠ i' → (x f).2 = rowOf col (1 / 4) f
  lead : ∀ l, Leads x b l → x l = sig n (palette col).card b (1 / 4) (colOf e i) (rk (palette col) c)
  lead' : ∀ l, Leads x (-b) l → x l = sig n (palette col).card (-b) (1 / 4) (colOf e i') (rk (palette col) (col i'))

theorem row_low {a : Fin m} (ha : a ∈ palette col) : row (1 / 4) (rk (palette col) a) < 0 := by
  have : (1 : ℝ) ≤ rk (palette col) a := by exact_mod_cast rk_pos ha
  unfold row; linarith

theorem exists_lead (hn : 5 ≤ n) (hc : Cells x e) (hodd : ¬ Odd n) (hb : Base n b) : ∃ l, Leads x b l := by
  obtain ⟨l, hl⟩ := lead_at hn hodd hb
  refine ⟨e.symm l, (Settle.lead_iff hn hc).2 ⟨hb, ?_⟩⟩
  rw [Equiv.apply_symm_apply]; exact hl.symm

namespace Trap

variable (T : Trap e col b i g i' g' c x)

include T

theorem called (hn : 5 ≤ n) (hodd : ¬ Odd n) : Called e col x b i (1 / 4) (rk (palette col) c) := by
  obtain ⟨l, hl⟩ := exists_lead hn T.cells hodd T.fit.base
  exact ⟨T.fit.base, T.fit.mi, rk_pos T.fit.mem, rk_le _ _, ⟨l, hl, T.lead l hl⟩, fun f hfi hf =>
    .inr (T.rows f hf.1 hfi (halves hn hodd T.fit.base hf T.fit.mi'))⟩

/-- With the colour `c` for `i` the places are sound, for a service under `1/4`. -/
theorem sound (hn : 5 ≤ n) (hodd : ¬ Odd n) (hB : ∀ q ∈ S, ∃ j, q.1 = x j ∧ (Fol e j → q.2 = if j = i then c else col j))
    (hA : ∀ j, ∃ a, (x j, a) ∈ S ∧ (Fol e j → a = if j = i then c else col j)) : Sound n (palette col) S := by
  have hc := T.cells
  have hb := T.fit.base
  have hb' := base_neg hodd hb
  have hii : i ≠ i' := halves hn hodd hb T.fit.mi T.fit.mi'
  have fol : ∀ {j}, Foll n (x j).1 → (∀ b' l, Leads x b' l → Near (x l).1 b') → Fol e j := fun {j} hf hN hbj =>
    hf _ hbj (hN _ j ((Settle.lead_iff hn hc).2 ⟨hbj, rfl⟩))
  have pt : ∀ b' l, Leads x b' l → offs b' (x l).1 < 0 ∧ (x l).2 < 1 / 4 ∧ (offs b' (x l).1) ^ 2 + (1 / 4 - (x l).2) ^ 2 = 1 / 9 := fun b' l hl => by
    rcases base_or hodd hb hl.1 with rfl | rfl
    · obtain ⟨a1, a2, -, a4⟩ := sig_point (Ξ := 1 / 4) hn hodd hb (on_col i) T.fit.mi.2 (foll_far T.fit.mi.1 hb) (rk_pos T.fit.mem) (rk_le _ _)
      rw [T.lead l hl]; exact ⟨a1, a2, a4⟩
    · obtain ⟨a1, a2, -, a4⟩ := sig_point (Ξ := 1 / 4) hn hodd hb' (on_col i') T.fit.mi'.2 (foll_far T.fit.mi'.1 hb')
        (rk_pos (mem_palette col i')) (rk_le _ _)
      rw [T.lead' l hl]; exact ⟨a1, a2, a4⟩
  have near : ∀ b' l, Leads x b' l → Near (x l).1 b' ∧ ¬ Outside b' (x l).1 := fun b' l hl => by
    obtain ⟨a1, a2, a3⟩ := pt b' l hl
    have h0 := ne_zero hn hodd hl.1
    have hs := sign_sq h0
    unfold offs at a1 a3
    rw [ite_eq_right h0] at a1 a3
    constructor
    · unfold Near
      refine abs_lt_of_sq_lt_sq ?_ (by norm_num)
      have : ((x l).1 - b') ^ 2 = (Real.sign b' * ((x l).1 - b')) ^ 2 := by linear_combination (-((x l).1 - b') ^ 2) * hs
      rw [this]
      nlinarith [mul_pos (sub_pos.2 a2) (sub_pos.2 a2)]
    · unfold Outside
      rw [ite_eq_right h0]; exact not_lt.2 a1.le
  -- the leader of a half, its signal, and the other followers of the half
  have ray : ∀ b' u a, Base n b' → In e b' u → (∀ l, Leads x b' l → x l = sig n (palette col).card b' (1 / 4) (colOf e u) (rk (palette col) a)) →
      (∃ q ∈ S, q = (x u, a)) → (∀ f, In e b' f → f ≠ u → (x f).2 = rowOf col (1 / 4) f ∧ f ≠ i) → ∀ l, Leads x b' l →
      Reach n (palette col) S b' (1 / 4) (x l) := by
    rintro b' u a hb' hu hsig ⟨_, hq, rfl⟩ hrest l hl
    refine .inr ⟨_, hq, foll_of hn hc hu.1, ?_, ⟨1, zero_le_one, le_rfl, ?_, ?_⟩, fun q' hq' hf ho hlt => ?_⟩
    · show Own b' (x u).1
      rw [at_col hn hc hu.1]; exact hu.2
    · rw [one_mul, hsig l hl, ← at_col hn hc hu.1]; rfl
    · rw [one_mul, hsig l hl, ← at_col hn hc hu.1]; rfl
    · obtain ⟨j, hj, hjc⟩ := hB q' hq'
      rw [hj] at hf ho hlt
      have hjf := fol hf fun b' l h => (near b' l h).1
      have hju : j ≠ u := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
      rw [at_col hn hc hjf] at ho
      obtain ⟨h1, h2⟩ := hrest j ⟨hjf, ho⟩ hju
      show q'.1.2 = row (1 / 4) (rk (palette col) q'.2)
      rw [hj, hjc hjf, ite_eq_right h2, h1]; rfl
  have qi : (x i, c) ∈ S := by
    obtain ⟨a, h1, h2⟩ := hA i
    have := h2 T.fit.mi.1
    rw [ite_eq_left rfl] at this
    rwa [this] at h1
  have qj : ∀ j, Fol e j → j ≠ i → (x j, col j) ∈ S := fun j hj hji => by
    obtain ⟨a, h1, h2⟩ := hA j
    have := h2 hj
    rw [ite_eq_right hji] at this
    rwa [this] at h1
  have ri := ray b i c hb T.fit.mi T.lead ⟨_, qi, rfl⟩ fun f hf hfi => ⟨T.rows f hf.1 hfi (halves hn hodd hb hf T.fit.mi'), hfi⟩
  have ri' := ray (-b) i' (col i') hb' T.fit.mi' T.lead' ⟨_, qj i' T.fit.mi'.1 hii.symm, rfl⟩ fun f hf hfi =>
    ⟨T.rows f hf.1 (halves hn hodd hb T.fit.mi hf).symm hfi, (halves hn hodd hb T.fit.mi hf).symm⟩
  have down : ∀ b' u a, In e b' u → Base n b' → a ∈ palette col → (x u).2 = 0 →
      (∀ l, Leads x b' l → x l = sig n (palette col).card b' (1 / 4) (colOf e u) (rk (palette col) a)) →
      Descends n (palette col) S (1 / 4) (x u, a) := fun b' u a hu hb' ha h0 hsig => by
    obtain ⟨l, hl⟩ := exists_lead hn hc hodd hb'
    obtain ⟨a', h1, -⟩ := hA l
    refine ⟨b', hb', ?_, ⟨?_, ?_⟩, _, h1, hl.2, ?_⟩
    · show Own b' (x u).1
      rw [at_col hn hc hu.1]; exact hu.2
    · show row (1 / 4) (rk (palette col) a) < (x u).2
      rw [h0]; exact row_low ha
    · show (x u).2 < 1 / 4
      rw [h0]; norm_num
    · show x l = sig n (palette col).card b' (1 / 4) (x u).1 (rk (palette col) a)
      rw [at_col hn hc hu.1]; exact hsig l hl
  refine ⟨fun b' hb₁ q hq hw => ?_, 1 / 4, .inl ⟨?_, fun q hq hf => ?_, fun b' hb₁ q hq hw => ?_⟩⟩
  · obtain ⟨l, hl, -⟩ := hB q hq
    rw [hl] at hw ⊢
    exact near b' l ⟨hb₁, hw⟩
  · obtain ⟨f, hf, hfi, hfc⟩ := T.fit.two
    exact ⟨_, qi, _, qj f hf hfi, foll_of hn hc T.fit.mi.1, foll_of hn hc hf, fun h => hfc h.symm⟩
  · obtain ⟨⟨p, a⟩⟩ := q
    obtain ⟨j, hj, hjc⟩ := hB _ hq
    have hj : (_, _) = x j := hj
    rw [hj] at hf hq ⊢
    have hjf := fol hf fun b' l h => (near b' l h).1
    have hjc := hjc hjf
    simp only at hjc
    rw [hjc]
    by_cases h1 : j = i
    · rw [ite_eq_left h1, h1]
      exact .inr (down b i c T.fit.mi hb T.fit.mem T.zero T.lead)
    · rw [ite_eq_right h1]
      by_cases h2 : j = i'
      · rw [h2]
        exact .inr (down (-b) i' (col i') T.fit.mi' hb' (mem_palette col i') T.zero' T.lead')
      · exact .inl (.inr (T.rows j hjf h1 h2))
  · obtain ⟨l, hl, -⟩ := hB q hq
    rw [hl] at hw ⊢
    rcases base_or hodd hb hb₁ with rfl | rfl
    · exact ri l ⟨hb₁, hw⟩
    · exact ri' l ⟨hb₁, hw⟩

/-- **The gate of `i` is open.** -/
theorem gate (hn : 5 ≤ n) (hodd : ¬ Odd n) (hQ : Sight (lower (x i).2 x) col i Q) : Gate n (palette col) Q (x i).1 := by
  have hc := T.cells
  have e0 : ∀ j, lower (x i).2 x j = x j := fun j => Prod.ext rfl (by show (x j).2 - (x i).2 = _; rw [T.zero, sub_zero])
  have ei : (((x i).1, 0) : ℝ × ℝ) = x i := Prod.ext rfl T.zero.symm
  refine ⟨c, T.fit.mem, fun _ => col i, fun _ => mem_palette col i, T.sound hn hodd (fun q hq => ?_) fun j => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    rcases Finset.mem_insert.1 hp with rfl | hp
    · refine ⟨i, ei, fun hf => ?_⟩
      rw [ite_eq_left rfl]
      exact ite_eq_left ((fol_iff hn hc).1 hf)
    · obtain ⟨j, hj, rfl⟩ := (hQ p).1 hp
      refine ⟨j, e0 j, fun hf => ?_⟩
      rw [ite_eq_right hj]
      exact ite_eq_left ((fol_iff hn hc).1 hf)
  · by_cases hj : j = i
    · subst hj
      refine ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_insert_self _ _, Prod.ext ei rfl⟩, fun hf => ?_⟩
      rw [ite_eq_left rfl]
      exact ite_eq_left ((fol_iff hn hc).1 hf)
    · refine ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_insert_of_mem (hQ.mem hj), Prod.ext (e0 j) rfl⟩, fun hf => ?_⟩
      rw [ite_eq_right hj]
      exact ite_eq_left ((fol_iff hn hc).1 hf)

/-- **With the true colours the places are not sound.** -/
theorem not_sound (hn : 6 ≤ n) (hodd : ¬ Odd n) : ¬ Sound n (palette col) (Finset.univ.image fun j => (x j, col j)) := by
  have h5 : 5 ≤ n := by omega
  have hV : Shows col x i 0 (Finset.univ.image fun j => (x j, col j)) := by
    refine ⟨fun q hq => ?_, fun j => ⟨col j, ?_, fun _ _ => rfl⟩⟩
    · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      exact ⟨j, by rw [sub_zero], fun _ _ => rfl⟩
    · rw [sub_zero]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hP : ∀ q ∈ Finset.univ.image fun j => (x j, col j), q.2 ∈ palette col := fun q hq => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
    exact mem_palette col j
  rintro ⟨-, Y, hX⟩
  have H := T.called h5 hodd
  have hY := one_height hn hodd T.cells H hV hP hX
  rw [sub_zero] at hY
  subst hY
  obtain ⟨l, hl, hlx⟩ := H.lead
  obtain ⟨a1, -⟩ := sig_point (Ξ := 1 / 4) h5 hodd H.base (on_col i) H.mem.2 (foll_far H.mem.1 H.base) H.pos H.le
  rw [← hlx] at a1
  have k1 : (1 : ℝ) ≤ rk (palette col) (col i) := by exact_mod_cast rk_pos (mem_palette col i)
  rcases (view_half (ne_zero h5 hodd H.base) hl a1 hV hX).2 _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)) (foll_of h5 T.cells H.mem.1) with
    (h | h) | h
  · have h : (x i).2 = 1 / 4 := h
    rw [T.zero] at h; norm_num at h
  · have h : (x i).2 = 1 / 4 - ((rk (palette col) (col i) : ℝ) + 1 / 2) := h
    rw [T.zero] at h; linarith
  · have h := desc_sig h5 T.cells hl H.mem hV (by rw [sub_zero]) h
    rw [sub_zero, hlx] at h
    exact T.fit.ne (rk_inj T.fit.mem (mem_palette col i) (sig_eq H.base H.mem H.mem ⟨H.pos, H.le⟩ ⟨rk_pos (mem_palette col i), rk_le _ _⟩ h).2.2)

/-- The followers are `OnRows` for the height `0`. -/
theorem rows_zero (hn : 5 ≤ n) (hodd : ¬ Odd n) : OnRows e col 0 x := by
  have h14 : ∀ f, rowOf col (1 / 4) f - rowOf col 0 f = 1 / 4 := fun f => by rw [rowOf_eq, rowOf_eq]; ring
  have ok : ∀ f, Fol e f → f ≠ i → f ≠ i' → ¬ Far e col f → AtRow e col 0 x f := fun f hf h1 h2 h3 =>
    ⟨by rw [T.rows f hf h1 h2, h14, abs_of_pos (by norm_num)], fun h => absurd h h3⟩
  refine ⟨fun b' hb' => ?_, fun f hf => ?_⟩
  · rcases base_or hodd T.fit.base hb' with rfl | rfl
    · refine ⟨g, fun f hf ho hfg => ?_⟩
      by_cases h : f = i
      · rw [h]; exact .inl T.zero
      · exact .inr (ok f hf h (halves hn hodd T.fit.base ⟨hf, ho⟩ T.fit.mi') (T.fit.near f ⟨hf, ho⟩ h hfg))
    · refine ⟨g', fun f hf ho hfg => ?_⟩
      by_cases h : f = i'
      · rw [h]; exact .inl T.zero'
      · exact .inr (ok f hf (halves hn hodd T.fit.base T.fit.mi ⟨hf, ho⟩).symm h (T.fit.near' f ⟨hf, ho⟩ h hfg))
  · have k0 : (0 : ℝ) ≤ (palette col).card := Nat.cast_nonneg _
    have k1 : (1 : ℝ) ≤ rk (palette col) (col f) := by exact_mod_cast rk_pos (mem_palette col f)
    have k2 : (rk (palette col) (col f) : ℝ) ≤ (palette col).card := by exact_mod_cast rk_le _ _
    by_cases h1 : f = i
    · rw [h1, T.zero]; constructor <;> linarith
    by_cases h2 : f = i'
    · rw [h2, T.zero']; constructor <;> linarith
    rw [T.rows f hf h1 h2, rowOf_eq]; constructor <;> linarith

/-- **`Exact` fails for the height `0`.** -/
theorem not_exact (hn : 5 ≤ n) (hodd : ¬ Odd n) : ¬ Exact e col 0 x := fun hE => by
  have H := T.called hn hodd
  obtain ⟨l, hl, hlx⟩ := H.lead
  have h := hE.own (i := i) (v := 0) (X := 1 / 4) H.base (fun _ => ⟨H.mem.2, l, _, hl, ⟨H.pos, H.le⟩, by rw [sub_zero]; exact hlx,
    by rw [sub_zero, T.zero]; exact (row_low T.fit.mem).le, by rw [sub_zero, T.zero]; norm_num⟩) fun f hfi hf _ ho => by
      rw [at_col hn T.cells hf] at ho
      have h := good_iff (Ξ := 1 / 4) (v := 0) (x := x) (col := col) (f := f)
      rw [sub_zero (1 / 4 : ℝ)] at h
      exact h.2 (H.rest f hfi ⟨hf, ho⟩)
  norm_num at h

/-- **The follower `i` goes to the row of the foreign colour `c` under the height `1/4`.** -/
theorem step (hn : 5 ≤ n) (hodd : ¬ Odd n) (hQ : Sight (lower (x i).2 x) col i Q) (hs : GridStep σ n (palette col) Q (x i).1 s) :
    s = ((x i).1, row (1 / 4) (rk (palette col) c)) := by
  have h := called_step hn hodd T.cells (T.called hn hodd) (by rw [T.zero]; exact (row_low T.fit.mem).le) (by rw [T.zero]; norm_num) hQ
    (T.gate hn hodd hQ) hs
  rwa [T.zero, sub_zero] at h

end Trap

/-- The places of the example, for the cells of the identity. -/
def start (col : Fin n → Fin m) (b : ℝ) (i i' : Fin n) (c : Fin m) (j : Fin n) : ℝ × ℝ :=
  if Base n (colOf (Equiv.refl _) j) then
    if colOf (Equiv.refl _) j = b then sig n (palette col).card b (1 / 4) (colOf (Equiv.refl _) i) (rk (palette col) c)
    else sig n (palette col).card (-b) (1 / 4) (colOf (Equiv.refl _) i') (rk (palette col) (col i'))
  else (colOf (Equiv.refl _) j, if j = i ∨ j = i' then 0 else rowOf col (1 / 4) j)

theorem start_trap (hn : 5 ≤ n) (hodd : ¬ Odd n) (F : Fit (Equiv.refl _) col b i g i' g' c) :
    Trap (Equiv.refl _) col b i g i' g' c (start col b i i' c) := by
  have hb := F.base
  have hb' := base_neg hodd hb
  have h0 := ne_zero hn hodd hb
  have fo : ∀ {j}, Fol (Equiv.refl _) j → start col b i i' c j = (colOf (Equiv.refl _) j, if j = i ∨ j = i' then 0 else rowOf col (1 / 4) j) :=
    fun {j} h => ite_eq_right h
  have l1 : ∀ j, colOf (Equiv.refl _) j = b →
      start col b i i' c j = sig n (palette col).card b (1 / 4) (colOf (Equiv.refl _) i) (rk (palette col) c) := fun j h => by
    unfold start; rw [ite_eq_left (by rw [h]; exact hb), ite_eq_left h]
  have l2 : ∀ j, colOf (Equiv.refl _) j = -b →
      start col b i i' c j = sig n (palette col).card (-b) (1 / 4) (colOf (Equiv.refl _) i') (rk (palette col) (col i')) := fun j h => by
    unfold start; rw [ite_eq_left (by rw [h]; exact hb'), ite_eq_right (by rw [h]; intro h'; exact h0 (by linarith))]
  have wide : ∀ {b' : ℝ} {p : ℝ × ℝ}, Base n b' → offs b' p.1 < 0 → p.2 < 1 / 4 → (offs b' p.1) ^ 2 + (1 / 4 - p.2) ^ 2 = 1 / 9 → Wide p.1 b' :=
    fun {b' p} hB a1 a2 a3 => by
      have hB0 := ne_zero hn hodd hB
      unfold offs at a1 a3
      rw [ite_eq_right hB0] at a1 a3
      unfold Wide
      rw [ite_eq_right hB0]
      constructor
      · nlinarith [mul_pos (sub_pos.2 a2) (sub_pos.2 a2)]
      · linarith
  have hc : Cells (start col b i i' c) (Equiv.refl _) := fun j => by
    show Sel (Base n (colOf (Equiv.refl _) j)) (Wide (start col b i i' c j).1 (colOf (Equiv.refl _) j)) ((start col b i i' c j).1 = colOf (Equiv.refl _) j)
    by_cases h : Base n (colOf (Equiv.refl _) j)
    · refine .inl ⟨h, ?_⟩
      rcases base_or hodd hb h with e | e
      · obtain ⟨a1, a2, -, a4⟩ := sig_point (Ξ := 1 / 4) hn hodd hb (on_col i) F.mi.2 (foll_far F.mi.1 hb) (rk_pos F.mem) (rk_le _ _)
        rw [l1 j e, e]; exact wide hb a1 a2 a4
      · obtain ⟨a1, a2, -, a4⟩ := sig_point (Ξ := 1 / 4) hn hodd hb' (on_col i') F.mi'.2 (foll_far F.mi'.1 hb')
          (rk_pos (mem_palette col i')) (rk_le _ _)
        rw [l2 j e, e]; exact wide hb' a1 a2 a4
    · exact .inr ⟨h, by rw [fo h]⟩
  refine ⟨F, hc, by rw [fo F.mi.1]; exact ite_eq_left (.inl rfl), by rw [fo F.mi'.1]; exact ite_eq_left (.inr rfl), fun f hf h1 h2 => ?_,
    fun l hl => l1 l ((Settle.lead_iff hn hc).1 hl).2.symm, fun l hl => l2 l ((Settle.lead_iff hn hc).1 hl).2.symm⟩
  rw [fo hf]; exact ite_eq_right (by rw [not_or]; exact ⟨h1, h2⟩)

end trap

/-! ## Runs -/

section fair

variable {N : ℕ} {sys : System (Fin N)} {St : Type*} {alg : Algorithm sys St} {paths : Paths sys}

/-- First a *Look* of `i`; then robot after robot ends its cycle and does a complete one. -/
def firstEv {P' : Type*} (hN : 0 < N) (i : Fin N) (t : ℕ) : Ev N P' :=
  if t = 0 then .look i
  else if (t - 1) % 4 = 1 then .look ⟨(t - 1) / 4 % N, Nat.mod_lt _ hN⟩
  else if (t - 1) % 4 = 2 then .compute ⟨(t - 1) / 4 % N, Nat.mod_lt _ hN⟩
  else .arrive ⟨(t - 1) / 4 % N, Nat.mod_lt _ hN⟩

theorem firstEv_succ {P' : Type*} (hN : 0 < N) (i : Fin N) (u : ℕ) : (firstEv hN i (u + 1) : Ev N P') =
    if u % 4 = 1 then .look ⟨u / 4 % N, Nat.mod_lt _ hN⟩ else if u % 4 = 2 then .compute ⟨u / 4 % N, Nat.mod_lt _ hN⟩
    else .arrive ⟨u / 4 % N, Nat.mod_lt _ hN⟩ := ite_eq_right (Nat.succ_ne_zero u)

theorem firstEv_fair (hN : 0 < N) (a : Fin N) (r : ERun sys alg paths) (hev : r.ev = firstEv hN a) : r.Fair := by
  intro i T
  obtain ⟨K, hK⟩ : ∃ K, K = 4 * (N * T + i.val) := ⟨_, rfl⟩
  have hT : T ≤ N * T := Nat.le_mul_of_pos_left T hN
  have hrob : ∀ u < 4, (⟨(K + u) / 4 % N, Nat.mod_lt _ hN⟩ : Fin N) = i := fun u hu => Fin.ext (by
    show (K + u) / 4 % N = i.val
    rw [show (K + u) / 4 = N * T + i.val by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt])
  have e0 : r.ev (K + 0 + 1) = .arrive i := by
    rw [hev, ← hrob 0 (by norm_num)]
    rw [firstEv_succ, ite_eq_right (by omega), ite_eq_right (by omega)]
    rfl
  have e1 : r.ev (K + 1 + 1) = .look i := by
    rw [hev, ← hrob 1 (by norm_num)]
    rw [firstEv_succ, ite_eq_left (by omega)]
  have e2 : r.ev (K + 2 + 1) = .compute i := by
    rw [hev, ← hrob 2 (by norm_num)]
    rw [firstEv_succ, ite_eq_right (by omega), ite_eq_left (by omega)]
  have e3 : r.ev (K + 3 + 1) = .arrive i := by
    rw [hev, ← hrob 3 (by norm_num)]
    rw [firstEv_succ, ite_eq_right (by omega), ite_eq_right (by omega)]
  have s1 : ∀ y, (r.state (K + 1 + 1)).phase i ≠ .moving y := by
    intro y
    show ((r.state (K + 0 + 1)).run alg paths (r.adv (K + 0 + 1)) (r.ev (K + 0 + 1))).phase i ≠ _
    rw [e0]
    cases hp : (r.state (K + 0 + 1)).phase i with
    | idle => simp [EState.run, hp]
    | looked a cf => simp [EState.run, hp]
    | moving z => simp [EState.run, hp]
  have s2 : ∃ a cf, (r.state (K + 2 + 1)).phase i = .looked a cf := by
    show ∃ a cf, ((r.state (K + 1 + 1)).run alg paths (r.adv (K + 1 + 1)) (r.ev (K + 1 + 1))).phase i = _
    rw [e1]
    cases hp : (r.state (K + 1 + 1)).phase i with
    | idle => exact ⟨r.adv (K + 1 + 1), (r.state (K + 1 + 1)).seen, by simp [EState.run, hp]⟩
    | looked a cf => exact ⟨a, cf, by simp [EState.run, hp]⟩
    | moving z => exact absurd hp (s1 z)
  have s3 : ∃ y, (r.state (K + 3 + 1)).phase i = .moving y := by
    obtain ⟨a, cf, hp⟩ := s2
    show ∃ y, ((r.state (K + 2 + 1)).run alg paths (r.adv (K + 2 + 1)) (r.ev (K + 2 + 1))).phase i = _
    rw [e2]
    exact ⟨_, by simp only [EState.run, hp]; exact Function.update_self ..⟩
  exact ⟨K + 3 + 1, by omega, e3, s3⟩

end fair

section runs

variable {n m : ℕ} {col : Fin n → Fin m}

/-- In every world every robot can be the first one that looks. -/
theorem first_look (δ : ℝ) (w : SepWorld) (i : Fin w.1.n) :
    ∃ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r ∧ r.Looks 0 i := by
  refine ⟨⟨startConf (axesAt δ) w.1, firstEv w.2.1 i, compassAdv w.1.n⟩, ⟨rfl, firstEv_fair w.2.1 i _ rfl, compassAdv_ok _ _⟩, ?_, rfl⟩
  rfl

/-- **A robot really reads a wrong height.**  Every loose team of an even number `n ≥ 6` of robots with two colours has a start `x`, a frame with all
robots idle, a follower `i` and a colour `c` that is not the colour of `i`, such that in every admitted run from it
* the followers are `OnRows` for the height `0`, the start is open at time `0`, and `Exact` fails for `0` there;
* whenever `i` looks while the places are those of the start, its new target is on the way to the row of `c` under `1/4` (at least the least move away, or
  there), which is no row under `0`;
* the followers are `OnRows` for `1/4` too, and every sound view of the start with colours of the team gives `1/4`.
There is an admitted run in which `i` looks at time `0`. -/
theorem loose_wrong (hn : 6 ≤ n) (hodd : ¬ Odd n) (h2 : ∃ i j, col i ≠ col j) (ht : ∀ i, ∃ j, j ≠ i ∧ col j = col i)
    (hL : Loose (Equiv.refl _) col) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (x : Fin n → ℝ × ℝ) (hx : Cells x (Equiv.refl _)) (i : Fin n) (c : Fin m), Fol (Equiv.refl _) i ∧ c ∈ palette col ∧ c ≠ col i ∧
      (∃ r : SepERun (axesAt δ) program (team (by omega) col ht x hx).1 (team (by omega) col ht x hx).junk,
        EAdmitted (axesAt δ) (team (by omega) col ht x hx).1 r ∧ r.Looks 0 i) ∧
      ∀ r : SepERun (axesAt δ) program (team (by omega) col ht x hx).1 (team (by omega) col ht x hx).junk,
        EAdmitted (axesAt δ) (team (by omega) col ht x hx).1 r →
        (Even r 1 0 (Equiv.refl _) ∧ IsFrame n 1 0 (Finset.univ.image (points x)) ∧ placesAt r 1 0 0 = x) ∧
        (OnRows (Equiv.refl _) col 0 x ∧ ¬ Over r 1 0 0 ∧ ¬ Exact (Equiv.refl _) col 0 x) ∧
        (∀ t, placesAt r 1 0 t = x → r.Looks t i →
          SevenOver.Toward (δ / 1) (x i) (aimsAt r 1 0 (t + 1) i) ((x i).1, row (1 / 4) (rk (palette col) c))) ∧
        OnRows (Equiv.refl _) col (1 / 4) x ∧
        ∀ (j : Fin n) (v Y : ℝ) (S : GridView m), Shows col x j v S → (∀ q ∈ S, q.2 ∈ palette col) →
          InService n (palette col) S Y ∨ InFinal n (palette col) S Y → Y = 1 / 4 - v := by
  have h5 : 5 ≤ n := by omega
  obtain ⟨b, i, g, i', g', c, F⟩ := fit_exists h5 hodd h2 hL
  have T := start_trap h5 hodd F
  set x := start col b i i' c with hxdef
  have hx := T.cells
  refine ⟨x, hx, i, c, F.mi.1, F.mem, F.ne, first_look δ (team h5 col ht x hx) i, fun r hr => ?_⟩
  have hF : IsFrame n 1 0 (Finset.univ.image (points x)) := (framed_points h5 hx).isFrame
  have e0 : placesAt r 1 0 0 = x := by
    show shape n 1 0 (r.posAt 0) = _
    rw [start_at hr]; exact shape_points h5 hx
  have D : Even r 1 0 (Equiv.refl _) := by
    obtain ⟨e, D⟩ := even_of (w := team h5 col ht x hx) hδ hr h5 h2 hodd hF
    have : e = Equiv.refl _ := Equiv.ext fun j => Fin.ext (by
      have h1 : FCol n (e j) (placesAt r 1 0 0 j).1 := D.cells 0 j
      rw [e0] at h1
      exact h1.index h5 (hx j))
    rwa [this] at D
  have ep : shape n 1 0 (r.posAt 0) = x := e0
  have H := T.called h5 hodd
  have neg : ∀ b' l, Leads x b' l → offs b' (x l).1 < 0 := fun b' l hl => by
    rcases base_or hodd F.base hl.1 with rfl | rfl
    · rw [T.lead l hl]
      exact (sig_point h5 hodd F.base (on_col i) F.mi.2 (foll_far F.mi.1 F.base) (rk_pos F.mem) (rk_le _ _)).1
    · rw [T.lead' l hl]
      exact (sig_point h5 hodd hl.1 (on_col i') F.mi'.2 (foll_far F.mi'.1 hl.1) (rk_pos (mem_palette col i')) (rk_le _ _)).1
  obtain ⟨l, hl⟩ := exists_lead h5 hx hodd F.base
  have hr1 : row (1 / 4) (rk (palette col) c) ≤ (x i).2 := by rw [T.zero]; exact (row_low F.mem).le
  have hr2 : (x i).2 ≤ 1 / 4 := by rw [T.zero]; norm_num
  refine ⟨⟨D, hF, e0⟩, ⟨T.rows_zero h5 hodd, ?_, T.not_exact h5 hodd⟩, fun t et hlook => ?_, ?_, fun j v Y S hV hP hX => one_height hn hodd hx H hV hP hX⟩
  · rintro (h | h | ⟨H', -, -, h⟩)
    · have h := h.2 (fun _ => 0) fun _ => ⟨le_rfl, zero_le_one⟩
      simp only [zero_mul, add_zero] at h
      rw [show shape (team h5 col ht x hx).1.n 1 0 (r.posAt 0) = x from ep] at h
      exact T.not_sound hn hodd h
    · have h := (h b l (by rw [show shape (team h5 col ht x hx).1.n 1 0 (r.posAt 0) = x from ep]; exact hl)).1.1
      rw [show shape (team h5 col ht x hx).1.n 1 0 (r.posAt 0) = x from ep] at h
      linarith [neg b l hl]
    · have h := (h b l (by rw [show shape (team h5 col ht x hx).1.n 1 0 (r.posAt 0) = x from ep]; exact hl)).1
      rw [show shape (team h5 col ht x hx).1.n 1 0 (r.posAt 0) = x from ep] at h
      linarith [h.1, h.2, neg b l hl]
  · obtain ⟨-, -, -, Q, σ, s, hQ, hs, hT⟩ := SevenGoodForever.looking D hlook
    rw [et] at hQ hs hT
    have e := T.step h5 hodd hQ hs
    rwa [e] at hT
  · obtain ⟨Q, hQ⟩ : ∃ Q : GridView m, Sight (lower (x i).2 x) col i Q :=
      ⟨(Finset.univ.filter (· ≠ i)).image fun j => (lower (x i).2 x j, col j), fun q => by
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩, fun ⟨j, h, e⟩ => ⟨j, h, e.symm⟩⟩⟩
    exact read_rows hn hodd hx H hr1 hr2 hQ (T.gate h5 hodd hQ)

/-- The row of `c` under `1/4` is not a row under `0`, and not `0`. -/
theorem wrong_row (a a' : ℕ) : row (1 / 4) a ≠ row 0 a' ∧ row (1 / 4) a ≠ 0 := by
  unfold row
  constructor
  · intro h
    have h1 : ((4 * a : ℕ) : ℝ) = ((4 * a' + 1 : ℕ) : ℝ) := by push_cast; linarith
    have h2 : 4 * a = 4 * a' + 1 := by exact_mod_cast h1
    omega
  · intro h
    have h1 : ((4 * a + 1 : ℕ) : ℝ) = ((0 : ℕ) : ℝ) := by push_cast; linarith
    have h2 : 4 * a + 1 = 0 := by exact_mod_cast h1
    omega

/-- **A loose team that is neither `Poor` nor `Mixed`**: ten robots with four colours. -/
theorem ten_between : Loose (Equiv.refl (Fin 10)) tint ∧ ¬ Mixed (Equiv.refl (Fin 10)) tint ∧
    ∀ b, Base 10 b → ∀ c, ¬ Poor (Equiv.refl (Fin 10)) tint b c :=
  ⟨bright_ten.loose (by norm_num) (by decide), bright_ten.not_mixed (by norm_num) (by decide), fun _ hb c => bright_ten.not_poor le_rfl (by decide) hb c⟩

end runs

end SevenPoor

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

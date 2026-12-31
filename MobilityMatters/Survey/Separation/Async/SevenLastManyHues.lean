module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyLeader

/-!
# Even teams, case C1 with any number of colours: it does not occur for `n ≥ 12`

Hub task 7803, item (2) of 7796 (`SevenLastManyLeader.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the
asynchronous scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: C1 is closed for every even `n ≥ 12` and any number of colours, and
reduced to one kind of state for `n = 10`.  For `n = 8` with three or more colours it is OPEN.**

## Results

`t` is the first last step after a time `s₀` at which all robots rest; `g` is the follower that is called at `t`, and it reads the level `X`; a follower with an old target is called pending.

1. **C1 does not hold at `t` if `n ≥ 12`** (`no_c1_of_rest`), whatever the colours are; `few_of_rest` is the count behind it.  There is no hypothesis on the colours of the pending followers or of the leaders, and on the run
   after `t` only that `N + 3` epochs follow and that the start is not over up to `T` (`O : Opn`, after `t`); `over_or_left_hues` discharges the latter by a case split.
2. **So the start is over in time or `LeaderLeft`** (`over_or_left_hues`, and `start_left_hues` from the start of a run), every even `n ≥ 12`, any number of colours.  `SevenLastManyLeader` has this for two colours and `n ≥ 8`.
3. **Ten robots** (`over_or_left_ten`, for `n ≥ 10`): what is left of C1 is `TenLeft`.  There some follower rests or moves exactly on its row with an old target, `Behind` a nearer follower of its half that is under its row.  No run with this
   state is given, and none is excluded.

For two colours and `n ≥ 12` this says that `SevenLastManyPlaces.Last`, which contains C1, does not occur at the first last step after a rest, under the hypotheses of `no_c1_of_rest`.  The closed case there is in use for `n = 8`, where C1 does occur
(`SevenLastManyStates.rest_reached`), and perhaps for `n = 10`.

## The proof

The proofs for two colours find the ranks and the colours of the pending followers.  Here no rank is used, only a count.

* **One wrong call in each half beside the nearest follower** (`SevenLastManyStates.wrong_one`, which has no hypothesis on the colours).
* **The order of the heights** (`lower_of_nearer`).  Let `q` be pending and not called wrongly, and `Y` the level of its last call.  At this call each nearer follower was on its row under `Y`, and it has not gone up since; so at
  `t` it is at most `Y - X` over its row under `X`.  The target of `q` is at least `Y - X` over the row of `q`, and `q` is above its target.  So each nearer follower is strictly lower over its row than `q`.
* **Who is off its row** is the closest one of the colour of a leader, one for each base (`Views`): above the row in the other half, under it in the own half.
* **The count** (`count`).  Leave out the two leaders, `g`, and for each half the nearest follower beside `g` and the one with a wrong call: `n - 7` or more remain, all with targets at most `1/4` off their rows.  A pending one is
  above its row, or exactly on it and `Behind` a nearer one: one for each base.  A resting one is, by C1, the closest one of the colour of a leader: one for each base.  So `n - 7 ≤ 4`.  If nobody is `Behind` another, a pending and a
  resting one of one base would be the same robot, and `n - 7 ≤ 2`.

All of it is proof; there was no search and no simulation.

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Open* is `O : Opn`: Duo, `IsFrame`, and the start is not over up to `T`; so what has it is a step of a proof by
contradiction.  *Low* is `hH : Low` (`H` bounds the heights of the leaders over the robots at time `0`); *Sizes* are `hN : H + 6κ + 9 + 2δ/α ≤ Nδ/α` and `hJ : H + 8κ + 10 ≤ Jδ/α`, `κ` the number of colours.  *Rest* is
`s₀ ≤ t` and `still` (all robots rest at `s₀`).  *Way* is `JK` (`Indoors` and `LooseOrder` from `s₀` to `t`) and `first` (no last step from `s₀` to before `t`).

| Theorem | Hypotheses | Status |
|---|---|---|
| **`start_left_hues`** | Duo, `12 ≤ n`, `hF : IsFrame`, Low, Sizes, `W` (no leader outside at time `0`), `hE` (`huesEpochs` epochs) | PROVED here, over time; the second alternative is OPEN |
| **`over_or_left_hues`** | Duo, `12 ≤ n`, `hF : IsFrame`, Low, Sizes, `K : RestRooted` at `s`, `hE` (`huesEpochs` epochs) | PROVED here, over time; the second alternative is OPEN |
| `over_or_left_ten` | Duo, `10 ≤ n`, `hF : IsFrame`, Low, Sizes, `K : RestRooted` at `s`, `hE` (`huesEpochs` epochs) | PROVED here, over time; `LeaderLeft` and `TenLeft` are OPEN |
| **`no_c1_of_rest`** | Open, `12 ≤ n`, Low, `hN`, Rest, Way, `V : Views` (`g` reads `a` and `X`), `hE` (`N + 3` epochs from `t`) | PROVED here |
| `few_of_rest` | Open, `8 ≤ n`, Low, `hN`, Rest, Way, `V : Views`, `c1 : C1`, `hE` (`N + 3` epochs from `t`) | PROVED here |
| `lower_of_nearer` | Duo, `S : Side` (one half of the run in numbers), `tm₀`, `tm : Team` at `s₀` and `t`, Rest, `sink` (no target above its place) | PROVED here, over time |
| `count` | `tm : Team`, `n` even, `8 ≤ n`, `hl`, `hl'`, `ne` (the two leaders), `inn` (all others are followers), `V : Views`, `low` (the order of the heights, but for one follower in each half; it also concludes `q ∉ M`), `rest` (who is not `old` is outside `M`), `c1` | PROVED here, one state |
| `Closest.one` | `tm`, `n` even, `h`, `h'` (two closest ones for one base), `hi`, `hj` (followers), `si`, `sj` (each counts for the other) | PROVED here, one state |
| `hues_off` | `V : Views`, `hq`, `hf` (a follower beside `g`), `h` (off its row) | PROVED here, one state |

`Closest`, `Behind`, `TenLeft`, `huesEpochs` are definitions.  That the hypotheses of `over_or_left_hues` hold together for some run with `n ≥ 12` and three colours is not checked in Lean.

## Not covered here

* **`n = 8` with three or more colours in case C1**: OPEN.  The count leaves room there, and with two colours C1 does occur; what follows the first last step (`SevenLastManyPlaces`, two colours) is not done for three colours.
* **`n = 10` in case C1 with three or more colours**: only the reduction to `TenLeft`; OPEN.  (Two colours are closed by `SevenLastManyLeader`.)
* Item (2) of the task, an admitted run with three colours in which a fact of the two-colour proof fails: none is given.  By hand only: the bound of `SevenLastManyStates.level_own` and `level_other` uses that a nearest follower of
  rank `2` cannot be called for a larger rank, which is so for two colours only.
* **C2** with the true colour, and the cases A (no follower is called at `t` with all leaders on their base columns) and B (a leader with its target off its base column): left in `LeaderLeft`, nothing new is proved about them here.
* Runs that start with a leader outside, or from a state that is not `RestRooted`; a start with pending moves.
* Even teams of 4 or 6 robots, odd teams, and what comes after the start is over (`Over` is not separation).
* So neither the whole start of the program nor Theorem 2 for the revision is proved, and no run that is never over is given.  The printed program of the paper is not formalised here.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the signals on p. 188), of which this is a revision.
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

namespace SevenLastManyHues

open SevenSeenService (halfOf mem_half below far same_half)
open SevenLastFalls (Views)

/-! ## 1. One state: a count of the followers -/

section count

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β X : ℝ} {g i j k l l' p q : Fin n} {a : Fin m} {M : Finset (Fin n)} {old : Fin n → Prop}

/-- `q` is the closest follower of the colour of the leader of `β`, among those that `S` holds for. -/
def Closest (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (S : Fin n → Prop) (β : ℝ) (q : Fin n) : Prop :=
  ∃ p, Leads x β p ∧ col p = col q ∧ ∀ k, S k → Foll n (x k).1 → col k = col q → |(x q).1 - β| ≤ |(x k).1 - β|

/-- For each base there is only one closest follower of the colour of its leader. -/
theorem Closest.one {S S' : Fin n → Prop} (tm : Team x col e) (ho : ¬ Odd n) (h : Closest x col S β i) (h' : Closest x col S' β j) (hi : Foll n (x i).1) (hj : Foll n (x j).1) (si : S' i) (sj : S j) : i = j := by
  obtain ⟨p, hp, c1, h1⟩ := h
  obtain ⟨p', hp', c2, h2⟩ := h'
  obtain rfl := tm.lead_one hp hp'
  exact SevenLastManyLeader.closest_one tm ho hp.1 hi hj (h1 j sj hj (c2.symm.trans c1)) (h2 i si hi (c1.symm.trans c2))

/-- A follower above its row is the closest one across for some base; one under its row is it for the base of its own half. -/
theorem hues_off (V : Views col x g a X) (hq : q ≠ g) (hf : Foll n (x q).1) (h : gap col x X q ≠ 0) :
    ∃ β, Closest x col (· ≠ g) β q ∧ ((gap col x X q < 0 ∧ Own β (x q).1) ∨ (0 < gap col x X q ∧ ¬ Own β (x q).1)) := by
  obtain ⟨β, p, hp, hpc, ht, hk, -⟩ := (V.others q hq hf).2 h
  exact ⟨β, ⟨p, hp, hpc, hk⟩, ht⟩

/-- **`q` waits behind a low one**: it is exactly on its row with an old target, and a nearer follower of its half is under its row. -/
def Behind (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (old : Fin n → Prop) (g : Fin n) (X β : ℝ) (k q : Fin n) : Prop :=
  k ∈ halfOf x β ∧ q ∈ halfOf x β ∧ k ≠ g ∧ q ≠ g ∧ far x β k < far x β q ∧ gap col x X k < 0 ∧ gap col x X q = 0 ∧ old q

/-- **The count.**  `M` is a set of followers and `old` a property (in the use: a target off the row, and an old target).  Let in each half all followers but one that are `old` be higher over their rows than every nearer one,
and outside `M` if there is a nearer one (`low`); let those that are not `old` be outside `M` (`rest`), and let C1 hold (`c1`).  Then there are at most eleven robots, and with ten or more some follower is `Behind` another. -/
theorem count (tm : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (hl : Leads x b l) (hl' : Leads x b' l') (ne : b ≠ b') (inn : ∀ j, j ≠ l → j ≠ l' → Foll n (x j).1) (V : Views col x g a X)
    (low : ∀ β, Base n β → ∃ q₀, ∀ q ∈ halfOf x β, q ≠ q₀ → q ≠ g → old q → ∀ k ∈ halfOf x β, k ≠ g → far x β k < far x β q → gap col x X k < gap col x X q ∧ q ∉ M)
    (rest : ∀ q, q ≠ g → Foll n (x q).1 → ¬ old q → q ∉ M)
    (c1 : ∀ k j, k ∉ M → Foll n (x k).1 → ¬ old k → ¬ SevenLastPending.First M col x k → j ∉ M → Foll n (x j).1 → j ≠ k → False) :
    n < 12 ∧ (10 ≤ n → ∃ β k q, Base n β ∧ Behind x col old g X β k q) := by
  have bases : ∀ {β}, Base n β → β = b ∨ β = b' := fun {β} hβ => by
    by_contra h'
    obtain ⟨h3, h4⟩ := not_or.1 h'
    rcases (base_even ho).1 hβ with a1 | a1 <;> rcases (base_even ho).1 hl.1 with a2 | a2 <;> rcases (base_even ho).1 hl'.1 with a3 | a3 <;> first
      | exact h3 (a1.trans a2.symm)
      | exact h4 (a1.trans a3.symm)
      | exact ne (a2.trans a3.symm)
  have side : ∀ {q}, Foll n (x q).1 → ∃ β, Base n β ∧ q ∈ halfOf x β := fun {q} hq => by
    by_cases h : Own b (x q).1
    · exact ⟨b, hl.1, mem_half.2 ⟨hq, h⟩⟩
    · exact ⟨b', hl'.1, mem_half.2 ⟨hq, by_contra fun h' => ne (not_own_one hl.1 hl'.1 h h')⟩⟩
  have own : ∀ {β γ q}, Base n β → Base n γ → q ∈ halfOf x β → Own γ (x q).1 → γ = β := fun hβ hγ hq h => own_unique hγ hβ (tm.onCol (mem_half.1 hq).1) h (mem_half.1 hq).2
  -- the nearest follower beside `g`
  have near : ∀ β, Base n β → ∃ ν ∈ halfOf x β, ν ≠ g ∧ ∀ q ∈ halfOf x β, q ≠ g → q ≠ ν → far x β ν < far x β q := fun β hβ => by
    have h3 := SevenLateSignals.half_three tm ho n8 hβ
    have h4 := Finset.pred_card_le_card_erase (s := halfOf x β) (a := g)
    obtain ⟨ν, hν, hm⟩ := Finset.exists_min_image ((halfOf x β).erase g) (far x β) (Finset.card_pos.1 (by omega))
    obtain ⟨h5, h6⟩ := Finset.mem_erase.1 hν
    refine ⟨ν, h6, h5, fun q hq hqg hne => lt_of_le_of_ne (hm q (Finset.mem_erase.2 ⟨hqg, hq⟩)) fun h => hne ?_⟩
    exact (tm.foll_inj (mem_half.1 h6).1 (mem_half.1 hq).1 (dist_one ho hβ (tm.onCol (mem_half.1 h6).1) (tm.onCol (mem_half.1 hq).1) h)).symm
  obtain ⟨ν, νH, νg, νm⟩ := near b hl.1
  obtain ⟨ν', νH', νg', νm'⟩ := near b' hl'.1
  obtain ⟨q₀, lo⟩ := low b hl.1
  obtain ⟨q₀', lo'⟩ := low b' hl'.1
  let E : Finset (Fin n) := Finset.univ \ {l, l', g, ν, ν', q₀, q₀'}
  have memE : ∀ {q}, q ∈ E → q ≠ l ∧ q ≠ l' ∧ q ≠ g ∧ q ≠ ν ∧ q ≠ ν' ∧ q ≠ q₀ ∧ q ≠ q₀' := fun {q} h => by
    have h := (Finset.mem_sdiff.1 h).2
    simpa [not_or] using h
  have hE : n ≤ E.card + 7 := by
    have h1 := Finset.le_card_sdiff ({l, l', g, ν, ν', q₀, q₀'} : Finset (Fin n)) Finset.univ
    have h2 : ({l, l', g, ν, ν', q₀, q₀'} : Finset (Fin n)).card ≤ 7 := (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_six)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    change n - _ ≤ E.card at h1
    omega
  have fo : ∀ {q}, q ∈ E → Foll n (x q).1 := fun h => inn _ (memE h).1 (memE h).2.1
  -- an old one of `E` has a nearer follower that is lower over its row
  have key : ∀ {q}, q ∈ E → old q → ∃ β k, Base n β ∧ k ∈ halfOf x β ∧ q ∈ halfOf x β ∧ k ≠ g ∧ far x β k < far x β q ∧ gap col x X k < gap col x X q ∧ q ∉ M := fun {q} hq ho' => by
    obtain ⟨-, -, h1, h2, h3, h4, h5⟩ := memE hq
    obtain ⟨β, hβ, hqβ⟩ := side (fo hq)
    rcases bases hβ with rfl | rfl
    · have := lo q hqβ h4 h1 ho' ν νH νg (νm q hqβ h1 h2)
      exact ⟨β, ν, hβ, νH, hqβ, νg, νm q hqβ h1 h2, this⟩
    · have := lo' q hqβ h5 h1 ho' ν' νH' νg' (νm' q hqβ h1 h3)
      exact ⟨β, ν', hβ, νH', hqβ, νg', νm' q hqβ h1 h3, this⟩
  have out : ∀ {q}, q ∈ E → q ∉ M := fun {q} hq => by
    by_cases h : old q
    · obtain ⟨-, -, -, -, -, -, -, -, h⟩ := key hq h; exact h
    · exact rest q (memE hq).2.2.1 (fo hq) h
  -- what an old one of `E` is: above its row, or `Behind`
  have kind : ∀ {q}, q ∈ E → old q → (∃ β, Base n β ∧ Closest x col (· ≠ g) β q ∧ 0 < gap col x X q) ∨ ∃ β k, Base n β ∧ Behind x col old g X β k q ∧ Closest x col (· ≠ g) β k := fun {q} hq ho' => by
    obtain ⟨β, k, hβ, hk, hqβ, kg, hlt, hgap, -⟩ := key hq ho'
    have qg := (memE hq).2.2.1
    rcases lt_trichotomy (gap col x X q) 0 with h | h | h
    · exfalso
      obtain ⟨γ, c, ⟨-, o⟩ | ⟨h', -⟩⟩ := hues_off V qg (fo hq) h.ne
      swap
      · linarith
      obtain ⟨γ', c', ⟨-, o'⟩ | ⟨h', -⟩⟩ := hues_off V kg (mem_half.1 hk).1 (by linarith)
      swap
      · linarith
      have hγ : Base n γ := by obtain ⟨p, hp, -⟩ := c; exact hp.1
      have hγ' : Base n γ' := by obtain ⟨p, hp, -⟩ := c'; exact hp.1
      obtain rfl := own hβ hγ hqβ o
      obtain rfl := own hβ hγ' hk o'
      have := c.one tm ho c' (fo hq) (mem_half.1 hk).1 qg kg
      rw [this] at hlt; exact lt_irrefl _ hlt
    · right
      rw [h] at hgap
      obtain ⟨γ', c', ⟨-, o'⟩ | ⟨h', -⟩⟩ := hues_off V kg (mem_half.1 hk).1 hgap.ne
      swap
      · linarith
      have hγ' : Base n γ' := by obtain ⟨p, hp, -⟩ := c'; exact hp.1
      obtain rfl := own hβ hγ' hk o'
      exact ⟨γ', k, hβ, ⟨hk, hqβ, kg, qg, hlt, hgap, h, ho'⟩, c'⟩
    · left
      obtain ⟨γ, c, -⟩ := hues_off V qg (fo hq) h.ne'
      exact ⟨γ, by obtain ⟨p, hp, -⟩ := c; exact hp.1, c, h⟩
  -- a resting one of `E` is the closest one outside `M`
  have still : 2 ≤ E.card → ∀ {q}, q ∈ E → ¬ old q → ∃ β, Base n β ∧ Closest x col (· ∉ M) β q := fun h2 {q} hq ho' => by
    obtain ⟨j, hj, jq⟩ := Finset.exists_mem_ne (by omega : 1 < E.card) q
    by_contra hno
    refine c1 q j (out hq) (fo hq) ho' (fun ⟨β, p, hp, hpc, h⟩ => hno ⟨β, hp.1, p, hp, hpc, h⟩) (out hj) (fo hj) jq
  have hb2 : ({b, b'} : Finset ℝ).card ≤ 2 := Finset.card_le_two
  constructor
  · -- one old and one resting follower for each base
    by_contra h12
    have h2 : 2 ≤ E.card := by omega
    have h3 : ∀ q, ∃ z : ℝ × Bool, q ∈ E → Base n z.1 ∧ ((z.2 = true ∧ old q ∧ ((Closest x col (· ≠ g) z.1 q ∧ 0 < gap col x X q) ∨ ∃ k, Behind x col old g X z.1 k q ∧ Closest x col (· ≠ g) z.1 k)) ∨
        (z.2 = false ∧ Closest x col (· ∉ M) z.1 q)) := fun q => by
      by_cases hq : q ∈ E
      swap
      · exact ⟨(0, true), fun h => absurd h hq⟩
      by_cases ho' : old q
      · rcases kind hq ho' with ⟨β, hβ, h, h'⟩ | ⟨β, k, hβ, h, h'⟩
        · exact ⟨(β, true), fun _ => ⟨hβ, .inl ⟨rfl, ho', .inl ⟨h, h'⟩⟩⟩⟩
        · exact ⟨(β, true), fun _ => ⟨hβ, .inl ⟨rfl, ho', .inr ⟨k, h, h'⟩⟩⟩⟩
      · obtain ⟨β, hβ, h⟩ := still h2 hq ho'
        exact ⟨(β, false), fun _ => ⟨hβ, .inr ⟨rfl, h⟩⟩⟩
    choose φ hφ using h3
    have h4 : E.card ≤ (({b, b'} : Finset ℝ) ×ˢ (Finset.univ : Finset Bool)).card := by
      refine Finset.card_le_card_of_injOn φ (fun q hq => ?_) fun q hq q' hq' hqq => ?_
      · have := bases (hφ q hq).1
        simp [this]
      have hq : q ∈ E := hq
      have hq' : q' ∈ E := hq'
      obtain ⟨hβ, h⟩ := hφ q hq
      obtain ⟨-, h'⟩ := hφ q' hq'
      rw [← hqq] at h'
      have g1 := (memE hq).2.2.1
      have g2 := (memE hq').2.2.1
      rcases h with ⟨t1, -, h⟩ | ⟨t1, h⟩ <;> rcases h' with ⟨t2, -, h'⟩ | ⟨t2, h'⟩
      · rcases h with ⟨h, p1⟩ | ⟨k, h, p1⟩ <;> rcases h' with ⟨h', p2⟩ | ⟨k', h', p2⟩
        · exact h.one tm ho h' (fo hq) (fo hq') g1 g2
        · exfalso
          obtain ⟨a1, -, a3, -, -, a6, -⟩ := h'
          have := h.one tm ho p2 (fo hq) (mem_half.1 a1).1 g1 a3
          rw [this] at p1; linarith
        · exfalso
          obtain ⟨a1, -, a3, -, -, a6, -⟩ := h
          have := h'.one tm ho p1 (fo hq') (mem_half.1 a1).1 g2 a3
          rw [this] at p2; linarith
        · -- two that are `Behind` in one half: the nearer one would be lower
          obtain ⟨a1, a2, a3, -, a5, a6, a7, a8⟩ := h
          obtain ⟨-, b2, -, -, b5, b6, b7, b8⟩ := h'
          have no : ∀ {q q' β}, Base n β → q ∈ E → q' ∈ E → q ∈ halfOf x β → q' ∈ halfOf x β → old q → gap col x X q = 0 → gap col x X q' = 0 → far x β q' < far x β q → False := by
            intro q q' β hβ hq hq' m1 m2 o1 z1 z2 hlt
            obtain ⟨-, -, h1, -, -, h4, h5⟩ := memE hq
            have g2 := (memE hq').2.2.1
            rcases bases hβ with rfl | rfl
            · have := (lo q m1 h4 h1 o1 q' m2 g2 hlt).1; linarith
            · have := (lo' q m1 h5 h1 o1 q' m2 g2 hlt).1; linarith
          rcases lt_trichotomy (far x (φ q).1 q) (far x (φ q).1 q') with h | h | h
          · exact (no hβ hq' hq b2 a2 b8 b7 a7 h).elim
          · exact tm.foll_inj (fo hq) (fo hq') (dist_one ho hβ (tm.onCol (fo hq)) (tm.onCol (fo hq')) h)
          · exact (no hβ hq hq' a2 b2 a8 a7 b7 h).elim
      · rw [t1] at t2; exact absurd t2 (by decide)
      · rw [t1] at t2; exact absurd t2 (by decide)
      · exact h.one tm ho h' (fo hq) (fo hq') (out hq) (out hq')
    rw [Finset.card_product, Finset.card_univ, Fintype.card_bool] at h4
    omega
  · -- without one that is `Behind`, one follower for each base
    intro h10
    by_contra hno
    have h2 : 2 ≤ E.card := by omega
    have h3 : ∀ q, ∃ β : ℝ, q ∈ E → Base n β ∧ ((old q ∧ Closest x col (· ≠ g) β q) ∨ (¬ old q ∧ Closest x col (· ∉ M) β q)) := fun q => by
      by_cases hq : q ∈ E
      swap
      · exact ⟨0, fun h => absurd h hq⟩
      by_cases ho' : old q
      · rcases kind hq ho' with ⟨β, hβ, h, -⟩ | ⟨β, k, hβ, h, -⟩
        · exact ⟨β, fun _ => ⟨hβ, .inl ⟨ho', h⟩⟩⟩
        · exact absurd ⟨β, k, q, hβ, h⟩ hno
      · obtain ⟨β, hβ, h⟩ := still h2 hq ho'
        exact ⟨β, fun _ => ⟨hβ, .inr ⟨ho', h⟩⟩⟩
    choose φ hφ using h3
    have h4 : E.card ≤ ({b, b'} : Finset ℝ).card := by
      refine Finset.card_le_card_of_injOn φ (fun q hq => ?_) fun q hq q' hq' hqq => ?_
      · have := bases (hφ q hq).1
        simp [this]
      have hq : q ∈ E := hq
      have hq' : q' ∈ E := hq'
      obtain ⟨-, h⟩ := hφ q hq
      obtain ⟨-, h'⟩ := hφ q' hq'
      rw [← hqq] at h'
      have g1 := (memE hq).2.2.1
      have g2 := (memE hq').2.2.1
      rcases h with ⟨-, h⟩ | ⟨-, h⟩ <;> rcases h' with ⟨-, h'⟩ | ⟨-, h'⟩
      · exact h.one tm ho h' (fo hq) (fo hq') g1 g2
      · exact h.one tm ho h' (fo hq) (fo hq') (out hq) g2
      · exact h.one tm ho h' (fo hq) (fo hq') g1 (out hq')
      · exact h.one tm ho h' (fo hq) (fo hq') (out hq) (out hq')
    omega

end count

/-! ## 2. The run up to the first last step after a rest -/

section runs

open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLastManyStates (Side side_of pending_call wrong_one)
open SevenLastTwoOld (offRows mem_off)
open SevenLastManyPlaces (C1)
open SevenLastManyLeader (LeaderLeft)
open SevenLastOutsideOld (RestRooted)
open SevenLooseBreak (Opn Low)
open SevenSpan (plc tgt)
open SevenMixed (Duo)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' g p ν : Fin w.1.n} {a : Fin w.1.m} {s₀ s t T N J : ℕ} {H X : ℝ}

/-- **What the last calls of one half say of the heights at `t`**, any number of colours.  All followers of the half but one: if `q` has an old target at `t`, then each nearer follower `k` is lower over its row than `q`, and the
target of `q` is not lower over the row of `q` than `k` over its own. -/
theorem lower_of_nearer (D : Duo r α c e b b' l l') (S : Side r α c β p ν s₀ t) (tm₀ : Team (plc r α c s₀) w.1.col e) (tm : Team (plc r α c t) w.1.col e) (st : s₀ ≤ t) (still : tgt r α c s₀ = plc r α c s₀)
    (sink : SevenLoosePending.AllSink r α c t) :
    ∃ q₀, ∀ q ∈ halfOf (plc r α c t) β, q ≠ q₀ → tgt r α c t q ≠ plc r α c t q → ∀ k ∈ halfOf (plc r α c t) β, far (plc r α c t) β k < far (plc r α c t) β q →
      gap w.1.col (plc r α c t) X k < gap w.1.col (plc r α c t) X q ∧ gap w.1.col (plc r α c t) X k ≤ (tgt r α c t q).2 - rowOf w.1.col X q := by
  have F := S.flow
  have hh : ∀ {q}, q ∈ halfOf (plc r α c t) β ↔ q ∈ halfOf (plc r α c s₀) β := fun {q} => by rw [same_half tm₀ tm, mem_half]
  have fr : ∀ {q}, q ∈ halfOf (plc r α c t) β → far (plc r α c t) β q = far (plc r α c s₀) β q := fun {q} hq => by
    unfold far
    rw [D.column t fun γ hγ hw => tm₀.not_foll ⟨hγ, hw⟩ (mem_half.1 (hh.1 hq)).1]
  obtain ⟨q₀, W⟩ := wrong_one F S.three S.nn
  refine ⟨q₀, fun q hq hq0 old k hk hlt => ?_⟩
  rw [fr hk, fr hq] at hlt
  have hq' := hh.1 hq
  have hk' := hh.1 hk
  have hi := SevenLooseHalt.inner_of tm (mem_half.1 hq).1
  have qν : q ≠ ν := fun h => by
    subst h
    by_cases h' : k = q
    · rw [h'] at hlt; exact lt_irrefl _ hlt
    · exact lt_asymm hlt (F.min k hk' h')
  obtain ⟨x, h0, h1, ⟨hix, hlk, hz⟩, h4⟩ := pending_call D st still hi old
  obtain ⟨e0, e1, -⟩ := D.look hlk
  have nz : (tgt r α c (x + 1) q).2 ≠ (tgt r α c x q).2 := by
    have := SevenLastManyTrue.height_ne D (t := x + 1) (D.inner (x + 1) hix) (by rw [e1]; exact hz)
    rwa [e1, ← e0] at this
  have hC := (F.foll x h0 h1 q hq').resolve_left nz
  have hW := W q hq' qν hq0 x h0 h1 hC
  obtain ⟨Y, i, -, -, -, -, -, near, -⟩ := hC
  have yν := near ν F.mem (F.min q hq' qν)
  have yk := near k hk' hlt
  have ak := F.anti hk' h0 h1.le le_rfl
  have lo : (tgt r α c t q).2 < (plc r α c t q).2 := lt_of_le_of_ne (sink _ hi) (SevenLastManyTrue.height_ne D hi old)
  simp only at hW yν yk ak
  rw [h4] at hW
  have row : ∀ j, rowOf w.1.col X j = X - below w.1.col j := fun j => rfl
  unfold gap
  rw [row, row]
  constructor <;> linarith

/-- **C1 at the first last step `t` after a rest at `s₀`: at most eleven robots**, so at most ten, any number of colours; and with ten robots some follower waits exactly on its row `Behind` a nearer one that is under its
row. -/
theorem few_of_rest (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (st : s₀ ≤ t) (still : tgt r α c s₀ = plc r α c s₀) (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v) (first : ∀ v, s₀ ≤ v → v < t → ¬ LastStep r α c v)
    (V : Views w.1.col (plc r α c t) g a X) (c1 : C1 r α c X t) (hE : r.EpochsBetween (N + 2 + 1) t T) :
    w.1.n < 12 ∧ (10 ≤ w.1.n → ∃ β k q, Base w.1.n β ∧ Behind (plc r α c t) w.1.col (fun i => tgt r α c t i ≠ plc r α c t i) g X β k q) := by
  have D := O.duo
  obtain ⟨ν', S'⟩ := side_of O n8 hH hN hE st still JK first
  obtain ⟨ν, S⟩ := side_of O.symm n8 hH.symm hN hE st still (fun v h1 h2 => ⟨(JK v h1 h2).1.symm, (JK v h1 h2).2.symm⟩) first
  have sink := (JK t st le_rfl).2.loose.sink
  have tm₀ := SevenLoosePending.team_le D ((JK s₀ le_rfl st).1.all D)
  have tm := SevenLoosePending.team_le D ((JK t st le_rfl).1.all D)
  have inn : ∀ {j}, Foll w.1.n (plc r α c t j).1 → Inner w.1.n (plc r α c t j).1 := fun h => SevenLooseHalt.inner_of tm h
  have fit : ∀ {q}, q ≠ g → Foll w.1.n (plc r α c t q).1 → |gap w.1.col (plc r α c t) X q| ≤ 1 / 4 := fun h1 h2 => (V.others _ h1 h2).1
  refine count (b := b) (b' := b') (l := l) (l' := l') (M := offRows r α c X t) tm D.even n8 (D.lead t) (D.lead' t) D.ne (fun j h1 h2 => ?_) V (fun β hβ => ?_) (fun q hqg hq hold h => ?_)
    fun k j h1 h2 h3 h4 h5 h6 h7 => c1 ⟨k, j, h1, inn h2, not_not.1 h3, h4, h5, inn h6, h7⟩
  · refine Inner.foll fun β hβ hw => ?_
    rcases D.third (t := t) ⟨hβ, hw⟩ with ⟨-, h⟩ | ⟨-, h⟩
    · exact h1 h
    · exact h2 h
  · have key : ∃ q₀, ∀ q ∈ halfOf (plc r α c t) β, q ≠ q₀ → tgt r α c t q ≠ plc r α c t q → ∀ k ∈ halfOf (plc r α c t) β, far (plc r α c t) β k < far (plc r α c t) β q →
        gap w.1.col (plc r α c t) X k < gap w.1.col (plc r α c t) X q ∧ gap w.1.col (plc r α c t) X k ≤ (tgt r α c t q).2 - rowOf w.1.col X q := by
      by_cases h : β = b
      · subst h; exact lower_of_nearer D S tm₀ tm st still sink
      · have h' : β = b' := by
          rcases (base_even D.even).1 hβ with a1 | a1 <;> rcases (base_even D.even).1 (D.lead t).1 with a2 | a2 <;> rcases (base_even D.even).1 (D.lead' t).1 with a3 | a3 <;> first
            | exact absurd (a1.trans a2.symm) h
            | exact a1.trans a3.symm
            | exact absurd (a2.trans a3.symm) D.ne
        subst h'; exact lower_of_nearer D S' tm₀ tm st still sink
    obtain ⟨q₀, W⟩ := key
    refine ⟨q₀, fun q hq hq0 hqg old k hk hkg hlt => ?_⟩
    obtain ⟨h1, h2⟩ := W q hq hq0 old k hk hlt
    refine ⟨h1, fun h => absurd (mem_off.1 h).2 (not_lt.2 ?_)⟩
    have h3 := (abs_le.1 (fit hkg (mem_half.1 hk).1)).1
    have h4 := (abs_le.1 (fit hqg (mem_half.1 hq).1)).2
    have h5 := sink _ (inn (mem_half.1 hq).1)
    unfold gap at h4
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · refine absurd (mem_off.1 h).2 (not_lt.2 ?_)
    rw [not_not.1 hold]
    exact fit hqg hq

/-- **Case C1 does not occur for twelve robots or more**, any number of colours. -/
theorem no_c1_of_rest (O : Opn r α c e b b' l l' T) (n12 : 12 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (st : s₀ ≤ t) (still : tgt r α c s₀ = plc r α c s₀) (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v) (first : ∀ v, s₀ ≤ v → v < t → ¬ LastStep r α c v)
    (V : Views w.1.col (plc r α c t) g a X) (hE : r.EpochsBetween (N + 2 + 1) t T) : ¬ C1 r α c X t := fun c1 =>
  absurd (few_of_rest O (by omega) hH hN st still JK first V c1 hE).1 (by omega)

/-- **Ten robots, what is left of C1** at the first last step after `s`: C1, and some follower waits exactly on its row `Behind` a nearer one that is under its row. -/
def TenLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s T : ℕ) : Prop :=
  w.1.n = 10 ∧ ∃ t, s ≤ t ∧ t ≤ T ∧ LastStep r α c t ∧ (∀ v, s ≤ v → v < t → ¬ LastStep r α c v) ∧ ∃ g a X, SevenLooseCut.Called r α c t g ∧ Views w.1.col (plc r α c t) g a X ∧ C1 r α c X t ∧
    ∃ β k q, Base w.1.n β ∧ Behind (plc r α c t) w.1.col (fun i => tgt r α c t i ≠ plc r α c t i) g X β k q

/-- The number of epochs of `over_or_left_ten` and `over_or_left_hues`. -/
def huesEpochs (n κ : ℕ) (ρ H : ℝ) (J N S : ℕ) : ℕ := SevenLastPending.leftEpochs n κ ρ H J N S + (N + 2 + 1)

/-- **From a rest, every even `n ≥ 10`, any number of colours: the start is over in time, or `LeaderLeft`, or `TenLeft`.** -/
theorem over_or_left_ten (D : Duo r α c e b b' l l') (n10 : 10 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (huesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) : (∃ u ≤ T, Over r α c u) ∨ LeaderLeft r α c s T ∨ TenLeft r α c s T := by
  obtain ⟨s₀, h1, h2, still, h4⟩ := K
  have left := fun T' => SevenLastManyTrue.over_or_left_root D (by omega) hF hH hN hJ (s := s₀) (T := T') ⟨s₀, le_rfl, h2, fun i _ => by rw [still], fun _ h5 h6 => absurd h5 (not_le.2 h6)⟩
  unfold huesEpochs at hE
  -- the number of epochs is large, and Lean must not compute it
  generalize SevenLastPending.leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L₁ at hE left
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add L₁ hE
  have T1 := epochs_le hE₂
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩
  obtain ⟨s₁, s1, -, -, t, t0, tT, hL, first, -, h⟩ := (left T₁ (epochs_earlier h1 hE₁)).resolve_left fun ⟨u, hu, h⟩ => hO ⟨u, hu.trans T1, h⟩
  have st : s ≤ t := not_lt.1 fun h5 => h4 t t0 h5 hL
  have first' : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v := fun v h5 h6 => first v (s1.trans (h1.trans h5)) h6
  rcases h with h | h | ⟨home, JK, g, a, X, i, j, call, -, -, -, -, -, V, -, -, -, ⟨c1, -, -⟩ | ⟨rfl, c2⟩⟩
  · exact .inr (.inl ⟨t, st, tT.trans T1, hL, first', .inl h⟩)
  · exact .inr (.inl ⟨t, st, tT.trans T1, hL, first', .inr (.inl h)⟩)
  · obtain ⟨h5, h6⟩ := few_of_rest O (by omega) hH hN t0 still (fun v h5 h6 => JK v (s1.trans h5) h6) (fun v h5 h6 => first v (s1.trans h5) h6) V c1 (epochs_earlier tT hE₂)
    have := D.even
    exact .inr (.inr ⟨by rw [Nat.odd_iff] at this; omega, t, st, tT.trans T1, hL, first', g, a, X, call, V, c1, h6 n10⟩)
  · exact .inr (.inl ⟨t, st, tT.trans T1, hL, first', .inr (.inr ⟨home, g, X, call, V, c2⟩)⟩)

/-- **From a rest, every even `n ≥ 12`, any number of colours: the start is over in time, or `LeaderLeft`.**  So case C1 is closed. -/
theorem over_or_left_hues (D : Duo r α c e b b' l l') (n12 : 12 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (huesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) : (∃ u ≤ T, Over r α c u) ∨ LeaderLeft r α c s T :=
  (over_or_left_ten D (by omega) hF hH hN hJ K hE).imp_right fun h => h.resolve_right fun h => absurd h.1 (by omega)

/-- **From the start of a run** in a frame with no leader outside, every even `n ≥ 12`, any number of colours: the start is over in time, or `LeaderLeft`. -/
theorem start_left_hues (D : Duo r α c e b b' l l') (n12 : 12 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0)
    (hE : r.EpochsBetween (huesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) 0 T) : (∃ u ≤ T, Over r α c u) ∨ LeaderLeft r α c 0 T := by
  have left := over_or_left_hues D n12 hF hH hN hJ (SevenLastOutsideOld.restRooted_rest D (by omega) (by unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 hF).2]) W) (T := T)
  generalize huesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L at hE left
  exact left hE

end runs

end SevenLastManyHues

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

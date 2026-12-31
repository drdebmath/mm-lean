module

public import MobilityMatters.Survey.Separation.Async.SevenMixed

@[expose] public section

/-!
# Seventh revision for `separation/async`: `NoSink` for at least ten robots

Hub task 7195.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own seventh revision** (`Async/RevisedSeven.lean`, task
7113), never the printed one: nothing here says that the paper is right or wrong.  No survey row is booked.

**`SevenMixed.NoSink` is proved for all teams of at least ten robots, and it holds trivially for odd `n`.  Open: `n = 6` and
`n = 8`.**

| source | Lean | status |
|---|---|---|
| ours: `SevenMixed.NoSink`, on p. 188 | `SevenMixed.NoSink` | **OPEN** for `n = 6, 8` |
| ours: the same for one world | `SevenNoSink.NoSinkFor`, `noSink_iff` | DEFINED, equivalence PROVED |
| ours: `n ≥ 10` | `SevenNoSink.noSink_ten` | PROVED, no open statement |
| ours: what is left | `SevenNoSink.noSink_of` | PROVED (CONDITIONAL: `NoSinkFor w` for the worlds with 6 or 8 robots) |
| ours: the statement about the followers alone, `n ≥ 10` | `SevenNoSink.sink` | PROVED, no open statement; no hypothesis on the views of the leaders or on `Over` |
| p. 188, LAST SIGNAL: what a *Look* that moves a follower has read | `SevenNoSink.read_of` | PROVED; hypothesis: the leader of its half is exactly on its base column |

## Why, for `n ≥ 10`

A follower of the half of a leader on its base column moves only in the final phase.  Such a *Look* reads some `Ξ` and some
colour for the own one.  A follower that is off its row calls a leader of its own colour, and it is the closest one of this
colour to that base; the same holds for the robot that moves (`Read.me`, `Read.ext`).  So there are at most two *extreme* robots
(`Key`, true colours).  A robot that is not extreme is seen exactly on its row (`Read.exact`), and it moves only if it takes a
false colour for its own (`Read.false_colour`), that is, if it stands at least about one row away from the others.

Four followers are in the half, so two of them, `f` and `f'`, are not extreme.  If both sank, both had a last *Look* with
`Ξ < v + 1/4`.  Between that of `f'` and the next one of `f` no other robot of the half can move by a *Look*: it would see `f` and
`f'` on exact rows of one `Ξ`.  But the other two robots must be near `Ξ` at both ends, and the two values of `Ξ` differ by at
least `3/4` (`core`).

## The hand argument in the brief is doubtful for `n = 6`

The brief expects that all readings are equal up to whole rows and that no follower sinks by more than `1/2`.  **For `n = 6`,
by hand, not proved and not refuted**: if both followers of the *other* half still have old targets of a signal, they can go down
together, step by step; the readings `Ξ` go down with them, and the two followers of this half can follow by `1/4` a *Look*.  An
old target of a signal is at most `κ + 1/2` below its robot, so this gives a sink of up to `κ + 1/2`, which is exactly the bound
of `NoSink`.  I found no run that sinks more.  So a proof for `n = 6` needs the followers of the other half and their old targets.

## What is left (a flat list)

1. `n = 8`, three followers in the half: only one of them need be non-extreme, and `core` needs two.  The search below found a sink
   of at most `1/2`, with the other half arbitrary, so the followers of the half alone should be enough.
2. `n = 6`, two followers in the half: they alone are not enough (control below).  See the section above.

`SevenMixed.mixedEnds_of` also needs `Span`, and `Span` is refuted (task 7190); so `NoSink` alone does not give `MixedEnds`.

## Search: not a proof, and without a control on whole runs, so weak evidence only

Own C++ program on the followers of **one half only** (integers, so exact, on a grid of quarters; once of eighths): the rule of
the last signals for these robots, the other half and the heights of the leaders arbitrary, a robot that has not moved yet at any
grid height `≥ v` up to a limit (`1` above `v` for three, `1/2` above for four followers, `3/4` for the grid of eighths).  All
state spaces were complete.  Three followers: two colours (also eighths) and three colours, four followers: two colours.  The
least sink of the highest robot is `1/2` for three followers and `0` for four.  **Control**: the same program with two followers finds a
sink without bound.  It was not run on whole runs, not from `SevenPhi.bad_run`, and it says nothing about `n = 6`.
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

namespace SevenNoSink

open Settle (Cells facts_of lt_mix mix_lt le_mix mix_le)
open SevenSpan (plc tgt)
open SevenOver (HomeX WaitX)
open SevenMixed (Turn Duo)

/-! ## One *Look* that moves a follower -/

section units

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' ρ : ℝ} {i l l' : Fin n} {z : ℝ × ℝ}
  {ξ : Fin n → ℝ} {F : Fin n → Prop}

/-- With the colours `a`, robot `j` has the colour of one of the leaders `l`, `l'` and is the closest one of this colour to
the base of that leader.  `ξ` are the columns, `F` says who is a follower. -/
def Ext (F : Fin n → Prop) (ξ : Fin n → ℝ) (a : Fin n → Fin m) (b b' : ℝ) (l l' j : Fin n) : Prop :=
  (a l = a j ∧ ∀ k, F k → a k = a j → |ξ j - b| ≤ |ξ k - b|) ∨ (a l' = a j ∧ ∀ k, F k → a k = a j → |ξ j - b'| ≤ |ξ k - b'|)

/-- **What a *Look* that moves follower `i` to `z` has read**: the reading `Ξ`, and `c` for the own colour. -/
structure Read (F : Fin n → Prop) (ξ : Fin n → ℝ) (col : Fin n → Fin m) (b b' : ℝ) (l l' : Fin n) (x : Fin n → ℝ × ℝ)
    (i : Fin n) (z : ℝ × ℝ) (Ξ : ℝ) (c : Fin m) : Prop where
  mem : c ∈ palette col
  near : ∀ j, F j → |(x j).2 + rk (palette col) (Function.update col i c j) + 1 / 2 - Ξ| ≤ 1 / 4
  goal : ∃ d β : ℝ, |d| ≤ 1 / 4 ∧ 0 ≤ β ∧ β ≤ 1 ∧ z.2 = (x i).2 + β * (Ξ - (rk (palette col) c + 1 / 2) + d - (x i).2)
  me : Ext F ξ (Function.update col i c) b b' l l' i
  ext : ∀ j, F j → (x j).2 + rk (palette col) (Function.update col i c j) + 1 / 2 ≠ Ξ →
    Function.update col i c j = c ∧ Ext F ξ (Function.update col i c) b b' l l' j
  full : 1 / 2 ≤ |z.2 - (x i).2| → (col l = c ∧ col l' = c) ∧ ∀ k, F k → Function.update col i c k = c →
    |ξ i - b| ≤ |ξ k - b| ∧ |ξ i - b'| ≤ |ξ k - b'|

/-- **Every *Look* that moves a follower is a `Read`**, if the leader of its half is exactly on its base column. -/
theorem read_of (hn : 5 ≤ n) (hodd : ¬ Odd n) (hc : Cells x e) (hi : Inner n (x i).1) (hT : Turn col x i ρ z)
    (hW : ¬ ∃ h, WaitX x h) (hz : z ≠ x i) (hl : Leads x b l) (hl' : Leads x b' l') (hbb : b ≠ b')
    (ho : Own b (x i).1) (hon : (x l).1 = b)
    (hF : ∀ k, F k ↔ Inner n (x k).1) (hξ : ∀ k, F k → ξ k = (x k).1) :
    ∃ Ξ c, Read F ξ col b b' l l' x i z Ξ c := by
  obtain ⟨Q, σ, β, t, hσ, hQ, hs, b0, b1, hz', -⟩ := hT
  have hA := SevenSpan.pts_iff hQ
  have stay : t ≠ ((x i).1, 0) := fun h => hz (by rw [hz', h]; exact SevenSpan.way_self (x i) β)
  rcases hs with ⟨-, H, -, ⟨-, ht⟩ | ⟨hu, -⟩⟩ | ⟨-, ⟨⟨h, hW'⟩, -⟩ | ⟨-, hs⟩⟩
  · exact absurd ht stay
  · exact absurd hi hu
  · exact absurd ⟨_, (SevenOver.waitAt_iff hA).1 hW'⟩ hW
  rcases hs with ⟨-, hs⟩ | ⟨hu, -⟩
  swap
  · exact absurd hi hu
  rcases hs with ⟨⟨c₀, hcK₀, f, -, hS⟩, ht⟩ | ⟨-, ht⟩
  swap
  · exact absurd ht stay
  have hin : ∀ q ∈ Q, (q.1, if Inner n q.1.1 then q.2 else f q.1) ∈ Paint n f (insert (((x i).1, (0 : ℝ)), c₀) Q) :=
    fun q hq => Finset.mem_image_of_mem (fun q : (ℝ × ℝ) × Fin m => (q.1, if Inner n q.1.1 then q.2 else f q.1))
      (Finset.mem_insert_of_mem hq)
  have hNear : ∀ q ∈ Q, ∀ b, Base n b → Wide q.1.1 b → Near q.1.1 b := fun q hq b hb hw => (hS.1 b hb _ (hin q hq) hw).1
  have hT : tidy n Q = Q := tidy_eq hNear
  have hli : ∀ {b l}, Leads x b l → l ≠ i := fun hl h => hi _ hl.1 (h ▸ hl.2)
  have hcol : OnCol n (x i).1 := by
    rcases hc i with ⟨hb', hw'⟩ | ⟨-, e'⟩
    · exact absurd hw' (hi _ hb')
    · exact ⟨e i, (e i).isLt, e'⟩
  unfold Three.FollowerStep at ht
  rw [hT] at ht
  rcases ht with ⟨-, ⟨-, b₁, hb₁, q, hq, hnear, Ξ, k, ⟨hsig, k1, k2, ho₁, -, -⟩, hr, h0, ht⟩ | ⟨-, ht⟩⟩ |
    ⟨-, ⟨-, ht⟩ | ⟨-, ⟨-, c, hcK, Ξ, hR, hRep⟩ | ⟨-, ht⟩⟩⟩
  · -- no signal from a leader on its base column
    exfalso
    have e1 : b₁ = b := by
      have hh : half n = ((n : ℝ) - 1) / 2 := rfl
      have hnr : (5 : ℝ) ≤ n := by exact_mod_cast hn
      have hu0 : (x i).1 ≠ 0 := fun h0 => by
        obtain ⟨j, hj, hj'⟩ := hcol
        rw [h0, hh] at hj'
        have : (2 * j + 1 : ℝ) = n := by linarith
        exact hodd ⟨j, by exact_mod_cast this.symm⟩
      change 0 ≤ (x i).1 * b₁ at ho₁
      change 0 ≤ (x i).1 * b at ho
      rcases (base_even hodd).1 hl.1 with r1 | r1 <;> rcases (base_even hodd).1 hb₁ with r2 | r2
      · rw [r1, r2]
      · exfalso; rw [r1] at ho; rw [r2] at ho₁
        exact hu0 (by nlinarith)
      · exfalso; rw [r1] at ho; rw [r2] at ho₁
        exact hu0 (by nlinarith)
      · rw [r1, r2]
    subst e1
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    have hj : Leads x b₁ j := ⟨hb₁, wide_of_near hnear⟩
    obtain rfl := SevenSpan.lead_one hn hc hj hl
    have hsig' : (x j).1 = (sig n (palette col).card b₁ Ξ (x i).1 k).1 := by
      have h := congrArg Prod.fst hsig
      exact h
    exact SevenMixed.sig_off hb₁ hcol ho hi.foll k1 k2 (hsig'.symm.trans hon)
  · exact absurd ht stay
  · exact absurd ht stay
  swap
  · exact absurd ht stay
  -- the final phase
  obtain ⟨a, ha⟩ : ∃ a, a = Function.update col i c := ⟨_, rfl⟩
  have ai : a i = c := by rw [ha, Function.update_self]
  have aj : ∀ {j}, j ≠ i → a j = col j := fun h => by rw [ha, Function.update_of_ne h]
  obtain ⟨W, hWd⟩ : ∃ W : GridView m, W = insert (((x i).1, (0 : ℝ)), c) Q := ⟨_, rfl⟩
  rw [← hWd] at hR hRep
  have mem : ∀ j, ((((x j).1, (x j).2 - (x i).2) : ℝ × ℝ), a j) ∈ W := fun j => by
    rw [hWd]
    by_cases hj : j = i
    · subst hj; rw [ai, sub_self]; exact Finset.mem_insert_self _ _
    · rw [aj hj]; exact Finset.mem_insert_of_mem (hQ.mem hj)
  have all : ∀ q ∈ W, ∃ j, q = (((x j).1, (x j).2 - (x i).2), a j) := fun q hq => by
    rw [hWd] at hq
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact ⟨i, by rw [ai, sub_self]⟩
    · obtain ⟨j, hj, rfl⟩ := (hQ q).1 hq
      exact ⟨j, by rw [aj hj]; rfl⟩
  have foll : ∀ {k}, F k → Foll n (x k).1 := fun h => ((hF _).1 h).foll
  have offe : ∀ j, off (palette col) Ξ (((x j).1, (x j).2 - (x i).2), a j) =
      (x j).2 + rk (palette col) (a j) + 1 / 2 - (Ξ + (x i).2) := fun j => by
    unfold off row; simp only; ring
  have hFi : F i := (hF i).2 hi
  -- both leaders
  have bases : ∀ {β}, Base n β → β = b ∨ β = b' := fun {β} h => by
    rcases (base_even hodd).1 h with h | h <;> rcases (base_even hodd).1 hl.1 with h1 | h1 <;>
      rcases (base_even hodd).1 hl'.1 with h2 | h2 <;> first
      | exact .inl (h.trans h1.symm)
      | exact .inr (h.trans h2.symm)
      | exact absurd (h1.trans h2.symm) hbb
  have close : ∀ {β j}, Base n β → Closest n W (((x j).1, (x j).2 - (x i).2), a j) β → F j →
      (∀ j', Leads x β j' → a j' = a j) → Ext F ξ a b b' l l' j := by
    intro β j hβ hcl hj hle
    have h : ∀ k, F k → a k = a j → |ξ j - β| ≤ |ξ k - β| := fun k hk hak => by
      rw [hξ j hj, hξ k hk]; exact hcl _ (mem k) (foll hk) hak
    rcases bases hβ with rfl | rfl
    · exact .inl ⟨hle l hl, h⟩
    · exact .inr ⟨hle l' hl', h⟩
  obtain ⟨⟨⟨-, hP, -⟩, hLone⟩, -, -⟩ := hR
  -- the cases of the reply
  have hLeg : Legit n (palette col) W Ξ := by
    rcases hRep with ⟨-, ht⟩ | ⟨h, -⟩
    · exact absurd ht stay
    · by_contra h'; exact h ⟨hodd, h'⟩
  have callsExt : ∀ {β j}, F j → Calls n (palette col) W Ξ (((x j).1, (x j).2 - (x i).2), a j) β →
      ∀ j', Leads x β j' → a j' = a j := fun {β j} hj hC j' hj' =>
    hLeg _ (mem j) (foll hj) β hC _ (mem j') (hNear _ (hQ.mem (hli hj')) β hj'.1 hj'.2)
  have offExt : ∀ j, F j → (x j).2 + rk (palette col) (a j) + 1 / 2 ≠ Ξ + (x i).2 → Ext F ξ a b b' l l' j := by
    intro j hj h
    obtain ⟨β, hC⟩ := (hP _ (mem j) (foll hj)).2 (by rw [offe]; exact sub_ne_zero.2 h)
    exact close hC.1 hC.2.1 hj (callsExt hj hC)
  have needExt : ∀ {β}, Needs n (palette col) W Ξ (x i).1 c β → ∀ j', Leads x β j' → a j' = a i := by
    rintro β ⟨hβ, -, q, hq, h1, h2, -⟩ j' hj'
    obtain ⟨j, rfl⟩ := all q hq
    have hj : Leads x β j := ⟨hβ, by
      change (x j).1 = β at h1
      rw [h1]; exact wide_of_near (by unfold Near; rw [sub_self, abs_zero]; norm_num)⟩
    rw [SevenSpan.lead_one hn hc hj' hj, ai]; exact h2
  have needCl : ∀ {β}, Needs n (palette col) W Ξ (x i).1 c β →
      Closest n W (((x i).1, (x i).2 - (x i).2), a i) β := by
    rintro β ⟨-, h, -⟩
    rw [ai, sub_self]; exact h
  have near : ∀ j, F j → |(x j).2 + rk (palette col) (a j) + 1 / 2 - (Ξ + (x i).2)| ≤ 1 / 4 := fun j hj => by
    rw [← offe]; exact (hP _ (mem j) (foll hj)).1
  have nI := abs_le.1 (near i hFi)
  rw [ai] at nI
  have ez : z.2 = (x i).2 + β * t.2 := by rw [hz']; unfold partWay; simp only; ring
  have clb : ∀ {β}, Base n β → Closest n W (((x i).1, (x i).2 - (x i).2), a i) β → ∀ k, F k → a k = c →
      |ξ i - β| ≤ |ξ k - β| := fun hβ h k hk hak => by
    rw [hξ i hFi, hξ k hk]; exact h _ (mem k) (foll hk) (hak.trans ai.symm)
  have both : ∀ {β γ}, Base n β → Base n γ → β ≠ γ → Closest n W (((x i).1, (x i).2 - (x i).2), a i) β →
      Closest n W (((x i).1, (x i).2 - (x i).2), a i) γ → (∀ j', Leads x β j' → a j' = a i) →
      (∀ j', Leads x γ j' → a j' = a i) → (col l = c ∧ col l' = c) ∧ ∀ k, F k → a k = c →
        |ξ i - b| ≤ |ξ k - b| ∧ |ξ i - b'| ≤ |ξ k - b'| := by
    intro β γ h1 h2 hne c1 c2 l1 l2
    have e1 : ∀ {j}, a j = a i → j ≠ i → col j = c := fun h hj => by rw [← aj hj, h, ai]
    rcases bases h1 with h3 | h3 <;> rcases bases h2 with h4 | h4
    · exact absurd (h3.trans h4.symm) hne
    · rw [h3] at h1 c1 l1; rw [h4] at h2 c2 l2
      exact ⟨⟨e1 (l1 l hl) (hli hl), e1 (l2 l' hl') (hli hl')⟩, fun k hk h => ⟨clb h1 c1 k hk h, clb h2 c2 k hk h⟩⟩
    · rw [h3] at h1 c1 l1; rw [h4] at h2 c2 l2
      exact ⟨⟨e1 (l2 l hl) (hli hl), e1 (l1 l' hl') (hli hl')⟩, fun k hk h => ⟨clb h2 c2 k hk h, clb h1 c1 k hk h⟩⟩
    · exact absurd (h3.trans h4.symm) hne
  have callI : (x i).2 + rk (palette col) c + 1 / 2 ≠ Ξ + (x i).2 →
      ∃ β, Calls n (palette col) W Ξ (((x i).1, (x i).2 - (x i).2), a i) β := fun h =>
    (hP _ (mem i) (foll hFi)).2 (by rw [offe, ai]; exact sub_ne_zero.2 h)
  have offi : off (palette col) Ξ (((x i).1, (x i).2 - (x i).2), a i) = rk (palette col) c + 1 / 2 - Ξ := by
    rw [offe, ai]; ring
  have ltz : ∀ {τ : ℝ}, t.2 = τ → 1 / 2 ≤ |z.2 - (x i).2| → 1 / 2 ≤ |τ| := fun {τ} h1 h2 => by
    rw [ez, h1, add_sub_cancel_left, abs_mul, abs_of_nonneg b0] at h2
    nlinarith [abs_nonneg τ]
  refine ⟨Ξ + (x i).2, c, ?_⟩
  rcases hRep with ⟨-, ht⟩ | ⟨-, ⟨⟨⟨γ, hγ⟩, -⟩, ⟨hSt, ⟨⟨γ', hγ', hO⟩, ht⟩ | ⟨hno, ht⟩⟩ | ⟨-, ht⟩⟩ | ⟨-, ht⟩⟩
  · exact absurd ht stay
  · -- a last signal down
    have et : t.2 = Ξ - (rk (palette col) c + 1 / 2) - 1 / 4 := by rw [ht]; rfl
    refine ⟨hcK, ha ▸ near, ⟨-(1 / 4), β, by norm_num, b0, b1, by rw [ez, et]; ring⟩,
      ha ▸ close hγ'.1 (needCl hγ') hFi (needExt hγ'), fun j hj h => ?_, fun h => ?_⟩
    · rw [← ha] at h ⊢
      refine ⟨by_contra fun hne => h ?_, offExt j hj h⟩
      have := hSt.2 _ (mem j) (foll hj) hne
      have e2 : (x j).2 - (x i).2 = Ξ - (rk (palette col) (a j) + 1 / 2) := this
      linarith
    · have h2 := ltz et h
      have h3 : rk (palette col) c + 1 / 2 - Ξ = 1 / 4 := by
        rcases le_abs.1 h2 with h2 | h2 <;> linarith [nI.1, nI.2]
      obtain ⟨β', hC⟩ := callI (fun h => by linarith)
      have hno : ¬ Own β' (x i).1 := by
        rcases hC.2.2 with ⟨h4, -⟩ | ⟨-, h4⟩
        · rw [offi] at h4; linarith
        · exact h4
      rw [← ha]
      exact both hγ'.1 hC.1 (fun h => hno (h ▸ hO)) (needCl hγ') hC.2.1 (needExt hγ') (callsExt hFi hC)
  · -- a last signal up
    have et : t.2 = Ξ - (rk (palette col) c + 1 / 2) + 1 / 4 := by rw [ht]; rfl
    refine ⟨hcK, ha ▸ near, ⟨1 / 4, β, by norm_num, b0, b1, by rw [ez, et]; ring⟩,
      ha ▸ close hγ.1 (needCl hγ) hFi (needExt hγ), fun j hj h => ?_, fun h => ?_⟩
    · rw [← ha] at h ⊢
      refine ⟨by_contra fun hne => h ?_, offExt j hj h⟩
      have := hSt.2 _ (mem j) (foll hj) hne
      have e2 : (x j).2 - (x i).2 = Ξ - (rk (palette col) (a j) + 1 / 2) := this
      linarith
    · have h2 := ltz et h
      have h3 : rk (palette col) c + 1 / 2 - Ξ = -(1 / 4) := by
        rcases le_abs.1 h2 with h2 | h2 <;> linarith [nI.1, nI.2]
      obtain ⟨β', hC⟩ := callI (fun h => by linarith)
      have hO : Own β' (x i).1 := by
        rcases hC.2.2 with ⟨-, h4⟩ | ⟨h4, -⟩
        · exact h4
        · rw [offi] at h4; linarith
      rw [← ha]
      exact both hγ.1 hC.1 (fun h => hno ⟨γ, hγ, h ▸ hO⟩) (needCl hγ) hC.2.1 (needExt hγ) (callsExt hFi hC)
  · exact absurd ht stay
  · -- back to the row
    have et : t.2 = Ξ - (rk (palette col) c + 1 / 2) := by rw [ht]; rfl
    have hoff : (x i).2 + rk (palette col) c + 1 / 2 ≠ Ξ + (x i).2 := fun h => stay (by
      rw [ht]; refine Prod.ext rfl ?_
      show Ξ - (rk (palette col) c + 1 / 2) = 0
      linarith)
    refine ⟨hcK, ha ▸ near, ⟨0, β, by norm_num, b0, b1, by rw [ez, et]; ring⟩,
      ha ▸ offExt i hFi (by rw [ai]; exact hoff), fun j hj h => ?_, fun h => ?_⟩
    · rw [← ha] at h ⊢
      refine ⟨?_, offExt j hj h⟩
      have := hLone _ (mem j) _ (mem i) (foll hj) (foll hFi) (by rw [offe]; exact sub_ne_zero.2 h)
        (by rw [offe, ai]; exact sub_ne_zero.2 hoff)
      exact this.trans ai
    · exfalso
      have h2 := ltz et h
      rcases le_abs.1 h2 with h2 | h2 <;> linarith [nI.1, nI.2]

/-- Robots that stand on different columns between the bases: the distance to one base gives the column. -/
structure Cols (F : Fin n → Prop) (ξ : Fin n → ℝ) (b b' : ℝ) : Prop where
  inj : ∀ p q, F p → F q → ξ p = ξ q → p = q
  far : ∀ p q, F p → F q → |ξ p - b| = |ξ q - b| → ξ p = ξ q
  far' : ∀ p q, F p → F q → |ξ p - b'| = |ξ q - b'| → ξ p = ξ q
  sum : ∀ p q, F p → F q → |ξ p - b| + |ξ p - b'| = |ξ q - b| + |ξ q - b'|

/-- **At most two robots of one colour are extreme**, one for each leader. -/
theorem Cols.two (C : Cols F ξ b b') {a : Fin n → Fin m} {p q s : Fin n} (hp : F p) (hq : F q) (hs : F s) (h1 : a p = a q)
    (h2 : a q = a s) (p1 : Ext F ξ a b b' l l' p) (p2 : Ext F ξ a b b' l l' q) (p3 : Ext F ξ a b b' l l' s) :
    p = q ∨ q = s ∨ p = s := by
  have k1 : ∀ {u v}, F u → F v → a u = a v → (∀ k, F k → a k = a u → |ξ u - b| ≤ |ξ k - b|) →
      (∀ k, F k → a k = a v → |ξ v - b| ≤ |ξ k - b|) → u = v := fun hu hv e h h' =>
    C.inj _ _ hu hv (C.far _ _ hu hv (le_antisymm (h _ hv e.symm) (h' _ hu e)))
  have k2 : ∀ {u v}, F u → F v → a u = a v → (∀ k, F k → a k = a u → |ξ u - b'| ≤ |ξ k - b'|) →
      (∀ k, F k → a k = a v → |ξ v - b'| ≤ |ξ k - b'|) → u = v := fun hu hv e h h' =>
    C.inj _ _ hu hv (C.far' _ _ hu hv (le_antisymm (h _ hv e.symm) (h' _ hu e)))
  rcases p1 with ⟨-, p1⟩ | ⟨-, p1⟩ <;> rcases p2 with ⟨-, p2⟩ | ⟨-, p2⟩ <;> rcases p3 with ⟨-, p3⟩ | ⟨-, p3⟩
  · exact .inl (k1 hp hq h1 p1 p2)
  · exact .inl (k1 hp hq h1 p1 p2)
  · exact .inr (.inr (k1 hp hs (h1.trans h2) p1 p3))
  · exact .inr (.inl (k2 hq hs h2 p2 p3))
  · exact .inr (.inl (k1 hq hs h2 p2 p3))
  · exact .inr (.inr (k2 hp hs (h1.trans h2) p1 p3))
  · exact .inl (k2 hp hq h1 p1 p2)
  · exact .inl (k2 hp hq h1 p1 p2)

namespace Read

variable {Ξ : ℝ} {c : Fin m} (R : Read F ξ col b b' l l' x i z Ξ c)

include R

/-- The robot that looks is within `1/4` of the row of the colour it takes for its own, and so is all of its way. -/
theorem way (hi : F i) {y : ℝ} (hy : y ∈ Set.uIcc (x i).2 z.2) : |y + rk (palette col) c + 1 / 2 - Ξ| ≤ 1 / 4 := by
  have h1 := abs_le.1 (R.near i hi)
  rw [Function.update_self] at h1
  obtain ⟨d, β, hd, b0, b1, e⟩ := R.goal
  have h2 := abs_le.1 hd
  have h3 : -(1 / 4) ≤ z.2 + rk (palette col) c + 1 / 2 - Ξ ∧ z.2 + rk (palette col) c + 1 / 2 - Ξ ≤ 1 / 4 := by
    rw [e]; constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  rw [abs_le]
  rcases Set.mem_uIcc.1 hy with h | h <;> constructor <;> linarith [h.1, h.2, h1.1, h1.2, h3.1, h3.2]

theorem other {j : Fin n} (hj : F j) (hji : j ≠ i) : |(x j).2 + rk (palette col) (col j) + 1 / 2 - Ξ| ≤ 1 / 4 := by
  have := R.near j hj
  rwa [Function.update_of_ne hji] at this

/-- **A robot that is not extreme with the true colours is seen exactly on its row.** -/
theorem exact {j : Fin n} (hj : F j) (hji : j ≠ i) (li : l ≠ i) (li' : l' ≠ i) (hk : ¬ Ext F ξ col b b' l l' j) :
    (x j).2 + rk (palette col) (col j) + 1 / 2 = Ξ := by
  by_contra h
  obtain ⟨h1, h2⟩ := R.ext j hj (by rwa [Function.update_of_ne hji])
  rw [Function.update_of_ne hji] at h1
  have key : ∀ k, col k = col j → Function.update col i c k = col j := fun k hk => by
    by_cases h : k = i
    · subst h; rw [Function.update_self, h1]
    · rw [Function.update_of_ne h, hk]
  unfold Ext at h2
  rw [Function.update_of_ne hji, Function.update_of_ne li, Function.update_of_ne li'] at h2
  exact hk (h2.imp (fun h => ⟨h.1, fun k hk e => h.2 k hk (key k e)⟩) fun h => ⟨h.1, fun k hk e => h.2 k hk (key k e)⟩)

/-- **A robot that is not extreme with the true colours moves only if it takes a false colour for its own.** -/
theorem false_colour (hk : ¬ Ext F ξ col b b' l l' i) :
    1 ≤ |(rk (palette col) (col i) : ℝ) - rk (palette col) c| := by
  have hne : rk (palette col) (col i) ≠ rk (palette col) c := fun h => by
    have h1 := rk_eq_of_mem (mem_palette col i) R.mem h
    have h2 := R.me
    rw [← h1, Function.update_eq_self] at h2
    exact hk h2
  have : (1 : ℤ) ≤ |(rk (palette col) (col i) : ℤ) - rk (palette col) c| := Int.one_le_abs (by
    intro h; exact hne (by exact_mod_cast sub_eq_zero.1 h))
  exact_mod_cast this

/-- At most one other robot is off its row. -/
theorem one_off (C : Cols F ξ b b') (hi : F i) {p q : Fin n} (hp : F p) (hq : F q) (hpi : p ≠ i) (hqi : q ≠ i) (hpq : p ≠ q)
    (h1 : (x p).2 + rk (palette col) (col p) + 1 / 2 ≠ Ξ) : (x q).2 + rk (palette col) (col q) + 1 / 2 = Ξ := by
  by_contra h2
  obtain ⟨e1, x1⟩ := R.ext p hp (by rwa [Function.update_of_ne hpi])
  obtain ⟨e2, x2⟩ := R.ext q hq (by rwa [Function.update_of_ne hqi])
  rcases C.two hi hp hq ((Function.update_self i c col).trans e1.symm) (e1.trans e2.symm) R.me x1 x2 with h | h | h
  · exact hpi h.symm
  · exact hpq h
  · exact hqi h.symm

end Read

end units

/-! ## The followers of a half in a run -/

section runs

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c : ℝ} {e : Fin w.1.n ≃ Fin w.1.n}
  {b b' : ℝ} {l l' : Fin w.1.n}

/-- Robot `g` looks at time `u` and gets a target that is not its place. -/
def Moves (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (u : ℕ) (g : Fin w.1.n) : Prop :=
  r.Looks u g ∧ tgt r α c (u + 1) g ≠ plc r α c u g

/-- `g` is a follower of the half of the base `b`. -/
def Half (r : SepERun (axesAt δ) program w.1 w.junk) (α c b : ℝ) (g : Fin w.1.n) : Prop :=
  Inner w.1.n (plc r α c 0 g).1 ∧ Own b (plc r α c 0 g).1

/-- `Read` for the places at time `u` of a run. -/
abbrev ReadAt (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (u : ℕ) (g : Fin w.1.n)
    (Ξ : ℝ) (a : Fin w.1.m) : Prop :=
  Read (fun k => Inner w.1.n (plc r α c 0 k).1) (fun k => (plc r α c 0 k).1) w.1.col b b' l l' (plc r α c u) g
    (tgt r α c (u + 1) g) Ξ a

/-- `g` has the colour of a leader and is the closest follower of this colour to its base. -/
abbrev Key (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' g : Fin w.1.n) : Prop :=
  Ext (fun k => Inner w.1.n (plc r α c 0 k).1) (fun k => (plc r α c 0 k).1) w.1.col b b' l l' g

theorem looks_same {t : ℕ} {i j : Fin w.1.n} (h : r.Looks t i) (h' : r.Looks t j) : i = j := by
  have := h.1.symm.trans h'.1
  injection this

theorem mix_mem {x y p q β : ℝ} (hx : x ∈ Set.uIcc p q) (hy : y ∈ Set.uIcc p q) (b0 : 0 ≤ β) (b1 : β ≤ 1) :
    x + β * (y - x) ∈ Set.uIcc p q :=
  ⟨le_mix b0 b1 hx.1 hy.1, mix_le b0 b1 hx.2 hy.2⟩

theorem uIcc_diff {x y p q : ℝ} (hx : x ∈ Set.uIcc p q) (hy : y ∈ Set.uIcc p q) : |x - y| ≤ |q - p| := by
  rcases Set.mem_uIcc.1 hx with h | h <;> rcases Set.mem_uIcc.1 hy with h' | h' <;> rw [abs_le] <;>
    constructor <;> cases abs_cases (q - p) <;> linarith [h.1, h.2, h'.1, h'.2]

variable (D : Duo r α c e b b' l l')

include D

theorem read_at {u : ℕ} {g : Fin w.1.n} (hon : (plc r α c u l).1 = b) (hg : Half r α c b g) (h : Moves r α c u g) :
    ∃ Ξ a, ReadAt r α c b b' l l' u g Ξ a :=
  read_of D.n5 D.even (D.cells u) (D.inner u hg.1) (D.look h.1).2.2
    (D.symm.no_wait (by rw [hon, SevenOver.offs_self])) h.2 (D.lead u) (D.lead' u) D.ne
    (by rw [D.column u hg.1]; exact hg.2) hon (fun _ => ⟨D.inner u, D.inner 0⟩) fun _ hk => (D.column u hk).symm

/-- Without such a *Look* a robot stays between its place and its target. -/
theorem still {g : Fin w.1.n} {a t : ℕ} (hat : a ≤ t) (h : ∀ u, a ≤ u → u < t → ¬ Moves r α c u g) :
    (plc r α c t g).2 ∈ Set.uIcc (plc r α c a g).2 (tgt r α c a g).2 ∧
      (tgt r α c t g).2 ∈ Set.uIcc (plc r α c a g).2 (tgt r α c a g).2 := by
  induction t, hat using Nat.le_induction with
  | base => exact ⟨Set.left_mem_uIcc, Set.right_mem_uIcc⟩
  | succ t hat ih =>
    obtain ⟨i1, i2⟩ := ih fun u h1 h2 => h u h1 (by omega)
    rcases D.one t g with ⟨β, b0, b1, e1, e2⟩ | ⟨hl, -, e2, -⟩
    · rw [e1, e2]
      exact ⟨mix_mem i1 i2 b0 b1, i2⟩
    · have : tgt r α c (t + 1) g = plc r α c t g := by
        by_contra h'; exact h t hat (by omega) ⟨hl, h'⟩
      rw [this, e2]; exact ⟨i1, i1⟩

theorem after {g : Fin w.1.n} {u t : ℕ} (hu : Moves r α c u g) (hut : u < t) (h : ∀ v, u < v → v < t → ¬ Moves r α c v g) :
    (plc r α c t g).2 ∈ Set.uIcc (plc r α c u g).2 (tgt r α c (u + 1) g).2 ∧
      (tgt r α c t g).2 ∈ Set.uIcc (plc r α c u g).2 (tgt r α c (u + 1) g).2 := by
  have := still D (a := u + 1) hut fun v h1 h2 => h v (by omega) h2
  rwa [(D.look hu.1).2.1] at this

omit D in
/-- The last *Look* that moves `g`. -/
theorem last_move (g : Fin w.1.n) {s t : ℕ} (hst : s ≤ t) : (∀ u, s ≤ u → u < t → ¬ Moves r α c u g) ∨
    ∃ u, s ≤ u ∧ u < t ∧ Moves r α c u g ∧ ∀ v, u < v → v < t → ¬ Moves r α c v g := by
  induction t, hst using Nat.le_induction with
  | base => exact .inl fun u h1 h2 => absurd h1 (by omega)
  | succ t hst ih =>
    by_cases h : Moves r α c t g
    · exact .inr ⟨t, hst, by omega, h, fun v h1 h2 => absurd h1 (by omega)⟩
    · rcases ih with ih | ⟨u, h1, h2, h3, h4⟩
      · refine .inl fun u h1 h2 => ?_
        rcases Nat.lt_or_ge u t with h3 | h3
        · exact ih u h1 h3
        · obtain rfl : u = t := by omega
          exact h
      · refine .inr ⟨u, h1, by omega, h3, fun v h5 h6 => ?_⟩
        rcases Nat.lt_or_ge v t with h7 | h7
        · exact h4 v h5 h7
        · obtain rfl : v = t := by omega
          exact h

theorem cols : Cols (fun k => Inner w.1.n (plc r α c 0 k).1) (fun k => (plc r α c 0 k).1) b b' := by
  have hh : half w.1.n = ((w.1.n : ℝ) - 1) / 2 := rfl
  have at' : ∀ {p}, Inner w.1.n (plc r α c 0 p).1 → (plc r α c 0 p).1 = ((e p : ℕ) : ℝ) - half w.1.n := fun hp =>
    Settle.inner_at D.n5 (D.cells 0) hp
  have hb : ∀ {p}, Inner w.1.n (plc r α c 0 p).1 → |(plc r α c 0 p).1 - half w.1.n| = half w.1.n - (plc r α c 0 p).1 ∧
      |(plc r α c 0 p).1 - -half w.1.n| = (plc r α c 0 p).1 + half w.1.n := fun {p} hp => by
    have h1 : ((e p : ℕ) : ℝ) + 1 ≤ w.1.n := by exact_mod_cast (e p).isLt
    have h2 : (0 : ℝ) ≤ ((e p : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [at' hp]
    constructor
    · rw [abs_of_nonpos (by linarith)]; ring
    · rw [abs_of_nonneg (by linarith)]; ring
  have far : ∀ {β}, Base w.1.n β → ∀ p q, Inner w.1.n (plc r α c 0 p).1 → Inner w.1.n (plc r α c 0 q).1 →
      |(plc r α c 0 p).1 - β| = |(plc r α c 0 q).1 - β| → (plc r α c 0 p).1 = (plc r α c 0 q).1 := by
    intro β hβ p q hp hq h
    rcases (base_even D.even).1 hβ with rfl | rfl
    · rw [(hb hp).1, (hb hq).1] at h; linarith
    · rw [(hb hp).2, (hb hq).2] at h; linarith
  refine ⟨fun p q hp hq h => ?_, far (D.lead 0).1, far (D.lead' 0).1, fun p q hp hq => ?_⟩
  · rw [at' hp, at' hq] at h
    have : ((e p : ℕ) : ℝ) = ((e q : ℕ) : ℝ) := by linarith
    exact e.injective (Fin.ext (by exact_mod_cast this))
  · have hne := D.ne
    rcases (base_even D.even).1 (D.lead 0).1 with h1 | h1 <;> rcases (base_even D.even).1 (D.lead' 0).1 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1, h2, (hb hp).1, (hb hp).2, (hb hq).1, (hb hq).2]; ring
    · rw [h1, h2, (hb hp).1, (hb hp).2, (hb hq).1, (hb hq).2]; ring
    · exact absurd (h1.trans h2.symm) hne

/-- **Two robots that are not extreme cannot both be sent down.** -/
theorem core {s t w₁ w₂ : ℕ} {f f' p q : Fin w.1.n} (hon : ∀ u, s ≤ u → u ≤ t → (plc r α c u l).1 = b) (hf : Half r α c b f)
    (hf' : Half r α c b f') (hp : Half r α c b p) (hq : Half r α c b q) (hff : f ≠ f') (pf : p ≠ f) (pf' : p ≠ f')
    (qf : q ≠ f) (qf' : q ≠ f') (hpq : p ≠ q) (kf : ¬ Key r α c b b' l l' f) (kf' : ¬ Key r α c b b' l l' f') {v : ℝ}
    (hv : ∀ g, Half r α c b g → v ≤ (plc r α c s g).2 ∧ v ≤ (tgt r α c s g).2) (hs : s ≤ w₁) (h12 : w₁ < w₂) (ht : w₂ < t)
    (m1 : Moves r α c w₁ f') (n1 : ∀ u, w₁ < u → u < t → ¬ Moves r α c u f') (m2 : Moves r α c w₂ f) {Ξ₁ Ξ₂ : ℝ}
    {a₁ a₂ : Fin w.1.m} (R1 : ReadAt r α c b b' l l' w₁ f' Ξ₁ a₁) (R2 : ReadAt r α c b b' l l' w₂ f Ξ₂ a₂)
    (l1 : Ξ₁ < v + 1 / 4) (l2 : Ξ₂ < v + 1 / 4) : False := by
  have C := cols D
  have li : ∀ {g}, Half r α c b g → l ≠ g := fun hg h => hg.1 b (D.lead 0).1 (h ▸ (D.lead 0).2)
  have li' : ∀ {g}, Half r α c b g → l' ≠ g := fun hg h => hg.1 b' (D.lead' 0).1 (h ▸ (D.lead' 0).2)
  have rk1 : ∀ j, (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col j) := fun j => by exact_mod_cast rk_pos (mem_palette w.1.col j)
  have fresh : ∀ {g u}, Half r α c b g → s ≤ u → (∀ v, s ≤ v → v < u → ¬ Moves r α c v g) → v ≤ (plc r α c u g).2 :=
    fun hg h1 h2 => (le_inf (hv _ hg).1 (hv _ hg).2).trans (still D h1 h2).1.1
  -- the robot `f` has moved before
  have x1 := R1.exact hf.1 hff (li hf') (li' hf') kf
  obtain ⟨u₀, s0, u01, m0, n0⟩ := (last_move (r := r) (α := α) (c := c) f hs).resolve_left fun h => by
    have := fresh hf hs h; linarith [rk1 f]
  obtain ⟨Ξ₀, a₀, R0⟩ := read_at D (hon u₀ s0 (by omega)) hf m0
  -- its next Look
  have hex : ∃ u, w₁ < u ∧ Moves r α c u f := ⟨w₂, h12, m2⟩
  obtain ⟨u₃, ⟨g1, g2⟩, hmin⟩ : ∃ u, (w₁ < u ∧ Moves r α c u f) ∧ ∀ v, w₁ < v → v < u → ¬ Moves r α c v f :=
    ⟨Nat.find hex, Nat.find_spec hex, fun u h1 h2 h3 => Nat.find_min hex h2 ⟨h1, h3⟩⟩
  have g3 : u₃ ≤ w₂ := by
    by_contra h; exact hmin w₂ h12 (by omega) m2
  obtain ⟨Ξ₃, a₃, R3⟩ := read_at D (hon u₃ (by omega) (by omega)) hf g2
  have x3 := R3.exact hf'.1 hff.symm (li hf) (li' hf) kf'
  have x2 := R2.exact hf'.1 hff.symm (li hf) (li' hf) kf'
  have way' : ∀ u, w₁ < u → u ≤ t → |(plc r α c u f').2 + rk (palette w.1.col) a₁ + 1 / 2 - Ξ₁| ≤ 1 / 4 := fun u h1 h2 =>
    R1.way hf'.1 (after D m1 h1 fun v h3 h4 => n1 v h3 (by omega)).1
  have wayf : ∀ u, w₁ ≤ u → u ≤ u₃ → |(plc r α c u f).2 + rk (palette w.1.col) a₀ + 1 / 2 - Ξ₀| ≤ 1 / 4 := fun u h1 h2 =>
    R0.way hf.1 (after D m0 (by omega) fun v h3 h4 => by
      rcases Nat.lt_trichotomy v w₁ with h5 | rfl | h5
      · exact n0 v h3 h5
      · exact fun h => hff (looks_same h.1 m1.1)
      · exact hmin v h5 (by omega)).1
  have fals := R1.false_colour kf'
  -- no other robot of the half looks meanwhile
  have quiet : ∀ {g}, Half r α c b g → g ≠ f → g ≠ f' → ∀ u, w₁ ≤ u → u < u₃ → ¬ Moves r α c u g := by
    intro g hg gf gf' u h1 h2 hm
    rcases h1.eq_or_lt with rfl | h1
    · exact gf' (looks_same hm.1 m1.1)
    obtain ⟨Ξ, a, R⟩ := read_at D (hon u (by omega) (by omega)) hg hm
    have y1 := R.exact hf.1 gf.symm (li hg) (li' hg) kf
    have y2 := R.exact hf'.1 gf'.symm (li hg) (li' hg) kf'
    have y3 := abs_le.1 (way' u h1 (by omega))
    have y4 := abs_le.1 (wayf u h1.le h2.le)
    have y5 := abs_le.1 (wayf w₁ le_rfl (by omega))
    rcases le_abs.1 fals with h | h <;> linarith [y3.1, y3.2, y4.1, y4.2, y5.1, y5.2]
  have y3 := abs_le.1 (way' u₃ g1 (by omega))
  have y2 := abs_le.1 (way' w₂ h12 ht.le)
  -- the others have looked before, and go on
  have go : ∀ {g}, Half r α c b g → g ≠ f → g ≠ f' → ∃ u Ξ a, ReadAt r α c b b' l l' u g Ξ a ∧
      |(plc r α c u₃ g).2 - (plc r α c w₁ g).2| ≤ |(tgt r α c (u + 1) g).2 - (plc r α c u g).2| := by
    intro g hg gf gf'
    rcases last_move (r := r) (α := α) (c := c) g (show s ≤ u₃ by omega) with h | ⟨u, h1, h2, h3, h4⟩
    · exfalso
      have k1 := fresh hg (by omega) h
      have k2 := abs_le.1 (R3.other hg.1 gf)
      linarith [rk1 g, k2.1, k2.2, y3.1, y3.2, y2.1, y2.2]
    · have h5 : u < w₁ := by
        by_contra h; exact quiet hg gf gf' u (by omega) h2 h3
      obtain ⟨Ξ, a, R⟩ := read_at D (hon u h1 (by omega)) hg h3
      exact ⟨u, Ξ, a, R, uIcc_diff (after D h3 h2 h4).1 (after D h3 h5 fun v h6 h7 => h4 v h6 (by omega)).1⟩
  have half_le : ∀ {g u Ξ a}, Half r α c b g → ReadAt r α c b b' l l' u g Ξ a →
      |(tgt r α c (u + 1) g).2 - (plc r α c u g).2| ≤ 1 / 2 := by
    intro g u Ξ a hg R
    have k1 := abs_le.1 (R.way hg.1 Set.left_mem_uIcc)
    have k2 := abs_le.1 (R.way hg.1 Set.right_mem_uIcc)
    rw [abs_le]; constructor <;> linarith [k1.1, k1.2, k2.1, k2.2]
  -- a robot that is exact at both times
  have big : ∀ {g}, Half r α c b g → g ≠ f → g ≠ f' →
      (plc r α c w₁ g).2 + rk (palette w.1.col) (w.1.col g) + 1 / 2 = Ξ₁ →
      (plc r α c u₃ g).2 + rk (palette w.1.col) (w.1.col g) + 1 / 2 = Ξ₃ → False := by
    intro g hg gf gf' h1 h3
    obtain ⟨u, Ξ, a, R, h⟩ := go hg gf gf'
    have h := abs_le.1 (h.trans (half_le hg R))
    rcases le_abs.1 fals with k | k <;> linarith [h.1, h.2, y3.1, y3.2]
  -- one robot is off at the first time, another one at the second time
  have fin : ∀ {g g'}, Half r α c b g → Half r α c b g' → g ≠ f → g ≠ f' → g' ≠ f → g ≠ g' →
      (plc r α c u₃ g').2 + rk (palette w.1.col) (w.1.col g') + 1 / 2 ≠ Ξ₃ → False := by
    intro g g' hg hg' gf gf' gf2 hgg h3
    have h4 := R3.one_off C hf.1 hg'.1 hg.1 gf2 gf hgg.symm h3
    obtain ⟨u, Ξ, a, R, h⟩ := go hg gf gf'
    have k1 := abs_le.1 (R1.other hg.1 gf')
    have k2 : 1 / 2 ≤ |(plc r α c u₃ g).2 - (plc r α c w₁ g).2| := by
      rw [le_abs]
      rcases le_abs.1 fals with k | k
      · left; linarith [k1.1, k1.2, y3.1, y3.2]
      · right; linarith [k1.1, k1.2, y3.1, y3.2]
    obtain ⟨⟨c1, c2⟩, hcl⟩ := R.full (k2.trans h)
    obtain ⟨-, hx⟩ := R3.ext g' hg'.1 (by rwa [Function.update_of_ne gf2])
    have hc : w.1.col g' = a := by
      unfold Ext at hx
      rw [Function.update_of_ne gf2, Function.update_of_ne (li hf), Function.update_of_ne (li' hf)] at hx
      rcases hx with ⟨h, -⟩ | ⟨h, -⟩
      · exact h.symm.trans c1
      · exact h.symm.trans c2
    obtain ⟨d1, d2⟩ := hcl g' hg'.1 (by rwa [Function.update_of_ne hgg.symm])
    have d3 := C.sum g g' hg.1 hg'.1
    exact hgg (C.inj g g' hg.1 hg'.1 (C.far g g' hg.1 hg'.1 (le_antisymm d1 (by linarith))))
  by_cases h1 : (plc r α c u₃ q).2 + rk (palette w.1.col) (w.1.col q) + 1 / 2 = Ξ₃
  swap
  · exact fin hp hq pf pf' qf hpq h1
  by_cases h2 : (plc r α c u₃ p).2 + rk (palette w.1.col) (w.1.col p) + 1 / 2 = Ξ₃
  swap
  · exact fin hq hp qf qf' pf hpq.symm h2
  by_cases h3 : (plc r α c w₁ p).2 + rk (palette w.1.col) (w.1.col p) + 1 / 2 = Ξ₁
  · exact big hp pf pf' h3 h2
  · exact big hq qf qf' (R1.one_off C hf'.1 hp.1 hq.1 pf' qf' hpq h3) h1

/-- Four followers in the half of `b`, two of them not extreme. -/
theorem four (hn : 10 ≤ w.1.n) : ∃ f f' p q, (Half r α c b f ∧ Half r α c b f' ∧ Half r α c b p ∧ Half r α c b q) ∧
    f ≠ f' ∧ (p ≠ f ∧ p ≠ f') ∧ (q ≠ f ∧ q ≠ f') ∧ p ≠ q ∧ ¬ Key r α c b b' l l' f ∧ ¬ Key r α c b b' l l' f' := by
  have C := cols D
  have hr : (10 : ℝ) ≤ w.1.n := by exact_mod_cast hn
  have hh : half w.1.n = ((w.1.n : ℝ) - 1) / 2 := rfl
  have pick : ∀ k (hk : k < w.1.n), ¬ Base w.1.n ((k : ℝ) - half w.1.n) → Own b ((k : ℝ) - half w.1.n) →
      Half r α c b (e.symm ⟨k, hk⟩) := by
    intro k hk hnb hown
    have h := D.cells 0 (e.symm ⟨k, hk⟩)
    rw [Equiv.apply_symm_apply] at h
    rcases id h with ⟨hb', -⟩ | ⟨-, e'⟩
    · exact absurd hb' hnb
    · exact ⟨inner_of_fcol D.n5 hnb h, by rw [e']; exact hown⟩
  obtain ⟨T, hT⟩ : ∃ T : Finset (Fin w.1.n), T = Finset.univ.filter fun g => Half r α c b g := ⟨_, rfl⟩
  have mT : ∀ g, g ∈ T ↔ Half r α c b g := fun g => by rw [hT, Finset.mem_filter]; simp
  have h4 : 4 ≤ T.card := by
    have key : ∀ φ : Fin 4 → Fin w.1.n, Function.Injective φ → (∀ i, Half r α c b (e.symm (φ i))) → 4 ≤ T.card := by
      intro φ h1 h2
      have h3 : (Finset.univ.image fun i => e.symm (φ i)).card = 4 := by
        rw [Finset.card_image_of_injective (f := fun i => e.symm (φ i)) _ (fun _ _ h => h1 (e.symm.injective h)),
          Finset.card_univ, Fintype.card_fin]
      rw [← h3]
      refine Finset.card_le_card fun g hg => ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hg
      exact (mT _).2 (h2 i)
    rcases (base_even D.even).1 (D.lead 0).1 with hb | hb
    · refine key (fun i => ⟨w.1.n - 2 - i, by omega⟩) (fun i j h => ?_) fun i => ?_
      · have := congrArg Fin.val h
        simp only at this
        exact Fin.ext (by omega)
      · have hi : ((i : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show (i : ℕ) ≤ 3 by omega)
        have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
        have hc : ((w.1.n - 2 - (i : ℕ) : ℕ) : ℝ) = w.1.n - 2 - (i : ℕ) := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        refine pick _ _ ?_ ?_
        · rw [hc, base_even D.even, hh]; rintro (h | h) <;> linarith
        · unfold Own; rw [hc, hb, hh]; exact mul_nonneg (by linarith) (by linarith)
    · refine key (fun i => ⟨1 + i, by omega⟩) (fun i j h => ?_) fun i => ?_
      · have := congrArg Fin.val h
        simp only at this
        exact Fin.ext (by omega)
      · have hi : ((i : ℕ) : ℝ) ≤ 3 := by exact_mod_cast (show (i : ℕ) ≤ 3 by omega)
        have hi0 : (0 : ℝ) ≤ ((i : ℕ) : ℝ) := Nat.cast_nonneg _
        refine pick _ _ ?_ ?_
        · rw [base_even D.even, hh]; push_cast; rintro (h | h) <;> linarith
        · unfold Own; rw [hb, hh]; push_cast; exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  -- at most one robot is extreme for each leader
  have side : ∀ {β : ℝ} {j : Fin w.1.n}, (∀ p q, Inner w.1.n (plc r α c 0 p).1 → Inner w.1.n (plc r α c 0 q).1 →
      |(plc r α c 0 p).1 - β| = |(plc r α c 0 q).1 - β| → p = q) →
      (T.filter fun g => w.1.col j = w.1.col g ∧ ∀ k, Inner w.1.n (plc r α c 0 k).1 → w.1.col k = w.1.col g →
        |(plc r α c 0 g).1 - β| ≤ |(plc r α c 0 k).1 - β|).card ≤ 1 := by
    intro β j h
    refine Finset.card_le_one.2 fun g hg g' hg' => ?_
    obtain ⟨a1, a2, a3⟩ := Finset.mem_filter.1 hg
    obtain ⟨b1, b2, b3⟩ := Finset.mem_filter.1 hg'
    have a1 := ((mT _).1 a1).1
    have b1 := ((mT _).1 b1).1
    exact h g g' a1 b1 (le_antisymm (a3 g' b1 (b2.symm.trans a2)) (b3 g a1 (a2.symm.trans b2)))
  have s1 := side (β := b) (j := l) fun p q hp hq h => C.inj p q hp hq (C.far p q hp hq h)
  have s2 := side (β := b') (j := l') fun p q hp hq h => C.inj p q hp hq (C.far' p q hp hq h)
  obtain ⟨N, hN⟩ : ∃ N : Finset (Fin w.1.n), N = T.filter fun g => ¬ Key r α c b b' l l' g := ⟨_, rfl⟩
  have hsub : T ⊆ N ∪ ((T.filter fun g => w.1.col l = w.1.col g ∧ ∀ k, Inner w.1.n (plc r α c 0 k).1 → w.1.col k = w.1.col g →
        |(plc r α c 0 g).1 - b| ≤ |(plc r α c 0 k).1 - b|) ∪
      T.filter fun g => w.1.col l' = w.1.col g ∧ ∀ k, Inner w.1.n (plc r α c 0 k).1 → w.1.col k = w.1.col g →
        |(plc r α c 0 g).1 - b'| ≤ |(plc r α c 0 k).1 - b'|) := by
    intro g hg
    rw [Finset.mem_union, Finset.mem_union, hN, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter]
    by_cases h : Key r α c b b' l l' g
    · rcases id h with h | h
      · exact .inr (.inl ⟨hg, h⟩)
      · exact .inr (.inr ⟨hg, h⟩)
    · exact .inl ⟨hg, h⟩
  have h5 := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  obtain ⟨f, hf, f', hf', hff⟩ := Finset.one_lt_card.1 (show 1 < N.card by omega)
  rw [hN, Finset.mem_filter] at hf hf'
  have h6 := Finset.pred_card_le_card_erase (s := T) (a := f)
  have h7 := Finset.pred_card_le_card_erase (s := T.erase f) (a := f')
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 (show 1 < ((T.erase f).erase f').card by omega)
  rw [Finset.mem_erase, Finset.mem_erase] at hp hq
  exact ⟨f, f', p, q, ⟨(mT _).1 hf.1, (mT _).1 hf'.1, (mT _).1 hp.2.2, (mT _).1 hq.2.2⟩, hff, ⟨hp.2.1, hp.1⟩, ⟨hq.2.1, hq.1⟩,
    hpq, hf.2, hf'.2⟩

/-- **At least ten robots: the followers of the half of a leader that stands on its base column do not all sink.**  Nothing is
assumed about the views of the leaders. -/
theorem sink (hn : 10 ≤ w.1.n) {s t : ℕ} (hst : s ≤ t) (hon : ∀ u, s ≤ u → u ≤ t → (plc r α c u l).1 = b) {v : ℝ}
    (hv : ∀ g, Half r α c b g → v ≤ (plc r α c s g).2 ∧ v ≤ (tgt r α c s g).2) :
    ∃ g, Half r α c b g ∧ v - (palette w.1.col).card - 1 / 2 ≤ (plc r α c t g).2 ∧
      v - (palette w.1.col).card - 1 / 2 ≤ (tgt r α c t g).2 := by
  by_contra hno
  obtain ⟨f, f', p, q, ⟨hf, hf', hp, hq⟩, hff, ⟨p1, p2⟩, ⟨q1, q2⟩, hpq, kf, kf'⟩ := four D hn
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have bad : ∀ {g}, Half r α c b g → ∃ u Ξ a, s ≤ u ∧ u < t ∧ Moves r α c u g ∧ (∀ v, u < v → v < t → ¬ Moves r α c v g) ∧
      ReadAt r α c b b' l l' u g Ξ a ∧ Ξ < v + 1 / 4 := by
    intro g hg
    rcases last_move (r := r) (α := α) (c := c) g hst with h | ⟨u, h1, h2, h3, h4⟩
    · obtain ⟨k1, k2⟩ := still D hst h
      have k3 := le_inf (hv g hg).1 (hv g hg).2
      have k4 := k3.trans k1.1
      have k5 := k3.trans k2.1
      exact absurd ⟨g, hg, by linarith, by linarith⟩ hno
    · obtain ⟨Ξ, a, R⟩ := read_at D (hon u h1 h2.le) hg h3
      refine ⟨u, Ξ, a, h1, h2, h3, h4, R, ?_⟩
      by_contra h
      obtain ⟨k1, k2⟩ := after D h3 h2 h4
      have k1 := abs_le.1 (R.way hg.1 k1)
      have k2 := abs_le.1 (R.way hg.1 k2)
      have k3 : (rk (palette w.1.col) a : ℝ) ≤ (palette w.1.col).card := by exact_mod_cast rk_le _ a
      exact hno ⟨g, hg, by linarith [k1.1], by linarith [k2.1]⟩
  obtain ⟨u, Ξ, a, a1, a2, a3, a4, a5, a6⟩ := bad hf
  obtain ⟨u', Ξ', a', b1, b2, b3, b4, b5, b6⟩ := bad hf'
  rcases Nat.lt_trichotomy u u' with h | rfl | h
  · exact core D hon hf' hf hp hq hff.symm p2 p1 q2 q1 hpq kf' kf hv a1 h b2 a3 a4 b3 a5 b5 a6 b6
  · exact hff (looks_same a3.1 b3.1)
  · exact core D hon hf hf' hp hq hff p1 p2 q1 q2 hpq kf kf' hv b1 h a2 b3 b4 a3 b5 a5 b6 a6

end runs

/-! ## `NoSink`, team by team -/

/-- `SevenMixed.NoSink` for the world `w`, word by word. -/
def NoSinkFor (w : SepWorld) : Prop := ∀ δ : ℝ, 0 < δ → (∃ i j, w.1.col i ≠ w.1.col j) →
  ∀ r : SepERun (axesAt δ) program w.1 w.junk, EAdmitted (axesAt δ) w.1 r →
  ∀ α c, IsFrame w.1.n α c (Finset.univ.image w.1.start) → ∀ (b : ℝ) (l : Fin w.1.n), b ≠ 0 →
  ∀ s t, s ≤ t → Leads (plc r α c s) b l → (∀ u ≤ t, ¬ Over r α c u) → (∀ u, s ≤ u → u ≤ t → (plc r α c u l).1 = b) →
    (∀ u, s ≤ u → u < t → ∀ j, LeadLooks r α c u j → (j = l → ¬ Sees r α c u j) ∧ (j ≠ l → Sees r α c u j)) →
    ∀ v : ℝ, (∀ g, Inner w.1.n (plc r α c s g).1 → Own b (plc r α c s g).1 → v ≤ (plc r α c s g).2 ∧ v ≤ (tgt r α c s g).2) →
      ∃ g, Inner w.1.n (plc r α c t g).1 ∧ Own b (plc r α c t g).1 ∧
        v - (palette w.1.col).card - 1 / 2 ≤ (plc r α c t g).2 ∧ v - (palette w.1.col).card - 1 / 2 ≤ (tgt r α c t g).2

theorem noSink_iff : SevenMixed.NoSink ↔ ∀ w : SepWorld, 5 ≤ w.1.n → NoSinkFor w :=
  ⟨fun h w hn δ hδ => h δ hδ w hn, fun h δ hδ w hn => h w hn δ hδ⟩

/-- **`NoSink` for at least ten robots**, no open statement. -/
theorem noSink_ten {w : SepWorld} (hn : 10 ≤ w.1.n) : NoSinkFor w := by
  intro δ hδ h2 r hr α c hF b l hb s t hst hl _ hon _ v hv
  have h5 : 5 ≤ w.1.n := by omega
  have heven : ¬ Odd w.1.n := fun h => hb ((base_odd h).1 hl.1)
  have hh : half w.1.n = ((w.1.n : ℝ) - 1) / 2 := rfl
  have hr5 : (10 : ℝ) ≤ w.1.n := by exact_mod_cast hn
  obtain ⟨e, h0⟩ := SevenReturns.stay_start hδ hr h5 h2 hF
  have hstay := fun t => SevenReturns.stay_run hr h5 h2 h0 t (Nat.zero_le _)
  have hlead := fun t => SevenReturns.lead_same h5 (hstay s) (hstay t) hl
  obtain ⟨b', hb', hne⟩ : ∃ b', Base w.1.n b' ∧ b ≠ b' := by
    rcases (base_even heven).1 hl.1 with h | h
    · exact ⟨-half w.1.n, (base_even heven).2 (.inr rfl), by rw [h, hh]; intro h'; linarith⟩
    · exact ⟨half w.1.n, (base_even heven).2 (.inl rfl), by rw [h, hh]; intro h'; linarith⟩
  obtain ⟨j, hj, hj', -⟩ := fcol_of_wide h5 hb' (wide_of_near (u := b') (by unfold Near; rw [sub_self, abs_zero]; norm_num))
  have hl' : Leads (plc r α c 0) b' (e.symm ⟨j, hj⟩) := by
    have h := ((hstay 0).2 (e.symm ⟨j, hj⟩)).1
    rw [Equiv.apply_symm_apply] at h
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · refine ⟨hb', ?_⟩
      rw [hj']; exact h
    · exact absurd (hj' ▸ hb') h
  have hlead' := fun t => SevenReturns.lead_same h5 (hstay 0) (hstay t) hl'
  have hb0' : b' ≠ 0 := fun h => by
    rcases (base_even heven).1 hb' with h' | h' <;> rw [h', hh] at h <;> linarith
  have D : Duo r α c e b b' l (e.symm ⟨j, hj⟩) := ⟨hδ, hr, h5, h2, heven, hstay, hlead, hlead', hne, hb, hb0'⟩
  obtain ⟨g, hg, h3, h4⟩ := sink D hn hst hon (v := v) fun g hg =>
    hv g (D.inner s hg.1) (by rw [D.column s hg.1]; exact hg.2)
  exact ⟨g, D.inner t hg.1, by rw [D.column t hg.1]; exact hg.2, h3, h4⟩

/-- **What is left of `NoSink`: teams of six and of eight robots.** -/
theorem noSink_of (h : ∀ w : SepWorld, w.1.n = 6 ∨ w.1.n = 8 → NoSinkFor w) : SevenMixed.NoSink := by
  refine noSink_iff.2 fun w hn => ?_
  by_cases h10 : 10 ≤ w.1.n
  · exact noSink_ten h10
  by_cases ho : Odd w.1.n
  · intro _ _ _ _ _ _ _ _ b _ hb _ _ _ hl
    exact absurd ((base_odd ho).1 hl.1) hb
  · refine h w ?_
    have h1 : w.1.n % 2 = 0 := Nat.even_iff.1 (Nat.not_odd_iff_even.1 ho)
    omega

end SevenNoSink

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

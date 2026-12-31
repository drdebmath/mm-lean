module

public import MobilityMatters.Survey.Separation.Async.SevenLastManyStates

/-!
# Even teams, case C1: no pending follower has the colour of a leader, every even `n ≥ 8`, two colours

Hub task 7796, after 7783 (`SevenLastManyStates.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous
scheduler (ASYNCH); not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result: item (1) of the task is proved in full; item (2), three or more colours, is not
touched.**

## Results

`t` is the first last step after a time `s₀` at which all robots rest; `g` is the follower that is called at `t`, and it reads the colour `a` and the level `X`; a follower with an old target is called pending.

1. **The exception of 7783 does not occur** (`no_leader_rest`): in case C1 together with `RemainsMany` (not C1 alone) no pending follower has the colour of a leader.  The hypothesis `pend` of `SevenLastManyStates.last_of_rest` is a conclusion.
2. **Case C1 ends the start in time** (`over_or_left_leader`, and `start_left_leader` from the start of a run), every even `n ≥ 8`, two colours, with no exception and no hypothesis on the run after `t`; the number of epochs is
   `SevenLastManyStates.statesEpochs`.  Left are only (A), (B) and C2 with the true colour (`LeaderLeft`).

## The proof

* **What the calls since `s₀` say at `t`** (`levels`).  Each follower that sank or is pending was called at some level `Y`.  From this call: the nearer ones are on their rows under `Y` or lower; the target is at least `Y - 5/2`;
  the leaders are not above `Y`, but for two followers of rank `1`; at most one follower of a half beside the nearest was sent under its row.  New is `top_of`: the target of the nearest follower is at least `Y - 5/2`
  for each level `Y` of another one of its half, because after such a call the leader never goes in as far as a signal point of the nearest one (`shut`).
* **What the open gate of `g` says** (`gate_reads`).  At least five followers beside `g`, and at most two of them off their rows for each reading, so that one is on its row for two readings (`both_on`): the level and the colour in
  the gate are those that `g` reads.
* **The snapshot** (`Snap`) collects these facts, what `g` sees and why it moves, C1, and the part of `RemainsMany` about a follower between two others of its colour.  `Snap.no_pending`: they contradict each other if a pending
  follower has the colour of a leader.  This is a case analysis over the colours of the leaders, the colour `a` and the half of `g`, for any number of followers.

If the leaders have different colours, the snapshot is impossible without any pending follower (`Snap.d11`, `d12`, `d21`, `d22`).  There the part about a follower between two others is needed: by hand, and not checked in Lean, the run
of `SevenLastManyRoot.root_reached` with the colours `0 0 0 1 0 0 0 1` has C1 and four pending followers of the colour of a leader; `RemainsMany` excludes it, that is, it is over in time.

**Proof and computation.**  All theorems are proofs in Lean.  A solver (z3) was used before to find which facts are enough, for 8, 10 and 12 robots and then with quantifiers; nothing here depends on it.

## Status

*Duo* is `D : Duo`: an admitted run of an even team with the leaders `l`, `l'` on the bases `b`, `b'`.  *Open* is `O : Opn`: Duo, `IsFrame`, and the start is not over up to `T`; so what has it is a step of a proof by
contradiction.  *Sizes* is `hH : Low` with `hN` (and `hJ`): `H` bounds the heights, `N` and `J` are large enough.  *Halves* is `S`, `S' : Side`: the two halves of the run in numbers from `s₀` to `t`.  *Half* is `F : Flow`: one half.
*Rest* is `s₀ ≤ t`, `still` (all robots rest at `s₀`).  *Home* is `home` (the leaders are on their base columns at `t`).  *Snapshot* is `S : Snap`.

| Theorem | Hypotheses | Status |
|---|---|---|
| **`start_left_leader`** | Duo, `8 ≤ n`, `hF : IsFrame`, Sizes, `card` (two colours), `W` (no leader outside at time `0`), `hE` (`statesEpochs` epochs) | PROVED here, over time; the second alternative is OPEN |
| **`over_or_left_leader`** | Duo, `8 ≤ n`, `hF : IsFrame`, Sizes, `card`, `K : RestRooted` at `s`, `hE` (`statesEpochs` epochs) | PROVED here, over time; the second alternative is OPEN |
| **`no_leader_rest`** | Open, `8 ≤ n`, Sizes (`hH`, `hN`), `card`, Rest, `JK` (`Indoors` and `LooseOrder` from `s₀` to `t`), `first` (no last step from `s₀` to before `t`), Home with the targets, `call` (`g` is called at `t`), `V : Views` (`g` reads `a` and `X`), `c1 : C1`, `Q : RemainsMany`, `hE` (`N + 3` epochs from `t`) | PROVED here |
| `no_leader_hue` | Open, `8 ≤ n`, `card`, `t ≤ T`, Rest, Halves, `JK` (`Indoors`), Home, `sink` (no target above its place), `call`, `V`, `c1`, `mid` (the used part of `RemainsMany`), `hi`, `old`, `hp`, `hc` (`i` is a pending follower with the colour of the leader `p`); the conclusion is `False` | PROVED here |
| `present_of` | Duo, `hi`, `hp`, `hc` (the follower `i` has the colour of the leader `p`) | PROVED here |
| `gate_reads` | `tm : Team`, `n` even, `8 ≤ n`, `card`, Home, `hg` (`g` is a follower), `hc`, `hcf` (the colours shown in the gate are in the palette, and true for the followers beside `g`), `hG` (the open gate), `V : Views` | PROVED here, one view |
| `reads_one` | `tm`, `n` even, `8 ≤ n`, `V'`, `V` (two readings of `g`) | PROVED here, one view |
| `both_on` | `tm`, `n` even, `8 ≤ n`, `hR`, `hR'` (who is off has a base), `inj`, `inj'` (one for each base) | PROVED here, one view |
| `closest_one` | `tm`, `n` even, `hβ` (a base), `hi`, `hj` (followers), `h`, `h'` (equal distances) | PROVED here, one view |
| `levels` | Open, `8 ≤ n`, `card`, `t ≤ T`, Rest, Halves, `JK` (`Indoors`) | PROVED here, over time |
| `sent_of_low` | Duo, the half `S'`, `still`, `hin` (the half consists of followers), `hq`, `s₀ ≤ x ≤ v ≤ t`, and `q` is lower at `v` than at `x` | PROVED here, over time |
| `top_of` | Half, `hM` (two ranks), `three` (three followers in the half), `hf`, `fν` (`f` is not the nearest), `s₀ ≤ x < t`, `hc` (a call of `f` at `x`), `hν`, `hρ`, `oth` (the heights at `x`) | PROVED here, numbers over time |
| `shut` | Half, `hf`, `fν`, `s₀ ≤ x ≤ w ≤ t`, `hc` (a call of `f` at `x`) | PROVED here, numbers over time |
| **`Snap.no_pending`** | Snapshot, `pw`, `hw` (a pending follower with the colour of a leader); the conclusion is `False` | PROVED here, numbers at one time |
| `Snap.d11`, `d12`, `d21`, `d22` | Snapshot, `h1`, `h2` (the colour of the leader `false` has rank `1`, that of `true` rank `2`), `ha` (the rank of `a`), `hg` (the half of `g`); the conclusion is `False` | PROVED here, numbers at one time |
| `Snap.s11` (with `s11_two`, `s11_pair`, `s11_across`, `s11_here`, `s11_level`) | Snapshot, both leaders and `a` of rank `1`, `hg`; for `s11_two` two followers near their rows, with rest (`z k = y k`) assumed only for `k` and only the bound `\|z k' + ρ k'\| ≤ 1/4` for `k'`; for `s11_pair` two resting followers near their rows; for `s11_level` a called one | PROVED here, numbers at one time |
| `Snap.s22_first`, `s22_beside` (with `s22_low`) | Snapshot, both leaders and `a` of rank `2`, `sw`, `rw'`, `pw` (`w` is pending, in the half `false`, of rank `2`), `wν` (it is the nearest one, or not) | PROVED here, numbers at one time |
| `Snap.flat` | Snapshot, `hg`, `r`, `al`, `hy` (all followers but `g` have the colour `a`, all are on their rows for `g`); the conclusion is `False` | PROVED here, numbers at one time |
| `Snap.symm`, `bd`, `off_of`, `sc0`, `sc1`, `why0`, `why1`, `fst`, `nr`, `beside`, `place` | Snapshot, and the follower, half or bound that the statement names | PROVED here, numbers at one time |

`Snap`, `Sent`, `Twin`, `Level`, `hue`, `lift`, `LeaderLeft` are definitions.  On the run of `SevenLastManyStates.rest_reached` these hypotheses of `no_leader_rest` occur together: Duo, a rest at `s₀ = 0`, `first`, Home, `call`, `V` and
C1, not over up to `t`; there the pending followers have not the colour of a leader.  That `RemainsMany`, `JK` and `hE` with a start that is not over up to `T` hold with them is not checked in Lean.  The hypotheses of `no_leader_hue`, of `Snap.no_pending` and of its cases contradict each other, and this is what they say.

## Not covered here

* **Three or more colours**, item (2) of the task: OPEN; `levels`, `gate_reads`, `reads_one` as it is used, and the snapshot use that there are two ranks.
* **C2** with the true colour, and the cases A (no follower is called at `t` with all leaders on their base columns) and B (a leader with its target off its base column): left in `LeaderLeft`, nothing new is proved about them here.
* The run with the colours `0 0 0 1 0 0 0 1` above is by hand only.
* Runs that start with a leader outside, or from a state that is not `RestRooted`; a start with pending moves of the leaders.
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

namespace SevenLastManyLeader

/-! ## 1. The snapshot is impossible -/

/-- **What holds at a last step in case C1**, in numbers, for followers `F` in the two halves `false` and `true`.  `D h j` is the distance of `j` to the base of `h`, `s j` the half of `j`, `ρ j` how far the row of its colour
is under the level, `σ j` the same for the colour in which `g` sees it, `a` for the colour that `g` reads; `y`, `z` are place and target over the level; `K j` says that `j` was called, `Y j` is the level of this call; `ν h` is
the nearest follower of the half, `q h` the one that may have been sent under its row; `V h`, `lam h` are the height of the leader and the row of its colour.
`view`: who is off its row for `g` calls a leader of its colour as the closest one.  `why`: the reason for the target of `g`.  `c1` is C1, `mid` the part of `RemainsMany` about a follower between two others.  `near` to `top` are the
facts of a call.  `one` and `place₀` come from the gate of `g`. -/
structure Snap {F : Type*} (D : Bool → F → ℝ) (s : F → Bool) (ρ σ y z Y : F → ℝ) (K : F → Prop) (g : F) (ν q : Bool → F) (V lam : Bool → ℝ) (a : ℝ) : Prop where
  rho : ∀ j, ρ j = 3 / 2 ∨ ρ j = 5 / 2
  lams : ∀ h, lam h = 3 / 2 ∨ lam h = 5 / 2
  as : a = 3 / 2 ∨ a = 5 / 2
  inj : ∀ h i j, i ≠ j → D h i < D h j ∨ D h j < D h i
  rev : ∀ h i j, D h i < D h j → D (!h) j < D (!h) i
  half : ∀ h i j, s i = h → s j ≠ h → D h i < D h j
  own : ∀ h, s (ν h) = h
  first : ∀ h i, s i = h → i ≠ ν h → D h (ν h) < D h i
  size : ∀ h, ∃ i j, s i = h ∧ s j = h ∧ i ≠ j ∧ i ≠ ν h ∧ j ≠ ν h
  le : ∀ j, z j ≤ y j
  zg : z g = y g
  sg : σ g = a
  so : ∀ j, j ≠ g → σ j = ρ j
  view : ∀ j, |y j + σ j| ≤ 1 / 4 ∧ (y j + σ j = 0 ∨ ∃ h, lam h = σ j ∧ (s j = h → y j + σ j < 0) ∧ (s j ≠ h → 0 < y j + σ j) ∧ ∀ i, D h i < D h j → σ i ≠ σ j)
  why : (y g + a ≠ -(1 / 4) ∧ ∃ h, lam h = a ∧ s g = h ∧ V h ≠ -a ∧ (∀ i, D h i < D h g → ρ i ≠ a) ∧ ∀ h', lam h' < a → V h' = -lam h') ∨
    (y g + a ≠ 1 / 4 ∧ ∃ h, lam h = a ∧ s g ≠ h ∧ ∀ i, D h i < D h g → ρ i ≠ a) ∨
    (y g + a ≠ 0 ∧ ((∃ h, lam h < a ∧ V h ≠ -lam h) ∨ ∀ h, lam h = a → (∀ i, D h i < D h g → ρ i ≠ a) → V h = -a))
  c1 : ∀ i j, |z j + ρ j| ≤ 1 / 4 → z j = y j → |z i + ρ i| ≤ 1 / 4 → i ≠ j → ∃ h, lam h = ρ j ∧ ∀ i, D h i < D h j → |z i + ρ i| ≤ 1 / 4 → ρ i ≠ ρ j
  mid : ∀ j i, z j = y j → y j + ρ j = 0 → (∀ h, ∃ i, ρ i = ρ j ∧ D h i < D h j) → ρ i ≠ ρ j → |y i + ρ i| ≤ 1 / 4 → 1 / 4 < |z i + ρ i|
  call : ∀ j, ¬ K j → z j = y j
  near : ∀ i j, K j → s i = s j → D (s j) i < D (s j) j → y i ≤ Y j - ρ i
  tgt : ∀ j, K j → Y j - 5 / 2 ≤ z j
  lead : ∀ j, K j → ∀ h, V h ≤ Y j ∨ (ρ (ν h) = 3 / 2 ∧ y (ν h) ≤ Y j - 3 / 2 ∧ ∃ i, s i = h ∧ i ≠ ν h ∧ ρ i = 3 / 2 ∧ y i ≤ Y j - 3 / 2)
  oth : ∀ i j, K j → s i = s j → i ≠ j → K i ∨ y i = Y j ∨ y i = Y j - ρ i
  wrong : ∀ j, K j → j ≠ ν (s j) → j ≠ q (s j) → Y j - ρ j ≤ z j
  low : ∀ j, K j → j ≠ ν (s j) → y (ν (s j)) + ρ (ν (s j)) - 1 / 3 ≤ V (s j)
  top : ∀ j, K j → j ≠ ν (s j) → Y j ≤ z (ν (s j)) + 5 / 2
  one : ∀ i j, y i + σ i ≠ 0 → y j + σ j ≠ 0 → σ i = σ j
  place₀ : ∀ h, V h = 0 ∨ V h ≤ -(3 / 2) ∨ (∃ j, (s j = h → y j + σ j = -(1 / 4)) ∧ (s j ≠ h → y j + σ j = 1 / 4) ∧ ∀ i, D h i < D h j → σ i ≠ σ j) ∨
    (ρ g ≠ a ∧ (∀ j, j ≠ g → ρ j = a) ∧ ∀ j, y j + a = 0)

namespace Snap
variable {F : Type*} {D : Bool → F → ℝ} {s : F → Bool} {ρ σ y z Y : F → ℝ} {K : F → Prop} {g : F} {ν q : Bool → F} {V lam : Bool → ℝ} {a : ℝ}

theorem symm (S : Snap D s ρ σ y z Y K g ν q V lam a) : Snap (fun h => D !h) (fun j => !s j) ρ σ y z Y K g (fun h => ν !h) (fun h => q !h) (fun h => V !h) (fun h => lam !h) a := by
  have ex : ∀ {P : Bool → Prop}, (∃ h, P h) → ∃ h, P !h := fun ⟨h, p⟩ => ⟨!h, by simpa using p⟩
  have e1 : ∀ {u v : Bool}, (!u) = v ↔ u = !v := by decide
  constructor
  case size => intro h; simpa [e1] using S.size (!h)
  case view => intro j; exact ⟨(S.view j).1, (S.view j).2.imp_right fun h => by simpa [e1] using ex h⟩
  case why =>
    refine S.why.imp (fun ⟨h, h1⟩ => ⟨h, ?_⟩) (Or.imp (fun ⟨h, h1⟩ => ⟨h, ?_⟩) fun ⟨h, h1⟩ => ⟨h, h1.imp ex fun h2 h => h2 _⟩)
    · obtain ⟨h', h2, h3, h4, h5, h6⟩ := h1
      exact ⟨!h', by simpa using h2, by simpa using h3, by simpa using h4, by simpa using h5, fun h'' => h6 _⟩
    · obtain ⟨h', h2, h3, h5⟩ := h1
      exact ⟨!h', by simpa using h2, by simpa using h3, by simpa using h5⟩
  case c1 => intro i j h1 h2 h3 h4; exact ex (S.c1 i j h1 h2 h3 h4)
  case mid => intro j i h1 h2 h3; exact S.mid j i h1 h2 fun h => by simpa using h3 (!h)
  case lead => intro j hj h; simpa [e1] using S.lead j hj (!h)
  case own => intro h; simp [S.own]
  case place₀ => intro h; simpa [e1] using S.place₀ (!h)
  all_goals first
    | exact S.rho | exact S.as | exact S.le | exact S.zg | exact S.call | exact S.tgt | exact S.one | exact S.sg | exact S.so
    | exact fun h => S.lams _
    | exact fun h => S.inj _
    | exact fun h => S.rev _
    | (intro h i j; have := S.half (!h) i j; simpa [e1] using this)
    | (intro h i; have := S.first (!h) i; simpa [e1] using this)
    | (intro i j; have := S.near i j; simpa using this)
    | (intro i j; have := S.oth i j; simpa using this)
    | (intro i; have := S.wrong i; simpa using this)
    | (intro i; have := S.low i; simpa using this)
    | (intro i; have := S.top i; simpa using this)

/-- The heights over the rows that `g` sees are at most `1/4`. -/
theorem bd (S : Snap D s ρ σ y z Y K g ν q V lam a) (j : F) : -(1 / 4) ≤ y j + σ j ∧ y j + σ j ≤ 1 / 4 := abs_le.1 (S.view j).1

/-- Two bounds give one for the absolute value. -/
theorem off_of (_ : Snap D s ρ σ y z Y K g ν q V lam a) {j : F} (h : -(1 / 4) ≤ z j + ρ j) (h' : z j + ρ j ≤ 1 / 4) : |z j + ρ j| ≤ 1 / 4 := abs_le.2 ⟨h, h'⟩

/-- what a follower of the half `false` is seen off its row for -/
theorem sc0 (S : Snap D s ρ σ y z Y K g ν q V lam a) (j : F) (hj : s j = false) : y j + σ j = 0 ∨ (lam false = σ j ∧ y j + σ j < 0 ∧ ∀ i, D false i < D false j → σ i ≠ σ j) ∨ (lam true = σ j ∧ 0 < y j + σ j ∧ ∀ i, D true i < D true j → σ i ≠ σ j) := by
  refine (S.view j).2.imp_right ?_
  rintro ⟨h, e, p, n, c⟩
  cases h
  · exact .inl ⟨e, p hj, c⟩
  · exact .inr ⟨e, n (by simp [hj]), c⟩

/-- The same for the half `true`. -/
theorem sc1 (S : Snap D s ρ σ y z Y K g ν q V lam a) (j : F) (hj : s j = true) : y j + σ j = 0 ∨ (lam true = σ j ∧ y j + σ j < 0 ∧ ∀ i, D true i < D true j → σ i ≠ σ j) ∨ (lam false = σ j ∧ 0 < y j + σ j ∧ ∀ i, D false i < D false j → σ i ≠ σ j) := by
  simpa using S.symm.sc0 j (by simp [hj])

/-- The reason of `g` without quantifiers over the halves, if `g` is in the half `false`. -/
theorem why0 (S : Snap D s ρ σ y z Y K g ν q V lam a) (hg : s g = false) : (y g + a ≠ -(1 / 4) ∧ lam false = a ∧ V false ≠ -a ∧ (∀ i, D false i < D false g → ρ i ≠ a) ∧ (lam true < a → V true = -lam true)) ∨
    (y g + a ≠ 1 / 4 ∧ lam true = a ∧ ∀ i, D true i < D true g → ρ i ≠ a) ∨
    (y g + a ≠ 0 ∧ ((lam false < a ∧ V false ≠ -lam false) ∨ (lam true < a ∧ V true ≠ -lam true) ∨ ((lam false = a → (∀ i, D false i < D false g → ρ i ≠ a) → V false = -a) ∧ (lam true = a → (∀ i, D true i < D true g → ρ i ≠ a) → V true = -a)))) := by
  have := S.why
  simp only [Bool.exists_bool, Bool.forall_bool, hg] at this
  rcases this with ⟨h, h1 | h1⟩ | ⟨h, h1 | h1⟩ | ⟨h, (h1 | h1) | h1⟩
  · exact .inl ⟨h, h1.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.2⟩
  · exact absurd h1.2.1 (by decide)
  · exact absurd rfl h1.2.1
  · exact .inr (.inl ⟨h, h1.1, h1.2.2⟩)
  · exact .inr (.inr ⟨h, .inl h1⟩)
  · exact .inr (.inr ⟨h, .inr (.inl h1)⟩)
  · exact .inr (.inr ⟨h, .inr (.inr h1)⟩)

/-- The same for the half `true`. -/
theorem why1 (S : Snap D s ρ σ y z Y K g ν q V lam a) (hg : s g = true) : (y g + a ≠ -(1 / 4) ∧ lam true = a ∧ V true ≠ -a ∧ (∀ i, D true i < D true g → ρ i ≠ a) ∧ (lam false < a → V false = -lam false)) ∨
    (y g + a ≠ 1 / 4 ∧ lam false = a ∧ ∀ i, D false i < D false g → ρ i ≠ a) ∨
    (y g + a ≠ 0 ∧ ((lam true < a ∧ V true ≠ -lam true) ∨ (lam false < a ∧ V false ≠ -lam false) ∨ ((lam true = a → (∀ i, D true i < D true g → ρ i ≠ a) → V true = -a) ∧ (lam false = a → (∀ i, D false i < D false g → ρ i ≠ a) → V false = -a)))) := by
  simpa using S.symm.why0 (by simp [hg])

/-- C1 without a quantifier over the halves. -/
theorem fst (S : Snap D s ρ σ y z Y K g ν q V lam a) {i j : F} (h1 : |z j + ρ j| ≤ 1 / 4) (h2 : z j = y j) (h3 : |z i + ρ i| ≤ 1 / 4) (h : i ≠ j) :
    (lam false = ρ j ∧ ∀ i, D false i < D false j → |z i + ρ i| ≤ 1 / 4 → ρ i ≠ ρ j) ∨ (lam true = ρ j ∧ ∀ i, D true i < D true j → |z i + ρ i| ≤ 1 / 4 → ρ i ≠ ρ j) := by
  simpa only [Bool.exists_bool] using S.c1 i j h1 h2 h3 h

/-- the level of a called follower is not below the level of the nearest one -/
theorem nr (S : Snap D s ρ σ y z Y K g ν q V lam a) {j : F} (h : Bool) (hj : s j = h) (jν : j ≠ ν h) (k : K j) : y (ν h) + ρ (ν h) ≤ Y j := by
  subst hj
  have := S.near (ν (s j)) j k (S.own _) (S.first _ j rfl jν)
  linarith

/-- all that a called follower beside the nearest one says -/
theorem beside (S : Snap D s ρ σ y z Y K g ν q V lam a) {j : F} (h : Bool) (hj : s j = h) (jν : j ≠ ν h) (k : K j) :
    y (ν h) + ρ (ν h) ≤ Y j ∧ (j ≠ q h → Y j - ρ j ≤ z j) ∧ y (ν h) + ρ (ν h) - 1 / 3 ≤ V h ∧ Y j ≤ z (ν h) + 5 / 2 := by
  subst hj
  exact ⟨S.nr _ rfl jν k, S.wrong j k jν, S.low j k jν, S.top j k jν⟩

/-- all followers but `g` have the colour that `g` reads, and everybody is on its row: impossible -/
theorem flat (S : Snap D s ρ σ y z Y K g ν q V lam a) (hg : s g = false) (r : ρ g ≠ a) (al : ∀ j, j ≠ g → ρ j = a) (hy : ∀ j, y j + a = 0) : False := by
  have νt := S.own true
  have νf := S.own false
  have tg : ∀ i, s i = true → i ≠ g := by grind
  have a0 := S.as
  have nn : ∀ i, i ≠ g → z i = y i → |z i + ρ i| ≤ 1 / 4 := fun i ig h => by have := al i ig; have := hy i; exact S.off_of (by linarith) (by linarith)
  have three : ∀ i j k, i ≠ g → j ≠ g → k ≠ g → i ≠ j → s i = s j → s k ≠ s i → z i = y i → z j = y j → z k = y k → False := by
    intro i j k ig jg kg ij sij ski hi hj hk
    have ni := nn i ig hi; have nj := nn j jg hj; have nk := nn k kg hk
    have ri := al i ig; have rj := al j jg; have rk := al k kg
    have := S.fst ni hi nj ij.symm; have := S.fst nj hj ni ij; have := S.inj false i j ij; have := S.inj true i j ij
    have := S.half false; have := S.half true
    cases hs : s i <;> grind
  obtain ⟨u, u', su, su', uu, uν, uν'⟩ := S.size false
  obtain ⟨x, x', sx, sx', xx, xν, xν'⟩ := S.size true
  have Yt : ∀ i, s i = true → i ≠ ν true → i ≠ q true ∨ a = 5 / 2 → z i = y i := by
    intro i si iν hi
    by_cases k : K i
    · have B := S.beside true si iν k
      have := S.tgt i k; have := S.le i; have := al i (tg i si); have := al _ (tg _ νt); have := hy i; have := hy (ν true)
      rcases hi with h | h
      · have := B.2.1 h; exact le_antisymm (S.le i) (by linarith)
      · exact le_antisymm (S.le i) (by linarith)
    · exact S.call _ k
  rcases a0 with a0 | a0
  · have rg : ρ g = 5 / 2 := by have := S.rho g; grind
    have νg : ν false = g := by
      by_contra νg
      have c := S.first false g hg (Ne.symm νg)
      have := S.why0 hg; have := al _ νg; have := S.half true x g sx (by simp [hg]); have := al x (tg x sx); have := hy g
      grind
    have hh : ∀ i, s i = false → i ≠ ν false → i ≠ q false → ¬ K i := by
      intro i si iν iq k
      have B := S.beside false si iν k
      rw [νg] at B
      have := B.2.1 iq; have := S.le i; have := hy i; have := hy g; have := al i (by rw [← νg]; exact iν)
      linarith
    have nk : ∀ i j, s i = false → s j = false → i ≠ ν false → j ≠ ν false → i ≠ j → ¬ K i := by
      intro i j si sj iν jν ij k
      by_cases iq : i = q false
      · have kj := hh j sj jν (by rw [← iq]; exact ij.symm)
        have B := S.beside false si iν k
        rw [νg] at B
        have := hy j; have := hy g; have := al j (by rw [← νg]; exact jν)
        rcases (S.oth j i k (by rw [si, sj]) ij.symm).resolve_left kj with h | h <;> linarith
      · exact hh i si iν iq k
    obtain ⟨i, si, iν, iq⟩ : ∃ i, s i = true ∧ i ≠ ν true ∧ i ≠ q true := by grind
    exact three u u' i (by rw [← νg]; exact uν) (by rw [← νg]; exact uν') (tg i si) uu (by rw [su, su']) (by simp [su, si]) (S.call _ (nk u u' su su' uν uν' uu)) (S.call _ (nk u' u su' su uν' uν uu.symm))
      (Yt i si iν (.inl iq))
  · obtain ⟨r, sr, rg, hr⟩ : ∃ r, s r = false ∧ r ≠ g ∧ z r = y r := by
      have key : ∀ i j, s i = false → s j = false → j ≠ g → i ≠ g → D false i < D false j → z j = y j := by
        intro i j si sj jg ig h
        by_cases k : K j
        · have := S.near i j k (by rw [si, sj]) (by rw [sj]; exact h)
          have := S.tgt j k; have := hy i; have := hy j; have := al i ig
          exact le_antisymm (S.le j) (by linarith)
        · exact S.call _ k
      by_cases νg : ν false = g
      · have ug : u ≠ g := by rw [← νg]; exact uν
        have ug' : u' ≠ g := by rw [← νg]; exact uν'
        rcases S.inj false u u' uu with h | h
        · exact ⟨u', su', ug', key u u' su su' ug' ug h⟩
        · exact ⟨u, su, ug, key u' u su' su ug ug' h⟩
      · by_cases ug : u = g
        · have ug' : u' ≠ g := by rw [← ug]; exact uu.symm
          exact ⟨u', su', ug', key _ u' νf su' ug' νg (S.first false u' su' uν')⟩
        · exact ⟨u, su, ug, key _ u νf su ug νg (S.first false u su uν)⟩
    exact three x x' r (tg x sx) (tg x' sx') rg xx (by rw [sx, sx']) (by simp [sr, sx]) (Yt x sx xν (.inr a0)) (Yt x' sx' xν' (.inr a0)) hr

/-- The place of a leader: at the level, or low, or somebody gives it a full last signal. -/
theorem place (S : Snap D s ρ σ y z Y K g ν q V lam a) (h : Bool) : V h = 0 ∨ V h ≤ -(3 / 2) ∨ ∃ j, (s j = h → y j + σ j = -(1 / 4)) ∧ (s j ≠ h → y j + σ j = 1 / 4) ∧ ∀ i, D h i < D h j → σ i ≠ σ j := by
  rcases S.place₀ h with h | h | h | ⟨h1, h2, h3⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)
  · exfalso
    cases hg : s g
    · exact S.flat hg h1 h2 h3
    · exact S.symm.flat (by simp [hg]) h1 h2 h3

/-- Leaders of different colours, `a` of rank `1`, `g` in the half of the leader of rank `2`. -/
theorem d12 (S : Snap D s ρ σ y z Y K g ν q V lam a) (h1 : lam false = 3 / 2) (h2 : lam true = 5 / 2) (ha : a = 3 / 2) (hg : s g = true) : False := by
  obtain ⟨i, j, si, sj, ij, iν, jν⟩ := S.size false
  have sg := S.sg
  have so := S.so
  have g1 := S.sc1 g hg
  have cl : ∀ i, D false i < D false g → ρ i ≠ a := by
    have := S.why1 hg
    grind
  have wh : y g + a = 1 / 4 → V false = - a := by
    have := S.why1 hg
    grind
  have c : ∀ i, s i = false → ρ i = 5 / 2 := by
    have := S.rho; have := S.half false
    grind
  have hi : ∀ i, s i = false → σ i = 5 / 2 := by grind
  have e : ∀ i, s i = false → 0 ≤ y i + ρ i := fun i h => by have := S.sc0 i h; have := c i h; have := hi i h; grind
  have v : V false = 0 ∨ V false ≤ - (3 / 2) := by
    rcases S.place false with h | h | ⟨p, p1, p2, p3⟩
    · exact .inl h
    · exact .inr h
    · have pt : s p = true := by have := hi p; have := e p; grind
      have p2 := p2 (by simp [pt])
      have p4 : σ p = 3 / 2 := by have := S.sc1 p pt; grind
      have pg : p = g := by
        by_contra hp
        rcases S.inj false p g hp with h | h
        · exact cl p h (by rw [← so p hp, p4, ha])
        · exact p3 g h (by rw [sg, p4, ha])
      subst pg
      right; rw [wh (by rw [← sg]; exact p2), ha]
  have K0 : ∀ i, s i = false → i ≠ ν false → K i → 0 ≤ Y i := by
    intro i si iν k
    have l := S.lead i k false
    have := S.low i k; have := e (ν false) (S.own _); have := c (ν false) (S.own _)
    grind
  have non : ∀ i, s i = false → i ≠ ν false → i ≠ q false → |z i + ρ i| ≤ 1 / 4 := by
    intro i si iν iq
    have := S.le i; have := S.bd i; have := S.sc0 i si; have := S.call i; have w := S.wrong i; rw [si] at w; have := K0 i si iν; have := c i si; have := hi i si
    by_cases k : K i <;> exact S.off_of (by grind) (by grind)
  have no : ∀ p, s p = false → p ≠ ν false → p ≠ q false → ∀ i, s i = false → i ≠ ν false → ¬ K i := by
    intro p sp pν pq i si iν k
    have := S.top i k; have := K0 i si iν k; have cν := c _ (S.own false); have := S.le (ν false); have := S.sc0 (ν false) (S.own _); have := S.bd (ν false); have := hi _ (S.own false)
    have n : |z (ν false) + ρ (ν false)| ≤ 1 / 4 := S.off_of (by grind) (by grind)
    have np := non p sp pν pq
    have h1 := S.first false p sp pν
    have h2 : D true p < D true (ν false) := S.rev false _ _ h1
    have := c p sp; have := hi p sp
    have := fun h => S.fst n h np pν
    grind
  obtain ⟨p, sp, pν, pq⟩ : ∃ p, s p = false ∧ p ≠ ν false ∧ p ≠ q false := by grind
  have no := no p sp pν pq
  have := S.fst (i := i) (j := j); have := S.fst (i := j) (j := i); have := S.call i; have := S.call j
  have n : ∀ i, s i = false → i ≠ ν false → |z i + ρ i| ≤ 1 / 4 := fun i si iν => by
    have := S.call i (no i si iν); have := S.bd i; have := c i si; have := hi i si
    exact S.off_of (by grind) (by grind)
  have := n i si iν; have := n j sj jν; have := S.inj true i j ij; have := S.inj false i j ij
  grind

/-- Leaders of different colours, `a` of rank `2`, `g` in the half of the leader of rank `1`. -/
theorem d21 (S : Snap D s ρ σ y z Y K g ν q V lam a) (h1 : lam false = 3 / 2) (h2 : lam true = 5 / 2) (ha : a = 5 / 2) (hg : s g = false) : False := by
  have sg := S.sg
  have so := S.so
  have g1 := S.sc0 g hg
  have gb := S.bd g
  have zg := S.zg
  have w0 := S.why0 hg
  have cl : ∀ i, D true i < D true g → ρ i ≠ a := by grind
  have wh : y g + a = 1 / 4 → V false ≠ - (3 / 2) ∨ V true = - (5 / 2) := by grind
  have g0 : y g + a ≥ 0 := by grind
  clear w0
  have c : ∀ i, s i = true → ρ i = 3 / 2 := by
    have := S.rho; have := S.half true
    grind
  have hi : ∀ i, s i = true → σ i = 3 / 2 := by grind
  have e : ∀ i, s i = true → 0 ≤ y i + ρ i := fun i h => by have := S.sc1 i h; have := c i h; have := hi i h; grind
  have eb : ∀ i, i ≠ g → -(1 / 4) ≤ y i + ρ i ∧ y i + ρ i ≤ 1 / 4 := fun i h => by have := S.bd i; have := so i h; grind
  have rest : ∀ i, i ≠ g → ¬ K i → |z i + ρ i| ≤ 1 / 4 := fun i h k => by have := eb i h; have := S.call i k; exact S.off_of (by grind) (by grind)
  have tg : ∀ i, s i = true → i ≠ g := by grind
  have νt := S.own true
  have νf := S.own false
  obtain ⟨p', q', sp, sq, pq, pν, qν⟩ := S.size true
  -- somebody beside the nearest one of the half `true` was called
  have T1 : -(1 / 3) ≤ V true := by
    by_contra h
    have n : ∀ i, s i = true → i ≠ ν true → ¬ K i := fun i si iν k => by
      have := S.beside true si iν k; have := e _ νt; grind
    have n1 := n p' sp pν; have n2 := n q' sq qν
    have r1 := rest p' (tg _ sp) n1; have r2 := rest q' (tg _ sq) n2
    have := S.fst r1 (S.call _ n1) r2 pq.symm
    have := S.fst r2 (S.call _ n2) r1 pq
    have := c p' sp; have := c q' sq; have := S.inj false p' q' pq
    grind
  obtain ⟨p, sp, pν, pq⟩ : ∃ p, s p = true ∧ p ≠ ν true ∧ p ≠ q true := by grind
  have np : |z p + ρ p| ≤ 1 / 4 := by
    by_cases k : K p
    · have := S.beside true sp pν k; have := e _ νt; have := S.le p; have := eb p (tg p sp)
      exact S.off_of (by grind) (by grind)
    · exact rest p (tg p sp) k
  -- the followers of the second colour
  have e5 : ∀ i, i ≠ g → ρ i = 5 / 2 → y i + ρ i = 0 := by
    intro i ig ri
    have si : s i = false := by have := c i; grind
    have := S.sc0 i si; have := so i ig; have := S.inj true i g ig; have := cl i
    grind
  have hf : ∀ i, s i = false → D true g < D true i ∨ i = g ∨ ρ i = 3 / 2 := by
    intro i si; have := S.inj true i g; have := cl i; have := S.rho i; grind
  -- the painted follower was not called beside the nearest one
  have gK : ρ g = 3 / 2 → g ≠ ν false → g ≠ q false → -(1 / 4) ≤ y (ν false) + ρ (ν false) → ¬ K g := by
    intro r gν gq h k
    have := S.beside false hg gν k
    grind
  obtain ⟨u, u', su, su', uu, uν, uν'⟩ := S.size false
  have νe := S.first false
  have fr := S.rev false
  have el := S.sc0
  by_cases hI : ∀ i, s i = false → i ≠ g → ρ i = 5 / 2
  · obtain ⟨u₀, s0, u0ν, u0g⟩ : ∃ u₀, s u₀ = false ∧ u₀ ≠ ν false ∧ u₀ ≠ g := by grind
    have gν : g ≠ ν false := fun h => by
      have := hf u₀ s0; have := hI u₀ s0 u0g; have := νe u₀ s0 u0ν; have := fr _ _ this; grind
    have rν := hI _ νf gν.symm; have ν0 := e5 _ gν.symm rν
    have r0 := hI _ s0 u0g; have e0 := e5 _ u0g r0
    have A : u₀ ≠ q false → z u₀ = y u₀ := fun h => by
      by_cases k : K u₀
      · have := S.beside false s0 u0ν k; have := S.le u₀; grind
      · exact S.call _ k
    have two : ∀ i j, s i = false → s j = false → i ≠ g → j ≠ g → i ≠ j → z i = y i → z j = y j → False := by
      intro i j si sj ig jg ij hi hj
      have ei := e5 i ig (hI i si ig); have ej := e5 j jg (hI j sj jg)
      have ni : |z i + ρ i| ≤ 1 / 4 := S.off_of (by grind) (by grind)
      have nj : |z j + ρ j| ≤ 1 / 4 := S.off_of (by grind) (by grind)
      have := S.fst ni hi nj ij.symm; have := S.fst nj hj ni ij; have := S.inj true i j ij; have := hI i si ig; have := hI j sj jg
      grind
    rcases S.rho g with r | r
    · by_cases ex : ∃ x, s x = false ∧ x ≠ ν false ∧ K x
      · obtain ⟨x, sx, xν, k⟩ := ex
        have hν : z (ν false) = y (ν false) := by have := S.beside false sx xν k; have := S.le (ν false); grind
        have h0 := two u₀ (ν false) s0 νf u0g gν.symm u0ν
        have uq : u₀ = q false := by grind
        have k0 : K u₀ := by by_contra h; have := S.call _ h; grind
        have := gK r gν (by grind) (by grind)
        have := S.oth g u₀ k0 (by grind) u0g.symm
        have := S.beside false s0 u0ν k0
        grind
      · have k0 : ¬ K u₀ := fun h => ex ⟨_, s0, u0ν, h⟩
        have kg : ¬ K g := fun h => ex ⟨_, hg, gν, h⟩
        have kν : K (ν false) := by by_contra h; exact two u₀ _ s0 νf u0g gν.symm u0ν (S.call _ k0) (S.call _ h)
        have := S.oth g _ kν (by grind) gν
        have := S.oth u₀ _ kν (by grind) u0ν
        have := S.lead _ kν true
        have := e _ νt
        grind
    · have ng : |z g + ρ g| ≤ 1 / 4 := S.off_of (by grind) (by grind)
      have no : ∀ i, s i = false → i ≠ g → z i ≠ y i := by
        intro i si ig h
        have ri := hI i si ig; have ei := e5 i ig ri
        have ni : |z i + ρ i| ≤ 1 / 4 := S.off_of (by grind) (by grind)
        have := S.fst ni h ng ig.symm; have := hf i si
        grind
      have uq : u₀ = q false := by have := no _ s0 u0g; grind
      have k0 : K u₀ := by by_contra h; exact no _ s0 u0g (S.call _ h)
      have := S.beside false s0 u0ν k0; have := S.le (ν false); have := no _ νf gν.symm
      grind
  · push Not at hI
    obtain ⟨x, sx, xg, xr⟩ := hI
    have xr : ρ x = 3 / 2 := by have := S.rho x; grind
    have xp : D false x < D false p := S.half false x p sx (by simp [sp])
    have p0 : y p + ρ p = 0 := by
      have := S.sc1 p sp; have := so p (tg p sp); have := so x xg; have := c p sp; have := e p sp
      grind
    have zp : z p = y p := by
      by_cases k : K p
      · have := S.beside true sp pν k; have := e _ νt; have := S.le p; grind
      · exact S.call _ k
    have md : ∀ i, ρ i = 5 / 2 → |y i + ρ i| ≤ 1 / 4 → z i ≠ y i := by
      intro i ri h hz
      have := S.mid p i zp p0 (by
        intro h; cases h
        · exact ⟨x, by rw [xr, c p sp], xp⟩
        · exact ⟨ν true, by rw [c _ νt, c p sp], S.first true p sp pν⟩) (by rw [ri, c p sp]; norm_num) h
      rw [hz] at this; linarith
    have pend : ∀ i, s i = false → i ≠ g → z i ≠ y i := by
      intro i si ig h
      rcases S.rho i with r | r
      · have := eb i ig
        have ni : |z i + ρ i| ≤ 1 / 4 := S.off_of (by grind) (by grind)
        have := S.fst np zp ni (by grind)
        have := S.half false i p si (by simp [sp]); have := c p sp
        grind
      · have := eb i ig
        exact md i r (abs_le.2 ⟨by grind, by grind⟩) h
    have pk : ∀ i, s i = false → i ≠ g → K i := fun i si ig => by by_contra h; exact pend i si ig (S.call _ h)
    have rg : ρ g = 3 / 2 := by
      have := S.rho g
      by_contra h
      exact md g (by grind) (abs_le.2 ⟨by grind, by grind⟩) zg
    have en : ∀ i, s i = false → i ≠ g → y i + ρ i ≤ 0 := by
      intro i si ig
      have := e5 i ig; have := S.rho i; have := S.sc0 i si; have := so i ig
      grind
    have bad : ∀ i, s i = false → i ≠ ν false → i ≠ g → K i → Y i < 0 → V true < 0 ∧ y g + a = 1 / 4 := by
      intro i si iν ig k hY
      have := S.lead i k true; have := e _ νt; have := c _ νt
      have v0 : V true < 0 := by grind
      refine ⟨v0, ?_⟩
      rcases S.place true with h | h | ⟨r, r1, r2, r3⟩
      · grind
      · grind
      · cases sr : s r
        · have := en r sr; have := so r; grind
        · have := e r sr; have := hi r sr; have := c r sr; grind
    by_cases gν : ν false = g
    · obtain ⟨u₀, s0, u0ν, u0q⟩ : ∃ u₀, s u₀ = false ∧ u₀ ≠ ν false ∧ u₀ ≠ q false := by grind
      have k0 := pk u₀ s0 (by grind)
      have P0 := pend u₀ s0 (by grind); have := S.le u₀; have := en u₀ s0 (by grind)
      have B := S.beside false s0 u0ν k0
      have b := bad u₀ s0 u0ν (by grind) k0 (by grind)
      have one := fun i => S.one i g
      have on : ∀ i, i ≠ g → ρ i = 3 / 2 → y i + ρ i = 0 := fun i ig ri => by have := one i; have := so i ig; grind
      have L := S.lead u₀ k0 false
      have v0 : V false < 0 := by
        rcases L with h | ⟨-, -, i, -, i2, i3, i4⟩
        · grind
        · have := on i (by grind) i3; grind
      have := wh b.2
      rw [gν] at B
      rcases S.place false with h | h | ⟨r, r1, r2, r3⟩
      · grind
      · grind
      · cases sr : s r
        · have := en r sr; have := so r; have := on r; have := e5 r; have := S.rho r; grind
        · have := e r sr; have := hi r sr; have := c r sr; have := on r (tg r sr); grind
    · obtain ⟨u₀, s0, u0ν, u0g⟩ : ∃ u₀, s u₀ = false ∧ u₀ ≠ ν false ∧ u₀ ≠ g := by grind
      have k0 := pk u₀ s0 u0g
      have P0 := pend u₀ s0 u0g; have := S.le u₀; have := en u₀ s0 u0g; have := en _ νf gν
      have B := S.beside false s0 u0ν k0
      have G := S.oth g u₀ k0 (by grind) u0g.symm
      have := eb _ gν
      have G' := gK rg (Ne.symm gν)
      have kq : u₀ ≠ q false := by grind
      have b := bad u₀ s0 u0ν u0g k0 (by grind)
      have := S.one (ν false) g; have := so _ gν; have := e5 _ gν; have := S.rho (ν false)
      grind

/-- Leaders of different colours, `a` of rank `2`, `g` in the half of the leader of rank `2`. -/
theorem d22 (S : Snap D s ρ σ y z Y K g ν q V lam a) (h1 : lam false = 3 / 2) (h2 : lam true = 5 / 2) (ha : a = 5 / 2) (hg : s g = true) : False := by
  have sg := S.sg
  have so := S.so
  have g1 := S.sc1 g hg
  have gb := S.bd g
  have zg := S.zg
  have w1 := S.why1 hg
  have cl : ∀ i, D true i < D true g → ρ i ≠ a := by grind
  have w0 : y g + a = 0 → V false = - (3 / 2) := by grind
  have g0 : y g + a ≤ 0 := by grind
  clear w1
  have νt := S.own true
  have νf := S.own false
  have eb : ∀ i, i ≠ g → -(1 / 4) ≤ y i + ρ i ∧ y i + ρ i ≤ 1 / 4 := fun i h => by have := S.bd i; have := so i h; grind
  have rest : ∀ i, i ≠ g → z i = y i → |z i + ρ i| ≤ 1 / 4 := fun i h k => by have := eb i h; exact S.off_of (by grind) (by grind)
  have e5 : ∀ i, i ≠ g → ρ i = 5 / 2 → y i + ρ i = 0 := by
    intro i ig ri
    have := S.sc0 i; have := S.sc1 i; have := so i ig; have := S.inj true i g ig; have := cl i
    cases h : s i <;> grind
  have et : ∀ i, i ≠ g → s i = true → 0 ≤ y i + ρ i := by
    intro i ig si
    have := S.sc1 i si; have := so i ig; have := e5 i ig; have := S.rho i
    grind
  have ef : ∀ i, s i = false → y i + ρ i ≤ 0 := by
    intro i si
    have ig : i ≠ g := by grind
    have := S.sc0 i si; have := so i ig; have := e5 i ig; have := S.rho i
    grind
  have fg : ∀ i, s i = false → i ≠ g := by grind
  -- two at rest on the rows of one colour
  have two : ∀ i j, i ≠ g → j ≠ g → i ≠ j → z i = y i → z j = y j → ρ i ≠ ρ j := by
    intro i j ig jg ij hi hj h
    have ni := rest i ig hi; have nj := rest j jg hj
    have := S.fst ni hi nj ij.symm; have := S.fst nj hj ni ij; have := S.inj true i j ij; have := S.inj false i j ij; have := S.rho i
    grind
  obtain ⟨u, u', su, su', uu, uν, uν'⟩ := S.size false
  obtain ⟨x, x', sx, sx', xx, xν, xν'⟩ := S.size true
  rcases eq_or_lt_of_le g0 with g0 | g0
  · -- the half `false` is at rest beside the nearest one
    have v := w0 g0
    have calm : ∀ i, s i = false → i ≠ ν false → ¬ K i := by
      intro i si iν k
      have := S.beside false si iν k; have := eb _ (fg _ νf); grind
    have ku := S.call _ (calm u su uν); have ku' := S.call _ (calm u' su' uν')
    have cc := two u u' (fg _ su) (fg _ su') uu ku ku'
    obtain ⟨m, k, sm, sk, mν, kν, rm, rk, zm, zk⟩ : ∃ m k, s m = false ∧ s k = false ∧ m ≠ ν false ∧ k ≠ ν false ∧ ρ m = 3 / 2 ∧ ρ k = 5 / 2 ∧ z m = y m ∧ z k = y k := by
      rcases S.rho u with r | r <;> rcases S.rho u' with r' | r'
      · exact absurd (r.trans r'.symm) cc
      · exact ⟨u, u', su, su', uν, uν', r, r', ku, ku'⟩
      · exact ⟨u', u, su', su, uν', uν, r', r, ku', ku⟩
      · exact absurd (r.trans r'.symm) cc
    have pend : ∀ i, i ≠ g → i ≠ m → i ≠ k → z i ≠ y i := by
      intro i ig im ik h
      have := two i m ig (fg _ sm) im h zm; have := two i k ig (fg _ sk) ik h zk; have := S.rho i
      grind
    rcases S.rho g with r | r
    · by_cases gν : ν true = g
      · -- both beside `g` are pending
        have rν : ρ (ν false) = 5 / 2 := by
          by_contra h
          have rν : ρ (ν false) = 3 / 2 := by have := S.rho (ν false); grind
          have := S.first false m sm mν
          have em : y m + ρ m = 0 := by have := S.sc0 m sm; have := so m (fg _ sm); have := so _ (fg _ νf); grind
          have := S.mid m k zm em (by
            intro h; cases h
            · exact ⟨_, by rw [rν, rm], this⟩
            · exact ⟨g, by rw [r, rm], S.half true g m hg (by simp [sm])⟩) (by rw [rk, rm]; norm_num) (abs_le.2 (eb k (fg _ sk)))
          have := rest k (fg _ sk) zk
          linarith
        have p := pend _ (fg _ νf) mν.symm kν.symm
        have kν' : K (ν false) := by by_contra h; exact p (S.call _ h)
        have := S.oth k _ kν' (by grind) kν
        have := S.oth m _ kν' (by grind) mν
        have := calm k sk kν; have := calm m sm mν
        have := e5 _ (fg _ νf) rν; have := e5 _ (fg _ sk) rk; have := S.tgt _ kν'; have := S.le (ν false); have := eb m (fg _ sm)
        grind
      · obtain ⟨w, sw, wν, wg⟩ : ∃ w, s w = true ∧ w ≠ ν true ∧ w ≠ g := by grind
        have p := pend w wg (by grind) (by grind)
        have kw : K w := by by_contra h; exact p (S.call _ h)
        have B := S.beside true sw wν kw
        have := et _ gν νt
        have G := S.oth g w kw (by grind) wg.symm
        have kg : K g := by grind
        have B' := S.beside true hg (Ne.symm gν) kg
        have gq : g = q true := by by_contra h; have := B'.2.1 h; grind
        have := B.2.1 (by grind)
        have := S.le w; have := e5 w wg; have := S.rho w; have := S.sc1 w sw; have := so w wg; have := so m (fg _ sm); have := S.half false m w sm (by simp [sw])
        grind
    · have ng : |z g + ρ g| ≤ 1 / 4 := S.off_of (by grind) (by grind)
      have := S.fst (rest k (fg _ sk) zk) zk ng (fg _ sk).symm
      have := S.half true g k hg (by simp [sk])
      grind
  · have e0 : ∀ i, i ≠ g → y i + ρ i = 0 := by
      intro i ig
      have := S.one i g; have := so i ig; have := S.rho i; have := e5 i ig
      grind
    -- somebody beside the nearest one of the half `false` is at rest
    obtain ⟨w, sw, wν, wq⟩ : ∃ w, s w = false ∧ w ≠ ν false ∧ w ≠ q false := by grind
    have zw : z w = y w := by
      by_cases k : K w
      · have := S.beside false sw wν k; have := e0 _ (fg _ νf); have := e0 _ (fg _ sw); have := S.le w; grind
      · exact S.call _ k
    rcases S.rho g with r | r
    · have two' := fun i ig iw h => two i w ig (fg _ sw) iw h zw
      by_cases gν : ν true = g
      · -- both beside `g` are at rest
        have far : ∀ i j, s i = true → s j = true → i ≠ g → j ≠ g → i ≠ j → D true i < D true j → z i = y i ∧ z j = y j := by
          intro i j si sj ig jg ij h
          have ei := e0 i ig; have ej := e0 j jg
          have kj : ¬ K j := fun k => by
            have := S.near i j k (by grind) (by rw [sj]; exact h)
            have := S.beside true sj (by grind) k
            grind
          refine ⟨?_, S.call _ kj⟩
          refine S.call _ fun k => ?_
          have := S.oth j i k (by grind) ij.symm
          have := S.beside true si (by grind) k; have := S.rho j
          grind
        have h : z x = y x ∧ z x' = y x' := by
          rcases S.inj true x x' xx with h | h
          · exact far x x' sx sx' (by grind) (by grind) xx h
          · exact (far x' x sx' sx (by grind) (by grind) xx.symm h).symm
        have := two x x' (by grind) (by grind) xx h.1 h.2
        have := two' x (by grind) (by grind) h.1; have := two' x' (by grind) (by grind) h.2
        have := S.rho x; have := S.rho x'; have := S.rho w
        grind
      · obtain ⟨m, sm, mν, mg⟩ : ∃ w, s w = true ∧ w ≠ ν true ∧ w ≠ g := by grind
        have rν : ρ (ν true) = 3 / 2 := by have := cl _ (S.first true g hg (Ne.symm gν)); have := S.rho (ν true); grind
        have eν := e0 _ gν; have em := e0 m mg
        have kg : ¬ K g := fun k => by have := S.beside true hg (Ne.symm gν) k; have := S.tgt g k; grind
        have km : ¬ K m := fun k => by
          have := S.beside true sm mν k; have := S.oth g m k (by grind) mg.symm; grind
        have zm := S.call _ km
        have kν : ¬ K (ν true) := fun k => by
          have := S.oth g _ k (by grind) (Ne.symm gν); have := S.oth m _ k (by grind) mν; have := S.rho m
          grind
        have := two' m mg (by grind) zm; have := two' _ gν (by grind) (S.call _ kν); have := two m _ mg gν mν zm (S.call _ kν)
        have := S.rho m; have := S.rho w
        grind
    · have ng : |z g + ρ g| ≤ 1 / 4 := S.off_of (by grind) (by grind)
      have no5 : ∀ i, i ≠ g → ρ i = 5 / 2 → z i ≠ y i := by
        intro i ig ri h
        have := S.fst (rest i ig h) h ng ig.symm; have := S.inj true i g ig; have := cl i
        grind
      by_cases gν : ν true = g
      · have far : ∀ i j, s i = true → s j = true → i ≠ g → j ≠ g → i ≠ j → D true i < D true j → False := by
          intro i j si sj ig jg ij h
          have ei := e0 i ig; have ej := e0 j jg
          have kj : ¬ K j := fun k => by
            have := S.near i j k (by grind) (by rw [sj]; exact h)
            have := S.beside true sj (by grind) k
            grind
          have ki : ¬ K i := fun k => by
            have := S.oth j i k (by grind) ij.symm
            have := S.beside true si (by grind) k; have := S.rho j
            grind
          have := two i j ig jg ij (S.call _ ki) (S.call _ kj); have := no5 i ig; have := no5 j jg; have := S.rho i; have := S.rho j; have := S.call _ ki; have := S.call _ kj
          grind
        rcases S.inj true x x' xx with h | h
        · exact far x x' sx sx' (by grind) (by grind) xx h
        · exact far x' x sx' sx (by grind) (by grind) xx.symm h
      · obtain ⟨m, sm, mν, mg⟩ : ∃ w, s w = true ∧ w ≠ ν true ∧ w ≠ g := by grind
        have eν := e0 _ gν; have em := e0 m mg
        have zm : z m = y m := by
          by_cases k : K m
          · have := S.beside true sm mν k; have := S.oth g m k (by grind) mg.symm; have := S.le m
            by_cases kg : K g
            · have := S.beside true hg (Ne.symm gν) kg; grind
            · grind
          · exact S.call _ k
        have := no5 m mg; have := no5 w (fg _ sw); have := two m w mg (fg _ sw) (by grind) zm zw; have := S.rho m; have := S.rho w
        grind

/-- Leaders of different colours, `a` of rank `1`, `g` in the half of the leader of rank `1`. -/
theorem d11 (S : Snap D s ρ σ y z Y K g ν q V lam a) (h1 : lam false = 3 / 2) (h2 : lam true = 5 / 2) (ha : a = 3 / 2) (hg : s g = false) : False := by
  have sg := S.sg
  have so := S.so
  have g1 := S.sc0 g hg
  have gb := S.bd g
  have zg := S.zg
  have w1 := S.why0 hg
  have cl : ∀ i, D false i < D false g → ρ i ≠ a := by grind
  have g0 : y g + a ≤ 0 := by grind
  have w4 : y g + a = -(1 / 4) → V false = - (3 / 2) := by grind
  clear w1
  have νt := S.own true
  have νf := S.own false
  have eb : ∀ i, i ≠ g → -(1 / 4) ≤ y i + ρ i ∧ y i + ρ i ≤ 1 / 4 := fun i h => by have := S.bd i; have := so i h; grind
  have rest : ∀ i, i ≠ g → z i = y i → |z i + ρ i| ≤ 1 / 4 := fun i h k => by have := eb i h; exact S.off_of (by grind) (by grind)
  have e3 : ∀ i, i ≠ g → ρ i = 3 / 2 → y i + ρ i = 0 := by
    intro i ig ri
    have := S.sc0 i; have := S.sc1 i; have := so i ig; have := S.inj false i g ig; have := cl i
    cases h : s i <;> grind
  have tg : ∀ i, s i = true → i ≠ g := by grind
  have et : ∀ i, s i = true → y i + ρ i ≤ 0 := by
    intro i si
    have := S.sc1 i si; have := so i (tg i si); have := e3 i (tg i si); have := S.rho i
    grind
  have ef : ∀ i, i ≠ g → s i = false → 0 ≤ y i + ρ i := by
    intro i ig si
    have := S.sc0 i si; have := so i ig; have := e3 i ig; have := S.rho i
    grind
  -- a follower of the half `false` above its row is the closest one of its colour to the base `true`
  have up : ∀ i j, i ≠ g → s i = false → 0 < y i + ρ i → ρ i = 5 / 2 → j ≠ g → ρ j = 5 / 2 → ¬ D true j < D true i := by
    intro i j ig si h ri jg rj
    have := S.sc0 i si; have := so i ig; have := so j jg
    grind
  have T0 : (∀ i, s i = true → z i ≠ y i) → (∀ i, s i = true → ρ i = 5 / 2 → ¬ |z i + ρ i| ≤ 1 / 4) → False := by
    intro H H5
    obtain ⟨i, si, iν, iq⟩ : ∃ i, s i = true ∧ i ≠ ν true ∧ i ≠ q true := by have := S.size true; grind
    have k : K i := by by_contra h; exact H i si (S.call _ h)
    have B := S.beside true si iν k
    have B1 := B.2.1 iq
    have := S.le i; have := H i si; have := et i si; have := eb i (tg i si); have := eb _ (tg _ νt)
    rcases S.rho i with r | r
    · have := e3 i (tg i si) r
      have rν : ρ (ν true) = 5 / 2 := by have := e3 _ (tg _ νt); have := S.rho (ν true); grind
      have := H5 _ νt rν
      have := S.le (ν true); have := et _ νt; have := S.off_of (j := ν true)
      grind
    · exact H5 i si r (S.off_of (by grind) (by grind))
  have gf : ∀ i, s i = true → D false g < D false i := fun i si => S.half false g i hg (by simp [si])
  have ft : ∀ i j, s i = false → s j = true → D true j < D true i := fun i j si sj => S.half true j i sj (by simp [si])
  obtain ⟨u, u', su, su', uu, uν, uν'⟩ := S.size false
  by_cases gν : ν false = g
  · have H3 : ∀ w, s w = false → ρ w = 3 / 2 → |z w + ρ w| ≤ 1 / 4 → ∀ i, s i = true → ρ i = 3 / 2 → z i ≠ y i := by
      intro w sw rw' nw i si ri h
      have := S.fst (rest i (tg i si) h) h nw (by grind)
      have := S.half false w i sw (by simp [si])
      grind
    have ug : u ≠ g := by grind
    have ug' : u' ≠ g := by grind
    rcases S.rho g with r | r
    · have ng : |z g + ρ g| ≤ 1 / 4 := S.off_of (by grind) (by grind)
      by_cases ex : ∃ w, s w = true ∧ ρ w = 5 / 2 ∧ |z w + ρ w| ≤ 1 / 4
      · obtain ⟨w, sw, rw', nw⟩ := ex
        have e0 : ∀ i, i ≠ g → s i = false → y i + ρ i = 0 := by
          intro i ig si
          have := up i w ig si; have := ft i w si sw; have := ef i ig si; have := S.rho i; have := e3 i ig
          grind
        have pend : ∀ i, i ≠ g → s i = false → z i < y i := by
          intro i ig si
          refine lt_of_le_of_ne (S.le i) fun h => ?_
          have h1 := S.fst (rest i ig h) h ng ig.symm; have h2 := S.fst (rest i ig h) h nw (by grind)
          have := S.first false i si (by grind); have := ft i w si sw; have := S.rho i
          grind
        have pk : ∀ i, i ≠ g → s i = false → K i := fun i ig si => by by_contra h; have := pend i ig si; have := S.call _ h; grind
        have key : ∀ i j, i ≠ g → j ≠ g → s i = false → s j = false → i ≠ j → D false i < D false j → False := by
          intro i j ig jg si sj ij h
          have ki := pk i ig si; have kj := pk j jg sj; have pi := pend i ig si; have pj := pend j jg sj
          have ei := e0 i ig si; have ej := e0 j jg sj
          have n := S.near i j kj (by grind) (by rw [sj]; exact h)
          have Bi := S.beside false si (by grind) ki; have Bj := S.beside false sj (by grind) kj
          have tj := S.tgt j kj
          have qj : j = q false := by by_contra h; have := Bj.2.1 h; grind
          have Yi := Bi.2.1 (by grind)
          have v0 : V false < 0 := by
            rcases S.lead i ki false with h | ⟨-, -, p, p1, p2, p3, p4⟩
            · grind
            · have := e0 p (by grind) p1; grind
          rcases S.place false with h | h | ⟨p, p1, p2, p3⟩
          · grind
          · grind
          · cases sp : s p
            · have := e0 p; have := so p; have := p1 sp; by_cases pg : p = g <;> grind
            · have := et p sp; have := so p (tg p sp); grind
        rcases S.inj false u u' uu with h | h
        · exact key u u' ug ug' su su' uu h
        · exact key u' u ug' ug su' su uu.symm h
      · refine T0 (fun i si h => ?_) fun i si ri ni => ex ⟨i, si, ri, ni⟩
        rcases S.rho i with ri | ri
        · exact H3 g hg r ng i si ri h
        · exact ex ⟨i, si, ri, rest i (tg i si) h⟩
    · have nk : ∀ i, i ≠ g → s i = false → ¬ K i := by
        intro i ig si k
        have B := S.beside false si (by grind) k
        rcases S.place false with h | h | ⟨p, p1, p2, p3⟩
        · grind
        · grind
        · cases sp : s p
          · have := ef p; have := so p; have := p1 sp; rw [gν] at B; by_cases pg : p = g <;> grind
          · have := et p sp; have := so p (tg p sp); grind
      have zu := S.call _ (nk u ug su); have zu' := S.call _ (nk u' ug' su')
      have nu := rest u ug zu; have nu' := rest u' ug' zu'
      have cc : ρ u ≠ ρ u' := by
        have := S.fst nu zu nu' uu.symm; have := S.fst nu' zu' nu uu; have := S.inj false u u' uu; have := S.inj true u u' uu; have := S.rho u
        grind
      have key : ∀ m w, s m = false → s w = false → m ≠ g → w ≠ g → ρ m = 3 / 2 → ρ w = 5 / 2 → z m = y m → z w = y w → False := by
        intro m w sm sw mg wg rm rw' zm zw
        have H5 : ∀ i, s i = true → ρ i = 5 / 2 → ¬ |z i + ρ i| ≤ 1 / 4 := by
          intro i si ri ni
          have := S.fst (rest w wg zw) zw ni (by grind); have := ft w i sw si
          grind
        refine T0 (fun i si h => ?_) H5
        rcases S.rho i with ri | ri
        · exact H3 m sm rm (rest m mg zm) i si ri h
        · exact H5 i si ri (rest i (tg i si) h)
      rcases S.rho u with r1 | r1 <;> rcases S.rho u' with r2 | r2
      · exact cc (r1.trans r2.symm)
      · exact key u u' su su' ug ug' r1 r2 zu zu'
      · exact key u' u su' su ug' ug r2 r1 zu' zu
      · exact cc (r1.trans r2.symm)
  · have rν : ρ (ν false) = 5 / 2 := by have := cl _ (S.first false g hg (Ne.symm gν)); have := S.rho (ν false); grind
    have eν := ef _ gν νf
    have fr := fun j (h : s j = false) (h' : j ≠ ν false) => S.rev false _ _ (S.first false j h h')
    have νn : ∀ x, s x = false → x ≠ ν false → K x → -(5 / 2) ≤ z (ν false) := by
      intro x sx xν k
      have := S.beside false sx xν k
      grind
    have m3 : ∀ m, s m = false → m ≠ ν false → m ≠ g → ρ m = 3 / 2 := by
      intro m sm mν mg
      by_contra h
      have rm : ρ m = 5 / 2 := by have := S.rho m; grind
      have hm := fr m sm mν; have em := ef m mg sm; have bm := eb m mg; have lm := S.le m
      have nm : |z m + ρ m| ≤ 1 / 4 := by
        by_cases k : K m
        · have := S.beside false sm mν k; have := S.tgt m k; exact S.off_of (by grind) (by grind)
        · exact rest m mg (S.call _ k)
      have nr : z (ν false) ≠ y (ν false) := by
        intro h
        have := S.fst (rest _ gν h) h nm mν
        grind
      have n0 := up _ m gν νf; have lν := S.le (ν false)
      have kν : K (ν false) := by by_contra h; exact nr (S.call _ h)
      by_cases A : ∃ x, s x = false ∧ x ≠ ν false ∧ K x
      · obtain ⟨x, sx, xν, k⟩ := A
        have := S.beside false sx xν k
        grind
      · have km : ¬ K m := fun k => A ⟨m, sm, mν, k⟩
        have kg : ¬ K g := fun k => A ⟨g, hg, Ne.symm gν, k⟩
        have := S.oth m _ kν (by grind) mν
        have := S.oth g _ kν (by grind) (Ne.symm gν)
        have := S.tgt _ kν; have := S.rho g
        grind
    obtain ⟨m, sm, mν, mg⟩ : ∃ m, s m = false ∧ m ≠ ν false ∧ m ≠ g := by grind
    have rm := m3 m sm mν mg
    have em := e3 m mg rm
    -- if somebody beside the nearest one was called, the followers across of the second colour are off
    have A5 : -(5 / 2) ≤ z (ν false) → ∀ i, s i = true → ρ i = 5 / 2 → ¬ |z i + ρ i| ≤ 1 / 4 := by
      intro nν i si ri ni
      have := up _ i gν νf; have := ft _ i νf si; have := S.le (ν false)
      have z0 : z (ν false) = y (ν false) := by have := tg i si; grind
      have := S.fst (rest _ gν z0) z0 ni (by grind)
      grind
    have H3 : ∀ w, s w = false → ρ w = 3 / 2 → |z w + ρ w| ≤ 1 / 4 → ∀ i, s i = true → ρ i = 3 / 2 → z i ≠ y i := by
      intro w sw rw' nw i si ri h
      have := S.fst (rest i (tg i si) h) h nw (by grind)
      have := S.half false w i sw (by simp [si])
      grind
    have fin : -(5 / 2) ≤ z (ν false) → ∀ w, s w = false → ρ w = 3 / 2 → |z w + ρ w| ≤ 1 / 4 → False := by
      intro nν w sw rw' nw
      refine T0 (fun i si h => ?_) (A5 nν)
      rcases S.rho i with ri | ri
      · exact H3 w sw rw' nw i si ri h
      · exact A5 nν i si ri (rest i (tg i si) h)
    have ng : ρ g = 3 / 2 → |z g + ρ g| ≤ 1 / 4 := fun r => S.off_of (by grind) (by grind)
    have gm : D false g < D false m := by have := cl m; have := S.inj false g m (Ne.symm mg); grind
    by_cases A : ∃ x, s x = false ∧ x ≠ ν false ∧ K x
    · obtain ⟨x, sx, xν, k⟩ := A
      have nν := νn x sx xν k
      by_cases nm : |z m + ρ m| ≤ 1 / 4
      · exact fin nν m sm rm nm
      · rcases S.rho g with r | r
        · exact fin nν g hg r (ng r)
        · have km : K m := by by_contra h; exact nm (rest m mg (S.call _ h))
          have := S.near g m km (by grind) (by rw [sm]; exact gm)
          have := S.beside false sm mν km; have := S.le (ν false); have := eb _ gν
          grind
    · have km : ¬ K m := fun k => A ⟨m, sm, mν, k⟩
      have kg : ¬ K g := fun k => A ⟨g, hg, Ne.symm gν, k⟩
      have zm := S.call _ km
      have nm := rest m mg zm
      by_cases kν : K (ν false)
      · have r5 : ρ g = 5 / 2 := by
          have := S.rho g
          by_contra h
          have r : ρ g = 3 / 2 := by grind
          have := S.fst nm zm (ng r) (Ne.symm mg)
          grind
        have := S.oth m _ kν (by grind) mν
        have := S.oth g _ kν (by grind) (Ne.symm gν)
        have Y0 : Y (ν false) = - (3 / 2) := by grind
        have v : V true ≤ - (3 / 2) := by
          have := S.lead _ kν true; have := eb _ (tg _ νt); have := S.rho (ν true)
          grind
        have r3 : ∀ i, s i = true → i ≠ ν true → z i = y i ∧ ρ i = 5 / 2 := by
          intro i si iν
          have hz : z i = y i := S.call _ fun k => by have := S.beside true si iν k; have := eb _ (tg _ νt); grind
          have := H3 m sm rm nm i si; have := S.rho i
          grind
        obtain ⟨i, j, si, sj, ij, iν, jν⟩ := S.size true
        obtain ⟨zi, ri⟩ := r3 i si iν; obtain ⟨zj, rj⟩ := r3 j sj jν
        have ni := rest i (tg i si) zi; have nj := rest j (tg j sj) zj
        have := S.fst ni zi nj ij.symm; have := S.fst nj zj ni ij; have := S.inj true i j ij
        grind
      · exact fin (by have := S.call _ kν; grind) m sm rm nm

/-- Both leaders of rank `2`: a pending follower `w` of their colour was called at a level below `X`, and no leader is above it. -/
theorem s22_low (S : Snap D s ρ σ y z Y K g ν q V lam a) (h1 : lam false = 5 / 2) (h2 : lam true = 5 / 2) (ha : a = 5 / 2) {w : F} (sw : s w = false) (rw' : ρ w = 5 / 2) (pw : z w ≠ y w) : Y w < 0 ∧ ∀ h, V h ≤ Y w := by
  have sg := S.sg
  have so := S.so
  have gb := S.bd g
  have zg := S.zg
  have νt := S.own true
  have νf := S.own false
  have wg : w ≠ g := by grind
  have eb : ∀ i, i ≠ g → -(1 / 4) ≤ y i + ρ i ∧ y i + ρ i ≤ 1 / 4 := fun i h => by have := S.bd i; have := so i h; grind
  have rest : ∀ i, i ≠ g → z i = y i → |z i + ρ i| ≤ 1 / 4 := fun i h k => by have := eb i h; exact S.off_of (by grind) (by grind)
  have e3 : ∀ i, i ≠ g → ρ i = 3 / 2 → y i + ρ i = 0 := by
    intro i ig ri
    have := S.sc0 i; have := S.sc1 i; have := so i ig
    cases h : s i <;> grind
  have ft : ∀ i j, s i = false → s j = true → D true j < D true i := fun i j si sj => S.half true j i sj (by simp [si])
  have ff : ∀ i j, s i = false → s j = true → D false i < D false j := fun i j si sj => S.half false i j si (by simp [sj])
  have kw : K w := by by_contra h; exact pw (S.call _ h)
  have tw := S.tgt w kw
  have lw := S.le w
  have ew := eb w wg
  -- a resting follower that is not off has the colour of the leaders, if another one is not off
  have col : ∀ i j, i ≠ g → z i = y i → |z j + ρ j| ≤ 1 / 4 → j ≠ i → ρ i = 5 / 2 := by
    intro i j ig hi nj ji
    have := S.fst (rest i ig hi) hi nj ji
    grind
  have Yw : Y w < 0 := by
    by_contra hY
    have nw : |z w + ρ w| ≤ 1 / 4 := S.off_of (by grind) (by grind)
    have up := S.sc0 w sw; have := so w wg
    have ht : ∀ i, s i = true → i ≠ g ∧ ρ i = 3 / 2 := by
      intro i si
      have := ft w i sw si; have := so i; have := S.rho i
      grind
    obtain ⟨i, si, iν, iq⟩ : ∃ i, s i = true ∧ i ≠ ν true ∧ i ≠ q true := by have := S.size true; grind
    obtain ⟨ig, ri⟩ := ht i si
    have zi : z i ≠ y i := fun h => by have := col i w ig h nw (by grind); grind
    have ki : K i := by by_contra h; exact zi (S.call _ h)
    have := S.beside true si iν ki; have := e3 i ig ri; have := e3 _ (ht _ νt).1 (ht _ νt).2; have := S.le i
    grind
  have L : ∀ h, V h ≤ Y w := by
    intro h
    rcases S.lead w kw h with h' | ⟨r, r', i, -, i2, i3, i4⟩
    · exact h'
    · exfalso
      by_cases ig : i = g
      · have := e3 (ν h) (by grind) r; grind
      · have := e3 i ig i3; grind
  exact ⟨Yw, L⟩

/-- Both leaders of rank `2`: the nearest follower is not such a `w`. -/
theorem s22_first (S : Snap D s ρ σ y z Y K g ν q V lam a) (h1 : lam false = 5 / 2) (h2 : lam true = 5 / 2) (ha : a = 5 / 2) {w : F} (sw : s w = false) (rw' : ρ w = 5 / 2) (pw : z w ≠ y w) (wν : w = ν false) : False := by
  have sg := S.sg
  have so := S.so
  have gb := S.bd g
  have zg := S.zg
  have νt := S.own true
  have νf := S.own false
  have wg : w ≠ g := by grind
  have eb : ∀ i, i ≠ g → -(1 / 4) ≤ y i + ρ i ∧ y i + ρ i ≤ 1 / 4 := fun i h => by have := S.bd i; have := so i h; grind
  have rest : ∀ i, i ≠ g → z i = y i → |z i + ρ i| ≤ 1 / 4 := fun i h k => by have := eb i h; exact S.off_of (by grind) (by grind)
  have e3 : ∀ i, i ≠ g → ρ i = 3 / 2 → y i + ρ i = 0 := by
    intro i ig ri
    have := S.sc0 i; have := S.sc1 i; have := so i ig
    cases h : s i <;> grind
  have ft : ∀ i j, s i = false → s j = true → D true j < D true i := fun i j si sj => S.half true j i sj (by simp [si])
  have ff : ∀ i j, s i = false → s j = true → D false i < D false j := fun i j si sj => S.half false i j si (by simp [sj])
  have kw : K w := by by_contra h; exact pw (S.call _ h)
  have tw := S.tgt w kw
  have lw := S.le w
  have ew := eb w wg
  -- a resting follower that is not off has the colour of the leaders, if another one is not off
  have col : ∀ i j, i ≠ g → z i = y i → |z j + ρ j| ≤ 1 / 4 → j ≠ i → ρ i = 5 / 2 := by
    intro i j ig hi nj ji
    have := S.fst (rest i ig hi) hi nj ji
    grind
  obtain ⟨Yw, L⟩ := S.s22_low h1 h2 ha sw rw' pw
  have two : ∀ i j k, ρ i = 5 / 2 → ρ j = 5 / 2 → ρ k = 5 / 2 → i ≠ j → s i = false → s j = false → s k = true → z i = y i → z j = y j → |z i + ρ i| ≤ 1 / 4 → |z j + ρ j| ≤ 1 / 4 → ¬ |z k + ρ k| ≤ 1 / 4 := by
    intro i j k ri rj rk ij si sj sk hi hj ni nj nk
    have := S.fst ni hi nj ij.symm; have := S.fst nj hj ni ij; have := S.inj false i j ij; have := ft i k si sk; have := ft j k sj sk
    grind
  have ng : ρ g = 5 / 2 → |z g + ρ g| ≤ 1 / 4 := fun r => S.off_of (by grind) (by grind)
  have nk : ∀ i, s i = false → i ≠ ν false → ¬ K i := by
    intro i si iν k
    have := S.beside false si iν k
    grind
  obtain ⟨u, u', su, su', uu, uν, uν'⟩ := S.size false
  have zu := S.call _ (nk u su uν); have zu' := S.call _ (nk u' su' uν')
  obtain ⟨x, x', sx, sx', xx, xν, xν'⟩ := S.size true
  by_cases B : ρ g = 3 / 2 ∧ s g = false
  · obtain ⟨rg, hg⟩ := B
    obtain ⟨k, sk, kν, kg⟩ : ∃ k, s k = false ∧ k ≠ ν false ∧ k ≠ g := by grind
    have G := S.oth g w kw (by grind) (Ne.symm wg)
    have := nk g hg (by grind)
    have nK : ∀ i, s i = true → i ≠ ν true → ¬ K i := by
      intro i si iν k
      have := S.beside true si iν k; have := eb (ν true) (by grind); have := L true
      grind
    have xg : x ≠ g := by grind
    have xg' : x' ≠ g := by grind
    have zx := S.call _ (nK x sx xν); have zx' := S.call _ (nK x' sx' xν')
    have zk := S.call _ (nk k sk kν)
    have nx := rest x xg zx; have nx' := rest x' xg' zx'; have nn := rest k kg zk
    have rx := col x x' xg zx nx' xx.symm; have rx' := col x' x xg' zx' nx xx; have rk := col k x kg zk nx (by grind)
    have := S.fst nx zx nx' xx.symm; have := S.fst nx' zx' nx xx; have := S.inj true x x' xx; have := ff k x sk sx; have := ff k x' sk sx'
    grind
  · have fu : ∀ i j, s i = false → s j = false → i ≠ ν false → j ≠ ν false → i ≠ j → z i = y i → z j = y j → ρ i = 5 / 2 ∧ |z i + ρ i| ≤ 1 / 4 := by
      intro i j si sj iν jν ij hi hj
      have := S.rho g
      have nj : |z j + ρ j| ≤ 1 / 4 := by by_cases jg : j = g
                                          · subst jg; exact ng (by grind)
                                          · exact rest j jg hj
      by_cases ig : i = g
      · subst ig; have r : ρ i = 5 / 2 := by grind
        exact ⟨r, ng r⟩
      · exact ⟨col i j ig hi nj ij.symm, rest i ig hi⟩
    obtain ⟨ru, nu⟩ := fu u u' su su' uν uν' uu zu zu'
    obtain ⟨ru', nu'⟩ := fu u' u su' su uν' uν uu.symm zu' zu
    -- no follower of the other half is near its row with the colour of the leaders, and none of the other colour is at rest
    have no : ∀ i, s i = true → ρ i = 5 / 2 → ¬ |z i + ρ i| ≤ 1 / 4 := fun i si ri => two u u' i ru ru' ri uu su su' si zu zu' nu nu'
    have pend : ∀ i, s i = true → i ≠ g → K i := by
      intro i si ig
      by_contra h
      have hz := S.call _ h
      exact no i si (col i u ig hz nu (by grind)) (rest i ig hz)
    have pend' : ∀ i, s i = true → i ≠ g → z i ≠ y i := by
      intro i si ig hz
      exact no i si (col i u ig hz nu (by grind)) (rest i ig hz)
    have gt : s g = true → ρ g = 3 / 2 := fun h => by have := no g h; have := S.rho g; grind
    by_cases gν : ν true = g
    · have hg : s g = true := by rw [← gν]; exact νt
      have rg := gt hg
      have g1 := S.sc1 g hg
      have := ff w g sw hg; have := so w wg
      have e1 : ∀ i, s i = true → i ≠ g → 0 ≤ y i + ρ i := by
        intro i si ig
        have := S.sc1 i si; have := so i ig; have := e3 i ig; have := S.rho i; have := S.first true i si (by grind)
        grind
      have key : ∀ i j, s i = true → s j = true → i ≠ g → j ≠ g → i ≠ j → D true i < D true j → False := by
        intro i j si sj ig jg ij h
        have kj := pend j sj jg
        have := S.near i j kj (by grind) (by rw [sj]; exact h)
        have := S.beside true sj (by grind) kj
        have := e1 i si ig; have := L true
        rcases S.place true with h | h | ⟨p, p1, p2, p3⟩
        · grind
        · grind
        · cases sp : s p
          · have := p2 (by simp [sp]); have := ft p g sp hg; have := so p (by grind); have := e3 p (by grind); have := S.rho p; grind
          · have := p1 sp; by_cases pg : p = g
            · grind
            · have := e1 p sp pg; have := so p pg; grind
      rcases S.inj true x x' xx with h | h
      · exact key x x' sx sx' (by grind) (by grind) xx h
      · exact key x' x sx' sx (by grind) (by grind) xx.symm h
    · have rν : ρ (ν true) = 3 / 2 := by
        by_contra h
        have r : ρ (ν true) = 5 / 2 := by have := S.rho (ν true); grind
        obtain ⟨i, si, iν, ig⟩ : ∃ i, s i = true ∧ i ≠ ν true ∧ i ≠ g := by grind
        have := S.beside true si iν (pend i si ig); have := pend' _ νt gν; have := S.le (ν true)
        grind
      have eν := e3 _ gν rν
      have bq : ∀ i, s i = true → i ≠ ν true → i ≠ g → i = q true := by
        intro i si iν ig
        by_contra h
        have k := pend i si ig
        have := S.beside true si iν k; have := pend' i si ig; have := no i si; have := S.le i; have := eb i ig; have := e3 i ig; have := S.rho i; have := S.off_of (j := i)
        grind
      obtain ⟨i, si, iν, ig⟩ : ∃ i, s i = true ∧ i ≠ ν true ∧ i ≠ g := by grind
      have iq := bq i si iν ig
      have hg : s g = true ∧ g ≠ ν true := by
        by_cases h : x = g
        · exact h ▸ ⟨sx, xν⟩
        by_cases h' : x' = g
        · exact h' ▸ ⟨sx', xν'⟩
        exact absurd ((bq x sx xν h).trans (bq x' sx' xν' h').symm) xx
      have k := pend i si ig
      have := S.beside true si iν k; have := S.oth g i k (by grind) (Ne.symm ig); have := gt hg.1
      by_cases kg : K g
      · have := S.beside true hg.1 hg.2 kg; have := this.2.1 (by grind); grind
      · rcases ‹K g ∨ _› with h | h | h
        · exact kg h
        · linarith
        · linarith

/-- Both leaders of rank `2`: no other follower is such a `w`. -/
theorem s22_beside (S : Snap D s ρ σ y z Y K g ν q V lam a) (h1 : lam false = 5 / 2) (h2 : lam true = 5 / 2) (ha : a = 5 / 2) {w : F} (sw : s w = false) (rw' : ρ w = 5 / 2) (pw : z w ≠ y w) (wν : w ≠ ν false) : False := by
  have sg := S.sg
  have so := S.so
  have gb := S.bd g
  have zg := S.zg
  have νt := S.own true
  have νf := S.own false
  have wg : w ≠ g := by grind
  have eb : ∀ i, i ≠ g → -(1 / 4) ≤ y i + ρ i ∧ y i + ρ i ≤ 1 / 4 := fun i h => by have := S.bd i; have := so i h; grind
  have rest : ∀ i, i ≠ g → z i = y i → |z i + ρ i| ≤ 1 / 4 := fun i h k => by have := eb i h; exact S.off_of (by grind) (by grind)
  have e3 : ∀ i, i ≠ g → ρ i = 3 / 2 → y i + ρ i = 0 := by
    intro i ig ri
    have := S.sc0 i; have := S.sc1 i; have := so i ig
    cases h : s i <;> grind
  have ft : ∀ i j, s i = false → s j = true → D true j < D true i := fun i j si sj => S.half true j i sj (by simp [si])
  have ff : ∀ i j, s i = false → s j = true → D false i < D false j := fun i j si sj => S.half false i j si (by simp [sj])
  have kw : K w := by by_contra h; exact pw (S.call _ h)
  have tw := S.tgt w kw
  have lw := S.le w
  have ew := eb w wg
  -- a resting follower that is not off has the colour of the leaders, if another one is not off
  have col : ∀ i j, i ≠ g → z i = y i → |z j + ρ j| ≤ 1 / 4 → j ≠ i → ρ i = 5 / 2 := by
    intro i j ig hi nj ji
    have := S.fst (rest i ig hi) hi nj ji
    grind
  obtain ⟨Yw, L⟩ := S.s22_low h1 h2 ha sw rw' pw
  have B := S.beside false sw wν kw
  have hν : ν false = g ∨ (ν false ≠ g ∧ ρ (ν false) = 5 / 2) := by
    have := e3 (ν false); have := S.rho (ν false); grind
  have sν : σ (ν false) = 5 / 2 := by have := so (ν false); grind
  have e1 : ∀ i, s i = false → i ≠ g → i ≠ ν false → 0 ≤ y i + ρ i := by
    intro i si ig iν
    have := S.sc0 i si; have := so i ig; have := e3 i ig; have := S.rho i; have := S.first false i si iν
    grind
  have V0 := L false
  -- the leader of this half is held by the nearest follower
  have pp : V false ≤ -(3 / 2) ∨ y (ν false) + σ (ν false) = -(1 / 4) := by
    rcases S.place false with h | h | ⟨p, p1, p2, p3⟩
    · grind
    · exact .inl h
    · right
      have p4 : σ p = 5 / 2 := by
        cases sp : s p
        · have := S.sc0 p sp; have := p1 sp; grind
        · have := S.sc1 p sp; have := p2 (by simp [sp]); grind
      have : p = ν false := by
        by_contra h
        cases sp : s p
        · exact p3 _ (S.first false p sp h) (by rw [sν, p4])
        · exact p3 _ (ff _ p νf sp) (by rw [sν, p4])
      rw [← this]; exact p1 (by rw [this]; exact νf)
  obtain ⟨v, sv, vν, vw⟩ : ∃ v, s v = false ∧ v ≠ ν false ∧ v ≠ w := by have := S.size false; grind
  have e2 := e1 w sw wg wν
  have O := S.oth v w kw (by grind) vw
  have far : D false v < D false w → y v + ρ v ≤ Y w := fun h => by have := S.near v w kw (by grind) (by rw [sw]; exact h); linarith
  have far' : D false w < D false v → K v → y w + ρ w ≤ Y v := fun h k => by have := S.near w v k (by grind) (by rw [sv]; exact h); linarith
  have ij := S.inj false v w vw
  have ij' := S.rev false v w
  have Bv := S.beside false sv vν
  have lν := S.le (ν false)
  have g0 := S.sc0 g
  have rg := S.rho g
  by_cases vg : v = g
  · subst vg
    have νg : ν false ≠ v := vν.symm
    have rν : ρ (ν false) = 5 / 2 := by grind
    have := eb _ νg; have := so _ νg
    have near : D false (ν false) < D false v := S.first false v sv vν
    have := S.why0 sv; have := so w wg
    by_cases k : K v
    · have := Bv k; grind
    · grind
  · have e4 := e1 v sv vg vν
    have := eb v vg; have := e3 v vg; have := S.rho v
    by_cases νg : ν false = g
    · have : D false (ν false) < D false w := S.first false w sw wν
      have := S.rev false _ _ this; have := so w wg
      rw [νg] at *
      by_cases k : K v
      · have := Bv k; grind
      · grind
    · have rν : ρ (ν false) = 5 / 2 := by grind
      have := eb _ νg
      by_cases k : K v
      · have := Bv k; grind
      · grind

/-- two followers of one half at rest on the rows of the leaders' colour -/
theorem s11_two (S : Snap D s ρ σ y z Y K g ν q V lam a) (h1 : lam false = 3 / 2) (h2 : lam true = 3 / 2) (ha : a = 3 / 2) (hg : s g = false) {k k' : F} (sk : s k = false) (kk : D false k' < D false k)
    (rk : ρ k = 3 / 2) (rk' : ρ k' = 3 / 2) (zk : z k = y k) (nk : |z k + ρ k| ≤ 1 / 4) (nk' : |z k' + ρ k'| ≤ 1 / 4) : False := by
  have sg := S.sg
  have so := S.so
  have gb := S.bd g
  have zg := S.zg
  have g1 := S.sc0 g hg
  have νt := S.own true
  have νf := S.own false
  have eb : ∀ i, i ≠ g → -(1 / 4) ≤ y i + ρ i ∧ y i + ρ i ≤ 1 / 4 := fun i h => by have := S.bd i; have := so i h; grind
  have rest : ∀ i, i ≠ g → z i = y i → |z i + ρ i| ≤ 1 / 4 := fun i h k => by have := eb i h; exact S.off_of (by grind) (by grind)
  have e5 : ∀ i, i ≠ g → ρ i = 5 / 2 → y i + ρ i = 0 := by
    intro i ig ri
    have := S.sc0 i; have := S.sc1 i; have := so i ig
    cases h : s i <;> grind
  have ft : ∀ i j, s i = false → s j = true → D true j < D true i := fun i j si sj => S.half true j i sj (by simp [si])
  have ff : ∀ i j, s i = false → s j = true → D false i < D false j := fun i j si sj => S.half false i j si (by simp [sj])
  have tg : ∀ i, s i = true → i ≠ g := by grind
  -- a resting follower that is not off has the colour of the leaders, if another one is not off
  have col : ∀ i j, |z i + ρ i| ≤ 1 / 4 → z i = y i → |z j + ρ j| ≤ 1 / 4 → j ≠ i → ρ i = 3 / 2 := by
    intro i j ni hi nj ji
    have := S.fst ni hi nj ji
    grind
  have ne : k' ≠ k := by rintro rfl; exact lt_irrefl _ kk
  have F1 := S.fst nk zk nk' ne
  have no : ∀ i, s i = true → ρ i = 3 / 2 → ¬ |z i + ρ i| ≤ 1 / 4 := by
    intro i si ri ni
    have := ft k i sk si
    grind
  have pend : ∀ i, s i = true → z i ≠ y i := by
    intro i si h
    have ni := rest i (tg i si) h
    exact no i si (col i k ni h nk (by grind)) ni
  have pk : ∀ i, s i = true → K i := fun i si => by by_contra h; exact pend i si (S.call _ h)
  have eν := eb _ (tg _ νt)
  have r5 : ∀ i, s i = true → i ≠ ν true → i ≠ q true → ρ i = 5 / 2 := by
    intro i si iν iq
    by_contra h
    have ri : ρ i = 3 / 2 := by have := S.rho i; grind
    have := S.beside true si iν (pk i si); have := S.le i; have := eb i (tg i si)
    exact no i si ri (S.off_of (by grind) (by grind))
  obtain ⟨i, si, iν, iq⟩ : ∃ i, s i = true ∧ i ≠ ν true ∧ i ≠ q true := by have := S.size true; grind
  have ri := r5 i si iν iq
  have B := S.beside true si iν (pk i si)
  have T := S.tgt i (pk i si)
  have li := S.le i
  have ei := e5 i (tg i si) ri
  have pi := pend i si
  have rν : ρ (ν true) = 3 / 2 := by have := e5 _ (tg _ νt); have := S.rho (ν true); grind
  have ek : y k + ρ k = 0 := by
    have c1 : σ k' = 3 / 2 := by by_cases h : k' = g
                                 · rw [h, sg, ha]
                                 · rw [so k' h, rk']
    have c2 : σ k = 3 / 2 := by by_cases h : k = g
                                · rw [h, sg, ha]
                                · rw [so k h, rk]
    have c3 : σ (ν true) = 3 / 2 := by rw [so _ (tg _ νt), rν]
    have := ft k _ sk νt
    rcases S.sc0 k sk with h | ⟨-, -, h⟩ | ⟨-, -, h⟩
    · linarith
    · exact absurd (c1.trans c2.symm) (h _ kk)
    · exact absurd (c3.trans c2.symm) (h _ this)
  have := S.mid k i zk ek (by
    intro h; cases h
    · exact ⟨k', by rw [rk, rk'], kk⟩
    · exact ⟨ν true, by rw [rk, rν], ft k _ sk νt⟩) (by rw [rk, ri]; norm_num) (abs_le.2 (eb i (tg i si)))
  have := S.off_of (j := i) (by grind) (by grind)
  linarith

/-- The same without an order of the two. -/
theorem s11_pair (S : Snap D s ρ σ y z Y K g ν q V lam a) (h1 : lam false = 3 / 2) (h2 : lam true = 3 / 2) (ha : a = 3 / 2) (hg : s g = false) {k k' : F} (sk : s k = false) (sk' : s k' = false) (kk : k ≠ k')
    (zk : z k = y k) (zk' : z k' = y k') (nk : |z k + ρ k| ≤ 1 / 4) (nk' : |z k' + ρ k'| ≤ 1 / 4) : False := by
  have rk : ρ k = 3 / 2 := by have := S.fst nk zk nk' kk.symm; grind
  have rk' : ρ k' = 3 / 2 := by have := S.fst nk' zk' nk kk; grind
  rcases S.inj false k k' kk with h | h
  · exact S.s11_two h1 h2 ha hg sk' h rk' rk zk' nk' nk
  · exact S.s11_two h1 h2 ha hg sk h rk rk' zk nk nk'

/-- somebody beside the nearest one was called, in the half of the leader `true` -/
theorem s11_across (S : Snap D s ρ σ y z Y K g ν q V lam a) (h1 : lam false = 3 / 2) (h2 : lam true = 3 / 2) (ha : a = 3 / 2) (hg : s g = false) : ∃ x, s x = true ∧ x ≠ ν true ∧ K x := by
  have sg := S.sg
  have so := S.so
  have gb := S.bd g
  have zg := S.zg
  have g1 := S.sc0 g hg
  have νt := S.own true
  have νf := S.own false
  have eb : ∀ i, i ≠ g → -(1 / 4) ≤ y i + ρ i ∧ y i + ρ i ≤ 1 / 4 := fun i h => by have := S.bd i; have := so i h; grind
  have rest : ∀ i, i ≠ g → z i = y i → |z i + ρ i| ≤ 1 / 4 := fun i h k => by have := eb i h; exact S.off_of (by grind) (by grind)
  have e5 : ∀ i, i ≠ g → ρ i = 5 / 2 → y i + ρ i = 0 := by
    intro i ig ri
    have := S.sc0 i; have := S.sc1 i; have := so i ig
    cases h : s i <;> grind
  have ft : ∀ i j, s i = false → s j = true → D true j < D true i := fun i j si sj => S.half true j i sj (by simp [si])
  have ff : ∀ i j, s i = false → s j = true → D false i < D false j := fun i j si sj => S.half false i j si (by simp [sj])
  have tg : ∀ i, s i = true → i ≠ g := by grind
  -- a resting follower that is not off has the colour of the leaders, if another one is not off
  have col : ∀ i j, |z i + ρ i| ≤ 1 / 4 → z i = y i → |z j + ρ j| ≤ 1 / 4 → j ≠ i → ρ i = 3 / 2 := by
    intro i j ni hi nj ji
    have := S.fst ni hi nj ji
    grind
  have ng : ρ g = 3 / 2 → |z g + ρ g| ≤ 1 / 4 := fun r => S.off_of (by grind) (by grind)
  obtain ⟨x, x', sx, sx', xx, xν, xν'⟩ := S.size true
  by_contra h
  have zx := S.call x fun k => h ⟨x, sx, xν, k⟩
  have zx' := S.call x' fun k => h ⟨x', sx', xν', k⟩
  have nx := rest x (tg x sx) zx; have nx' := rest x' (tg x' sx') zx'
  have rx := col x x' nx zx nx' xx.symm; have rx' := col x' x nx' zx' nx xx
  have F1 := S.fst nx zx nx' xx.symm; have F2 := S.fst nx' zx' nx xx
  have cf := S.inj false x x' xx
  have ct := S.inj true x x' xx
  have key : ∀ i, s i = false → ρ i = 3 / 2 → ¬ |z i + ρ i| ≤ 1 / 4 := by
    intro i si ri ni
    have := ff i x si sx; have := ff i x' si sx'
    grind
  have pend : ∀ i, s i = false → i ≠ g → z i ≠ y i := by
    intro i si ig hz
    have ni := rest i ig hz
    exact key i si (col i x ni hz nx (by grind)) ni
  have rg : ρ g = 5 / 2 := by have := key g hg; have := S.rho g; grind
  have cl : ∀ i, D false i < D false g → ρ i ≠ a := by
    have := S.why0 hg; have := ft g x hg sx; have := so x (tg x sx)
    grind
  have νg : ν false ≠ g := by
    intro νg
    obtain ⟨i, si, iν, iq⟩ : ∃ i, s i = false ∧ i ≠ ν false ∧ i ≠ q false := by have := S.size false; grind
    have ig : i ≠ g := by rw [← νg]; exact iν
    have p := pend i si ig
    have k : K i := by by_contra h; exact p (S.call _ h)
    have B := S.beside false si iν k
    have T := S.tgt i k; have := S.le i; have := eb i ig; have e := e5 i ig
    rw [νg] at B
    rcases S.rho i with r | r
    · have := B.2.1 iq; linarith
    · have := e r; exact p (by linarith)
  have both : ∀ i, s i = false → i ≠ ν false → i ≠ g → ν false ≠ g ∧ i = q false ∧ y (ν false) + ρ (ν false) = 0 := by
    intro i si iν ig
    have p := pend i si ig
    have k : K i := by by_contra h; exact p (S.call _ h)
    have B := S.beside false si iν k
    have T := S.tgt i k; have := S.le i; have := eb i ig; have e := e5 i ig; have r := S.rho i
    have k' := key i si
    have r5 : ρ (ν false) = 5 / 2 := by have := cl _ (S.first false g hg (Ne.symm νg)); have := S.rho (ν false); grind
    have e0 := e5 _ νg r5
    refine ⟨νg, ?_, e0⟩
    by_contra iq
    have := B.2.1 iq
    rcases r with r | r
    · exact k' r (S.off_of (by linarith) (by linarith))
    · have := e r; exact p (by linarith)
  obtain ⟨i, si, iν, ig⟩ : ∃ i, s i = false ∧ i ≠ ν false ∧ i ≠ g := by have := S.size false; grind
  obtain ⟨νg, iq, e0⟩ := both i si iν ig
  have k : K i := by by_contra h; exact pend i si ig (S.call _ h)
  have := S.beside false si iν k
  exact pend _ νf νg (le_antisymm (S.le _) (by have := cl _ (S.first false g hg (Ne.symm νg)); have := S.rho (ν false); grind))

/-- Somebody beside the nearest one was called, in the half of `g`. -/
theorem s11_here (S : Snap D s ρ σ y z Y K g ν q V lam a) (h1 : lam false = 3 / 2) (h2 : lam true = 3 / 2) (ha : a = 3 / 2) (hg : s g = false) : ∃ x, s x = false ∧ x ≠ ν false ∧ K x := by
  have sg := S.sg
  have so := S.so
  have gb := S.bd g
  have zg := S.zg
  have g1 := S.sc0 g hg
  have νt := S.own true
  have νf := S.own false
  have eb : ∀ i, i ≠ g → -(1 / 4) ≤ y i + ρ i ∧ y i + ρ i ≤ 1 / 4 := fun i h => by have := S.bd i; have := so i h; grind
  have rest : ∀ i, i ≠ g → z i = y i → |z i + ρ i| ≤ 1 / 4 := fun i h k => by have := eb i h; exact S.off_of (by grind) (by grind)
  have e5 : ∀ i, i ≠ g → ρ i = 5 / 2 → y i + ρ i = 0 := by
    intro i ig ri
    have := S.sc0 i; have := S.sc1 i; have := so i ig
    cases h : s i <;> grind
  have ft : ∀ i j, s i = false → s j = true → D true j < D true i := fun i j si sj => S.half true j i sj (by simp [si])
  have ff : ∀ i j, s i = false → s j = true → D false i < D false j := fun i j si sj => S.half false i j si (by simp [sj])
  have tg : ∀ i, s i = true → i ≠ g := by grind
  -- a resting follower that is not off has the colour of the leaders, if another one is not off
  have col : ∀ i j, |z i + ρ i| ≤ 1 / 4 → z i = y i → |z j + ρ j| ≤ 1 / 4 → j ≠ i → ρ i = 3 / 2 := by
    intro i j ni hi nj ji
    have := S.fst ni hi nj ji
    grind
  have pr := @s11_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S h1 h2 ha hg
  have ng : ρ g = 3 / 2 → |z g + ρ g| ≤ 1 / 4 := fun r => S.off_of (by grind) (by grind)
  obtain ⟨x, sx, xν, kx⟩ := S.s11_across h1 h2 ha hg
  have vt := (S.beside true sx xν kx).2.2.1
  have eν := eb _ (tg _ νt)
  obtain ⟨u, u', su, su', uu, uν, uν'⟩ := S.size false
  by_contra h
  have nk : ∀ i, s i = false → i ≠ ν false → ¬ K i := fun i si iν k => h ⟨i, si, iν, k⟩
  have r : ∀ i, s i = false → i ≠ ν false → i ≠ g ∨ ρ g = 3 / 2 → |z i + ρ i| ≤ 1 / 4 := by
    intro i si iν hi
    by_cases ig : i = g
    · rw [ig]; exact ng (hi.resolve_left fun h => h ig)
    · exact rest i ig (S.call _ (nk i si iν))
  by_cases B : (u ≠ g ∧ u' ≠ g) ∨ ρ g = 3 / 2
  · exact pr su su' uu (S.call _ (nk u su uν)) (S.call _ (nk u' su' uν')) (r u su uν (by grind)) (r u' su' uν' (by grind))
  · have rg : ρ g = 5 / 2 := by have := S.rho g; grind
    obtain ⟨k, sk, kν, kg, gν⟩ : ∃ k, s k = false ∧ k ≠ ν false ∧ k ≠ g ∧ g ≠ ν false := by grind
    have zk := S.call _ (nk k sk kν)
    have nK : ¬ K (ν false) := by
      intro kn
      have o1 := (S.oth g _ kn (by grind) gν).resolve_left (nk g hg gν)
      have o2 := (S.oth k _ kn (by grind) kν).resolve_left (nk k sk kν)
      have := eb k kg; have := e5 k kg; have := S.rho k
      have := S.lead _ kn true
      grind
    exact pr sk νf kν zk (S.call _ nK) (rest k kg zk) (rest _ (Ne.symm gν) (S.call _ nK))

/-- no called follower has a level below the level read by `g` -/
theorem s11_level (S : Snap D s ρ σ y z Y K g ν q V lam a) (h1 : lam false = 3 / 2) (h2 : lam true = 3 / 2) (ha : a = 3 / 2) (hg : s g = false) {i : F} (ki : K i) : 0 ≤ Y i := by
  have sg := S.sg
  have so := S.so
  have gb := S.bd g
  have zg := S.zg
  have g1 := S.sc0 g hg
  have νt := S.own true
  have νf := S.own false
  have eb : ∀ i, i ≠ g → -(1 / 4) ≤ y i + ρ i ∧ y i + ρ i ≤ 1 / 4 := fun i h => by have := S.bd i; have := so i h; grind
  have rest : ∀ i, i ≠ g → z i = y i → |z i + ρ i| ≤ 1 / 4 := fun i h k => by have := eb i h; exact S.off_of (by grind) (by grind)
  have e5 : ∀ i, i ≠ g → ρ i = 5 / 2 → y i + ρ i = 0 := by
    intro i ig ri
    have := S.sc0 i; have := S.sc1 i; have := so i ig
    cases h : s i <;> grind
  have ft : ∀ i j, s i = false → s j = true → D true j < D true i := fun i j si sj => S.half true j i sj (by simp [si])
  have ff : ∀ i j, s i = false → s j = true → D false i < D false j := fun i j si sj => S.half false i j si (by simp [sj])
  have tg : ∀ i, s i = true → i ≠ g := by grind
  -- a resting follower that is not off has the colour of the leaders, if another one is not off
  have col : ∀ i j, |z i + ρ i| ≤ 1 / 4 → z i = y i → |z j + ρ j| ≤ 1 / 4 → j ≠ i → ρ i = 3 / 2 := by
    intro i j ni hi nj ji
    have := S.fst ni hi nj ji
    grind
  by_contra hY
  obtain ⟨x, sx, xν, kx⟩ := S.s11_across h1 h2 ha hg
  obtain ⟨x', sx', xν', kx'⟩ := S.s11_here h1 h2 ha hg
  have vt := (S.beside true sx xν kx).2.2.1
  have vf := (S.beside false sx' xν' kx').2.2.1
  have eν := eb _ (tg _ νt)
  have L : ∀ h, V h ≤ Y i := by
    intro h
    rcases S.lead i ki h with h' | ⟨r, r', j, sj, i2, i3, i4⟩
    · exact h'
    · exfalso
      cases h
      · have A : ∀ j, s j = false → ρ j = 3 / 2 → y j ≤ Y i - 3 / 2 → σ j = 3 / 2 ∧ ∀ i, D false i < D false j → σ i ≠ σ j := by
          intro j sj rj hj
          have hs : σ j = 3 / 2 := by by_cases h : j = g
                                      · rw [h, sg, ha]
                                      · rw [so j h, rj]
          have := S.sc0 j sj
          grind
        exact (A j sj i3 i4).2 _ (S.first false j sj i2) ((A _ νf r r').1.trans (A j sj i3 i4).1.symm)
      · have A : ∀ j, s j = true → ρ j = 3 / 2 → y j ≤ Y i - 3 / 2 → σ j = 3 / 2 ∧ ∀ i, D true i < D true j → σ i ≠ σ j := by
          intro j sj rj hj
          have hs : σ j = 3 / 2 := by rw [so j (tg j sj), rj]
          have := S.sc1 j sj
          grind
        exact (A j sj i3 i4).2 _ (S.first true j sj i2) ((A _ νt r r').1.trans (A j sj i3 i4).1.symm)
  have Lf := L false
  have Lt := L true
  have vf' : -(3 / 2) < V false := by
    by_cases νg : ν false = g
    · rw [νg] at vf; have := S.rho g; grind
    · have := eb _ νg; linarith
  -- each leader is held by the closest follower that is seen in its colour
  have P : ∀ h, ∃ p, σ p = 3 / 2 ∧ (s p = h → y p + σ p = -(1 / 4)) ∧ (s p ≠ h → y p + σ p = 1 / 4) ∧ ∀ i, D h i < D h p → σ i ≠ σ p := by
    intro h
    rcases S.place h with h' | h' | ⟨p, p1, p2, p3⟩
    · have := L h; grind
    · exfalso; cases h <;> grind
    · refine ⟨p, ?_, p1, p2, p3⟩
      cases h <;> cases sp : s p
      · have := S.sc0 p sp; have := p1 sp; grind
      · have := S.sc1 p sp; have := p2 (by simp [sp]); grind
      · have := S.sc0 p sp; have := p2 (by simp [sp]); grind
      · have := S.sc1 p sp; have := p1 sp; grind
  have G : ∀ h, (∀ i, D h i < D h g → ρ i ≠ a) → (s g = h → y g + a = -(1 / 4)) ∧ (s g ≠ h → y g + a = 1 / 4) := by
    intro h c
    obtain ⟨p, p0, p1, p2, p3⟩ := P h
    have : p = g := by
      by_contra ne
      rcases S.inj h p g ne with h' | h'
      · exact c p h' (by rw [← so p ne, p0, ha])
      · exact p3 g h' (by rw [sg, p0, ha])
    subst this
    rw [sg] at p1 p2
    exact ⟨p1, p2⟩
  have Gf := fun c => (G false c).1 hg
  have Gt := fun c => (G true c).2 (by simp [hg])
  have w := S.why0 hg
  rw [h1, h2, ha] at w
  rcases w with ⟨w1, -, -, w2, -⟩ | ⟨w1, -, w2⟩ | ⟨w1, w2 | w2 | w2⟩
  · subst ha; exact w1 (Gf w2)
  · subst ha; exact w1 (Gt w2)
  · exact absurd w2.1 (lt_irrefl _)
  · exact absurd w2.1 (lt_irrefl _)
  · rw [sg, ha] at g1
    rcases g1 with h | ⟨-, -, h⟩ | ⟨-, -, h⟩
    · exact w1 h
    · have := w2.1 rfl fun i hi => by have := h i hi; rwa [so i (by rintro rfl; exact lt_irrefl _ hi)] at this
      linarith
    · have := w2.2 rfl fun i hi => by have := h i hi; rwa [so i (by rintro rfl; exact lt_irrefl _ hi)] at this
      linarith

/-- Both leaders of rank `1`: impossible. -/
theorem s11 (S : Snap D s ρ σ y z Y K g ν q V lam a) (h1 : lam false = 3 / 2) (h2 : lam true = 3 / 2) (ha : a = 3 / 2) (hg : s g = false) : False := by
  have sg := S.sg
  have so := S.so
  have gb := S.bd g
  have zg := S.zg
  have g1 := S.sc0 g hg
  have νt := S.own true
  have νf := S.own false
  have eb : ∀ i, i ≠ g → -(1 / 4) ≤ y i + ρ i ∧ y i + ρ i ≤ 1 / 4 := fun i h => by have := S.bd i; have := so i h; grind
  have rest : ∀ i, i ≠ g → z i = y i → |z i + ρ i| ≤ 1 / 4 := fun i h k => by have := eb i h; exact S.off_of (by grind) (by grind)
  have e5 : ∀ i, i ≠ g → ρ i = 5 / 2 → y i + ρ i = 0 := by
    intro i ig ri
    have := S.sc0 i; have := S.sc1 i; have := so i ig
    cases h : s i <;> grind
  have ft : ∀ i j, s i = false → s j = true → D true j < D true i := fun i j si sj => S.half true j i sj (by simp [si])
  have ff : ∀ i j, s i = false → s j = true → D false i < D false j := fun i j si sj => S.half false i j si (by simp [sj])
  have tg : ∀ i, s i = true → i ≠ g := by grind
  -- a resting follower that is not off has the colour of the leaders, if another one is not off
  have col : ∀ i j, |z i + ρ i| ≤ 1 / 4 → z i = y i → |z j + ρ j| ≤ 1 / 4 → j ≠ i → ρ i = 3 / 2 := by
    intro i j ni hi nj ji
    have := S.fst ni hi nj ji
    grind
  have pr := @s11_pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S h1 h2 ha hg
  have lev := fun i => @s11_level _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ S h1 h2 ha hg i
  have near : ∀ i, i ≠ g → i ≠ ν (s i) → i ≠ q (s i) ∨ ρ i = 5 / 2 → |z i + ρ i| ≤ 1 / 4 := by
    intro i ig iν hi
    by_cases k : K i
    · have := lev i k; have := S.tgt i k; have := S.le i; have := eb i ig
      rcases hi with h | h
      · have := S.wrong i k iν h; exact S.off_of (by linarith) (by linarith)
      · exact S.off_of (by linarith) (by linarith)
    · exact rest i ig (S.call _ k)
  have still' : ∀ i, i ≠ g → ρ i = 5 / 2 → z i = y i := by
    intro i ig ri
    by_cases k : K i
    · have := lev i k; have := S.tgt i k; have := e5 i ig ri; exact le_antisymm (S.le i) (by linarith)
    · exact S.call _ k
  -- so a follower of the other colour is at rest on its row, and nobody else is near his row
  have lone : ∀ i j, i ≠ g → ρ i = 5 / 2 → |z j + ρ j| ≤ 1 / 4 → j = i := by
    intro i j ig ri nj
    by_contra h
    have hz := still' i ig ri
    have := col i j (rest i ig hz) hz nj h
    linarith
  have wh : (∀ i, D false i < D false g → ρ i ≠ a) ∨ ∀ i, D true i < D true g → ρ i ≠ a := by
    have := S.why0 hg
    grind
  obtain ⟨x0, sx0, xν0, kx0⟩ := S.s11_here h1 h2 ha hg
  have T := (S.beside false sx0 xν0 kx0).2.2.2
  have l0 := lev _ kx0
  obtain ⟨r, r', sr, sr', rr, rν, rν'⟩ : ∃ r r', s r = true ∧ s r' = true ∧ r ≠ r' ∧ r ≠ ν true ∧ r' ≠ ν true := S.size true
  obtain ⟨u, u', su, su', uu, uν, uν'⟩ := S.size false
  obtain ⟨t, st, tν, tq⟩ : ∃ t, s t = true ∧ t ≠ ν true ∧ t ≠ q true := by grind
  have nt := near t (tg t st) (by rw [st]; exact tν) (.inl (by rw [st]; exact tq))
  -- this follower across has the colour of the leaders
  have rt : ρ t = 3 / 2 := by
    by_contra h
    have h5 : ρ t = 5 / 2 := by have := S.rho t; grind
    have al := fun j => lone t j (tg t st) h5
    have νg : ν false ≠ g := by
      intro νg
      obtain ⟨i, si, iν, iq⟩ : ∃ i, s i = false ∧ i ≠ ν false ∧ i ≠ q false := by grind
      have := al i (near i (by rw [← νg]; exact iν) (by rw [si]; exact iν) (.inl (by rw [si]; exact iq)))
      grind
    have r3 : ρ (ν false) = 3 / 2 := by
      by_contra h
      have h5' : ρ (ν false) = 5 / 2 := by have := S.rho (ν false); grind
      have := al _ (rest _ νg (still' _ νg h5'))
      grind
    obtain ⟨t', st', tt, tν'⟩ : ∃ t', s t' = true ∧ t' ≠ t ∧ t' ≠ ν true := by grind
    have r4 : ρ t' = 3 / 2 := by
      by_contra h
      have h5' : ρ t' = 5 / 2 := by have := S.rho t'; grind
      exact tt (al _ (rest _ (tg _ st') (still' _ (tg _ st') h5')))
    have gν : D false (ν false) < D false g := S.first false g hg (Ne.symm νg)
    rcases wh with h | h
    · exact h _ gν (by rw [r3, ha])
    · exact h _ (ft g t' hg st') (by rw [r4, ha])
  have cl : ∀ i, D false i < D false g → ρ i ≠ a := wh.resolve_right fun h => h _ (ft g t hg st) (by rw [rt, ha])
  have n5 : ∀ i, i ≠ g → s i = false → ρ i = 3 / 2 := by
    intro i ig si
    by_contra h
    have := lone i t ig (by have := S.rho i; grind) nt
    grind
  have νg : ν false = g := by
    by_contra νg
    exact cl _ (S.first false g hg (Ne.symm νg)) (by rw [n5 _ νg νf, ha])
  obtain ⟨i, si, iν, iq⟩ : ∃ i, s i = false ∧ i ≠ ν false ∧ i ≠ q false := by grind
  have ig : i ≠ g := by rw [← νg]; exact iν
  have ri := n5 i ig si
  have ni := near i ig (by rw [si]; exact iν) (.inl (by rw [si]; exact iq))
  have ei := eb i ig
  rcases S.rho g with rg | rg
  · by_cases hz : z i = y i
    · exact pr hg si (Ne.symm ig) zg hz (S.off_of (by grind) (by grind)) ni
    · have k : K i := by by_contra h; exact hz (S.call _ h)
      have := (S.beside false si iν k).2.1 iq
      have := lev i k
      have := lt_of_le_of_ne (S.le i) hz
      have h := S.sc0 i si
      have := ft i t si st
      have := so i ig; have := so t (tg t st)
      grind
  · by_cases k : K i
    · have B := S.beside false si iν k
      rw [νg] at B
      have := B.2.1 iq; have := S.le i
      grind
    · have B := S.beside false sx0 xν0 kx0
      rw [νg] at B
      have := (S.oth i x0 kx0 (by grind) (by rintro rfl; exact k kx0)).resolve_left k
      grind

/-- **The snapshot is impossible** with a follower on its way that has the colour of a leader. -/
theorem no_pending (S : Snap D s ρ σ y z Y K g ν q V lam a) {w : F} (pw : z w ≠ y w) (hw : ∃ h, ρ w = lam h) : False := by
  have key : ∀ {D : Bool → F → ℝ} {s : F → Bool} {ν q : Bool → F} {V lam : Bool → ℝ} (S : Snap D s ρ σ y z Y K g ν q V lam a), lam false = 3 / 2 → lam true = 5 / 2 → False := by
    intro D s ν q V lam S h1 h2
    rcases S.as with ha | ha <;> cases hg : s g
    · exact S.d11 h1 h2 ha hg
    · exact S.d12 h1 h2 ha hg
    · exact S.d21 h1 h2 ha hg
    · exact S.d22 h1 h2 ha hg
  have as : ∀ c, lam false = c → lam true = c → a = c := by
    intro c h1 h2
    have := S.sg
    cases hg : s g
    · have := S.why0 hg; have := S.sc0 g hg; grind
    · have := S.why1 hg; have := S.sc1 g hg; grind
  rcases S.lams false with h1 | h1 <;> rcases S.lams true with h2 | h2
  · have ha := as _ h1 h2
    cases hg : s g
    · exact S.s11 h1 h2 ha hg
    · exact S.symm.s11 h2 h1 ha (by simp [hg])
  · exact key S h1 h2
  · exact key S.symm h2 h1
  · have ha := as _ h1 h2
    have rw' : ρ w = 5 / 2 := by obtain ⟨h, e⟩ := hw; cases h <;> grind
    have fin : ∀ {D : Bool → F → ℝ} {s : F → Bool} {ν q : Bool → F} {V lam : Bool → ℝ} (S : Snap D s ρ σ y z Y K g ν q V lam a), lam false = 5 / 2 → lam true = 5 / 2 → s w = false → False := by
      intro D s ν q V lam S h1 h2 sw
      by_cases h : w = ν false
      · exact S.s22_first h1 h2 ha sw rw' pw h
      · exact S.s22_beside h1 h2 ha sw rw' pw h
    cases sw : s w
    · exact fin S h1 h2 sw
    · exact fin S.symm h2 h1 (by simp [sw])

end Snap

/-! ## 2. The nearest follower after a call of another one -/

section numbers

open SevenLastHomeInside (Signs Move Cal Flow)
open SevenLastManyStates (Roof roof_near low_on)

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {M : ℕ} {C S : Fin N → ℕ → ℝ} {ν f g j q : Fin N}
  {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ t x : ℕ} {Ξ : ℝ}

/-- **After a call of another follower the leader never goes in as far as a signal point of the nearest one.** -/
theorem shut (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hf : f ∈ H) (fν : f ≠ ν) {z' : ℝ} (h0 : s₀ ≤ x) (hc : Cal H ρ κ M C S f (y x) (P x) (v x) z') {w : ℕ} (h : x ≤ w) : w ≤ t →
    ∀ k, 1 ≤ k → k ≤ M → P w < C ν k ∧ P' w < C ν k := by
  induction w, h using Nat.le_induction with
  | base =>
    intro h1 k k1 k2
    obtain ⟨X, k', c1, c2, e1, e2, -, near, -⟩ := hc
    have e0 := near ν F.mem (F.min f hf fν)
    have h2 := F.sg.third hf c1 c2
    obtain ⟨a, a1, a2, h3⟩ := F.half x h0 h1
    have hk : SevenLooseHalves.Kept (ρ ν) a (P x) (v x) (P' x) (v' x) (y x ν) := by
      rcases h3 with ⟨h3, -⟩ | h3
      · have h4 : P x < a := by rw [e1]; exact a1 f hf fν k' c1 c2
        have h5 := h3.mark h4 (by rw [e0, e2]; linarith)
        exact ⟨h5.1, h5.2.1, h4, h5.2.2 h4⟩
      · exact h3
    exact ⟨hk.2.2.1.trans_le (a2 k k1 k2), hk.2.2.2.trans_le (a2 k k1 k2)⟩
  | succ w h ih =>
    intro h1 k k1 k2
    obtain ⟨h3, h4⟩ := ih (by omega) k k1 k2
    rcases F.lead w (by omega) h1 with ⟨⟨e1, -⟩, β, b0, b1, e3, -⟩ | ⟨⟨e1, -⟩, ⟨e3, -⟩, m⟩
    · exact ⟨by rw [e3]; exact SevenLooseHalves.mix_lt b0 b1 h3 h4, by rw [e1]; exact h4⟩
    refine ⟨by rw [e1]; exact h3, ?_⟩
    rcases m with ⟨e, -⟩ | ⟨X', g, hg, s, s', a0, a1, a0', a1', ⟨b1, b2⟩, ⟨b3, -⟩, -, -, dir⟩ | ⟨-, e, -⟩ | ⟨e, -⟩
    · rw [e]; exact h3
    · have A0 := (F.sg.nums hg).1
      by_cases gν : g = ν
      · subst gν
        rcases dir with ⟨-, h5⟩ | ⟨h5, -⟩
        · exfalso
          have h6 := (low_on F hf fν h0 hc h (by omega)).1
          have h7 := F.sg.nums hg
          rw [b2, h5] at h6
          nlinarith [mul_nonneg a0 h7.2.1.le]
        · rw [b3]; rw [b1] at h3; nlinarith
      · obtain ⟨a, a2, a3, -⟩ := F.half w (by omega) (by omega)
        have h5 := a2 g hg gν _ (F.sg.rk1 g hg) (F.sg.rkM g hg)
        rw [← (F.sg.own g hg).1] at h5
        have h6 := a3 k k1 k2
        rw [b3]; nlinarith
    · exact e.trans_lt h3
    · rw [e]; exact h3

/-- **The target of the nearest follower is at most `5/2` under the level of each call of another one.** -/
theorem top_of (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hM : M = 2) (three : ∀ j ∈ H, j ≠ ν → ∃ f ∈ H, f ≠ ν ∧ f ≠ j) (hf : f ∈ H) (fν : f ≠ ν) {z' : ℝ} (h0 : s₀ ≤ x) (h1 : x < t)
    (hc : Cal H ρ κ M C S f (y x) (P x) (v x) z') (hν : y x ν = Ξ - ρ ν) (hρ : ρ ν ≤ 5 / 2) (oth : ∀ q ∈ H, q ≠ f → y x q = Ξ ∨ y x q = Ξ - ρ q) : Ξ ≤ z t ν + 5 / 2 := by
  have same : ∀ w, x ≤ w → w ≤ t → z w ν = z x ν := by
    intro w h
    induction w, h using Nat.le_induction with
    | base => exact fun _ => rfl
    | succ w h ih =>
      intro h2
      rcases F.foll w (by omega) h2 ν F.mem with h3 | ⟨X, k, k1, k2, e1, -⟩
      · rw [h3]; exact ih (by omega)
      · exact absurd e1 (shut F hf fν h0 hc h (by omega) k k1 k2).1.ne
  rw [same t h1.le le_rfl]
  by_cases h2 : z x ν < y x ν
  swap
  · linarith
  obtain ⟨w, w1, w2, ⟨X, k, k1, k2, e1, e2, oth', -, le, land⟩, w4⟩ := F.last F.mem h0 h1.le h2
  have k3 : (k : ℝ) ≤ 2 := by rw [hM] at k2; exact_mod_cast k2
  have hz := w4 (w + 1) (by omega) (by omega)
  have R := Roof.on F three ⟨hf, fν⟩ w1 (roof_near F hM w1 (by omega) k1 k2 e1 e2 oth' le (by rw [hz]; exact land)) w2.le h1.le
  suffices Ξ ≤ X by linarith
  rcases R.2.2 with h3 | ⟨-, h3⟩
  · linarith
  · obtain ⟨q, hq, qν, qf⟩ := three f hf fν
    have h4 := (F.sg.nums hq).2.2.2
    have h5 := (h3 q hq qν).2
    have h6 := oth q hq qf
    have h7 := R.1
    obtain ⟨X₁, k', c1, c2, -, e4, -, near, -⟩ := hc
    have h8 := near ν F.mem (F.min f hf fν)
    have h9 := F.sg.third hf c1 c2
    rcases h5 with h5 | h5 <;> rcases h6 with h6 | h6 <;> linarith

end numbers

/-! ## 3. What the calls since a rest say at a later time -/

section runs

open SevenLooseCut (inA)
open SevenSeenService (halfOf mem_half below far sigD same_half)
open SevenLooseInner (Indoors)
open SevenLastHomeInside (Cal)
open SevenLastManyStates (Side Rung Pair called_level pending_call wrong_one low_on)
open SevenLooseBreak (Opn)
open SevenSpan (plc tgt)
open SevenMixed (Duo)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k p q ν ν' : Fin w.1.n} {s₀ s t u x T N J : ℕ} {B H X Y : ℝ}

/-- `f` was called between `s₀` and `t`, to a target that is not above its target at `t`. -/
def Sent (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s₀ t : ℕ) (f : Fin w.1.n) : Prop :=
  ∃ x, s₀ ≤ x ∧ x < t ∧ SevenLooseCut.Called r α c x f ∧ (tgt r α c (x + 1) f).2 ≤ (tgt r α c t f).2

/-- Two followers of rank `1`, one of them the nearest, are on their rows under `Y` or lower. -/
def Twin (r : SepERun (axesAt δ) program w.1 w.junk) (α c β : ℝ) (ν : Fin w.1.n) (s₀ t : ℕ) (Y : ℝ) : Prop :=
  rk (palette w.1.col) (w.1.col ν) = 1 ∧ (plc r α c t ν).2 ≤ Y - 3 / 2 ∧ ∃ j ∈ halfOf (plc r α c s₀) β, j ≠ ν ∧ rk (palette w.1.col) (w.1.col j) = 1 ∧ (plc r α c t j).2 ≤ Y - 3 / 2

/-- **What a call of `f` at the level `Y` says at `t`**: `q₀` is the one follower of the half that may have been sent under its row. -/
structure Level (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' ν ν' q₀ : Fin w.1.n) (s₀ t : ℕ) (f : Fin w.1.n) (Y : ℝ) : Prop where
  near : ∀ q ∈ halfOf (plc r α c s₀) b', far (plc r α c s₀) b' q < far (plc r α c s₀) b' f → (plc r α c t q).2 ≤ Y - below w.1.col q
  tgt : Y - 5 / 2 ≤ (tgt r α c t f).2
  lead' : (plc r α c t l').2 ≤ Y ∨ Twin r α c b' ν' s₀ t Y
  lead : (plc r α c t l).2 ≤ Y ∨ Twin r α c b ν s₀ t Y
  oth : ∀ q ∈ halfOf (plc r α c s₀) b', q ≠ f → Sent r α c s₀ t q ∨ (plc r α c t q).2 = Y ∨ (plc r α c t q).2 = Y - below w.1.col q
  wrong : f ≠ ν' → f ≠ q₀ → Y - below w.1.col f ≤ (SevenSpan.tgt r α c t f).2
  low : f ≠ ν' → (plc r α c t ν').2 + below w.1.col ν' - 1 / 3 ≤ (plc r α c t l').2
  top : f ≠ ν' → Y ≤ (SevenSpan.tgt r α c t ν').2 + 5 / 2

/-- **A follower that sank was called.** -/
theorem sent_of_low (D : Duo r α c e b b' l l') (S' : Side r α c b' l' ν' s₀ t) (still : tgt r α c s₀ = plc r α c s₀) (hin : ∀ v, s₀ ≤ v → v ≤ t → ∀ q ∈ halfOf (plc r α c s₀) b', Inner w.1.n (plc r α c v q).1)
    (hq : q ∈ halfOf (plc r α c s₀) b') (h0 : s₀ ≤ x) {v : ℕ} (h : x ≤ v) : v ≤ t → (plc r α c v q).2 < (plc r α c x q).2 →
      ∃ u, s₀ ≤ u ∧ u < v ∧ SevenLooseCut.Called r α c u q ∧ (tgt r α c (u + 1) q).2 ≤ (plc r α c v q).2 := by
  have F := S'.flow
  induction v, h using Nat.le_induction with
  | base => exact fun _ h => absurd h (lt_irrefl _)
  | succ v h ih =>
    intro h1 h2
    obtain ⟨f1, f2⟩ := F.fall v (by omega) h1 q hq
    by_cases h3 : (plc r α c (v + 1) q).2 = (plc r α c v q).2
    · obtain ⟨u, a1, a2, a3, a4⟩ := ih (by omega) (by rw [← h3]; exact h2)
      exact ⟨u, a1, by omega, a3, by rw [h3]; exact a4⟩
    · have h4 : (tgt r α c v q).2 < (plc r α c v q).2 := lt_of_le_of_lt f2 (lt_of_le_of_ne f1 h3)
      obtain ⟨u, a1, a2, a3, a4⟩ := pending_call D (by omega : s₀ ≤ v) still (hin v (by omega) (by omega) q hq) fun h5 => by rw [h5] at h4; exact lt_irrefl _ h4
      exact ⟨u, a1, by omega, a3, by rw [a4]; exact f2⟩

/-- **The calls of one half**: each follower of the half of `l'` that was `Sent` has a `Level`; one follower `q₀` serves for all. -/
theorem levels (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2) (tT : t ≤ T) (st : s₀ ≤ t) (S : Side r α c b l ν s₀ t) (S' : Side r α c b' l' ν' s₀ t)
    (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v) (still : tgt r α c s₀ = plc r α c s₀) :
    ∃ q₀, (∀ f ∈ halfOf (plc r α c s₀) b', Sent r α c s₀ t f → ∃ Y, Level r α c b b' l l' ν ν' q₀ s₀ t f Y) ∧
      ∀ f ∈ halfOf (plc r α c s₀) b', ¬ Sent r α c s₀ t f → tgt r α c t f = plc r α c t f := by
  have D := O.duo
  have F := S.flow
  have F' := S'.flow
  have tm₀ := SevenLoosePending.team_le D ((JK s₀ le_rfl st).all D)
  have hin : ∀ {γ}, ∀ v, s₀ ≤ v → v ≤ t → ∀ q ∈ halfOf (plc r α c s₀) γ, Inner w.1.n (plc r α c v q).1 := fun {γ} v h1 h2 q hq => by
    have tm := SevenLoosePending.team_le D ((JK v h1 h2).all D)
    exact SevenLooseHalt.inner_of tm ((same_half tm₀ tm).1 hq).1
  obtain ⟨q₀, W⟩ := wrong_one F' S'.three S'.nn
  have sunk : ∀ {q x}, q ∈ halfOf (plc r α c s₀) b' → s₀ ≤ x → x ≤ t → (plc r α c t q).2 < (plc r α c x q).2 → Sent r α c s₀ t q := fun {q x} hq h0 h1 h => by
    by_cases old : tgt r α c t q = plc r α c t q
    · obtain ⟨u, a1, a2, a3, a4⟩ := sent_of_low D S' still hin hq h0 h1 le_rfl h
      exact ⟨u, a1, a2, a3, by rw [old]; exact a4⟩
    · obtain ⟨u, a1, a2, a3, a4⟩ := pending_call D st still (hin t st le_rfl q hq) old
      exact ⟨u, a1, a2, a3, by rw [a4]⟩
  refine ⟨q₀, fun f hf ⟨x, h0, h1, hc, hz⟩ => ?_, fun f hf hs => ?_⟩
  swap
  · by_contra old
    obtain ⟨u, a1, a2, a3, a4⟩ := pending_call D st still (hin t st le_rfl f hf) old
    exact hs ⟨u, a1, a2, a3, by rw [a4]⟩
  obtain ⟨hR, Y, oth, nν, -, land, L', L⟩ := called_level O n8 card tT S S' h0 h1 JK hf hc
  have down' : ∀ {q}, q ∈ halfOf (plc r α c s₀) b' → (plc r α c t q).2 ≤ (plc r α c x q).2 := fun hq => F'.anti hq h0 h1.le le_rfl
  have down : ∀ {q}, q ∈ halfOf (plc r α c s₀) b → (plc r α c t q).2 ≤ (plc r α c x q).2 := fun hq => F.anti hq h0 h1.le le_rfl
  have r1 : ∀ {q}, rk (palette w.1.col) (w.1.col q) = 1 → below w.1.col q = 3 / 2 := fun h => by unfold below; rw [h]; norm_num
  have r52 : ∀ q, 3 / 2 ≤ below w.1.col q ∧ below w.1.col q ≤ 5 / 2 := fun q => by
    have h1 := rk_pos (mem_palette w.1.col q)
    have h2 := rk_le (palette w.1.col) (w.1.col q)
    rw [card] at h2
    unfold below
    have h3 : (1 : ℝ) ≤ rk (palette w.1.col) (w.1.col q) := by exact_mod_cast h1
    have h4 : (rk (palette w.1.col) (w.1.col q) : ℝ) ≤ 2 := by exact_mod_cast h2
    constructor <;> linarith
  refine ⟨Y, fun q hq hd => ?_, land.trans hz, ?_, ?_, fun q hq hqf => ?_, fun fν fq => ?_, fun fν => ?_, fun fν => ?_⟩
  · -- the level in `Rung` is the same, if there is a nearer one
    have fν : f ≠ ν' := by
      rintro rfl
      by_cases h : q = f
      · rw [h] at hd; exact lt_irrefl _ hd
      · exact lt_asymm hd (F'.min q hq h)
    obtain ⟨Y', k, k1, k2, e1, e2, -, near', -⟩ := id hR
    have h2 := near' ν' F'.mem (F'.min f hf fν)
    have h3 := nν fν
    have h4 := near' q hq hd
    have h5 := down' hq
    simp only at h2 h4
    linarith
  · refine L'.imp_right fun ⟨j, hj, jν, a1, a2, a3, a4⟩ => ⟨a1, ?_, j, hj, jν, a2, ?_⟩
    · have := down' F'.mem; rw [a3, r1 a1] at this; exact this
    · have := down' hj; rw [a4, r1 a2] at this; exact this
  · refine L.imp_right fun ⟨j, hj, jν, a1, a2, a3, a4⟩ => ⟨a1, ?_, j, hj, jν, a2, ?_⟩
    · have := down F.mem; rw [a3, r1 a1] at this; exact this
    · have := down hj; rw [a4, r1 a2] at this; exact this
  · rcases (down' hq).lt_or_eq with h | h
    · exact .inl (sunk hq h0 h1.le h)
    · right; rw [h]; exact oth q hq hqf
  · have := W f hf fν fq x h0 h1 hR
    have h3 := nν fν
    linarith
  · have := (low_on F' hf fν h0 hR h1.le le_rfl).1
    linarith
  · exact top_of F' card S'.three hf fν h0 h1 hR (nν fν) (r52 ν').2 oth

end runs

/-! ## 4. The leaders and the followers off their rows, from the gate of `g` -/

section views

open SevenSeenService (halfOf mem_half)
open SevenLastBadInside (Shown svc_foll)
open SevenLastFalls (Views)
open SevenMixed (sig_off Turn)

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {col c : Fin n → Fin m} {e : Fin n ≃ Fin n} {b b' β X X₀ ζ : ℝ} {g i j k p q : Fin n} {a : Fin m} {z : ℝ × ℝ}

/-- The colour in which `g` sees `j`, if it takes `a` for its own. -/
def hue (col : Fin n → Fin m) (g : Fin n) (a : Fin m) (j : Fin n) : Fin m := if j = g then a else col j

/-- The height of `j` over its row under `X`, for the colour in which `g` sees it. -/
def lift (x : Fin n → ℝ × ℝ) (col : Fin n → Fin m) (g : Fin n) (a : Fin m) (X : ℝ) (j : Fin n) : ℝ := (x j).2 - (X - (rk (palette col) (hue col g a j) + 1 / 2))

/-- **Some follower beside `g` is on its row for two readings**, if for each reading there is at most one follower off its row for each base. -/
theorem both_on (tm : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (g : Fin n) {R R' : Fin n → ℝ → Prop} {A A' : Fin n → Prop} (hR : ∀ j, j ≠ g → Foll n (x j).1 → A j → ∃ β, Base n β ∧ R j β)
    (hR' : ∀ j, j ≠ g → Foll n (x j).1 → A' j → ∃ β, Base n β ∧ R' j β) (inj : ∀ i j β, Base n β → Foll n (x i).1 → Foll n (x j).1 → i ≠ g → j ≠ g → A i → A j → R i β → R j β → i = j)
    (inj' : ∀ i j β, Base n β → Foll n (x i).1 → Foll n (x j).1 → i ≠ g → j ≠ g → A' i → A' j → R' i β → R' j β → i = j) : ∃ j, j ≠ g ∧ Foll n (x j).1 ∧ ¬ A j ∧ ¬ A' j := by
  have few : ∀ {R : Fin n → ℝ → Prop} {A : Fin n → Prop}, (∀ j, j ≠ g → Foll n (x j).1 → A j → ∃ β, Base n β ∧ R j β) →
      (∀ i j β, Base n β → Foll n (x i).1 → Foll n (x j).1 → i ≠ g → j ≠ g → A i → A j → R i β → R j β → i = j) →
      (Finset.univ.filter fun j => (j ≠ g ∧ Foll n (x j).1) ∧ A j).card ≤ 2 := by
    intro R A h1 h2
    have h3 : ∀ j, ∃ β, (j ≠ g ∧ Foll n (x j).1) ∧ A j → Base n β ∧ R j β := fun j => by
      by_cases h : (j ≠ g ∧ Foll n (x j).1) ∧ A j
      · obtain ⟨β, h4⟩ := h1 j h.1.1 h.1.2 h.2
        exact ⟨β, fun _ => h4⟩
      · exact ⟨0, fun h' => absurd h' h⟩
    choose φ hφ using h3
    refine (Finset.card_le_card_of_injOn φ (t := {half n, -half n}) (fun j hj => ?_) fun i hi j hj hij => ?_).trans Finset.card_le_two
    · have hj := (Finset.mem_filter.1 hj).2
      rcases (base_even ho).1 (hφ j hj).1 with h | h <;> simp [h]
    · have hi := (Finset.mem_filter.1 hi).2
      have hj := (Finset.mem_filter.1 hj).2
      exact h2 i j (φ i) (hφ i hi).1 hi.1.2 hj.1.2 hi.1.1 hj.1.1 hi.2 hj.2 (hφ i hi).2 (hij ▸ (hφ j hj).2)
  have f1 := few hR inj
  have f2 := few hR' inj'
  have f3 : 5 ≤ (Finset.univ.filter fun j => j ≠ g ∧ Foll n (x j).1).card := by
    have h0 := SevenRowGroups.half_pos tm.n5
    have b1 : Base n (half n) := (base_even ho).2 (.inl rfl)
    have b2 : Base n (-half n) := (base_even ho).2 (.inr rfl)
    have h1 := SevenLateSignals.half_three tm ho n8 b1
    have h2 := SevenLateSignals.half_three tm ho n8 b2
    have hd : Disjoint (halfOf x (half n)) (halfOf x (-half n)) := Finset.disjoint_left.2 fun q h3 h4 => by
      have h3 := mem_half.1 h3
      have h4 := mem_half.1 h4
      have := own_unique b1 b2 (tm.onCol h3.1) h3.2 h4.2
      linarith
    have h5 : ((halfOf x (half n) ∪ halfOf x (-half n)).erase g).card ≤ (Finset.univ.filter fun j => j ≠ g ∧ Foll n (x j).1).card := Finset.card_le_card fun q hq => by
      obtain ⟨h6, h7⟩ := Finset.mem_erase.1 hq
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, h6, ?_⟩
      rcases Finset.mem_union.1 h7 with h7 | h7 <;> exact (mem_half.1 h7).1
    have h6 := Finset.pred_card_le_card_erase (s := halfOf x (half n) ∪ halfOf x (-half n)) (a := g)
    rw [Finset.card_union_of_disjoint hd] at h6
    omega
  by_contra h
  push Not at h
  have h1 : (Finset.univ.filter fun j => j ≠ g ∧ Foll n (x j).1) ⊆ (Finset.univ.filter fun j => (j ≠ g ∧ Foll n (x j).1) ∧ A j) ∪ (Finset.univ.filter fun j => (j ≠ g ∧ Foll n (x j).1) ∧ A' j) := fun j hj => by
    have hj := (Finset.mem_filter.1 hj).2
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h2 : A j
    · exact .inl ⟨Finset.mem_univ _, hj, h2⟩
    · exact .inr ⟨Finset.mem_univ _, hj, h j hj.1 hj.2 h2⟩
  have h2 := (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
  omega

/-- The closest follower of a colour to a base is one only. -/
theorem closest_one (tm : Team x col e) (ho : ¬ Odd n) (hβ : Base n β) (hi : Foll n (x i).1) (hj : Foll n (x j).1) (h : |(x i).1 - β| ≤ |(x j).1 - β|) (h' : |(x j).1 - β| ≤ |(x i).1 - β|) : i = j :=
  tm.foll_inj hi hj (dist_one ho hβ (tm.onCol hi) (tm.onCol hj) (le_antisymm h h'))

/-- **`g` cannot read two levels or two colours.** -/
theorem reads_one {a' : Fin m} {X' : ℝ} (tm : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (V' : Views col x g a' X') (V : Views col x g a X) : a' = a ∧ X' = X := by
  have key : ∀ {a : Fin m} {X : ℝ}, Views col x g a X → (∀ j, j ≠ g → Foll n (x j).1 → gap col x X j ≠ 0 → ∃ β, Base n β ∧ ∃ p, Leads x β p ∧ col p = col j ∧
      ∀ k, k ≠ g → Foll n (x k).1 → col k = col j → |(x j).1 - β| ≤ |(x k).1 - β|) := fun V j jg hj h => by
    obtain ⟨β, p, hp, hpc, -, hk, -⟩ := (V.others j jg hj).2 h
    exact ⟨β, hp.1, p, hp, hpc, hk⟩
  have inj : ∀ i j β, Base n β → Foll n (x i).1 → Foll n (x j).1 → i ≠ g → j ≠ g → (∃ p, Leads x β p ∧ col p = col i ∧ ∀ k, k ≠ g → Foll n (x k).1 → col k = col i → |(x i).1 - β| ≤ |(x k).1 - β|) →
      (∃ p, Leads x β p ∧ col p = col j ∧ ∀ k, k ≠ g → Foll n (x k).1 → col k = col j → |(x j).1 - β| ≤ |(x k).1 - β|) → i = j := fun i j β hβ hi hj ig jg ⟨p, hp, hpc, h1⟩ ⟨p', hp', hpc', h2⟩ => by
    obtain rfl := tm.lead_one hp hp'
    exact closest_one tm ho hβ hi hj (h1 j jg hj (hpc'.symm.trans hpc)) (h2 i ig hi (hpc.symm.trans hpc'))
  obtain ⟨j, -, -, h1, h2⟩ := both_on tm ho n8 g (key V') (key V) (fun i j β h1 h2 h3 h4 h5 _ _ => inj i j β h1 h2 h3 h4 h5) fun i j β h1 h2 h3 h4 h5 _ _ => inj i j β h1 h2 h3 h4 h5
  have h1 := not_not.1 h1
  have h2 := not_not.1 h2
  unfold gap rowOf row at h1 h2
  obtain rfl : X' = X := by linarith
  refine ⟨rk_eq_of_mem V'.mem V.mem ?_, rfl⟩
  obtain ⟨h3, h4⟩ := abs_le.1 V'.own.1
  obtain ⟨h5, h6⟩ := abs_le.1 V.own.1
  unfold row at h3 h4 h5 h6
  have a1 : (rk (palette col) a' : ℝ) < rk (palette col) a + 1 := by linarith
  have a2 : (rk (palette col) a : ℝ) < rk (palette col) a' + 1 := by linarith
  have a1 : rk (palette col) a' < rk (palette col) a + 1 := by exact_mod_cast a1
  have a2 : rk (palette col) a < rk (palette col) a' + 1 := by exact_mod_cast a2
  omega

/-- **What the open gate of `g` says about what `g` reads**, two colours, leaders on their base columns, every even `n ≥ 8`: the followers that `g` sees off their rows have one colour; each leader is at the level `X`, or on
a row or lower, or some follower that is the closest of its colour gives it a full last signal; or all followers have the colour `a` for `g` and are on their rows. -/
theorem gate_reads (tm : Team x col e) (ho : ¬ Odd n) (n8 : 8 ≤ n) (card : (palette col).card = 2) (home : ∀ β p, Leads x β p → (x p).1 = β) (hg : Foll n (x g).1) (hc : ∀ j, c j ∈ palette col)
    (hcf : ∀ q, q ≠ g → Foll n (x q).1 → c q = col q) (hG : InService n (palette col) (Shown x c (x g).2) X₀ ∨ InFinal n (palette col) (Shown x c (x g).2) X₀) (V : Views col x g a X) :
    (∀ i j, Foll n (x i).1 → Foll n (x j).1 → lift x col g a X i ≠ 0 → lift x col g a X j ≠ 0 → hue col g a i = hue col g a j) ∧
      ∀ β p, Leads x β p → (x p).2 = X ∨ (x p).2 ≤ X - 3 / 2 ∨ (∃ k, Foll n (x k).1 ∧ (Own β (x k).1 → lift x col g a X k = -(1 / 4)) ∧ (¬ Own β (x k).1 → lift x col g a X k = 1 / 4) ∧
          ∀ j, Foll n (x j).1 → |(x j).1 - β| < |(x k).1 - β| → hue col g a j ≠ hue col g a k) ∨
        ((∀ j, Foll n (x j).1 → j ≠ g → col j = a) ∧ ∀ j, Foll n (x j).1 → lift x col g a X j = 0) := by
  have hr : ∀ {d}, d ∈ palette col → (rk (palette col) d : ℝ) = 1 ∨ (rk (palette col) d : ℝ) = 2 := fun {d} hd => by
    have h1 := rk_pos hd
    have h2 := rk_le (palette col) d
    rw [card] at h2
    have : rk (palette col) d = 1 ∨ rk (palette col) d = 2 := by omega
    rcases this with h | h <;> rw [h] <;> norm_num
  have hrc : ∀ j, (rk (palette col) (col j) : ℝ) = 1 ∨ (rk (palette col) (col j) : ℝ) = 2 := fun j => hr (mem_palette _ _)
  have ra := hr V.mem
  have hs : ∀ {j}, j ≠ g → hue col g a j = col j := fun h => ite_eq_right h
  have hsg : hue col g a g = a := ite_eq_left rfl
  have far : ∀ {γ q k}, Leads x γ q → Foll n (x k).1 → Own γ (x k).1 → ∀ {Z}, (x q).1 ≠ (sig n (palette col).card γ Z (x k).1 (rk (palette col) (c k))).1 := fun {γ q k} hq hk hko {Z} h =>
    sig_off hq.1 (tm.onCol hk) hko hk (rk_pos (hc _)) (rk_le (palette col) _) (h.symm.trans (home _ _ hq))
  have reach : ∀ {β p}, Leads x β p → Reach n (palette col) (Shown x c (x g).2) β X₀ ((x p).1, (x p).2 - (x g).2) → (x p).2 = X₀ + (x g).2 := fun {β p} hp h => by
    rcases h with h | ⟨q, hq, hqf, hqo, ⟨s, -, -, e1, e2⟩, -⟩
    · have : (x p).2 - (x g).2 = X₀ := congrArg Prod.snd h
      linarith
    · obtain ⟨j, rfl⟩ := Shown.ex hq
      have e1 : (x p).1 - β = s * ((sig n (palette col).card β X₀ (x j).1 (rk (palette col) (c j))).1 - β) := e1
      have e2 : (x p).2 - (x g).2 - X₀ = s * ((sigOf n (palette col) β X₀ (((x j).1, (x j).2 - (x g).2), c j)).2 - X₀) := e2
      have s0 : s = 0 := by
        rw [home β p hp, sub_self] at e1
        exact (mul_eq_zero.1 e1.symm).resolve_right fun h => far hp hqf hqo (Z := X₀) (by rw [home β p hp]; linarith)
      rw [s0, zero_mul] at e2; linarith
  -- the followers off their rows in the view of `g`
  let R : Fin n → ℝ → Prop := fun j β => ∃ p, Leads x β p ∧ col p = col j ∧ ∀ k, k ≠ g → Foll n (x k).1 → col k = col j → |(x j).1 - β| ≤ |(x k).1 - β|
  let A : Fin n → Prop := fun j => gap col x X j ≠ 0
  have hR : ∀ j, j ≠ g → Foll n (x j).1 → A j → ∃ β, Base n β ∧ R j β := fun j jg hj h => by
    obtain ⟨β, p, hp, hpc, -, hk, -⟩ := (V.others j jg hj).2 h
    exact ⟨β, hp.1, p, hp, hpc, hk⟩
  have inj : ∀ i j β, Base n β → Foll n (x i).1 → Foll n (x j).1 → i ≠ g → j ≠ g → A i → A j → R i β → R j β → i = j := fun i j β hβ hi hj ig jg _ _ ⟨p, hp, hpc, h1⟩ ⟨p', hp', hpc', h2⟩ => by
    obtain rfl := tm.lead_one hp hp'
    exact closest_one tm ho hβ hi hj (h1 j jg hj (hpc'.symm.trans hpc)) (h2 i ig hi (hpc.symm.trans hpc'))
  have gapE : ∀ j, gap col x X j = (x j).2 - (X - (rk (palette col) (col j) + 1 / 2)) := fun j => rfl
  have hgap : ∀ {j}, j ≠ g → lift x col g a X j = gap col x X j := fun h => by unfold lift; rw [hs h, gapE]
  rcases hG with hI | hF
  · -- a service: all followers beside `g` are on their rows
    obtain ⟨j₀, jg, hj, h0, -⟩ := both_on tm ho n8 g hR hR inj inj
    have h0 : gap col x X j₀ = 0 := not_not.1 h0
    rw [gapE] at h0
    have ht : ∀ {j}, j ≠ g → Foll n (x j).1 → (x j).2 = X₀ + (x g).2 ∨ (x j).2 = X₀ + (x g).2 - (rk (palette col) (col j) + 1 / 2) := fun {j} jg hj => by
      rcases svc_foll (hcf j jg hj) hj hI with h | h | ⟨γ, q, hq, hqo, h, -⟩
      · exact .inl h
      · exact .inr h
      · exact absurd (by rw [hcf j jg hj]; exact congrArg Prod.fst h) (far hq hj hqo (Z := X₀ + (x g).2))
    have all : ∀ {j}, j ≠ g → Foll n (x j).1 → gap col x X j = 0 := fun {j} jg' hj' => by
      obtain ⟨h1, h2⟩ := abs_le.1 (V.others j jg' hj').1
      rw [gapE] at h1 h2 ⊢
      rcases ht jg hj with h3 | h3 <;> rcases ht jg' hj' with h4 | h4 <;> rcases hrc j₀ with h5 | h5 <;> rcases hrc j with h6 | h6 <;> linarith
    refine ⟨fun i j hi hj' h1 h2 => ?_, fun β p hp => ?_⟩
    · have ig : i = g := by by_contra h; exact h1 (by rw [hgap h]; exact all h hi)
      have jg : j = g := by by_contra h; exact h2 (by rw [hgap h]; exact all h hj')
      rw [ig, jg]
    · have := reach hp (hI.2.2 β hp.1 _ (Shown.mem p) hp.2)
      rcases ht jg hj with h3 | h3
      · right; left
        rcases hrc j₀ with h5 | h5 <;> rw [h5] at h0 <;> linarith
      · left; linarith
  · -- the final phase: the level is `X`, and `g` is shown with the colour `a`
    have offE : ∀ j, off (palette col) X₀ (((x j).1, (x j).2 - (x g).2), c j) = (x j).2 - (X₀ + (x g).2 - (rk (palette col) (c j) + 1 / 2)) := fun j => by
      unfold off row; simp only; ring
    let R' : Fin n → ℝ → Prop := fun j β => ∀ k, Foll n (x k).1 → c k = c j → |(x j).1 - β| ≤ |(x k).1 - β|
    let A' : Fin n → Prop := fun j => off (palette col) X₀ (((x j).1, (x j).2 - (x g).2), c j) ≠ 0
    have hR' : ∀ j, j ≠ g → Foll n (x j).1 → A' j → ∃ β, Base n β ∧ R' j β := fun j _ hj h => by
      obtain ⟨β, -, -, -, -, hC⟩ := ((hF.1 _ (Shown.mem j) hj).2 h).2.1
      exact ⟨β, hC.1, fun k hk hkc => hC.2.1 _ (Shown.mem k) hk hkc⟩
    have inj' : ∀ i j β, Base n β → Foll n (x i).1 → Foll n (x j).1 → i ≠ g → j ≠ g → A' i → A' j → R' i β → R' j β → i = j := fun i j β hβ hi hj _ _ hi' hj' h1 h2 => by
      have h3 : c j = c i := ((hF.1 _ (Shown.mem i) hi).2 hi').1 _ (Shown.mem j) hj hj'
      exact closest_one tm ho hβ hi hj (h1 j hj h3) (h2 i hi h3.symm)
    obtain ⟨j₀, jg, hj, h0, h0'⟩ := both_on tm ho n8 g hR hR' inj inj'
    have h0 : gap col x X j₀ = 0 := not_not.1 h0
    have h0' : off (palette col) X₀ (((x j₀).1, (x j₀).2 - (x g).2), c j₀) = 0 := not_not.1 h0'
    rw [gapE] at h0
    rw [offE, hcf j₀ jg hj] at h0'
    have eX : X₀ + (x g).2 = X := by linarith
    have cg : c g = a := by
      refine rk_eq_of_mem (hc g) V.mem ?_
      have h1 := (hF.1 _ (Shown.mem g) hg).1
      rw [offE, eX] at h1
      obtain ⟨h1, h2⟩ := abs_le.1 h1
      obtain ⟨h3, h4⟩ := abs_le.1 V.own.1
      unfold row at h3 h4
      have : (rk (palette col) (c g) : ℝ) = rk (palette col) a := by
        rcases hr (hc g) with h5 | h5 <;> rcases ra with h6 | h6 <;> rw [h5] at h1 h2 ⊢ <;> rw [h6] at h3 h4 ⊢ <;> linarith
      exact_mod_cast this
    have ch : ∀ {j}, Foll n (x j).1 → c j = hue col g a j := fun {j} hj => by
      by_cases h : j = g
      · rw [h, hsg, cg]
      · rw [hs h, hcf j h hj]
    have liftE : ∀ {j}, Foll n (x j).1 → off (palette col) X₀ (((x j).1, (x j).2 - (x g).2), c j) = lift x col g a X j := fun {j} hj => by
      rw [offE, eX, ch hj]; rfl
    refine ⟨fun i j hi hj h1 h2 => ?_, fun β p hp => ?_⟩
    · rw [← ch hi, ← ch hj]
      exact ((hF.1 _ (Shown.mem j) hj).2 (by rw [liftE hj]; exact h2)).1 _ (Shown.mem i) hi (by rw [liftE hi]; exact h1)
    · rcases hF.2 β hp.1 _ (Shown.mem p) hp.2 with h | h | ⟨-, -, -, q, hq, hqf, hqc, hC, hq4⟩ | ⟨hall, h | h⟩
      · right; left
        have h4 : (x p).2 - (x g).2 = X₀ - (rk (palette col) (c p) + 1 / 2) := h.2.2
        rcases hr (hc p) with h5 | h5 <;> rw [h5] at h4 <;> linarith
      · left
        have : (x p).2 - (x g).2 = X₀ := congrArg Prod.snd h
        linarith
      · right; right; left
        obtain ⟨k, rfl⟩ := Shown.ex hq
        have h4 := hC.2.2
        rw [liftE hqf] at h4 hq4
        refine ⟨k, hqf, fun ho => ?_, fun ho => ?_, fun j hj hlt h5 => ?_⟩
        · rcases h4 with ⟨h4, -⟩ | ⟨-, h5⟩
          · rw [abs_of_neg h4] at hq4; linarith
          · exact absurd ho h5
        · rcases h4 with ⟨-, h5⟩ | ⟨h4, -⟩
          · exact absurd h5 ho
          · rw [abs_of_pos h4] at hq4; exact hq4
        · exact absurd (hC.2.1 _ (Shown.mem j) hj (by show c j = c k; rw [ch hj, ch hqf, h5])) (not_le.2 hlt)
      · left; rw [reach hp h, eX]
      · right; right; right
        have two : ∀ d ∈ palette col, d ≠ c p → d = a := fun d hd hdp => by
          have hap : a ≠ c p := fun h' => h.1 _ (Shown.mem g) hg (by show c g = c p; rw [cg, h'])
          have h1 : ({a, c p} : Finset (Fin m)) ⊆ palette col := by
            intro d hd
            rcases Finset.mem_insert.1 hd with rfl | hd
            · exact V.mem
            · rw [Finset.mem_singleton.1 hd]; exact hc p
          rw [← Finset.eq_of_subset_of_card_le h1 (by rw [card, Finset.card_pair hap])] at hd
          simpa [hdp] using hd
        refine ⟨fun j hj jg => two _ (mem_palette _ _) fun h' => h.1 _ (Shown.mem j) hj (by show c j = c p; rw [hcf j jg hj, h']), fun j hj => ?_⟩
        have h4 : (x j).2 - (x g).2 = X₀ - (rk (palette col) (c j) + 1 / 2) := hall _ (Shown.mem j) hj
        rw [← liftE hj, offE]; linarith

end views

/-! ## 5. The snapshot at a last step -/

section state

open SevenLooseCut (inA)
open SevenSeenService (halfOf mem_half below far sigD same_half)
open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLastFalls (Views)
open SevenLastBadInside (gate)
open SevenLastTwoOld (offRows mem_off)
open SevenLastSixBelow (Between)
open SevenLastManyPlaces (C1)
open SevenLastManyStates (Side)
open SevenLooseBreak (Opn Low)
open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenRowGroups (offs_base)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k p q ν ν' : Fin w.1.n} {s₀ s t u x T N J : ℕ} {B H X : ℝ} {a : Fin w.1.m}

set_option maxHeartbeats 1600000 in
/-- **A pending follower with the colour of a leader is impossible** at the first last step `t` after a rest at `s₀`, in case C1. -/
theorem no_leader_hue (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (card : (palette w.1.col).card = 2) (tT : t ≤ T) (st : s₀ ≤ t) (S : Side r α c b l ν s₀ t) (S' : Side r α c b' l' ν' s₀ t)
    (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v) (still : tgt r α c s₀ = plc r α c s₀) (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β)
    (sink : SevenLoosePending.AllSink r α c t) (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g a X) (c1 : C1 r α c X t)
    (mid : ∀ u, Inner w.1.n (plc r α c t u).1 → Between w.1.col (plc r α c t) u → tgt r α c t u = plc r α c t u → gap w.1.col (plc r α c t) X u = 0 →
      ∀ i, Inner w.1.n (plc r α c t i).1 → w.1.col i ≠ w.1.col u → |gap w.1.col (plc r α c t) X i| ≤ 1 / 4 → 1 / 4 < |(tgt r α c t i).2 - rowOf w.1.col X i|)
    (hi : Inner w.1.n (plc r α c t i).1) (old : tgt r α c t i ≠ plc r α c t i) (hp : Leads (plc r α c t) β p) (hc : w.1.col i = w.1.col p) : False := by
  have D := O.duo
  have F := S.flow
  have F' := S'.flow
  have ho := D.even
  have hn := D.n5
  have tm₀ := SevenLoosePending.team_le D ((JK s₀ le_rfl st).all D)
  have tm := SevenLoosePending.team_le D ((JK t st le_rfl).all D)
  have hgi := call.1
  obtain ⟨eg, -, hT⟩ := D.look call.2.1
  have hne : (tgt r α c (t + 1) g).2 ≠ (plc r α c t g).2 := fun h => call.2.2 (Prod.ext (by
    have hcy : Settle.Cells (tgt r α c (t + 1)) e := fun j => ((D.stay (t + 1)).2 j).2
    exact (Settle.inner_at hn hcy (Settle.same_inner hn (D.cells t) hcy hgi)).trans (Settle.inner_at hn (D.cells t) hgi).symm) h)
  have inn : ∀ {q}, Foll w.1.n (plc r α c t q).1 → Inner w.1.n (plc r α c t q).1 := fun h => SevenLooseHalt.inner_of tm h
  have hh : ∀ {γ q}, q ∈ halfOf (plc r α c s₀) γ ↔ Foll w.1.n (plc r α c t q).1 ∧ Own γ (plc r α c t q).1 := same_half tm₀ tm
  have hfar : ∀ {γ q}, Inner w.1.n (plc r α c t q).1 → far (plc r α c s₀) γ q = |(plc r α c t q).1 - γ| := fun h => by unfold far; rw [D.column s₀ h]
  -- both halves
  let bs : Bool → ℝ := fun h => cond h b' b
  let ld : Bool → Fin w.1.n := fun h => cond h l' l
  let nu : Bool → Fin w.1.n := fun h => cond h ν' ν
  have hL : ∀ h, Leads (plc r α c t) (bs h) (ld h) := fun h => by cases h; exacts [D.lead t, D.lead' t]
  have hL' : ∀ {β p}, Leads (plc r α c t) β p → ∃ h, β = bs h ∧ p = ld h := fun {β p} hp => by
    rcases D.third hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨false, h1, h2⟩
    · exact ⟨true, h1, h2⟩
  have bne : ∀ {h h'}, h ≠ h' → bs h ≠ bs h' := fun {h h'} hne => by
    cases h <;> cases h' <;> first | exact absurd rfl hne | exact D.ne | exact D.ne.symm
  obtain ⟨q₁, lv, rs⟩ := levels O.symm n8 card tT st S' S (fun v h1 h2 => (JK v h1 h2).symm) still
  obtain ⟨q₂, lv', rs'⟩ := levels O n8 card tT st S S' JK still
  -- the rows
  have hr : ∀ {d}, d ∈ palette w.1.col → (rk (palette w.1.col) d : ℝ) + 1 / 2 = 3 / 2 ∨ (rk (palette w.1.col) d : ℝ) + 1 / 2 = 5 / 2 := fun {d} hd => by
    have h1 := rk_pos hd
    have h2 := rk_le (palette w.1.col) d
    rw [card] at h2
    have : rk (palette w.1.col) d = 1 ∨ rk (palette w.1.col) d = 2 := by omega
    rcases this with h | h <;> rw [h] <;> norm_num
  have hcol : ∀ {d d'}, d ∈ palette w.1.col → d' ∈ palette w.1.col → ((rk (palette w.1.col) d : ℝ) + 1 / 2 = rk (palette w.1.col) d' + 1 / 2 ↔ d = d') := fun hd hd' =>
    ⟨fun h => rk_eq_of_mem hd hd' (by have : (rk (palette w.1.col) _ : ℝ) = rk (palette w.1.col) _ := add_right_cancel h
                                      exact_mod_cast this), fun h => by rw [h]⟩
  have mp := mem_palette w.1.col
  have mh : ∀ j, hue w.1.col g a j ∈ palette w.1.col := fun j => by unfold hue; split_ifs; exacts [V.mem, mp j]
  -- the reading and the gate of `g`
  obtain ⟨d, hd, hdf, X₀, hG⟩ := (gate tm (O.no_wait tT) (SevenLooseOver.no_home ((JK t st le_rfl).all D) ho hn) hgi.foll hT).resolve_left fun h => hne (congrArg Prod.snd h)
  obtain ⟨one, place⟩ := gate_reads tm ho n8 card home hgi.foll hd hdf hG V
  -- the followers, with their halves
  let G := {j : Fin w.1.n // Inner w.1.n (plc r α c t j).1}
  let sd : G → Bool := fun j => if Own b (plc r α c t j.1).1 then false else true
  have hs : ∀ (j : G) h, sd j = h ↔ Own (bs h) (plc r α c t j.1).1 := fun j h => by
    by_cases h1 : Own b (plc r α c t j.1).1
    · have h2 : ¬ Own b' (plc r α c t j.1).1 := fun h2 => D.ne (own_unique (D.lead t).1 (D.lead' t).1 (tm.onCol j.2.foll) h1 h2)
      cases h <;> simp [sd, bs, h1, h2]
    · have h2 : Own b' (plc r α c t j.1).1 := by
        by_contra h2
        exact D.ne (not_own_one (D.lead t).1 (D.lead' t).1 h1 h2)
      cases h <;> simp [sd, bs, h1, h2]
  have hH : ∀ {j : G} {h}, sd j = h → j.1 ∈ halfOf (plc r α c s₀) (bs h) := fun {j h} h1 => hh.2 ⟨j.2.foll, (hs j h).1 h1⟩
  have hI : ∀ {q γ}, q ∈ halfOf (plc r α c s₀) γ → Inner w.1.n (plc r α c t q).1 := fun h => inn (hh.1 h).1
  have nm : ∀ h, nu h ∈ halfOf (plc r α c s₀) (bs h) := fun h => by cases h; exacts [F.mem, F'.mem]
  let nG : Bool → G := fun h => ⟨nu h, hI (nm h)⟩
  let qf : Bool → Fin w.1.n := fun h => cond h q₂ q₁
  let qG : Bool → G := fun h => if h1 : Inner w.1.n (plc r α c t (qf h)).1 then ⟨qf h, h1⟩ else nG h
  let L : Bool → Fin w.1.n → ℝ → Prop := fun h f Y => (∀ q ∈ halfOf (plc r α c s₀) (bs h), far (plc r α c s₀) (bs h) q < far (plc r α c s₀) (bs h) f → (plc r α c t q).2 ≤ Y - below w.1.col q) ∧
    Y - 5 / 2 ≤ (tgt r α c t f).2 ∧ (∀ h', (plc r α c t (ld h')).2 ≤ Y ∨ Twin r α c (bs h') (nu h') s₀ t Y) ∧
    (∀ q ∈ halfOf (plc r α c s₀) (bs h), q ≠ f → Sent r α c s₀ t q ∨ (plc r α c t q).2 = Y ∨ (plc r α c t q).2 = Y - below w.1.col q) ∧
    (f ≠ nu h → (f ≠ qf h → Y - below w.1.col f ≤ (tgt r α c t f).2) ∧ (plc r α c t (nu h)).2 + below w.1.col (nu h) - 1 / 3 ≤ (plc r α c t (ld h)).2 ∧ Y ≤ (tgt r α c t (nu h)).2 + 5 / 2)
  have hY : ∀ j : G, ∃ Y, Sent r α c s₀ t j.1 → L (sd j) j.1 Y := fun j => by
    by_cases h : Sent r α c s₀ t j.1
    · have h1 := hH (j := j) rfl
      cases h2 : sd j <;> rw [h2] at h1
      · obtain ⟨Y, hl⟩ := lv j.1 h1 h
        exact ⟨Y, fun _ => ⟨hl.near, hl.tgt, fun h' => by cases h'; exacts [hl.lead', hl.lead], hl.oth, fun h3 => ⟨hl.wrong h3, hl.low h3, hl.top h3⟩⟩⟩
      · obtain ⟨Y, hl⟩ := lv' j.1 h1 h
        exact ⟨Y, fun _ => ⟨hl.near, hl.tgt, fun h' => by cases h'; exacts [hl.lead, hl.lead'], hl.oth, fun h3 => ⟨hl.wrong h3, hl.low h3, hl.top h3⟩⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose Y hY using hY
  have rest : ∀ j : G, ¬ Sent r α c s₀ t j.1 → tgt r α c t j.1 = plc r α c t j.1 := fun j h => by
    have h1 := hH (j := j) rfl
    cases h2 : sd j <;> rw [h2] at h1
    · exact rs j.1 h1 h
    · exact rs' j.1 h1 h
  have ne1 : ∀ {j k : G}, j ≠ k → j.1 ≠ k.1 := fun h h' => h (Subtype.ext h')
  have hB : ∀ h, Base w.1.n (bs h) := fun h => (hL h).1
  have hbel : ∀ j, below w.1.col j = rk (palette w.1.col) (w.1.col j) + 1 / 2 := fun j => rfl
  let σ' : G → ℝ := fun j => rk (palette w.1.col) (hue w.1.col g a j.1) + 1 / 2
  have snap : Snap (F := G) (fun h j => |(plc r α c t j.1).1 - bs h|) sd (fun j => rk (palette w.1.col) (w.1.col j.1) + 1 / 2) (fun j => rk (palette w.1.col) (hue w.1.col g a j.1) + 1 / 2)
      (fun j => (plc r α c t j.1).2 - X) (fun j => (tgt r α c t j.1).2 - X) (fun j => Y j - X) (fun j => Sent r α c s₀ t j.1) ⟨g, hgi⟩ nG qG (fun h => (plc r α c t (ld h)).2 - X)
      (fun h => rk (palette w.1.col) (w.1.col (ld h)) + 1 / 2) (rk (palette w.1.col) a + 1 / 2) := by
    constructor
    case rho => exact fun j => hr (mp _)
    case lams => exact fun h => hr (mp _)
    case as => exact hr V.mem
    case inj =>
      intro h i j ij
      refine lt_or_gt_of_ne fun h1 => ij (Subtype.ext ?_)
      exact closest_one tm ho (hB h) i.2.foll j.2.foll h1.le h1.ge
    case rev =>
      intro h i j h1
      obtain ⟨u1, u2⟩ := abs_le.1 (onCol_abs (tm.onCol i.2.foll))
      obtain ⟨u3, u4⟩ := abs_le.1 (onCol_abs (tm.onCol j.2.foll))
      have h2 := bne (h := h) (h' := !h) (by cases h <;> decide)
      rcases (base_even ho).1 (hB h) with h3 | h3 <;> rcases (base_even ho).1 (hB (!h)) with h4 | h4
      · exact absurd (h3.trans h4.symm) h2
      · rw [h3, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)] at h1
        rw [h4, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [h3, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h1
        rw [h4, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      · exact absurd (h3.trans h4.symm) h2
    case half =>
      intro h i j h1 h2
      by_contra h3
      have h4 : sd j = !h := by revert h2; cases sd j <;> cases h <;> simp
      exact SevenLastHomeInside.closer tm ho (hB (!h)) (hB h) (bne (by cases h <;> decide)) ⟨j.2, (hs j _).1 h4⟩ ⟨i.2, (hs i h).1 h1⟩ (not_lt.1 h3)
    case own => exact fun h => (hs _ h).2 (hh.1 (nm h)).2
    case first =>
      intro h i h1 h2
      have h3 := hH h1
      have h4 := ne1 h2
      rw [← hfar i.2, ← hfar (nG h).2]
      cases h
      · exact F.min i.1 h3 h4
      · exact F'.min i.1 h3 h4
    case size =>
      intro h
      have key : ∃ i ∈ halfOf (plc r α c s₀) (bs h), ∃ j ∈ halfOf (plc r α c s₀) (bs h), i ≠ j ∧ i ≠ nu h ∧ j ≠ nu h := by
        cases h
        · obtain ⟨i, h1, h2⟩ := S.ex
          obtain ⟨j, h3, h4, h5⟩ := S.three i h1 h2
          exact ⟨i, h1, j, h3, h5.symm, h2, h4⟩
        · obtain ⟨i, h1, h2⟩ := S'.ex
          obtain ⟨j, h3, h4, h5⟩ := S'.three i h1 h2
          exact ⟨i, h1, j, h3, h5.symm, h2, h4⟩
      obtain ⟨i, h1, j, h2, ij, h3, h4⟩ := key
      exact ⟨⟨i, hI h1⟩, ⟨j, hI h2⟩, (hs _ h).2 (hh.1 h1).2, (hs _ h).2 (hh.1 h2).2, fun h' => ij (congrArg Subtype.val h'), fun h' => h3 (congrArg Subtype.val h'), fun h' => h4 (congrArg Subtype.val h')⟩
    case le => exact fun j => by have := sink j.1 j.2; linarith
    case zg => rw [eg]
    case sg => simp [hue]
    case so => intro j hj; simp only [hue]; rw [ite_eq_right (ne1 hj)]
    case view =>
      intro j
      have hq : ∀ i : G, σ' i = σ' j → hue w.1.col g a i.1 = hue w.1.col g a j.1 := fun i h => (hcol (mh _) (mh _)).1 h
      by_cases jg : j.1 = g
      · have hj : hue w.1.col g a j.1 = a := by simp [hue, jg]
        have e1 : (plc r α c t j.1).2 - X + (rk (palette w.1.col) (hue w.1.col g a j.1) + 1 / 2) = (plc r α c t g).2 - row X (rk (palette w.1.col) a) := by rw [hj, jg]; unfold row; ring
        rw [e1]
        refine ⟨V.own.1, or_iff_not_imp_left.2 fun h => ?_⟩
        obtain ⟨β, p, hp, hpc, tw, hk⟩ := V.own.2 h
        obtain ⟨h, rfl, rfl⟩ := hL' hp
        refine ⟨h, by rw [hpc, hj], fun h1 => ?_, fun h1 => ?_, fun i h1 h2 => ?_⟩
        · have := (hs j h).1 h1; rw [jg] at this
          exact (tw.resolve_right fun h2 => h2.2 this).1
        · have := fun h2 => h1 ((hs j h).2 h2); rw [jg] at this
          exact (tw.resolve_left fun h2 => this h2.2).1
        · have h3 := hq i h2
          rw [hj] at h3
          have ig : i.1 ≠ g := fun h4 => by rw [h4, jg] at h1; exact lt_irrefl _ h1
          have := hk i.1 ig i.2.foll (by simpa [hue, ig] using h3)
          rw [jg] at h1
          exact absurd h1 (not_lt.2 this)
      · have hj : hue w.1.col g a j.1 = w.1.col j.1 := by simp [hue, jg]
        have e1 : (plc r α c t j.1).2 - X + (rk (palette w.1.col) (hue w.1.col g a j.1) + 1 / 2) = gap w.1.col (plc r α c t) X j.1 := by rw [hj]; unfold gap rowOf row; ring
        rw [e1]
        obtain ⟨h0, h0'⟩ := V.others j.1 jg j.2.foll
        refine ⟨h0, or_iff_not_imp_left.2 fun h => ?_⟩
        obtain ⟨β, p, hp, hpc, tw, hk, hkg⟩ := h0' h
        obtain ⟨h, rfl, rfl⟩ := hL' hp
        refine ⟨h, by rw [hpc, hj], fun h1 => ?_, fun h1 => ?_, fun i h1 h2 => ?_⟩
        · exact (tw.resolve_right fun h2 => h2.2 ((hs j h).1 h1)).1
        · exact (tw.resolve_left fun h2 => h1 ((hs j h).2 h2.2)).1
        · have h3 := hq i h2
          rw [hj] at h3
          by_cases ig : i.1 = g
          · have := hkg (by simpa [hue, ig] using h3)
            rw [ig] at h1
            exact absurd h1 (not_lt.2 this)
          · exact absurd h1 (not_lt.2 (hk i.1 ig i.2.foll (by simpa [hue, ig] using h3)))
    case why =>
      have hlt : ∀ {d d'}, d' ∈ palette w.1.col → (rk (palette w.1.col) d : ℝ) + 1 / 2 < rk (palette w.1.col) d' + 1 / 2 → d ∈ palette w.1.col → d < d' := fun {d d'} hd' h1 hd => by
        by_contra h2
        have h3 : (rk (palette w.1.col) d : ℝ) < rk (palette w.1.col) d' := by linarith
        have h4 : rk (palette w.1.col) d < rk (palette w.1.col) d' := by exact_mod_cast h3
        rcases (not_lt.1 h2).lt_or_eq with h5 | h5
        · exact absurd h4 (rk_lt hd h5).not_gt
        · rw [h5] at h4; exact lt_irrefl _ h4
      have hlt' : ∀ {d d'}, d' ∈ palette w.1.col → d < d' → (rk (palette w.1.col) d : ℝ) + 1 / 2 < rk (palette w.1.col) d' + 1 / 2 := fun {d d'} hd' h1 => by
        have : (rk (palette w.1.col) d : ℝ) < rk (palette w.1.col) d' := by exact_mod_cast rk_lt hd' h1
        linarith
      obtain ⟨a', X', V', κ, s, -, -, hz, hw⟩ := (SevenLastDown.look_why tm ho hgi.foll hT home).resolve_left fun h => hne (congrArg Prod.snd h)
      -- the two readings are the same
      obtain ⟨rfl, rfl⟩ : a' = a ∧ X' = X := reads_one tm ho n8 V' V
      have hgs : (plc r α c t g).2 - X' + (rk (palette w.1.col) a' + 1 / 2) ≠ s := fun h => hne (by
        rw [hz]; unfold row
        rw [show X' - ((rk (palette w.1.col) a' : ℝ) + 1 / 2) + s - (plc r α c t g).2 = 0 by linarith]; ring)
      have clo : ∀ {h}, SevenLastDown.Closest (plc r α c t) w.1.col a' g (bs h) ↔ ∀ i : G, |(plc r α c t i.1).1 - bs h| < |(plc r α c t g).1 - bs h| → (rk (palette w.1.col) (w.1.col i.1) : ℝ) + 1 / 2 ≠ rk (palette w.1.col) a' + 1 / 2 :=
        fun {h} => ⟨fun h1 i h2 h3 => absurd (h1 i.1 (fun h4 => by rw [h4] at h2; exact lt_irrefl _ h2) i.2.foll ((hcol (mp _) V.mem).1 h3)) (not_le.2 h2),
          fun h1 k _ hk hkc => not_lt.1 fun h2 => h1 ⟨k, inn hk⟩ h2 (by rw [hkc])⟩
      have onr : ∀ {h d}, w.1.col (ld h) = d → ((plc r α c t (ld h)).2 - X' = -((rk (palette w.1.col) d : ℝ) + 1 / 2) ↔ (plc r α c t (ld h)).2 = row X' (rk (palette w.1.col) d)) := fun {h d} _ => by
        unfold row; constructor <;> intro h1 <;> linarith
      rcases hw with ⟨rfl, ⟨β, p, hp, h1, h2, h3, h4⟩, h5⟩ | ⟨rfl, β, p, hp, h1, h2, h3⟩ | ⟨rfl, h1⟩
      · left
        obtain ⟨h, rfl, rfl⟩ := hL' hp
        exact ⟨hgs, h, by rw [h1], (hs _ h).2 h2, fun h6 => h3 ((onr h1).1 h6), clo.1 h4, fun h' h6 => (onr rfl).2 (h5 _ _ (hL h') (hlt V.mem h6 (mp _)))⟩
      · right; left
        obtain ⟨h, rfl, rfl⟩ := hL' hp
        exact ⟨hgs, h, by rw [h1], fun h6 => h2 ((hs _ h).1 h6), clo.1 h3⟩
      · right; right
        refine ⟨hgs, h1.imp (fun ⟨β, q, hq, h2, h3⟩ => ?_) fun h2 h h3 h4 => ?_⟩
        · have h5 := (hcol (mp _) V.mem).1 h3
          exact (onr h5).2 (h2 _ _ (hL h) h5 (clo.2 h4))
        · obtain ⟨h, rfl, rfl⟩ := hL' hq
          exact ⟨h, hlt' V.mem h2, fun h6 => h3 ((onr rfl).1 h6)⟩
    case c1 =>
      intro i j h1 h2 h3 ij
      have off : ∀ k : G, |(tgt r α c t k.1).2 - X + (rk (palette w.1.col) (w.1.col k.1) + 1 / 2)| ≤ 1 / 4 → k.1 ∉ offRows r α c X t := fun k h4 h5 => by
        have h6 := (mem_off.1 h5).2
        rw [show (tgt r α c t k.1).2 - rowOf w.1.col X k.1 = (tgt r α c t k.1).2 - X + (rk (palette w.1.col) (w.1.col k.1) + 1 / 2) by unfold rowOf row; ring] at h6
        linarith
      have on : ∀ k : G, k.1 ∉ offRows r α c X t ↔ |(tgt r α c t k.1).2 - X + (rk (palette w.1.col) (w.1.col k.1) + 1 / 2)| ≤ 1 / 4 := fun k => ⟨fun h4 => by
        by_contra h5
        refine h4 (mem_off.2 ⟨k.2, ?_⟩)
        rw [show (tgt r α c t k.1).2 - rowOf w.1.col X k.1 = (tgt r α c t k.1).2 - X + (rk (palette w.1.col) (w.1.col k.1) + 1 / 2) by unfold rowOf row; ring]
        exact not_le.1 h5, off k⟩
      have still' : tgt r α c t j.1 = plc r α c t j.1 := by
        by_contra h4
        exact SevenLastManyTrue.height_ne D j.2 h4 (by linarith)
      have h5 : SevenLastPending.First (offRows r α c X t) w.1.col (plc r α c t) j.1 := by
        by_contra h5
        exact c1 ⟨j.1, i.1, off j h1, j.2, still', h5, off i h3, i.2, ne1 ij⟩
      obtain ⟨β, p, hp, hpc, hk⟩ := h5
      obtain ⟨h, rfl, rfl⟩ := hL' hp
      refine ⟨h, by rw [hpc], fun k h6 h7 h8 => ?_⟩
      exact absurd h6 (not_lt.2 (hk k.1 ((on k).2 h7) k.2.foll ((hcol (mp _) (mp _)).1 h8)))
    case mid =>
      intro j i h1 h2 h3 h4 h5
      have still' : tgt r α c t j.1 = plc r α c t j.1 := by
        by_contra h6
        exact SevenLastManyTrue.height_ne D j.2 h6 (by linarith)
      have h6 := mid j.1 j.2 (fun β hβ => by
        have : ∃ h, β = bs h := by
          rcases (base_even ho).1 hβ with h6 | h6 <;> rcases (base_even ho).1 (hB false) with h7 | h7 <;> rcases (base_even ho).1 (hB true) with h8 | h8 <;> first
            | exact ⟨false, h6.trans h7.symm⟩
            | exact ⟨true, h6.trans h8.symm⟩
            | exact absurd (h7.trans h8.symm) (bne (by decide))
        obtain ⟨h, rfl⟩ := this
        obtain ⟨k, h7, h8⟩ := h3 h
        exact ⟨k.1, k.2, (hcol (mp _) (mp _)).1 h7, h8⟩) still' (by unfold gap rowOf row; linarith) i.1 i.2 (fun h6 => h4 (by rw [h6])) (by
          rw [show gap w.1.col (plc r α c t) X i.1 = (plc r α c t i.1).2 - X + (rk (palette w.1.col) (w.1.col i.1) + 1 / 2) by unfold gap rowOf row; ring]; exact h5)
      rw [show (tgt r α c t i.1).2 - rowOf w.1.col X i.1 = (tgt r α c t i.1).2 - X + (rk (palette w.1.col) (w.1.col i.1) + 1 / 2) by unfold rowOf row; ring] at h6
      exact h6
    case call => exact fun j h => by rw [rest j h]
    case near =>
      intro i j hj hij h1
      have h2 := (hY j hj).1 i.1 (hH hij) (by rw [hfar i.2, hfar j.2]; exact h1)
      rw [hbel] at h2; linarith
    case tgt => exact fun j hj => by have := (hY j hj).2.1; linarith
    case lead =>
      intro j hj h
      rcases (hY j hj).2.2.1 h with h1 | ⟨h1, h2, k, h3, h4, h5, h6⟩
      · left; linarith
      · right
        refine ⟨?_, by simp only [nG]; linarith, ⟨k, hI h3⟩, (hs _ h).2 (hh.1 h3).2, fun h' => h4 (congrArg Subtype.val h'), ?_, by linarith⟩
        · simp only [nG]; rw [h1]; norm_num
        · rw [h5]; norm_num
    case oth =>
      intro i j hj hij h1
      rcases (hY j hj).2.2.2.1 i.1 (hH hij) (ne1 h1) with h2 | h2 | h2
      · exact .inl h2
      · right; left; linarith
      · right; right; rw [hbel] at h2; linarith
    case wrong =>
      intro j hj h1 h2
      have h3 := ((hY j hj).2.2.2.2 (ne1 h1)).1 fun h3 => h2 (Subtype.ext (by
        have : Inner w.1.n (plc r α c t (qf (sd j))).1 := h3 ▸ j.2
        simp only [qG]; rw [dite_eq_left this]; exact h3))
      rw [hbel] at h3; linarith
    case low =>
      intro j hj h1
      have h3 := ((hY j hj).2.2.2.2 (ne1 h1)).2.1
      rw [hbel] at h3; simp only [nG]; linarith
    case top =>
      intro j hj h1
      have h3 := ((hY j hj).2.2.2.2 (ne1 h1)).2.2
      simp only [nG]; linarith
    case one =>
      intro i j h1 h2
      have e1 : ∀ j : G, lift (plc r α c t) w.1.col g a X j.1 = (plc r α c t j.1).2 - X + (rk (palette w.1.col) (hue w.1.col g a j.1) + 1 / 2) := fun j => by unfold lift; ring
      rw [one i.1 j.1 i.2.foll j.2.foll (by rw [e1]; exact h1) (by rw [e1]; exact h2)]
    case place₀ =>
      intro h
      have e1 : ∀ j : G, lift (plc r α c t) w.1.col g a X j.1 = (plc r α c t j.1).2 - X + (rk (palette w.1.col) (hue w.1.col g a j.1) + 1 / 2) := fun j => by unfold lift; ring
      rcases place _ _ (hL h) with h1 | h1 | ⟨k, hk, h1, h2, h3⟩ | ⟨h1, h2⟩
      · left; linarith
      · right; left; linarith
      · right; right; left
        have e2 := e1 ⟨k, inn hk⟩
        refine ⟨⟨k, inn hk⟩, fun h4 => ?_, fun h4 => ?_, fun j h4 h5 => h3 j.1 j.2.foll h4 ((hcol (mh _) (mh _)).1 h5)⟩
        · rw [← e2]; exact h1 ((hs ⟨k, inn hk⟩ h).1 h4)
        · rw [← e2]; exact h2 fun h5 => h4 ((hs ⟨k, inn hk⟩ h).2 h5)
      · right; right; right
        have hu : ∀ j : G, hue w.1.col g a j.1 = a := fun j => by
          by_cases h3 : j.1 = g
          · simp [hue, h3]
          · simp only [hue]; rw [ite_eq_right h3]; exact h1 j.1 j.2.foll h3
        refine ⟨fun h3 => ?_, fun j h3 => by rw [h1 j.1 j.2.foll (ne1 h3)], fun j => ?_⟩
        · -- then all followers have the colour `a`, and the other colour is on both leaders
          have h4 := (hcol (mp _) V.mem).1 h3
          have h5 : ∀ j, Inner w.1.n (plc r α c t j).1 → w.1.col j = a := fun j hj => by
            by_cases h6 : j = g
            · rw [h6]; exact h4
            · exact h1 j hj.foll h6
          have h6 : w.1.col p = a := hc.symm.trans (h5 i hi)
          obtain ⟨p', hp', hne'⟩ : ∃ p', w.1.col p' ≠ a ∧ p' ≠ p := by
            obtain ⟨i₁, i₂, h7⟩ := D.two
            by_cases h8 : w.1.col i₁ = a
            · exact ⟨i₂, fun h9 => h7 (h8.trans h9.symm), fun h9 => h7 (by rw [h8, h9, h6])⟩
            · exact ⟨i₁, h8, fun h9 => h8 (by rw [h9, h6])⟩
          obtain ⟨p'', h7, h8⟩ := w.2.2.2 p'
          have lead : ∀ q, w.1.col q ≠ a → ∃ h, q = ld h := fun q hq => by
            by_contra h9
            refine hq (h5 q fun β hβ hw => ?_)
            obtain ⟨h, -, h10⟩ := hL' ⟨hβ, hw⟩
            exact h9 ⟨h, h10⟩
          obtain ⟨k₀, -, e0⟩ := hL' hp
          obtain ⟨k₁, e1⟩ := lead p' hp'
          obtain ⟨k₂, e2⟩ := lead p'' (by rw [h8]; exact hp')
          have h9 : p'' ≠ p := fun h9 => hp' (by rw [← h8, h9, h6])
          have : k₁ ≠ k₀ := fun h => hne' (by rw [e1, e0, h])
          have : k₂ ≠ k₀ := fun h => h9 (by rw [e2, e0, h])
          have : k₂ ≠ k₁ := fun h => h7 (by rw [e2, e1, h])
          revert k₀ k₁ k₂; intro k₀ _ k₁ _ k₂; cases k₀ <;> cases k₁ <;> cases k₂ <;> simp_all
        · have h3 := h2 j.1 j.2.foll
          rw [e1, hu] at h3; exact h3
  obtain ⟨h, -, rfl⟩ := hL' hp
  refine snap.no_pending (w := ⟨i, hi⟩) ?_ ⟨h, ?_⟩
  · have := SevenLastManyTrue.height_ne D hi old
    exact fun h => this (by linarith)
  · rw [hc]

end state

/-! ## 6. Case C1 with two colours ends the start in time -/

section rooted

open SevenLooseInner (LastStep Indoors LooseOrder)
open SevenLastFalls (Views)
open SevenLastTwoOld (offRows RemainsMany)
open SevenLastManyPlaces (C1)
open SevenLastManyStates (side_of last_of_rest statesEpochs)
open SevenLastOutsideOld (RestRooted)
open SevenLooseBreak (Opn Low)
open SevenSpan (plc tgt)
open SevenMixed (Duo)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' β : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g i j k p q : Fin w.1.n} {s₀ s t T N J : ℕ} {H X : ℝ} {a : Fin w.1.m}

/-- **The colours of the leaders are present** among the followers, if a follower has the colour of a leader: each colour is on two robots. -/
theorem present_of (D : Duo r α c e b b' l l') (hi : Inner w.1.n (plc r α c t i).1) (hp : Leads (plc r α c t) β p) (hc : w.1.col i = w.1.col p) : SevenLastPending.Present r α c l l' := by
  have hi0 := D.inner 0 hi
  by_cases h : w.1.col l = w.1.col l'
  · rintro p' (rfl | rfl)
    · refine ⟨i, hi0, ?_⟩
      rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact hc
      · exact hc.trans h.symm
    · refine ⟨i, hi0, ?_⟩
      rcases D.third hp with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact hc.trans h
      · exact hc
  · intro p' hp'
    obtain ⟨q, h1, h2⟩ := w.2.2.2 p'
    refine ⟨q, fun γ hγ hw => ?_, h2⟩
    rcases D.third ⟨hγ, hw⟩ with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rcases hp' with rfl | rfl
    · exact h1 rfl
    · exact h h2
    · exact h h2.symm
    · exact h1 rfl

/-- **The exception does not occur** at the first last step `t` after a rest at `s₀`, two colours, every even `n ≥ 8`: in case C1 and with `RemainsMany` no pending follower has the colour of a leader. -/
theorem no_leader_rest (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (card : (palette w.1.col).card = 2)
    (st : s₀ ≤ t) (still : tgt r α c s₀ = plc r α c s₀) (JK : ∀ v, s₀ ≤ v → v ≤ t → Indoors r α c b b' l l' v ∧ LooseOrder r α c b b' l l' v) (first : ∀ v, s₀ ≤ v → v < t → ¬ LastStep r α c v)
    (home : ∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) (call : SevenLooseCut.Called r α c t g) (V : Views w.1.col (plc r α c t) g a X) (c1 : C1 r α c X t)
    (Q : RemainsMany r α c l l' g a X t) (hE : r.EpochsBetween (N + 2 + 1) t T) :
    ∀ i, Inner w.1.n (plc r α c t i).1 → tgt r α c t i ≠ plc r α c t i → ∀ β p, Leads (plc r α c t) β p → w.1.col i ≠ w.1.col p := by
  intro i hi old β p hp hc
  obtain ⟨ν', S'⟩ := side_of O n8 hH hN hE st still JK first
  obtain ⟨ν, S⟩ := side_of O.symm n8 hH.symm hN hE st still (fun v h1 h2 => ⟨(JK v h1 h2).1.symm, (JK v h1 h2).2.symm⟩) first
  exact no_leader_hue O n8 card (epochs_le hE) st S S' (fun v h1 h2 => (JK v h1 h2).1) still (fun β p h => (home β p h).1) (JK t st le_rfl).2.loose.sink call V c1
    (fun u hu hb hr h0 => (Q.2.2.2 (present_of O.duo hi hp hc) u hu hb hr h0).1) hi old hp hc

/-- **What is left at the first last step `t` after `s`**, two colours: (A) no follower is called at `t` with all leaders on their base columns; (B) some leader has its target off its base column; or (C2) with the true
colour.  Case C1 is not left. -/
def LeaderLeft (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (s T : ℕ) : Prop :=
  ∃ t, s ≤ t ∧ t ≤ T ∧ LastStep r α c t ∧ (∀ v, s ≤ v → v < t → ¬ LastStep r α c v) ∧
    ((¬ ∃ g, SevenLooseCut.Called r α c t g ∧ SevenLastManyTrue.Home r α c t) ∨ (∃ β p, Leads (plc r α c t) β p ∧ (tgt r α c t p).1 ≠ β) ∨
      ((∀ β p, Leads (plc r α c t) β p → (plc r α c t p).1 = β ∧ (tgt r α c t p).1 = β) ∧ ∃ g X, SevenLooseCut.Called r α c t g ∧ Views w.1.col (plc r α c t) g (w.1.col g) X ∧
        ¬ SevenLastPending.TwoHues (offRows r α c X t) w.1.col (plc r α c t) ∧ ∃ f, Inner w.1.n (plc r α c t f).1 ∧ (tgt r α c t f).2 - rowOf w.1.col X f ≤ -(3 / 4)))

/-- **From a rest, every even `n ≥ 8`, two colours: the start is over in time, or `LeaderLeft`.**  Case C1 always ends the start in time. -/
theorem over_or_left_leader (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2) (K : RestRooted r α c b b' l l' s)
    (hE : r.EpochsBetween (statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) s T) : (∃ u ≤ T, Over r α c u) ∨ LeaderLeft r α c s T := by
  obtain ⟨s₀, h1, h2, still, h4⟩ := K
  have left := fun T' => SevenLastManyTrue.over_or_left_root D n8 hF hH hN hJ (s := s₀) (T := T') ⟨s₀, le_rfl, h2, fun i _ => by rw [still], fun _ h5 h6 => absurd h5 (not_le.2 h6)⟩
  have close := fun t g X S => SevenLastManyPlaces.over_of_places (t := t) (T := T) (g := g) (A := X) D n8 hF hH hN hJ card S
  unfold statesEpochs at hE
  -- the numbers of epochs are large, and Lean must not compute them
  generalize SevenLastPending.leftEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L₁ at hE left
  generalize SevenLastManyAfter.afterEpochs J N (SevenStartEnds.size δ w.1) = L₂ at hE close
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add L₁ hE
  have T1 := epochs_le hE₂
  by_cases hO : ∃ u ≤ T, Over r α c u
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun u hu h => hO ⟨u, hu, h⟩⟩
  obtain ⟨s₁, s1, -, -, t, t0, tT, hL, first, -, h⟩ := (left T₁ (epochs_earlier h1 hE₁)).resolve_left fun ⟨u, hu, h⟩ => hO ⟨u, hu.trans T1, h⟩
  have st : s ≤ t := not_lt.1 fun h5 => h4 t t0 h5 hL
  refine .inr ⟨t, st, tT.trans T1, hL, fun v h5 h6 => first v (s1.trans (h1.trans h5)) h6, ?_⟩
  rcases h with h | h | ⟨home, JK, g, a, X, i, j, call, -, -, -, -, -, V, Q, -, -, ⟨c1, three, -⟩ | ⟨rfl, c2⟩⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exfalso
    have hE₃ := epochs_earlier tT hE₂
    have hE₄ : r.EpochsBetween (N + 2 + 1) t T := epochs_fewer hE₃ (by omega)
    have JK' := fun v h5 h6 => JK v (s1.trans h5) h6
    have first' := fun v h5 h6 => first v (s1.trans h5) h6
    have S := last_of_rest O n8 hH hN card t0 still JK' first' home call ⟨a, V⟩ three c1 (no_leader_rest O n8 hH hN card t0 still JK' first' home call V c1 Q hE₄) hE₄
    exact hO (close t g X S (epochs_fewer hE₃ (by omega)))
  · exact .inr (.inr ⟨home, g, X, call, V, c2⟩)

/-- **From the start of a run** in a frame with no leader outside, every even `n ≥ 8`, two colours: the start is over in time, or `LeaderLeft`. -/
theorem start_left_leader (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (card : (palette w.1.col).card = 2)
    (W : offs b (plc r α c 0 l).1 ≤ 0 ∧ offs b' (plc r α c 0 l').1 ≤ 0)
    (hE : r.EpochsBetween (statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1)) 0 T) : (∃ u ≤ T, Over r α c u) ∨ LeaderLeft r α c 0 T := by
  have left := over_or_left_leader D n8 hF hH hN hJ card (SevenLastOutsideOld.restRooted_rest D (by omega) (by unfold tgt plc; rw [(SevenFirstTargets.start_framed D.adm D.n5 hF).2]) W) (T := T)
  generalize statesEpochs w.1.n (palette w.1.col).card (δ / α) H J N (SevenStartEnds.size δ w.1) = L at hE left
  exact left hE

end rooted

end SevenLastManyLeader

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

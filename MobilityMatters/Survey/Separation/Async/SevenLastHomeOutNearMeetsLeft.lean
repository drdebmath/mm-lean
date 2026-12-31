module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutNearMeets

@[expose] public section

/-!
# Even teams, case B with both leaders home, the target of `l'` outside: for `n ≥ 14` there is no `Corner`, and the half of `l'` holds the height of the homecoming

Hub task 8024, after 8006 (`SevenLastHomeOutNearMeets.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed
program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: item (3) of the task, `Corner`, is closed for `n ≥ 14`, where the residual of 8006 has it; item (1), `NearMeetsEnd`, is followed up to the next look of
`l'` and is **not** closed; items (2) and (4) are open.

The first last step is at `t`: both leaders are exactly on their base columns, a height `X` is read, and `l'` has its target outside, on its height `h' ≤ X - 3/4` (`OutLeft`).  At `σ` there is a homecoming on `H`, and `l'` looked at none between `t` and `σ`
(`NearMeetsCome`).  `Corner` at `t`: the follower `ν` of the half of `l'` that is nearest to `b'` is low, reads the colour of `l'`, which it does not have, and all other followers but at most two are exactly on their rows under the height `X₀` that `ν` reads, with ranks less
than the one of `l`.  All results are for runs that are not over up to `T`; "over in time" is the other case.

## Results

1. **`nearMeetsLeft_no_corner`**: for `n ≥ 14`, `Corner` at the first last step is not followed by a homecoming, whatever targets the followers have then.  (`SevenLastHomeOutCorner.no_corner` asks that no follower has its target on `H`.)  So the height in `Corner` need not
   be tied to the one that is read.  **`nearMeetsLeft_holds`**: so for `n ≥ 14` the half of `l'` always holds `H` at `σ`.
2. **`nearMeetsLeft_wrong`**: from a rest on, at most one follower of a half beside the nearest one is called for a wrong rank, as long as the leader is not outside; its *target* may be outside.  (`SevenLastManyStates.wrong_one` asks that no target is outside, which fails here.)
3. **`nearMeetsLeft_looks`**: `l'` rests at its end `(b', H)`, and its half holds `H`, with one colour or more.  Then over in time, or `l'` looks from there in less than one epoch while its half still holds `H` (`NearMeetsLeftLook`): it reads a homecoming on `H`, or has a good
   view, or its new target is below its home line; the last only if its half does not hold `H` with two colours and the leaders share a colour that no follower has.  (`half_serves` asks for two colours in the half.)
4. **The residual** (`nearMeetsLeft_over_or_out`, and `nearMeetsLeft_over_or_home` for case B with both leaders home): over in time, or `NearMeetsLeftOut`: as `NearMeetsOut`, but for `n ≥ 14` the half of `l'` holds `H` at `σ`, and `Meets` at `τ` comes with `NearMeetsEnd`,
   without the alternative `Corner`, and with 3 if `l'` is at its end.  `NearMeetsLeftOut` is contained in `NearMeetsOut` (`NearMeetsLeftOut.nearMeetsOut`), and `NearMeetsLeftHome` in `NearMeetsHome`.

## Why there is no `Corner`

* **A follower `f` of the half of `l'` at `h'` or higher that rests at `t` never gets a last signal before `σ`** (`nearMeetsLeft_old`).  The colour that it would read has at least the rank of `l`, and `f` is at most `1/4` above the row of this colour.  The colour of `ν` is the one
  of `l`, so the row of `ν` under this reading is at `h' - 1/4` or higher, and `ν` is at `h' - 1/2` or higher.  But `ν` never comes above `h' - 3/4` (`Stage.below`).  So `f` would stay at `h'` or higher, while `ν` is at `h' - 3/4` or lower at `σ`: no homecoming.
* So each follower of `Corner` that is on its row, at `h'` or higher, has an old target below its place at `t`.  The half of `l'` has six followers or more, so there are three of them.
* **Three such followers do not occur** (`nearMeetsLeft_three`, `nearMeetsLeft_pair`).  By result 2 two of the three have targets of calls for their own rank or a smaller one.  Let `g` be the nearer one of these two.  When `f`, the farther one, got its
  target under a height `Y`, its target was at its row under `Y` or higher, so `Y < X₀`; and `g`, being nearer, was exactly on its row under `Y`.  But `g` does not rise before `t`, and is on its row under `X₀` then.

## Status

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`), with a bound by `T` on the time in question.
*Low* is `hB : Low` (at the start no leader is more than `B` over a robot) and `hN` (a lower bound for `N`); *Bounds* is Low, `hF : IsFrame` and `hJ` (a lower bound for `J`); *Bounds°* is Low and `hJ`.  *Eight*, *Ten*, *Fourteen* are `8 ≤ n`, `10 ≤ n`, `14 ≤ n`.
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`.  *Come* is `C : NearMeetsCome` with `σ ≤ T`; it contains
that `l'` is home at `t`.  *Flow* is `F : Flow` (the events of one half from a rest at `s₀` to `t`, in numbers).  `hE`, `hE'` give the number of epochs in the last column.

| Statement | Hypotheses | Status |
|---|---|---|
| **`nearMeetsLeft_over_or_home`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` | PROVED: over in time, or `NearMeetsLeftHome` for one of the two leaders; `nearMeetsLeftAll` |
| **`nearMeetsLeft_over_or_out`** | Duo, Eight, Bounds, Rooted, `hE`, Home, Read, `h : OutLeft` | PROVED: over in time, or `NearMeetsLeftOut`; `nearMeetsLeftAll` |
| `nearMeetsLeft_out_of` | Open, Eight, Bounds°, Rooted, `hE`, Home, Read, `h : NearBothOut` up to `T₁`, `hE'` | PROVED: `NearMeetsLeftOut`; `outEpochs N`, and `nearMeetsLeftEpochs` after `T₁` |
| `nearMeetsLeft_foll` | Come, Open, Eight, Bounds°, Rooted, `hE`, `home`, Read, `L : OutLeft`, `hσ` (`σ ≤ T₁`), `F : FollLeft` up to `T₁`, `hE'` | PROVED: `NearMeetsLeftFoll`; as before |
| `NearMeetsLeftOut.nearMeetsOut`; `NearMeetsLeftHome.nearMeetsHome`; `NearMeetsLeftFoll.nearMeetsFoll`; `NearMeetsLeftState.nearMeetsState` | the residual `h` | PROVED: the one of 8006 |
| **`nearMeetsLeft_looks`** | Open, Eight, Bounds°, `S : HalfHolds` (the half of `l'`) and `h : AtEnd` (`l'`) at `s`, `hE` | PROVED: `NearMeetsLeftLook`; `nearMeetsLeftLooks` |
| `NearMeetsLeftLook.two` | `h : NearMeetsLeftLook`, `h2` (two colours), `hu : Hues` (followers of two colours) | PROVED: a homecoming on `H` or a good view |
| **`nearMeetsLeft_holds`** | Come, Open, Fourteen, Low, Rooted, `hE`, `home`, Read, `L : OutLeft` | PROVED: `HalfHolds` for the half of `l'` at `σ`; `outEpochs N` |
| **`nearMeetsLeft_no_corner`** | Come, Open, Fourteen, Low, Rooted, `hE`, `home` | PROVED: not `Corner` at `t`; `outEpochs N` |
| `nearMeetsLeft_old` | `h : Corner`, Come, Open, Ten, Low, Rooted, `hE`, `home`, `hf`, `of`, `fν` (`f` is a follower of the half of `l'`, not `ν`), `hi` (it is at `h'` or higher at `t`) | PROVED: the target of `f` is below it at `t`; `outEpochs N` |
| **`nearMeetsLeft_wrong`** | Flow, `three` (two followers beside the nearest one and any other one), `nn` (the leader is not outside up to `t`) | PROVED, over time |
| `nearMeetsLeft_spot` | Flow, `three`, `hf`, `fν`, `h0`, `h1` (a follower `f` beside the nearest one, a time `x`), `rest` (the others had no call before `x`), `k1`, `k2`, `e1`, `e2` (the leader is at the signal point of `f` for the rank `k` under `L`), `oth`, `yν` (the others fit `L`) | PROVED |
| `nearMeetsLeft_three` | Flow, `st` (`s₀ ≤ t`), `three`, `nn`, `n12`, `n13`, `n23`, `h` (three followers beside the nearest one, on their rows under `L` at `t`, with targets below) | PROVED: contradiction |
| `nearMeetsLeft_pair` | Flow, `st`, `hf`, `hg`, `fν`, `κκ` (`g` nearer than `f`), `ef`, `eg` (on their rows under `L` at `t`), `pf` (the target of `f` is below it), `true` (`f` was called for no wrong rank) | PROVED: contradiction |
| `nearMeetsLeft_call`; `nearMeetsLeft_fall` | Flow, `hf`; for the first one a target below the place at `w`; for the second one `h0`; the times | PROVED |
| `NearMeetsLeftLook`, `NearMeetsLeftState`, `NearMeetsLeftFoll`, `NearMeetsLeftOut`, `NearMeetsLeftHome` | | DEFINED |

No computation was used.

**Not covered.**

* **`Meets`** (`NearMeetsLeftState`): not shown to be over in time, and no admitted run that reaches it is given.  Open are:
  * *`n ≥ 14`, `l'` at its end, its half holds `H`* (`NearMeetsEnd`): what follows the look of `NearMeetsLeftLook`.  After a homecoming on `H`, a good view (a service or a final view) or a target below the line nothing new is proved here; for a half that holds `H` with two
    colours `HalfStep` says more.  The good view of a half with one colour is not classified.
  * *`n ≥ 14`, `l'` on its way straight down*: three colours or more, and the leaders `Apart`; nothing new.
  * *`n = 8, 10, 12`*: only what 8006 has.  `Corner` before a homecoming is excluded here for `n ≥ 14` only; for `n = 10, 12` it is excluded in case (c) only (`no_corner`).
  * In all of these the other leader `l` may be inside, or above `H`, and followers of both halves may have old targets.
* **Item (2)**: the later reductions of `HalfAway` and `StuckOld` (7923, 7932, 7940), of `Reunion` (7905, 7922, 7939, 7979) and of the false starts (7990) are not joined.  Beside this file the limit of the import closure leaves room for one more file; `HalfAway`, `StuckOld` and
  the false starts need more.
* **`Ended`**, **`OldLead`** and **`Falsely`** (the half of `l` with one colour) are taken over as they are.
* **Strictness**: the residuals are contained in the old ones; that they are strictly smaller is not proved.  What was taken out, `Corner` for `n ≥ 14`, does not occur in an open run.  Whether `NearMeetsLeftOut` occurs at a first last step is not known.
* `NearMeetsLeftState` is not a condition on the state at `τ` alone: `MeetsLeft`, `SunkHalf`, `HalfStep` and `NearMeetsLeftLook` also name later states.  `NearMeetsEnd` is one.
* **The target of `l'` strictly inside**: `InLess` is taken over as it is.  If the targets of both leaders are off their base columns, `NearMeetsLeftHome` is stated for one only.
* **A leader off its base column at `t`**, and case C (both targets on the base columns); **`n = 6`**; odd teams; case A2.1.
* The numbers of epochs are not sharp.
* So `SevenLastOutsideOld.OutsideLeft` is not removed as a case of the reduction, and the correctness of the program for even teams stays open; so does the headline row.

## Source

* [Flocchini2025Separation] P. Flocchini, N. Santoro, Y. Sudo, K. Wada, pp. 186-189 (Theorem 2 and its program; the bases of the leaders on p. 187, the rows, the signals and the last signals on p. 188), of which this is a revision.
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

namespace SevenLastHomeOutNearMeetsLeft

/-! ## 1. Calls for a wrong rank, with the target of the leader anywhere -/

section numbers

open SevenLastHomeInside (Signs Move Cal Flow)
open SevenLastManyStates (Disc Rim spot_drop spot_mix spot_ray spot_break low_on same_point)

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {M : ℕ} {C S : Fin N → ℕ → ℝ} {ν f g j q : Fin N}
  {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ t x : ℕ} {L : ℝ}

/-- **At the first call of a follower beside the nearest one** the target of the leader is in the disc or on its rim, or it is outside on the height of the leader.  (`SevenLastManyStates.first_spot` asks that no target is outside.) -/
theorem nearMeetsLeft_spot (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (three : ∀ j ∈ H, j ≠ ν → ∃ f ∈ H, f ≠ ν ∧ f ≠ j) (hf : f ∈ H) (fν : f ≠ ν) (h0 : s₀ ≤ x) (h1 : x ≤ t)
    (rest : ∀ g ∈ H, g ≠ ν → ∀ w, s₀ ≤ w → w ≤ x → y w g = y s₀ g) {k : ℕ} (k1 : 1 ≤ k) (k2 : k ≤ M) (e1 : P x = C f k) (e2 : v x = L - S f k) (oth : ∀ q ∈ H, q ≠ f → y x q = L ∨ y x q = L - ρ q)
    (yν : y x ν = L - ρ ν) : (Disc L (P' x) (v' x) ∨ Rim H A d (P x) (v x) L L (P' x) (v' x)) ∨ (P' x < 0 ∧ v' x = v x) := by
  obtain ⟨c0, c1, c2⟩ := F.sg.pos f hf k k1 k2
  have c3 := F.sg.third hf k1 k2
  have h₀ : 0 < P x ∧ v x < L ∧ P x ^ 2 + (L - v x) ^ 2 = 1 / 9 := by rw [e1, e2]; exact ⟨c0, by linarith, by rw [← c2]; ring⟩
  have self : Disc L (P x) (v x) ∨ Rim H A d (P x) (v x) L L (P x) (v x) := .inr (.inr ⟨rfl, rfl, rfl⟩)
  rcases F.leg h0 h1 with ⟨⟨h, h'⟩, -⟩ | ⟨w₀, w1, w2, -, m, way⟩
  · rw [h, h']; exact .inl self
  obtain ⟨γ, g0, g1, p1, p2, -⟩ := way x w2.le le_rfl
  rcases m with ⟨h, h'⟩ | ⟨X', j, hj, s, s', a0, a1, a0', a1', ⟨b1, b2⟩, ⟨b3, b4⟩, all, -⟩ | ⟨h, h', -⟩ | ⟨h, h', h3⟩
  · have q1 : P' x = P x := by rw [p1, h]; ring
    have q2 : v' x = v x := by rw [p2, h']; ring
    rw [q1, q2]; exact .inl self
  · left
    obtain ⟨q, hq, qν, qf⟩ := three f hf fν
    have rq := (F.sg.nums hq).2.2.2
    have d0 := (F.sg.nums hj).2.1
    have d3 := (F.sg.nums hj).2.2.1
    have hv : v x ≤ X' ∧ X' - 1 / 3 ≤ v x := by
      obtain ⟨n1, n2⟩ := F.ray_near hj (X := X') a0 a1
      obtain ⟨n3, n4⟩ := F.ray_near hj (X := X') a0' a1'
      rw [p2, b2, b4]
      constructor <;> nlinarith
    have eX : X' = L := by
      have := (rest q hq qν w₀ w1 w2.le).trans (rest q hq qν x h0 le_rfl).symm
      rcases all q hq with h | h <;> rcases oth q hq qf with h' | h' <;> linarith
    subst eX
    rw [b3, b4]; exact spot_ray F.fan hj a0' a1'
  · have q2 : v' x = v x := by rw [p2, h]; ring
    have q1 : P' x ≤ P x := by rw [p1]; nlinarith [mul_nonneg (sub_nonneg.2 g1) (sub_nonneg.2 h')]
    rcases lt_or_ge (P' x) 0 with nn | nn
    · exact .inr ⟨nn, q2⟩
    · rw [q2]; exact .inl (spot_break F.fan h₀ self q1 nn)
  · -- a dive does not end in a call beside the nearest follower
    exfalso
    have rν := (F.sg.nums F.mem).2.2.2
    have hP : ∀ w, w₀ ≤ w → w ≤ x → P w = P w₀ := fun w h4 h5 => by
      obtain ⟨γ', -, -, e, -⟩ := way w h4 h5
      rw [e, h]; ring
    have hvx : v x ≤ v w₀ := by rw [p2]; nlinarith [mul_nonneg g0 (sub_nonneg.2 h')]
    obtain ⟨sp, own⟩ := F.sg.sep F.mem F.min
    have same := F.same F.mem w1 w2.le h1 fun w h4 h5 => fun ⟨X, k', k1', k2', e, _⟩ => by
      have := own k' k1' k2'
      rw [← e, hP w h4 h5.le, ← hP x w2.le le_rfl, e1] at this
      exact absurd (sp f hf fν k k1 k2) (not_lt.2 this)
    have dν := h3 ν (F.sub F.mem)
    have sx := F.sink x h0 h1 ν F.mem
    have pa : ∀ {a}, (∀ g ∈ H, g ≠ ν → ∀ k, 1 ≤ k → k ≤ M → C g k < a) → P w₀ < a := fun h4 => by rw [← hP x w2.le le_rfl, e1]; exact h4 f hf fν k k1 k2
    obtain ⟨a, a1, -, ⟨T, -⟩ | K⟩ := F.half w₀ w1 (w2.le.trans h1)
    · rcases (F.sink w₀ w1 (w2.le.trans h1) ν F.mem).eq_or_lt with h4 | h4
      · rw [same, h4] at sx; linarith
      · rcases T.pend h4 with h5 | ⟨X₁, x1, -, x3, x4 | ⟨-, x4⟩⟩
        · linarith [h5.1]
        · rw [same] at sx; linarith
        · obtain ⟨-, -, -, g, hg, h5⟩ := x4 (pa a1)
          linarith [h3 g hg]
    · linarith [K.1]

/-- **At most one follower beside the nearest one is called for a wrong rank** from a rest on, as long as the leader is not outside; its target may be.  (`SevenLastManyStates.wrong_one` asks that no target is outside.) -/
theorem nearMeetsLeft_wrong (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (three : ∀ j ∈ H, j ≠ ν → ∃ f ∈ H, f ≠ ν ∧ f ≠ j) (nn : ∀ w, s₀ ≤ w → w ≤ t → 0 ≤ P w) :
    ∃ q₀, ∀ f ∈ H, f ≠ ν → f ≠ q₀ → ∀ x, s₀ ≤ x → x < t → Cal H ρ κ M C S f (y x) (P x) (v x) (z (x + 1) f) → y x ν + ρ ν - ρ f ≤ z (x + 1) f := by
  by_cases hex : ∃ x, s₀ ≤ x ∧ x < t ∧ ∃ f ∈ H, f ≠ ν ∧ Cal H ρ κ M C S f (y x) (P x) (v x) (z (x + 1) f)
  swap
  · exact ⟨ν, fun f hf fν _ x h0 h1 hc => absurd ⟨x, h0, h1, f, hf, fν, hc⟩ hex⟩
  obtain ⟨x0, x1, f₀, hf₀, f0ν, hc₀⟩ := Nat.find_spec hex
  have before : ∀ w, s₀ ≤ w → w < Nat.find hex → ∀ g ∈ H, g ≠ ν → ¬ Cal H ρ κ M C S g (y w) (P w) (v w) (z (w + 1) g) := fun w h1 h2 g hg gν hc =>
    Nat.find_min hex h2 ⟨h1, by omega, g, hg, gν, hc⟩
  generalize Nat.find hex = x₀ at x0 x1 hc₀ before
  obtain ⟨L₀, k₀, k1, k2, e1, e2, oth, near, -, -⟩ := id hc₀
  have rest : ∀ g ∈ H, g ≠ ν → ∀ w, s₀ ≤ w → w ≤ x₀ → y w g = y s₀ g := fun g hg gν w h1 h2 =>
    (F.still hg le_rfl h1 (F.root.2 g hg) (by omega) fun w' h3 h4 => (F.foll w' h3 (by omega) g hg).resolve_right (before w' h3 (by omega) g hg gν)).1
  have yν := near ν F.mem (F.min f₀ hf₀ f0ν)
  obtain ⟨c0, c1, c2⟩ := F.sg.pos f₀ hf₀ k₀ k1 k2
  have h₀ : 0 < P x₀ ∧ v x₀ < L₀ ∧ P x₀ ^ 2 + (L₀ - v x₀) ^ 2 = 1 / 9 := by rw [e1, e2]; exact ⟨c0, by linarith, by rw [← c2]; ring⟩
  have hL₀ : y x₀ ν + ρ ν = L₀ := by rw [yν]; ring
  have rν := (F.sg.nums F.mem).2.2.2
  have spots : ∀ w, x₀ ≤ w → w ≤ t → (Disc (y w ν + ρ ν) (P w) (v w) ∨ Rim H A d (P x₀) (v x₀) L₀ (y w ν + ρ ν) (P w) (v w)) ∧
      ((Disc (y w ν + ρ ν) (P' w) (v' w) ∨ Rim H A d (P x₀) (v x₀) L₀ (y w ν + ρ ν) (P' w) (v' w)) ∨ (P' w < 0 ∧ v' w = v w)) := by
    intro w h
    induction w, h using Nat.le_induction with
    | base =>
      intro _
      rw [hL₀]
      exact ⟨.inr (.inr ⟨rfl, rfl, rfl⟩), nearMeetsLeft_spot F three hf₀ f0ν x0 x1.le rest k1 k2 e1 e2 oth yν⟩
    | succ w h ih =>
      intro h1
      obtain ⟨i1, i2⟩ := ih (by omega)
      have hL : y (w + 1) ν + ρ ν ≤ y w ν + ρ ν := by linarith [(F.fall w (by omega) h1 ν F.mem).1]
      rcases F.lead w (by omega) h1 with ⟨⟨a1, a2⟩, β, b0, b1, a3, a4⟩ | ⟨⟨a1, a2⟩, -, m⟩
      · have n0 := nn (w + 1) (by omega) h1
        rcases i2 with i2 | ⟨i2, i3⟩
        · rw [a1, a2, a3, a4]
          exact ⟨spot_drop F.fan h₀ hL (spot_mix F.fan h₀ b0 b1 i1 i2), .inl (spot_drop F.fan h₀ hL i2)⟩
        · have q : v (w + 1) = v w := by rw [a4, i3]; ring
          have q1 : P (w + 1) ≤ P w := by rw [a3]; nlinarith [nn w (by omega) (by omega)]
          rw [a1, a2, q]
          exact ⟨spot_drop F.fan h₀ hL (spot_break F.fan h₀ i1 q1 n0), .inr ⟨i2, i3⟩⟩
      rw [a1, a2]
      refine ⟨spot_drop F.fan h₀ hL i1, ?_⟩
      have lw := (low_on F hf₀ f0ν x0 hc₀ h (by omega)).1
      rcases m with ⟨m1, m2⟩ | ⟨X', j, hj, s, s', a0, a1, a0', a1', ⟨-, b2⟩, ⟨b3, b4⟩, all, -⟩ | ⟨m1, m2, -⟩ | ⟨-, -, m3⟩
      · rw [m1, m2]; exact .inl (spot_drop F.fan h₀ hL i1)
      · have : X' = y w ν + ρ ν := by
          have := (F.ray_near hj (X := X') a0 a1).1
          rcases all ν F.mem with h5 | h5 <;> linarith
        subst this
        rw [b3, b4]; exact .inl (spot_drop F.fan h₀ hL (spot_ray F.fan hj a0' a1'))
      · rcases lt_or_ge (P' (w + 1)) 0 with n0 | n0
        · exact .inr ⟨n0, m1⟩
        · rw [m1]; exact .inl (spot_drop F.fan h₀ hL (spot_break F.fan h₀ i1 m2 n0))
      · linarith [m3 ν (F.sub F.mem)]
  refine ⟨f₀, fun f hf fν ff x h1 h2 hc => ?_⟩
  have h3 : x₀ ≤ x := not_lt.1 fun h => before x h1 h f hf fν hc
  obtain ⟨X, k, k1', k2', e1', e2', -, near', -, land⟩ := hc
  have eX : y x ν + ρ ν = X := by rw [near' ν F.mem (F.min f hf fν)]; ring
  obtain ⟨c0', c1', c2'⟩ := F.sg.pos f hf k k1' k2'
  have hs := (spots x h3 h2.le).1
  rw [eX, e1', e2'] at hs
  rw [eX, F.sg.row f hf]
  rcases hs with ⟨h, h5, h6, -, h7⟩ | ⟨g, hg, h5, -⟩ | ⟨h5, -⟩
  · exfalso; nlinarith
  · rw [(F.sg.own g hg).1] at h5
    obtain ⟨rfl, rfl⟩ := same_point F.fan F.sg hf hg k1' k2' (F.sg.rk1 g hg) (F.sg.rkM g hg) h5
    exact land
  · rw [e1] at h5
    exact absurd (same_point F.fan F.sg hf hf₀ k1' k2' k1 k2 h5).1 ff

/-- A follower with a target below its place had a call that gave this target. -/
theorem nearMeetsLeft_call (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hf : f ∈ H) : ∀ w, s₀ ≤ w → w ≤ t → z w f < y w f →
    ∃ x, s₀ ≤ x ∧ x < w ∧ Cal H ρ κ M C S f (y x) (P x) (v x) (z (x + 1) f) ∧ z (x + 1) f = z w f := by
  intro w h
  induction w, h using Nat.le_induction with
  | base => exact fun _ h => absurd (F.root.2 f hf) h.ne
  | succ w h ih =>
    intro h1 h2
    rcases F.foll w h (by omega) f hf with h3 | h3
    · obtain ⟨x, x1, x2, x3, x4⟩ := ih (by omega) (by rw [← h3]; exact h2.trans_le (F.fall w h (by omega) f hf).1)
      exact ⟨x, x1, by omega, x3, x4.trans h3.symm⟩
    · exact ⟨w, h, by omega, h3, rfl⟩

/-- Followers do not rise. -/
theorem nearMeetsLeft_fall (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hf : f ∈ H) (h0 : s₀ ≤ x) : ∀ w, x ≤ w → w ≤ t → y w f ≤ y x f := by
  intro w h
  induction w, h using Nat.le_induction with
  | base => exact fun _ => le_rfl
  | succ w h ih => exact fun h1 => (F.fall w (by omega) (by omega) f hf).1.trans (ih (by omega))

/-- **Of two followers beside the nearest one that are exactly on their rows under one height with older targets below, one was called for a wrong rank.** -/
theorem nearMeetsLeft_pair (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (st : s₀ ≤ t) (hf : f ∈ H) (hg : g ∈ H) (fν : f ≠ ν) (κκ : κ g < κ f) (ef : y t f = L - ρ f) (eg : y t g = L - ρ g) (pf : z t f < y t f)
    (true : ∀ x, s₀ ≤ x → x < t → Cal H ρ κ M C S f (y x) (P x) (v x) (z (x + 1) f) → y x ν + ρ ν - ρ f ≤ z (x + 1) f) : False := by
  obtain ⟨x, h0, h1, hc, e⟩ := nearMeetsLeft_call F hf t st le_rfl pf
  have h2 := true x h0 h1 hc
  obtain ⟨X, k, -, -, -, -, -, near, -, -⟩ := hc
  have h3 := near ν F.mem (F.min f hf fν)
  have h4 := near g hg κκ
  have h5 := nearMeetsLeft_fall F hg h0 t h1.le le_rfl
  rw [e] at h2
  linarith

/-- **Not three followers beside the nearest one are exactly on their rows under one height with older targets below.** -/
theorem nearMeetsLeft_three (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (st : s₀ ≤ t) (three : ∀ j ∈ H, j ≠ ν → ∃ f ∈ H, f ≠ ν ∧ f ≠ j) (nn : ∀ w, s₀ ≤ w → w ≤ t → 0 ≤ P w)
    {f₁ f₂ f₃ : Fin N} (n12 : f₁ ≠ f₂) (n13 : f₁ ≠ f₃) (n23 : f₂ ≠ f₃) (h : ∀ f, f = f₁ ∨ f = f₂ ∨ f = f₃ → f ∈ H ∧ f ≠ ν ∧ y t f = L - ρ f ∧ z t f < y t f) : False := by
  obtain ⟨q₀, W⟩ := nearMeetsLeft_wrong F three nn
  have two : ∀ f g, f = f₁ ∨ f = f₂ ∨ f = f₃ → g = f₁ ∨ g = f₂ ∨ g = f₃ → f ≠ g → f ≠ q₀ → g ≠ q₀ → False := fun f g hf hg ne fq gq => by
    obtain ⟨a1, a2, a3, a4⟩ := h f hf
    obtain ⟨b1, b2, b3, b4⟩ := h g hg
    rcases lt_trichotomy (κ f) (κ g) with k | k | k
    · exact nearMeetsLeft_pair F st b1 a1 b2 k b3 a3 b4 (W g b1 b2 gq)
    · exact ne (F.fan.key f a1 g b1 k)
    · exact nearMeetsLeft_pair F st a1 b1 a2 k a3 b3 a4 (W f a1 a2 fq)
  by_cases h1 : f₁ = q₀
  · exact two f₂ f₃ (by simp) (by simp) n23 (fun h => n12 (h1.trans h.symm)) fun h => n13 (h1.trans h.symm)
  by_cases h2 : f₂ = q₀
  · exact two f₁ f₃ (by simp) (by simp) n13 h1 fun h => n23 (h2.trans h.symm)
  · exact two f₁ f₂ (by simp) (by simp) n12 h1 h2

end numbers

section time

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Snd Duo)
open SevenRowGroups (offs_base)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenSeenService (halfOf mem_half far below)
open SevenLastHomeOutLess (Fo Hues)
open SevenLastHomeOutNone (Calm still_or_out noneEpochs)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OutLeft)
open SevenLastHomeOutMisread (kept_or_took rest_or_since first_call Only Took LowReads)
open SevenLastHomeOutLowReads (Corner Crew cap_ex many_of drop_or_took took_near took_hue)
open SevenLastHomeOutCorner (Stage hue_of)
open SevenLastHomeOutNearBoth (NearBothOut NearBothHome nearBoth_over_or_out)
open SevenLastHomeOutBack (Past Falsely goneEpochs)
open SevenLastHomeOutCalled
open SevenLastHomeOutFoll (HalfHolds Ended AtEnd Meets FollLeft)
open SevenLastHomeOutMeets
open SevenLastHomeOutHalfway (Apart)
open SevenLastHomeOutHalf (low_apart lowEpochs steepMoves halfEpochs SunkHalf sunkHalf_of apart_symm)
open SevenLastHomeOutHalfServed (HalfStep halfStep_of servedStepEpochs two_not_apart)
open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutNearMeets

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f g ν : Fin w.1.n}
  {s t v σ τ T T₁ N J : ℕ} {H B X : ℝ}

/-! ## 2. `Corner` at the first last step is followed by no homecoming -/

/-- **After `Corner` a follower with a place at `h'` or higher and at rest at `t` stays there**: a homecoming from `t` on would need a last signal for it, read beside `ν` at `h' - 3/4` or lower. -/
theorem nearMeetsLeft_old (h : Corner r α c b' l l' ν X t) (C : NearMeetsCome r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n10 : 10 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (hf : Fo r α c f) (of : Own b' (plc r α c 0 f).1) (fν : f ≠ ν) (hi : (plc r α c t l').2 ≤ (plc r α c t f).2) :
    (tgt r α c t f).2 < (plc r α c t f).2 := by
  have D := O.duo
  have hE' : r.EpochsBetween (N + 2 + 1) t T := epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega)
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [C.home, offs_base D.b0'])
  have hi' := SevenLooseHalt.inner_of tm (mem_half.1 h.near.1).1
  have hν : Fo r α c ν := D.inner 0 hi'
  have own : Own b' (plc r α c 0 ν).1 := by rw [D.column 0 hi']; exact (mem_half.1 h.near.1).2
  obtain ⟨c₁, H₁⟩ := cap_ex D (.inl rfl) l ν
  obtain ⟨c₂, H₂⟩ := cap_ex D (.inr rfl) l' ν
  have sink := (SevenLastHomeJoin.at_step O (by omega) hB hN K st first hE').1
  have W : Crew r α c b b' l l' ν c₁ c₂ t σ := ⟨H₁, H₂, hν, fun g hg => sink g (D.inner t hg),
    fun g hg v h1 h2 hl => drop_or_took O (by omega) (C.place D h1 h2.le) hg hl, fun i j => many_of D n10 ν c₁ c₂ i j⟩
  have S : Stage r α c b b' l l' ν c₁ c₂ t σ := ⟨W, h.near, own, h.low, ⟨_, _, h.reads⟩, hue_of h D tm, h.sole, h.order, fun v h1 h2 h3 => by
      rcases still_or_out D C.home C.out C.calm v h1 h2.le with h | h
      · rw [h]
      · rw [h3, offs_base D.b0'] at h
        exact absurd h (lt_irrefl _),
    fun v h1 h2 hl => kept_or_took O (by omega) (C.place D h1 h2.le) hν (.inl own) hl⟩
  refine lt_of_le_of_ne (sink f (D.inner t hf)) fun rest => ?_
  have only : Only r α c f t σ := fun v h1 h2 hl => kept_or_took O (by omega) (C.place D h1 h2.le) hf (.inl of) hl
  rcases rest_or_since D rest only σ C.le le_rfl with ⟨h1, -⟩ | ⟨v, _, _, tv, F, -⟩
  · have h2 := h1 σ C.le le_rfl
    have h3 := (S.below D σ C.le le_rfl).1
    rw [C.back.1 f (D.inner σ hf)] at h2
    rw [C.back.1 ν (D.inner σ hν)] at h3
    linarith
  · obtain ⟨x, a, Y, tx, xσ, M, keep⟩ := first_call D rest only ⟨v, tv, F.lt, F.took.look, F.took.new⟩
    have h1 := (took_near M D hf).1.2
    rw [keep x tx le_rfl] at h1
    have h2 := (abs_le.1 (M.views.others ν fν.symm (D.inner x hν).foll).1).1
    have h3 := (S.below D x tx xσ.le).1
    have order : (rk (palette w.1.col) (w.1.col l) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col l') := by exact_mod_cast h.order
    have h4 : (rk (palette w.1.col) (w.1.col l) : ℝ) ≤ rk (palette w.1.col) a := by
      rcases took_hue M D with rfl | rfl
      · exact le_rfl
      · linarith
    unfold gap rowOf at h2
    rw [S.hue] at h2
    unfold row at h1 h2
    linarith

/-- **Fourteen robots or more: after `Corner` at the first last step there is no homecoming** before `l'` has looked at one, whatever targets the followers have then. -/
theorem nearMeetsLeft_no_corner (C : NearMeetsCome r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n14 : 14 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) : ¬ Corner r α c b' l l' ν X t := fun h => by
  have D := O.duo
  obtain ⟨hB0, hR⟩ := O.rels hB
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  obtain ⟨s₀, h1, h2, h3, h4⟩ := SevenLastOutsideOld.restRooted_upto K st first
  have hE' : r.EpochsBetween (N + 2 + 1) t T := epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega)
  have L := SevenLooseReturn.loose_on (N := N) O hB0 hR (by linarith) hE' h2.loose (fun v h1 h2 h => h4 v h1 h2 (SevenLooseInner.LastRise.last h))
  have W : ∀ u, s₀ ≤ u → u ≤ t → SevenLastHomeInside.Within r α c b b' l l' u := fun u h5 h6 => by
    have h7 : ¬ (0 < offs b (plc r α c u l).1 ∨ 0 < offs b' (plc r α c u l').1) := fun h => by
      obtain ⟨v, hv, h⟩ := SevenLooseReturn.over_of_place_out D O.frame hB hN (L u h5 h6) h (epochs_earlier h6 hE)
      exact O.opn v hv h
    exact ⟨not_lt.1 fun h => h7 (.inl h), not_lt.1 fun h => h7 (.inr h)⟩
  have R := SevenLastHomeInside.raw_of (N := N) O (by omega) hB0 hR (by linarith) hE' h1 h3 L W h4
  have tm₀ := SevenLoosePending.team_le D ((W s₀ le_rfl h1).all D)
  have tm := SevenLoosePending.team_le D ((W t h1 le_rfl).all D)
  have hh : halfOf (plc r α c t) b' = halfOf (plc r α c s₀) b' := by
    ext g; rw [SevenSeenService.same_half tm₀ tm, mem_half]
  have col : ∀ {g} u, g ∈ halfOf (plc r α c s₀) b' → (plc r α c u g).1 = (plc r α c s₀ g).1 := fun {g} u hg => D.column u (SevenLooseHalt.inner_of tm₀ (mem_half.1 hg).1)
  obtain ⟨n1, n2⟩ := id h.near
  rw [hh] at n1 n2
  have card : 6 ≤ (halfOf (plc r α c s₀) b').card := nearMeets_half tm₀ D.even (by omega) (D.lead' s₀).1
  have out : ∀ A : Finset (Fin w.1.n), A.card ≤ 3 → 2 < (halfOf (plc r α c s₀) b' \ A).card := fun A hA => by
    have := Finset.le_card_sdiff A (halfOf (plc r α c s₀) b')
    omega
  have three : ∀ j ∈ halfOf (plc r α c s₀) b', j ≠ ν → ∃ f ∈ halfOf (plc r α c s₀) b', f ≠ ν ∧ f ≠ j := fun j _ _ => by
    obtain ⟨f, hf⟩ := Finset.card_pos.1 (lt_trans (by norm_num) (out {ν, j} (Finset.card_le_two.trans (by norm_num))))
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hf
    exact ⟨f, hf.1, hf.2⟩
  obtain ⟨g₁, g₂, ranks⟩ := h.ranks
  obtain ⟨f₁, m1, f₂, m2, f₃, m3, n12, n13, n23⟩ := Finset.two_lt_card.1 (out {ν, g₁, g₂} Finset.card_le_three)
  have fact : ∀ f ∈ halfOf (plc r α c s₀) b' \ {ν, g₁, g₂}, f ∈ halfOf (plc r α c s₀) b' ∧ f ≠ ν ∧ (plc r α c t f).2 = X - below w.1.col f ∧ (tgt r α c t f).2 < (plc r α c t f).2 := fun f hf => by
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hf
    obtain ⟨hf, fν, f1, f2⟩ := hf
    have inn := SevenLooseHalt.inner_of tm₀ (mem_half.1 hf).1
    have fo : Fo r α c f := D.inner 0 inn
    obtain ⟨r1, r2⟩ := ranks f fo fν f1 f2
    refine ⟨hf, fν, r2, nearMeetsLeft_old h C O hT (by omega) hB hN K st first hE home fo (by rw [D.column 0 inn]; exact (mem_half.1 hf).2) fν ?_⟩
    have r1 : (rk (palette w.1.col) (w.1.col f) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col l) := by exact_mod_cast r1
    have := h.level
    rw [r2]; unfold rowOf row; linarith
  have a1 := fact f₁ m1
  refine nearMeetsLeft_three (R.flow n1 (fun g hg gν => ?_) ⟨a1.1, a1.2.1⟩) h1 three (fun u h5 h6 => by have := (W u h5 h6).2; show 0 ≤ -offs b' (plc r α c u l').1; linarith) (L := X) n12 n13 n23 fun f hf => ?_
  · have := n2 g hg gν
    unfold far at this ⊢
    rwa [col t n1, col t hg] at this
  · rcases hf with rfl | rfl | rfl
    exacts [a1, fact _ m2, fact _ m3]

/-- **Fourteen robots or more: the half of `l'` holds `H` at the homecoming**, any number of colours, whatever is read. -/
theorem nearMeetsLeft_holds (C : NearMeetsCome r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n14 : 14 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (R : Reads r α c t X) (L : OutLeft r α c b b' l l' X t) : HalfHolds r α c b' H σ :=
  (nearMeets_holds C O hT n14 hB hN K st first hE home R L).resolve_left fun ⟨_, _, h⟩ => nearMeetsLeft_no_corner C O hT n14 hB hN K st first hE home h

/-! ## 3. The first look of `l'` from its end, beside its half on `H` with one colour or more -/

/-- **`l'` looks at `u` from its end, exactly at `(b', H)`, less than one epoch after `s`, and its half holds `H` then.**  It reads a homecoming on `H`; or it has a good view; or its new target is below its home line, and then its half does not hold `H` with two colours,
and the leaders are `Apart`: they share a colour that no follower has. -/
structure NearMeetsLeftLook (r : SepERun (axesAt δ) program w.1 w.junk) (α c b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (s u : ℕ) : Prop where
  soon : s ≤ u ∧ ¬ r.EpochsBetween 1 s u
  look : r.Looks u l'
  home : AtEnd r α c b' l' H u
  hold : HalfHolds r α c b' H u
  view : HomeX (plc r α c u) H ∨ Snd w.1.col (plc r α c u) l' ∨ (Below b' H (tgt r α c (u + 1) l') ∧ ¬ Split r α c b' H u ∧ Apart r α c l l')

/-- With two colours, and followers of both, the third view does not occur. -/
theorem NearMeetsLeftLook.two (h : NearMeetsLeftLook r α c b' l l' H s v) (h2 : (palette w.1.col).card = 2) (hu : Hues r α c) : HomeX (plc r α c v) H ∨ Snd w.1.col (plc r α c v) l' :=
  h.view.imp id fun h => h.resolve_right fun ⟨_, _, A⟩ => two_not_apart h2 hu A

/-- The epochs of `nearMeetsLeft_looks`. -/
def nearMeetsLeftLooks (n κ : ℕ) (ρ : ℝ) (J N S : ℕ) : ℕ := 1 + (goneEpochs J N + lowEpochs J N S (steepMoves n κ ρ))

/-- **`l'` rests at its end, and its half holds `H`**, with one colour or more: over in time, or `NearMeetsLeftLook` at its next look.  Nothing is asked of `l` nor of the old targets of the other followers.  (`half_serves` asks for two colours in the half.) -/
theorem nearMeetsLeft_looks (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (S : HalfHolds r α c b' H s) (h : AtEnd r α c b' l' H s)
    (hE : r.EpochsBetween (nearMeetsLeftLooks w.1.n (palette w.1.col).card (δ / α) J N (SevenStartEnds.size δ w.1)) s T) : ∃ u ≤ T, NearMeetsLeftLook r α c b' l l' H s u := by
  have D := O.duo
  obtain ⟨g, k, q, C, F⟩ := S
  unfold nearMeetsLeftLooks at hE
  obtain ⟨u, ⟨u', E, hu⟩, hE⟩ := epochs_add 1 hE
  have hu : u' ≤ u := hu
  have hT := epochs_le hE
  obtain ⟨v, v1, v2, v3, -⟩ := SevenLooseCut.next_look D E l'
  have hx : ∃ v, s ≤ v ∧ r.Looks v l' := ⟨v, v1, v3⟩
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = Nat.find hx := ⟨_, rfl⟩
  obtain ⟨s1, s2⟩ : s ≤ σ ∧ r.Looks σ l' := hσ ▸ Nat.find_spec hx
  have before : ∀ x, s ≤ x → x < σ → ¬ r.Looks x l' := fun x a1 a2 a3 => Nat.find_min hx (hσ ▸ a2) ⟨a1, a3⟩
  have σv : σ ≤ v := hσ ▸ Nat.find_min' hx ⟨v1, v3⟩
  have run : ∀ τ, s ≤ τ → τ ≤ σ → AtEnd r α c b' l' H τ ∧ Holds r α c H g k q τ := by
    intro τ hτ
    induction τ, hτ using Nat.le_induction with
    | base => exact fun _ => ⟨h, F⟩
    | succ τ hτ ih =>
      intro a
      obtain ⟨⟨i1, i2⟩, i3⟩ := ih (by omega)
      have o : 0 ≤ offs b' (plc r α c τ l').1 := by rw [i1]; exact (offs_base D.b0').ge
      refine ⟨?_, i3.next C O (by omega) o⟩
      rcases D.one τ l' with ⟨β, -, -, e1, e2⟩ | ⟨hl, -⟩
      · unfold AtEnd
        rw [e1, e2, i1, i2]
        exact ⟨by unfold partWay; exact Prod.ext (by simp) (by simp), rfl⟩
      · exact absurd hl (before τ hτ (by omega))
  obtain ⟨r1, r2⟩ := run σ s1 le_rfl
  have ben : Beneath b' H (plc r α c σ l') := by rw [r1.1]; exact beneath_end b' H D.b0'
  have soon : s ≤ σ ∧ ¬ r.EpochsBetween 1 s σ := ⟨s1, fun ⟨x, E', hx⟩ => by
    have hx : x ≤ σ := hx
    obtain ⟨y, y1, y2, y3, -⟩ := SevenLooseCut.next_look D E' l'
    exact before y y1 (by omega) y3⟩
  refine ⟨σ, by omega, soon, s2, r1, ⟨g, k, q, C, r2⟩, ?_⟩
  by_cases hH : ∃ H, HomeX (plc r α c σ) H
  · obtain ⟨H', hh⟩ := hH
    obtain rfl : H = H' := r2.1.1.symm.trans (hh.1 g (D.inner σ C.foll.1))
    exact .inl hh
  by_cases hS : Snd w.1.col (plc r α c σ) l'
  · exact .inr (.inl hS)
  have low := look_end O (by omega) s2 hH hS C.foll.1 r2.1.1 r1.1
  have ben' : Beneath b' H (plc r α c (σ + 1) l') := by rw [(D.look s2).2.1]; exact ben
  have r3 := r2.next C O (by omega) ben.1
  have E1 := epochs_earlier (show σ + 1 ≤ u by omega) hE
  refine .inr (.inr ⟨low, fun ⟨g', k', q', C', F', ne'⟩ => ?_, apart_symm (low_apart O.symm n8 hB.symm hN hJ ⟨g, k, q, C, r3⟩ ben' low E1)⟩)
  exact low_ends O hB hN hJ ⟨g', k', q', C', F'.next C' O (by omega) ben.1, ne'⟩ ben' low (epochs_fewer E1 (Nat.le_add_right _ _))

/-! ## 4. The residual of case B -/

/-- **What is left of `Meets` at `τ`**: as `NearMeetsState`, but for fourteen robots or more without `Corner`, so `NearMeetsEnd` at `τ`; and if `l'` is at its end there, `NearMeetsLeftLook` at its next look. -/
structure NearMeetsLeftState (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (σ τ T : ℕ) : Prop where
  meets : MeetsLeft r α c b b' l l' H σ τ T
  sunk : SunkHalf r α c b b' l l' τ T ∧ SunkHalf r α c b' b l' l τ T
  half : HalfStep r α c b b' l l' τ T ∧ HalfStep r α c b' b l' l τ T
  wide : 14 ≤ w.1.n → NearMeetsEnd r α c b b' l l' H τ ∧ (AtEnd r α c b' l' H τ → ∃ u ≤ T, NearMeetsLeftLook r α c b' l l' H τ u)

/-- **`NearMeetsLeftState` is contained in `NearMeetsState`.** -/
theorem NearMeetsLeftState.nearMeetsState (h : NearMeetsLeftState r α c b b' l l' H σ τ T) : NearMeetsState r α c b b' l l' H t σ τ T :=
  ⟨h.meets, h.sunk, h.half, fun n14 => .inr (h.wide n14).1⟩

/-- **What is left of `OldFoll` at the homecoming at `σ`**: as `NearMeetsFoll`, with `NearMeetsLeftState`; and for fourteen robots or more the half of `l'` holds `H` at `σ`. -/
structure NearMeetsLeftFoll (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t σ T : ℕ) : Prop where
  old : OldFoll r α c b b' l l' H σ
  aim : Past b H (tgt r α c σ l) → ¬ HalfHolds r α c b H σ
  some : ∃ g, Fo r α c g ∧ (tgt r α c σ g).2 = H
  few : ∀ F : Fin 3 → Fin w.1.n, Function.Injective F → (∀ j, Fo r α c (F j) ∧ Own b' (plc r α c 0 (F j)).1) → (∀ j, (tgt r α c t (F j)).2 = (plc r α c t (F j)).2) → ∃ j, At r α c H σ (F j)
  hold : 14 ≤ w.1.n → HalfHolds r α c b' H σ
  why : Ended r α c b b' l l' σ T ∨ ∃ τ ≤ T, NearMeetsLeftState r α c b b' l l' H σ τ T

/-- **`NearMeetsLeftFoll` is contained in `NearMeetsFoll`.** -/
theorem NearMeetsLeftFoll.nearMeetsFoll (h : NearMeetsLeftFoll r α c b b' l l' H t σ T) : NearMeetsFoll r α c b b' l l' H t σ T :=
  ⟨h.old, h.aim, h.some, h.few, h.why.imp id fun ⟨τ, h1, h2⟩ => ⟨τ, h1, h2.nearMeetsState⟩⟩

/-- The epochs of `nearMeetsLeft_foll`. -/
def nearMeetsLeftEpochs (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := nearMeetsEpochs n κ ρ B J N S + nearMeetsLeftLooks n κ ρ J N S

/-- **`FollLeft` after the first last step**: over in time, or `NearMeetsLeftFoll`. -/
theorem nearMeetsLeft_foll (C : NearMeetsCome r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (R : Reads r α c t X) (L : OutLeft r α c b b' l l' X t) (hσ : σ ≤ T₁) (F : FollLeft r α c b b' l l' H σ T₁)
    (hE' : r.EpochsBetween (nearMeetsLeftEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) : NearMeetsLeftFoll r α c b b' l l' H t σ T := by
  have hT := epochs_le hE'
  have sT := hσ.trans hT
  obtain ⟨g, hg, gH⟩ := nearMeets_some C O sT n8 hB hN K st first hE home R L
  have hold := fun n14 => nearMeetsLeft_holds C O sT n14 hB hN K st first hE home R L
  refine ⟨F.old, F.aim, ⟨g, hg, gH⟩, nearMeets_few C O sT, hold, ?_⟩
  rcases F.why with h | ⟨τ, a1, ⟨-, M⟩ | ⟨h, -⟩⟩
  · exact .inl (h.mono le_rfl hT)
  swap
  · exact absurd gH (h g hg)
  right
  have hE' := epochs_earlier a1 hE'
  unfold nearMeetsLeftEpochs nearMeetsEpochs at hE'
  have E0 := epochs_fewer hE' (Nat.le_add_left _ _)
  have hE' := epochs_fewer hE' (Nat.le_add_right _ _)
  have E1 := epochs_fewer hE' (Nat.le_add_right _ _)
  have E2 := epochs_fewer hE' ((Nat.le_add_right _ _).trans (Nat.le_add_left _ _))
  have E3 := epochs_fewer hE' ((Nat.le_add_right _ _).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)))
  have E4 := epochs_fewer hE' ((Nat.le_add_left _ _).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _)))
  refine ⟨τ, a1.trans hT, meets_left O n8 hB hN hJ C.back M E1, ⟨sunkHalf_of O n8 hB hN hJ E3, sunkHalf_of O.symm n8 hB.symm hN hJ E3⟩,
    ⟨halfStep_of O n8 hB hN hJ E4, halfStep_of O.symm n8 hB.symm hN hJ E4⟩, fun n14 => ?_⟩
  have G := nearMeets_end O n8 hB hN hJ F.old.1 (hold n14) M E2
  exact ⟨G, fun h => nearMeetsLeft_looks O n8 hB hN hJ G.hold h E0⟩

/-- **What is left of `NearMeetsOut`**: with `NearMeetsLeftFoll` for the old targets of followers; `OldLead` and `Falsely` as they are. -/
structure NearMeetsLeftOut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, NearMeetsLeftFoll r α c b b' l l' H t σ T ∨ OldLead r α c b b' l l' H σ T) ∧ (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      Falsely r α c b b' l l' σ T ∧ ¬ TwoIn r α c b)

/-- **`NearMeetsLeftOut` is contained in `NearMeetsOut`.** -/
theorem NearMeetsLeftOut.nearMeetsOut (h : NearMeetsLeftOut r α c b b' l l' X t T) : NearMeetsOut r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp (fun h => h.nearMeetsFoll) id⟩, h4⟩) id⟩

/-- `NearBothOut` up to `T₁`, and `nearMeetsLeftEpochs` more: over in time, or `NearMeetsLeftOut`. -/
theorem nearMeetsLeft_out_of (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : NearBothOut r α c b b' l l' X t T₁)
    (hE' : r.EpochsBetween (nearMeetsLeftEpochs w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) T₁ T) : NearMeetsLeftOut r α c b b' l l' X t T := by
  have hT := epochs_le hE'
  have L : OutLeft r α c b b' l l' X t := h.old.old.old
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3.trans hT⟩, h4, ?_⟩
  rcases h5 with ⟨⟨H, h5⟩, calm, h6⟩ | ⟨H, h5, h6, τ, h7, h8, h9⟩
  · exact .inl ⟨⟨H, h5.imp (fun h => nearMeetsLeft_foll ⟨by omega, home', L.out, calm, h.1.old.1.home⟩ O n8 hB hN hJ K st first hE home R L h3 h.1 hE')
      fun h => SevenLastHomeOutFoll.oldLead_mono h hT⟩, calm, h6⟩
  · refine .inr ⟨⟨H, h5, h6, τ, h7, h8.trans hT, h9⟩, fun h2 => drop_split O n8 hB hN hJ h2 h5 (epochs_earlier h3 (epochs_fewer hE' ?_))⟩
    unfold nearMeetsLeftEpochs nearMeetsEpochs nearMeetsEndEpochs; omega

/-- The epochs of `nearMeetsLeft_over_or_out`. -/
def nearMeetsLeftAll (n κ : ℕ) (ρ B : ℝ) (J N S : ℕ) : ℕ := noneEpochs n κ ρ B J N S + nearMeetsLeftEpochs n κ ρ B J N S

/-- **`OutLeft` at the first last step: over in time or `NearMeetsLeftOut`**, any even `n ≥ 8`, any colours. -/
theorem nearMeetsLeft_over_or_out (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (nearMeetsLeftAll w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ NearMeetsLeftOut r α c b b' l l' X t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold nearMeetsLeftAll at hE
  have hE₀ : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold noneEpochs; omega)
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases nearBoth_over_or_out D n8 hF hB hN hJ K st first hE₁ home home' R h with ⟨v, hv, h⟩ | h
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (nearMeetsLeft_out_of O n8 hB hN hJ K st first hE₀ home home' R h hE₂)

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `NearMeetsLeftOut`, or `InLess` as it is. -/
def NearMeetsLeftHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (NearMeetsLeftOut r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`NearMeetsLeftHome` is contained in `NearMeetsHome`.** -/
theorem NearMeetsLeftHome.nearMeetsHome (h : NearMeetsLeftHome r α c b b' l l' t T) : NearMeetsHome r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp NearMeetsLeftOut.nearMeetsOut id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `NearMeetsLeftHome` for one of the leaders. -/
theorem nearMeetsLeft_over_or_home (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (nearMeetsLeftAll w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ NearMeetsLeftHome r α c b b' l l' t T ∨ NearMeetsLeftHome r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  unfold nearMeetsLeftAll at hE
  have hE₀ : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold noneEpochs; omega)
  obtain ⟨T₁, hE₁, hE₂⟩ := epochs_add _ hE
  rcases SevenLastHomeOutNearBoth.nearBoth_over_or_home D n8 hF hB hN hJ K st first St home home' off hE₁ with ⟨v, hv, h⟩ | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl ⟨v, hv.trans (epochs_le hE₂), h⟩
  · exact .inr (.inl ⟨X, R, h.imp (fun h => nearMeetsLeft_out_of O n8 hB hN hJ K st first hE₀ home home' R h hE₂) id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (fun h => nearMeetsLeft_out_of O.symm n8 hB.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first hE₀ home' home R h hE₂) id⟩)

end time

end SevenLastHomeOutNearMeetsLeft

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

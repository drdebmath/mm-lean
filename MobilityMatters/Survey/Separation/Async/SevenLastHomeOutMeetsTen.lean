module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeOutMeetsLook

@[expose] public section

/-!
# Even teams, case B with both leaders home, the target of `l'` outside: no `Corner` for `n = 10`

Hub task 8062, after 8044 (`SevenLastHomeOutMeetsLook.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH); not the printed
program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result**: item (3) of the task, `NearMeetsLookTen`, is closed: it does not occur before a homecoming.  Items (1), (2) and (4), the good view of `l'` at its end, `l'` going
down below its line, and `HalfHolds` for `n = 12`, are **open**, and nothing new is proved about them.

The first last step is at `t`: both leaders are exactly on their base columns, a height is read, and `l'` has its target outside, on its height `h'` (`OutLeft`).  At `σ` there is a homecoming on `H`, and `l'` looked at none between `t` and `σ` (`NearMeetsCome`).
`NearMeetsLookTen` is a condition on the state at `t`: ten robots and `Corner`; the half of `l'` is `ν`, the follower nearest to `b'`, one follower `p` on its row under the height `X` that `ν` reads, with an older target below it, and two others `i`, `j`; and the whole half of
`l` is on its rows under `X`, with ranks less than the one of `l`.

## Results

1. **`nearMeetsTen_pattern`**, one half in numbers: from a rest on, as long as the leader is not outside, one pattern with three ranks does not occur.
2. **`nearMeetsTen_none`**: `NearMeetsLookTen` at the first last step is not followed by a homecoming.  **`nearMeetsTen_no_corner`**: so for `n ≥ 10` there is no `Corner` before a homecoming (8044 has this for `n ≥ 12`).
3. **`nearMeetsTen_rest`**, **`nearMeetsTen_one_on`**: so for `n ≥ 10` all followers of the half of `l'` but one rest at `t`, and at least one of this half rests on `H` at `σ`.
4. **The residual** (`nearMeetsTen_over_or_out`, and `nearMeetsTen_over_or_home` for case B with both leaders home): over in time, or `NearMeetsTenOut`: as `NearMeetsLookOut`, without the alternative `NearMeetsLookTen`, and with result 3.  It is contained in
   `NearMeetsLookOut`, and `NearMeetsTenHome` in `NearMeetsLookHome`.  The numbers of epochs are the ones of 8024.

## Why

* **One state.**  In the view of `ν` a follower is off its row only as the closest one of the colour of a leader.  No other follower has the colour of `l`, and `ν`, which takes the colour of `l'`, is nearer to `b'`.  So all others are exactly on their rows under `X`
  (`nearMeetsTen_rows`).  If `i` had a rank below the one of `l`, it would have an older target below it (`nearMeetsLeft_old`) beside `p`, which 8044 excludes.  So only `i`, `j` and `l'` have ranks above the one of `l`; each colour occurs twice, so these three have one
  colour, and `l'` has the next rank after `l`.  Now `ν` is at most `1/4` below the row that it reads, at most `1/3` above its own row under `h'`, and `h' + rk l ≤ X + 1/2`; so `rk l ≤ 2` (`nearMeetsTen_window`).  As `p` has a smaller rank, `rk l = 2`: `p` has the
  rank 1 and is at `X - 3/2`, `i` and `j` have the rank 3 and are at `X - 7/2`, and `ν` has the rank 2 and is between `X - 15/4` and `X - 11/3`.
* **The last call of `p`**, at `c`, is under some `L`, and `ν` is at `L - 5/2` then.
  * *`L < X`* (`nearMeetsTen_low`).  Then `i` and `j` are still on `L`, and farther than `p`.  Both had their calls to `X - 7/2` before `c`, because `p` is on its row at these calls.  The farther one was called when the nearer one was on its row, so under `L + 7/2` or more, and
    for a wrong rank; so `p` and the nearer one are called for no wrong rank, and both start on their rows under this height.  As long as they are there, all calls are under it, `ν` is at most `7/2` below it (`nearMeetsTen_keep`), and neither of the two gets a lower target.
    But the nearer one does.
  * *`L ≥ X`* (`nearMeetsTen_high`).  This call is for a wrong rank, so `i` and `j` are called for no wrong rank, and from the first call on the leader is in the disc or on its rim (`nearMeetsLook_first`).  Take the first target of `ν` below `X - 7/2`.  Its call is under
    some `L₂ < X`, with `p`, `i` and `j` on `L₂`, and `ν` is below `X - 5/2`.  At the call of `i` to `X - 7/2` or lower, `j` is not on its row, so `j` is farther than `i`; and the other way round.

## Status

*Flow* is `F : Flow` (the events of one half from a rest at `s₀` to `t`, in numbers), *Inside* is `nn` (the leader is not outside from `s₀` to `t`), *Three* is `M3` (three ranks at most).
*Half* is `hp`, `hi`, `hj`, `pν`, `iν`, `jν`, `pi`, `pj`, `ij` (`p`, `i`, `j` are different followers of the half, beside `ν`), *Ranks* is `kν`, `kp`, `ki`, `kj` (the ranks 2, 1, 3, 3), *Depths* is `rν`, `rp`, `ri`, `rj` (the depths `5/2`, `3/2`, `7/2`, `7/2` of the rows),
*Places* is `ep`, `ei`, `ej` (`p`, `i`, `j` are on their rows under `X` at `t`).
*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).
*Low* is `hB : Low` (at the start no leader is more than `B` over a robot) and `hN` (a lower bound for `N`); *Bounds* is Low, `hF : IsFrame` and `hJ` (a lower bound for `J`).  *Eight*, *Ten*, are `8 ≤ n`, `10 ≤ n`.
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Late* is `hE` with `outEpochs N` epochs between `t` and `T`.  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Read* is `R : Reads r α c t X`.
*Come* is `C : NearMeetsCome` with `hT : σ ≤ T`; it contains that `l'` is home at `t`.

| Statement | Hypotheses | Status |
|---|---|---|
| **`nearMeetsTen_over_or_home`** | Duo, Eight, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` (`nearMeetsLeftAll` epochs) | PROVED: over in time, or `NearMeetsTenHome` for one of the two leaders |
| **`nearMeetsTen_over_or_out`** | Duo, Eight, Bounds, Rooted, `hE` (`nearMeetsLeftAll` epochs), Home, Read, `h : OutLeft` | PROVED: over in time, or `NearMeetsTenOut` |
| `nearMeetsTen_out_of` | Open, Low, Rooted, Late, Home, `h : NearMeetsLookOut` | PROVED: `NearMeetsTenOut` |
| `NearMeetsTenFoll.nearMeetsLookFoll`; `NearMeetsTenOut.nearMeetsLookOut`; `NearMeetsTenHome.nearMeetsLookHome` | the residual `h` | PROVED: the one of 8044 |
| **`nearMeetsTen_one_on`** | Come, Open, Ten, `home`, `h : NearMeetsLookRest` at `t` | PROVED: a follower of the half of `l'` rests on `H` at `σ` |
| **`nearMeetsTen_rest`** | Come, Open, Ten, Low, Rooted, Late, `home`, Read, `L : OutLeft` | PROVED: `NearMeetsLookRest` at `t` |
| **`nearMeetsTen_no_corner`** | Come, Open, Ten, Low, Rooted, Late, `home` | PROVED: not `Corner` at `t` |
| **`nearMeetsTen_none`** | Come, Open, Low, Rooted, Late, `home` | PROVED: not `NearMeetsLookTen` at `t` |
| `nearMeetsTen_past` | Open, Eight, Low, Rooted, Late, `near : NearOne` (`ν`), Three, Half, Ranks, Places, `eν`, `eν'` (`ν` is below `X - 7/2`, and above `X - 6`), `pp` (the target of `p` is below it) | PROVED: contradiction |
| `nearMeetsTen_window` | `h : Corner`, `hue` (`ν` has the colour of `l`), `kp` (some robot has a rank below the one of `l`), `top` (`l'` has the next rank after `l`) | PROVED, one state |
| `nearMeetsTen_rows` | `h : Corner`, Duo, `hν`, `own` (`ν` is a follower of the half of `l'`), `hf`, `fν` (another follower) | PROVED, one state |
| **`nearMeetsTen_pattern`** | Flow, `st` (`s₀ ≤ t`), Inside, Three, Half, Ranks, Places, `eν`, `eν'`, `pp` | PROVED: contradiction |
| `nearMeetsTen_low` | Flow, Inside, Three, Half, Depths, Places, `sc`, `ct` (`s₀ ≤ c < t`), `LX`, `XL` (`X - 7/2 < L < X`), `cν` (`ν` is at `L - 5/2` at `c`), `ci`, `cj` (`i`, `j` are at `L` at `c`), `κi`, `κj` (they are farther than `p`) | PROVED: contradiction |
| `nearMeetsTen_high` | Flow, Inside, Three, Half, Depths, Places, `eν`, `sc`, `ct`, `XL` (`X ≤ L`), `cν`, `hc` (a call of `p` at `c`), `low` (with a target below `X - 3/2`) | PROVED: contradiction |
| `nearMeetsTen_keep` | Flow, Three, `hp`, `hi`, `pν`, `iν`, `rp`, `ri`, `wt`, `sw` (`s₀ ≤ w ≤ t`), `h0` (`ν` is at `L - 7/2` or higher at `s₀`), `on` (`p`, `i` are on their rows under `L` up to `w`) | PROVED, over time |
| `nearMeetsTen_level` | `F : Fan`, `G : Signs`, `h₀` (a point of the circle under `L₀`), `hf`, `k1`, `k2` (a follower and a rank), `h` (its signal point under `L₂` is in the disc under `L` or on its rim) | PROVED, numbers |
| `nearMeetsTen_call` | Flow, `hf`, `h0` (the place at `s₀` does not have `Q`), `sw`, `wt` (`s₀ ≤ w ≤ t`), `hQ` (the target at `w` has `Q`) | PROVED, over time |
| `NearMeetsTenFoll`, `NearMeetsTenOut`, `NearMeetsTenHome` | | DEFINED |

All of this is proof; no simulation, no search and no other computation was run.  `nearMeetsTen_past` has the steps of the proof of `nearMeetsLook_pending`.  The accepted files are not changed.

**Not covered.**

* **Item (1), the good view of `l'` at its end** (`NearMeetsLeftLook`), and a homecoming on `H` there: not shown to be over in time, and no admitted run is given.  Nothing new here.
* **Item (2), `l'` below its line, going down**: after that look, or on its way straight down at `τ` (three colours or more, the leaders `Apart`).  Nothing new here.
* **Item (3) for `n = 8`**: nothing new.  `corner_of_low` asks for ten robots, so for `n = 8` the reduction does not give `Corner`; a low misreading of `ν` (`LowReads`) stays as it is in 8024.
* **Item (4), `Meets` for `n = 10, 12`**: that the half of `l'` holds `H` at `σ` (`HalfHolds`) is proved for `n ≥ 14` only.  For `n = 12` two resting followers on `H` are known, for `n = 10` one, and three are needed; so `NearMeetsEnd` and the look of `l'` at its end are not
  known for `n ≤ 12`.
* In all of these the other leader `l` may be inside, or above `H`, and followers of both halves may have old targets.
* The later reductions of `HalfAway`, `StuckOld`, `Reunion` and the false starts are not joined.  **`Ended`**, **`OldLead`** and **`Falsely`** (the half of `l` with one colour) are taken over as they are.
* **Strictness**: the residuals are contained in the old ones; that they are strictly smaller is not proved.  What was taken out, `NearMeetsLookTen`, does not occur in an open run.  Whether `NearMeetsTenOut` occurs at a first last step is not known.
* `NearMeetsLookRest` is a condition on the state at `t`; `NearMeetsTenOut` as a whole is not a condition on one state, as `NearMeetsLeftState` also names later states.
* **The target of `l'` strictly inside**: `InLess` is taken over as it is.  If the targets of both leaders are off their base columns, `NearMeetsTenHome` is stated for one only.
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

namespace SevenLastHomeOutMeetsTen

/-! ## 1. One half of four followers: the pattern that is left of `Corner` does not occur -/

section numbers

open SevenLastHomeInside (Signs Move Cal Flow)
open SevenLastManyStates (Disc Rim same_point)
open SevenLastHomeOutNearMeetsLeft (nearMeetsLeft_wrong nearMeetsLeft_call nearMeetsLeft_fall)
open SevenLastHomeOutMeetsLook (nearMeetsLook_point nearMeetsLook_first)

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {M : ℕ} {C S : Fin N → ℕ → ℝ} {ν f p i j : Fin N}
  {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ t c w : ℕ} {L L₂ X P₀ v₀ L₀ : ℝ}

/-- **The first target of `f` with a property `Q`** that its place at `s₀` does not have was given by a call. -/
theorem nearMeetsTen_call (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hf : f ∈ H) (Q : ℝ → Prop) (h0 : ¬ Q (y s₀ f)) (sw : s₀ ≤ w) (wt : w ≤ t) (hQ : Q (z w f)) :
    ∃ x, s₀ ≤ x ∧ x < w ∧ Cal H ρ κ M C S f (y x) (P x) (v x) (z (x + 1) f) ∧ Q (z (x + 1) f) ∧ ¬ Q (z x f) := by
  have hex : ∃ m, s₀ ≤ m ∧ Q (z m f) := ⟨w, sw, hQ⟩
  obtain ⟨m0, m1⟩ := Nat.find_spec hex
  have mw : Nat.find hex ≤ w := Nat.find_min' hex ⟨sw, hQ⟩
  have min : ∀ u, s₀ ≤ u → u < Nat.find hex → ¬ Q (z u f) := fun u h1 h2 h => Nat.find_min hex h2 ⟨h1, h⟩
  generalize Nat.find hex = m at m0 m1 mw min
  have ms : m ≠ s₀ := fun h => h0 (by rw [← F.root.2 f hf, ← h]; exact m1)
  obtain ⟨x, rfl⟩ : ∃ x, m = x + 1 := ⟨m - 1, by omega⟩
  have hx := min x (by omega) (by omega)
  exact ⟨x, by omega, by omega, (F.foll x (by omega) (by omega) f hf).resolve_left fun h => hx (h ▸ m1), m1, hx⟩

/-- **A signal point under `L₂`** that is in the disc under the level `L`, or on its rim: this level is not above `L₂`. -/
theorem nearMeetsTen_level (F : SevenLooseCut.Fan H A d ρ κ) (G : Signs H A d ρ κ rnk M C S) (h₀ : 0 < P₀ ∧ v₀ < L₀ ∧ P₀ ^ 2 + (L₀ - v₀) ^ 2 = 1 / 9) (hf : f ∈ H) {k : ℕ} (k1 : 1 ≤ k) (k2 : k ≤ M)
    (h : Disc L (C f k) (L₂ - S f k) ∨ Rim H A d P₀ v₀ L₀ L (C f k) (L₂ - S f k)) : L ≤ L₂ := by
  obtain ⟨c0, c1, c2⟩ := G.pos f hf k k1 k2
  by_contra hL
  push Not at hL
  rcases h with ⟨h, h5, h6, -, h7⟩ | h
  · nlinarith
  · obtain ⟨-, h2, h3⟩ := h.nums F h₀
    nlinarith

/-- **While two followers of the ranks 1 and 3 are on their rows under `L`** every call of `ν` is under `L`, and three ranks do not lead it below `L - 7/2`. -/
theorem nearMeetsTen_keep (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (M3 : M ≤ 3) (hp : p ∈ H) (hi : i ∈ H) (pν : p ≠ ν) (iν : i ≠ ν) (rp : ρ p = 3 / 2) (ri : ρ i = 7 / 2) (wt : w ≤ t) (sw : s₀ ≤ w)
    (h0 : L - 7 / 2 ≤ y s₀ ν) (on : ∀ u, s₀ ≤ u → u ≤ w → y u p = L - 3 / 2 ∧ y u i = L - 7 / 2) : L - 7 / 2 ≤ y w ν := by
  by_contra h
  push Not at h
  obtain ⟨x, x0, x1, ⟨L₅, k, k1, k2, -, -, oth, -, -, land⟩, hz, -⟩ := nearMeetsTen_call F F.mem (· < L - 7 / 2) (not_lt.2 h0) sw wt ((F.sink w sw wt ν F.mem).trans_lt h)
  obtain ⟨o1, o2⟩ := on x x0 x1.le
  have k3 : (k : ℝ) ≤ 3 := by exact_mod_cast k2.trans M3
  have e : L₅ = L := by rcases oth p hp pν with a | a <;> rcases oth i hi iν with a' | a' <;> rw [o1] at a <;> rw [o2] at a' <;> linarith
  replace hz : z (x + 1) ν < L - 7 / 2 := hz
  linarith

/-- **Case A**: the last call of `p`, at `c`, is under a height `L` below `X`, with `i` and `j` still on `L`. -/
theorem nearMeetsTen_low (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (nn : ∀ w, s₀ ≤ w → w ≤ t → 0 ≤ P w) (M3 : M ≤ 3) (hp : p ∈ H) (hi : i ∈ H) (hj : j ∈ H)
    (pν : p ≠ ν) (iν : i ≠ ν) (jν : j ≠ ν) (pi : p ≠ i) (pj : p ≠ j) (ij : i ≠ j) (rν : ρ ν = 5 / 2) (rp : ρ p = 3 / 2) (ri : ρ i = 7 / 2) (rj : ρ j = 7 / 2)
    (ep : y t p = X - 3 / 2) (ei : y t i = X - 7 / 2) (ej : y t j = X - 7 / 2) (sc : s₀ ≤ c) (ct : c < t) (LX : L < X) (XL : X - 7 / 2 < L) (cν : y c ν = L - 5 / 2) (ci : y c i = L) (cj : y c j = L)
    (κi : κ p < κ i) (κj : κ p < κ j) : False := by
  wlog κκ : κ i < κ j generalizing i j with sym
  · rcases (not_lt.1 κκ).eq_or_lt with h | h
    · exact ij (F.fan.key i hi j hj h.symm)
    · exact sym hj hi jν iν pj pi ij.symm rj ri ej ei cj ci κj κi h
  have fall := fun {f} (hf : f ∈ H) {x w} (h0 : s₀ ≤ x) (h1 : x ≤ w) (h2 : w ≤ t) => nearMeetsLeft_fall F hf h0 w h1 h2
  have three : ∀ q ∈ H, q ≠ ν → ∃ f ∈ H, f ≠ ν ∧ f ≠ q := fun q _ _ => by
    by_cases h : i = q
    · exact ⟨j, hj, jν, fun h' => ij (h.trans h'.symm)⟩
    · exact ⟨i, hi, iν, h⟩
  -- a call of a follower farther than `p` that leads it to `X - 7/2` or lower is before `c`
  have get : ∀ {f}, f ∈ H → f ≠ ν → y c f = L → κ p < κ f → y t f = X - 7 / 2 → ∃ x, s₀ ≤ x ∧ x < c ∧ Cal H ρ κ M C S f (y x) (P x) (v x) (z (x + 1) f) ∧ z (x + 1) f ≤ X - 7 / 2 ∧
      ∃ L', X ≤ L' ∧ y x ν = L' - 5 / 2 ∧ y x p = L' - 3 / 2 ∧ ∀ q ∈ H, κ q < κ f → y x q = L' - ρ q := fun {f} hf fν cf κf ef => by
    have h0 : ¬ y s₀ f ≤ X - 7 / 2 := fun h => by linarith [fall hf le_rfl sc ct.le]
    obtain ⟨x, x0, x1, hc, hz, -⟩ := nearMeetsTen_call F hf (· ≤ X - 7 / 2) h0 (sc.trans ct.le) le_rfl ((F.sink t (sc.trans ct.le) le_rfl f hf).trans ef.le)
    obtain ⟨L', k, -, -, -, -, -, near, -, -⟩ := id hc
    have n1 := near p hp κf
    have n2 := near ν F.mem (F.min f hf fν)
    have := fall hp x0 x1.le le_rfl
    refine ⟨x, x0, not_le.1 fun h => ?_, hc, hz, L', by linarith, by rw [n2, rν], by rw [n1, rp], near⟩
    linarith [fall F.mem sc h x1.le]
  obtain ⟨a, a0, a1, hca, za, La, La1, aν, ap, near⟩ := get hj jν cj κj ej
  obtain ⟨u, u0, u1, hcu, zu, Lu, Lu1, uν, up, -⟩ := get hi iν ci κi ei
  have ai := near i hi κκ
  have LaL : L + 7 / 2 ≤ La := by linarith [fall hi a0 a1.le ct.le]
  -- the farther one was called for a wrong rank, so it is the first one that is called
  obtain ⟨x₀, k₀, ⟨⟨b0, b1⟩, -, -⟩, -, -, near₀, rest, -⟩ := nearMeetsLook_first F three nn hj jν a0 (a1.trans ct) hca (by rw [aν, rν]) (by linarith)
  obtain ⟨q₀, W⟩ := nearMeetsLeft_wrong F three nn
  have jq : j = q₀ := by
    by_contra h
    linarith [W j hj jν h a a0 (a1.trans ct) hca]
  have truep := W p hp pν (jq ▸ pj)
  have truei := W i hi iν (jq ▸ ij)
  have sp : y s₀ p = La - 3 / 2 := by rw [← (rest p hp pν x₀ b0 le_rfl).1, near₀ p hp κj, rp]
  have si : y s₀ i = La - 7 / 2 := by rw [← (rest i hi iν x₀ b0 le_rfl).1, near₀ i hi κκ, ri]
  have sν : La - 5 / 2 ≤ y s₀ ν := by linarith [fall F.mem le_rfl a0 (a1.trans ct).le]
  -- the first target of `p` or of `i` below its row under `La`
  have hex : ∃ m, s₀ ≤ m ∧ (z m p < La - 3 / 2 ∨ z m i < La - 7 / 2) := ⟨u + 1, by omega, .inr (by linarith)⟩
  obtain ⟨m0, m1⟩ := Nat.find_spec hex
  have mu : Nat.find hex ≤ u + 1 := Nat.find_min' hex ⟨by omega, .inr (by linarith)⟩
  have min : ∀ w, s₀ ≤ w → w < Nat.find hex → La - 3 / 2 ≤ z w p ∧ La - 7 / 2 ≤ z w i := fun w h1 h2 =>
    ⟨not_lt.1 fun h => Nat.find_min hex h2 ⟨h1, .inl h⟩, not_lt.1 fun h => Nat.find_min hex h2 ⟨h1, .inr h⟩⟩
  generalize Nat.find hex = m at m0 m1 mu min
  have ms : m ≠ s₀ := fun h => by
    rw [h, F.root.2 p hp, F.root.2 i hi, sp, si] at m1
    exact m1.elim (lt_irrefl _) (lt_irrefl _)
  obtain ⟨x, rfl⟩ : ∃ x, m = x + 1 := ⟨m - 1, by omega⟩
  have x0 : s₀ ≤ x := by omega
  have xt : x < t := by omega
  have on : ∀ w, s₀ ≤ w → w ≤ x → y w p = La - 3 / 2 ∧ y w i = La - 7 / 2 := fun w h1 h2 => by
    obtain ⟨h3, h4⟩ := min w h1 (by omega)
    exact ⟨le_antisymm (sp ▸ fall hp le_rfl h1 (by omega)) (h3.trans (F.sink w h1 (by omega) p hp)), le_antisymm (si ▸ fall hi le_rfl h1 (by omega)) (h4.trans (F.sink w h1 (by omega) i hi))⟩
  obtain ⟨o1, o2⟩ := on x x0 le_rfl
  obtain ⟨z1, z2⟩ := min x x0 (by omega)
  have kν := nearMeetsTen_keep F M3 hp hi pν iν rp ri xt.le x0 (by linarith) on
  rcases m1 with h | h
  · have hc := (F.foll x x0 xt p hp).resolve_left fun h' => by linarith
    have h1 := truep x x0 xt hc
    obtain ⟨L₄, k, -, -, -, -, oth, near, -, -⟩ := hc
    have n1 := near ν F.mem (F.min p hp pν)
    rcases oth i hi pi.symm with h2 | h2 <;> linarith
  · have hc := (F.foll x x0 xt i hi).resolve_left fun h' => by linarith
    have h1 := truei x x0 xt hc
    obtain ⟨L₄, k, -, -, -, -, -, near, -, -⟩ := hc
    have n1 := near ν F.mem (F.min i hi iν)
    have n2 := near p hp κi
    linarith

/-- **Case B**: a call of `p`, at `c`, is under a height `L`, not less than `X`, and for a wrong rank. -/
theorem nearMeetsTen_high (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (nn : ∀ w, s₀ ≤ w → w ≤ t → 0 ≤ P w) (M3 : M ≤ 3) (hp : p ∈ H) (hi : i ∈ H) (hj : j ∈ H)
    (pν : p ≠ ν) (iν : i ≠ ν) (jν : j ≠ ν) (pi : p ≠ i) (pj : p ≠ j) (ij : i ≠ j) (rν : ρ ν = 5 / 2) (rp : ρ p = 3 / 2) (ri : ρ i = 7 / 2) (rj : ρ j = 7 / 2)
    (ep : y t p = X - 3 / 2) (ei : y t i = X - 7 / 2) (ej : y t j = X - 7 / 2) (eν : y t ν < X - 7 / 2) (sc : s₀ ≤ c) (ct : c < t) (XL : X ≤ L) (cν : y c ν = L - 5 / 2)
    (hc : Cal H ρ κ M C S p (y c) (P c) (v c) (z (c + 1) p)) (low : z (c + 1) p < X - 3 / 2) : False := by
  have fall := fun {f} (hf : f ∈ H) {x w} (h0 : s₀ ≤ x) (h1 : x ≤ w) (h2 : w ≤ t) => nearMeetsLeft_fall F hf h0 w h1 h2
  have st : s₀ ≤ t := sc.trans ct.le
  have three : ∀ q ∈ H, q ≠ ν → ∃ f ∈ H, f ≠ ν ∧ f ≠ q := fun q _ _ => by
    by_cases h : i = q
    · exact ⟨j, hj, jν, fun h' => ij (h.trans h'.symm)⟩
    · exact ⟨i, hi, iν, h⟩
  obtain ⟨x₀, k₀, ⟨⟨b0, b1⟩, ⟨k1, k2⟩, -⟩, ⟨e1, e2⟩, eν₀, -, rest, spots⟩ := nearMeetsLook_first F three nn hp pν sc ct hc (by rw [cν, rν]) (by linarith)
  obtain ⟨q₀, W⟩ := nearMeetsLeft_wrong F three nn
  have pq : p = q₀ := by
    by_contra h
    linarith [W p hp pν h c sc ct hc]
  have h₀ : 0 < P x₀ ∧ v x₀ < L ∧ P x₀ ^ 2 + (L - v x₀) ^ 2 = 1 / 9 := by
    obtain ⟨c0, c1, c2⟩ := F.sg.pos p hp k₀ k1 k2
    rw [e1, e2]; exact ⟨c0, by linarith, by rw [← c2]; ring⟩
  -- the first target of `ν` below `X - 7/2`
  have hs : ¬ y s₀ ν < X - 7 / 2 := fun h => by linarith [fall F.mem le_rfl sc ct.le]
  obtain ⟨x, x0, xt, ⟨L₂, k, l1, l2, d1, d2, oth, -, le, land⟩, hz, hz'⟩ := nearMeetsTen_call F F.mem (· < X - 7 / 2) hs st le_rfl ((F.sink t st le_rfl ν F.mem).trans_lt eν)
  simp only [not_lt] at hz hz'
  have k3 : (k : ℝ) ≤ 3 := by exact_mod_cast l2.trans M3
  have L₂X : L₂ < X := by linarith
  have xp : y x p = L₂ := (oth p hp pν).resolve_right fun h => by linarith [fall hp x0 xt.le le_rfl]
  have xi : y x i = L₂ := (oth i hi iν).resolve_right fun h => by linarith [fall hi x0 xt.le le_rfl]
  have xj : y x j = L₂ := (oth j hj jν).resolve_right fun h => by linarith [fall hj x0 xt.le le_rfl]
  have XL₂ : X - 3 / 2 ≤ L₂ := by linarith [fall hp x0 xt.le le_rfl]
  have x₀x : x₀ ≤ x := not_lt.1 fun h => by
    -- otherwise `i` and `j` rest on `L₂` up to `x₀`, and each of them finds the other one below `L₂` at its first call below `L₂`
    have νx := fall F.mem x0 (h.le.trans b1) ct.le
    have othc : ∀ q ∈ H, q ≠ p → y c q = L ∨ y c q = L - ρ q := by
      obtain ⟨X', k', -, -, -, -, oth', near', -, -⟩ := id hc
      have := near' ν F.mem (F.min p hp pν)
      obtain rfl : X' = L := by linarith
      exact oth'
    have get : ∀ {f g}, f ∈ H → g ∈ H → f ≠ ν → g ≠ f → p ≠ f → ρ f = 7 / 2 → ρ g = 7 / 2 → y x f = L₂ → y x g = L₂ → ∃ a, (s₀ ≤ a ∧ a < c) ∧ y a g < L₂ ∧ L₂ ≤ y a f := by
      intro f g hf hg fν gf pf rf rg xf xg
      have h1 : y s₀ f = L₂ := by rw [← (rest f hf fν x x0 h.le).1, xf]
      have h2 := fall hf x0 (h.le.trans b1) ct.le
      have h3 : y c f = L - 7 / 2 := by rw [← rf]; exact (othc f hf pf.symm).resolve_left fun h' => by linarith
      obtain ⟨a, a0, a1, ⟨L₈, k', -, -, -, -, oth', near', -, -⟩, za, za'⟩ := nearMeetsTen_call F hf (· < L₂) (by rw [h1]; exact lt_irrefl _) sc ct.le
        ((F.sink c sc ct.le f hf).trans_lt (by linarith))
      replace za : z (a + 1) f < L₂ := za
      have xa : x ≤ a := by
        by_contra h'
        rw [(rest f hf fν (a + 1) (by omega) (by omega)).2, h1] at za
        exact lt_irrefl _ za
      have n1 := near' ν F.mem (F.min f hf fν)
      have n2 := fall F.mem a0 a1.le ct.le
      have n3 := fall F.mem x0 xa (a1.trans ct).le
      have n4 := fall hg x0 xa (a1.trans ct).le
      refine ⟨a, ⟨a0, a1⟩, ?_, (not_lt.1 za').trans (F.sink a a0 (a1.trans ct).le f hf)⟩
      rcases oth' g hg gf with h' | h' <;> linarith
    obtain ⟨a, ⟨a0, a1⟩, a2, a3⟩ := get hi hj iν ij.symm pi ri rj xi xj
    obtain ⟨u, ⟨u0, u1⟩, u2, u3⟩ := get hj hi jν ij pj rj ri xj xi
    rcases le_total a u with h' | h'
    · linarith [fall hj a0 h' (u1.trans ct).le]
    · linarith [fall hi u0 h' (a1.trans ct).le]
  have sp := (spots x x₀x xt.le).1
  rw [d1, d2] at sp
  have νlow : y x ν < X - 5 / 2 := by
    have := nearMeetsTen_level F.fan F.sg h₀ F.mem l1 l2 sp
    linarith
  -- a call of `f` that leads it to `X - 7/2` or lower does not find `g` on its row
  have key : ∀ {f g}, f ∈ H → g ∈ H → f ≠ ν → f ≠ g → p ≠ f → ρ f = 7 / 2 → ρ g = 7 / 2 → y t f = X - 7 / 2 → y t g = X - 7 / 2 → y x f = L₂ → y x g = L₂ → ¬ κ g < κ f := by
    intro f g hf hg fν fg pf rf rg tf tg xf xg κκ
    have h0 : ¬ y s₀ f ≤ X - 7 / 2 := fun h => by linarith [fall hf le_rfl x0 xt.le]
    obtain ⟨a, a0, a1, hca, za, -⟩ := nearMeetsTen_call F hf (· ≤ X - 7 / 2) h0 st le_rfl ((F.sink t st le_rfl f hf).trans tf.le)
    have h1 := W f hf fν (pq ▸ pf.symm) a a0 a1 hca
    obtain ⟨L₈, -, -, -, -, -, -, near, -, -⟩ := hca
    have n1 := near ν F.mem (F.min f hf fν)
    have n2 := near g hg κκ
    replace za : z (a + 1) f ≤ X - 7 / 2 := za
    rcases le_total x a with h | h
    · linarith [fall F.mem x0 h a1.le, fall hg a0 a1.le le_rfl]
    · linarith [fall hg a0 h xt.le]
  rcases lt_trichotomy (κ i) (κ j) with h | h | h
  · exact key hj hi jν ij.symm pj rj ri ej ei xj xi h
  · exact ij (F.fan.key i hi j hj h)
  · exact key hi hj iν ij pi ri rj ei ej xi xj h

/-- **The pattern does not occur.**  Three ranks at most; `ν`, the nearest follower, has the rank 2, `p` the rank 1, `i` and `j` the rank 3.  Then it is not possible that `p`, `i`, `j` are exactly on their rows under one height `X`, `p` with an older target below it, and
`ν` below `X - 7/2`, but less than `6` below `X`; as long as the leader is not outside. -/
theorem nearMeetsTen_pattern (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (st : s₀ ≤ t) (nn : ∀ w, s₀ ≤ w → w ≤ t → 0 ≤ P w) (M3 : M ≤ 3) (hp : p ∈ H) (hi : i ∈ H) (hj : j ∈ H)
    (pν : p ≠ ν) (iν : i ≠ ν) (jν : j ≠ ν) (pi : p ≠ i) (pj : p ≠ j) (ij : i ≠ j) (kν : rnk ν = 2) (kp : rnk p = 1) (ki : rnk i = 3) (kj : rnk j = 3)
    (ep : y t p = X - ρ p) (ei : y t i = X - ρ i) (ej : y t j = X - ρ j) (eν : y t ν < X - 7 / 2) (eν' : X - 6 < y t ν) (pp : z t p < y t p) : False := by
  have rν : ρ ν = 5 / 2 := by rw [F.sg.row ν F.mem, kν]; norm_num
  have rp : ρ p = 3 / 2 := by rw [F.sg.row p hp, kp]; norm_num
  have ri : ρ i = 7 / 2 := by rw [F.sg.row i hi, ki]; norm_num
  have rj : ρ j = 7 / 2 := by rw [F.sg.row j hj, kj]; norm_num
  rw [rp] at ep
  rw [ri] at ei
  rw [rj] at ej
  obtain ⟨c, sc, ct, hc, ec⟩ := nearMeetsLeft_call F hp t st le_rfl pp
  obtain ⟨L, k, -, -, -, -, oth, near, -, -⟩ := id hc
  have cν := near ν F.mem (F.min p hp pν)
  rw [rν] at cν
  have := nearMeetsLeft_fall F F.mem sc t ct.le le_rfl
  rcases lt_or_ge L X with h | h
  · have key : ∀ {f}, f ∈ H → p ≠ f → ρ f = 7 / 2 → y t f = X - 7 / 2 → y c f = L ∧ κ p < κ f := fun {f} hf pf rf tf => by
      have h1 := nearMeetsLeft_fall F hf sc t ct.le le_rfl
      have h2 := (oth f hf pf.symm).resolve_right fun h' => by linarith
      refine ⟨h2, not_le.1 fun h3 => ?_⟩
      rcases h3.eq_or_lt with h3 | h3
      · exact pf (F.fan.key f hf p hp h3).symm
      · linarith [near f hf h3]
    obtain ⟨i1, i2⟩ := key hi pi ri ei
    obtain ⟨j1, j2⟩ := key hj pj rj ej
    exact nearMeetsTen_low F nn M3 hp hi hj pν iν jν pi pj ij rν rp ri rj ep ei ej sc ct h (by linarith) cν i1 j1 i2 j2
  · exact nearMeetsTen_high F nn M3 hp hi hj pν iν jν pi pj ij rν rp ri rj ep ei ej eν sc ct h cν hc (by linarith)

end numbers

section time

open SevenSpan (plc tgt)
open SevenOver (HomeX)
open SevenMixed (Duo)
open SevenRowGroups (offs_base)
open SevenLooseBreak (Low Opn)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenSeenService (halfOf mem_half far)
open SevenLastHomeOutLess (Fo)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (OutLeft)
open SevenLastHomeOutLowReads (Corner near_most)
open SevenLastHomeOutCorner (hue_of)
open SevenLastHomeOutBack (Falsely)
open SevenLastHomeOutCalled
open SevenLastHomeOutMeets
open SevenLastHomeOutFar (OutLess)
open SevenLooseReturn (LastRise)
open SevenLastHomeOutNearMeets
open SevenLastHomeOutNearMeetsLeft
open SevenLastHomeOutMeetsLook

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' f p i j ν : Fin w.1.n}
  {s t σ T N J : ℕ} {H B X : ℝ}

/-! ## 2. `Corner` at the first last step: one state -/

/-- **In `Corner` every follower but `ν` is exactly on its row under `X`**, also the two exceptions: in a view a follower is off its row only as the closest one of the colour of a leader. -/
theorem nearMeetsTen_rows (h : Corner r α c b' l l' ν X t) (D : Duo r α c e b b' l l') (hν : Fo r α c ν) (own : Own b' (plc r α c 0 ν).1) (hf : Fo r α c f) (fν : f ≠ ν) : (plc r α c t f).2 = rowOf w.1.col X f := by
  by_contra hne
  obtain ⟨β, q, hq, hc, -, -, h5⟩ := (h.reads.views.others f fν (D.inner t hf).foll).2 (sub_ne_zero.2 hne)
  rcases D.third hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.sole f hf fν hc.symm
  · have h6 := h5 hc
    have h7 := (near_most D h.near hν own hf fν).1
    rw [D.column t hf, D.column t hν] at h6
    linarith

/-- **The pattern in numbers**: with `Corner`, a follower of a rank below the one of `l`, and at most one rank above it, `l` has the rank 2, and `ν` is between `15/4` and `11/3` below `X`. -/
theorem nearMeetsTen_window (h : Corner r α c b' l l' ν X t) (hue : w.1.col ν = w.1.col l) (kp : rk (palette w.1.col) (w.1.col p) < rk (palette w.1.col) (w.1.col l))
    (top : rk (palette w.1.col) (w.1.col l') = rk (palette w.1.col) (w.1.col l) + 1) :
    rk (palette w.1.col) (w.1.col l) = 2 ∧ X - 15 / 4 ≤ (plc r α c t ν).2 ∧ (plc r α c t ν).2 ≤ X - 11 / 3 := by
  have h1 := (abs_le.1 h.reads.views.own.1).1
  have h2 := h.low
  have h3 := h.level
  have k0 := rk_pos (mem_palette w.1.col p)
  rw [top] at h1
  unfold rowOf at h2
  rw [hue] at h2
  unfold row at h1 h2
  push_cast at h1
  have k2 : 2 ≤ rk (palette w.1.col) (w.1.col l) := by omega
  have k3 : rk (palette w.1.col) (w.1.col l) < 3 := by
    have : (rk (palette w.1.col) (w.1.col l) : ℝ) < 3 := by linarith
    exact_mod_cast this
  have k4 : rk (palette w.1.col) (w.1.col l) = 2 := by omega
  rw [k4] at h1 h2 h3
  push_cast at h1 h2 h3
  exact ⟨k4, by linarith, by linarith⟩

/-! ## 3. The run up to the first last step -/

/-- **From a rest up to the first last step**: `nearMeetsTen_pattern` for the half of `l'`. -/
theorem nearMeetsTen_past (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (near : SevenLastHomeOutMisread.NearOne r α c b' ν t) (M3 : (palette w.1.col).card ≤ 3) (hp : p ∈ halfOf (plc r α c t) b') (hi : i ∈ halfOf (plc r α c t) b') (hj : j ∈ halfOf (plc r α c t) b')
    (pν : p ≠ ν) (iν : i ≠ ν) (jν : j ≠ ν) (pi : p ≠ i) (pj : p ≠ j) (ij : i ≠ j) (kν : rk (palette w.1.col) (w.1.col ν) = 2) (kp : rk (palette w.1.col) (w.1.col p) = 1)
    (ki : rk (palette w.1.col) (w.1.col i) = 3) (kj : rk (palette w.1.col) (w.1.col j) = 3)
    (ep : (plc r α c t p).2 = rowOf w.1.col X p) (ei : (plc r α c t i).2 = rowOf w.1.col X i) (ej : (plc r α c t j).2 = rowOf w.1.col X j)
    (eν : (plc r α c t ν).2 < X - 7 / 2) (eν' : X - 6 < (plc r α c t ν).2) (pp : (tgt r α c t p).2 < (plc r α c t p).2) : False := by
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
  obtain ⟨n1, n2⟩ := near
  rw [hh] at n1 n2 hp hi hj
  have row : ∀ g, rowOf w.1.col X g = X - SevenSeenService.below w.1.col g := fun g => by unfold rowOf row SevenSeenService.below; ring
  refine nearMeetsTen_pattern (R.flow n1 (fun g hg gν => ?_) ⟨hp, pν⟩) h1 (fun u h5 h6 => by have := (W u h5 h6).2; show 0 ≤ -offs b' (plc r α c u l').1; linarith) M3 hp hi hj pν iν jν pi pj ij
    kν kp ki kj (ep.trans (row p)) (ei.trans (row i)) (ej.trans (row j)) eν eν' pp
  have := n2 g hg gν
  unfold far at this ⊢
  rwa [col t n1, col t hg] at this

/-- **`NearMeetsLookTen` does not occur** at the first last step before a homecoming that `l'` did not see before. -/
theorem nearMeetsTen_none (C : NearMeetsCome r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) : ¬ NearMeetsLookTen r α c b' l l' t := by
  rintro ⟨ten, ν, X, h, ⟨p, i, j, ⟨all, four⟩, ⟨p1, p2⟩, pp⟩, other⟩
  have D := O.duo
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [C.home, offs_base D.b0'])
  have ne : (p ≠ ν ∧ i ≠ ν ∧ j ≠ ν) ∧ p ≠ i ∧ p ≠ j ∧ i ≠ j := by
    have no : ∀ A : Finset (Fin w.1.n), A.card ≤ 3 → ({ν, p, i, j} : Finset (Fin w.1.n)) ≠ A := fun A hA h' => by rw [all, h'] at four; omega
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> rintro rfl
    · exact no {p, i, j} Finset.card_le_three (by ext; simp)
    · exact no {i, p, j} Finset.card_le_three (by ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    · exact no {j, p, i} Finset.card_le_three (by ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    · exact no {ν, p, j} Finset.card_le_three (by ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    · exact no {ν, p, i} Finset.card_le_three (by ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
    · exact no {ν, p, i} Finset.card_le_three (by ext; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto)
  obtain ⟨⟨pν, iν, jν⟩, pi, pj, ij⟩ := ne
  have mem : ∀ f, f ∈ halfOf (plc r α c t) b' ↔ f = ν ∨ f = p ∨ f = i ∨ f = j := fun f => by rw [all]; simp only [Finset.mem_insert, Finset.mem_singleton]
  have fo : ∀ {f}, f ∈ halfOf (plc r α c t) b' → Fo r α c f ∧ Own b' (plc r α c 0 f).1 := fun {f} hf => by
    have inn := SevenLooseHalt.inner_of tm (mem_half.1 hf).1
    exact ⟨D.inner 0 inn, by rw [D.column 0 inn]; exact (mem_half.1 hf).2⟩
  have mν := (mem ν).2 (.inl rfl)
  have mp := (mem p).2 (.inr (.inl rfl))
  have mi := (mem i).2 (.inr (.inr (.inl rfl)))
  have mj := (mem j).2 (.inr (.inr (.inr rfl)))
  have hue := hue_of h D tm
  have rows : ∀ {f}, f ∈ halfOf (plc r α c t) b' → f ≠ ν → (plc r α c t f).2 = rowOf w.1.col X f := fun hf fν => nearMeetsTen_rows h D (fo mν).1 (fo mν).2 (fo hf).1 fν
  -- the two exceptions have ranks above the one of `l`, or they would be pending beside `p`
  have high : ∀ {f}, f ∈ halfOf (plc r α c t) b' → f ≠ ν → p ≠ f → rk (palette w.1.col) (w.1.col l) < rk (palette w.1.col) (w.1.col f) := fun {f} hf fν pf => by
    by_contra hc
    have r1 : rk (palette w.1.col) (w.1.col f) < rk (palette w.1.col) (w.1.col l) :=
      lt_of_le_of_ne (not_lt.1 hc) fun h' => h.sole f (fo hf).1 fν (rk_eq_of_mem (mem_palette w.1.col f) (mem_palette w.1.col l) h')
    refine nearMeetsLook_pending O (by omega) hB hN K st first hE h.near mp hf pν fν pf p2 (rows hf fν) pp (nearMeetsLeft_old h C O hT (by omega) hB hN K st first hE home (fo hf).1 (fo hf).2 fν ?_)
    have r1 : (rk (palette w.1.col) (w.1.col f) : ℝ) + 1 ≤ rk (palette w.1.col) (w.1.col l) := by exact_mod_cast r1
    have := h.level
    rw [rows hf fν]; unfold rowOf row; linarith
  have hi := high mi iν pi
  have hj := high mj jν pj
  have hl' := h.order
  -- so only `i`, `j` and `l'` have such ranks
  have only : ∀ q, rk (palette w.1.col) (w.1.col l) < rk (palette w.1.col) (w.1.col q) → q = i ∨ q = j ∨ q = l' := fun q hq => by
    rcases tm.foll_or q with h1 | ⟨β, h1⟩
    · by_cases hm : q ∈ halfOf (plc r α c t) b'
      · rcases (mem q).1 hm with rfl | rfl | h' | h'
        · rw [hue] at hq; exact absurd hq (lt_irrefl _)
        · exact absurd hq p1.asymm
        · exact .inl h'
        · exact .inr (.inl h')
      · exact absurd hq (other q (D.inner 0 (SevenLooseHalt.inner_of tm h1)) hm).1.asymm
    · rcases D.third h1 with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact absurd hq (lt_irrefl _)
      · exact .inr (.inr rfl)
  -- each colour occurs twice, so these three have one colour
  have twin : ∀ {q}, rk (palette w.1.col) (w.1.col l) < rk (palette w.1.col) (w.1.col q) → ∃ q', q' ≠ q ∧ w.1.col q' = w.1.col q ∧ (q' = i ∨ q' = j ∨ q' = l') := fun {q} hq => by
    obtain ⟨q', h1, h2⟩ := tm.twice q
    exact ⟨q', h1, h2, only q' (by rw [h2]; exact hq)⟩
  obtain ⟨ci, cj⟩ : w.1.col i = w.1.col l' ∧ w.1.col j = w.1.col l' := by
    have h1 : w.1.col i = w.1.col j ∨ w.1.col i = w.1.col l' := by
      obtain ⟨q, a1, a2, rfl | rfl | rfl⟩ := twin hi
      exacts [absurd rfl a1, .inl a2.symm, .inr a2.symm]
    have h2 : w.1.col j = w.1.col i ∨ w.1.col j = w.1.col l' := by
      obtain ⟨q, a1, a2, rfl | rfl | rfl⟩ := twin hj
      exacts [.inl a2.symm, absurd rfl a1, .inr a2.symm]
    have h3 : w.1.col i = w.1.col l' ∨ w.1.col j = w.1.col l' := by
      obtain ⟨q, a1, a2, rfl | rfl | rfl⟩ := twin hl'
      exacts [.inl a2, .inr a2, absurd rfl a1]
    rcases h3 with h3 | h3
    · exact ⟨h3, h2.elim (fun h => h.trans h3) id⟩
    · exact ⟨h1.elim (fun h => h.trans h3) id, h3⟩
  have card : (palette w.1.col).card ≤ rk (palette w.1.col) (w.1.col l) + 1 := by
    have sub : palette w.1.col ⊆ insert (w.1.col l') ((palette w.1.col).filter (· ≤ w.1.col l)) := fun x hx => by
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hx
      by_cases hq : rk (palette w.1.col) (w.1.col l) < rk (palette w.1.col) (w.1.col q)
      · refine Finset.mem_insert.2 (.inl ?_)
        rcases only q hq with rfl | rfl | rfl
        exacts [ci, cj, rfl]
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.2 ⟨hx, not_lt.1 fun h' => hq (rk_lt hx h')⟩)
    exact (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  have top : rk (palette w.1.col) (w.1.col l') = rk (palette w.1.col) (w.1.col l) + 1 := le_antisymm ((rk_le _ _).trans card) hl'
  obtain ⟨k2, lo, up⟩ := nearMeetsTen_window h hue p1 top
  have kp := rk_pos (mem_palette w.1.col p)
  exact nearMeetsTen_past O (by omega) hB hN K st first hE h.near (by omega) mp mi mj pν iν jν pi pj ij (by rw [hue, k2]) (by omega) (by rw [ci, top, k2]) (by rw [cj, top, k2]) p2 (rows mi iν) (rows mj jν)
    (by linarith) (by linarith) pp

/-- **Ten robots or more: after `Corner` at the first last step there is no homecoming** before `l'` has looked at one. -/
theorem nearMeetsTen_no_corner (C : NearMeetsCome r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n10 : 10 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) : ¬ Corner r α c b' l l' ν X t := fun h =>
  nearMeetsTen_none C O hT hB hN K st first hE home (nearMeetsLook_corner h C O hT n10 hB hN K st first hE home)

/-- **Ten robots or more: all followers of the half of `l'` but one rest at the first last step** before such a homecoming. -/
theorem nearMeetsTen_rest (C : NearMeetsCome r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n10 : 10 ≤ w.1.n) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (home : (plc r α c t l).1 = b) (R : Reads r α c t X) (L : OutLeft r α c b b' l l' X t) : NearMeetsLookRest r α c b' t :=
  (nearMeetsLook_rest C O hT n10 hB hN K st first hE home R L).resolve_right (nearMeetsTen_none C O hT hB hN K st first hE home)

/-- **Ten robots or more: a follower of the half of `l'` rests on `H` at the homecoming.**  (Two of them for twelve or more, `nearMeetsLook_two_on`.) -/
theorem nearMeetsTen_one_on (C : NearMeetsCome r α c b' l' H t σ) (O : Opn r α c e b b' l l' T) (hT : σ ≤ T) (n10 : 10 ≤ w.1.n) (home : (plc r α c t l).1 = b) (h : NearMeetsLookRest r α c b' t) :
    ∃ f ∈ halfOf (plc r α c t) b', At r α c H σ f := by
  have D := O.duo
  obtain ⟨ν, hν, rest⟩ := h
  have tm := SevenLastMono.team_in D (t := t) (by rw [home, offs_base D.b0]) (by rw [C.home, offs_base D.b0'])
  have three : 3 ≤ ((halfOf (plc r α c t) b').erase ν).card := by
    have := nearMeets_half tm D.even (k := 4) (by omega) (D.lead' t).1
    rw [Finset.card_erase_of_mem hν]; omega
  obtain ⟨A, hA, hA3⟩ := Finset.exists_subset_card_eq three
  have mem : ∀ j : Fin 3, _ := fun j => Finset.mem_erase.1 (hA (A.orderIsoOfFin hA3 j).2)
  obtain ⟨j, hj⟩ := nearMeets_few C O hT (fun j => (A.orderIsoOfFin hA3 j : Fin w.1.n)) (fun i j h => (A.orderIsoOfFin hA3).injective (Subtype.ext h))
    (fun j => by
      have inn := SevenLooseHalt.inner_of tm (mem_half.1 (mem j).2).1
      exact ⟨D.inner 0 inn, by rw [D.column 0 inn]; exact (mem_half.1 (mem j).2).2⟩) fun j => by rw [rest _ (mem j).2 (mem j).1]
  exact ⟨_, (mem j).2, hj⟩

/-! ## 4. The residual of case B -/

/-- **What is left of `OldFoll` at the homecoming at `σ`**: as `NearMeetsLookFoll` without the alternative `NearMeetsLookTen`: for ten robots or more all of the half of `l'` but one rest at `t`, and one of this half rests on `H` at `σ`; for twelve or more two of them. -/
structure NearMeetsTenFoll (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (H : ℝ) (t σ T : ℕ) : Prop where
  left : NearMeetsLeftFoll r α c b b' l l' H t σ T
  ten : 10 ≤ w.1.n → NearMeetsLookRest r α c b' t ∧ ∃ f ∈ halfOf (plc r α c t) b', At r α c H σ f
  twelve : 12 ≤ w.1.n → ∃ f g, f ≠ g ∧ (f ∈ halfOf (plc r α c t) b' ∧ At r α c H σ f) ∧ g ∈ halfOf (plc r α c t) b' ∧ At r α c H σ g

/-- **`NearMeetsTenFoll` is contained in `NearMeetsLookFoll`.** -/
theorem NearMeetsTenFoll.nearMeetsLookFoll (h : NearMeetsTenFoll r α c b b' l l' H t σ T) : NearMeetsLookFoll r α c b b' l l' H t σ T :=
  ⟨h.left, fun n10 => .inl (h.ten n10).1, fun n12 => ⟨(h.ten (by omega)).1, h.twelve n12⟩⟩

/-- **What is left of `NearMeetsLookOut`**: with `NearMeetsTenFoll` for the old targets of followers; `OldLead` and `Falsely` as they are. -/
structure NearMeetsTenOut (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t T : ℕ) : Prop where
  old : OutLess r α c b b' l l' X t
  back : ∃ u σ, (t ≤ u ∧ u < σ ∧ σ ≤ T) ∧ LastRise r α c u ∧
    ((∃ H, NearMeetsTenFoll r α c b b' l l' H t σ T ∨ OldLead r α c b b' l l' H σ T) ∧ (∀ v, t ≤ v → v < σ → r.Looks v l' → ¬ ∃ H, HomeX (plc r α c v) H) ∧ ¬ r.EpochsBetween 3 t σ ∨
      Falsely r α c b b' l l' σ T ∧ ¬ TwoIn r α c b)

/-- **`NearMeetsTenOut` is contained in `NearMeetsLookOut`.** -/
theorem NearMeetsTenOut.nearMeetsLookOut (h : NearMeetsTenOut r α c b b' l l' X t T) : NearMeetsLookOut r α c b b' l l' X t T := by
  obtain ⟨u, σ, h1, h2, h3⟩ := h.back
  exact ⟨h.old, u, σ, h1, h2, h3.imp (fun ⟨⟨H, h3⟩, h4⟩ => ⟨⟨H, h3.imp (fun h => h.nearMeetsLookFoll) id⟩, h4⟩) id⟩

/-- **`NearMeetsLookOut` in an open run is `NearMeetsTenOut`.** -/
theorem nearMeetsTen_out_of (O : Opn r α c e b b' l l' T) (hB : Low r α c B l l') (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : NearMeetsLookOut r α c b b' l l' X t T) : NearMeetsTenOut r α c b b' l l' X t T := by
  have L : OutLeft r α c b b' l l' X t := h.old.old.old
  obtain ⟨u, σ, ⟨h1, h2, h3⟩, h4, h5⟩ := h.back
  refine ⟨h.old, u, σ, ⟨h1, h2, h3⟩, h4, h5.imp (fun ⟨⟨H, h5⟩, calm, h6⟩ => ⟨⟨H, h5.imp (fun F => ?_) id⟩, calm, h6⟩) id⟩
  have C : NearMeetsCome r α c b' l' H t σ := ⟨by omega, home', L.out, calm, F.left.old.1.home⟩
  refine ⟨F.left, fun n10 => ?_, fun n12 => (F.twelve n12).2⟩
  have h := (F.ten n10).resolve_right (nearMeetsTen_none C O h3 hB hN K st first hE home)
  exact ⟨h, nearMeetsTen_one_on C O h3 n10 home h⟩

/-- **`OutLeft` at the first last step: over in time or `NearMeetsTenOut`**, any even `n ≥ 8`, any colours. -/
theorem nearMeetsTen_over_or_out (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (nearMeetsLeftAll w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (R : Reads r α c t X) (h : OutLeft r α c b b' l l' X t) :
    (∃ v ≤ T, Over r α c v) ∨ NearMeetsTenOut r α c b b' l l' X t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  have hE₀ : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold nearMeetsLeftAll SevenLastHomeOutNone.noneEpochs; omega)
  exact (nearMeetsLook_over_or_out D n8 hF hB hN hJ K st first hE home home' R h).imp id fun h => nearMeetsTen_out_of O hB hN K st first hE₀ home home' h

/-- **The residual of case B with both leaders home**, for the leader `l'` whose target is off its base column: `NearMeetsTenOut`, or `InLess` as it is. -/
def NearMeetsTenHome (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t T : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (NearMeetsTenOut r α c b b' l l' X t T ∨ SevenLastHomeInRest.InLess r α c b b' l l' X t)

/-- **`NearMeetsTenHome` is contained in `NearMeetsLookHome`.** -/
theorem NearMeetsTenHome.nearMeetsLookHome (h : NearMeetsTenHome r α c b b' l l' t T) : NearMeetsLookHome r α c b b' l l' t T := by
  obtain ⟨X, R, h⟩ := h
  exact ⟨X, R, h.imp NearMeetsTenOut.nearMeetsLookOut id⟩

/-- **Case B with both leaders home**, even `n ≥ 8`, any colours: over in time, or `NearMeetsTenHome` for one of the leaders. -/
theorem nearMeetsTen_over_or_home (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hB : Low r α c B l l')
    (hN : B + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : B + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (nearMeetsLeftAll w.1.n (palette w.1.col).card (δ / α) B J N (SevenStartEnds.size δ w.1)) t T) :
    (∃ v ≤ T, Over r α c v) ∨ NearMeetsTenHome r α c b b' l l' t T ∨ NearMeetsTenHome r α c b' b l' l t T := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  have O : Opn r α c e b b' l l' T := ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩
  have hE₀ : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold nearMeetsLeftAll SevenLastHomeOutNone.noneEpochs; omega)
  rcases nearMeetsLook_over_or_home D n8 hF hB hN hJ K st first St home home' off hE with h | ⟨X, R, h⟩ | ⟨X, R, h⟩
  · exact .inl h
  · exact .inr (.inl ⟨X, R, h.imp (nearMeetsTen_out_of O hB hN K st first hE₀ home home') id⟩)
  · exact .inr (.inr ⟨X, R, h.imp (nearMeetsTen_out_of O.symm hB.symm hN (SevenLastHomeInside.rooted_symm K) st first hE₀ home' home) id⟩)

end time

end SevenLastHomeOutMeetsTen
end
end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

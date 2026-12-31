module

public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInUnmarked
public import MobilityMatters.Survey.Separation.Async.SevenLastHomeInShallow

@[expose] public section

/-!
# Even teams, case B with both leaders on their base columns, the target of `l'` strictly inside: `AllOld` cannot occur at `Perch` in a run still open through the epoch bound

Hub task 7935, after 7917 (`SevenLastHomeInUnmarked.lean`) and 7918 (`SevenLastHomeInShallow.lean`).  Our own seventh revision (`RevisedSeven.lean`) of the program of Theorem 2 of [Flocchini2025Separation], pp. 186-189, for robots without memory in the asynchronous scheduler (ASYNCH);
not the printed program.  Nothing here says that the paper is right or wrong, and no survey row is booked.  **Partial result** on case B: the residual `AllOld` of 7917 is closed; `Shallow` with `Stalled` is left of `Perch`.

**The state.**  `Perch` (`SevenLastHomeInTop.Perch`) at the first last step `t` after a rest: both leaders are on their base columns, `l'` at the height `X` that is read, with a target strictly inside.  `j` is the farthest follower of the half of `l'`; the others of this half are its *companions*.  The half of `l` is on its rows for `X`.
`AllOld`: every follower of the half of `l` has at `t` an old target under its row.  `Shallow`: some companion has its target at most `7/12` under its row.  `Stalled` is the condition of 7918 on the state at `t`.

## Results, every even `n ≥ 8`, any number of colours, every scheduler

* **`allOld_one_rests`**: in a run still open through `T` with the bounds below, after a rest and up to the first last step, if a half is on its rows for one `X`, then some follower of it has its target on its row.  Nothing is assumed on the places of the leaders, nor on `Perch`.
* **`perch_not_allOld`**: so `AllOld` **does not occur** at `Perch` under the same open-run and epoch hypotheses.
* **`perch_ends`**, `over_or_perchShallow`: from `Perch` the start is over in time, or the state at `t` is `Shallow` and `Stalled`.  The later `Slump` without two marks, which 7900 and 7917 had to keep, is gone.
* **`over_or_homePerchShallow`** puts it into the residual of case B, now a condition on the state at `t` only.  It is part of the residual of 7917 (`HomePerchShallow.old`) and of the one of 7918 (`HomePerchShallow.stalled`).

## Why

One half in numbers (`SevenLastHomeInside.Flow`): `ν` is its nearest follower, `j` its farthest one, `C g k` and `S g k` say how far inside and how far under the reading the signal point of `g` for the rank `k` is.  Suppose that `j` and a third follower `f` both have old targets at `t`.  Look at the first call, after the rest, of a follower other than `ν`; up to then all but `ν` are unmoved.
At a call of a follower all nearer ones are on their rows, far under the leader (`Down`), and stay so.

1. **It is not a call of `j`** (`first_not_far`).  Else `f` is `Down` and was not called yet.  The leader is not farther inside than the first signal point of `j`.  Later it goes inwards only on the ray of `j`, as all others are `Down`; so it stays there, and every signal point of `f` is farther inside.
2. **So it is a call of a nearer one, and the leader is high** (`allOld_first_high`): not under the end of the ray of `j`, with place and target.  A dive on the way would have begun before `ν` came to its row, at a place too far out to call `ν`.  From then on `ν` is `Down`, so there is no dive, and every ray ends at this height or higher, as `j` is the farthest one.
3. **So the last call of `j` is for its true rank or an earlier one** (`allOld_far_target`), under a reading at least as high as `X`, because `ν` was on its row then and only sinks.  So the target of `j` is not under its row for `X`.

7900 and 7917 had left open whether all followers of the half of `l` have old targets.

## Status

PROVED: proved here in full.  DEFINED: a definition.

*Duo* is `D : Duo r α c e b b' l l'` (an admitted run, `n ≥ 5` even, at least two colours, the two leaders and their bases); *Open* is `O : Opn … T` (Duo, a frame at the start, not over up to `T`).  *Bounds'* are `hH : Low` (at the start no leader is more than `H` over a robot) and `hN` (a lower bound for `N`); *Bounds* are also `hJ` (a lower bound for `J`).
*Rooted* is `K : RestRooted` at `s`, `st : s ≤ t` and `first` (no last step from `s` on before `t`).  *Home* is `home`, `home'` (both leaders exactly on their base columns at `t`).  *Inside* is `inw` (the target of `l'` is strictly inside).  *Exit* is `hE` with `SevenLooseReturn.outEpochs N` epochs from `t` to `T`;
*Short time* is `hE'` with `1 + restEpochs J N` epochs.  *Flow* is `F : Flow` from `s₀` to `t` (one half in numbers, all at rest at `s₀`).  *Far* is `hj`, `jν`, `last` (`j` is in the half, not the nearest one, and the farthest one).  *First* is `h0 : s₀ ≤ m`, `mt : m < t`, `hc` (a call at `m` of the follower named) and `no` (no call before `m` of a follower other than `ν`).

| Statement | Hypotheses | Status |
|---|---|---|
| **`over_or_homePerchShallow`** | Duo, `8 ≤ n`, `hF : IsFrame`, Bounds, Rooted, `St : LastStep` at `t`, Home, `off` (the target of a leader is off its base column), `hE` with `crestEpochs` | PROVED: over in time, or `HomePerchShallow` for one of the two leaders |
| **`over_or_perchShallow`** | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, Exit, Short time, Home, Inside, `h : Perch` | PROVED: over in time, or `PerchShallow` |
| `over_or_shallow` | Duo, `8 ≤ n`, `hF`, Bounds, Rooted, Exit, Short time, Home, `h : HomePerchOld` | PROVED: over in time, or `HomePerchShallow` |
| **`perch_ends`** | Open, `8 ≤ n`, Bounds, Rooted, Exit, Short time, Home, Inside, `h : Perch` | PROVED: `Shallow` and `Stalled` at `t` |
| **`perch_not_allOld`** | Open, `8 ≤ n`, Bounds', Rooted, Exit, `h : Perch` | PROVED: not `AllOld` at `t` |
| **`allOld_one_rests`** | Open, `8 ≤ n`, Bounds', Rooted, Exit, `rows` (the half of `l'` is on its rows for `X`) | PROVED: not `AllOld` for this half; by symmetry the same for the half of `l` |
| `PerchShallow.old`, `HomePerchShallow.old` | the state | PROVED: `PerchOld`, `HomePerchOld` hold |
| `PerchShallow.stalled`, `HomePerchShallow.stalled` | the state | PROVED: `PerchStalled`, `HomePerchStalled` hold |
| **`allOld_far_target`** | Flow, `st : s₀ ≤ t`, Far, `hf`, `fν`, `fj` (a third follower `f`), `pf`, `pj` (`f` and `j` have lower targets at `t`) | PROVED: the target of `j` is not under its row for the reading under which `ν` is on its row at `t` |
| `first_not_far` | Flow, Far, `hf`, `fν`, `fj`, `pend` (`f` has a lower target at `t`), First for `j` | PROVED: impossible |
| `allOld_first_high` | Flow, Far, `hg`, `gν`, `gj` (`g` is neither `ν` nor `j`), First for `g` | PROVED: `ν` is `Down` at `m`, the leader is not under the end of the ray of `j` |
| `allOld_first_call` | Flow, `st`, `hf`, `fν`, `pend` | PROVED: there is a first call of a follower other than `ν` |
| `allOld_unmoved` | Flow, `mt : m ≤ t`, `no`, `hg`, `gν`, `h0`, `h1` (a time up to `m`) | PROVED: `g` is where it is at `m` |
| `PerchShallow`, `InPerchShallow`, `HomePerchShallow` | | DEFINED |

All of this is proof; no simulation and no search was run for this file.

## Not covered here

* **`Shallow` with `Stalled`**: not treated; it is what is left of `Perch`.  Not shown to end, nor to be impossible, and no run that is never over is given.  Its three cases are listed in `SevenLastHomeInShallow.lean`.
* **No admitted run that reaches `Perch` is given**, nor a proof that there is none (item 2 of the task, not begun).  So it is not known in Lean that the theorems on `Perch` speak of a run that exists.
* That the new residual is strictly smaller than the old ones is not proved as a statement; what is proved is that it is part of them and that `AllOld` does not occur under the hypotheses of `perch_not_allOld`.
* **A foreign colour is read** (`Foreign`): not treated, kept as it is in `InPerchMany`.
* **The target of `l'` outside** (`OutRest`): not treated, kept in `HomePerchShallow` as it is.  `Drift` is not treated either.
* **A leader off its base column at `t`**; case C; **`n = 6`**; odd teams; case A2.1.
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

namespace SevenLastHomeInAllOld

/-! ## 1. One half in numbers: the farthest follower is never called under its row -/

section numbers

open SevenLastHomeInside (Cal Flow)

variable {N : ℕ} {H I : Finset (Fin N)} {A d ρ κ : Fin N → ℝ} {rnk : Fin N → ℕ} {M : ℕ} {C S : Fin N → ℕ → ℝ} {ν f g j : Fin N} {y z : ℕ → Fin N → ℝ} {P v P' v' : ℕ → ℝ} {s₀ m t : ℕ}

/-- **The first call of a follower other than the nearest one**, if one of them is pending at `t`. -/
theorem allOld_first_call (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (st : s₀ ≤ t) (hf : f ∈ H) (fν : f ≠ ν) (pend : z t f < y t f) :
    ∃ m, s₀ ≤ m ∧ m < t ∧ (∃ g ∈ H, g ≠ ν ∧ Cal H ρ κ M C S g (y m) (P m) (v m) (z (m + 1) g)) ∧
      ∀ x, s₀ ≤ x → x < m → ∀ q ∈ H, q ≠ ν → ¬ Cal H ρ κ M C S q (y x) (P x) (v x) (z (x + 1) q) := by
  have ex : ∃ m, s₀ ≤ m ∧ m < t ∧ ∃ g ∈ H, g ≠ ν ∧ Cal H ρ κ M C S g (y m) (P m) (v m) (z (m + 1) g) := by
    obtain ⟨x, x1, x2, hc, zc⟩ := F.last hf st le_rfl pend
    exact ⟨x, x1, x2, f, hf, fν, by rw [zc (x + 1) (Nat.lt_succ_self x) x2]; exact hc⟩
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec ex
  exact ⟨Nat.find ex, h1, h2, h3, fun x a b q hq qν hc => Nat.find_min ex b ⟨a, by omega, q, hq, qν, hc⟩⟩

/-- Up to the first such call the followers other than the nearest one do not move. -/
theorem allOld_unmoved (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (mt : m ≤ t)
    (no : ∀ x, s₀ ≤ x → x < m → ∀ q ∈ H, q ≠ ν → ¬ Cal H ρ κ M C S q (y x) (P x) (v x) (z (x + 1) q)) (hg : g ∈ H) (gν : g ≠ ν) {w : ℕ} (h0 : s₀ ≤ w) (h1 : w ≤ m) : y w g = y m g := by
  have key : ∀ w, s₀ ≤ w → w ≤ m → y w g = y s₀ g := fun w a b =>
    (F.still hg le_rfl a (F.root.2 g hg) (by omega) fun x c e => (F.foll x c (by omega) g hg).resolve_right (no x c (by omega) g hg gν)).1
  rw [key w h0 h1, key m (h0.trans h1) le_rfl]

/-- **The first call of a follower `g` other than the nearest one is not a call of the farthest one, `j`**, if another one, `f`, is pending at `t`.  Else the leader never gets farther inside than the first signal point of `j`, and `f` is called farther inside. -/
theorem first_not_far (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hj : j ∈ H) (jν : j ≠ ν) (last : ∀ q ∈ H, q ≠ j → κ q < κ j) (hf : f ∈ H) (fν : f ≠ ν) (fj : f ≠ j) (pend : z t f < y t f)
    (h0 : s₀ ≤ m) (mt : m < t) (hc : Cal H ρ κ M C S j (y m) (P m) (v m) (z (m + 1) j))
    (no : ∀ x, s₀ ≤ x → x < m → ∀ q ∈ H, q ≠ ν → ¬ Cal H ρ κ M C S q (y x) (P x) (v x) (z (x + 1) q)) : False := by
  obtain ⟨X, k, k1, k2, e1, e2, -, near, -, -⟩ := hc
  have low : ∀ q ∈ H, q ≠ j → SevenLastHomeInside.Down y v v' q m := fun q hq qj => (F.at_call hj jν h0 mt.le k1 k2 e1 e2 near).2.2 q hq (near q hq (last q hq qj))
  have rν := (F.sg.nums F.mem).2.2.2
  have rf := (F.sg.nums hf).2.2.2
  have third := F.sg.third hj k1 k2
  have yν := near ν F.mem (F.min j hj jν)
  have yf := near f hf (last f hf fj)
  have Aj : A j ≤ C j 1 := by rw [(F.sg.own j hj).1]; exact F.top1 hj _ (F.sg.rk1 j hj) (F.sg.rkM j hj)
  have Aj0 := (F.sg.nums hj).1
  have Pm : P m ≤ C j 1 := by rw [e1]; exact F.top1 hj k k1 k2
  have start : P' m ≤ C j 1 := by
    rcases F.leg h0 mt.le with ⟨⟨a1, -⟩, -⟩ | ⟨w₀, u1, u2, ⟨a1, a2⟩, mv, way⟩
    · rw [a1]; exact Pm
    obtain ⟨γ, g0, g1, a3, a4, -⟩ := way m u2.le le_rfl
    rcases mv with ⟨b1, -⟩ | ⟨X₁, g, hg, s, s', t0, t1, t0', t1', b1, b2, all, nr, dir⟩ | ⟨-, b2, -⟩ | ⟨b1, -, -⟩
    · rw [b1, sub_self, mul_zero, add_zero] at a3
      rw [b1, ← a3]; exact Pm
    · by_cases gj : g = j
      · rw [b2.1, gj]; nlinarith
      have Ag := (F.sg.nums hg).1
      rcases dir with ⟨-, yg⟩ | ⟨h5, -⟩
      swap
      · have : P' m ≤ P w₀ := by rw [b2.1, b1.1]; nlinarith
        nlinarith
      exfalso
      -- the leader goes outwards on the ray of `g`, which was at the reading `X₁` then
      have c1 : P m = (s + γ * (s' - s)) * A g := by rw [a3, b1.1, b2.1]; ring
      have c2 : v m = X₁ - (s + γ * (s' - s)) * d g := by rw [a4, b1.2, b2.2]; ring
      have σ0 : 0 ≤ s + γ * (s' - s) := by nlinarith
      have hlt := F.sg.cross hg hj (last g hg gj) k1 k2 c1 c2 e1 e2
      have dg := mul_nonneg σ0 (F.sg.nums hg).2.1.le
      by_cases gν : g = ν
      · have h3 := allOld_unmoved F mt.le no hf fν u1 u2.le
        rcases all f hf with h4 | h4 <;> linarith
      · have h3 := allOld_unmoved F mt.le no hg gν u1 u2.le
        have h4 := near g hg (last g hg gj)
        have rg := (F.sg.nums hg).2.2.2
        linarith
    · have : P' m ≤ P m := by rw [a3]; nlinarith
      exact this.trans Pm
    · have : P' m = P m := by rw [a3, b1]; ring
      rw [this]; exact Pm
  have stay : ∀ w, m ≤ w → w ≤ t → P w ≤ C j 1 ∧ P' w ≤ C j 1 := by
    intro w h
    induction w, h using Nat.le_induction with
    | base => exact fun _ => ⟨Pm, start⟩
    | succ w h ih =>
      intro h2
      obtain ⟨i1, i2⟩ := ih (by omega)
      rcases F.lead w (by omega) (by omega) with ⟨⟨a1, -⟩, β, b0, b1, a3, -⟩ | ⟨⟨a1, -⟩, -, mv⟩
      · exact ⟨by rw [a3]; nlinarith, by rw [a1]; exact i2⟩
      refine ⟨by rw [a1]; exact i1, ?_⟩
      rcases mv with ⟨b1, -⟩ | ⟨X₁, g, hg, s, s', t0, t1, t0', t1', b1, b2, -, -, dir⟩ | ⟨-, b2, -⟩ | ⟨b1, -, -⟩
      · rw [b1]; exact i1
      · by_cases gj : g = j
        · rw [b2.1, gj]; nlinarith
        have Ag := (F.sg.nums hg).1
        have h3 := (F.down_on hg h0 h (low g hg gj) (by omega)).1
        have h4 := (F.ray_near hg (X := X₁) t0 t1).1
        rw [← b1.2] at h4
        have h5 : s' < s := by
          rcases dir with h5 | h5
          · linarith [h5.2]
          · exact h5.1
        rw [b2.1]; rw [b1.1] at i1; nlinarith
      · exact b2.trans i1
      · rw [b1]; exact i1
  obtain ⟨x, x1, x2, hcf, zc⟩ := F.last hf (h0.trans mt.le) le_rfl pend
  have mx : m ≤ x := by
    by_contra h
    exact no x x1 (not_le.1 h) f hf fν (by rw [zc (x + 1) (Nat.lt_succ_self x) x2]; exact hcf)
  obtain ⟨-, k', q1, q2, q3, -⟩ := hcf
  have h3 := (stay x mx x2.le).1
  have h4 := F.sg.wide hf hj q1 q2 le_rfl (k1.trans k2) (F.sg.far f hf j hj (last f hf fj) k' 1 q1 q2 le_rfl (k1.trans k2))
  linarith

/-- **At the first call of a follower `g` other than the nearest one, `g` not the farthest one `j`**, the leader is not under the end of the ray of `j`, with place and target, and the nearest one is `Down` on its row. -/
theorem allOld_first_high (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (hj : j ∈ H) (jν : j ≠ ν) (last : ∀ q ∈ H, q ≠ j → κ q < κ j) (hg : g ∈ H) (gν : g ≠ ν) (gj : g ≠ j)
    (h0 : s₀ ≤ m) (mt : m < t) (hc : Cal H ρ κ M C S g (y m) (P m) (v m) (z (m + 1) g))
    (no : ∀ x, s₀ ≤ x → x < m → ∀ q ∈ H, q ≠ ν → ¬ Cal H ρ κ M C S q (y x) (P x) (v x) (z (x + 1) q)) :
    SevenLastHomeInside.Down y v v' ν m ∧ y m ν + ρ ν - d j ≤ v m ∧ y m ν + ρ ν - d j ≤ v' m := by
  obtain ⟨X, k, k1, k2, e1, e2, oth, near, -, -⟩ := hc
  have νm := near ν F.mem (F.min g hg gν)
  have rν := (F.sg.nums F.mem).2.2.2
  have rj := (F.sg.nums hj).2.2.2
  have third := F.sg.third hg k1 k2
  have deepest : ∀ q ∈ H, d q ≤ d j := fun q hq => by
    by_cases h : q = j
    · rw [h]
    · rw [(F.sg.own q hq).2, (F.sg.own j hj).2]
      exact (F.sg.far q hq j hj (last q hq h) _ _ (F.sg.rk1 q hq) (F.sg.rkM q hq) (F.sg.rk1 j hj) (F.sg.rkM j hj)).le
  have vm : X - d j ≤ v m := by
    have := F.sg.far g hg j hj (last g hg gj) k _ k1 k2 (F.sg.rk1 j hj) (F.sg.rkM j hj)
    rw [← (F.sg.own j hj).2] at this
    rw [e2]; linarith
  refine ⟨(F.at_call hg gν h0 mt.le k1 k2 e1 e2 near).2.2 ν F.mem νm, by rw [νm]; linarith, ?_⟩
  suffices h : X - d j ≤ v' m by rw [νm]; linarith
  have yj := oth j hj (Ne.symm gj)
  rcases F.leg h0 mt.le with ⟨⟨-, a1⟩, -⟩ | ⟨w₀, u1, u2, ⟨a1, a2⟩, mv, way⟩
  · rw [a1]; exact vm
  obtain ⟨γ, g0, g1, a3, a4, -⟩ := way m u2.le le_rfl
  have j0 := allOld_unmoved F mt.le no hj jν u1 u2.le
  rcases mv with ⟨-, b2⟩ | ⟨X₁, i, hi, s, s', t0, t1, t0', t1', b1, b2, all, nr, dir⟩ | ⟨b1, -, -⟩ | ⟨b1, b2, b3⟩
  · rw [b2, sub_self, mul_zero, add_zero] at a4
    rw [b2, ← a4]; exact vm
  · have X₁X : X ≤ X₁ := by
      rcases all ν F.mem with h | h
      swap
      · have := F.anti F.mem u1 u2.le mt.le
        linarith
      -- the nearest one was at `X₁`, and `j` has not moved
      by_contra hlt
      have hlt := not_le.1 hlt
      have σ0 : 0 ≤ s + γ * (s' - s) := by nlinarith
      have c2 : v m = X₁ - (s + γ * (s' - s)) * d i := by rw [a4, b1.2, b2.2]; ring
      have di := mul_nonneg σ0 (F.sg.nums hi).2.1.le
      rcases all j hj with h1 | h1 <;> rcases yj with h2 | h2 <;> linarith
    have h1 : s' * d i ≤ d j := SevenLastHomeInside.Flow.part_le t1' (F.sg.nums hi).2.1.le (deepest i hi)
    rw [b2.2]; linarith
  · rw [b1, sub_self, mul_zero, add_zero] at a4
    rw [b1, ← a4]; exact vm
  · -- no dive: the nearest follower would not reach its row in time
    exfalso
    have a5 : ∀ w, w₀ ≤ w → w ≤ m → P w = P w₀ := fun w h h' => by
      obtain ⟨γ, -, -, a3, -, -⟩ := way w h h'
      rw [a3, b1]; ring
    have a6 : v m ≤ v w₀ := by rw [a4]; exact SevenLastHomeInside.Flow.way_ge g0 b2
    have h3 := b3 ν (F.sub F.mem)
    obtain ⟨a, l1, l2, hh⟩ := F.half w₀ u1 (by omega)
    have Pa : P w₀ < a := by rw [← a5 m u2.le le_rfl, e1]; exact l1 g hg gν k k1 k2
    have keep := F.same F.mem u1 u2.le mt.le fun x' p1 p2 ⟨_, k'', q1, q2, q3, _⟩ => by
      rw [a5 x' p1 p2.le] at q3
      linarith [l2 k'' q1 q2]
    have h4 := F.sink m h0 mt.le ν F.mem
    rw [keep] at h4
    rcases hh with ⟨T, -⟩ | K
    swap
    · linarith [K.1]
    have pν : z w₀ ν < y w₀ ν := lt_of_le_of_ne (F.sink w₀ u1 (by omega) ν F.mem) fun h => by linarith
    rcases T.pend pν with h | ⟨X₂, n1, n2, n3, n4⟩
    · linarith [h.1]
    rcases n4 with h | ⟨-, h⟩
    · rcases n1 j hj jν with h1 | ⟨h1, -⟩ <;> rcases yj with h2 | h2 <;> linarith
    · obtain ⟨q, hq, h5⟩ := (h Pa).2.2.2
      linarith [b3 q hq]

/-- **The farthest follower is never called under its row.**  `j` is the farthest one of the half, and a third one, `f`, is pending at `t`.  Then the target of `j` is not under its row for the reading under which the nearest one is on its row at `t`. -/
theorem allOld_far_target (F : Flow H I A d ρ κ rnk M C S ν y z P v P' v' s₀ t) (st : s₀ ≤ t) (hj : j ∈ H) (jν : j ≠ ν) (last : ∀ q ∈ H, q ≠ j → κ q < κ j) (hf : f ∈ H) (fν : f ≠ ν) (fj : f ≠ j)
    (pf : z t f < y t f) (pj : z t j < y t j) : y t ν + ρ ν - ρ j ≤ z t j := by
  obtain ⟨m, h0, mt, ⟨g, hg, gν, hc⟩, no⟩ := allOld_first_call F st hf fν pf
  have gj : g ≠ j := fun h => by
    subst h
    exact first_not_far F hg gν last hf fν fj pf h0 mt hc no
  obtain ⟨νlow, i1, i2⟩ := allOld_first_high F hj jν last hg gν gj h0 mt hc no
  have deepest : ∀ q ∈ H, d q ≤ d j := fun q hq => by
    by_cases h : q = j
    · rw [h]
    · rw [(F.sg.own q hq).2, (F.sg.own j hj).2]
      exact (F.sg.far q hq j hj (last q hq h) _ _ (F.sg.rk1 q hq) (F.sg.rkM q hq) (F.sg.rk1 j hj) (F.sg.rkM j hj)).le
  -- from `m` on the leader is not under the end of the ray of `j`
  have key : ∀ w, m ≤ w → w ≤ t → y w ν + ρ ν - d j ≤ v w ∧ y w ν + ρ ν - d j ≤ v' w := by
    intro w h
    induction w, h using Nat.le_induction with
    | base => exact fun _ => ⟨i1, i2⟩
    | succ w h ih =>
      intro h2
      obtain ⟨i1, i2⟩ := ih (by omega)
      have h3 := (F.fall w (by omega) (by omega) ν F.mem).1
      rcases F.lead w (by omega) (by omega) with ⟨⟨-, a2⟩, β, b0, b1, -, a4⟩ | ⟨⟨-, a2⟩, -, mv⟩
      · have := SevenLooseHalves.le_mix' b0 b1 i1 i2
        exact ⟨by rw [a4]; linarith, by rw [a2]; linarith⟩
      refine ⟨by rw [a2]; linarith, ?_⟩
      have h4 := (F.down_on F.mem h0 h νlow (by omega)).1
      rcases mv with ⟨-, b2⟩ | ⟨X₁, i, hi, s, s', t0, t1, t0', t1', b1, b2, all, -, -⟩ | ⟨b1, -, -⟩ | ⟨-, -, b3⟩
      · rw [b2]; linarith
      · have h5 := (F.ray_near hi (X := X₁) t0 t1).1
        rw [← b1.2] at h5
        have h6 := (all ν F.mem).resolve_left fun h => by linarith
        have h7 : s' * d i ≤ d j := SevenLastHomeInside.Flow.part_le t1' (F.sg.nums hi).2.1.le (deepest i hi)
        rw [b2.2]; linarith
      · rw [b1]; linarith
      · linarith [b3 ν (F.sub F.mem)]
  -- the last call of `j`
  obtain ⟨x, x1, x2, hcj, zc⟩ := F.last hj st le_rfl pj
  have mx : m ≤ x := by
    by_contra h
    exact no x x1 (not_le.1 h) j hj jν (by rw [zc (x + 1) (Nat.lt_succ_self x) x2]; exact hcj)
  obtain ⟨X, k, k1, k2, -, e2, -, near, -, land⟩ := hcj
  have νx := near ν F.mem (F.min j hj jν)
  have h1 := (key x mx x2.le).1
  have kr : k ≤ rnk j := by
    by_contra h
    have := F.sg.turn j hj _ k (F.sg.rk1 j hj) k2 (not_le.1 h)
    rw [← (F.sg.own j hj).2] at this
    linarith
  have kr : (k : ℝ) ≤ rnk j := by exact_mod_cast kr
  have h2 := F.anti F.mem x1 x2.le le_rfl
  have h3 := F.sg.row j hj
  linarith

end numbers

/-! ## 2. The run -/

section time

open SevenSpan (plc tgt)
open SevenMixed (Duo)
open SevenSeenService (halfOf mem_half below far)
open SevenLooseBreak (Low Opn)
open SevenLooseHalt (inner_of)
open SevenLooseInner (LastStep)
open SevenLastOutsideOld (RestRooted)
open SevenLastHomeStrip (Reads)
open SevenLastHomeJoin (Foreign)
open SevenLastHomeRest (OutRest)
open SevenLastHomeInRest (Past)
open SevenLastHomeInLess (crestEpochs)
open SevenLastHomeInTop (Perch)
open SevenLastHomeInPerch (Early InPerchMany)
open SevenLastManyEightRest (restEpochs)
open SevenLastHomeInPerchThree (Shallow)
open SevenLastHomeInUnmarked (AllOld PerchOld HomePerchOld perch_rest_ends over_or_homePerchOld)
open SevenLastHomeInShallow (Stalled PerchStalled HomePerchStalled shallow_ends)

variable {δ : ℝ} {w : SepWorld} {r : SepERun (axesAt δ) program w.1 w.junk} {α c b b' H X : ℝ} {e : Fin w.1.n ≃ Fin w.1.n} {l l' j : Fin w.1.n} {s t T N J : ℕ}

/-- **After a rest, up to the first last step, not all targets of a half that is on its rows are old**: some follower of the half of `l'` has its target on its row.  Every even `n ≥ 8`, any colours; nothing is assumed on the places of the leaders. -/
theorem allOld_one_rests (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (rows : ∀ k ∈ halfOf (plc r α c t) b', gap w.1.col (plc r α c t) X k = 0) : ¬ AllOld r α c b' X t := by
  intro A
  obtain ⟨s₀, P⟩ := Past.of O hH hN K st first hE
  have D := O.duo
  have n6 : 6 ≤ w.1.n := by omega
  have hκ : (0 : ℝ) ≤ (palette w.1.col).card := Nat.cast_nonneg _
  have tm₀ := P.team D le_rfl P.le
  have tmt := P.team D P.le le_rfl
  have hh : ∀ {g}, g ∈ halfOf (plc r α c t) b' ↔ g ∈ halfOf (plc r α c s₀) b' := fun {g} => by rw [SevenSeenService.same_half tm₀ tmt, mem_half]
  have R := SevenLastHomeInside.raw_of (N := N) O n6 (O.rels hH).1 (O.rels hH).2 (by linarith) (epochs_fewer hE (by unfold SevenLooseReturn.outEpochs; omega)) P.le P.rest P.loose P.inn P.first
  obtain ⟨ν, a, V, q, hq⟩ := SevenLooseHalves.nearest_ex tm₀ (D.cells s₀) n6 D.even (D.lead' s₀).1
  have F := R.flow V.mem V.min hq
  have h3 := SevenLateSignals.half_three tm₀ D.even n8 (D.lead' s₀).1
  obtain ⟨j, hj, max⟩ := Finset.exists_max_image (halfOf (plc r α c s₀) b') (far (plc r α c s₀) b') ⟨q, hq.1⟩
  have last : ∀ q ∈ halfOf (plc r α c s₀) b', q ≠ j → far (plc r α c s₀) b' q < far (plc r α c s₀) b' j := fun q hq qj =>
    lt_of_le_of_ne (max q hq) fun h => qj (F.fan.key q hq j hj h)
  have jν : j ≠ ν := fun h => by
    have h1 := V.min q hq.1 hq.2
    have h2 := max q hq.1
    rw [h] at h2
    exact absurd h1 (not_lt.2 h2)
  have h5 := Finset.pred_card_le_card_erase (s := halfOf (plc r α c s₀) b') (a := ν)
  have h6 := Finset.pred_card_le_card_erase (s := (halfOf (plc r α c s₀) b').erase ν) (a := j)
  obtain ⟨f, hf⟩ := Finset.card_pos.1 (by omega : 0 < (((halfOf (plc r α c s₀) b').erase ν).erase j).card)
  obtain ⟨fj, hf⟩ := Finset.mem_erase.1 hf
  obtain ⟨fν, hf⟩ := Finset.mem_erase.1 hf
  have on : ∀ k ∈ halfOf (plc r α c s₀) b', (plc r α c t k).2 = X - below w.1.col k := fun k hk => by
    have h1 : (plc r α c t k).2 - (X - below w.1.col k) = 0 := rows k (hh.2 hk)
    linarith
  have old : ∀ k ∈ halfOf (plc r α c s₀) b', (tgt r α c t k).2 < X - below w.1.col k := fun k hk => A k (hh.2 hk)
  have key : (plc r α c t ν).2 + below w.1.col ν - below w.1.col j ≤ (tgt r α c t j).2 :=
    allOld_far_target F P.le hj jν last hf fν fj (by rw [on f hf]; exact old f hf) (by rw [on j hj]; exact old j hj)
  rw [on ν V.mem] at key
  linarith [old j hj]

/-- **At `Perch` some follower of the half of `l` has its target on its row**: `AllOld` does not occur. -/
theorem perch_not_allOld (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T)
    (h : Perch r α c b b' l l' j X t) : ¬ AllOld r α c b X t :=
  allOld_one_rests O.symm n8 hH.symm hN (SevenLastHomeInside.rooted_symm K) st first hE fun k hk => (h.rows k hk).1

/-- **`Perch` ends unless it is `Shallow` and `Stalled`**: else it is impossible in a run that is not over up to `T`. -/
theorem perch_ends (O : Opn r α c e b b' l l' T) (n8 : 8 ≤ w.1.n) (hH : Low r α c H l l') (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α))
    (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α)) (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v)
    (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + restEpochs J N) t T) (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b')
    (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) : Shallow r α c b' j X t ∧ Stalled r α c b b' l j X t := by
  by_cases sh : Shallow r α c b' j X t
  · exact ⟨sh, by_contra fun no => shallow_ends O n8 hH hN hJ K st first hE hE' home home' inw h sh no⟩
  · exfalso
    refine perch_not_allOld O n8 hH hN K st first hE h fun k hk => not_le.1 fun hz => ?_
    exact perch_rest_ends O n8 hH hN hJ K st first hE hE' home home' inw h sh hk hz

/-! ## 3. What is left of `Perch` -/

/-- **What is left of `Perch`, a condition on the state at `t` only**: some companion of `j` is shallow, and `Stalled`. -/
def PerchShallow (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l j : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop :=
  Shallow r α c b' j X t ∧ Stalled r α c b b' l j X t

/-- It is part of the residual of 7917. -/
theorem PerchShallow.old (h : PerchShallow r α c b b' l j X t) : PerchOld r α c b b' l l' j X t T := .inl h.1

/-- It is part of the residual of 7918. -/
theorem PerchShallow.stalled (h : PerchShallow r α c b b' l j X t) : PerchStalled r α c b b' l l' j X t T := ⟨.inl h.1, fun _ => h.2⟩

/-- **`Perch` at a first last step: over in time or `PerchShallow`**, every even `n ≥ 8`, any number of colours. -/
theorem over_or_perchShallow (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + restEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (inw : offs b' (tgt r α c t l').1 < 0) (h : Perch r α c b b' l l' j X t) :
    (∃ v ≤ T, Over r α c v) ∨ PerchShallow r α c b b' l j X t := by
  by_cases hO : ∃ v ≤ T, Over r α c v
  · exact .inl hO
  · exact .inr (perch_ends ⟨D, hF, fun v hv h => hO ⟨v, hv, h⟩⟩ n8 hH hN hJ K st first hE hE' home home' inw h)

/-- **What is left with the target of `l'` strictly inside**: a foreign colour is read; or none is read, `n = 8`, there are three colours or more, and the state is `Perch` with `PerchShallow`. -/
structure InPerchShallow (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (X : ℝ) (t : ℕ) : Prop where
  old : InPerchMany r α c b b' l l' X t
  why : Foreign r α c X t ∨ (¬ Foreign r α c X t ∧ w.1.n = 8 ∧ 3 ≤ (palette w.1.col).card ∧ Early r α c b b' t ∧ ∃ j, Perch r α c b b' l l' j X t ∧ PerchShallow r α c b b' l j X t)

/-- **The residual of this file**, for the leader `l'` whose target is off its base column; a condition on the state at `t`. -/
def HomePerchShallow (r : SepERun (axesAt δ) program w.1 w.junk) (α c b b' : ℝ) (l l' : Fin w.1.n) (t : ℕ) : Prop :=
  ∃ X, Reads r α c t X ∧ (OutRest r α c b b' l l' X t ∨ InPerchShallow r α c b b' l l' X t)

/-- It is part of `HomePerchOld`. -/
theorem HomePerchShallow.old (h : HomePerchShallow r α c b b' l l' t) : HomePerchOld r α c b b' l l' t T := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, h5, h6⟩⟩⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr ⟨h, .inl h1⟩⟩, ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, h5, h6.old⟩⟩⟩]

/-- It is part of `HomePerchStalled`. -/
theorem HomePerchShallow.stalled (h : HomePerchShallow r α c b b' l l' t) : HomePerchStalled r α c b b' l l' t T := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, h5, h6⟩⟩⟩ := h
  exacts [⟨X, R, .inl h⟩, ⟨X, R, .inr ⟨h, .inl h1⟩⟩, ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, h5, h6.stalled⟩⟩⟩]

/-- `HomePerchOld` at the first last step: over in time or `HomePerchShallow`. -/
theorem over_or_shallow (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (hE : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T) (hE' : r.EpochsBetween (1 + restEpochs J N) t T)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (h : HomePerchOld r α c b b' l l' t T) : (∃ v ≤ T, Over r α c v) ∨ HomePerchShallow r α c b b' l l' t := by
  obtain ⟨X, R, h | ⟨h, h1 | ⟨h1, h2, h3, h4, j, hP, -⟩⟩⟩ := h
  · exact .inr ⟨X, R, .inl h⟩
  · exact .inr ⟨X, R, .inr ⟨h, .inl h1⟩⟩
  · exact (over_or_perchShallow D n8 hF hH hN hJ K st first hE hE' home home' h.old.old.old.old.old.old.old.old.old.inw hP).imp id fun h5 => ⟨X, R, .inr ⟨h, .inr ⟨h1, h2, h3, h4, j, hP, h5⟩⟩⟩

/-- **Case B with both leaders home, the residual with `PerchShallow` for `PerchOld`.** -/
theorem over_or_homePerchShallow (D : Duo r α c e b b' l l') (n8 : 8 ≤ w.1.n) (hF : IsFrame w.1.n α c (Finset.univ.image w.1.start)) (hH : Low r α c H l l')
    (hN : H + 6 * (palette w.1.col).card + 9 + 2 * (δ / α) ≤ N * (δ / α)) (hJ : H + 8 * (palette w.1.col).card + 10 ≤ J * (δ / α))
    (K : RestRooted r α c b b' l l' s) (st : s ≤ t) (first : ∀ v, s ≤ v → v < t → ¬ LastStep r α c v) (St : LastStep r α c t)
    (home : (plc r α c t l).1 = b) (home' : (plc r α c t l').1 = b') (off : (tgt r α c t l).1 ≠ b ∨ (tgt r α c t l').1 ≠ b')
    (hE : r.EpochsBetween (crestEpochs J N (SevenStartEnds.size δ w.1)) t T) : (∃ v ≤ T, Over r α c v) ∨ HomePerchShallow r α c b b' l l' t ∨ HomePerchShallow r α c b' b l' l t := by
  have E1 : r.EpochsBetween (SevenLooseReturn.outEpochs N) t T := epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs; omega)
  have E2 : r.EpochsBetween (1 + restEpochs J N) t T :=
    epochs_fewer hE (by unfold crestEpochs SevenLastHomeRest.restEpochs SevenLastHomeJoin.homeEpochs SevenLastHomeFar.outEpochs restEpochs; omega)
  rcases over_or_homePerchOld D n8 hF hH hN hJ K st first St home home' off hE with h | h | h
  · exact .inl h
  · exact (over_or_shallow D n8 hF hH hN hJ K st first E1 E2 home home' h).imp id .inl
  · exact (over_or_shallow D.symm n8 hF hH.symm hN hJ (SevenLastHomeInside.rooted_symm K) st first E1 E2 home' home h).imp id .inr

end time

end SevenLastHomeInAllOld

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

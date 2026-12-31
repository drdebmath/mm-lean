module

public import MobilityMatters.Survey.Separation.Async.SevenPoor

@[expose] public section

/-!
# Loose even teams: one open run can have two heights (our revised program, seventh revision)

Hub task 7427, after task 7419 (`SevenPoor`).  This is about **our** seventh revision (`RevisedSeven.lean`) of the program for
[Flocchini2025Separation], Theorem 2 (pp. 186-189: the algorithm with its signals, p. 188), never about the printed program: nothing here says
that the paper is right or wrong.  No survey row is booked.

`SevenPoor` shows that in a start of a `Loose` team a robot can read another height than the `Ξ` of `OnRows`, and that **at one time** all calls and sound
views agree on the height.  It leaves the statement to try: *the height of the first call is kept along the whole open run*.

## Result: this is false for `n = 6`

* `two_heights`: for every least move `δ > 0` there is an admitted run of six robots with the colours `1, 0, 0, 1, 0, 1` (from left to right), from idle
  robots, `OnRows` for `0`, with times `t < u` such that the start is not over at any time up to `u + 1`, and
  * up to `t` all followers rest at their places of the start; at `t` follower `1` looks while its leader calls it to its row under `0`, and it goes there;
  * at `u` follower `2` looks while the same leader calls it to the row of rank `2` under `η = √3/6 - sin(π/12)/3` (about `0.2024`), and it goes there;
  * at `u + 1` the followers `1` and `4` still have their rows under `0` as targets.  So the *pending targets* are not under one height either;
  * `Exact` fails at `u` for the height `0`.
* `OneHeight n`: the general statement, for all teams of `n` robots.  `not_one_height`: `OneHeight 6` is false.
* `loose6`: the team is `Loose` (as every team of 6 or 8 robots, `SevenPoor.loose_eight`).

## Why

A call is read off the place of the leader alone: `(b ± cos(a)/3, X - sin(a)/3)`, where the angle `a` tells the follower and the rank.  The same height
of a leader fits several pairs of a height `X` and an angle: `0 - sin 15° / 3 = η - sin 60° / 3`.
1. The right leader stands `0.33` from its base, on no signal point, so the start is not sound (`blind`), and both leaders break: a sideways move from
   the disc to `1/2` outside (`look_out`).  Both moves pass, at the constant height `-sin 15° / 3`, first the point for an angle of `15°` under `0` and later
   the point for `60°` under `η`.
2. While they are seen at the first points, both nearest followers `1` and `4` are called to their rows under `0` (`call_1`, `call_4`, `look_1`, `look_4`).
3. The followers `1` and `4` are seen on their way at `η - 3/2`: these are their rows under `η`.
4. The leaders are seen at the second points.  Now the places are those of a service under `η`, if follower `2`, which does not know its colour, takes `1` for
   it; its gate is open and it obeys (`stand_late`, `call_2`, `look_2`).

`Stand.gate` is the general form of `SevenPoor.Trap.gate`: the gate of `i` is open if the places are those of a service for some own colour of `i`.
The start stays open (`now_open`) because the left leader is inside while its target is at the break.
`Ext`, `move_ext`, `look_ext`, `fair_run` build explicit runs of any even team; they are the tools of `SevenWrongCall`, there for 18 robots only.

## What was checked, and what is assumed

| Statement | Status |
|---|---|
| Item 1 of the task, one height along the open run, `n = 6` (`OneHeight 6`) | REFUTED here, for our revised program: `not_one_height` |
| `two_heights` (`hδ : 0 < δ`) | PROVED here, for our revised program; one team, one start |
| `Stand.sound`, `Stand.gate` (`hn : 5 ≤ n`, `hodd` (`n` even), `T : Stand`; `hκ` (colours of the others), `hQ : Sight`) | PROVED here; places at one time, no run |
| Item 2, the start of a `Loose` team of six robots gets over in time | NOT PROVED; it can no longer go through item 1 |
| Items 1 and 2 for `n = 8` and for all other `Loose` even teams | OPEN; nothing is proved here |
| Theorem 2 of the paper | NOT STATED here |

**Search.**  The run was found by hand and checked with a C++ copy of our rules.  The random searches do not see it: the one of task 7419 (2905824 runs) and a new one
in which followers also stop at the crossing heights (13.5 CPU-minutes; `n = 6`, two colours: 1519969 runs; `n = 8`, two and three colours: 2347624 and 1845883) found
no run with two heights.  For `n = 6` such a run exists, so **these zeros are no evidence** for `n = 8`.  All these runs got over within 11 epochs; this is weak evidence
too, for the same reason.  The theorems do not use the search.

## What still separates this from the row

* Getting over, for `Loose` even teams, must be shown without one height for the whole run.  In the run above the leaders have a break as pending target
  while the calls are read, so the calls are accidents of a move in transit; a proof could treat the time of the breaks apart.
* `n = 8`: here a half has three followers, so in each half two of them must be on their rows under both heights, or on their way, at the right moment.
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

namespace SevenLooseRun

open Settle (Cells)
open SevenOver (HomeX WaitX homeAt_iff waitAt_iff view_pts)
open SevenCalls (Even even_of)
open SevenRowGroups (Fol Far Ex colOf Shows fol_iff at_col on_col half_pos ne_zero foll_far sig_shift shows_lead offs_base)
open SevenRowsNear (OnRows at_row rowOf_eq foll_of shown)
open SevenNotRich (points fold_points shape_points framed_points points_inj team)
open SevenPoor (In in_right in_left Exact one_height view_half called_step)

/-! ## Event runs: gluing (as in `SevenWrongCall`, there for 18 robots) -/

section generic

variable {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S} {paths : Paths sys}

/-- The run `r` up to time `N`, then the events `e` with the choices `a`. -/
def join (r : ERun sys alg paths) (N : ℕ) (e : ℕ → Ev n sys.Pos) (a : ℕ → sys.Adv) : ERun sys alg paths where
  c₀ := r.c₀
  ev k := if k < N then r.ev k else e (k - N)
  adv k := if k < N then r.adv k else a (k - N)

theorem join_state (r : ERun sys alg paths) (N : ℕ) (e : ℕ → Ev n sys.Pos) (a : ℕ → sys.Adv) :
    ∀ k ≤ N, (join r N e a).state k = r.state k
  | 0, _ => rfl
  | k + 1, h => by
    have hk : k < N := h
    have h1 : (join r N e a).ev k = r.ev k := ite_eq_left hk
    have h2 : (join r N e a).adv k = r.adv k := ite_eq_left hk
    show ((join r N e a).state k).run _ _ ((join r N e a).adv k) ((join r N e a).ev k) =
      (r.state k).run _ _ (r.adv k) (r.ev k)
    rw [join_state r N e a k hk.le, h1, h2]

theorem join_ev (r : ERun sys alg paths) (N : ℕ) (e : ℕ → Ev n sys.Pos) (a : ℕ → sys.Adv) (u : ℕ) : (join r N e a).ev (N + u) = e u := by
  have h : (join r N e a).ev (N + u) = e (N + u - N) := ite_eq_right (by omega)
  rw [h, Nat.add_sub_cancel_left]

theorem join_adv (r : ERun sys alg paths) (N : ℕ) (e : ℕ → Ev n sys.Pos) (a : ℕ → sys.Adv)
    (X : sys.Adv → Prop) (h : ∀ k, X (r.adv k)) (h' : ∀ k, X (a k)) (k : ℕ) : X ((join r N e a).adv k) := by
  by_cases hk : k < N
  · have : (join r N e a).adv k = r.adv k := ite_eq_left hk
    rw [this]; exact h k
  · have : (join r N e a).adv k = a (k - N) := ite_eq_right hk
    rw [this]; exact h' _

theorem join_succ (r : ERun sys alg paths) (N : ℕ) (e : Ev n sys.Pos) (a : sys.Adv) :
    (join r N (fun _ => e) (fun _ => a)).state (N + 1) = (r.state N).run alg paths a e := by
  have h1 : (join r N (fun _ => e) (fun _ => a)).ev N = e := ite_eq_right (lt_irrefl N)
  have h2 : (join r N (fun _ => e) (fun _ => a)).adv N = a := ite_eq_right (lt_irrefl N)
  show ((join r N _ _).state N).run _ _ ((join r N _ _).adv N) ((join r N _ _).ev N) = _
  rw [join_state r N _ _ N le_rfl, h1, h2]

theorem ev_look (s : EState sys S) (a : sys.Adv) (i : Fin n) (h : s.phase i = .idle) :
    s.run alg paths a (.look i) = { s with phase := Function.update s.phase i (.looked a s.seen) } := by
  simp only [EState.run, h]

theorem ev_compute (s : EState sys S) (a a' : sys.Adv) (cf : Fin n → sys.Pos × sys.Light) (i : Fin n) (h : s.phase i = .looked a cf) :
    s.run alg paths a' (.compute i) =
      { conf := Function.update s.conf i
          (((s.conf i).1.1, paths.write (sys.look a cf i) (s.conf i).1.2
            (alg.compute (s.conf i).2 (sys.look a cf i)).2.1),
            (alg.compute (s.conf i).2 (sys.look a cf i)).1)
        phase := Function.update s.phase i
          (.moving (sys.move a cf i (alg.compute (s.conf i).2 (sys.look a cf i)).2.2)) } := by
  simp only [EState.run, h]

/-- The end of a *Compute* of a robot that has not looked changes nothing. -/
theorem ev_nothing (s : EState sys S) (a : sys.Adv) (i : Fin n) (h : ∀ b cf, s.phase i ≠ .looked b cf) : s.run alg paths a (.compute i) = s := by
  cases hp : s.phase i with
  | idle => simp [EState.run, hp]
  | looked b cf => exact absurd hp (h b cf)
  | moving z => simp [EState.run, hp]

theorem ev_progress (s : EState sys S) (a : sys.Adv) (i : Fin n) (y q : sys.Pos)
    (h : s.phase i = .moving y) (hq : paths.on (s.conf i).1.1 y q) :
    s.run alg paths a (.progress i q) = { s with conf := Function.update s.conf i ((q, (s.conf i).1.2), (s.conf i).2) } := by
  simp only [EState.run, h, hq, ite_true]

theorem ev_arrive (s : EState sys S) (a : sys.Adv) (i : Fin n) (y : sys.Pos) (h : s.phase i = .moving y) :
    s.run alg paths a (.arrive i) =
      { conf := Function.update s.conf i ((y, (s.conf i).1.2), (s.conf i).2)
        phase := Function.update s.phase i .idle } := by
  simp only [EState.run, h]

/-- The fair continuation: robot after robot ends its cycle and does a complete one. -/
def rest {Q : Type*} (h0 : 0 < n) (k : ℕ) : Ev n Q :=
  if k % 4 = 0 then .arrive ⟨k / 4 % n, Nat.mod_lt _ h0⟩
  else if k % 4 = 1 then .look ⟨k / 4 % n, Nat.mod_lt _ h0⟩
  else if k % 4 = 2 then .compute ⟨k / 4 % n, Nat.mod_lt _ h0⟩
  else .arrive ⟨k / 4 % n, Nat.mod_lt _ h0⟩

theorem join_fair (h0 : 0 < n) (r : ERun sys alg paths) (N : ℕ) (a : ℕ → sys.Adv) : (join r N (rest h0) a).Fair := by
  intro i T
  have hev := join_ev r N (rest h0) a
  generalize join r N (rest h0) a = g at hev
  have hi : i.val < n := i.isLt
  obtain ⟨K, hK⟩ : ∃ K, K = 4 * (n * T + i.val) := ⟨_, rfl⟩
  have hrob : ∀ u < 4, (⟨(K + u) / 4 % n, Nat.mod_lt _ h0⟩ : Fin n) = i := fun u hu =>
    Fin.ext (by
      show (K + u) / 4 % n = i.val
      rw [show (K + u) / 4 = n * T + i.val by omega, Nat.mul_add_mod, Nat.mod_eq_of_lt hi])
  have e0 : g.ev (N + K) = .arrive i := by
    rw [hev, ← hrob 0 (by norm_num)]
    exact ite_eq_left (by omega)
  have e1 : g.ev (N + K + 1) = .look i := by
    rw [Nat.add_assoc, hev, ← hrob 1 (by norm_num)]
    exact (ite_eq_right (by omega)).trans (ite_eq_left (by omega))
  have e2 : g.ev (N + K + 2) = .compute i := by
    rw [Nat.add_assoc, hev, ← hrob 2 (by norm_num)]
    exact (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (ite_eq_left (by omega)))
  have e3 : g.ev (N + K + 3) = .arrive i := by
    rw [Nat.add_assoc, hev, ← hrob 3 (by norm_num)]
    exact (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (ite_eq_right (by omega)))
  have s1 : ∀ y, (g.state (N + K + 1)).phase i ≠ .moving y := by
    intro y
    show ((g.state (N + K)).run alg paths (g.adv (N + K)) (g.ev (N + K))).phase i ≠ _
    rw [e0]
    cases hp : (g.state (N + K)).phase i with
    | idle => simp [EState.run, hp]
    | looked a cf => simp [EState.run, hp]
    | moving z => simp [EState.run, hp]
  have s2 : ∃ a cf, (g.state (N + K + 2)).phase i = .looked a cf := by
    show ∃ a cf, ((g.state (N + K + 1)).run alg paths (g.adv (N + K + 1)) (g.ev (N + K + 1))).phase i = _
    rw [e1]
    cases hp : (g.state (N + K + 1)).phase i with
    | idle => exact ⟨g.adv (N + K + 1), (g.state (N + K + 1)).seen, by simp [EState.run, hp]⟩
    | looked a cf => exact ⟨a, cf, by simp [EState.run, hp]⟩
    | moving z => exact absurd hp (s1 z)
  have s3 : ∃ y, (g.state (N + K + 3)).phase i = .moving y := by
    obtain ⟨a, cf, hp⟩ := s2
    show ∃ y, ((g.state (N + K + 2)).run alg paths (g.adv (N + K + 2)) (g.ev (N + K + 2))).phase i = _
    rw [e2, ev_compute _ a _ cf i hp]
    exact ⟨_, Function.update_self ..⟩
  have hT : T ≤ n * T := Nat.le_mul_of_pos_left T h0
  exact ⟨N + K + 3, by omega, e3, s3⟩

end generic
/-! ## Runs of an even team from idle robots on grid places -/

/-- Inside a cell the unfolding is a translation. -/
theorem unfold_sub {n : ℕ} (hn : 5 ≤ n) (hodd : ¬ Odd n) (j : Fin n) {u v : ℝ} (hu : FCol n j u) (hv : FCol n j v) :
    Three.unfold n v - Three.unfold n u = v - u := by
  have h5 : (5 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : half n = ((n : ℝ) - 1) / 2 := rfl
  have h0 := half_pos hn
  unfold FCol Sel at hu hv
  rcases hu with ⟨hb, hu⟩ | ⟨hb, hu⟩ <;> rcases hv with ⟨hb', hv⟩ | ⟨hb', hv⟩
  · rcases (base_even hodd).1 hb with h | h
    · rw [h, wide_half h0] at hu hv
      have key : ∀ {w : ℝ}, -(1 / 3) < w - half n ∧ w - half n ≤ 1 / 2 → Three.unfold n w = w - (n / 2 - 1) := fun {w} h => by
        unfold Three.unfold
        rw [ite_eq_right hodd, abs_of_pos (by linarith [h.1]), ite_eq_right (by linarith [h.1]), Real.sign_of_pos (by linarith [h.1])]
        ring
      rw [key hu, key hv]; ring
    · rw [h, wide_neg_half h0] at hu hv
      have key : ∀ {w : ℝ}, w + half n < 1 / 3 ∧ -(1 / 2) ≤ w + half n → Three.unfold n w = w + (n / 2 - 1) := fun {w} h => by
        unfold Three.unfold
        rw [ite_eq_right hodd, abs_of_neg (by linarith [h.1]), ite_eq_right (by linarith [h.1]), Real.sign_of_neg (by linarith [h.1])]
        ring
      rw [key hu, key hv]; ring
  · exact absurd hb hb'
  · exact absurd hb' hb
  · rw [hu, hv]; ring

section runs

variable {n m : ℕ} {δ : ℝ} {col : Fin n → Fin m}

/-- The event runs of the program from this start. -/
abbrev Run (hn : 5 ≤ n) (ht : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (δ : ℝ) (x₀ : Fin n → ℝ × ℝ) (h₀ : Cells x₀ (Equiv.refl _)) :=
  SepERun (axesAt δ) program (team hn col ht x₀ h₀).1 (team hn col ht x₀ h₀).junk

/-- In every admitted run the cell of robot `j` is number `j`. -/
theorem even_run (hodd : ¬ Odd n) (h2 : ∃ i j, col i ≠ col j) {hn : 5 ≤ n} {ht : ∀ i, ∃ j, j ≠ i ∧ col j = col i} {x₀ : Fin n → ℝ × ℝ}
    {h₀ : Cells x₀ (Equiv.refl _)} (hδ : 0 < δ) {r : Run hn ht δ x₀ h₀} (hr : EAdmitted (axesAt δ) (team hn col ht x₀ h₀).1 r) :
    Even r 1 0 (Equiv.refl _) ∧ placesAt r 1 0 0 = x₀ := by
  have e0 : placesAt r 1 0 0 = x₀ := by
    show shape n 1 0 (r.posAt 0) = x₀
    rw [start_at hr]; exact shape_points hn h₀
  obtain ⟨e, D⟩ := even_of (w := team hn col ht x₀ h₀) hδ hr hn h2 hodd (framed_points hn h₀).isFrame
  have : e = Equiv.refl _ := Equiv.ext fun j => Fin.ext (by
    have h1 : FCol n (e j) (placesAt r 1 0 0 j).1 := D.cells 0 j
    rw [e0] at h1
    exact h1.index hn (h₀ j))
  rw [this] at D
  exact ⟨D, e0⟩

/-- The states. -/
abbrev St (n m : ℕ) (δ : ℝ) := EState (colouredSystem (axesAt δ) n m) (Fin m)

/-- Compass frames; a *Look* leads to a stop at the fraction `τ`. -/
def halt {n : ℕ} (τ : ℝ) : PlaneAdv n := ⟨fun _ => compassFrame, fun _ => τ⟩

theorem halt_ok (δ τ : ℝ) : FramesOk (framesValue (axesAt δ).frames) (halt (n := n) τ) := fun _ => (framesValue (axesAt δ).frames).frames.one_mem

/-- One event with these choices. -/
def go (J : Fin m) (s : St n m δ) (τ : ℝ) (e : Ev n P) : St n m δ :=
  s.run (progAlg (axesAt δ) program n m J) (colouredPaths (axesAt δ) n m) (halt τ) e

/-- The places and the targets in a state, folded. -/
def vis (s : St n m δ) : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) :=
  (shape n 1 0 fun i => (s.conf i).1.1, shape n 1 0 (Two.aimBy program s))

/-- **Between two cycles**: the places are `x`; every robot is idle with its place for its target, or it is on its way to its target `y`. -/
structure Norm (col : Fin n → Fin m) (s : St n m δ) (x y : Fin n → ℝ × ℝ) : Prop where
  conf : ∀ j, s.conf j = ((points x j, col j), col j)
  phase : ∀ j, (s.phase j = .idle ∧ y j = x j) ∨ s.phase j = .moving (points y j)
  cx : Cells x (Equiv.refl _)
  cy : Cells y (Equiv.refl _)

variable {x y : Fin n → ℝ × ℝ} {i : Fin n} {hn : 5 ≤ n} {ht : ∀ i, ∃ j, j ≠ i ∧ col j = col i} {x₀ : Fin n → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)}

theorem Norm.vis {s : St n m δ} (hn : 5 ≤ n) (h : Norm col s x y) : vis s = (x, y) := by
  refine Prod.ext ?_ ?_
  · show shape n 1 0 (fun i => (s.conf i).1.1) = x
    rw [show (fun i => (s.conf i).1.1) = points x from funext fun j => by rw [h.conf j]]
    exact shape_points hn h.cx
  · show shape n 1 0 (Two.aimBy program s) = y
    rw [show Two.aimBy program s = points y from funext fun j => ?_]
    · exact shape_points hn h.cy
    · rcases h.phase j with ⟨h1, h2⟩ | h1
      · unfold Two.aimBy; rw [h1]
        show (s.conf j).1.1 = _
        rw [h.conf j]; unfold points; rw [h2]
      · unfold Two.aimBy; rw [h1]

/-- The run starts in the world, in frames of the axes. -/
structure Good (r : Run hn ht δ x₀ h₀) : Prop where
  start : r.c₀ = startConf (axesAt δ) (team hn col ht x₀ h₀).1
  fine : ∀ t, FramesOk (framesValue (axesAt δ).frames) (r.adv t)

/-- **`r'` goes on from `r` at time `N` up to time `N'`**, and places and targets have the property `O` all the time. -/
structure Ext (O : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) → Prop) (r r' : Run hn ht δ x₀ h₀) (N N' : ℕ) : Prop where
  le : N ≤ N'
  old : ∀ k ≤ N, r'.state k = r.state k
  evs : ∀ k < N, r'.ev k = r.ev k
  ok : ∀ k, N ≤ k → k ≤ N' → O (vis (r'.state k))

variable {O : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) → Prop} {r r' r'' : Run hn ht δ x₀ h₀} {N N' N'' : ℕ}

theorem Ext.refl (r : Run hn ht δ x₀ h₀) {N : ℕ} (h : O (vis (r.state N))) : Ext O r r N N :=
  ⟨le_rfl, fun _ _ => rfl, fun _ _ => rfl, fun k h1 h2 => by rw [le_antisymm h2 h1]; exact h⟩

theorem Ext.mono {O' : (Fin n → ℝ × ℝ) × (Fin n → ℝ × ℝ) → Prop} (h : Ext O r r' N N') (hO : ∀ q, O q → O' q) : Ext O' r r' N N' :=
  ⟨h.le, h.old, h.evs, fun k h1 h2 => hO _ (h.ok k h1 h2)⟩

theorem Ext.trans (h : Ext O r r' N N') (h' : Ext O r' r'' N' N'') : Ext O r r'' N N'' := by
  refine ⟨h.le.trans h'.le, fun k hk => (h'.old k (hk.trans h.le)).trans (h.old k hk),
    fun k hk => (h'.evs k (lt_of_lt_of_le hk h.le)).trans (h.evs k hk), fun k h1 h2 => ?_⟩
  by_cases hk : k ≤ N'
  · rw [h'.old k hk]; exact h.ok k h1 hk
  · exact h'.ok k (not_le.1 hk).le h2

/-- One more event. -/
theorem one (hG : Good r) (N : ℕ) (τ : ℝ) (e : Ev n P) (h0 : O (vis (r.state N))) (h : O (vis (go (team hn col ht x₀ h₀).junk (r.state N) τ e))) :
    ∃ r' : Run hn ht δ x₀ h₀, Good r' ∧ Ext O r r' N (N + 1) ∧ r'.state (N + 1) = go (team hn col ht x₀ h₀).junk (r.state N) τ e ∧ r'.ev N = e := by
  have hs := join_succ r N e (halt τ)
  have ho := join_state r N (fun _ => e) (fun _ => halt τ)
  refine ⟨join r N (fun _ => e) (fun _ => halt τ), ⟨hG.start, join_adv r N _ _ _ hG.fine fun _ => halt_ok δ τ⟩, ⟨Nat.le_succ N, ho, fun k hk => ite_eq_left hk, fun k h1 h2 => ?_⟩, hs,
    ite_eq_right (lt_irrefl N)⟩
  rcases Nat.lt_or_ge N k with h3 | h3
  · obtain rfl : k = N + 1 := by omega
    rw [hs]; exact h
  · rw [ho k h3, le_antisymm h3 h1]; exact h0

/-- **A move goes on**: one event, or none if the robot rests. -/
theorem move_ext (hodd : ¬ Odd n) (hG : Good r) (hN : Norm col (r.state N) x y) {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (h0 : O (x, y))
    {x' : Fin n → ℝ × ℝ} (hx' : Function.update x i (partWay (x i) (y i) β) = x') (hc : Cells x' (Equiv.refl _)) (h1 : O (x', y)) :
    ∃ (r' : Run hn ht δ x₀ h₀) (N' : ℕ), Good r' ∧ Ext O r r' N N' ∧ Norm col (r'.state N') x' y := by
  have hO : O (SevenLooseRun.vis (r.state N)) := by rw [hN.vis hn]; exact h0
  rcases hN.phase i with ⟨h2, h3⟩ | h2
  · refine ⟨r, N, hG, Ext.refl r hO, ?_⟩
    have e : x' = x := by
      have : partWay (x i) (y i) β = x i := by rw [h3]; unfold partWay; exact Prod.ext (by simp) (by simp)
      rw [← hx', this]; exact Function.update_eq_self i x
    rw [e]; exact hN
  · have x'i : x' i = partWay (x i) (y i) β := by rw [← hx']; exact Function.update_self ..
    have x'o : ∀ j, j ≠ i → x' j = x j := fun j hj => by rw [← hx']; exact Function.update_of_ne hj _ _
    have hq : (colouredPaths (axesAt δ) n m).on ((r.state N).conf i).1.1 (points y i) (points x' i) := by
      rw [hN.conf i]
      show points x' i ∈ segment ℝ (points x i) (points y i)
      rw [segment_eq_image']
      refine ⟨β, ⟨b0, b1⟩, ?_⟩
      refine eq_pt ?_ ?_
      · show (pt (unfold n (x i).1) (x i).2) 0 + β * ((pt (unfold n (y i).1) (y i).2) 0 - (pt (unfold n (x i).1) (x i).2) 0) = _
        rw [pt_zero, pt_zero, unfold_sub hn hodd i (hN.cx i) (hN.cy i)]
        have h4 := unfold_sub hn hodd i (hN.cx i) (hc i)
        rw [x'i] at h4 ⊢
        unfold partWay at h4 ⊢; simp only at h4 ⊢; linarith
      · show (pt (unfold n (x i).1) (x i).2) 1 + β * ((pt (unfold n (y i).1) (y i).2) 1 - (pt (unfold n (x i).1) (x i).2) 1) = _
        rw [pt_one, pt_one, x'i]; rfl
    have e1 : go (team hn col ht x₀ h₀).junk (r.state N) 1 (.progress i (points x' i)) = { r.state N with
        conf := Function.update (r.state N).conf i ((points x' i, ((r.state N).conf i).1.2), ((r.state N).conf i).2) } :=
      ev_progress (r.state N) (halt 1) i (points y i) (points x' i) h2 hq
    have n1 : Norm col (go (team hn col ht x₀ h₀).junk (r.state N) 1 (.progress i (points x' i))) x' y := by
      rw [e1]
      refine ⟨fun j => ?_, fun j => ?_, hc, hN.cy⟩
      · show Function.update (r.state N).conf i _ j = _
        by_cases hj : j = i
        · subst hj; exact (Function.update_self ..).trans (by rw [hN.conf j]; rfl)
        · refine ((Function.update_of_ne hj _ _).trans (hN.conf j)).trans ?_
          unfold points; rw [x'o j hj]
      · by_cases hj : j = i
        · subst hj; exact .inr h2
        · exact (hN.phase j).imp (fun h => ⟨h.1, by rw [x'o j hj]; exact h.2⟩) id
    obtain ⟨r', g, E, e, -⟩ := one (O := O) hG N 1 (.progress i (points x' i)) hO (by rw [n1.vis hn]; exact h1)
    exact ⟨r', N + 1, g, E, by rw [e]; exact n1⟩

/-- A robot whose place is its target ends its cycle: at most one event, with no visible change. -/
theorem idle_ext (hG : Good r) (hN : Norm col (r.state N) x y) (hy : y i = x i) (h0 : O (x, y)) :
    ∃ (r' : Run hn ht δ x₀ h₀) (N' : ℕ), Good r' ∧ Ext O r r' N N' ∧ Norm col (r'.state N') x y ∧ (r'.state N').phase i = .idle := by
  have hO : O (SevenLooseRun.vis (r.state N)) := by rw [hN.vis hn]; exact h0
  rcases hN.phase i with ⟨h1, -⟩ | h1
  · exact ⟨r, N, hG, Ext.refl r hO, hN, h1⟩
  · have e1 : go (team hn col ht x₀ h₀).junk (r.state N) 1 (.arrive i) =
        { conf := Function.update (r.state N).conf i ((points y i, ((r.state N).conf i).1.2), ((r.state N).conf i).2)
          phase := Function.update (r.state N).phase i .idle } := ev_arrive (r.state N) (halt 1) i (points y i) h1
    have p1 : (go (team hn col ht x₀ h₀).junk (r.state N) 1 (.arrive i)).phase i = .idle := by rw [e1]; exact Function.update_self ..
    have n1 : Norm col (go (team hn col ht x₀ h₀).junk (r.state N) 1 (.arrive i)) x y := by
      refine ⟨fun j => ?_, fun j => ?_, hN.cx, hN.cy⟩
      · rw [e1]
        show Function.update (r.state N).conf i _ j = _
        by_cases hj : j = i
        · subst hj; refine (Function.update_self ..).trans ?_
          rw [hN.conf j]; unfold points; rw [hy]; rfl
        · exact (Function.update_of_ne hj _ _).trans (hN.conf j)
      · by_cases hj : j = i
        · subst hj; exact .inl ⟨p1, hy⟩
        · have p2 : (go (team hn col ht x₀ h₀).junk (r.state N) 1 (.arrive i)).phase j = (r.state N).phase j := by
            rw [e1]; exact Function.update_of_ne hj _ _
          rw [p2]; exact hN.phase j
    obtain ⟨r', g, E, e, -⟩ := one (O := O) hG N 1 (.arrive i) hO (by rw [n1.vis hn]; exact h0)
    exact ⟨r', N + 1, g, E, by rw [e]; exact n1, by rw [e]; exact p1⟩

/-- **The destination of the program** is the one of the grid rules. -/
theorem dest_grid (hn : 5 ≤ n) (h2 : ∃ i j, col i ≠ col j) (ht : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (hc : Cells x (Equiv.refl _)) {d : ℝ × ℝ}
    (hd : ∀ Q s, Sight (lower (x i).2 x) col i Q → GridStep 1 n (palette col) Q (x i).1 s → (s.1, s.2 + (x i).2) = d) :
    worldDest 1 (points x i) (othersOf (fun j => (points x j, col j)) i) = pt (unfold n d.1) d.2 := by
  have he : ∀ i, FCol (team hn col ht x hc).1.n ((Equiv.refl (Fin n)) i) (fold (team hn col ht x hc).1.n ((points x i 0 - 0) / 1)) := fun i => by
    show FCol n i (fold n ((points x i 0 - 0) / 1))
    rw [fold_points hn hc]; exact hc i
  have hinj := points_inj hn hc
  have hv := Two.viewOf (c := col) hinj ht i
  have sp := worldDest_spec (σ := 1) (.inl rfl) (scene_of_world (team hn col ht x hc).2 (p := points x) hinj i)
  obtain ⟨Q, s, hQ, hs, hsp, hC⟩ := step_units (w := team hn col ht x hc) hn h2 (framed_points hn hc) he hv (.inl rfl) sp
  have hQ : Sight (lower (shape n 1 0 (points x) i).2 (shape n 1 0 (points x))) col i Q := hQ
  have hs : GridStep 1 n (palette col) Q (shape n 1 0 (points x) i).1 s := hs
  rw [shape_points hn hc] at hQ hs
  have h := hd Q s hQ hs
  have key : ∀ W : P, spot n 1 0 (points x i 1) W = s → FCol n i (fold n ((W 0 - 0) / 1)) → W = pt (unfold n d.1) d.2 := fun W h1 h2 => by
    have h3 := unfold_fold hn i.isLt h2
    have h4 : fold n ((W 0 - 0) / 1) = s.1 := congrArg Prod.fst h1
    have h5 : (W 1 - points x i 1) / 1 = s.2 := congrArg Prod.snd h1
    rw [h4, sub_zero, div_one] at h3
    rw [div_one, show points x i 1 = (x i).2 from pt_one _ _] at h5
    rw [← h]
    exact eq_pt h3.symm (sub_eq_iff_eq_add.1 h5)
  exact key _ hsp hC

/-- **A Look**: robot `i` waits, its destination is `d`, and `z` is a stop on the way.  At most three events. -/
theorem look_ext (hodd : ¬ Odd n) (h2 : ∃ i j, col i ≠ col j) (hG : Good r) (hN : Norm col (r.state N) x y) (hy : y i = x i) {z d : ℝ × ℝ}
    (hd : ∀ Q s, Sight (lower (x i).2 x) col i Q → GridStep 1 n (palette col) Q (x i).1 s → (s.1, s.2 + (x i).2) = d)
    (hcd : FCol n i d.1) {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (hz : z = partWay (x i) d β) (h : β = 1 ∨ δ ^ 2 ≤ Six.Service.sqDist (x i) z)
    {y' : Fin n → ℝ × ℝ} (hy' : Function.update y i z = y') (hc' : Cells y' (Equiv.refl _)) (h0 : O (x, y)) (h1 : O (x, y')) :
    ∃ (r' : Run hn ht δ x₀ h₀) (N' : ℕ), Good r' ∧ Ext O r r' N N' ∧ Norm col (r'.state N') x y' ∧
      ∃ k, N ≤ k ∧ k < N' ∧ r'.Looks k i ∧ SevenLooseRun.vis (r'.state k) = (x, y) ∧ SevenLooseRun.vis (r'.state (k + 1)) = (x, y') ∧
        ∀ s, N ≤ s → s ≤ k → SevenLooseRun.vis (r'.state s) = (x, y) := by
  have y'i : y' i = z := by rw [← hy']; exact Function.update_self ..
  have y'o : ∀ j, j ≠ i → y' j = y j := fun j hj => by rw [← hy']; exact Function.update_of_ne hj _ _
  have hD := dest_grid hn h2 ht hN.cx hd
  obtain ⟨r₁, N₁, g₁, E₀, n₁, hi⟩ := idle_ext (O := fun q => q = (x, y)) hG hN hy rfl
  have E₁ : Ext O r r₁ N N₁ := E₀.mono fun q hq => by rw [hq]; exact h0
  set cfg : Fin n → P × Fin m := fun j => (points x j, col j) with hcfg
  have hstop : Two.stopBy program δ (halt β) cfg i = points y' i := by
    have hl := program_look δ (halt β) cfg i (halt_ok δ β)
    have hR : ((halt β).frames i).R 0 0 = 1 := by simp [halt, compassFrame]
    rw [hR] at hl
    have hl := hl.trans hD
    have hzc : FCol n i z.1 := by rw [← y'i]; exact hc' i
    have u1 := unfold_sub hn hodd i (hN.cx i) hcd
    have u2 := unfold_sub hn hodd i (hN.cx i) hzc
    have h2 := SevenWrongCall.stop_toward (δ := δ) (a := (unfold n (x i).1, (x i).2)) (z := (unfold n z.1, z.2)) (d := (unfold n d.1, d.2)) b0 b1 (by
      rw [hz] at u2 ⊢
      unfold partWay at u2 ⊢
      refine Prod.ext ?_ rfl
      simp only at u2 ⊢
      rw [u1]; linarith) (h.imp_right fun h => by
        unfold Six.Service.sqDist at h ⊢
        simp only
        rw [u2]; exact h)
    have e3 : points y' i = pt (unfold n z.1) z.2 := by unfold points; rw [y'i]
    rw [e3]
    refine Eq.trans ?_ h2
    show _ = stopPoint (pt (unfold n (x i).1) (x i).2) (pt (unfold n d.1) d.2) β δ
    rw [← hl]
    rfl
  have hseen : (r₁.state N₁).seen = cfg := funext fun j => congrArg Prod.fst (n₁.conf j)
  have e1 : go (team hn col ht x₀ h₀).junk (r₁.state N₁) β (.look i) =
      { r₁.state N₁ with phase := Function.update (r₁.state N₁).phase i (.looked (halt β) (r₁.state N₁).seen) } :=
    ev_look (r₁.state N₁) (halt β) i hi
  rw [hseen] at e1
  have p1 : (go (team hn col ht x₀ h₀).junk (r₁.state N₁) β (.look i)).phase i = .looked (halt β) cfg := by rw [e1]; exact Function.update_self ..
  have c1 : (go (team hn col ht x₀ h₀).junk (r₁.state N₁) β (.look i)).conf = (r₁.state N₁).conf := by rw [e1]
  have o1 : ∀ j, j ≠ i → (go (team hn col ht x₀ h₀).junk (r₁.state N₁) β (.look i)).phase j = (r₁.state N₁).phase j := fun j hj => by
    rw [e1]; exact Function.update_of_ne hj _ _
  have v1 : SevenLooseRun.vis (go (team hn col ht x₀ h₀).junk (r₁.state N₁) β (.look i)) = (x, y') := by
    refine Prod.ext ?_ ?_
    · show shape n 1 0 (fun j => ((go (team hn col ht x₀ h₀).junk (r₁.state N₁) β (.look i)).conf j).1.1) = x
      rw [c1]; exact congrArg Prod.fst (n₁.vis hn)
    · show shape n 1 0 (Two.aimBy program (go (team hn col ht x₀ h₀).junk (r₁.state N₁) β (.look i))) = y'
      rw [show Two.aimBy program (go (team hn col ht x₀ h₀).junk (r₁.state N₁) β (.look i)) = points y' from funext fun j => ?_]
      · exact shape_points hn hc'
      · by_cases hj : j = i
        · subst hj; unfold Two.aimBy; rw [p1]; exact hstop
        · have e4 : points y' j = points y j := by unfold points; rw [y'o j hj]
          rw [e4]
          unfold Two.aimBy; rw [o1 j hj, c1]
          rcases n₁.phase j with ⟨q1, q2⟩ | q1
          · rw [q1]
            show ((r₁.state N₁).conf j).1.1 = _
            rw [n₁.conf j]; unfold points; rw [q2]
          · rw [q1]
  obtain ⟨r₂, g₂, E₂, s₂, l₂⟩ := one (O := O) g₁ N₁ β (.look i) (by rw [n₁.vis hn]; exact h0) (by rw [v1]; exact h1)
  have p2 : (r₂.state (N₁ + 1)).phase i = .looked (halt β) cfg := by rw [s₂]; exact p1
  have c2 : (r₂.state (N₁ + 1)).conf = (r₁.state N₁).conf := by rw [s₂]; exact c1
  have o2 : ∀ j, j ≠ i → (r₂.state (N₁ + 1)).phase j = (r₁.state N₁).phase j := fun j hj => by rw [s₂]; exact o1 j hj
  have v2 : SevenLooseRun.vis (r₂.state (N₁ + 1)) = (x, y') := by rw [s₂]; exact v1
  have e2 : go (team hn col ht x₀ h₀).junk (r₂.state (N₁ + 1)) β (.compute i) =
      { conf := Function.update (r₂.state (N₁ + 1)).conf i
          ((((r₂.state (N₁ + 1)).conf i).1.1, ((r₂.state (N₁ + 1)).conf i).2), ((r₂.state (N₁ + 1)).conf i).2)
        phase := Function.update (r₂.state (N₁ + 1)).phase i (.moving (Two.stopBy program δ (halt β) cfg i)) } :=
    ev_compute (r₂.state (N₁ + 1)) (halt β) (halt β) cfg i p2
  rw [hstop] at e2
  have n2 : Norm col (go (team hn col ht x₀ h₀).junk (r₂.state (N₁ + 1)) β (.compute i)) x y' := by
    rw [e2]
    refine ⟨fun j => ?_, fun j => ?_, hN.cx, hc'⟩
    · show Function.update (r₂.state (N₁ + 1)).conf i _ j = _
      by_cases hj : j = i
      · subst hj; exact (Function.update_self ..).trans (by rw [c2, n₁.conf j]; rfl)
      · exact (Function.update_of_ne hj _ _).trans (by rw [c2, n₁.conf j])
    · show (Function.update (r₂.state (N₁ + 1)).phase i _ j = _ ∧ y' j = x j) ∨
        Function.update (r₂.state (N₁ + 1)).phase i _ j = .moving (points y' j)
      by_cases hj : j = i
      · subst hj; exact .inr (Function.update_self ..)
      · rw [Function.update_of_ne hj, y'o j hj, o2 j hj]
        have : points y' j = points y j := by unfold points; rw [y'o j hj]
        rw [this]; exact n₁.phase j
  obtain ⟨r₃, g₃, E₃, s₃, -⟩ := one (O := O) g₂ (N₁ + 1) β (.compute i) (by rw [v2]; exact h1) (by rw [n2.vis hn]; exact h1)
  exact ⟨r₃, N₁ + 1 + 1, g₃, (E₁.trans E₂).trans E₃, by rw [s₃]; exact n2, N₁, E₁.le, by omega,
    ⟨(E₃.evs N₁ (Nat.lt_succ_self _)).trans l₂, by rw [E₃.old N₁ (Nat.le_succ _), E₂.old N₁ le_rfl]; exact hi⟩,
    by rw [E₃.old N₁ (Nat.le_succ _), E₂.old N₁ le_rfl]; exact n₁.vis hn, by rw [E₃.old _ le_rfl]; exact v2,
    fun s h1 h2 => by rw [E₃.old s (h2.trans (Nat.le_succ _)), E₂.old s h2]; exact E₀.ok s h1 h2⟩
/-- A *Look* of the first part is one of the longer run. -/
theorem Ext.looks (h : Ext O r r' N N') {k : ℕ} (hk : k < N) (hl : r.Looks k i) : r'.Looks k i :=
  ⟨(h.evs k hk).trans hl.1, by rw [h.old k hk.le]; exact hl.2⟩

/-- Any finite part of a run is a part of an admitted one. -/
theorem fair_run (hG : Good r) (N : ℕ) : ∃ r' : Run hn ht δ x₀ h₀, EAdmitted (axesAt δ) (team hn col ht x₀ h₀).1 r' ∧
    (∀ k ≤ N, r'.state k = r.state k) ∧ ∀ k < N, r'.ev k = r.ev k :=
  ⟨join r N (rest (lt_of_lt_of_le (by norm_num) hn)) (fun _ => halt 1), ⟨hG.start, join_fair (lt_of_lt_of_le (by norm_num) hn) r N _, join_adv r N _ _ _ hG.fine fun _ => halt_ok δ 1⟩,
    join_state r N _ _, fun _ hk => ite_eq_left hk⟩

/-- The start with idle robots. -/
theorem init (hn : 5 ≤ n) (ht : ∀ i, ∃ j, j ≠ i ∧ col j = col i) (δ : ℝ) (x₀ : Fin n → ℝ × ℝ) (h₀ : Cells x₀ (Equiv.refl _)) :
    ∃ r : Run hn ht δ x₀ h₀, Good r ∧ Norm col (r.state 0) x₀ x₀ :=
  ⟨⟨startConf (axesAt δ) (team hn col ht x₀ h₀).1, fun _ => .idle, fun _ => halt 1⟩, ⟨rfl, fun _ => halt_ok δ 1⟩,
    ⟨fun _ => rfl, fun _ => .inl ⟨rfl, rfl⟩, h₀, h₀⟩⟩

end runs

/-! ## An open gate from the places -/

section gate

variable {n m : ℕ} {x : Fin n → ℝ × ℝ} {e : Fin n ≃ Fin n} {col κ : Fin n → Fin m} {X : ℝ} {i : Fin n} {Q S : GridView m}

/-- **Places of a service** under `X`, when `κ` are the colours: in each half the leader is on the signal point of a follower `u` for its row, the
followers nearer to the base are on their rows, `u` is anywhere from its row to `X`, and the others are on `X` or on their rows. -/
structure Stand (e : Fin n ≃ Fin n) (col κ : Fin n → Fin m) (X : ℝ) (x : Fin n → ℝ × ℝ) : Prop where
  cells : Cells x e
  mem : ∀ j, κ j ∈ palette col
  two : ∃ f g, Fol e f ∧ Fol e g ∧ κ f ≠ κ g
  lead : ∀ b, Base n b → ∃ l u, Leads x b l ∧ In e b u ∧ x l = sig n (palette col).card b X (colOf e u) (rk (palette col) (κ u)) ∧
    (∀ f, In e b f → |colOf e f - b| < |colOf e u - b| → (x f).2 = row X (rk (palette col) (κ f))) ∧
    ∀ f, In e b f → (x f).2 = X ∨ (x f).2 = row X (rk (palette col) (κ f)) ∨
      (f = u ∧ row X (rk (palette col) (κ f)) < (x f).2 ∧ (x f).2 < X)

/-- The same places at heights from `v`. -/
theorem Stand.shift (T : Stand e col κ X x) (v : ℝ) : Stand e col κ (X - v) (lower v x) := by
  have hr : ∀ k, row (X - v) k = row X k - v := fun k => by unfold row; ring
  refine ⟨T.cells, T.mem, T.two, fun b hb => ?_⟩
  obtain ⟨l, u, h1, h2, h3, h4, h5⟩ := T.lead b hb
  refine ⟨l, u, h1, h2, ?_, fun f hf hlt => ?_, fun f hf => ?_⟩
  · rw [sig_shift, ← h3]; rfl
  · rw [hr, ← h4 f hf hlt]; rfl
  · rw [hr]
    show (x f).2 - v = _ ∨ (x f).2 - v = _ ∨ (_ ∧ _ < (x f).2 - v ∧ (x f).2 - v < _)
    rcases h5 f hf with h | h | ⟨a, h, h'⟩
    · exact .inl (by rw [h])
    · exact .inr (.inl (by rw [h]))
    · exact .inr (.inr ⟨a, by linarith, by linarith⟩)

/-- Such places are sound. -/
theorem Stand.sound (T : Stand e col κ X x) (hn : 5 ≤ n) (hodd : ¬ Odd n) (hB : ∀ q ∈ S, ∃ j, q.1 = x j ∧ (Fol e j → q.2 = κ j))
    (hA : ∀ j, ∃ a, (x j, a) ∈ S ∧ (Fol e j → a = κ j)) : Sound n (palette col) S := by
  have hc := T.cells
  have near : ∀ b l, Leads x b l → Near (x l).1 b ∧ ¬ Outside b (x l).1 := fun b l hl => by
    obtain ⟨l', u, h1, h2, h3, -⟩ := T.lead b hl.1
    obtain rfl := Settle.lead_one hn hc hl h1
    obtain ⟨a1, a2, -, a3⟩ := SevenRowGroups.sig_point (Ξ := X) hn hodd hl.1 (on_col u) h2.2 (foll_far h2.1 hl.1) (rk_pos (T.mem u)) (rk_le _ _)
    rw [← h3] at a1 a2 a3
    have h0 := ne_zero hn hodd hl.1
    have hs := SevenReturns.sign_sq h0
    unfold offs at a1 a3
    rw [ite_eq_right h0] at a1 a3
    constructor
    · unfold Near
      refine abs_lt_of_sq_lt_sq ?_ (by norm_num)
      have : ((x l).1 - b) ^ 2 = (Real.sign b * ((x l).1 - b)) ^ 2 := by linear_combination (-((x l).1 - b) ^ 2) * hs
      rw [this]
      nlinarith [mul_pos (sub_pos.2 a2) (sub_pos.2 a2)]
    · unfold Outside
      rw [ite_eq_right h0]; exact not_lt.2 a1.le
  have fol : ∀ {j}, Foll n (x j).1 → Fol e j := fun {j} hf hbj => by
    have hl : Leads x (colOf e j) j := (Settle.lead_iff hn hc).2 ⟨hbj, rfl⟩
    exact hf _ hbj (near _ j hl).1
  have mem : ∀ {j}, Fol e j → (x j, κ j) ∈ S := fun {j} hj => by
    obtain ⟨a, h1, h2⟩ := hA j
    rwa [h2 hj] at h1
  refine ⟨fun b hb q hq hw => ?_, X, .inl ⟨?_, fun q hq hf => ?_, fun b hb q hq hw => ?_⟩⟩
  · obtain ⟨l, hl, -⟩ := hB q hq
    rw [hl] at hw ⊢
    exact near b l ⟨hb, hw⟩
  · obtain ⟨f, g, hf, hg, h⟩ := T.two
    exact ⟨_, mem hf, _, mem hg, foll_of hn hc hf, foll_of hn hc hg, h⟩
  · obtain ⟨j, hj, hjc⟩ := hB q hq
    rw [hj] at hf
    have hjf := fol hf
    obtain rfl : q = (x j, κ j) := Prod.ext hj (hjc hjf)
    obtain ⟨b, hb, ho⟩ := SevenRowsNear.own_base (e := e) hn hodd j
    obtain ⟨l, u, h1, h2, h3, -, h5⟩ := T.lead b hb
    rcases h5 j ⟨hjf, ho⟩ with h | h | ⟨rfl, h, h'⟩
    · exact .inl (.inl h)
    · exact .inl (.inr h)
    · obtain ⟨a', h6, -⟩ := hA l
      refine .inr ⟨b, hb, ?_, ⟨h, h'⟩, _, h6, h1.2, ?_⟩
      · show Own b (x j).1
        rw [at_col hn hc hjf]; exact ho
      · show x l = sig n (palette col).card b X (x j).1 (rk (palette col) (κ j))
        rw [at_col hn hc hjf]; exact h3
  · obtain ⟨l', hl, -⟩ := hB q hq
    rw [hl] at hw ⊢
    obtain ⟨l, u, h1, h2, h3, h4, -⟩ := T.lead b hb
    obtain rfl := Settle.lead_one hn hc h1 ⟨hb, hw⟩
    refine .inr ⟨_, mem h2.1, foll_of hn hc h2.1, ?_, ⟨1, zero_le_one, le_rfl, ?_, ?_⟩, fun q' hq' hf ho hlt => ?_⟩
    · show Own b (x u).1
      rw [at_col hn hc h2.1]; exact h2.2
    · rw [one_mul, h3, ← at_col hn hc h2.1]; rfl
    · rw [one_mul, h3, ← at_col hn hc h2.1]; rfl
    · obtain ⟨j, hj, hjc⟩ := hB q' hq'
      rw [hj] at hf ho hlt
      have hjf := fol hf
      have hlt : |(x j).1 - b| < |(x u).1 - b| := hlt
      rw [at_col hn hc hjf] at ho hlt
      rw [at_col hn hc h2.1] at hlt
      show q'.1.2 = row X (rk (palette col) q'.2)
      rw [hj, hjc hjf]; exact h4 j ⟨hjf, ho⟩ hlt

/-- **The gate of `i` is open** if the places are those of a service for some own colour of `i`. -/
theorem Stand.gate (T : Stand e col κ X x) (hn : 5 ≤ n) (hodd : ¬ Odd n) (hκ : ∀ j, j ≠ i → κ j = col j)
    (hQ : Sight (lower (x i).2 x) col i Q) : Gate n (palette col) Q (x i).1 := by
  have hc := T.cells
  have ei : (((x i).1, 0) : ℝ × ℝ) = lower (x i).2 x i := Prod.ext rfl (sub_self _).symm
  have hin : ∀ j, Fol e j → Inner n (x j).1 := fun j hj => (fol_iff hn hc).1 hj
  refine ⟨κ i, T.mem i, fun _ => col i, fun _ => mem_palette col i, (T.shift (x i).2).sound hn hodd (fun q hq => ?_) fun j => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hq
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact ⟨i, ei, fun hf => ite_eq_left (hin i hf)⟩
    · obtain ⟨j, hj, rfl⟩ := (hQ p).1 hp
      exact ⟨j, rfl, fun hf => by rw [hκ j hj]; exact ite_eq_left (hin j hf)⟩
  · by_cases hj : j = i
    · subst hj
      exact ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_insert_self _ _, Prod.ext ei rfl⟩, fun hf => ite_eq_left (hin j hf)⟩
    · exact ⟨_, Finset.mem_image.2 ⟨_, Finset.mem_insert_of_mem (hQ.mem hj), Prod.ext rfl rfl⟩, fun hf => by
        rw [hκ j hj]; exact ite_eq_left (hin j hf)⟩

end gate

/-! ## Six robots -/

/-- The colours: from the left base to the right one `1, 0, 0, 1, 0, 1`. -/
def hue : Fin 6 → Fin 2 := ![1, 0, 0, 1, 0, 1]

theorem five6 : 5 ≤ 6 := by norm_num
theorem odd6 : ¬ Odd 6 := by decide
theorem half6 : half 6 = 5 / 2 := by unfold half; norm_num
theorem two_hues : ∃ i j : Fin 6, hue i ≠ hue j := by decide
theorem twice : ∀ i : Fin 6, ∃ j, j ≠ i ∧ hue j = hue i := by decide
theorem pal : palette hue = Finset.univ := by unfold palette; decide
theorem card6 : (palette hue).card = 2 := by rw [pal]; rfl
theorem rk0 : rk (palette hue) 0 = 1 := by rw [pal]; unfold rk; decide
theorem rk1 : rk (palette hue) 1 = 2 := by rw [pal]; unfold rk; decide
theorem mem6 (a : Fin 2) : a ∈ palette hue := by rw [pal]; exact Finset.mem_univ a
theorem base6 (b : ℝ) : Base 6 b ↔ b = 5 / 2 ∨ b = -(5 / 2) := by rw [base_even odd6, half6]
theorem baseL : Base 6 (-(5 / 2)) := (base6 _).2 (.inr rfl)
theorem baseR : Base 6 (5 / 2) := (base6 _).2 (.inl rfl)
theorem col6 (j : Fin 6) : colOf (Equiv.refl _) j = ((j : ℕ) : ℝ) - 5 / 2 := by show ((j : ℕ) : ℝ) - half 6 = _; rw [half6]
theorem c_1 : colOf (Equiv.refl (Fin 6)) 1 = -(3 / 2) := by rw [col6]; show ((1 : ℕ) : ℝ) - 5 / 2 = _; norm_num
theorem c_2 : colOf (Equiv.refl (Fin 6)) 2 = -(1 / 2) := by rw [col6]; show ((2 : ℕ) : ℝ) - 5 / 2 = _; norm_num
theorem c_3 : colOf (Equiv.refl (Fin 6)) 3 = 1 / 2 := by rw [col6]; show ((3 : ℕ) : ℝ) - 5 / 2 = _; norm_num
theorem c_4 : colOf (Equiv.refl (Fin 6)) 4 = 3 / 2 := by rw [col6]; show ((4 : ℕ) : ℝ) - 5 / 2 = _; norm_num
theorem in_l {f : Fin 6} : In (Equiv.refl _) (-(5 / 2)) f ↔ f = 1 ∨ f = 2 := by
  rw [← half6, in_left five6 odd6]; revert f; decide
theorem in_r {f : Fin 6} : In (Equiv.refl _) (5 / 2) f ↔ f = 3 ∨ f = 4 := by
  rw [← half6, in_right five6 odd6]; revert f; decide

/-- `sin (π/12) / 3`. -/
def s₁ : ℝ := Real.sin (Real.pi / 12) / 3
/-- `cos (π/12) / 3`. -/
def c₁ : ℝ := Real.cos (Real.pi / 12) / 3
/-- **The second height**, about `0.2024`. -/
def η : ℝ := √3 / 6 - s₁

theorem nums : (0 < s₁ ∧ s₁ < 1 / 10) ∧ (1 / 6 < c₁ ∧ c₁ < 33 / 100) ∧ (1 / 10 < η ∧ η < 3 / 10) := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h0 : 0 ≤ √3 := Real.sqrt_nonneg _
  have q1 : 17 / 10 < √3 := by nlinarith
  have q2 : √3 < 9 / 5 := by nlinarith
  have p := Real.pi_pos
  have hs : 0 < Real.sin (Real.pi / 12) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have hc : 0 < Real.cos (Real.pi / 12) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have e1 := Real.cos_sq (Real.pi / 12)
  rw [show 2 * (Real.pi / 12) = Real.pi / 6 by ring, Real.cos_pi_div_six] at e1
  have e2 := Real.sin_sq_add_cos_sq (Real.pi / 12)
  have a1 : Real.sin (Real.pi / 12) < 3 / 10 := by nlinarith
  have a2 : 1 / 2 < Real.cos (Real.pi / 12) := by nlinarith
  have a3 : Real.cos (Real.pi / 12) < 99 / 100 := by nlinarith
  unfold η s₁ c₁
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem sig_1 (X : ℝ) : sig 6 2 (-(5 / 2)) X (-(3 / 2)) 1 = (-(5 / 2) + c₁, X - s₁) := by
  have h : ang 6 2 (-(5 / 2)) (-(3 / 2)) 1 = Real.pi / 12 := by
    unfold ang; rw [show (-(3 / 2) - -(5 / 2) : ℝ) = 1 by norm_num, abs_one]; push_cast; ring
  unfold sig; rw [h, show (-(3 / 2) - -(5 / 2) : ℝ) = 1 by norm_num, Real.sign_one, one_mul]; rfl

theorem sig_4 (X : ℝ) : sig 6 2 (5 / 2) X (3 / 2) 1 = (5 / 2 - c₁, X - s₁) := by
  have h : ang 6 2 (5 / 2) (3 / 2) 1 = Real.pi / 12 := by
    unfold ang; rw [show (3 / 2 - 5 / 2 : ℝ) = -1 by norm_num, abs_neg, abs_one]; push_cast; ring
  unfold sig; rw [h, show (3 / 2 - 5 / 2 : ℝ) = -1 by norm_num, Real.sign_neg, Real.sign_one]
  refine Prod.ext ?_ rfl
  show 5 / 2 + -1 * (Real.cos (Real.pi / 12) / 3) = 5 / 2 - Real.cos (Real.pi / 12) / 3
  ring

theorem sig_2 : sig 6 2 (-(5 / 2)) η (-(1 / 2)) 2 = (-(5 / 2) + 1 / 6, -s₁) := by
  have h : ang 6 2 (-(5 / 2)) (-(1 / 2)) 2 = Real.pi / 3 := by
    unfold ang; rw [show (-(1 / 2) - -(5 / 2) : ℝ) = 2 by norm_num, abs_of_pos (by norm_num)]; push_cast; ring
  unfold sig; rw [h, show (-(1 / 2) - -(5 / 2) : ℝ) = 2 by norm_num, Real.sign_of_pos (by norm_num), Real.cos_pi_div_three, Real.sin_pi_div_three]
  unfold η
  refine Prod.ext ?_ ?_ <;> simp only <;> ring

theorem sig_3 : sig 6 2 (5 / 2) η (1 / 2) 2 = (5 / 2 - 1 / 6, -s₁) := by
  have h : ang 6 2 (5 / 2) (1 / 2) 2 = Real.pi / 3 := by
    unfold ang; rw [show (1 / 2 - 5 / 2 : ℝ) = -2 by norm_num, abs_of_neg (by norm_num)]; push_cast; ring
  unfold sig; rw [h, show (1 / 2 - 5 / 2 : ℝ) = -2 by norm_num, Real.sign_of_neg (by norm_num), Real.cos_pi_div_three, Real.sin_pi_div_three]
  unfold η
  refine Prod.ext ?_ ?_ <;> simp only <;> ring

/-- Places (or targets): the leaders at `L` and `R`, the followers at the heights `p`, `q`, `g`, `a` from left to right. -/
def st (L R : ℝ × ℝ) (p q g a : ℝ) : Fin 6 → ℝ × ℝ := ![L, (-(3 / 2), p), (-(1 / 2), q), (1 / 2, g), (3 / 2, a), R]

variable {L R L' R' : ℝ × ℝ} {p q g a p' q' g' a' : ℝ}

/-- The leaders are at their bases. -/
def Ends (L R : ℝ × ℝ) : Prop := (-3 ≤ L.1 ∧ L.1 < -(5 / 2) + 1 / 3) ∧ 5 / 2 - 1 / 3 < R.1 ∧ R.1 ≤ 3

theorem upd (v : ℝ × ℝ) (z : ℝ) : Function.update (st L R p q g a) 0 v = st v R p q g a ∧ Function.update (st L R p q g a) 5 v = st L v p q g a ∧
    Function.update (st L R p q g a) 1 (-(3 / 2), z) = st L R z q g a ∧ Function.update (st L R p q g a) 2 (-(1 / 2), z) = st L R p z g a ∧
    Function.update (st L R p q g a) 4 (3 / 2, z) = st L R p q g z := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> funext j <;> fin_cases j <;> rfl

theorem cell_l {u : ℝ} (h : -3 ≤ u ∧ u < -(5 / 2) + 1 / 3) : FCol 6 ((0 : Fin 6) : ℕ) u := by
  have e : (((0 : Fin 6) : ℕ) : ℝ) - half 6 = -(5 / 2) := by rw [half6]; show ((0 : ℕ) : ℝ) - 5 / 2 = _; norm_num
  unfold FCol; rw [e]
  exact .inl ⟨baseL, (wide_neg_half (by norm_num)).2 ⟨by linarith [h.2], by linarith [h.1]⟩⟩

theorem cell_r {u : ℝ} (h : 5 / 2 - 1 / 3 < u ∧ u ≤ 3) : FCol 6 ((5 : Fin 6) : ℕ) u := by
  have e : (((5 : Fin 6) : ℕ) : ℝ) - half 6 = 5 / 2 := by rw [half6]; show ((5 : ℕ) : ℝ) - 5 / 2 = _; norm_num
  unfold FCol; rw [e]
  exact .inl ⟨baseR, (wide_half (by norm_num)).2 ⟨by linarith [h.1], by linarith [h.2]⟩⟩

theorem fol6 {j : Fin 6} : Fol (Equiv.refl _) j ↔ j ≠ 0 ∧ j ≠ 5 := by
  constructor
  · intro h
    refine ⟨fun h0 => h ?_, fun h0 => h ?_⟩ <;> rw [h0, col6]
    · show Base 6 (((0 : ℕ) : ℝ) - 5 / 2)
      convert baseL using 1; norm_num
    · show Base 6 (((5 : ℕ) : ℝ) - 5 / 2)
      convert baseR using 1; norm_num
  · intro h
    obtain h | h | h | h : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by revert h; revert j; decide
    · exact (in_l.2 (.inl h)).1
    · exact (in_l.2 (.inr h)).1
    · exact (in_r.2 (.inl h)).1
    · exact (in_r.2 (.inr h)).1

theorem cell_f {j : Fin 6} (h : j ≠ 0 ∧ j ≠ 5) : FCol 6 j (colOf (Equiv.refl _) j) := .inr ⟨fol6.2 h, rfl⟩

theorem cells6 (h : Ends L R) : Cells (st L R p q g a) (Equiv.refl _) := fun j => by
  fin_cases j
  · exact cell_l h.1
  · have := cell_f (j := 1) (by decide); rw [c_1] at this; exact this
  · have := cell_f (j := 2) (by decide); rw [c_2] at this; exact this
  · have := cell_f (j := 3) (by decide); rw [c_3] at this; exact this
  · have := cell_f (j := 4) (by decide); rw [c_4] at this; exact this
  · exact cell_r h.2

theorem leads0 (h : Ends L R) : Leads (st L R p q g a) (-(5 / 2)) 0 := by
  refine (Settle.lead_iff five6 (cells6 h)).2 ⟨baseL, ?_⟩
  rw [half6]; show _ = ((0 : ℕ) : ℝ) - 5 / 2; norm_num

theorem leads5 (h : Ends L R) : Leads (st L R p q g a) (5 / 2) 5 := by
  refine (Settle.lead_iff five6 (cells6 h)).2 ⟨baseR, ?_⟩
  rw [half6]; show _ = ((5 : ℕ) : ℝ) - 5 / 2; norm_num

/-- The leader of the left half at the start: on the signal point of follower `1` under `0`. -/
def A : ℝ × ℝ := (-(5 / 2) + c₁, -s₁)
/-- The other leader at the start: on no signal point. -/
def B₀ : ℝ × ℝ := (5 / 2 - 33 / 100, -s₁)
/-- The other leader on the signal point of follower `4` under `0`. -/
def B : ℝ × ℝ := (5 / 2 - c₁, -s₁)
/-- The left leader on the signal point under `η` that calls follower `2` to rank `2`. -/
def A' : ℝ × ℝ := (-(5 / 2) + 1 / 6, -s₁)
/-- The right leader on the signal point of follower `3` under `η`. -/
def B' : ℝ × ℝ := (5 / 2 - 1 / 6, -s₁)
/-- The targets of the two breaks. -/
def oA : ℝ × ℝ := (-3, -s₁)
@[inherit_doc oA] def oB : ℝ × ℝ := (3, -s₁)

/-- **The start**, all robots idle. -/
abbrev first : Fin 6 → ℝ × ℝ := st A B₀ 0 (-(3 / 2)) 0 0
/-- The places at the first call. -/
abbrev early : Fin 6 → ℝ × ℝ := st A B 0 (-(3 / 2)) 0 0
/-- The places at the call under the second height. -/
abbrev late : Fin 6 → ℝ × ℝ := st A' B' (η - 3 / 2) (-(3 / 2)) 0 (η - 3 / 2)

theorem ends0 : Ends A B₀ := by obtain ⟨-, ⟨h1, h2⟩, -⟩ := nums; unfold Ends A B₀; simp only; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
theorem ends1 : Ends A B := by obtain ⟨-, ⟨h1, h2⟩, -⟩ := nums; unfold Ends A B; simp only; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
theorem ends2 : Ends A' B := by obtain ⟨-, ⟨h1, h2⟩, -⟩ := nums; unfold Ends A' B; simp only; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
theorem ends3 : Ends A' B' := by unfold Ends A' B'; simp only; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num
theorem ends4 : Ends oA B₀ := by unfold Ends oA B₀; simp only; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num
theorem ends5 : Ends oA oB := by unfold Ends oA oB; simp only; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> norm_num

theorem r1 (X : ℝ) : row X 1 = X - 3 / 2 := by unfold row; norm_num
theorem r2 (X : ℝ) : row X 2 = X - 5 / 2 := by unfold row; norm_num
theorem rO1 (X : ℝ) {j : Fin 6} (h : hue j = 0) : rowOf hue X j = X - 3 / 2 := by show row X (rk (palette hue) (hue j)) = _; rw [h, rk0, r1]
theorem rO2 (X : ℝ) {j : Fin 6} (h : hue j = 1) : rowOf hue X j = X - 5 / 2 := by show row X (rk (palette hue) (hue j)) = _; rw [h, rk1, r2]

/-- **The first call**: the left leader calls follower `1` to its row under `0`. -/
theorem call_1 : SevenPoor.Called (Equiv.refl _) hue early (-(5 / 2)) 1 0 1 := by
  refine ⟨baseL, in_l.2 (.inl rfl), le_rfl, by rw [card6]; norm_num, ⟨0, leads0 ends1, ?_⟩, fun f hf h => ?_⟩
  · rw [card6, c_1, sig_1, zero_sub]; rfl
  · obtain rfl := (in_l.1 h).resolve_left hf
    exact .inr (by rw [rO1 0 (by decide), zero_sub]; rfl)

/-- The right leader calls follower `4` to its row under `0`. -/
theorem call_4 : SevenPoor.Called (Equiv.refl _) hue early (5 / 2) 4 0 1 := by
  refine ⟨baseR, in_r.2 (.inr rfl), le_rfl, by rw [card6]; norm_num, ⟨5, leads5 ends1, ?_⟩, fun f hf h => ?_⟩
  · rw [card6, c_4, sig_4, zero_sub]; rfl
  · obtain rfl := (in_r.1 h).resolve_right hf
    exact .inl rfl

/-- **The call under the second height**: the left leader calls follower `2` to rank `2` under `η`. -/
theorem call_2 : SevenPoor.Called (Equiv.refl _) hue late (-(5 / 2)) 2 η 2 := by
  refine ⟨baseL, in_l.2 (.inr rfl), by norm_num, by rw [card6], ⟨0, leads0 ends3, ?_⟩, fun f hf h => ?_⟩
  · rw [card6, c_2, sig_2]; rfl
  · obtain rfl := (in_l.1 h).resolve_right hf
    exact .inr (by rw [rO1 η (by decide)]; rfl)

/-- The places at the first call are those of a service under `0`. -/
theorem stand_early : Stand (Equiv.refl _) hue hue 0 early := by
  refine ⟨cells6 ends1, fun j => mem6 _, ⟨1, 3, fol6.2 (by decide), fol6.2 (by decide), by decide⟩, fun b hb => ?_⟩
  rcases (base6 b).1 hb with rfl | rfl
  · refine ⟨5, 4, leads5 ends1, in_r.2 (.inr rfl), ?_, fun f hf hlt => ?_, fun f hf => ?_⟩
    · rw [show hue 4 = 0 by decide, rk0, card6, c_4, sig_4, zero_sub]; rfl
    · rcases in_r.1 hf with rfl | rfl
      · rw [c_3, c_4] at hlt; norm_num [abs_of_neg] at hlt
      · exact absurd hlt (lt_irrefl _)
    · rcases in_r.1 hf with rfl | rfl <;> exact .inl rfl
  · refine ⟨0, 1, leads0 ends1, in_l.2 (.inl rfl), ?_, fun f hf hlt => ?_, fun f hf => ?_⟩
    · rw [show hue 1 = 0 by decide, rk0, card6, c_1, sig_1, zero_sub]; rfl
    · rcases in_l.1 hf with rfl | rfl
      · exact absurd hlt (lt_irrefl _)
      · rw [c_1, c_2] at hlt; norm_num [abs_of_pos] at hlt
    · rcases in_l.1 hf with rfl | rfl
      · exact .inl rfl
      · exact .inr (.inl (by rw [show hue 2 = 0 by decide, rk0, r1, zero_sub]; rfl))

/-- **The later places are those of a service under `η`**, if follower `2` takes `1` for its colour. -/
theorem stand_late : Stand (Equiv.refl _) hue (Function.update hue 2 1) η late := by
  obtain ⟨-, -, h1, h2⟩ := nums
  refine ⟨cells6 ends3, fun j => mem6 _, ⟨1, 3, fol6.2 (by decide), fol6.2 (by decide), by decide⟩, fun b hb => ?_⟩
  rcases (base6 b).1 hb with rfl | rfl
  · refine ⟨5, 3, leads5 ends3, in_r.2 (.inl rfl), ?_, fun f hf hlt => ?_, fun f hf => ?_⟩
    · rw [show Function.update hue 2 1 3 = 1 by decide, rk1, card6, c_3, sig_3]; rfl
    · rcases in_r.1 hf with rfl | rfl
      · exact absurd hlt (lt_irrefl _)
      · rw [show Function.update hue 2 1 4 = 0 by decide, rk0, r1]; rfl
    · rcases in_r.1 hf with rfl | rfl
      · refine .inr (.inr ⟨rfl, ?_, ?_⟩)
        · rw [show Function.update hue 2 1 3 = 1 by decide, rk1, r2]; show η - 5 / 2 < 0; linarith
        · show 0 < η; linarith
      · exact .inr (.inl (by rw [show Function.update hue 2 1 4 = 0 by decide, rk0, r1]; rfl))
  · refine ⟨0, 2, leads0 ends3, in_l.2 (.inr rfl), ?_, fun f hf hlt => ?_, fun f hf => ?_⟩
    · rw [show Function.update hue 2 1 2 = 1 by decide, rk1, card6, c_2, sig_2]; rfl
    · rcases in_l.1 hf with rfl | rfl
      · rw [show Function.update hue 2 1 1 = 0 by decide, rk0, r1]; rfl
      · exact absurd hlt (lt_irrefl _)
    · rcases in_l.1 hf with rfl | rfl
      · exact .inr (.inl (by rw [show Function.update hue 2 1 1 = 0 by decide, rk0, r1]; rfl))
      · refine .inr (.inr ⟨rfl, ?_, ?_⟩)
        · rw [show Function.update hue 2 1 2 = 1 by decide, rk1, r2]; show η - 5 / 2 < -(3 / 2); linarith
        · show -(3 / 2) < η; linarith

section looks

variable {Q : GridView 2} {s : ℝ × ℝ}

theorem look_1 (hQ : Sight (lower (early 1).2 early) hue 1 Q) (hs : GridStep 1 6 (palette hue) Q (early 1).1 s) :
    (s.1, s.2 + (early 1).2) = (-(3 / 2), -(3 / 2)) := by
  rw [called_step five6 odd6 (cells6 ends1) call_1 (by rw [r1]; show (0 : ℝ) - 3 / 2 ≤ 0; norm_num) (le_refl (0 : ℝ)) hQ
    (stand_early.gate five6 odd6 (fun _ _ => rfl) hQ) hs, r1]
  refine Prod.ext rfl ?_
  show 0 - 3 / 2 - (0 : ℝ) + 0 = _; norm_num

theorem look_4 (hQ : Sight (lower (early 4).2 early) hue 4 Q) (hs : GridStep 1 6 (palette hue) Q (early 4).1 s) :
    (s.1, s.2 + (early 4).2) = (3 / 2, -(3 / 2)) := by
  rw [called_step five6 odd6 (cells6 ends1) call_4 (by rw [r1]; show (0 : ℝ) - 3 / 2 ≤ 0; norm_num) (le_refl (0 : ℝ)) hQ
    (stand_early.gate five6 odd6 (fun _ _ => rfl) hQ) hs, r1]
  refine Prod.ext rfl ?_
  show 0 - 3 / 2 - (0 : ℝ) + 0 = _; norm_num

theorem look_2 (hQ : Sight (lower (late 2).2 late) hue 2 Q) (hs : GridStep 1 6 (palette hue) Q (late 2).1 s) :
    (s.1, s.2 + (late 2).2) = (-(1 / 2), η - 5 / 2) := by
  obtain ⟨-, -, h1, h2⟩ := nums
  rw [called_step five6 odd6 (cells6 ends3) call_2 (by rw [r2]; show η - 5 / 2 ≤ -(3 / 2); linarith) (by show -(3 / 2) ≤ η; linarith) hQ
    (stand_late.gate five6 odd6 (fun j hj => Function.update_of_ne hj _ _) hQ) hs, r2]
  exact Prod.ext rfl (sub_add_cancel _ _)

end looks

/-- **The start is not sound**, for the true colours of the followers. -/
theorem blind {j : Fin 6} (hj : j = 0 ∨ j = 5) {v : ℝ} {S : GridView 2} (hV : Shows hue first j v S) : ¬ Sound 6 (palette hue) S := by
  obtain ⟨⟨s0, s1⟩, ⟨-, c2⟩, -⟩ := nums
  have hc : Cells first (Equiv.refl _) := cells6 ends0
  have hP : ∀ q ∈ S, q.2 ∈ palette hue := fun q _ => mem6 _
  have H : SevenPoor.Called (Equiv.refl _) hue first (-(5 / 2)) 1 0 1 := by
    refine ⟨baseL, in_l.2 (.inl rfl), le_rfl, by rw [card6]; norm_num, ⟨0, leads0 ends0, ?_⟩, fun f hf h => ?_⟩
    · rw [card6, c_1, sig_1, zero_sub]; rfl
    · obtain rfl := (in_l.1 h).resolve_left hf
      exact .inr (by rw [rO1 0 (by decide), zero_sub]; rfl)
  have nj : ∀ f : Fin 6, f ≠ 0 ∧ f ≠ 5 → f ≠ j := fun f hf h => by rcases hj with rfl | rfl; exacts [hf.1 h, hf.2 h]
  rintro ⟨-, Y, hX⟩
  have eY := one_height (by norm_num) odd6 hc H hV hP hX
  rcases hX with hX | hX
  · obtain ⟨c, hcS, -⟩ := hV.all 5
    rcases hX.2.2 (5 / 2) baseR _ hcS (leads5 (p := 0) (q := -(3 / 2)) (g := 0) (a := 0) ends0).2 with h | ⟨q, hq, hf, ho, ⟨t, t0, t1, h1, h2⟩, hnear⟩
    · have := congrArg Prod.fst h
      have this : (5 / 2 - 33 / 100 : ℝ) = 5 / 2 := this
      norm_num at this
    · obtain ⟨k, hk, hkc⟩ := hV.back q hq
      have hin : Inner 6 (first k).1 := by
        refine (Settle.inner_or five6 hc k).resolve_right ?_
        rintro ⟨b, hb⟩
        rcases (base6 b).1 hb.1 with rfl | rfl
        · obtain rfl := Settle.lead_one five6 hc hb (leads5 ends0)
          rw [hk] at hf
          refine hf _ baseR ?_
          show |(5 / 2 - 33 / 100 : ℝ) - 5 / 2| < 1 / 3
          rw [abs_of_neg (by norm_num)]; norm_num
        · obtain rfl := Settle.lead_one five6 hc hb (leads0 ends0)
          rw [hk] at ho
          have ho : 0 ≤ (-(5 / 2) + c₁) * (5 / 2) := ho
          linarith
      have hkf := (fol_iff five6 hc).2 hin
      rw [hk] at ho
      have ho : Own (5 / 2) (first k).1 := ho
      rw [at_col five6 hc hkf] at ho
      have hq2 := hkc hin (nj k (fol6.1 hkf))
      rcases in_r.1 ⟨hkf, ho⟩ with rfl | rfl
      · have h4 := hnear _ (shown five6 hc hV ((fol6 (j := 4)).2 (by decide)) (nj 4 (by decide))) (foll_of five6 hc (fol6.2 (by decide)))
          (by show (0 : ℝ) ≤ 3 / 2 * (5 / 2); norm_num) (by
            rw [hk]; show |(3 / 2 - 5 / 2 : ℝ)| < |(1 / 2 - 5 / 2 : ℝ)|
            rw [abs_of_neg (by norm_num), abs_of_neg (by norm_num)]; norm_num)
        have h4 : (0 : ℝ) - v = row Y (rk (palette hue) (hue 4)) := h4
        rw [show hue 4 = 0 by decide, rk0, r1] at h4
        linarith
      · have es : sigOf 6 (palette hue) (5 / 2) Y q = (5 / 2 - c₁, Y - s₁) := by
          unfold sigOf; rw [hk, hq2, show hue 4 = 0 by decide, rk0, card6]; exact sig_4 Y
        rw [es] at h1 h2
        have h1 : (5 / 2 - 33 / 100 : ℝ) - 5 / 2 = t * (5 / 2 - c₁ - 5 / 2) := h1
        have h2 : -s₁ - v - Y = t * (Y - s₁ - Y) := h2
        have : t = 1 := by
          have : (t - 1) * s₁ = 0 := by linarith
          rcases mul_eq_zero.1 this with h | h <;> linarith
        rw [this] at h1; linarith
  · have h := (hX.1 _ (shown five6 hc hV ((fol6 (j := 1)).2 (by decide)) (nj 1 (by decide))) (foll_of five6 hc (fol6.2 (by decide)))).1
    have h : |(0 : ℝ) - v - row Y (rk (palette hue) (hue 1))| ≤ 1 / 4 := h
    rw [show hue 1 = 0 by decide, rk0, r1, eY, abs_le] at h
    linarith [h.2]

/-- **At the start a leader breaks out**, sideways. -/
theorem look_out {b : ℝ} {l : Fin 6} (hj : l = 0 ∨ l = 5) (hl : Leads first b l) (h0 : offs b (first l).1 < 0) (hz : (first l).2 = -s₁)
    {Q : GridView 2} {s : ℝ × ℝ} (hQ : Sight (lower (first l).2 first) hue l Q) (hs : GridStep 1 6 (palette hue) Q (first l).1 s) :
    s = (b + Real.sign b / 2, 0) := by
  obtain ⟨⟨s0, s1⟩, -⟩ := nums
  have hc : Cells first (Equiv.refl _) := cells6 ends0
  have hv := view_pts hQ
  have hb0 := ne_zero five6 odd6 hl.1
  have I : ∀ f : Fin 6, f ≠ 0 ∧ f ≠ 5 → Inner 6 (first f).1 := fun f h => (fol_iff five6 hc).1 (fol6.2 h)
  rcases hs with ⟨⟨H, h⟩, -⟩ | ⟨-, ⟨-, h, hW, -⟩ | ⟨-, ⟨h', -⟩ | ⟨-, b₁, hb₁, hw₁, hs⟩⟩⟩
  · have h := (homeAt_iff hv).1 h
    have a1 : (0 : ℝ) = _ := h.1 1 (I 1 (by decide))
    have a2 : (-(3 / 2) : ℝ) = _ := h.1 2 (I 2 (by decide))
    linarith
  · have := (((waitAt_iff hv).1 hW).1 _ l hl).1
    linarith
  · exact absurd hl.2 (h' _ hl.1)
  have e1 := wide_unique five6 hb₁ hl.1 hw₁ hl.2
  subst e1
  rcases hs with ⟨⟨k, -, hS⟩, -⟩ | ⟨-, w, ⟨-, hw⟩, hB⟩
  · exact absurd hS (blind hj (shows_lead hQ k))
  have h2l : (2 : Fin 6) ≠ l := by rcases hj with rfl | rfl <;> decide
  have hwf : w ≤ (first 2).2 - (first l).2 := hw _ (inner_tidy (hQ.mem (j := 2) h2l) (I 2 (by decide))) (I 2 (by decide)).foll
  rw [hz] at hwf
  have hwf : w ≤ -(3 / 2) - -s₁ := hwf
  have hκ : (0 : ℝ) ≤ (palette hue).card := Nat.cast_nonneg _
  unfold BreakAt at hB
  rcases hB with ⟨h25, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ⟨-, rfl⟩ | ⟨h, -⟩⟩⟩
  · linarith
  · linarith
  · unfold outward
    rw [ite_eq_right hb0]
  · exact absurd ⟨by linarith, by linarith⟩ h

/-! ## The start stays open -/

/-- **The run is open**: the start itself, or the left leader is inside while its target is at the break. -/
def Now (q : (Fin 6 → ℝ × ℝ) × (Fin 6 → ℝ × ℝ)) : Prop :=
  q = (first, first) ∨ ∃ (L R R' : ℝ × ℝ) (p q₀ g a p' q' g' a' : ℝ), q = (st L R p q₀ g a, st oA R' p' q' g' a') ∧ Ends L R ∧ -(5 / 2) < L.1

theorem offs_l {u : ℝ} : offs (-(5 / 2)) u = -(u + 5 / 2) := by
  unfold offs; rw [ite_eq_right (by norm_num), Real.sign_of_neg (by norm_num)]; ring

/-- Such a state is not over. -/
theorem now_open {δ : ℝ} {x₀ : Fin 6 → ℝ × ℝ} {h₀ : Cells x₀ (Equiv.refl _)} {r : Run five6 twice δ x₀ h₀} {t : ℕ}
    (h : Now (placesAt r 1 0 t, aimsAt r 1 0 t)) : ¬ Over r 1 0 t := by
  have hin : ∃ (L R : ℝ × ℝ) (p q g a : ℝ), placesAt r 1 0 t = st L R p q g a ∧ Ends L R ∧ -(5 / 2) < L.1 := by
    rcases h with h | ⟨L, R, _, p, q, g, a, _, _, _, _, h, hE, hL⟩
    · refine ⟨_, _, _, _, _, _, congrArg Prod.fst h, ends0, ?_⟩
      obtain ⟨-, ⟨h1, -⟩, -⟩ := nums
      show -(5 / 2) < -(5 / 2) + c₁; linarith
    · exact ⟨L, R, p, q, g, a, congrArg Prod.fst h, hE, hL⟩
  obtain ⟨L, R, p, q, g, a, ex, hE, hL⟩ := hin
  have neg : offs (-(5 / 2)) (placesAt r 1 0 t 0).1 < 0 := by
    rw [ex, offs_l]; show -(L.1 + 5 / 2) < 0; linarith
  have hl : Leads (placesAt r 1 0 t) (-(5 / 2)) 0 := by rw [ex]; exact leads0 hE
  rintro (hC | hS | hH)
  · have hC := hC.2
    rcases h with h | ⟨L, R, R', p, q, g, a, p', q', g', a', h, -, -⟩
    · have ex : shape 6 1 0 (r.posAt t) = first := congrArg Prod.fst h
      refine blind (j := 0) (.inl rfl) (v := 0) ?_ (hC (fun _ => 0) fun _ => ⟨le_rfl, zero_le_one⟩)
      have e : ∀ j : Fin 6, (((shape 6 1 0 (r.posAt t) j).1 + 0 * ((shape 6 1 0 (aimAt r t) j).1 - (shape 6 1 0 (r.posAt t) j).1),
          (shape 6 1 0 (r.posAt t) j).2 + 0 * ((shape 6 1 0 (aimAt r t) j).2 - (shape 6 1 0 (r.posAt t) j).2)) : ℝ × ℝ) =
          ((first j).1, (first j).2 - 0) := fun j => by rw [ex]; exact Prod.ext (by simp) (by simp)
      refine ⟨fun q hq => ?_, fun j => ?_⟩
      · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
        exact ⟨j, e j, fun _ _ => rfl⟩
      · exact ⟨hue j, Finset.mem_image.2 ⟨j, Finset.mem_univ j, Prod.ext (e j) rfl⟩, fun _ _ => rfl⟩
    · have ey : shape 6 1 0 (aimAt r t) = st oA R' p' q' g' a' := congrArg Prod.snd h
      have h1 := (hC (fun _ => 1) fun _ => ⟨zero_le_one, le_rfl⟩).1 (-(5 / 2)) baseL _
        (Finset.mem_image_of_mem _ (Finset.mem_univ (0 : Fin 6)))
      have e : (shape 6 1 0 (r.posAt t) 0).1 + 1 * ((shape 6 1 0 (aimAt r t) 0).1 - (shape 6 1 0 (r.posAt t) 0).1) = -3 := by
        rw [ey]; show _ + 1 * ((-3 : ℝ) - _) = -3; ring
      have h1 : Wide ((shape 6 1 0 (r.posAt t) 0).1 + 1 * ((shape 6 1 0 (aimAt r t) 0).1 - (shape 6 1 0 (r.posAt t) 0).1)) (-(5 / 2)) →
        Near ((shape 6 1 0 (r.posAt t) 0).1 + 1 * ((shape 6 1 0 (aimAt r t) 0).1 - (shape 6 1 0 (r.posAt t) 0).1)) (-(5 / 2)) ∧ _ := h1
      rw [e] at h1
      have h1 := (h1 ((wide_neg_half (h := 5 / 2) (by norm_num)).2 ⟨by norm_num, by norm_num⟩)).1
      unfold Near at h1
      norm_num [abs_of_neg] at h1
  · have h := (hS _ 0 hl).1.1
    have h : offs (-(5 / 2)) (placesAt r 1 0 t 0).1 = 2 / 5 := h
    linarith
  · obtain ⟨H, -, -, h⟩ := hH
    have h := (h _ 0 hl).1
    have h1 : 0 ≤ offs (-(5 / 2)) (placesAt r 1 0 t 0).1 := h.1.trans h.2
    linarith

theorem part_one (p z : ℝ × ℝ) : partWay p z 1 = z := by unfold partWay; ext <;> simp

/-- Up to the first call the followers rest at their places of the start. -/
def Rest (q : (Fin 6 → ℝ × ℝ) × (Fin 6 → ℝ × ℝ)) : Prop := ∀ f, Fol (Equiv.refl _) f → q.1 f = first f ∧ q.2 f = first f

theorem rest_st (L R L' R' : ℝ × ℝ) : Rest (st L R 0 (-(3 / 2)) 0 0, st L' R' 0 (-(3 / 2)) 0 0) := fun f hf => by
  obtain ⟨h0, h5⟩ := fol6.1 hf
  fin_cases f
  · exact absurd rfl h0
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact absurd rfl h5

/-- The part of a break move of `γ` columns. -/
theorem part_out {β u γ o y : ℝ} (h : β * (o - u) = γ - u) : partWay (u, y) (o, y) β = (γ, y) := by
  unfold partWay; refine Prod.ext ?_ ?_ <;> simp only
  · rw [h]; ring
  · ring

theorem frac {A B : ℝ} (hB : 0 < B) (h0 : 0 ≤ A) (h : A ≤ B) : 0 ≤ A / B ∧ A / B ≤ 1 ∧ A / B * B = A :=
  ⟨div_nonneg h0 hB.le, (div_le_one hB).2 h, div_mul_cancel₀ _ hB.ne'⟩

/-- **The ten steps**, for every least move: all *Looks* go to the ends of their moves. -/
theorem chain (δ : ℝ) : ∃ (r : Run five6 twice δ first (cells6 ends0)) (N t u : ℕ), Good r ∧ (t < u ∧ u < N) ∧ (∀ s ≤ N, Now (vis (r.state s))) ∧
    (∀ s ≤ t, Rest (vis (r.state s))) ∧ r.Looks t 1 ∧ vis (r.state t) = (early, st oA oB 0 (-(3 / 2)) 0 0) ∧
    vis (r.state (t + 1)) = (early, st oA oB (-(3 / 2)) (-(3 / 2)) 0 0) ∧
    r.Looks u 2 ∧ vis (r.state u) = (late, st oA oB (-(3 / 2)) (-(3 / 2)) 0 (-(3 / 2))) ∧
    vis (r.state (u + 1)) = (late, st oA oB (-(3 / 2)) (η - 5 / 2) 0 (-(3 / 2))) := by
  obtain ⟨⟨s0, s1⟩, ⟨c1, c2⟩, ⟨n1, n2⟩⟩ := nums
  have lA : -(5 / 2) < A.1 := by show -(5 / 2) < -(5 / 2) + c₁; linarith
  have lA' : -(5 / 2) < A'.1 := by show (-(5 / 2) : ℝ) < -(5 / 2) + 1 / 6; norm_num
  have mk : ∀ {L R R' : ℝ × ℝ} {p q g a p' q' g' a' : ℝ}, Ends L R → -(5 / 2) < L.1 → Now (st L R p q g a, st oA R' p' q' g' a') :=
    fun h h' => .inr ⟨_, _, _, _, _, _, _, _, _, _, _, rfl, h, h'⟩
  let O : (Fin 6 → ℝ × ℝ) × (Fin 6 → ℝ × ℝ) → Prop := fun q => Now q ∧ Rest q
  have mo : ∀ {L R R' : ℝ × ℝ}, Ends L R → -(5 / 2) < L.1 → O (st L R 0 (-(3 / 2)) 0 0, st oA R' 0 (-(3 / 2)) 0 0) :=
    fun h h' => ⟨mk h h', rest_st _ _ _ _⟩
  have st0 : O (first, first) := ⟨.inl rfl, rest_st _ _ _ _⟩
  have e51 : Ends A oB := ⟨ends0.1, ends5.2⟩
  obtain ⟨r₀, g₀, m₀⟩ := init five6 twice δ first (cells6 ends0)
  -- the leaders break
  obtain ⟨r₁, N₁, g₁, E₁, m₁, -⟩ := look_ext (O := O) (i := 0) (d := oA) odd6 two_hues g₀ m₀ rfl
    (fun Q s hQ hs => by
      rw [look_out (.inl rfl) (leads0 ends0) (by rw [offs_l]; show -(-(5 / 2) + c₁ + 5 / 2) < 0; linarith) rfl hQ hs, Real.sign_of_neg (by norm_num)]
      refine Prod.ext ?_ (zero_add _)
      show (-(5 / 2) + -1 / 2 : ℝ) = -3; norm_num)
    (cell_l ends5.1) zero_le_one le_rfl (part_one _ _).symm (.inl rfl) (upd _ 0).1 (cells6 ends4) st0 (mo ends0 lA)
  obtain ⟨r₂, N₂, g₂, E₂, m₂, -⟩ := look_ext (O := O) (i := 5) (d := oB) odd6 two_hues g₁ m₁ rfl
    (fun Q s hQ hs => by
      rw [look_out (.inr rfl) (leads5 ends0) (by
        unfold offs; rw [ite_eq_right (by norm_num), Real.sign_of_pos (by norm_num)]
        show 1 * ((5 / 2 - 33 / 100 : ℝ) - 5 / 2) < 0; norm_num) rfl hQ hs, Real.sign_of_pos (by norm_num)]
      refine Prod.ext ?_ (zero_add _)
      show (5 / 2 + 1 / 2 : ℝ) = 3; norm_num)
    (cell_r ends5.2) zero_le_one le_rfl (part_one _ _).symm (.inl rfl) (upd _ 0).2.1 (cells6 ends5) (mo ends0 lA) (mo ends0 lA)
  -- the right leader passes the signal point of follower 4
  obtain ⟨b0, b1, b2⟩ := frac (A := 33 / 100 - c₁) (B := 83 / 100) (by norm_num) (by linarith) (by linarith)
  obtain ⟨r₃, N₃, g₃, E₃, m₃⟩ := move_ext (O := O) (i := 5) (x' := early) odd6 g₂ m₂ b0 b1 (mo ends0 lA)
    (by
      show Function.update first 5 (partWay (5 / 2 - 33 / 100, -s₁) (3, -s₁) _) = _
      rw [part_out (γ := 5 / 2 - c₁) (by linarith)]; exact (upd _ 0).2.1) (cells6 ends1) (mo ends1 lA)
  -- the first calls
  obtain ⟨r₄, N₄, g₄, E₄, m₄, t, t1, t2, hlt, vt, vt', bt⟩ := look_ext (O := Now) (i := 1) odd6 two_hues g₃ m₃ rfl (fun Q s => look_1)
    (by have := cell_f (j := 1) (by decide); rw [c_1] at this; exact this) zero_le_one le_rfl
    (part_one _ _).symm (.inl rfl) (upd 0 _).2.2.1 (cells6 ends5) (mk ends1 lA) (mk ends1 lA)
  obtain ⟨r₅, N₅, g₅, E₅, m₅, -⟩ := look_ext (O := Now) (i := 4) odd6 two_hues g₄ m₄ rfl (fun Q s => look_4)
    (by have := cell_f (j := 4) (by decide); rw [c_4] at this; exact this) zero_le_one le_rfl
    (part_one _ _).symm (.inl rfl) (upd 0 _).2.2.2.2 (cells6 ends5) (mk ends1 lA) (mk ends1 lA)
  -- both are seen on their rows under the second height
  have hp : ∀ c : ℝ, partWay (c, 0) (c, -(3 / 2)) (1 - 2 * η / 3) = (c, η - 3 / 2) := fun c => by
    unfold partWay; refine Prod.ext ?_ ?_ <;> simp only <;> ring
  obtain ⟨r₆, N₆, g₆, E₆, m₆⟩ := move_ext (O := Now) (i := 1) (β := 1 - 2 * η / 3) (x' := st A B (η - 3 / 2) (-(3 / 2)) 0 0) odd6 g₅ m₅
    (by linarith) (by linarith) (mk ends1 lA)
    (by
      show Function.update early 1 (partWay (-(3 / 2), 0) (-(3 / 2), -(3 / 2)) _) = _
      rw [hp]; exact (upd 0 _).2.2.1) (cells6 ends1) (mk ends1 lA)
  obtain ⟨r₇, N₇, g₇, E₇, m₇⟩ := move_ext (O := Now) (i := 4) (β := 1 - 2 * η / 3) (x' := st A B (η - 3 / 2) (-(3 / 2)) 0 (η - 3 / 2)) odd6 g₆ m₆
    (by linarith) (by linarith) (mk ends1 lA)
    (by
      show Function.update (st A B (η - 3 / 2) (-(3 / 2)) 0 0) 4 (partWay (3 / 2, 0) (3 / 2, -(3 / 2)) _) = _
      rw [hp]; exact (upd 0 _).2.2.2.2) (cells6 ends1) (mk ends1 lA)
  -- the leaders pass the signal points under the second height
  obtain ⟨d0, d1, d2⟩ := frac (A := c₁ - 1 / 6) (B := c₁ + 1 / 2) (by linarith) (by linarith) (by linarith)
  obtain ⟨r₈, N₈, g₈, E₈, m₈⟩ := move_ext (O := Now) (i := 0) (x' := st A' B (η - 3 / 2) (-(3 / 2)) 0 (η - 3 / 2)) odd6 g₇ m₇ d0 d1 (mk ends1 lA)
    (by
      show Function.update (st A B (η - 3 / 2) (-(3 / 2)) 0 (η - 3 / 2)) 0 (partWay (-(5 / 2) + c₁, -s₁) (-3, -s₁) _) = _
      rw [part_out (γ := -(5 / 2) + 1 / 6) (by linarith)]; exact (upd _ 0).1) (cells6 ends2) (mk ends2 lA')
  obtain ⟨r₉, N₉, g₉, E₉, m₉⟩ := move_ext (O := Now) (i := 5) (x' := late) odd6 g₈ m₈ d0 d1 (mk ends2 lA')
    (by
      show Function.update (st A' B (η - 3 / 2) (-(3 / 2)) 0 (η - 3 / 2)) 5 (partWay (5 / 2 - c₁, -s₁) (3, -s₁) _) = _
      rw [part_out (γ := 5 / 2 - 1 / 6) (by linarith)]; exact (upd _ 0).2.1) (cells6 ends3) (mk ends3 lA')
  -- the call under the second height
  obtain ⟨r', N, g', E', m', u, u1, u2, hlu, vu, vu', -⟩ := look_ext (O := Now) (i := 2) odd6 two_hues g₉ m₉ rfl (fun Q s => look_2)
    (by have := cell_f (j := 2) (by decide); rw [c_2] at this; exact this) zero_le_one le_rfl
    (part_one _ _).symm (.inl rfl) (upd 0 _).2.2.2.1 (cells6 ends5) (mk ends3 lA') (mk ends3 lA')
  have F₁ := (E₁.trans E₂).trans E₃
  have F₂ := (((E₅.trans E₆).trans E₇).trans E₈).trans E₉ |>.trans E'
  have F := ((F₁.mono (O' := Now) fun q h => h.1).trans E₄).trans F₂
  have l1 := ((((E₅.trans E₆).trans E₇).trans E₈).trans E₉).le
  refine ⟨r', N, t, u, g', ⟨by omega, u2⟩, fun s hs => F.ok s (Nat.zero_le s) hs, fun s hs => ?_, F₂.looks t2 hlt,
    by rw [F₂.old t t2.le]; exact vt, by rw [F₂.old (t + 1) t2]; exact vt', hlu, vu, vu'⟩
  rw [F₂.old s (hs.trans t2.le)]
  rcases Nat.le_total s N₃ with h | h
  · rw [E₄.old s h]; exact (F₁.ok s (Nat.zero_le s) h).2
  · rw [bt s h hs]; exact rest_st _ _ _ _

/-! ## Two heights in one open run -/

/-- The start is `OnRows` for `0`: follower `2` is on its row and the others are at `0`. -/
theorem start_rows : OnRows (Equiv.refl _) hue 0 first := by
  have key : ∀ f : Fin 6, Fol (Equiv.refl _) f → (f ≠ 2 ∧ (first f).2 = 0) ∨ (f = 2 ∧ (first f).2 = -(3 / 2)) := fun f hf => by
    obtain h | h | h | h : f = 1 ∨ f = 2 ∨ f = 3 ∨ f = 4 := by have := fol6.1 hf; revert this; clear hf; revert f; decide
    · subst h; exact .inl ⟨by decide, rfl⟩
    · subst h; exact .inr ⟨rfl, rfl⟩
    · subst h; exact .inl ⟨by decide, rfl⟩
    · subst h; exact .inl ⟨by decide, rfl⟩
  refine ⟨fun b _ => ⟨2, fun f hf _ hne => .inl ?_⟩, fun f hf => ?_⟩
  · rcases key f hf with h | h
    · exact h.2
    · exact absurd h.1 hne
  · rw [card6]
    rcases key f hf with h | h <;> rw [h.2] <;> norm_num

/-- **Two heights in one open run**, `n = 6`, for every least move `δ`.  An admitted run from idle robots in which the start is never over up to time
`u + 1`, and
* all followers rest at their places of the start until the time `t`; then follower `1` looks, its leader calls it to its row under `0`, and it goes there;
* at the later time `u` follower `2` looks, the same leader calls it to the row of rank `2` under `η > 0`, and it goes there; the targets of the
  followers `1` and `4` are still their rows under `0`.
The followers are `OnRows` for `0` at the start, and `Exact` fails for `0` at time `u`. -/
theorem two_heights {δ : ℝ} (hδ : 0 < δ) : ∃ (r : Run five6 twice δ first (cells6 ends0)) (t u : ℕ),
    EAdmitted (axesAt δ) (team five6 hue twice first (cells6 ends0)).1 r ∧ Even r 1 0 (Equiv.refl _) ∧
      IsFrame 6 1 0 (Finset.univ.image (points first)) ∧ placesAt r 1 0 0 = first ∧ OnRows (Equiv.refl _) hue 0 first ∧
      t < u ∧ (∀ s ≤ u + 1, ¬ Over r 1 0 s) ∧
      (∀ s ≤ t, ∀ f, Fol (Equiv.refl _) f → placesAt r 1 0 s f = first f ∧ aimsAt r 1 0 s f = first f) ∧
      (r.Looks t 1 ∧ SevenPoor.Called (Equiv.refl _) hue (placesAt r 1 0 t) (-(5 / 2)) 1 0 1 ∧ (aimsAt r 1 0 (t + 1) 1).2 = row 0 1) ∧
      (r.Looks u 2 ∧ SevenPoor.Called (Equiv.refl _) hue (placesAt r 1 0 u) (-(5 / 2)) 2 η 2 ∧ (aimsAt r 1 0 (u + 1) 2).2 = row η 2) ∧
      ((aimsAt r 1 0 (u + 1) 1).2 = rowOf hue 0 1 ∧ (aimsAt r 1 0 (u + 1) 4).2 = rowOf hue 0 4) ∧
      ((placesAt r 1 0 t 1).2 = 0 ∧ (placesAt r 1 0 u 2).2 = -(3 / 2)) ∧
      0 < η ∧ ¬ Exact (Equiv.refl _) hue 0 (placesAt r 1 0 u) := by
  obtain ⟨r₀, N, t, u, g, ⟨htu, huN⟩, hO, hR, lt, vt, vt', lu, vu, vu'⟩ := chain δ
  obtain ⟨r, hr, hs, he⟩ := fair_run g N
  obtain ⟨D, e0⟩ := even_run odd6 two_hues hδ hr
  obtain ⟨-, -, n1, n2⟩ := nums
  have V : ∀ s ≤ N, (placesAt r 1 0 s, aimsAt r 1 0 s) = vis (r₀.state s) := fun s h => by rw [← hs s h]; rfl
  have L : ∀ {s i}, s < N → r₀.Looks s i → r.Looks s i := fun h hl => ⟨(he _ h).trans hl.1, by rw [hs _ h.le]; exact hl.2⟩
  have xt : placesAt r 1 0 t = early := congrArg Prod.fst ((V t (by omega)).trans vt)
  have yt : aimsAt r 1 0 (t + 1) = _ := congrArg Prod.snd ((V (t + 1) (by omega)).trans vt')
  have xu : placesAt r 1 0 u = late := congrArg Prod.fst ((V u huN.le).trans vu)
  have yu : aimsAt r 1 0 (u + 1) = _ := congrArg Prod.snd ((V (u + 1) huN).trans vu')
  refine ⟨r, t, u, hr, D, (framed_points five6 (cells6 ends0)).isFrame, e0, start_rows, htu,
    fun s h => now_open (by rw [V s (by omega)]; exact hO s (by omega)), fun s h f hf => ?_, ⟨L (by omega) lt, by rw [xt]; exact call_1, ?_⟩,
    ⟨L huN lu, by rw [xu]; exact call_2, ?_⟩, ⟨?_, ?_⟩, ⟨by rw [xt]; rfl, by rw [xu]; rfl⟩, by linarith, fun hE => ?_⟩
  · have h1 := hR s h f hf
    rw [← V s (by omega)] at h1; exact h1
  · rw [yt, r1, zero_sub]; rfl
  · rw [yu, r2]; rfl
  · rw [yu, rO1 0 (by decide), zero_sub]; rfl
  · rw [yu, rO1 0 (by decide), zero_sub]; rfl
  · rw [xu] at hE
    have hc : Cells late (Equiv.refl _) := cells6 ends3
    have h := hE.own (i := 2) (v := 0) (X := η) baseL (fun _ => ⟨(in_l.2 (.inr rfl)).2, 0, 2, leads0 ends3, ⟨by norm_num, by rw [card6]⟩,
      by rw [card6, c_2, sig_2, sub_zero]; rfl, by rw [r2]; show η - 5 / 2 ≤ -(3 / 2) - 0; linarith, by show -(3 / 2) - 0 ≤ η; linarith⟩)
      fun f hf hff _ ho => by
        rw [at_col five6 hc hff] at ho
        obtain rfl := (in_l.1 ⟨hff, ho⟩).resolve_right hf
        refine .inr ?_
        show η - 3 / 2 - 0 = row η (rk (palette hue) (hue 1))
        rw [show hue 1 = 0 by decide, rk0, r1, sub_zero]
    linarith

/-- **"One height along the whole open run"**, for all teams of `n` robots: two calls that are looked at and obeyed downwards while the start is open have
the same height. -/
def OneHeight (n : ℕ) : Prop := ∀ (δ : ℝ) (w : SepWorld) (r : SepERun (axesAt δ) program w.1 w.junk) (α c : ℝ) (e : Fin w.1.n ≃ Fin w.1.n), 0 < δ →
  w.1.n = n → EAdmitted (axesAt δ) w.1 r → Even r α c e → IsFrame w.1.n α c (Finset.univ.image w.1.start) →
  ∀ (t u : ℕ) (i j : Fin w.1.n) (b b' X Z : ℝ) (k l : ℕ), t < u → (∀ s ≤ u + 1, ¬ Over r α c s) →
    (r.Looks t i ∧ SevenPoor.Called e w.1.col (placesAt r α c t) b i X k ∧ (aimsAt r α c (t + 1) i).2 = row X k ∧ row X k < (placesAt r α c t i).2) →
    (r.Looks u j ∧ SevenPoor.Called e w.1.col (placesAt r α c u) b' j Z l ∧ (aimsAt r α c (u + 1) j).2 = row Z l ∧ row Z l < (placesAt r α c u j).2) →
    X = Z

/-- **It is false for six robots.** -/
theorem not_one_height : ¬ OneHeight 6 := fun h => by
  obtain ⟨r, t, u, hr, D, hF, -, -, htu, hO, -, ⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, -, ⟨c1, c2⟩, hη, -⟩ := two_heights (δ := 1) one_pos
  obtain ⟨-, -, n1, n2⟩ := nums
  have := h 1 _ r 1 0 (Equiv.refl _) one_pos rfl hr D hF t u 1 2 _ _ 0 η 1 2 htu hO ⟨a1, a2, a3, by rw [c1, r1]; norm_num⟩
    ⟨b1, b2, b3, by rw [c2, r2]; linarith⟩
  linarith

/-- The team is `Loose`. -/
theorem loose6 : SevenPoor.Loose (Equiv.refl (Fin 6)) hue :=
  SevenPoor.loose_eight five6 odd6 (by norm_num) _ _

end SevenLooseRun

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Seven

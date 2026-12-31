module

public import MobilityMatters.Survey.Separation.Async.RevisedFive
public import MobilityMatters.Survey.Separation.Async.FourBreak
public import MobilityMatters.Survey.Separation.Shared.RuleCases

@[expose] public section

/-!
# Fifth revision for `separation/async`: `StartCommits` is false

Hub task 7043.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own fifth revision** (`Async/RevisedFive.lean`, task
7013), never the printed one: nothing here says that the paper is wrong.  No survey row is booked.

| source | Lean | status |
|---|---|---|
| ours, on pp. 187-189: a start that is a frame comes to a clean state, a level row or a break for good in `O(epochs)` | `not_start_commits : ¬ StartCommits` | REFUTED: the negation is PROVED, no hypothesis |
| ours, Theorem 2 for the fifth revision, with its time | `not_P7_main : ¬ P7_main` | REFUTED: the negation is PROVED, no hypothesis |
| for every `K`, an admitted run with `K` epochs in which no state is clean, a level row or committed | `Tandem.bad_run` | PROVED, `n = 6`, two colours, `δ = 1/8` |
| p. 187, one *Look* in a frame in folded units, for the fifth revision (ours) | `rule_cases`, `step_units` | PROVED (CONDITIONAL: `5 ≤ n`, two colours, distinct abscissae; `step_units` also: `Framed`, no uneven row, no complete break) |
| six robots: events put together to a run, for any program (ours) | `Six.Occ`, `Six.Go.look`, `Six.Go.arrive`, `Six.Go.stay` | PROVED |
| ours, rule C on a level row with one leader outside and one at its base | `Tandem.dest_level` | PROVED, for the two rows of the run |
| a potential for the start (the hand argument in `Async/RevisedFive.lean`) | | NOT STATED: a state of the run below comes back, so no potential drops on the way to these three ends |
| one admitted run that never gets there | | NOT STATED |
| the same for odd `n`, where one robot leads | | NOT STATED |

`not_P7_main` refutes the time bound.  It does not say that the program fails to separate some world in the end: the
runs of `Tandem.bad_run` depend on the number of epochs.  `CommitEnds` and `CleanKeeps` of this revision are not touched.

## The run

Six robots, colours `0,1,1,1,1,0` from left to right, spacing `1`; the robots `2` and `3` lead.  **All followers are at
the height `0` and never move.**  A place of a leader is given by the distance *outside* its base and the height;
`M = (-1/8, -√3/24)` is on the way from the base to its signal point.  At the start nobody has a target, leader `2` is
at `(-1/8, -4)` and leader `3` on its base column at `(0, 0)`.

1. Leader `2` looks.  Its place is not sound and it is low enough, so it goes out, to `(2/5, -4)`.
2. Leader `3` looks and sees leader `2` outside.  It is on its base column, so its target is `(2/5, 0)`, **at its own
   height**.  This move is pending until step 5.
3. Leader `2` looks: up, with the target `(2/5, 1)`.  It is stopped at `(2/5, 0)`.  Now all robots are level.
4. Leader `2` looks: rule C sends it home, to `(0, 0)`.  It looks there: the row is equidistant and sound, so it goes to
   its signal point, with a stop at `M`.
5. Leader `3` arrives at `(2/5, 0)`.  The robots are still level.  Leader `3` looks: rule C sends it home, to `(0, 0)`.
6. Leader `2` arrives at `M` and looks.  Leader `3` is still outside, so the places are not sound: straight down, to
   `(-1/8, -4)`.
7. Leader `3` arrives at `(0, 0)`, leader `2` at `(-1/8, -4)`.  This is the start again; one round is one epoch.

No state is clean: a leader is at `2/5`, or a leader has the height `-4`, or a target has the height `-4` or is outside.
No state is a level row in the sense of `RowPhase`: the robots are not level, or leader `3` has its target outside, or
leader `2` has its target `M`.  No state is `Committed`: nobody is ever higher than the followers.

## Where the argument by hand fails

"Each old target is used up once" is true, but a break makes a new one.  A leader that breaks from its base column goes
out *at its own height*, and in a service this is the height of the followers that wait on `Ξ`.  So this target is no
move of `RowPhase` and leaves the row level; the other leader, on its way up, makes the row complete and rule C leads it
back to its base.  Then the two leaders have changed their parts.

## Tests: evidence, not a proof

The C++ search of task 7013, with the final rule of the fifth revision and the goals `Clean`, `RowPhase`, `Steady` written
from the Lean text (integers of size `10⁻¹²`, tolerance `2·10⁻⁸`; `Clean` with `Sound` only at the present places).

* **Control**: with these goals it finds livelocks of the fourth revision from six starts of tasks 7006 and 7007.  It
  finds none for the third revision from the starts that were tried, so the control for that revision is missing.
* **Idle starts**, `n = 5, …, 8`, two to four colours, at most 400000 states each, some state spaces cut off: fair
  livelocks for `n = 5`, `6` and `8`, none for `n = 7`.  For `n = 5` the one leader is led back by a level row in which a
  follower has an old target.
* The run above is one of the livelocks found for `n = 6`, with other colours and another stop.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

/-! ## One *Look* in folded units, for the fifth revision -/

/-- With distinct abscissae, two colours and at least five robots, one of three rules applies. -/
theorem rule_cases {n m : ℕ} (hn : 5 ≤ n) {p : Fin n → P} {col : Fin n → Fin m} {i : Fin n} {O : Seen m}
    (hv : Two.ViewOf p col i O) (h2 : ∃ i j, col i ≠ col j) (hx : Function.Injective fun i => p i 0)
    {σ : ℝ} {D : P} (h : Step σ (p i) O D) :
    (Two.Uneven n p ∧ Line (p i) O D) ∨ (¬ Two.Uneven n p ∧
      ((∃ α c, InFrame n α c (Finset.univ.image p)) ∧ OnFrame σ (p i) O D ∨
        (¬ ∃ α c, InFrame n α c (Finset.univ.image p)) ∧ Rise (p i) O D)) :=
  MobilityMatters.Survey.Separation.Shared.rule_cases_of hn hv h2 hx h (fun {_ _ _ _} => Iff.rfl)

/-- **The grid rules in folded units, heights from `0`**, for the fifth revision.  In a frame that is no level row
before rule C has ended and no complete break, the destination of robot `i` is the grid step for its view. -/
theorem step_units {w : SepWorld}
    (hn : 5 ≤ w.1.n) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {α c : ℝ} {p g : Fin w.1.n → P}
    (hFr : Framed α c p g) {e : Fin w.1.n ≃ Fin w.1.n}
    (he : ∀ i, FCol w.1.n (e i) (fold w.1.n ((p i 0 - c) / α)))
    {i : Fin w.1.n} {σ : ℝ} {D : P} {O : Seen w.1.m} (hv : Two.ViewOf p w.1.col i O)
    (hσ : σ = 1 ∨ σ = -1) (hun : ¬ Two.Uneven w.1.n p) (hB : ¬ Broken w.1.n α c (Finset.univ.image p))
    (hD : Step σ (p i) O D) : ∃ Q s, Sight (lower (shape w.1.n α c p i).2 (shape w.1.n α c p)) w.1.col i Q ∧
      GridStep σ w.1.n (palette w.1.col) Q (shape w.1.n α c p i).1 s ∧
      spot w.1.n α c (p i 1) D = s ∧ FCol w.1.n (e i) (fold w.1.n ((D 0 - c) / α)) := by
  exact step_units_of (w := w) Step GridStep (by
    intro p col i O hv h2 hx σ D hD
    rcases rule_cases hn hv h2 hx hD with ⟨hu, hL⟩ | ⟨-, ⟨-, hG⟩ | ⟨hno, hR⟩⟩
    · exact .inl ⟨hu, hL⟩
    · obtain ⟨α', c', hin', z, hz, hu⟩ := hG
      exact .inr (.inl ⟨α', c', hin', z, hz, hu⟩)
    · exact .inr (.inr ⟨hno, hR⟩)) gridStep_cell hn h2 hFr he hv hσ hun hB hD

/-! ## Runs of six robots, for any program

The runs of `Dodge` and `Undone` once more, but with the program, the start and the property of the states as parameters,
so that they serve another revision too. -/

namespace Six

/-- Six robots with the colours `0,1,1,1,1,0` at the abscissae `X` and heights `Y`. -/
abbrev team (X Y : Fin 6 → ℝ) : ColouredWorld := ⟨6, 2, col6, cexPos X Y⟩

/-- The world, with its conditions. -/
abbrev wd {X Y : Fin 6 → ℝ} (hw : (team X Y).WellFormed) : SepWorld := ⟨team X Y, hw⟩

/-- The event runs of the program `π` on this world. -/
abbrev Run (π : ColouredProgram PlaneMultiplicity.none.level) {X Y : Fin 6 → ℝ} (hw : (team X Y).WellFormed) :=
  SepERun (axesAt (1 / 8)) π (wd hw).1 (wd hw).junk

/-- The algorithm of these runs. -/
abbrev alg (π : ColouredProgram PlaneMultiplicity.none.level) {X Y : Fin 6 → ℝ} (hw : (team X Y).WellFormed) :=
  progAlg (axesAt (1 / 8)) π 6 2 (wd hw).junk

/-- The paths of these runs. -/
abbrev ways := colouredPaths (axesAt (1 / 8)) 6 2

/-- The property `H` of abscissae, heights and known targets, for a state of a run. -/
def Has (H : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 6 → Option P) → Prop) (s : CexState (1 / 8)) : Prop :=
  ∃ x y t, H x y t ∧ (∀ i, (s.conf i).1.1 = cexPos x y i) ∧ ∀ i z, t i = some z → s.phase i = .moving z

variable {π : ColouredProgram PlaneMultiplicity.none.level} {X Y : Fin 6 → ℝ} {hw : (team X Y).WellFormed}
  {H : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 6 → Option P) → Prop}

theorem has_of {x y : Fin 6 → ℝ} {t : Fin 6 → Option P} (h : H x y t) : Has H (stateOf (1 / 8) x y t) :=
  ⟨x, y, t, h, fun _ => rfl, fun i z hz => by show phaseOf _ (t i) = _; rw [hz]; rfl⟩

variable (π hw H) in
/-- The state `s` occurs after `K` epochs; since then the robots of `L` have looked, and those of `M` have completed
the cycle.  Before, every state had the property `H`. -/
def Occ (K : ℕ) (L M : Finset (Fin 6)) (s : CexState (1 / 8)) : Prop :=
  ∃ r : Run π hw, r.c₀ = startConf (axesAt (1 / 8)) (team X Y) ∧
    (∀ t, FramesOk (framesValue (axesAt (1 / 8)).frames) (r.adv t)) ∧
    ∃ N0 N, r.EpochsBetween K 0 N0 ∧ N0 ≤ N ∧ r.state N = s ∧ (∀ u < N, Has H (r.state u)) ∧
      (∀ i ∈ L, ∃ a, N0 ≤ a ∧ a < N ∧ r.Looks a i) ∧
      ∀ i ∈ M, ∃ a b, N0 ≤ a ∧ a ≤ b ∧ b < N ∧ r.Looks a i ∧ r.Completes b i

theorem Occ.congr {K : ℕ} {L M : Finset (Fin 6)} {s s' : CexState (1 / 8)} (h : Occ π hw H K L M s) (e : s' = s) :
    Occ π hw H K L M s' := e ▸ h

/-- When all robots have completed a cycle, one more epoch is finished. -/
theorem Occ.epoch {K : ℕ} {L : Finset (Fin 6)} {s : CexState (1 / 8)} (h : Occ π hw H K L Finset.univ s) :
    Occ π hw H (K + 1) ∅ ∅ s := by
  obtain ⟨r, h0, hf, N0, N, h1, h2, h3, hb, -, h4⟩ := h
  exact ⟨r, h0, hf, N, N, epochs_snoc ⟨h2, fun i => h4 i (Finset.mem_univ i)⟩ h1, le_rfl, h3, hb, by simp,
    by simp⟩

/-- The run up to `N`, and then other events. -/
abbrev paste (r : Run π hw) (N : ℕ) (e : ℕ → Ev 6 P) (a : ℕ → PlaneAdv 6) : Run π hw :=
  glue (sys := colouredSystem (axesAt (1 / 8)) 6 2) (alg := alg π hw) (paths := ways) r N e a

theorem paste_keeps (r : Run π hw) (N : ℕ) (e : ℕ → Ev 6 P) (a : ℕ → PlaneAdv 6) :
    (∀ k ≤ N, (paste r N e a).state k = r.state k) ∧ (∀ k < N, (paste r N e a).ev k = r.ev k) :=
  ⟨glue_state (sys := colouredSystem (axesAt (1 / 8)) 6 2) (alg := alg π hw) (paths := ways) r N e a,
    fun _ hk => ite_eq_left hk⟩

theorem paste_has {r : Run π hw} {N u : ℕ} {e : ℕ → Ev 6 P} {a : ℕ → PlaneAdv 6} (hu : u ≤ N)
    (h : Has H (r.state u)) : Has H ((paste r N e a).state u) :=
  (congrArg (Has H) ((paste_keeps r N e a).1 u hu)).mpr h

/-- One more event. -/
theorem Occ.step {K : ℕ} {L M L' M' : Finset (Fin 6)} {s : CexState (1 / 8)} (h : Occ π hw H K L M s)
    (hs : Has H s) (τ : ℝ) (e : Ev 6 P)
    (hL : ∀ i ∈ L', i ∈ L ∨ (e = .look i ∧ s.phase i = .idle))
    (hM : ∀ i ∈ M', i ∈ M ∨ (i ∈ L ∧ e = .arrive i ∧ ∃ y, s.phase i = .moving y)) :
    Occ π hw H K L' M' (s.run (alg π hw) ways (stopAdv τ) e) := by
  obtain ⟨r, h0, hf, N0, N, h1, h2, rfl, hb, h3, h4⟩ := h
  obtain ⟨hst, hev⟩ := paste_keeps r N (fun _ => e) (fun _ => stopAdv τ)
  have hN : (paste r N (fun _ => e) (fun _ => stopAdv τ)).ev N = e := ite_eq_right (lt_irrefl N)
  have look : ∀ {a i}, a < N → r.Looks a i → (paste r N (fun _ => e) (fun _ => stopAdv τ)).Looks a i := by
    intro a i ha hl; unfold ERun.Looks; rw [hev a ha, hst a ha.le]; exact hl
  have comp : ∀ {a i}, a < N → r.Completes a i →
      (paste r N (fun _ => e) (fun _ => stopAdv τ)).Completes a i := by
    intro a i ha hl; unfold ERun.Completes; rw [hev a ha, hst a ha.le]; exact hl
  refine ⟨paste r N (fun _ => e) (fun _ => stopAdv τ), h0,
    glue_adv (sys := colouredSystem (axesAt (1 / 8)) 6 2) (alg := alg π hw) (paths := ways) r N _ _ _ hf
      fun _ => stopAdv_ok (1 / 8) τ, N0, N + 1, epochs_congr hev hst h2 h1, by omega,
    glue_succ (sys := colouredSystem (axesAt (1 / 8)) 6 2) (alg := alg π hw) (paths := ways) r N e (stopAdv τ),
    fun u hu => paste_has (by omega) ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rcases Nat.lt_or_ge u N with hu' | hu'
    · exact hb u hu'
    · obtain rfl : u = N := by omega
      exact hs
  · rcases hL i hi with hi | ⟨he, hp⟩
    · obtain ⟨a, a1, a2, a3⟩ := h3 i hi
      exact ⟨a, a1, by omega, look a2 a3⟩
    · exact ⟨N, h2, by omega, hN.trans he, by rw [hst N le_rfl]; exact hp⟩
  · rcases hM i hi with hi | ⟨hi, he, hp⟩
    · obtain ⟨a, b, a1, a2, a3, a4, a5⟩ := h4 i hi
      exact ⟨a, b, a1, a2, by omega, look (by omega) a4, comp a3 a5⟩
    · obtain ⟨a, a1, a2, a3⟩ := h3 i hi
      exact ⟨a, N, a1, a2.le, by omega, look a2 a3, hN.trans he, by rw [hst N le_rfl]; exact hp⟩

/-- A state that occurs, occurs in an admitted run. -/
theorem Occ.admitted {K : ℕ} {L M : Finset (Fin 6)} {s : CexState (1 / 8)} (h : Occ π hw H K L M s) (hs : Has H s) :
    ∃ r : Run π hw, EAdmitted (axesAt (1 / 8)) (wd hw).1 r ∧ ∃ N, r.EpochsBetween K 0 N ∧
      (∀ u ≤ N, Has H (r.state u)) ∧ r.state N = s := by
  obtain ⟨r, h0, hf, N0, N, h1, h2, rfl, hb, -, -⟩ := h
  obtain ⟨hst, hev⟩ := paste_keeps r N tailEv (fun _ => stopAdv 1)
  refine ⟨paste r N tailEv (fun _ => stopAdv 1), ⟨h0,
    glue_fair (sys := colouredSystem (axesAt (1 / 8)) 6 2) (alg := alg π hw) (paths := ways) r N _,
    glue_adv (sys := colouredSystem (axesAt (1 / 8)) 6 2) (alg := alg π hw) (paths := ways) r N _ _ _ hf
      fun _ => stopAdv_ok (1 / 8) 1⟩, N, epochs_mono h2 (epochs_congr hev hst h2 h1),
    fun u hu => paste_has hu ?_, hst N le_rfl⟩
  rcases Nat.lt_or_ge u N with hu' | hu'
  · exact hb u hu'
  · obtain rfl : u = N := by omega
    exact hs

variable (π hw H) in
/-- The robots can be at `(x, y)` with the pending targets `t`. -/
def Go (K : ℕ) (L M : Finset (Fin 6)) (x y : Fin 6 → ℝ) (t : Fin 6 → Option P) : Prop :=
  Occ π hw H K L M (stateOf (1 / 8) x y t)

variable (π hw H) in
theorem Go.start : Go π hw H 0 ∅ ∅ X Y (fun _ => none) := by
  obtain ⟨r, hr⟩ := exists_admitted (axesAt (1 / 8)) π (team X Y) (wd hw).junk (by show 0 < 6; norm_num)
  refine ⟨r, hr.1, hr.2.2, 0, 0, le_rfl, le_rfl, ?_, fun u hu => absurd hu (Nat.not_lt_zero u), by simp,
    by simp⟩
  show (⟨r.c₀, fun _ => .idle⟩ : CexState (1 / 8)) = _
  rw [hr.1]
  rfl

variable {K : ℕ} {L M L' M' : Finset (Fin 6)} {x y x' y' : Fin 6 → ℝ} {t t' : Fin 6 → Option P}

/-- *Look* and *Compute*; the move ends at `q`, the destination or a stop on the way. -/
theorem Go.look (h : Go π hw H K L M x y t) (hc : H x y t) (i : Fin 6) (hi : t i = none) (τ : ℝ) {D q : P}
    (hD : ((stopAdv τ).frames i).toGlobal (π.dest 2 (ColouredView.ofSnapshot
      ((colouredSystem (axesAt (1 / 8)) 6 2).look (stopAdv τ) (fun j => (cexPos x y j, col6 j)) i))) = D)
    (hq : q = D ∧ τ = 1 ∨ 0 ≤ τ ∧ τ < 1 ∧ 1 / 8 ≤ τ * dist (cexPos x y i) D ∧
      q = cexPos x y i + τ • (D - cexPos x y i))
    (ht : t' = Function.update t i (some q)) : Go π hw H K (insert i L) M x y t' := by
  subst ht
  have hp : (stateOf (1 / 8) x y t).phase i = .idle := by
    show phaseOf _ (t i) = _
    rw [hi]; rfl
  have e0 := run_look (alg := alg π hw) (paths := ways) (stateOf (1 / 8) x y t) (stopAdv τ) i hp
  have h1 := Occ.step (L' := insert i L) (M' := M) h (has_of hc) τ (.look i) (fun j hj => by
    rcases Finset.mem_insert.1 hj with rfl | hj
    · exact .inr ⟨rfl, hp⟩
    · exact .inl hj) (fun j hj => .inl hj)
  have hs' : Has H ((stateOf (1 / 8) x y t).run (alg π hw) ways (stopAdv τ) (.look i)) := by
    refine (congrArg (Has H) e0).mpr ⟨x, y, t, hc, fun _ => rfl, fun j z hj => ?_⟩
    have hne : j ≠ i := by rintro rfl; rw [hi] at hj; cases hj
    refine (Function.update_of_ne hne _ _).trans ?_
    show phaseOf _ (t j) = _
    rw [hj]; rfl
  have h3 := h1.step (L' := insert i L) (M' := M) hs' τ (.compute i) (fun j hj => .inl hj) (fun j hj => .inl hj)
  have e := run_look_compute (alg := alg π hw) (paths := ways) _ (stopAdv τ) (stopAdv τ) i hp
  refine h3.congr (EState.ext' (update_ext rfl fun _ _ => rfl) (update_ext ?_ fun j hj => ?_) |>.trans e.symm)
  · show phaseOf _ (Function.update t i (some q) i) = _
    rw [Function.update_self]
    refine congrArg Phase.moving ?_
    rw [← stop_eq hq, ← hD]
    rfl
  · show phaseOf _ (Function.update t i (some q) j) = phaseOf _ (t j)
    rw [Function.update_of_ne hj]

/-- A moving robot ends its *Move*. -/
theorem Go.arrive (h : Go π hw H K L M x y t) (hc : H x y t) (i : Fin 6) (a b : ℝ)
    (hi : t i = some (pt a b)) (hx : x' = Function.update x i a) (hy : y' = Function.update y i b)
    (ht : t' = Function.update t i none) (hM : M' = if i ∈ L then insert i M else M) :
    Go π hw H K L M' x' y' t' := by
  subst hx hy ht hM
  have hp : (stateOf (1 / 8) x y t).phase i = .moving (pt a b) := by
    show phaseOf _ (t i) = _
    rw [hi]; rfl
  have h3 := Occ.step (L' := L) (M' := if i ∈ L then insert i M else M) h (has_of hc) 1 (.arrive i)
    (fun j hj => .inl hj) (fun j hj => by
      split_ifs at hj with hL
      · rcases Finset.mem_insert.1 hj with rfl | hj
        · exact .inr ⟨hL, rfl, _, hp⟩
        · exact .inl hj
      · exact .inl hj)
  have e := run_arrive (alg := alg π hw) (paths := ways) _ (stopAdv 1) i (pt a b) hp
  refine h3.congr ((EState.ext' (conf_update _ x y t i a b) (update_ext ?_ fun j hj => ?_)).trans e.symm)
  · show phaseOf _ (Function.update t i none i) = _
    rw [Function.update_self]; rfl
  · show phaseOf _ (Function.update t i none j) = phaseOf _ (t j)
    rw [Function.update_of_ne hj]

/-- A complete cycle of a robot that stays. -/
theorem Go.stay (h : Go π hw H K L M x y t) (hc : H x y t) (i : Fin 6) (hi : t i = none)
    (hc' : ∀ q, H x y (Function.update t i (some q)))
    (hD : ((stopAdv 1).frames i).toGlobal (π.dest 2 (ColouredView.ofSnapshot
      ((colouredSystem (axesAt (1 / 8)) 6 2).look (stopAdv 1) (fun j => (cexPos x y j, col6 j)) i))) = cexPos x y i) :
    Go π hw H K (insert i L) (insert i M) x y t := by
  have h1 := h.look hc i hi 1 hD (.inl ⟨rfl, rfl⟩) rfl
  refine h1.arrive (hc' _) i (x i) (y i) (Function.update_self ..) (Function.update_eq_self ..).symm
    (Function.update_eq_self ..).symm (t' := t) ?_ (ite_eq_left (Finset.mem_insert_self i L)).symm
  rw [Function.update_idem, ← hi, Function.update_eq_self]

end Six

namespace Tandem

open Dodge (spotX foldX half_six base_six cellOf IsFoll baseX_foll foldX_foll inner_of Ok In in_zero in_eighth
  lead_cases spotX_mono fold_l fold_r fold_at cell_at cell_pos frame_at shape_at dip three_pos
  three_lt dip_pos pd two_colours signal_far rk0 card_two pal6 out_2 out_3 aim_2 aim_3 stop_sig2 row_1)
open Undone (View hy rung_reading out_ok mute_zero stop_up set_2 set_3 row_5)

variable {s s' : ℝ}

/-! ## What a leader sees: all followers level

`View ε 0 s' z z' 0 0 Q` of `Async/FourBreak.lean` says what `Q` holds: the four followers at the height `0` and the
other leader `s'` outside its base at the height `z'`; heights are from the height `z` of the leader that looks.  The
place of the leader itself is not part of `Q`; it is `s` outside its base. -/

section view

variable {ε z z' : ℝ} {Q : GridView 2} {t : ℝ × ℝ}

theorem wide_self (V : View ε 0 s' z z' 0 0 Q) (hs : Ok s) : Wide (ε * (5 / 2) + ε * s) (ε * (5 / 2)) := by
  rcases V.side with rfl | rfl
  · have := Dodge.wide_r hs
    rwa [show 1 * (5 / 2) + 1 * s = 5 / 2 + s by ring, show (1 * (5 / 2) : ℝ) = 5 / 2 by norm_num]
  · have := Dodge.wide_l hs
    rwa [show -1 * (5 / 2) + -1 * s = -(5 / 2) - s by ring, show (-1 * (5 / 2) : ℝ) = -(5 / 2) by norm_num]

theorem outside_self (V : View ε 0 s' z z' 0 0 Q) : Outside (ε * (5 / 2)) (ε * (5 / 2) + ε * s) ↔ 0 < s := by
  unfold Outside
  rw [ite_eq_right V.sgn.2, V.sgn.1, add_sub_cancel_left, ← mul_assoc, V.sq_side, one_mul]

/-- With a leader outside its base the view is not sound. -/
theorem unsound_out (V : View ε 0 s' z z' 0 0 Q) (hs : Ok s) (h : 0 < s ∨ 0 < s') (c : Fin 2) :
    ¬ Sound 6 Finset.univ (insert ((ε * (5 / 2) + ε * s, 0), c) Q) := by
  rintro ⟨h1, -⟩
  rcases h with h | h
  · exact (h1 _ V.hb _ (Finset.mem_insert_self _ _) (wide_self V hs)).2 ((outside_self V).2 h)
  · rcases V.breaks_iff.2 h with h | ⟨l, hl, b, hb, -, hw, ho⟩
    · exact V.not_out h
    · exact (h1 b hb l (Finset.mem_insert_of_mem hl) hw).2 ho

/-- A leader far below the level followers is not sound. -/
theorem unsound_low (V : View ε 0 s' z z' 0 0 Q) (hs : Ok s) (h : z < -1) (c : Fin 2) :
    ¬ Sound 6 Finset.univ (insert ((ε * (5 / 2) + ε * s, 0), c) Q) := by
  rintro ⟨-, Ξ, ⟨-, hf, hl⟩ | hF⟩
  · have hΞ : 1 < Ξ := by
      rcases hf _ (Finset.mem_insert_of_mem V.mem3) V.inner3.1.foll with (h1 | h1) | ⟨-, -, -, ⟨-, h1⟩, -⟩
      · simp only at h1; linarith
      · unfold Right row at h1
        simp only [rk1'] at h1
        push_cast at h1; linarith
      · simp only at h1; linarith
    rcases hl _ V.hb _ (Finset.mem_insert_self _ _) (wide_self V hs) with h1 | ⟨q, -, -, -, ⟨β, h0, h1, -, h2⟩, -⟩
    · have := congrArg Prod.snd h1
      simp only at this; linarith
    · have h2 : 0 - Ξ = β * (Ξ - Real.sin (ang 6 (Finset.univ : Finset (Fin 2)).card (ε * (5 / 2)) q.1.1
        (rk Finset.univ q.2)) / 3 - Ξ) := h2
      have := Real.sin_le_one (ang 6 (Finset.univ : Finset (Fin 2)).card (ε * (5 / 2)) q.1.1 (rk Finset.univ q.2))
      nlinarith
  · have h3 := (hF.1 _ (Finset.mem_insert_of_mem V.mem3) V.inner3.1.foll).1
    have h1 := (hF.1 _ (Finset.mem_insert_of_mem V.mem1) V.inner1.1.foll).1
    unfold off row at h3 h1
    simp only [rk1', rk0] at h3 h1
    push_cast at h3 h1
    exact rung_reading (.inl rfl) h3 h1

theorem flat (V : View ε 0 s' z z' 0 0 Q) (h0 : s' ≤ 0) {q : (ℝ × ℝ) × Fin 2} (hq : q ∈ Q) (hf : Foll 6 q.1.1) :
    q.1.2 = 0 - z := by
  rcases (V.mem q).1 hq with rfl | rfl | rfl | rfl | rfl
  · exact absurd (V.near' h0) (hf _ V.hb')
  all_goals rfl

/-- **The equidistant level row is sound.** -/
theorem sound_flat (V : View ε 0 0 0 0 0 0 Q) (c : Fin 2) :
    Sound 6 Finset.univ (insert ((ε * (5 / 2) + ε * 0, 0), c) Q) := by
  have w0 := wide_self V in_zero.ok
  have key : ∀ l ∈ insert (((ε * (5 / 2) + ε * 0, 0) : ℝ × ℝ), c) Q, ∀ b, Base 6 b → Wide l.1.1 b →
      l.1 = (b, 0) := by
    intro l hl b hb hw
    rcases Finset.mem_insert.1 hl with rfl | hl
    · obtain rfl := wide_unique (by norm_num) hb V.hb hw w0
      exact Prod.ext (by show ε * (5 / 2) + ε * 0 = _; ring) rfl
    · obtain ⟨rfl, rfl⟩ := V.lead hl hb hw
      exact Prod.ext (by show -(ε * (5 / 2)) - ε * 0 = _; ring) (by show (0 : ℝ) - 0 = 0; ring)
  refine ⟨fun b hb l hl hw => ?_, 0, .inl ⟨⟨_, Finset.mem_insert_of_mem V.mem3, _, Finset.mem_insert_of_mem V.mem1,
    V.inner3.1.foll, V.inner1.1.foll, by show (1 : Fin 2) ≠ 0; decide⟩, fun q hq hf => .inl (.inl ?_), fun b hb l hl hw => .inl (key l hl b hb hw)⟩⟩
  · rw [key l hl b hb hw]
    refine ⟨by unfold Near; simp, fun ho => ?_⟩
    have ho : Outside b b := ho
    unfold Outside at ho
    rw [ite_eq_right (by rcases (base_six b).1 hb with rfl | rfl <;> norm_num), sub_self, mul_zero] at ho
    exact lt_irrefl _ ho
  · rcases Finset.mem_insert.1 hq with rfl | hq
    · rfl
    · rw [flat V le_rfl hq hf, sub_zero]

/-- The steps of a leader at `s`, `z`, when the other one is at `s'`, `z'` and all followers at the height `0`: to `r`
outside, height `h`. -/
inductive Goes (s z s' z' : ℝ) : ℝ → ℝ → Prop
  | out : s < 0 → z = -4 → s' = 0 → Goes s z s' z' (2 / 5) z
  | leave : s = 0 → 1 / 3 ≤ s' → Goes s z s' z' (2 / 5) z
  | climb : s = 2 / 5 → z = -4 → s' = 0 → Goes s z s' z' (2 / 5) 1
  | sink : s < 0 → -4 < z → 1 / 3 ≤ s' → Goes s z s' z' s (-4)
  | signal : s = 0 → z = 0 → s' = 0 → z' = 0 → Goes s z s' z' (-(√3 / 6)) (-(1 / 6))

theorem Goes.ok {r h : ℝ} (hs : Ok s) (g : Goes s z s' z' r h) : Ok r := by
  cases g
  · exact out_ok
  · exact out_ok
  · exact out_ok
  · exact hs
  · exact ⟨by linarith [three_lt], by linarith [three_pos]⟩

/-- A leader whose view is not sound breaks. -/
theorem breaks (V : View ε 0 s' z z' 0 0 Q) (hs : Ok s)
    (hn : ∀ c, ¬ Sound 6 Finset.univ (insert ((ε * (5 / 2) + ε * s, 0), c) Q))
    (hg : GridStep 1 6 Finset.univ Q (ε * (5 / 2) + ε * s) t) :
    BreakMove 1 6 2 Q (ε * (5 / 2)) (ε * (5 / 2) + ε * s) t := by
  have hw := wide_self V hs
  rcases hg with ⟨h, -⟩ | ⟨-, b, hb, hw', h⟩
  · exact absurd hw (h _ V.hb)
  obtain rfl := wide_unique (by norm_num) hb V.hb hw' hw
  unfold LeaderStep at h
  rw [card_two] at h
  rcases h with ⟨⟨c, -, h⟩, -⟩ | ⟨-, h⟩
  · exact absurd h (hn c)
  · exact h

theorem outward_self (V : View ε 0 s' z z' 0 0 Q) : outward 1 (ε * (5 / 2)) (ε * (5 / 2) + ε * s) = ε := by
  unfold outward; rw [ite_eq_right V.sgn.2, V.sgn.1]

/-- The break from a place that is not outside. -/
theorem breaks_in (V : View ε 0 s' z z' 0 0 Q) (h0 : s' ≤ 0 ∨ 1 / 3 ≤ s') (hs : s ≤ 0)
    (h : BreakMove 1 6 2 Q (ε * (5 / 2)) (ε * (5 / 2) + ε * s) t) :
    ((s ≠ 0 ∧ -4 < z) ∧ t = (ε * (5 / 2) + ε * s, -4 - z)) ∨
      (¬ (s ≠ 0 ∧ -4 < z) ∧ t = (ε * (5 / 2) + ε * (2 / 5), 0)) := by
  have hε : ε ≠ 0 := by rcases V.side with rfl | rfl <;> norm_num
  rcases h with ⟨-, w, hw, h⟩ | ⟨h, -⟩
  swap
  · exact absurd (fun ho => absurd ((outside_self V).1 ho) (not_lt.2 hs)) h
  have ew : w = 0 - z := by
    obtain ⟨s₁, h1, W⟩ : ∃ s₁, s₁ ≤ 0 ∧ View ε 0 s₁ z z' 0 0 (Three.tidy 6 Q) := by
      rcases h0 with h0 | h0
      · exact ⟨s', h0, by rw [V.tidy h0]; exact V⟩
      · exact ⟨0, le_rfl, V.tidy_out h0⟩
    obtain ⟨⟨q, hq, hf, e⟩, -⟩ := hw
    rw [← e]; exact flat W h1 hq hf
  subst ew
  have e1 : (ε * (5 / 2) + ε * s ≠ ε * (5 / 2)) ↔ s ≠ 0 := by
    refine not_congr ⟨fun h => ?_, fun h => by rw [h]; ring⟩
    exact (mul_eq_zero.1 (by linarith : ε * s = 0)).resolve_left hε
  have e2 : (0 - z - ((2 : ℕ) : ℝ) - 2) = -4 - z := by push_cast; ring
  rw [outward_self V, e1, e2, sub_neg] at h
  exact h

theorem goes (V : View ε 0 s' z z' 0 0 Q) (hs : Ok s) {r h : ℝ} (g : Goes s z s' z' r h)
    (hg : GridStep 1 6 Finset.univ Q (ε * (5 / 2) + ε * s) t) : t = (ε * (5 / 2) + ε * r, h - z) := by
  cases g with
  | out h1 h2 h3 =>
    rcases breaks_in V (.inl h3.le) h1.le (breaks V hs (unsound_low V hs (by linarith)) hg) with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h.2 (by linarith)
    · rw [h, sub_self]
  | leave h1 h2 =>
    rcases breaks_in V (.inr h2) h1.le (breaks V hs (unsound_out V hs (.inr (by linarith))) hg) with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h1 h.1
    · rw [h, sub_self]
  | sink h1 h2 h3 =>
    rcases breaks_in V (.inr h3) h1.le (breaks V hs (unsound_out V hs (.inr (by linarith))) hg) with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd ⟨h1.ne, h2⟩ h
  | climb h1 h2 h3 =>
    have h := breaks V hs (unsound_out V hs (.inl (by linarith))) hg
    subst h1 h3
    rcases h with ⟨h, -⟩ | ⟨-, v, hv, h⟩
    · exact absurd ((outside_self V).2 (by norm_num)) h
    have ev : v = 4 := by
      obtain ⟨⟨q, hq, hf, e⟩, -⟩ := hv
      rw [V.tidy le_rfl] at hq
      rw [← e, flat V le_rfl hq hf, h2]; norm_num
    subst ev
    have en : need (ε * (5 / 2)) (ε * (5 / 2) + ε * (2 / 5)) 4 = 5 := by
      unfold need; rw [ite_eq_right (fun h => absurd h.2 (by norm_num))]; norm_num
    have no : ∀ l ∈ Q, ¬ OutAt 6 (ε * (5 / 2)) l := fun l hl ho => lt_irrefl (0 : ℝ) (V.breaks_iff.1 (.inr ⟨l, hl, ho⟩))
    unfold BreakAt at h
    rw [en] at h
    rcases h with ⟨h, -⟩ | ⟨-, ⟨⟨l, hl, ho, -⟩, -⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩⟩
    · exact absurd ((outside_self V).2 (by norm_num)) h
    · exact absurd ho (no l hl)
    · rw [h, h2]; norm_num
    · exact absurd (by norm_num) h
  | signal h1 h2 h3 h4 =>
    subst h1 h2 h3 h4
    have hw := wide_self V hs
    rcases hg with ⟨h, -⟩ | ⟨-, b, hb, hw', h⟩
    · exact absurd hw (h _ V.hb)
    obtain rfl := wide_unique (by norm_num) hb V.hb hw' hw
    unfold LeaderStep at h
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    swap
    · exact absurd ⟨0, Finset.mem_univ _, sound_flat V 0⟩ h
    unfold Three.LeaderStep at h
    have hT := V.tidy le_rfl
    rw [hT] at h
    have h : Sel (Ready 6 Finset.univ Q (ε * (5 / 2)) (ε * (5 / 2) + ε * 0) (0 - 0))
        (SignalStep 1 6 Finset.univ Q (ε * (5 / 2)) (ε * (5 / 2) + ε * 0) (0 - 0) t) (t = (ε * (5 / 2), 0 - 0)) := by
      rcases h with ⟨⟨Ξ, h⟩, -⟩ | ⟨-, ⟨h, -⟩ | ⟨-, ⟨⟨Ξ, h⟩, -⟩ | ⟨-, ⟨⟨Ξ, h, -⟩, -⟩ | ⟨-, ⟨-, Ξ, hS, h⟩ | ⟨h, -⟩⟩⟩⟩⟩
      · exact absurd h (V.no_live le_rfl Ξ)
      · exact absurd (V.breaks_iff.1 h.2) (lt_irrefl _)
      · exact absurd h (V.no_other (mute_zero _) Ξ)
      · exact absurd h (V.no_reading Ξ)
      · obtain rfl := V.serve_at hS
        exact h
      · exact absurd ⟨fun ⟨Ξ, h⟩ => V.no_reading Ξ h, _, V.servable le_rfl⟩ h
    rw [mul_zero, add_zero] at h
    have hR : Ready 6 Finset.univ Q (ε * (5 / 2)) (ε * (5 / 2)) (0 - 0) := by
      refine ⟨⟨fun q hq hf _ => ?_, by norm_num, by norm_num, fun _ => by norm_num⟩, fun b hb hb1 l hl hw => ?_⟩
      · rw [hT] at hq; exact V.good hq (V.inner_foll le_rfl hq hf)
      · obtain ⟨rfl, rfl⟩ := V.lead hl hb hw
        refine ⟨fun q hq hf _ => ?_, ?_, ?_, fun _ => rfl⟩
        · rw [hT] at hq; exact V.good hq (V.inner_foll le_rfl hq hf)
        · exact le_rfl
        · show |-(ε * (5 / 2)) - ε * 0 - -(ε * (5 / 2))| ^ 2 + (0 - 0 - (0 - 0)) ^ 2 ≤ _
          rw [show -(ε * (5 / 2)) - ε * 0 - -(ε * (5 / 2)) = 0 by ring, abs_zero]; norm_num
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    swap
    · exact absurd hR h
    have hd : Todo 6 Finset.univ (ε * (5 / 2)) (0 - 0) (((ε * (3 / 2), 0 - 0), 1) : (ℝ × ℝ) × Fin 2) :=
      ⟨V.inner3.1.foll, by unfold Own; nlinarith [V.sq_side], V.not_right⟩
    rcases h with ⟨-, ⟨-, q, hq, ⟨hf, ho, hr⟩, hB, rfl⟩ | ⟨h, -⟩⟩ | ⟨h, -⟩
    · have eq : q = ((ε * (3 / 2), 0 - 0), 1) := by
        have hB := hB _ V.mem3 hd
        unfold Own at ho
        unfold Before at hB
        rcases (V.mem q).1 hq with rfl | rfl | rfl | rfl | rfl
        · exact absurd (V.near' le_rfl) (hf _ V.hb')
        · rfl
        · exfalso
          simp only at hB
          rw [show ε * (1 / 2) - ε * (5 / 2) = ε * -2 by ring, show ε * (3 / 2) - ε * (5 / 2) = ε * -1 by ring,
            V.abs_side, V.abs_side] at hB
          norm_num at hB
        · exfalso; simp only at ho; nlinarith [V.sq_side]
        · exfalso; simp only at ho; nlinarith [V.sq_side]
      subst eq
      have hσ : -ε = 1 ∨ -ε = -1 := by rcases V.side with rfl | rfl <;> norm_num
      have h := sig_eval 6 2 (ε * (5 / 2)) (0 - 0) (i := 1) 2 le_rfl hσ
      have e : theta 6 2 1 2 = Real.pi / 6 := by unfold theta; push_cast; ring
      rw [e, Real.cos_pi_div_six, Real.sin_pi_div_six] at h
      unfold sigOf
      rw [card_two]
      simp only [rk1']
      rw [show ε * (3 / 2) = ε * (5 / 2) + -ε * ((1 : ℕ) : ℝ) by push_cast; ring, h]
      refine Prod.ext ?_ ?_
      · show _ + -ε * (√3 / 2 / 3) = _ + ε * -(√3 / 6); ring
      · show (0 - 0 - 1 / 2 / 3 : ℝ) = -(1 / 6) - 0; norm_num
    · exact absurd ⟨_, V.mem3, hd⟩ h
    · exact absurd ⟨rfl, by norm_num⟩ h

end view

/-! ## The world and the destinations in the plane -/

/-- The start: leader `2` inside and low, leader `3` on its base column, level with the followers. -/
theorem world_wf : (Six.team (spotX (-(1 / 8)) 0) (hy (-4) 0 0)).WellFormed :=
  ⟨by show 0 < 6; norm_num, cexPos_inj (spotX_mono in_eighth.ok in_zero.ok), by
    show ∀ i : Fin 6, ∃ j, j ≠ i ∧ col6 j = col6 i
    decide⟩

/-- What robot `i` sees, and a rule for its destination, for robots with distinct abscissae. -/
theorem dest_spec (hs : Ok s) (hs' : Ok s') (y : Fin 6 → ℝ) (i : Fin 6) :
    Two.ViewOf (cexPos (spotX s s') y) col6 i (sees (spotX s s') y i) ∧
      Step 1 (cexPos (spotX s s') y i) (sees (spotX s s') y i)
        (worldDest 1 (cexPos (spotX s s') y i) (sees (spotX s s') y i)) := by
  have hinj : Function.Injective (cexPos (spotX s s') y) := cexPos_inj (spotX_mono hs hs')
  exact ⟨Two.viewOf hinj world_wf.2.2 i,
    worldDest_spec (.inl rfl) (scene_of_world (Six.wd world_wf).2 hinj i)⟩

/-- The destination of robot `i`, if the robots are not level or stand on the equidistant places, and every grid step of
its view goes to the folded point of `(r, h)`. -/
theorem dest_of (hs : Ok s) (hs' : Ok s') (h2 : s < 1 / 2) (y : Fin 6 → ℝ)
    (hun : ¬ Two.Uneven 6 (cexPos (spotX s s') y)) (i : Fin 6)
    {r h : ℝ} (hc : FCol 6 (cellOf i) (fold 6 r))
    (H : ∀ Q t, Sight (fun j => (foldX s s' j, y j - y i)) col6 i Q →
      GridStep 1 6 Finset.univ Q (foldX s s' i) t → t = (fold 6 r, h - y i)) :
    worldDest 1 (cexPos (spotX s s') y i) (sees (spotX s s') y i) = pt r h := by
  obtain ⟨hv, hD⟩ := dest_spec hs hs' y i
  generalize worldDest 1 (cexPos (spotX s s') y i) (sees (spotX s s') y i) = D at hD
  have hF := frame_at hs hs' y
  have hbr : ¬ Broken 6 1 0 (Finset.univ.image (cexPos (spotX s s') y)) := by
    intro hB
    have h1 := (hB _ (Finset.mem_image_of_mem _ (Finset.mem_univ 2)) (-(5 / 2)) ((base_six _).2 (.inr rfl)) (by
      rw [sub_zero, div_one]
      show Wide (fold 6 (pt (-(1 / 2) - s) (y 2) 0)) _
      rw [pt_zero, fold_l hs]; exact Dodge.wide_l hs)).1
    rw [sub_zero, div_one] at h1
    change |fold 6 (pt (-(1 / 2) - s) (y 2) 0) - _| = _ at h1
    rw [pt_zero, fold_l hs, sub_sub_cancel_left, abs_neg] at h1
    rcases abs_cases s with ⟨e, -⟩ | ⟨e, -⟩ <;> linarith [hs.1]
  obtain ⟨Q, t, hQ, hg, e, hcD⟩ := step_units (w := Six.wd world_wf) (α := 1) (c := 0) (e := cellOf) (i := i)
    (by show 5 ≤ 6; norm_num) two_colours (framed_of_vert (by norm_num) hF fun _ => rfl) (cell_pos hs hs' y) hv
    (.inl rfl) hun hbr hD
  have ex := shape_at hs hs' y
  have hQ' : Sight (fun j => (foldX s s' j, y j - y i)) col6 i Q := by
    have : lower (shape 6 1 0 (cexPos (spotX s s') y) i).2 (shape 6 1 0 (cexPos (spotX s s') y)) =
        fun j => (foldX s s' j, y j - y i) := by
      funext j; unfold lower; rw [ex, ex]
    rw [← this]; exact hQ
  have hg' : GridStep 1 6 Finset.univ Q (foldX s s' i) t := by
    have e1 : (shape 6 1 0 (cexPos (spotX s s') y) i).1 = foldX s s' i := by rw [ex]
    have hg : GridStep (m := 2) 1 6 (palette col6) Q (shape 6 1 0 (cexPos (spotX s s') y) i).1 t := hg
    rw [pal6, e1] at hg; exact hg
  rw [H Q t hQ' hg'] at e
  have e0 : fold 6 ((D 0 - 0) / 1) = fold 6 r := congrArg Prod.fst e
  have e1 : (D 1 - pt (spotX s s' i) (y i) 1) / 1 = h - y i := congrArg Prod.snd e
  rw [sub_zero, div_one] at e0
  rw [pt_one, div_one] at e1
  have hcD' : FCol 6 (cellOf i) (fold 6 (D 0)) := by rw [e0]; exact hc
  refine eq_pt ?_ (by linarith)
  rw [← unfold_fold (by norm_num) (cellOf i).isLt hcD', e0, unfold_fold (by norm_num) (cellOf i).isLt hc]

theorem uneven_of {x y : Fin 6 → ℝ} {i j : Fin 6} (h : y i ≠ y j) : ¬ Two.Uneven 6 (cexPos x y) := fun hu => by
  have := hu.1 i j
  simp only [cexPos, pt_one] at this
  exact h this

variable {a b : ℝ}

/-- Leader `2` looks. -/
theorem dest_2 (hs : Ok s) (hs' : Ok s') (h2 : s < 1 / 2) (hun : ¬ Two.Uneven 6 (cexPos (spotX s s') (hy a b 0)))
    {r h : ℝ} (g : Goes s a s' b r h) :
    worldDest 1 (cexPos (spotX s s') (hy a b 0) 2) (sees (spotX s s') (hy a b 0) 2) = pt (-(1 / 2) - r) h := by
  refine dest_of hs hs' h2 _ hun 2 ?_ fun Q t hQ hg => ?_
  · rw [fold_l (g.ok hs)]; exact cell_at (g.ok hs) hs' 2
  · have hQ' : Sight (fun j => (foldX 0 s' j, hy a b 0 j - a)) col6 2 Q := fun q => (hQ q).trans
      (exists_congr fun j => and_congr_right fun hj => by
        have e : foldX s s' j = foldX 0 s' j := by fin_cases j <;> first | rfl | exact absurd rfl hj
        show q = ((foldX s s' j, _), _) ↔ _
        rw [e]; rfl)
    have V := Undone.view_2 (mute_zero a) hs' (.inl rfl) hQ'
    have e : foldX s s' 2 = -1 * (5 / 2) + -1 * s := by show -(5 / 2) - s = _; ring
    rw [e] at hg
    rw [goes V hs g hg, fold_l (g.ok hs)]
    exact Prod.ext (by show -1 * (5 / 2) + -1 * r = -(5 / 2) - r; ring) rfl

/-- Leader `3` looks. -/
theorem dest_3 (hs : Ok s) (hs' : Ok s') (h2 : s < 1 / 2) (hun : ¬ Two.Uneven 6 (cexPos (spotX s s') (hy a b 0)))
    {r h : ℝ} (g : Goes s' b s a r h) :
    worldDest 1 (cexPos (spotX s s') (hy a b 0) 3) (sees (spotX s s') (hy a b 0) 3) = pt (1 / 2 + r) h := by
  refine dest_of hs hs' h2 _ hun 3 ?_ fun Q t hQ hg => ?_
  · rw [fold_r (g.ok hs')]; exact cell_at hs (g.ok hs') 3
  · have hQ' : Sight (fun j => (foldX s 0 j, hy a b 0 j - b)) col6 3 Q := fun q => (hQ q).trans
      (exists_congr fun j => and_congr_right fun hj => by
        have e : foldX s s' j = foldX s 0 j := by fin_cases j <;> first | rfl | exact absurd rfl hj
        show q = ((foldX s s' j, _), _) ↔ _
        rw [e]; rfl)
    have V := Undone.view_3 hs (mute_zero b) (.inl rfl) hQ'
    have e : foldX s s' 3 = 1 * (5 / 2) + 1 * s' := by show 5 / 2 + s' = _; ring
    rw [e] at hg
    rw [goes V hs' g hg, fold_r (g.ok hs')]
    exact Prod.ext (by show 1 * (5 / 2) + 1 * r = 5 / 2 + r; ring) rfl

/-- **A follower stays** while leader `2` is off its base column and no leader is far from its base. -/
theorem dest_foll (hs : In s) (h0 : s < 0) (hs' : In s') (y : Fin 6 → ℝ)
    (hun : ¬ Two.Uneven 6 (cexPos (spotX s s') y)) {i : Fin 6} (hi : IsFoll i) :
    worldDest 1 (cexPos (spotX s s') y i) (sees (spotX s s') y i) = cexPos (spotX s s') y i := by
  refine dest_of hs.ok hs'.ok (by linarith) _ hun i
    (by rw [fold_at hs.ok hs'.ok]; exact cell_at hs.ok hs'.ok i) fun Q t hQ hg => ?_
  rw [fold_at hs.ok hs'.ok, sub_self]
  have hu := foldX_foll hi s s'
  have hin : Inner 6 (foldX s s' i) := by rw [hu]; exact inner_of (baseX_foll hi).1
  -- a leader of the view is less than `1/6` off its base column
  have lead : ∀ q ∈ Q, ∀ b, Base 6 b → Wide q.1.1 b → |q.1.1 - b| < 1 / 6 := by
    intro q hq b hb hw
    obtain ⟨j, -, rfl⟩ := (hQ q).1 hq
    simp only at hw ⊢
    by_cases hj : IsFoll j
    · rw [foldX_foll hj] at hw
      exact absurd hw (inner_of (baseX_foll hj).1 b hb)
    · rcases lead_cases hj with rfl | rfl
      · obtain rfl := wide_unique (by norm_num) hb ((base_six _).2 (.inr rfl)) hw (Dodge.wide_l hs.ok)
        show |-(5 / 2) - s - -(5 / 2)| < 1 / 6
        rw [sub_sub_cancel_left, abs_neg, abs_of_nonpos hs.2]; linarith [hs.1]
      · obtain rfl := wide_unique (by norm_num) hb ((base_six _).2 (.inl rfl)) hw (Dodge.wide_r hs'.ok)
        show |5 / 2 + s' - 5 / 2| < 1 / 6
        rw [add_sub_cancel_left, abs_of_nonpos hs'.2]; linarith [hs'.1]
  have hT : tidy 6 Q = Q := tidy_eq fun q hq b hb hw => (lead q hq b hb hw).trans (by norm_num)
  rcases hg with ⟨-, hg⟩ | ⟨h, -⟩
  swap
  · exact absurd hin h
  unfold FollowerStep at hg
  rw [hT] at hg
  rcases hg with ⟨⟨t', b, hb, l, hl, hn, Ξ, k, hS, -⟩, -⟩ | ⟨-, ⟨-, h⟩ | ⟨h, -⟩⟩
  · have h1 := signal_far hb (by show OnCol 6 (foldX s s' i); rw [hu]; exact (baseX_foll hi).2) hS
    exact absurd (lead l hl b hb (wide_of_near hn)) (not_lt.2 h1)
  · exact h
  · refine absurd ⟨-(5 / 2), (base_six _).2 (.inr rfl), _, hQ.mem (j := 2) (Ne.symm hi.1), Dodge.wide_l hs.ok, ?_⟩ h
    show -(5 / 2) - s ≠ -(5 / 2)
    linarith

/-! ## Rule C on the level rows -/

theorem level_hy (i : Fin 6) : hy 0 0 0 i = 0 := by fin_cases i <;> rfl

theorem place_six (i : Fin 6) : Two.place 6 (-(5 / 2)) (5 / 2) (i : ℕ) = spotX 0 0 i := by
  unfold Two.place
  fin_cases i
  · show _ = (-(5 / 2) : ℝ); norm_num
  · show _ = (-(3 / 2) : ℝ); norm_num
  · show _ = (-(1 / 2) - 0 : ℝ); norm_num
  · show _ = (1 / 2 + 0 : ℝ); norm_num
  · show _ = (3 / 2 : ℝ); norm_num
  · show _ = (5 / 2 : ℝ); norm_num

/-- The level row, with the equidistant places as targets. -/
theorem row_at (hs : Ok s) (hs' : Ok s') : Two.OnRow (cexPos (spotX s s') (hy 0 0 0))
    (cexPos (spotX 0 0) (hy 0 0 0)) (-(5 / 2)) (5 / 2) (Equiv.refl _) := by
  have x0 : ∀ u v i, cexPos (spotX u v) (hy 0 0 0) i 0 = spotX u v i := fun u v i => pt_zero _ _
  have y0 : ∀ u v i, cexPos (spotX u v) (hy 0 0 0) i 1 = 0 := fun u v i => (pt_one _ _).trans (level_hy i)
  have o := in_zero.ok
  refine ⟨by norm_num, fun i j => by rw [y0, y0], fun i => by rw [y0, y0], fun i j hij => ?_, fun i => ?_,
    fun i hi => ?_, fun i hi => ?_⟩
  · have hij : i < j := hij
    rw [x0, x0, x0, x0]
    refine ⟨spotX_mono hs hs' hij, ?_, ?_, spotX_mono o o hij⟩
    · by_cases hj : j = 2
      · subst hj
        have : i = 0 ∨ i = 1 := by fin_cases i <;> first | exact .inl rfl | exact .inr rfl | exact absurd hij (by decide)
        rcases this with rfl | rfl
        · exact spotX_mono hs hs' (show (0 : Fin 6) < 2 by decide)
        · exact spotX_mono hs hs' (show (1 : Fin 6) < 2 by decide)
      · have e : spotX s s' j = spotX 0 s' j := by fin_cases j <;> first | rfl | exact absurd rfl hj
        have e' : i = 3 ∨ spotX 0 0 i = spotX 0 s' i := by
          fin_cases i <;> first | exact .inr rfl | exact .inl rfl
        rw [e]
        rcases e' with rfl | e'
        · have : j = 4 ∨ j = 5 := by fin_cases j <;> first | exact .inl rfl | exact .inr rfl | exact absurd hij (by decide)
          rcases this with rfl | rfl
          · exact spotX_mono o o (show (3 : Fin 6) < 4 by decide)
          · exact spotX_mono o o (show (3 : Fin 6) < 5 by decide)
        · rw [e']; exact spotX_mono o hs' hij
    · by_cases hj : j = 3
      · subst hj
        have e : spotX s s' i = spotX s 0 i := by
          fin_cases i <;> first | rfl | exact absurd hij (by decide)
        rw [e]; exact spotX_mono hs o hij
      · by_cases hj2 : j = 2
        · subst hj2
          have : i = 0 ∨ i = 1 := by
            fin_cases i <;> first | exact .inl rfl | exact .inr rfl | exact absurd hij (by decide)
          rcases this with rfl | rfl
          · exact spotX_mono o o (show (0 : Fin 6) < 2 by decide)
          · exact spotX_mono o o (show (1 : Fin 6) < 2 by decide)
        · have e : spotX 0 0 j = spotX s s' j := by
            fin_cases j <;> first | rfl | exact absurd rfl hj | exact absurd rfl hj2
          rw [e]; exact spotX_mono hs hs' hij
  · have e : cexPos (spotX 0 0) (hy 0 0 0) i 0 = Two.place 6 (-(5 / 2)) (5 / 2) ((Equiv.refl (Fin 6)) i : Fin 6) := by
      rw [x0]; exact (place_six i).symm
    rw [e]
    rcases le_total (cexPos (spotX s s') (hy 0 0 0) i 0)
      (Two.place 6 (-(5 / 2)) (5 / 2) ((Equiv.refl (Fin 6)) i : Fin 6)) with h | h
    · exact .inl ⟨h, le_rfl⟩
    · exact .inr ⟨le_rfl, h⟩
  · obtain rfl : i = 0 := Fin.ext hi
    rw [x0]; rfl
  · obtain rfl : i = 5 := Fin.ext hi
    rw [x0]; rfl

/-- With both leaders on their base columns the row is equidistant. -/
theorem even_row : ¬ Two.Uneven 6 (cexPos (spotX 0 0) (hy a b 0)) := fun hu => by
  refine hu.2 ⟨1, 0, one_pos, fun i hi => ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (⟨i, hi⟩ : Fin 6)), ?_⟩⟩
  rw [sub_zero, div_one, half_six]
  show pt (spotX 0 0 ⟨i, hi⟩) _ 0 = _
  rw [pt_zero, ← place_six]
  unfold Two.place; push_cast; ring

/-- **Rule C on the accidental level row** sends a robot home, also a leader that is outside. -/
theorem dest_level (hs : Ok s) (hs' : Ok s') (h0 : s ≠ 0 ∨ s' ≠ 0) (i : Fin 6)
    (hi : ∀ j, j ≠ i → 0 < (spotX s s' j - spotX s s' i) * (spotX s s' j - spotX 0 0 i)) :
    worldDest 1 (cexPos (spotX s s') (hy 0 0 0) i) (sees (spotX s s') (hy 0 0 0) i) = pt (spotX 0 0 i) 0 := by
  obtain ⟨hv, hD⟩ := dest_spec hs hs' (hy 0 0 0) i
  generalize worldDest 1 (cexPos (spotX s s') (hy 0 0 0) i) (sees (spotX s s') (hy 0 0 0) i) = D at hD
  have x0 : ∀ j, cexPos (spotX s s') (hy 0 0 0) j 0 = spotX s s' j := fun j => pt_zero _ _
  have hx : Function.Injective fun j => cexPos (spotX s s') (hy 0 0 0) j 0 := fun j k h =>
    (spotX_mono hs hs').injective (by simpa only [x0] using h)
  have hrow := row_at hs hs'
  have hu : Two.Uneven 6 (cexPos (spotX s s') (hy 0 0 0)) := by
    refine ⟨hrow.row, fun ⟨α, c, hE⟩ => ?_⟩
    have e := hrow.equi_idle (by norm_num) hE
    have e2 : (-(1 / 2) - 0 : ℝ) = -(1 / 2) - s := by
      have h : spotX 0 0 2 = spotX s s' 2 := by
        have := congrArg (fun p : Fin 6 → P => p 2 0) e
        simpa only [cexPos, pt_zero] using this
      exact h
    have e3 : (1 / 2 + 0 : ℝ) = 1 / 2 + s' := by
      have h : spotX 0 0 3 = spotX s s' 3 := by
        have := congrArg (fun p : Fin 6 → P => p 3 0) e
        simpa only [cexPos, pt_zero] using this
      exact h
    rcases h0 with h0 | h0
    · exact h0 (by linarith)
    · exact h0 (by linarith)
  rcases rule_cases (by norm_num) hv two_colours hx hD with ⟨-, d1, p, hp, q, hq, hpq, z, hz, hD0⟩ | ⟨h, -⟩
  swap
  · exact absurd hu h
  rw [hv.pos_eq] at hp hq hpq hz
  obtain rfl := hrow.spot (by norm_num) hpq hp hq hz
  have pl : Two.place 6 (-(5 / 2)) (5 / 2) ((Equiv.refl (Fin 6)) i : Fin 6) = spotX 0 0 i := place_six i
  rw [pl] at hD0
  refine eq_pt ?_ (d1.trans ((pt_one _ _).trans (level_hy i)))
  rcases hD0 with ⟨⟨q', hq', hle⟩, -⟩ | ⟨-, e⟩
  swap
  · exact e
  exfalso
  obtain ⟨j, hj, rfl⟩ := (hv.mem _).1 hq'
  simp only [x0] at hle
  exact absurd (hi j hj) (not_lt.2 hle)

theorem home_2 : worldDest 1 (cexPos (spotX (2 / 5) 0) (hy 0 0 0) 2) (sees (spotX (2 / 5) 0) (hy 0 0 0) 2) =
    pt (-(1 / 2) - 0) 0 := by
  refine dest_level out_ok in_zero.ok (.inl (by norm_num)) 2 fun j hj => ?_
  show 0 < (spotX (2 / 5) 0 j - (-(1 / 2) - 2 / 5)) * (spotX (2 / 5) 0 j - (-(1 / 2) - 0))
  fin_cases j
  · show (0 : ℝ) < (-(5 / 2) - _) * (-(5 / 2) - _); norm_num
  · show (0 : ℝ) < (-(3 / 2) - _) * (-(3 / 2) - _); norm_num
  · exact absurd rfl hj
  · show (0 : ℝ) < (1 / 2 + 0 - _) * (1 / 2 + 0 - _); norm_num
  · show (0 : ℝ) < (3 / 2 - _) * (3 / 2 - _); norm_num
  · show (0 : ℝ) < (5 / 2 - _) * (5 / 2 - _); norm_num

theorem home_3 : worldDest 1 (cexPos (spotX 0 (2 / 5)) (hy 0 0 0) 3) (sees (spotX 0 (2 / 5)) (hy 0 0 0) 3) =
    pt (1 / 2 + 0) 0 := by
  refine dest_level in_zero.ok out_ok (.inr (by norm_num)) 3 fun j hj => ?_
  show 0 < (spotX 0 (2 / 5) j - (1 / 2 + 2 / 5)) * (spotX 0 (2 / 5) j - (1 / 2 + 0))
  fin_cases j
  · show (0 : ℝ) < (-(5 / 2) - _) * (-(5 / 2) - _); norm_num
  · show (0 : ℝ) < (-(3 / 2) - _) * (-(3 / 2) - _); norm_num
  · show (0 : ℝ) < (-(1 / 2) - 0 - _) * (-(1 / 2) - 0 - _); norm_num
  · exact absurd rfl hj
  · show (0 : ℝ) < (3 / 2 - _) * (3 / 2 - _); norm_num
  · show (0 : ℝ) < (5 / 2 - _) * (5 / 2 - _); norm_num

/-! ## The states of the run -/

/-- The states of the run.  The followers are at the height `0`, and nobody is higher.  The robots are not level, or a
robot has a target of another height, or leader `3` is at its base with a target outside.  And a leader is at `2/5`, or
one has a place or a target of height `-4`, or leader `3` has its target outside. -/
def Held (x y : Fin 6 → ℝ) (t : Fin 6 → Option P) : Prop :=
  ∃ s s', Ok s ∧ Ok s' ∧ x = spotX s s' ∧ (∀ i, IsFoll i → y i = 0) ∧ (∀ i, y i ≤ 0) ∧
    ((∃ i j, y i ≠ y j) ∨ (∃ i a b, t i = some (pt a b) ∧ b ≠ y i) ∨
      (s' = 0 ∧ ∃ h, t 3 = some (pt (1 / 2 + 2 / 5) h))) ∧
    (s = 2 / 5 ∨ s' = 2 / 5 ∨ (∃ j, ¬ IsFoll j ∧ (y j = -4 ∨ ∃ c, t j = some (pt c (-4)))) ∨
      ∃ h, t 3 = some (pt (1 / 2 + 2 / 5) h))

theorem foll_hy (a b : ℝ) (i : Fin 6) (hi : IsFoll i) : hy a b 0 i = 0 := by
  obtain ⟨h1, h3⟩ := hi
  fin_cases i <;> first | rfl | exact absurd rfl h1 | exact absurd rfl h3

theorem low_hy (ha : a ≤ 0) (hb : b ≤ 0) (i : Fin 6) : hy a b 0 i ≤ 0 := by
  fin_cases i <;> first | exact le_rfl | exact ha | exact hb

theorem Held.aim {x y : Fin 6 → ℝ} {t : Fin 6 → Option P} (h : Held x y t) {i : Fin 6} (hi : t i = none)
    (q : P) : Held x y (Function.update t i (some q)) := by
  have keep : ∀ {j z}, t j = some z → Function.update t i (some q) j = some z := fun {j z} hj => by
    rw [Function.update_of_ne, hj]
    rintro rfl
    rw [hi] at hj; cases hj
  obtain ⟨s, s', h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨s, s', h1, h2, h3, h4, h5, ?_, ?_⟩
  · rcases h6 with h | ⟨j, a, b, hj, hb⟩ | ⟨h, c, hc⟩
    · exact .inl h
    · exact .inr (.inl ⟨j, a, b, keep hj, hb⟩)
    · exact .inr (.inr ⟨h, c, keep hc⟩)
  · rcases h7 with h | h | ⟨j, hj, h | ⟨c, h⟩⟩ | ⟨c, h⟩
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl ⟨j, hj, .inl h⟩))
    · exact .inr (.inr (.inl ⟨j, hj, .inr ⟨c, keep h⟩⟩))
    · exact .inr (.inr (.inr ⟨c, keep h⟩))

/-- Leader `2` is at the height `-4`. -/
theorem held_low (hs : Ok s) (hs' : Ok s') (t : Fin 6 → Option P) : Held (spotX s s') (hy (-4) 0 0) t :=
  ⟨s, s', hs, hs', rfl, foll_hy _ _, low_hy (by norm_num) le_rfl, .inl ⟨2, 0, by show (-4 : ℝ) ≠ 0; norm_num⟩,
    .inr (.inr (.inl ⟨2, fun h => h.1 rfl, .inl rfl⟩))⟩

/-- All robots are level, and leader `3` has its target outside. -/
theorem held_out (hs : Ok s) {v : Option P} {h : ℝ} :
    Held (spotX s 0) (hy 0 0 0) (pd v (some (pt (1 / 2 + 2 / 5) h))) :=
  ⟨s, 0, hs, in_zero.ok, rfl, foll_hy _ _, low_hy le_rfl le_rfl, .inr (.inr ⟨rfl, h, rfl⟩), .inr (.inr (.inr ⟨h, rfl⟩))⟩

/-- All robots are level, leader `3` is outside and leader `2` has a lower target. -/
theorem held_row (hs : Ok s) {w : Option P} {c h : ℝ} (hh : h ≠ 0) :
    Held (spotX s (2 / 5)) (hy 0 0 0) (pd (some (pt c h)) w) :=
  ⟨s, 2 / 5, hs, out_ok, rfl, foll_hy _ _, low_hy le_rfl le_rfl, .inr (.inl ⟨2, c, h, rfl, hh⟩), .inr (.inl rfl)⟩

theorem held_dip (hs : Ok s) (hs' : Ok s') {t : Fin 6 → Option P} (h : s' = 2 / 5 ∨ ∃ c, t 2 = some (pt c (-4))) :
    Held (spotX s s') (hy (-dip) 0 0) t :=
  ⟨s, s', hs, hs', rfl, foll_hy _ _, low_hy (by linarith [dip_pos]) le_rfl,
    .inl ⟨2, 0, by show -dip ≠ 0; linarith [dip_pos]⟩,
    h.elim (fun h => .inr (.inl h)) fun h => .inr (.inr (.inl ⟨2, fun h => h.1 rfl, .inr h⟩))⟩

/-! ## The round -/

/-- The states that can be reached, for the fifth revision and this world. -/
abbrev Go := Six.Go program world_wf Held

section moves

variable {K : ℕ} {L M : Finset (Fin 6)} {x y : Fin 6 → ℝ} {t t' : Fin 6 → Option P}

/-- `Six.Go.look`, with the destination as a rule in the plane. -/
theorem look (h : Go K L M x y t) (hc : Held x y t) (i : Fin 6) (hi : t i = none) (τ : ℝ) {D q : P}
    (hD : worldDest 1 (cexPos x y i) (sees x y i) = D)
    (hq : q = D ∧ τ = 1 ∨ 0 ≤ τ ∧ τ < 1 ∧ 1 / 8 ≤ τ * dist (cexPos x y i) D ∧
      q = cexPos x y i + τ • (D - cexPos x y i))
    (ht : t' = Function.update t i (some q)) : Go K (insert i L) M x y t' := by
  have hl := program_look (1 / 8) (stopAdv τ) (fun j => (cexPos x y j, col6 j)) i (stopAdv_ok (1 / 8) τ)
  have hR : ((stopAdv τ).frames i).R 0 0 = 1 := by simp [stopAdv, compassFrame]
  rw [hR] at hl
  exact Six.Go.look h hc i hi τ (hl.trans hD) hq ht

theorem stay (h : Go K L M x y t) (hc : Held x y t) (i : Fin 6) (hi : t i = none)
    (hD : worldDest 1 (cexPos x y i) (sees x y i) = cexPos x y i) : Go K (insert i L) (insert i M) x y t := by
  have hl := program_look (1 / 8) (stopAdv 1) (fun j => (cexPos x y j, col6 j)) i (stopAdv_ok (1 / 8) 1)
  have hR : ((stopAdv 1).frames i).R 0 0 = 1 := by simp [stopAdv, compassFrame]
  rw [hR] at hl
  exact Six.Go.stay h hc i hi (hc.aim hi) (hl.trans hD)

end moves

/-- The state at the beginning of a round. -/
def Round (K : ℕ) : Prop := Go K ∅ ∅ (spotX (-(1 / 8)) 0) (hy (-4) 0 0) (pd none none)

theorem round_zero : Round 0 := by
  have e : pd none none = fun _ => none := by funext j; fin_cases j <;> rfl
  unfold Round
  rw [e]
  exact Six.Go.start program world_wf Held

/-- **One round** is one epoch, and it ends in the state in which it begins. -/
theorem Round.next {K : ℕ} (h : Round K) : Round (K + 1) := by
  have o1 := in_eighth.ok
  have o0 := in_zero.ok
  have o2 := out_ok
  have n8 : (-(1 / 8) : ℝ) < 0 := by norm_num
  have hd := dip_pos
  have hd1 : dip < 1 := by have := three_lt; unfold dip; linarith
  have u4 : ∀ {x}, ¬ Two.Uneven 6 (cexPos x (hy (-4) 0 0)) := uneven_of (i := 2) (j := 0) (by show (-4 : ℝ) ≠ 0; norm_num)
  have ud : ∀ {x}, ¬ Two.Uneven 6 (cexPos x (hy (-dip) 0 0)) :=
    uneven_of (i := 2) (j := 0) (by show -dip ≠ 0; linarith)
  -- the followers look and stay
  have c0 := held_low o1 o0 (pd none none)
  have h := stay h c0 0 rfl (dest_foll in_eighth n8 in_zero _ u4 ⟨by decide, by decide⟩)
  have h := stay h c0 1 rfl (dest_foll in_eighth n8 in_zero _ u4 ⟨by decide, by decide⟩)
  have h := stay h c0 4 rfl (dest_foll in_eighth n8 in_zero _ u4 ⟨by decide, by decide⟩)
  have h := stay h c0 5 rfl (dest_foll in_eighth n8 in_zero _ u4 ⟨by decide, by decide⟩)
  -- 1. leader `2` goes out, low
  have h := look h c0 2 rfl 1 (dest_2 o1 o0 (by norm_num) u4 (.out n8 rfl rfl)) (.inl ⟨rfl, rfl⟩) (aim_2 ..)
  have h := h.arrive (held_low o1 o0 _) 2 _ _ rfl (out_2 _ _ (2 / 5)) (set_2 ..) (aim_2 _ _ none) rfl
  -- 2. leader `3` gets its target outside, at its own height
  have h := look h (held_low o2 o0 _) 3 rfl 1 (dest_3 o2 o0 (by norm_num) u4 (.leave rfl (by norm_num)))
    (.inl ⟨rfl, rfl⟩) (aim_3 ..)
  -- 3. leader `2` climbs and is stopped level with all others
  have h := look h (held_low o2 o0 _) 2 rfl (4 / 5) (dest_2 o2 o0 (by norm_num) u4 (.climb rfl rfl rfl))
    (stop_up (u := -4) (v := 0) (by norm_num) (by norm_num) (by norm_num) (by
      rw [abs_of_neg (by norm_num)]; norm_num)) (aim_2 ..)
  have h := h.arrive (held_low o2 o0 _) 2 _ _ rfl (out_2 _ _ (2 / 5)) (set_2 ..) (aim_2 _ _ none) rfl
  -- 4. rule C sends leader `2` home; there it goes to its signal point and is stopped at `M`
  have h := look h (held_out o2) 2 rfl 1 home_2 (.inl ⟨rfl, rfl⟩) (aim_2 ..)
  have h := h.arrive (held_out o2) 2 _ _ rfl (out_2 _ _ 0) (set_2 ..) (aim_2 _ _ none) rfl
  have h := look h (held_out o0) 2 rfl (√3 / 4) (dest_2 o0 o0 (by norm_num) even_row (.signal rfl rfl rfl rfl))
    stop_sig2 (aim_2 ..)
  -- 5. leader `3` arrives outside, and rule C sends it home
  have h := h.arrive (held_out o0) 3 _ _ rfl (out_3 _ _ (2 / 5)) (set_3 ..) (aim_3 _ _ none) rfl
  have r2 : ∀ {w c}, Held (spotX 0 (2 / 5)) (hy 0 0 0) (pd (some (pt c (-dip))) w) := held_row o0 (by linarith)
  have h := look h r2 3 rfl 1 home_3 (.inl ⟨rfl, rfl⟩) (aim_3 ..)
  -- 6. leader `2` arrives at `M`, sees leader `3` outside and goes down
  have h := h.arrive r2 2 _ _ rfl (out_2 _ _ (-(1 / 8))) (set_2 ..) (aim_2 _ _ none) rfl
  have h := look h (held_dip o1 o2 (.inl rfl)) 2 rfl 1
    (dest_2 o1 o2 (by norm_num) ud (.sink n8 (by linarith) (by norm_num))) (.inl ⟨rfl, rfl⟩) (aim_2 ..)
  -- 7. both arrive
  have h := h.arrive (held_dip o1 o2 (.inl rfl)) 3 _ _ rfl (out_3 _ _ 0) (set_3 ..) (aim_3 _ _ none) rfl
  have h := h.arrive (held_dip o1 o0 (.inr ⟨_, rfl⟩)) 2 _ _ rfl (out_2 _ _ (-(1 / 8))) (set_2 ..) (aim_2 _ _ none) rfl
  have key : ∀ {L M}, M = Finset.univ →
      Go K L M (spotX (-(1 / 8)) 0) (hy (-4) 0 0) (pd none none) → Round (K + 1) := by
    rintro L M rfl h
    exact Six.Occ.epoch h
  refine key ?_ h
  decide

theorem round_all : ∀ K : ℕ, Round K
  | 0 => round_zero
  | K + 1 => (round_all K).next

/-- The event runs of the fifth revision on this world. -/
abbrev Run := Six.Run program world_wf

/-- **For every number of epochs there is an admitted run in which every state is one of `Held`.** -/
theorem bad_run (K : ℕ) :
    ∃ r : Run, EAdmitted (axesAt (1 / 8)) (Six.wd world_wf).1 r ∧ ∃ N, r.EpochsBetween K 0 N ∧
      (∀ u ≤ N, Six.Has Held (r.state u)) ∧ r.posAt N = cexPos (spotX (-(1 / 8)) 0) (hy (-4) 0 0) := by
  obtain ⟨r, hr, N, hE, hb, e⟩ :=
    Six.Occ.admitted (round_all K) (Six.has_of (held_low in_eighth.ok in_zero.ok (pd none none)))
  exact ⟨r, hr, N, hE, hb, congrArg (fun s : CexState (1 / 8) => fun i => (s.conf i).1.1) e⟩

/-! ## What these states exclude -/

section exclude

variable {S : CexState (1 / 8)}

theorem aim_eq {t : Fin 6 → Option P} (hm : ∀ i z, t i = some z → S.phase i = .moving z) {i : Fin 6} {z : P}
    (h : t i = some z) : Two.aimBy program S i = z := by
  unfold Two.aimBy; rw [hm i z h]

/-- **Such a state is not clean.** -/
theorem not_clean (h : Six.Has Held S) :
    ¬ Clean 1 0 (fun i => (S.conf i).1.1) (Two.aimBy program S) col6 := by
  obtain ⟨x, y, t, ⟨s, s', hs, hs', rfl, y0, -, -, hw⟩, hp, hm⟩ := h
  obtain hp : (fun i => (S.conf i).1.1) = cexPos (spotX s s') y := funext hp
  rw [hp]
  have ex := shape_at hs hs' y
  rintro ⟨⟨-, hN, Ξ, hSF⟩, -⟩
  have l2 : Leads (shape 6 1 0 (cexPos (spotX s s') y)) (-(5 / 2)) 2 :=
    ⟨(base_six _).2 (.inr rfl), by rw [ex]; exact Dodge.wide_l hs⟩
  have l3 : Leads (shape 6 1 0 (cexPos (spotX s s') y)) (5 / 2) 3 :=
    ⟨(base_six _).2 (.inl rfl), by rw [ex]; exact Dodge.wide_r hs'⟩
  have ff : ∀ {i}, IsFoll i → Foll 6 (shape 6 1 0 (cexPos (spotX s s') y) i).1 := fun hi => by
    rw [ex]; show Foll 6 (foldX s s' _); rw [foldX_foll hi]; exact (inner_of (baseX_foll hi).1).foll
  have i1 : IsFoll 1 := ⟨by decide, by decide⟩
  have i5 : IsFoll 5 := ⟨by decide, by decide⟩
  have z1 : (shape 6 1 0 (cexPos (spotX s s') y) 1).2 = 0 := by rw [ex]; exact y0 1 i1
  have z5 : (shape 6 1 0 (cexPos (spotX s s') y) 5).2 = 0 := by rw [ex]; exact y0 5 i5
  rcases hSF with hS | hF
  swap
  · have h0 := abs_le.1 (hF.foll 5 (ff i5)).2.1
    have h1 := abs_le.1 (hF.foll 1 (ff i1)).2.1
    unfold gap at h0 h1
    rw [z5, row_5] at h0
    rw [z1, row_1] at h1
    linarith [h0.1, h0.2, h1.1, h1.2]
  have hΞ : 0 ≤ Ξ := by
    have h0 := (hS.foll 1 (ff i1)).2
    rw [z1, row_1] at h0
    rcases h0 with ⟨-, h0 | h0⟩ | ⟨-, -, h2, -⟩ <;> linarith
  -- a point on a ray is at most `1/3` below `Ξ` and at most `1/3` from the base column
  have ray : ∀ {b v β : ℝ} {k : ℕ}, 0 ≤ β → β ≤ 1 →
      (onWay b Ξ (sig 6 (palette col6).card b Ξ v k) β).2 ≠ -4 ∧
        (onWay b Ξ (sig 6 (palette col6).card b Ξ v k) β).1 ≠ b + 2 / 5 := by
    intro b v β k h0 h1
    constructor
    · intro h
      have h : Ξ + β * (Ξ - Real.sin (ang 6 (palette col6).card b v k) / 3 - Ξ) = -4 := h
      have := Real.sin_le_one (ang 6 (palette col6).card b v k)
      nlinarith
    · intro h
      have h : b + β * (b + Real.sign (v - b) * (Real.cos (ang 6 (palette col6).card b v k) / 3) - b) = b + 2 / 5 := h
      have c1 := Real.cos_le_one (ang 6 (palette col6).card b v k)
      have c2 := Real.neg_one_le_cos (ang 6 (palette col6).card b v k)
      rcases Real.sign_apply_eq (v - b) with e | e | e <;> rw [e] at h <;> nlinarith
  have aim : ∀ {i c h}, t i = some (pt c h) →
      shape 6 1 0 (Two.aimBy program S) i = (fold 6 c, h) := fun {i c h} hi => by
    show (fold 6 ((Two.aimBy program S i 0 - 0) / 1), (Two.aimBy program S i 1 - 0) / 1) = _
    rw [aim_eq hm hi, pt_zero, pt_one, sub_zero, div_one, sub_zero, div_one]
  rcases hw with rfl | rfl | ⟨j, hj, hw⟩ | ⟨h, hw⟩
  · have := hN _ 2 l2
    rw [ex] at this
    have := (abs_lt.1 this).1
    change -(1 / 3) < -(5 / 2) - 2 / 5 - -(5 / 2) at this
    norm_num at this
  · have := hN _ 3 l3
    rw [ex] at this
    have := (abs_lt.1 this).2
    change 5 / 2 + 2 / 5 - 5 / 2 < 1 / 3 at this
    norm_num at this
  · obtain ⟨b₀, hl⟩ : ∃ b₀, Leads (shape 6 1 0 (cexPos (spotX s s') y)) b₀ j := by
      rcases lead_cases hj with rfl | rfl
      · exact ⟨_, l2⟩
      · exact ⟨_, l3⟩
    obtain ⟨f, -, -, β, β', h0, h1, h0', h1', e1, e2, -⟩ := hS.lead b₀ j hl
    rcases hw with hw | ⟨c, hw⟩
    · refine (ray h0 h1).1 ((congrArg Prod.snd e1).symm.trans ?_)
      rw [ex]; exact hw
    · refine (ray h0' h1').1 ((congrArg Prod.snd e2).symm.trans ?_)
      rw [aim hw]
  · obtain ⟨f, -, -, β, β', h0, h1, h0', h1', e1, e2, -⟩ := hS.lead _ 3 l3
    refine (ray h0' h1').2 ((congrArg Prod.fst e2).symm.trans ?_)
    rw [aim hw]; exact fold_r out_ok

/-- **Such a state is no level row.** -/
theorem not_row (h : Six.Has Held S) : ¬ RowPhase (fun i => (S.conf i).1.1) (Two.aimBy program S) := by
  obtain ⟨x, y, t, ⟨s, s', hs, hs', rfl, -, -, hw, -⟩, hp, hm⟩ := h
  rintro ⟨L, R, k, hr⟩
  rcases hw with ⟨i, j, hij⟩ | ⟨i, a, b, hi, hb⟩ | ⟨rfl, h, hi⟩
  · have := hr.row i j
    simp only [hp, cexPos, pt_one] at this
    exact hij this
  · have := hr.flat i
    simp only [aim_eq hm hi, hp, cexPos, pt_one] at this
    exact hb this
  · have hp' : (fun i => (S.conf i).1.1) = cexPos (spotX s 0) y := funext hp
    rw [hp'] at hr
    have x0 : ∀ i, cexPos (spotX s 0) y i 0 = spotX s 0 i := fun i => pt_zero _ _
    have hk : StrictMono k := fun i j hij => (hr.lt_iff i j).1 (by
      rw [x0, x0]; exact spotX_mono hs in_zero.ok hij)
    have e : (k : Fin 6 → Fin 6) = id :=
      (hk.range_inj_of_wellFoundedLT strictMono_id).1 (by rw [k.surjective.range_eq, Set.range_id])
    have k0 : ∀ i, k i = i := fun i => congrFun e i
    have eL := hr.left 0 (by rw [k0]; rfl)
    have eR := hr.right 5 (by rw [k0]; rfl)
    rw [x0] at eL eR
    have eL : (-(5 / 2) : ℝ) = L := eL
    have eR : (5 / 2 : ℝ) = R := eR
    have h3 := hr.way 3
    simp only [x0, aim_eq hm hi, pt_zero, k0] at h3
    rw [← eL, ← eR, place_six 3] at h3
    change ((1 / 2 + 0 : ℝ) ≤ 1 / 2 + 2 / 5 ∧ (1 / 2 + 2 / 5 : ℝ) ≤ 1 / 2 + 0) ∨
      ((1 / 2 + 0 : ℝ) ≤ 1 / 2 + 2 / 5 ∧ (1 / 2 + 2 / 5 : ℝ) ≤ 1 / 2 + 0) at h3
    rcases h3 with h3 | h3 <;> linarith [h3.2]

/-- **In such a state no break has begun for good**: no leader is above the followers. -/
theorem not_committed (h : Six.Has Held S) (g : Fin 6 → P) : ¬ Committed 1 0 (fun i => (S.conf i).1.1) g := by
  obtain ⟨x, y, t, ⟨s, s', hs, hs', rfl, y0, y1, -⟩, hp, -⟩ := h
  obtain hp : (fun i => (S.conf i).1.1) = cexPos (spotX s s') y := funext hp
  rw [hp]
  rintro ⟨⟨b, l, -, -, h⟩, -⟩
  have i1 : IsFoll 1 := ⟨by decide, by decide⟩
  have h1 := (h 1 (by rw [shape_at hs hs']; show Inner 6 (foldX s s' 1); rw [foldX_foll i1]; exact inner_of (baseX_foll i1).1)).1
  rw [shape_at hs hs', shape_at hs hs'] at h1
  have h1 : y 1 < y l := h1
  rw [y0 1 i1] at h1
  exact absurd h1 (not_lt.2 (y1 l))

end exclude

end Tandem

/-- **`StartCommits` is false**: from a start that is a frame, with no move left, the run need not come to a clean state,
a level row or a break for good in any number of epochs. -/
theorem not_start_commits : ¬ StartCommits := by
  rintro ⟨C, h⟩
  obtain ⟨r, hr, N, hE, hb, -⟩ := Tandem.bad_run (C * epochs (1 / 8) (Six.wd Tandem.world_wf).1)
  obtain ⟨u, hu, (h | h) | h⟩ := h (1 / 8) (by norm_num) (Six.wd Tandem.world_wf) (by show 5 ≤ 6; norm_num)
    Dodge.two_colours r hr 1 0 (Dodge.frame_at Dodge.in_eighth.ok Dodge.in_zero.ok _) N hE
  · exact Tandem.not_clean (hb u hu) h
  · exact Tandem.not_row (hb u hu) h
  · exact Tandem.not_committed (hb u hu) _ h

/-- `P7_main` is false: no bound `O(epochs)` holds for the fifth revision. -/
theorem not_P7_main : ¬ P7_main := by
  rintro ⟨C, h⟩
  obtain ⟨r, hr, N, hE, -, hy⟩ := Tandem.bad_run (C * epochs (1 / 8) (Six.wd Tandem.world_wf).1)
  obtain ⟨a, ha, -, _, R, hR, -, hin⟩ := (h (1 / 8) (by norm_num) (Six.wd Tandem.world_wf)).2 r hr N hE
  -- the robots `1`, `2` and `4` have the colour `1`, so they are on one line
  obtain ⟨b, hR⟩ := hR (1 : Fin 2)
  have on : ∀ i : Fin 6, col6 i = 1 → a 0 * r.posAt N i 0 + a 1 * r.posAt N i 1 = b := by
    intro i hi
    have h1 : r.posAt N i ∈ R (col6 i) := hin i
    rw [hi, hR] at h1
    exact h1
  have h1 := on 1 rfl
  have h2 := on 2 rfl
  have h4 := on 4 rfl
  rw [hy] at h1 h2 h4
  simp only [cexPos, pt_zero, pt_one] at h1 h2 h4
  change a 0 * (-(3 / 2)) + a 1 * 0 = _ at h1
  change a 0 * (-(1 / 2) - -(1 / 8)) + a 1 * (-4) = _ at h2
  change a 0 * (3 / 2) + a 1 * 0 = _ at h4
  have a0 : a 0 = 0 := by linarith
  have a1 : a 1 = 0 := by rw [a0] at h1 h2; linarith
  exact ha (funext fun k => by fin_cases k <;> assumption)

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five

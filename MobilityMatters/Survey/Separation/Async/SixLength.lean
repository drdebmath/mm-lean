module

public import MobilityMatters.Survey.Separation.Async.SixQuiet

@[expose] public section

/-!
# Sixth revision for `separation/async`: `StartLength` and `StartCommits6` are false

Hub task 7102.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored Robots", Theorem 2
with its algorithm and proof, pp. 186-189.  **The program is our own revised (sixth) program**
(`Async/RevisedSix.lean`, task 7047), never the algorithm as printed: nothing here says that the paper is wrong.  No survey
row is booked.

| source | Lean | status |
|---|---|---|
| ours: one admitted (so fair) run from an idle frame whose start is never over and in which no leader ever looks in a sound view | `Endless.endless_run` | PROVED, `n = 6`, three colours, `δ = 1/8`, no hypothesis |
| ours, on p. 189: the start is over in time, if every leader has at most `6 n + 20` returns | `not_startLength : ¬ StartLength` | REFUTED: the negation is PROVED, no hypothesis |
| ours, on p. 189: the start is over in time | `not_startCommits6 : ¬ StartCommits6` | REFUTED: the negation is PROVED, no hypothesis |
| ours: a stretch without an unsound *Look* of any leader is short | `SoundEnds` in `Async/SixRun.lean` | STATED ONLY, not decided |

## The run

It is the run of `Async/SixQuiet.lean` (task 7111; the world and the destinations are those of `Async/SixCommit.lean`, task
7103), with its rounds repeated for ever.  `bad_quiet_run` gives one run for each number of epochs and says nothing about
the time after the last of them, nor about the leader `2`.  Here it is one run for all times.  New are three facts.

* The start is over at no time (`Quiet`, first part).
* **No leader ever looks in a sound view** (`Quiet`, second part).  The first *Look* of the leader `3` is in the start,
  which is unsound for every own colour (`start_noSound`); at every later *Look* of a leader some leader is `κ + 1` below
  the follower `4`, and such places are sound for no colours (`noSound_low`).
* So no leader has a single *return*, and the bound `6 n + 20` in `StartLength` holds with `0`.

In every round each robot completes a cycle (`next_round`), so the run is fair (`forever`).

`start_length_of` in `Async/SixRun.lean` stays true, but `QuietEnds`, one of its two hypotheses, is false (`not_quietEnds`).
The drifting run of `Async/SixServiceRefuted.lean` is a different one: by its description
there the leaders signal, in sound views, and break again in every round, so its returns are not bounded and it does not
refute `StartLength` (this comparison is not formalised).

The random search of this task (`Async/SixRun.lean`, "Tests") did not find this run.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Length

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

namespace Endless

/-- The places of `S` are sound for no own colour of the robot `l`. -/
def NoSound (l : Fin 6) (S : Chain.CState) : Prop :=
  ¬ ∃ a ∈ palette Caller.colW, Sound 6 (palette Caller.colW)
    (Finset.univ.image fun i => (shape 6 1 0 (Chain.plcOf S) i, if i = l then a else Caller.colW i))

theorem noSound_low {s s' a z z' : ℝ} {t : Fin 6 → Option P} {l : Fin 6} (hs : Dodge.Ok s) (hs' : Dodge.Ok s')
    (hlow : z ≤ -2 ∨ z' ≤ -2) : NoSound l (Chain.stW (Dodge.spotX s s') (Chain.hh a z z') t) := by
  rintro ⟨c, -, hS⟩
  exact no_sound_low hs hs' hlow (fun i => if i = l then c else Caller.colW i) hS

/-- **The start is unsound for the leader `3`**, whatever its colour. -/
theorem start_noSound {t : Fin 6 → Option P} :
    NoSound 3 (Chain.stW (Dodge.spotX 0 0) (Chain.hh (1 / 4) 1 0) t) := by
  rintro ⟨c, -, hS⟩
  rw [Caller.pal_univ] at hS
  let Q : GridView 3 := (Finset.univ.erase (3 : Fin 6)).image fun j => ((Dodge.foldX 0 0 j, Chain.hh (1 / 4) 1 0 j - 0), Caller.colW j)
  have hQ : Sight (fun j => (Dodge.foldX 0 0 j, Chain.hh (1 / 4) 1 0 j - 0)) Caller.colW 3 Q := by
    intro q
    simp only [Q, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun ⟨a, h1, h2⟩ => ⟨a, h1, h2.symm⟩, fun ⟨a, h1, h2⟩ => ⟨a, h1, h2.symm⟩⟩
  refine Chain.start_unsound Q hQ ⟨c, Finset.mem_univ _, ?_⟩
  refine Eq.mp (congrArg (Sound 6 Finset.univ) ?_) hS
  have e : ∀ i, shape 6 1 0 (Chain.plcOf (Chain.stW (Dodge.spotX 0 0) (Chain.hh (1 / 4) 1 0) t)) i =
      (Dodge.foldX 0 0 i, Chain.hh (1 / 4) 1 0 i) := Dodge.shape_at Dodge.in_zero.ok Dodge.in_zero.ok _
  ext q
  simp only [Q, Finset.mem_insert, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, true_and, and_true, e, sub_zero]
  constructor
  · rintro ⟨j, rfl⟩
    by_cases hj : j = 3
    · subst hj; left; rw [ite_eq_left rfl]; rfl
    · right; exact ⟨j, hj, by rw [ite_eq_right hj]⟩
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨3, by rw [ite_eq_left rfl]; rfl⟩
    · exact ⟨j, by rw [ite_eq_right hj]⟩

/-! ## Events on which the start is not over and no leader sees a sound view -/

/-- One event, with compass frames and a stop at the fraction `m.2`. -/
def go (S : Chain.CState) (m : Ev 6 P × ℝ) : Chain.CState := S.run calg cways (stopAdv m.2) m.1

/-- The start is not over in `S`, and if `m` is the *Look* of a leader, its view is unsound. -/
def Quiet (S : Chain.CState) (m : Ev 6 P × ℝ) : Prop :=
  BadState S ∧ ∀ l, m.1 = .look l → l = 2 ∨ l = 3 → NoSound l S

/-- The events `l` lead from `S` to `S'`, all of them quiet. -/
def Path : List (Ev 6 P × ℝ) → Chain.CState → Chain.CState → Prop
  | [], S, S' => S = S'
  | m :: l, S, S' => Quiet S m ∧ Path l (go S m) S'

/-- During the events `l` from `S` robot `i` completes a cycle. -/
def Ends : List (Ev 6 P × ℝ) → Chain.CState → Fin 6 → Prop
  | [], _, _ => False
  | m :: l, S, i => (m.1 = .arrive i ∧ ∃ y, S.phase i = .moving y) ∨ Ends l (go S m) i

theorem path_append : ∀ {l l' : List (Ev 6 P × ℝ)} {S S' S'' : Chain.CState}, Path l S S' → Path l' S' S'' →
    Path (l ++ l') S S''
  | [], _, _, _, _, h, h' => by obtain rfl := h; exact h'
  | _ :: _, _, _, _, _, h, h' => ⟨h.1, path_append h.2 h'⟩

theorem ends_left : ∀ {l l' : List (Ev 6 P × ℝ)} {S : Chain.CState} {i : Fin 6}, Ends l S i → Ends (l ++ l') S i
  | [], _, _, _, h => h.elim
  | _ :: _, _, _, _, h => h.imp id ends_left

theorem ends_right : ∀ {l l' : List (Ev 6 P × ℝ)} {S S' : Chain.CState} {i : Fin 6}, Path l S S' → Ends l' S' i →
    Ends (l ++ l') S i
  | [], _, _, _, _, h, h' => by obtain rfl := h; exact h'
  | _ :: _, _, _, _, _, h, h' => .inr (ends_right h.2 h')

/-- Some quiet events lead from `S` to `S'`, and the robots of `L` complete a cycle. -/
def Seg (S S' : Chain.CState) (L : Fin 6 → Prop) : Prop := ∃ l, Path l S S' ∧ ∀ i, L i → Ends l S i

theorem Seg.trans {S S' S'' : Chain.CState} {L L' : Fin 6 → Prop} (h : Seg S S' L) (h' : Seg S' S'' L') :
    Seg S S'' fun i => L i ∨ L' i := by
  obtain ⟨l, a, b⟩ := h
  obtain ⟨l', a', b'⟩ := h'
  exact ⟨l ++ l', path_append a a', fun i hi => hi.elim (fun h => ends_left (b i h)) fun h => ends_right a (b' i h)⟩

theorem Seg.mono {S S' : Chain.CState} {L L' : Fin 6 → Prop} (h : Seg S S' L) (hL : ∀ i, L' i → L i) : Seg S S' L' := by
  obtain ⟨l, a, b⟩ := h
  exact ⟨l, a, fun i hi => b i (hL i hi)⟩

/-! ## Rounds for ever -/

/-- What is left of a round: the state, and quiet events that lead to a state of `A`. -/
def Rest (A : Chain.CState → Prop) : Type := { p : Chain.CState × List (Ev 6 P × ℝ) // ∃ S', Path p.2 p.1 S' ∧ A S' }

/-- The next event, with the state after it. -/
theorem next_event {A : Chain.CState → Prop} (round : ∀ S, A S → ∃ S', A S' ∧ Seg S S' fun _ => True) (X : Rest A) :
    ∃ (m : Ev 6 P × ℝ) (X' : Rest A), Quiet X.1.1 m ∧ X'.1.1 = go X.1.1 m ∧
      (X.1.2 = m :: X'.1.2 ∨ (X.1.2 = [] ∧ ∀ i, Ends (m :: X'.1.2) X.1.1 i)) := by
  obtain ⟨⟨S, l⟩, S', hp, hA⟩ := X
  match l, hp with
  | m :: l, hp => exact ⟨m, ⟨(go S m, l), S', hp.2, hA⟩, hp.1, rfl, .inl rfl⟩
  | [], hp =>
    obtain rfl : S = S' := hp
    obtain ⟨S'', hA', l, hl, he⟩ := round S hA
    match l, hl, he with
    | [], _, he => exact (he 0 trivial).elim
    | m :: l, hl, he => exact ⟨m, ⟨(go S m, l), S'', hl.2, hA'⟩, hl.1, rfl, .inr ⟨rfl, fun i => he i trivial⟩⟩

/-- **Quiet rounds that can be repeated give a run**: quiet events for ever, in which every robot completes cycles for ever.
The proof is that of `Service.Drift.forever` in `Async/SixServiceRefuted.lean`, for quiet events in place of grid places. -/
theorem forever {A : Chain.CState → Prop} (round : ∀ S, A S → ∃ S', A S' ∧ Seg S S' fun _ => True)
    {S₀ S₁ : Chain.CState} (h0 : Seg S₀ S₁ fun _ => False) (h1 : A S₁) :
    ∃ (m : ℕ → Ev 6 P × ℝ) (S : ℕ → Chain.CState), S 0 = S₀ ∧ (∀ t, S (t + 1) = go (S t) (m t)) ∧
      (∀ t, Quiet (S t) (m t)) ∧ ∀ i T, ∃ t ≥ T, (m t).1 = .arrive i ∧ ∃ y, (S t).phase i = .moving y := by
  obtain ⟨l₀, hl₀, -⟩ := h0
  choose f g h2 h3 h4 using next_event round
  let X : ℕ → Rest A := fun t => Nat.rec ⟨(S₀, l₀), S₁, hl₀, h1⟩ (fun _ X => g X) t
  have hX : ∀ t, X (t + 1) = g (X t) := fun _ => rfl
  have empty : ∀ k t, (X t).1.2.length = k → ∃ t' ≥ t, (X t').1.2 = [] := by
    intro k
    induction k with
    | zero => exact fun t h => ⟨t, le_rfl, List.length_eq_zero_iff.1 h⟩
    | succ k ih =>
      intro t h
      rcases h4 (X t) with a | ⟨a, -⟩
      · obtain ⟨t', b, c⟩ := ih (t + 1) (by rw [hX]; rw [a, List.length_cons] at h; omega)
        exact ⟨t', by omega, c⟩
      · rw [a] at h; exact absurd h (by simp)
  have ends : ∀ i (l : List (Ev 6 P × ℝ)) t, (X t).1.2 = l → Ends l (X t).1.1 i →
      ∃ t' ≥ t, (f (X t')).1 = .arrive i ∧ ∃ y, (X t').1.1.phase i = .moving y := by
    intro i l
    induction l with
    | nil => exact fun t _ h => h.elim
    | cons m l ih =>
      intro t e h
      rcases h4 (X t) with a | ⟨a, -⟩
      · rw [e] at a
        obtain ⟨a1, a2⟩ := List.cons.inj a
        rcases h with ⟨b, c⟩ | b
        · exact ⟨t, le_rfl, a1 ▸ b, c⟩
        · obtain ⟨t', c, d⟩ := ih (t + 1) (by rw [hX]; exact a2.symm) (by rw [hX, h3, ← a1]; exact b)
          exact ⟨t', by omega, d⟩
      · rw [e] at a; exact absurd a (by simp)
  refine ⟨fun t => f (X t), fun t => (X t).1.1, rfl, fun t => h3 (X t), fun t => h2 (X t), fun i T => ?_⟩
  obtain ⟨t, ht, e⟩ := empty _ T rfl
  rcases h4 (X t) with a | ⟨-, a⟩
  · rw [e] at a; exact absurd a (by simp)
  · rcases a i with ⟨b, c⟩ | b
    · exact ⟨t, ht, b, c⟩
    · obtain ⟨t', c, d⟩ := ends i _ (t + 1) (by rw [hX]) (by rw [hX, h3]; exact b)
      exact ⟨t', by omega, d⟩

/-! ## The moves -/

/-- Quiet events lead from `S₀` to `S`, where the start is not over; the robots of `L` complete a cycle. -/
def To (S₀ : Chain.CState) (L : Fin 6 → Prop) (S : Chain.CState) : Prop := BadState S ∧ Seg S₀ S L

theorem To.refl {S : Chain.CState} (h : BadState S) : To S (fun _ => False) S := ⟨h, [], rfl, fun _ h => h.elim⟩

theorem To.start : To (Chain.stW (Dodge.spotX 0 0) (Chain.hh (1 / 4) 1 0) fun _ => none) (fun _ => False)
    (Chain.stW (Dodge.spotX 0 0) (Chain.hh (1 / 4) 1 0) fun _ => none) :=
  .refl (bad_of Dodge.in_zero.ok Dodge.in_zero.ok (.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)
    (.inl (by norm_num)) (.inl (by norm_num)) (.inl (.inl (by norm_num))))

section moves

variable {S₀ : Chain.CState} {L : Fin 6 → Prop} {x y x' y' : Fin 6 → ℝ} {t t' : Fin 6 → Option P}

/-- Robot `i` looks and computes. -/
theorem To.look (h : To S₀ L (Chain.stW x y t)) (i : Fin 6) (hi : t i = none) (τ : ℝ) {D q : P}
    (hD : worldDest 1 (cexPos x y i) (Chain.seesW x y i) = D)
    (hq : q = D ∧ τ = 1 ∨ 0 ≤ τ ∧ τ < 1 ∧ 1 / 8 ≤ τ * dist (cexPos x y i) D ∧
      q = cexPos x y i + τ • (D - cexPos x y i))
    (ht : t' = Function.update t i (some q)) (hbad : BadState (Chain.stW x y t'))
    (hs : i = 2 ∨ i = 3 → NoSound i (Chain.stW x y t)) : To S₀ L (Chain.stW x y t') := by
  subst ht
  have hp : (Chain.stW x y t).phase i = .idle := by show Chain.phaseW (t i) = _; rw [hi]; rfl
  have hl := program_look (1 / 8) (stopAdv τ) (fun j => (cexPos x y j, Caller.colW j)) i (stopAdv_ok (1 / 8) τ)
  have hR : ((stopAdv τ).frames i).R 0 0 = 1 := by simp [stopAdv, compassFrame]
  rw [hR] at hl
  have e := run_look_compute (alg := calg) (paths := cways) (Chain.stW x y t) (stopAdv τ) (stopAdv τ) i hp
  have eS : Chain.stW x y (Function.update t i (some q)) =
      ((Chain.stW x y t).run calg cways (stopAdv τ) (.look i)).run calg cways (stopAdv τ) (.compute i) := by
    refine (EState.ext' (update_ext rfl fun _ _ => rfl) (update_ext ?_ fun j hj => ?_)).trans e.symm
    · show Chain.phaseW (Function.update t i (some q) i) = _
      rw [Function.update_self]
      refine congrArg Phase.moving ?_
      rw [← stop_eq hq, ← hD, ← hl]; rfl
    · show Chain.phaseW (Function.update t i (some q) j) = Chain.phaseW (t j)
      rw [Function.update_of_ne hj]
  have h1 : Seg (Chain.stW x y t) (Chain.stW x y (Function.update t i (some q))) fun _ => False :=
    ⟨[(.look i, τ), (.compute i, τ)],
      ⟨⟨h.1, fun l hl h' => by obtain rfl : i = l := by simpa using hl
                               exact hs h'⟩,
        ⟨bad_after_look i hi τ hD hq hbad, fun l hl => absurd hl (by simp)⟩, eS.symm⟩, fun _ h => h.elim⟩
  exact ⟨hbad, (h.2.trans h1).mono fun _ h => .inl h⟩

/-- Robot `i` arrives at `(a, b)`. -/
theorem To.arrive (h : To S₀ L (Chain.stW x y t)) (i : Fin 6) (a b : ℝ) (hi : t i = some (pt a b))
    (hx : x' = Function.update x i a) (hy : y' = Function.update y i b) (ht : t' = Function.update t i none)
    (hbad : BadState (Chain.stW x' y' t')) : To S₀ (fun j => L j ∨ j = i) (Chain.stW x' y' t') := by
  subst hx hy ht
  have hp : (Chain.stW x y t).phase i = .moving (pt a b) := by show Chain.phaseW (t i) = _; rw [hi]; rfl
  have e := run_arrive (alg := calg) (paths := cways) (Chain.stW x y t) (stopAdv 1) i (pt a b) hp
  have eS : Chain.stW (Function.update x i a) (Function.update y i b) (Function.update t i none) =
      (Chain.stW x y t).run calg cways (stopAdv 1) (.arrive i) := by
    refine (EState.ext' (update_ext ?_ fun j hj => ?_) (update_ext ?_ fun j hj => ?_)).trans e.symm
    · show ((pt (Function.update x i a i) (Function.update y i b i), Caller.colW i), Caller.colW i) = _
      rw [Function.update_self, Function.update_self]; rfl
    · show ((pt (Function.update x i a j) (Function.update y i b j), Caller.colW j), Caller.colW j) = _
      rw [Function.update_of_ne hj, Function.update_of_ne hj]; rfl
    · show Chain.phaseW (Function.update t i none i) = _; rw [Function.update_self]; rfl
    · show Chain.phaseW (Function.update t i none j) = Chain.phaseW (t j); rw [Function.update_of_ne hj]
  refine ⟨hbad, h.2.trans ⟨[(.arrive i, 1)], ⟨⟨h.1, fun l hl => absurd hl (by simp)⟩, eS.symm⟩, ?_⟩⟩
  rintro j rfl
  exact .inl ⟨rfl, _, hp⟩

/-- A whole cycle of robot `i`, to `(a, b)`. -/
theorem To.look_arrive (h : To S₀ L (Chain.stW x y t)) (i : Fin 6) (hi : t i = none) (τ : ℝ) {D : P} {a b : ℝ}
    (hD : worldDest 1 (cexPos x y i) (Chain.seesW x y i) = D)
    (hq : pt a b = D ∧ τ = 1 ∨ 0 ≤ τ ∧ τ < 1 ∧ 1 / 8 ≤ τ * dist (cexPos x y i) D ∧
      pt a b = cexPos x y i + τ • (D - cexPos x y i))
    (hx : x' = Function.update x i a) (hy : y' = Function.update y i b)
    (hbad1 : BadState (Chain.stW x y (Function.update t i (some (pt a b))))) (hbad2 : BadState (Chain.stW x' y' t))
    (hs : i = 2 ∨ i = 3 → NoSound i (Chain.stW x y t)) : To S₀ (fun j => L j ∨ j = i) (Chain.stW x' y' t) :=
  (h.look i hi τ hD hq rfl hbad1 hs).arrive i a b (Function.update_self ..) hx hy
    (by rw [Function.update_idem, ← hi, Function.update_eq_self]) hbad2

/-- A whole cycle of robot `i`, which stays. -/
theorem To.cycle_self (h : To S₀ L (Chain.stW x y t)) (i : Fin 6) (hi : t i = none)
    (hD : worldDest 1 (cexPos x y i) (Chain.seesW x y i) = cexPos x y i)
    (hs : i = 2 ∨ i = 3 → NoSound i (Chain.stW x y t)) : To S₀ (fun j => L j ∨ j = i) (Chain.stW x y t) := by
  have e : Two.aimBy program (Chain.stW x y (Function.update t i (some (cexPos x y i)))) =
      Two.aimBy program (Chain.stW x y t) := by
    funext j
    rw [aim_stW, aim_stW]
    by_cases hj : j = i
    · subst hj; rw [Function.update_self, hi]
    · rw [Function.update_of_ne hj]
  have hbad : BadState (Chain.stW x y (Function.update t i (some (cexPos x y i)))) := by
    have := h.1
    unfold BadState at this ⊢; rw [e]; exact this
  exact h.look_arrive i hi 1 (a := x i) (b := y i) hD (.inl ⟨rfl, rfl⟩) (Function.update_eq_self i x).symm
    (Function.update_eq_self i y).symm hbad h.1 hs

end moves

/-! ## The prefix and the round -/

/-- **The state of the round** `(A, B)`: follower `0` is at the height `A` with the old target `B`, and both leaders are at
`A - 4`, not at `1/2`, and idle. -/
def RoundAt (S : Chain.CState) : Prop := ∃ A B s s', (B + 1 / 8 ≤ A ∧ A + 1 / 8 ≤ B + 4 ∧ A ≤ 1 / 4) ∧
  (Dodge.Ok s ∧ s < 1 / 2) ∧ (Dodge.Ok s' ∧ s' < 1 / 2) ∧
    S = Chain.stW (Dodge.spotX s s') (Chain.hh A (A - 4) (A - 4)) (Chain.pd (some (pt (-(5 / 2)) B)) none none)

/-- The prefix: from the idle start to the state of the round. -/
theorem first_round : ∃ S, RoundAt S ∧ Seg (Chain.stW (Dodge.spotX 0 0) (Chain.hh (1 / 4) 1 0) fun _ => none) S fun _ => False := by
  have h := To.start
  rw [Chain.pd_none] at h ⊢
  -- 0 looks: target (-(5/2), 0)
  have h := h.look 0 rfl 1 (t' := Chain.pd (some (pt (-(5 / 2)) 0)) none none) Caller.dest_0 (.inl ⟨rfl, rfl⟩) (Chain.pd_0 _)
    (bad_of Dodge.in_zero.ok Dodge.in_zero.ok (.inr ⟨rfl, rfl, rfl, rfl, rfl⟩) (.inl (by norm_num)) (.inl (by norm_num))
      (.inl (.inl (by norm_num)))) (fun h => absurd h (by decide))
  -- 3 looks: down, stopped at 1/4 - 4
  obtain ⟨τ3, t30, t31, h31, h32⟩ := Chain.stop_down (x₀ := Dodge.spotX 0 0 3) (x₁ := Dodge.spotX 0 (2 / 5) 3)
    (h := 0) (h' := 1 / 4 - 15) (e := 1 / 4 - 4) (by norm_num) (by norm_num)
  obtain ⟨k31, k32⟩ := Chain.stop_ok Dodge.in_zero.ok t30 t31
  set r' := 0 + τ3 * (2 / 5 - 0)
  have hq3 : pt (Dodge.spotX 0 r' 3) (1 / 4 - 4) =
      cexPos (Dodge.spotX 0 0) (Chain.hh (1 / 4) 1 0) 3 + τ3 • (pt (Dodge.spotX 0 (2 / 5) 3) (1 / 4 - 15) - cexPos (Dodge.spotX 0 0) (Chain.hh (1 / 4) 1 0) 3) := by
    refine Eq.trans ?_ h32
    congr 1; show 1 / 2 + (0 + τ3 * (2 / 5 - 0)) = 1 / 2 + 0 + τ3 * (1 / 2 + 2 / 5 - (1 / 2 + 0)); ring
  have h := h.look 3 rfl τ3 (Chain.dest_down_3 Dodge.in_zero.ok Dodge.in_zero.ok (fun h => by norm_num at h) (by norm_num) Chain.start_unsound (by norm_num))
    (.inr ⟨t30.le, t31, h31, hq3⟩) (Chain.pd_3 _)
    (bad_of Dodge.in_zero.ok Dodge.in_zero.ok (.inr ⟨rfl, rfl, rfl, rfl, rfl⟩) (.inl (by norm_num)) (.inl (by norm_num))
      (.inl (.inl (by norm_num)))) (fun _ => start_noSound)
  -- 3 arrives at 1/4 - 4
  have h := h.arrive 3 (Dodge.spotX 0 r' 3) (1 / 4 - 4) rfl
    (update_ext rfl fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (update_ext rfl fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) (Chain.pd_3 _)
    (bad_of Dodge.in_zero.ok k31 (.inl (.inr (by norm_num))) (.inl (by norm_num))
      (.inr ⟨pt (-(5 / 2)) 0, rfl, by rw [pt_one]; norm_num⟩) (.inl (.inl (by norm_num))))
  -- 2 looks: down, stopped at 1/4 - 4
  obtain ⟨τ2, t20, t21, h21, h22⟩ := Chain.stop_down (x₀ := Dodge.spotX 0 r' 2) (x₁ := Dodge.spotX (2 / 5) r' 2)
    (h := 1) (h' := 1 / 4 - 15) (e := 1 / 4 - 4) (by norm_num) (by norm_num)
  obtain ⟨k21, k22⟩ := Chain.stop_ok Dodge.in_zero.ok t20 t21
  set r := 0 + τ2 * (2 / 5 - 0)
  have hq2 : pt (Dodge.spotX r r' 2) (1 / 4 - 4) =
      cexPos (Dodge.spotX 0 r') (Chain.hh (1 / 4) 1 (1 / 4 - 4)) 2 + τ2 • (pt (Dodge.spotX (2 / 5) r' 2) (1 / 4 - 15) - cexPos (Dodge.spotX 0 r') (Chain.hh (1 / 4) 1 (1 / 4 - 4)) 2) := by
    refine Eq.trans ?_ h22
    congr 1; show -(1 / 2) - (0 + τ2 * (2 / 5 - 0)) = -(1 / 2) - 0 + τ2 * (-(1 / 2) - 2 / 5 - (-(1 / 2) - 0)); ring
  have h := h.look 2 rfl τ2 (Chain.dest_down_2 Dodge.in_zero.ok k31 (fun h => by norm_num at h) (by norm_num) (.inr (by norm_num)) (by norm_num))
    (.inr ⟨t20.le, t21, h21, hq2⟩) (Chain.pd_2 _)
    (bad_of Dodge.in_zero.ok k31 (.inl (.inr (by norm_num))) (.inl (by norm_num))
      (.inr ⟨pt (-(5 / 2)) 0, rfl, by rw [pt_one]; norm_num⟩) (.inl (.inl (by norm_num))))
    (fun _ => noSound_low Dodge.in_zero.ok k31 (.inr (by norm_num)))
  -- 2 arrives at 1/4 - 4
  have h := h.arrive 2 (Dodge.spotX r r' 2) (1 / 4 - 4) rfl
    (update_ext rfl fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (update_ext rfl fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) (Chain.pd_2 _)
    (bad_of k21 k31 (.inl (.inr (by norm_num)))
      (.inr ⟨pt (-(5 / 2)) 0, rfl, by rw [pt_one]; norm_num⟩)
      (.inr ⟨pt (-(5 / 2)) 0, rfl, by rw [pt_one]; norm_num⟩) (.inl (.inl k22)))
  exact ⟨_, ⟨1 / 4, 0, r, r', by norm_num, ⟨k21, k22⟩, ⟨k31, k32⟩, rfl⟩, h.2.mono fun _ h => h.elim⟩

/-- **One round** `(A, B) → (B, A - 4)`: every robot completes a cycle, and no leader looks in a sound view. -/
theorem next_round (S : Chain.CState) (hS : RoundAt S) : ∃ S', RoundAt S' ∧ Seg S S' fun _ => True := by
  obtain ⟨A, B, s, s', ⟨h1, h2, h3⟩, ⟨k1, k2⟩, ⟨k3, k4⟩, rfl⟩ := hS
  have hB : B ≤ 1 / 4 := by linarith
  have hA1 : A ≤ 1 := by linarith
  have hB1 : B ≤ 1 := by linarith
  have hA3 : A - 4 ≤ -3 := by linarith
  have hA2 : A - 4 ≤ -2 := by linarith
  have hbad0 : BadState (Chain.stW (Dodge.spotX s s') (Chain.hh A (A - 4) (A - 4)) (Chain.pd (some (pt (-(5 / 2)) B)) none none)) :=
    bad_of k1 k3 (.inl (.inl hA2))
      (.inr ⟨pt (-(5 / 2)) B, rfl, by rw [pt_one]; linarith⟩)
      (.inr ⟨pt (-(5 / 2)) B, rfl, by rw [pt_one]; linarith⟩) (.inl (.inl k2))
  have hns0 : ∀ l, NoSound l (Chain.stW (Dodge.spotX s s') (Chain.hh A (A - 4) (A - 4)) (Chain.pd (some (pt (-(5 / 2)) B)) none none)) :=
    fun _ => noSound_low k1 k3 (.inl hA2)
  have h := To.refl hbad0
  -- Followers 1, 4, 5 each do a full Look-Compute-Arrive cycle (staying put)
  have h := h.cycle_self 1 rfl (dest_foll k1 k3 (fun h => k2.ne h.1) hA3 (.inl rfl)) (fun _ => hns0 _)
  have h := h.cycle_self 4 rfl (dest_foll k1 k3 (fun h => k2.ne h.1) hA3 (.inr (.inl rfl))) (fun _ => hns0 _)
  have h := h.cycle_self 5 rfl (dest_foll k1 k3 (fun h => k2.ne h.1) hA3 (.inr (.inr rfl))) (fun _ => hns0 _)
  -- Leader 2 looks (sideways to 1/2)
  have h := h.look 2 rfl 1 (Chain.dest_side_2 k1 k3 k2.ne hA1 hA2 (by linarith)) (.inl ⟨rfl, rfl⟩) (Chain.pd_2 _)
    (bad_of k1 k3 (.inl (.inl hA2))
      (.inr ⟨pt (-(5 / 2)) B, rfl, by rw [pt_one]; linarith⟩)
      (.inr ⟨pt (-(5 / 2)) B, rfl, by rw [pt_one]; linarith⟩) (.inl (.inl k2))) (fun _ => hns0 _)
  -- Leader 3 looks and arrives at (1/2, A - 4) (full cycle for 3!)
  have h := h.look_arrive 3 rfl 1 (a := Dodge.spotX s (1 / 2) 3) (b := A - 4)
    (Chain.dest_side_3 k1 k3 k4.ne hA1 hA2 (by linarith)) (.inl ⟨rfl, rfl⟩)
    (update_ext rfl fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (update_ext rfl fun _ _ => rfl)
    (bad_of k1 k3 (.inl (.inl hA2))
      (.inr ⟨pt (-(5 / 2)) B, rfl, by rw [pt_one]; linarith⟩)
      (.inr ⟨pt (-(5 / 2)) B, rfl, by rw [pt_one]; linarith⟩) (.inl (.inl k2)))
    (bad_of k1 Chain.ok_half (.inl (.inl hA2))
      (.inr ⟨pt (-(5 / 2)) B, rfl, by rw [pt_one]; linarith⟩)
      (.inr ⟨pt (-(5 / 2)) B, rfl, by rw [pt_one]; linarith⟩) (.inl (.inl k2)))
    (fun _ => noSound_low k1 k3 (.inl hA2))
  -- Follower 0 arrives at B (completes its move from previous round!)
  have h := h.arrive 0 (-(5 / 2)) B rfl
    (update_ext rfl fun _ _ => rfl)
    (update_ext rfl fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) (Chain.pd_0 _)
    (bad_of k1 Chain.ok_half (.inl (.inl hA2)) (.inl (by linarith)) (.inl (by linarith)) (.inl (.inl k2)))
  -- Leader 3 looks (down, stopped at B - 4)
  obtain ⟨τ3, t30, t31, h31, h32⟩ := Chain.stop_down (x₀ := Dodge.spotX s (1 / 2) 3) (x₁ := Dodge.spotX s (2 / 5) 3)
    (h := A - 4) (h' := B - 15) (e := B - 4) (by linarith) (by linarith)
  obtain ⟨j1, j2⟩ := Chain.stop_ok Chain.ok_half t30 t31
  set r' := (1 / 2 : ℝ) + τ3 * (2 / 5 - 1 / 2)
  have hq3 : pt (Dodge.spotX s r' 3) (B - 4) =
      cexPos (Dodge.spotX s (1 / 2)) (Chain.hh B (A - 4) (A - 4)) 3 +
        τ3 • (pt (Dodge.spotX s (2 / 5) 3) (B - 15) - cexPos (Dodge.spotX s (1 / 2)) (Chain.hh B (A - 4) (A - 4)) 3) := by
    refine Eq.trans ?_ h32
    congr 1; show 1 / 2 + (1 / 2 + τ3 * (2 / 5 - 1 / 2)) = 1 / 2 + 1 / 2 + τ3 * (1 / 2 + 2 / 5 - (1 / 2 + 1 / 2)); ring
  have h := h.look 3 rfl τ3 (Chain.dest_down_3 k1 Chain.ok_half (fun h => k2.ne h.1) hB1 (Chain.low_3 Chain.ok_half hA2) (by linarith))
    (.inr ⟨t30.le, t31, h31, hq3⟩) (Chain.pd_3 _)
    (bad_of k1 Chain.ok_half (.inl (.inl hA2)) (.inl (by linarith)) (.inl (by linarith)) (.inl (.inl k2)))
    (fun _ => noSound_low k1 Chain.ok_half (.inl hA2))
  -- Leader 2 arrives at (1/2, A - 4): transient complete break, but 3 has target B - 4 ≠ A - 4
  have h := h.arrive 2 (Dodge.spotX (1 / 2) (1 / 2) 2) (A - 4) rfl
    (update_ext rfl fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (update_ext rfl fun _ _ => rfl) (Chain.pd_2 _)
    (bad_of Chain.ok_half Chain.ok_half (.inl (.inl hA2)) (.inl (by linarith)) (.inl (by linarith))
      (.inr ⟨pt (Dodge.spotX s r' 3) (B - 4), rfl, by rw [pt_one]; linarith⟩))
  -- Follower 0 looks (Sink: target A - 4)! Sets look0 = True!
  have hD0 := Chain.dest_sink (Chain.hh B (A - 4) (A - 4)) 0 (Chain.hy _ _ _) rfl fun j => by
    fin_cases j
    · show A - 4 ≤ B; linarith
    · show A - 4 ≤ 1; linarith
    · exact le_rfl
    · exact le_rfl
    · show A - 4 ≤ 2; linarith
    · show A - 4 ≤ 1; linarith
  have h := h.look 0 rfl 1 (t' := Chain.pd (some (pt (-(5 / 2)) (A - 4))) none (some (pt (Dodge.spotX s r' 3) (B - 4)))) hD0
    (.inl ⟨rfl, rfl⟩) (Chain.pd_0 _)
    (bad_of Chain.ok_half Chain.ok_half (.inl (.inl hA2)) (.inl (by linarith)) (.inl (by linarith))
      (.inr ⟨pt (Dodge.spotX s r' 3) (B - 4), rfl, by rw [pt_one]; linarith⟩))
    (fun _ => noSound_low Chain.ok_half Chain.ok_half (.inl hA2))
  -- Leader 3 arrives at (r', B - 4)
  have h := h.arrive 3 (Dodge.spotX (1 / 2) r' 3) (B - 4) rfl
    (update_ext rfl fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (update_ext rfl fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj) (Chain.pd_3 _)
    (bad_of Chain.ok_half j1 (.inl (.inl hA2)) (.inl (by linarith))
      (.inr ⟨pt (-(5 / 2)) (A - 4), rfl, by rw [pt_one]; linarith⟩) (.inl (.inr j2)))
  -- Leader 2 looks and arrives at (r, B - 4) (full cycle for 2!)
  obtain ⟨τ2, t20, t21, h21, h22⟩ := Chain.stop_down (x₀ := Dodge.spotX (1 / 2) r' 2) (x₁ := Dodge.spotX (2 / 5) r' 2)
    (h := A - 4) (h' := B - 15) (e := B - 4) (by linarith) (by linarith)
  obtain ⟨j3, j4⟩ := Chain.stop_ok Chain.ok_half t20 t21
  set r := (1 / 2 : ℝ) + τ2 * (2 / 5 - 1 / 2)
  have hq2 : pt (Dodge.spotX r r' 2) (B - 4) =
      cexPos (Dodge.spotX (1 / 2) r') (Chain.hh B (A - 4) (B - 4)) 2 +
        τ2 • (pt (Dodge.spotX (2 / 5) r' 2) (B - 15) - cexPos (Dodge.spotX (1 / 2) r') (Chain.hh B (A - 4) (B - 4)) 2) := by
    refine Eq.trans ?_ h22
    congr 1; show -(1 / 2) - (1 / 2 + τ2 * (2 / 5 - 1 / 2)) = -(1 / 2) - 1 / 2 + τ2 * (-(1 / 2) - 2 / 5 - (-(1 / 2) - 1 / 2)); ring
  have h := h.look_arrive 2 rfl τ2 (a := Dodge.spotX r r' 2) (b := B - 4)
    (Chain.dest_down_2 Chain.ok_half j1 (fun h => j2.ne h.2) hB1 (.inl hA2) (by linarith))
    (.inr ⟨t20.le, t21, h21, hq2⟩)
    (update_ext rfl fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (update_ext rfl fun j hj => by fin_cases j <;> first | rfl | exact absurd rfl hj)
    (bad_of Chain.ok_half j1 (.inl (.inl hA2)) (.inl (by linarith))
      (.inr ⟨pt (-(5 / 2)) (A - 4), rfl, by rw [pt_one]; linarith⟩) (.inl (.inr j2)))
    (bad_of j3 j1 (.inl (.inl (by linarith)))
      (.inr ⟨pt (-(5 / 2)) (A - 4), rfl, by rw [pt_one]; linarith⟩)
      (.inr ⟨pt (-(5 / 2)) (A - 4), rfl, by rw [pt_one]; linarith⟩) (.inl (.inl j4)))
    (fun _ => noSound_low Chain.ok_half j1 (.inl hA2))
  refine ⟨_, ⟨B, A - 4, r, r', ⟨by linarith, by linarith, hB⟩, ⟨j3, j4⟩, ⟨j1, j2⟩, rfl⟩, h.2.mono fun j _ => ?_⟩
  fin_cases j <;> simp

/-- Only the robots `2` and `3` lead. -/
theorem leader_of {b : ℝ} {l : Fin 6}
    (h : Leads (shape 6 1 0 (cexPos (Dodge.spotX 0 0) (Chain.hh (1 / 4) 1 0))) b l) : l = 2 ∨ l = 3 := by
  by_contra hne
  have hf : Dodge.IsFoll l := ⟨fun e => hne (.inl e), fun e => hne (.inr e)⟩
  have h2 := h.2
  rw [Dodge.shape_at Dodge.in_zero.ok Dodge.in_zero.ok] at h2
  exact Chain.inner_foll hf 0 0 b h.1 h2

/-- **A fair run from an idle frame whose start is never over, and in which no leader ever looks in a sound view.** -/
theorem endless_run : ∃ r : Chain.CRun, EAdmitted (axesAt (1 / 8)) Caller.tw.1 r ∧ (∀ u, ¬ Over r 1 0 u) ∧
    ∀ t l, LeadLooks r 1 0 t l → ¬ Sees r 1 0 t l := by
  obtain ⟨S₁, h1, h0⟩ := first_round
  obtain ⟨m, S, hS0, hS, hq, hf⟩ := forever next_round h0 h1
  let r : Chain.CRun := ⟨startConf (axesAt (1 / 8)) Caller.team, fun t => (m t).1, fun t => stopAdv (m t).2⟩
  have hst : ∀ t, r.state t = S t := by
    intro t
    induction t with
    | zero => rw [hS0]; rfl
    | succ t ih => rw [hS, ← ih]; rfl
  have hr : EAdmitted (axesAt (1 / 8)) Caller.tw.1 r := by
    refine ⟨rfl, fun i T => ?_, fun t => stopAdv_ok (1 / 8) (m t).2⟩
    obtain ⟨t, ht, a, y, b⟩ := hf i T
    exact ⟨t, ht, a, y, by rw [hst]; exact b⟩
  refine ⟨r, hr, fun u => not_over_of_bad ((hst u).symm ▸ (hq u).1), fun t l hl => ?_⟩
  obtain ⟨b, hb⟩ := hl.2.1
  have hb0 := leads_run hr (by show 5 ≤ 6; norm_num) ⟨(0 : Fin 6), (2 : Fin 6), by decide⟩
    (Dodge.frame_at Dodge.in_zero.ok Dodge.in_zero.ok _) hb 0
  have hn : NoSound l (r.state t) := (hst t).symm ▸ (hq t).2 l hl.1.1 (leader_of hb0)
  exact hn

end Endless

/-- **`StartLength` is false** for the sixth revision: the start need not end, even if no leader has a single return. -/
theorem not_startLength : ¬ StartLength := by
  rintro ⟨C, h⟩
  obtain ⟨r, hr, hover, hno⟩ := Endless.endless_run
  obtain ⟨T, hT⟩ := epochs_exist hr.2.1 (C * epochs (1 / 8) Caller.tw.1) 0
  obtain ⟨u, -, hu⟩ := h (1 / 8) (by norm_num) Caller.tw (by show 5 ≤ 6; norm_num)
    ⟨(0 : Fin 6), (2 : Fin 6), by decide⟩ r hr 1 0 (Dodge.frame_at Dodge.in_zero.ok Dodge.in_zero.ok _)
    (fun l k a b hR => by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · exact Nat.zero_le _
      · obtain ⟨-, -, h1, h2, -⟩ := hR.1 0 hk
        exact absurd h2 (hno _ _ h1)) T hT
  exact hover u hu

/-- **`StartCommits6` is false** for the sixth revision: the start need not end. -/
theorem not_startCommits6 : ¬ StartCommits6 := fun ⟨C, h⟩ =>
  not_startLength ⟨C, fun δ hδ w hn h2 r hr α c hF _ => h δ hδ w hn h2 r hr α c hF⟩

end

end MobilityMatters.Survey.Separation.Async.Revised.Three.Four.Five.Six.Length

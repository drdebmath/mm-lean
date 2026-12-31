module

public import MobilityMatters.Survey.Separation.Async.Revised

@[expose] public section

/-!
# The revised program for `separation/async` does not keep the order: a run

Hub task 6887.  Source: [Flocchini2025Separation], "Asynchronous Separation of Unconscious Colored
Robots", Sections II to IV, pp. 184-189.  The label of all results is "Theorem 2 for SEPARATELINES with
corrections", never the algorithm as printed.  The program is that of `Async/Revised.lean` (task 6886).
Its statements P2 (order, no collision) and P3 (distinct columns **for ever**) are **false**.  The part
of P3 that asks for distinct columns at some time within `n` epochs is true.

| source | Lean name | status |
|---|---|---|
| p. 187, distinct columns at some time within `n` epochs | `exists_distinct_columns` | PROVED |
| no outdated target is pending on an unfinished row (ours) | `P2_row`, `not_P2_row` | REFUTED for the revised program of #6886 |
| P2: the x-order is kept (ours, not in Theorem 2) | `P2_order`, `not_P2_order` | REFUTED for the revised program of #6886 |
| P2: no collision (ours, not in Theorem 2) | `P2_collision`, `not_P2_collision` | REFUTED for the revised program of #6886 |
| P3: distinct columns after `C·n` epochs and for ever (p. 187) | `P3_columns`, `not_P3_columns` | REFUTED for the revised program of #6886 |
| two robots meet, or one passes the other, after any number of epochs | `exists_meeting`, `exists_passing` | PROVED |
| an invariant that lists the pending targets and gives P2 | none | NOT STATED: it would give a false P2 |
| Theorem 2 (p. 189) | none | OPEN: neither proved nor refuted here |

P2 and P3 are refuted for the revised program of #6886 only.  Neither the printed algorithm nor Theorem 2
is refuted.  The positive part is `exists_distinct_columns`.  By the coordinator's ruling of 24 Dec 2026
the program changes, not P2 (design: #6900, proofs: #6901).  No survey row is booked.

## The run

Six robots `0, …, 5` from left to right, colours `0,1,1,1,1,0`; robots 0 and 5 are the leaders.  They
start at `x = -3,-2,-1,0,1,2+1/20`, with heights `-1/8,-5/4,-1/2,-5/4,-5/4,0`.  Every stop is at the
target or at least `δ` from the start of the move.

1. *Prelude* (`reach_low`).  Robot 0 goes up to height `0` in steps of `δ`.  Nobody else moves, so with
   a small `δ` this takes any number `K` of epochs.
2. *Breach* (`reach_breach`).  The leaders are at one height and go out.  While robot 0 is on its way,
   robot 2 has a signal and goes up (`LastAs`).  Then the followers are no longer `α/2` below the
   leaders, and robot 5, at `5/2`, gets the target `7/3`, back towards its base.  Before robot 5 moves,
   robot 0 arrives and the break is complete.  All go up to one row, which is not equidistant, and the
   move of robot 5 is still pending.  This is against `P2_row`.
3. *Outdated target* (`reach_row`).  Robot 3 looks with `Line` and gets the target `1/10`.  Then robot 5
   ends its old move at `7/3`, and the others go to the places of the new, narrower row.  This row is
   equidistant, and robot 3 is at `0` with the pending target `1/10`.
4. *Narrowing* (`Reach.cycle`, `reach_cycles`).  One turn of the grid phase multiplies the spacing `α`
   by `19/20` and moves robot 3's place by `α/2500`, while robot 3 does not move.  After 50 turns
   robot 4 is to the left of `1/10`, and robot 3 meets it or passes it.

Step 2 is not excluded by point 2 of the plan in `Async/Revised.lean`: a leader can have a move left at
`α/2`, because a follower with a signal can still go up while a leader is on its way out.
-/

namespace MobilityMatters.Survey.Separation.Async.Revised

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel

noncomputable section

open scoped Classical

/-! ## The part of P3 that holds: distinct columns within `n` epochs

While two robots share an abscissa the revised rules are those of `Async/Program.lean`, so a run of
the revised program is, up to that time, a run of the old one, and `Async/Columns.lean` applies. -/

section transfer

variable {n m : ℕ}

/-- Two phases of one kind. -/
def SameKind {sys : System (Fin n)} : Phase sys → Phase sys → Prop
  | .idle, .idle => True
  | .looked _ _, .looked _ _ => True
  | .moving _, .moving _ => True
  | _, _ => False

theorem sameKind_run {sys : System (Fin n)} {S : Type*} {alg alg' : Algorithm sys S}
    {paths : Paths sys} {s s' : EState sys S} (h : ∀ i, SameKind (s.phase i) (s'.phase i))
    (a : sys.Adv) (e : Ev n sys.Pos) (i : Fin n) :
    SameKind ((s.run alg paths a e).phase i) ((s'.run alg' paths a e).phase i) := by
  have upd : ∀ (j : Fin n) (p p' : Phase sys), SameKind p p' →
      SameKind (Function.update s.phase j p i) (Function.update s'.phase j p' i) := by
    intro j p p' hp
    by_cases hj : i = j
    · subst hj; simpa using hp
    · simpa [Function.update_of_ne hj] using h i
  cases e with
  | idle => exact h i
  | look j =>
    have hj := h j
    cases h1 : s.phase j <;> cases h2 : s'.phase j <;> rw [h1, h2] at hj <;>
      first | exact hj.elim | skip
    · simp only [EState.run, h1, h2]; exact upd j _ _ trivial
    · simp only [EState.run, h1, h2]; exact h i
    · simp only [EState.run, h1, h2]; exact h i
  | compute j =>
    have hj := h j
    cases h1 : s.phase j <;> cases h2 : s'.phase j <;> rw [h1, h2] at hj <;>
      first | exact hj.elim | skip
    · simp only [EState.run, h1, h2]; exact h i
    · simp only [EState.run, h1, h2]; exact upd j _ _ trivial
    · simp only [EState.run, h1, h2]; exact h i
  | progress j q =>
    have aux : ∀ (alg : Algorithm sys S) (s : EState sys S),
        (s.run alg paths a (.progress j q)).phase = s.phase := by
      intro alg s
      cases hp : s.phase j with
      | idle => simp only [EState.run, hp]
      | looked a cf => simp only [EState.run, hp]
      | moving y => simp only [EState.run, hp]; split_ifs <;> rfl
    rw [aux, aux]; exact h i
  | arrive j =>
    have hj := h j
    cases h1 : s.phase j <;> cases h2 : s'.phase j <;> rw [h1, h2] at hj <;>
      first | exact hj.elim | skip
    · simp only [EState.run, h1, h2]; exact h i
    · simp only [EState.run, h1, h2]; exact h i
    · simp only [EState.run, h1, h2]; exact upd j _ _ trivial

/-- The two programs compute the same in a *Look* in which two robots share an abscissa. -/
theorem dest_same {δ : ℝ} {adv : PlaneAdv n} (hF : FramesOk (framesValue (axesAt δ).frames) adv)
    {cfg : Fin n → P × Fin m} (hp : Function.Injective fun j => (cfg j).1)
    (hs : ∃ i j, i ≠ j ∧ (cfg i).1 0 = (cfg j).1 0) (i : Fin n) :
    program.dest m (ColouredView.ofSnapshot ((colouredSystem (axesAt δ) n m).look adv cfg i)) =
      Async.program.dest m
        (ColouredView.ofSnapshot ((colouredSystem (axesAt δ) n m).look adv cfg i)) := by
  have h1 := program_look δ adv cfg i hF
  have h2 := Async.program_look δ adv cfg i hF
  have hpos : ∀ k, (cfg k).1 ∈ pos (cfg i).1 (othersOf cfg i) := by
    intro k
    unfold pos
    by_cases hk : k = i
    · rw [hk]; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem
        (Finset.mem_image.2 ⟨cfg k, Columns.mem_othersOf.2 ⟨k, hk, rfl⟩, rfl⟩)
  have hsh : Shared (cfg i).1 (othersOf cfg i) := by
    obtain ⟨a, b, hab, h⟩ := hs
    exact ⟨_, hpos a, _, hpos b, fun h' => hab (hp h'), h⟩
  rw [worldDest_early (.inl hsh), ← h2] at h1
  have := congrArg (adv.frames i).toLocal h1
  rwa [Frame.toLocal_toGlobal, Frame.toLocal_toGlobal] at this

variable {δ : ℝ} {w : SepWorld}

/-- The run of the old program with the same events and choices. -/
def oldRun (r : SepERun (axesAt δ) program w.1 w.junk) :
    SepERun (axesAt δ) Async.program w.1 w.junk := ⟨r.c₀, r.ev, r.adv⟩

theorem oldRun_kind (r : SepERun (axesAt δ) program w.1 w.junk) :
    ∀ t i, SameKind ((r.state t).phase i) (((oldRun r).state t).phase i)
  | 0, _ => trivial
  | t + 1, i => sameKind_run (oldRun_kind r t) (r.adv t) (r.ev t) i

theorem oldRun_looks (r : SepERun (axesAt δ) program w.1 w.junk) {t : ℕ} {i : Fin w.1.n}
    (h : r.Looks t i) : (oldRun r).Looks t i := by
  refine ⟨h.1, ?_⟩
  have := oldRun_kind r t i
  rw [h.2] at this
  cases h' : ((oldRun r).state t).phase i with
  | idle => rfl
  | looked a cf => rw [h'] at this; exact this.elim
  | moving y => rw [h'] at this; exact this.elim

theorem oldRun_completes (r : SepERun (axesAt δ) program w.1 w.junk) {t : ℕ} {i : Fin w.1.n}
    (h : r.Completes t i) : (oldRun r).Completes t i := by
  refine ⟨h.1, ?_⟩
  obtain ⟨y, hy⟩ := h.2
  have := oldRun_kind r t i
  rw [hy] at this
  cases h' : ((oldRun r).state t).phase i with
  | idle => rw [h'] at this; exact this.elim
  | looked a cf => rw [h'] at this; exact this.elim
  | moving y => exact ⟨y, rfl⟩

theorem oldRun_admitted {r : SepERun (axesAt δ) program w.1 w.junk}
    (hr : EAdmitted (axesAt δ) w.1 r) : EAdmitted (axesAt δ) w.1 (oldRun r) :=
  ⟨hr.1, fun i T => by
    obtain ⟨t, ht, h⟩ := hr.2.1 i T
    exact ⟨t, ht, oldRun_completes r h⟩, hr.2.2⟩

theorem oldRun_epochs {r : SepERun (axesAt δ) program w.1 w.junk} {T : ℕ} :
    ∀ {k s : ℕ}, r.EpochsBetween k s T → (oldRun r).EpochsBetween k s T
  | 0, _, h => h
  | _ + 1, _, ⟨u, hu, h⟩ => ⟨u, ⟨hu.1, fun i => by
      obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := hu.2 i
      exact ⟨a, b, h1, h2, h3, oldRun_looks r h4, oldRun_completes r h5⟩⟩, oldRun_epochs h⟩

/-- Two of the points have one abscissa. -/
def SharedIn (p : Fin n → P) : Prop := ∃ i j, i ≠ j ∧ p i 0 = p j 0

/-- As long as two robots share an abscissa, the two runs are in the same state. -/
theorem oldRun_state (hδ : 0 < δ) {r : SepERun (axesAt δ) program w.1 w.junk}
    (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) :
    ∀ t, (∀ s < t, ∃ i j, i ≠ j ∧ r.posAt s i 0 = r.posAt s j 0) →
      (oldRun r).state t = r.state t ∧ ∀ i a cf, (r.state t).phase i = .looked a cf →
        FramesOk (framesValue (axesAt δ).frames) a ∧ (Function.Injective fun j => (cf j).1) ∧
          SharedIn fun j => (cf j).1
  | 0, _ => ⟨rfl, fun i a cf h => by cases h⟩
  | t + 1, hT => by
    obtain ⟨he, hl⟩ := oldRun_state hδ hr h2 t fun s hs => hT s (by omega)
    have hsame : ∀ s ≤ t, (oldRun r).state s = r.state s := fun s hs =>
      (oldRun_state hδ hr h2 s fun u hu => hT u (by omega)).1
    have hinj : Function.Injective (r.posAt t) := by
      have hI := Columns.invAt_until hδ (oldRun_admitted hr) h2 (T := t) (fun s hs => by
        obtain ⟨i, j, hij, h⟩ := hT s (by omega)
        refine ⟨i, j, hij, ?_⟩
        show Columns.placeOf ((oldRun r).state s) i 0 = Columns.placeOf ((oldRun r).state s) j 0
        rw [hsame s hs]; exact h) t le_rfl
      have h := hI.1.injective w.2.2.1
      have e : (oldRun r).posAt t = r.posAt t := by
        funext i
        show (((oldRun r).state t).conf i).1.1 = _
        rw [he]; rfl
      rwa [e] at h
    have hsh : SharedIn fun j => ((r.state t).seen j).1 := hT t (by omega)
    have hinj : Function.Injective fun j => ((r.state t).seen j).1 := hinj
    have hF : FramesOk (framesValue (axesAt δ).frames) (r.adv t) := hr.2.2.left t
    show ((oldRun r).state t).run _ _ (r.adv t) (r.ev t) = (r.state t).run _ _ (r.adv t) (r.ev t) ∧
      ∀ i a cf, ((r.state t).run _ _ (r.adv t) (r.ev t)).phase i = .looked a cf → _
    rw [he]
    generalize r.state t = s at hl hinj hsh
    have upd : ∀ (j : Fin w.1.n) (p : Phase (colouredSystem (axesAt δ) w.1.n w.1.m)),
        (∀ a cf, p ≠ .looked a cf) → ∀ i a cf, Function.update s.phase j p i = .looked a cf →
          s.phase i = .looked a cf := by
      intro j p hp i a cf h
      by_cases hj : i = j
      · subst hj; rw [Function.update_self] at h; exact absurd h (hp a cf)
      · rwa [Function.update_of_ne hj] at h
    cases r.ev t with
    | idle => exact ⟨rfl, hl⟩
    | look j =>
      refine ⟨rfl, fun i a cf h => ?_⟩
      cases hp : s.phase j with
      | idle =>
        simp only [EState.run, hp] at h
        by_cases hj : i = j
        · subst hj
          rw [Function.update_self] at h
          injection h with h1 h2
          subst h1 h2
          exact ⟨hF, hinj, hsh⟩
        · rw [Function.update_of_ne hj] at h; exact hl i a cf h
      | looked a' cf' => simp only [EState.run, hp] at h; exact hl i a cf h
      | moving y => simp only [EState.run, hp] at h; exact hl i a cf h
    | compute j =>
      cases hp : s.phase j with
      | idle => simp only [EState.run, hp]; exact ⟨trivial, hl⟩
      | moving y => simp only [EState.run, hp]; exact ⟨trivial, hl⟩
      | looked a' cf' =>
        obtain ⟨h1, h2, h3⟩ := hl j a' cf' hp
        have hd := dest_same h1 h2 h3 j
        simp only [EState.run, hp]
        refine ⟨EState.ext' rfl ?_, fun i a cf h => hl i a cf (upd j _ (by simp) i a cf h)⟩
        exact congrArg (fun D => Function.update s.phase j
          (Phase.moving ((colouredSystem (axesAt δ) w.1.n w.1.m).move a' cf' j D))) hd.symm
    | progress j q =>
      refine ⟨rfl, fun i a cf h => hl i a cf ?_⟩
      cases hp : s.phase j with
      | idle => simpa only [EState.run, hp] using h
      | looked a' cf' => simpa only [EState.run, hp] using h
      | moving y =>
        simp only [EState.run, hp] at h
        split_ifs at h <;> exact h
    | arrive j =>
      refine ⟨rfl, fun i a cf h => ?_⟩
      cases hp : s.phase j with
      | idle => simp only [EState.run, hp] at h; exact hl i a cf h
      | looked a' cf' => simp only [EState.run, hp] at h; exact hl i a cf h
      | moving y =>
        simp only [EState.run, hp] at h
        exact hl i a cf (upd j _ (by simp) i a cf h)

/-- **P3 without "for ever"** (p. 187, repaired rule A), for the revised program: with at least two
colours, at some time within the first `n` epochs the abscissae are pairwise distinct. -/
theorem exists_distinct_columns (hδ : 0 < δ) {r : SepERun (axesAt δ) program w.1 w.junk}
    (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j) {T : ℕ}
    (hE : r.EpochsBetween w.1.n 0 T) : ∃ t ≤ T, Function.Injective (fun i => r.posAt t i 0) := by
  by_contra hcon
  have hT : ∀ t ≤ T, ∃ i j, i ≠ j ∧ r.posAt t i 0 = r.posAt t j 0 := by
    intro t ht
    by_contra hs
    refine hcon ⟨t, ht, fun i j hij => ?_⟩
    by_contra hne
    exact hs ⟨i, j, hne, hij⟩
  obtain ⟨t, ht, hi⟩ := Columns.exists_distinct_columns hδ (oldRun_admitted hr) h2 (oldRun_epochs hE)
  obtain ⟨i, j, hij, h⟩ := hT t ht
  refine hij (hi ?_)
  show Columns.placeOf ((oldRun r).state t) i 0 = Columns.placeOf ((oldRun r).state t) j 0
  rw [(oldRun_state hδ hr h2 t fun s hs => hT s (by omega)).1]
  exact h

end transfer

/-! ## Reachable states, with the number of finished epochs -/

section generic

variable {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg : Algorithm sys S} {paths : Paths sys}

theorem epochs_le {r : ERun sys alg paths} : ∀ {k s t : ℕ}, r.EpochsBetween k s t → s ≤ t
  | 0, _, _, h => h
  | _ + 1, _, _, ⟨_, hu, h⟩ => hu.1.trans (epochs_le h)

theorem epochs_mono {r : ERun sys alg paths} {t t' : ℕ} (ht : t ≤ t') :
    ∀ {k s : ℕ}, r.EpochsBetween k s t → r.EpochsBetween k s t'
  | 0, _, h => le_trans h ht
  | _ + 1, _, ⟨u, hu, h⟩ => ⟨u, hu, epochs_mono ht h⟩

theorem epochs_snoc {r : ERun sys alg paths} {t t' : ℕ} (h' : r.Epoch t t') :
    ∀ {k s : ℕ}, r.EpochsBetween k s t → r.EpochsBetween (k + 1) s t'
  | 0, _, h => ⟨t', ⟨le_trans h h'.1, fun i => by
      obtain ⟨a, b, h1, h2⟩ := h'.2 i
      exact ⟨a, b, le_trans h h1, h2⟩⟩, le_rfl⟩
  | _ + 1, _, ⟨u, hu, h⟩ => ⟨u, hu, epochs_snoc h' h⟩

theorem epochs_congr {r r' : ERun sys alg paths} {N t : ℕ} (he : ∀ k < N, r'.ev k = r.ev k)
    (hs : ∀ k ≤ N, r'.state k = r.state k) (ht : t ≤ N) :
    ∀ {k s : ℕ}, r.EpochsBetween k s t → r'.EpochsBetween k s t
  | 0, _, h => h
  | _ + 1, _, ⟨u, hu, h⟩ => ⟨u, ⟨hu.1, fun i => by
      obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := hu.2 i
      have hb : b < N := h3.trans_le ((epochs_le h).trans ht)
      refine ⟨a, b, h1, h2, h3, ?_, ?_⟩
      · unfold ERun.Looks; rw [he a (by omega), hs a (by omega)]; exact h4
      · unfold ERun.Completes; rw [he b hb, hs b hb.le]; exact h5⟩, epochs_congr he hs ht h⟩

end generic

/-- Six robots: the two leaders have colour `0`, the four followers colour `1`. -/
def col6 : Fin 6 → Fin 2 := ![0, 1, 1, 1, 1, 0]

/-- The abscissae with the left leader at `l` and the right one at `r`. -/
def gridX (l r : ℝ) : Fin 6 → ℝ := ![l, -2, -1, 0, 1, r]

/-- The heights with the left leader at `h` and robot `2` at `g`. -/
def gridY (h g : ℝ) : Fin 6 → ℝ := ![h, -(5 / 4), g, -(5 / 4), -(5 / 4), 0]

/-- The abscissae of the start. -/
def startX : Fin 6 → ℝ := gridX (-3) (2 + 1 / 20)

/-- The heights of the start: the left leader is a little lower than the right one. -/
def startY : Fin 6 → ℝ := gridY (-(1 / 8)) (-(1 / 2))

/-- The world of the counterexample. -/
def cexWorld : ColouredWorld := ⟨6, 2, col6, cexPos startX startY⟩

theorem startX_mono : StrictMono startX := by
  apply strictMono6 <;> norm_num [startX, gridX, Matrix.cons_val]

theorem cexWorld_wf : cexWorld.WellFormed :=
  ⟨by decide, cexPos_inj startX_mono, by
    show ∀ i : Fin 6, ∃ j, j ≠ i ∧ col6 j = col6 i
    decide⟩

/-- The world, with its conditions. -/
def cexW : SepWorld := ⟨cexWorld, cexWorld_wf⟩

/-- The event runs of the revised program on the instance, for the minimum move `δ`. -/
abbrev CexRun (δ : ℝ) := SepERun (axesAt δ) program cexW.1 cexW.junk

/-- The state `s` occurs in a run from the start with frames of the axes, after `K` epochs in which,
and after which, the robots of `M` have completed one more cycle. -/
def Occurs (δ : ℝ) (K : ℕ) (M : Finset (Fin 6)) (s : CexState δ) : Prop :=
  ∃ r : CexRun δ, r.c₀ = startConf (axesAt δ) cexWorld ∧
    (∀ t, FramesOk (framesValue (axesAt δ).frames) (r.adv t)) ∧
    ∃ N0 N, r.EpochsBetween K 0 N0 ∧ N0 ≤ N ∧ r.state N = s ∧
      ∀ i ∈ M, ∃ a b, N0 ≤ a ∧ a ≤ b ∧ b < N ∧ r.Looks a i ∧ r.Completes b i

theorem Occurs.congr {δ : ℝ} {K : ℕ} {M : Finset (Fin 6)} {s s' : CexState δ}
    (h : Occurs δ K M s) (e : s' = s) : Occurs δ K M s' := e ▸ h

theorem Occurs.forget {δ : ℝ} {K : ℕ} {M : Finset (Fin 6)} {s : CexState δ}
    (h : Occurs δ K M s) : Occurs δ K ∅ s := by
  obtain ⟨r, h0, hf, N0, N, h1, h2, h3, -⟩ := h
  exact ⟨r, h0, hf, N0, N, h1, h2, h3, by simp⟩

/-- When all robots have completed a cycle, one more epoch is finished. -/
theorem Occurs.epoch {δ : ℝ} {K : ℕ} {s : CexState δ} (h : Occurs δ K Finset.univ s) :
    Occurs δ (K + 1) ∅ s := by
  obtain ⟨r, h0, hf, N0, N, h1, h2, h3, h4⟩ := h
  exact ⟨r, h0, hf, N, N, epochs_snoc ⟨h2, fun i => h4 i (Finset.mem_univ i)⟩ h1, le_rfl, h3,
    by simp⟩

section glued

variable {δ : ℝ}

/-- The algorithm of the runs. -/
abbrev algo (δ : ℝ) := progAlg (axesAt δ) program 6 2 cexW.junk

/-- The paths of the runs. -/
abbrev ways (δ : ℝ) := colouredPaths (axesAt δ) 6 2

theorem glue_keeps (r : CexRun δ) {K N0 N : ℕ} {M : Finset (Fin 6)} (h1 : r.EpochsBetween K 0 N0)
    (h2 : N0 ≤ N)
    (h4 : ∀ i ∈ M, ∃ a b, N0 ≤ a ∧ a ≤ b ∧ b < N ∧ r.Looks a i ∧ r.Completes b i)
    (e : ℕ → Ev 6 P) (a : ℕ → PlaneAdv 6) (N' : ℕ) (hN : N ≤ N') :
    let g : CexRun δ := glue (sys := colouredSystem (axesAt δ) 6 2) (alg := algo δ)
      (paths := ways δ) r N e a
    g.EpochsBetween K 0 N0 ∧
    ∀ i ∈ M, ∃ a b, N0 ≤ a ∧ a ≤ b ∧ b < N' ∧ g.Looks a i ∧ g.Completes b i := by
  intro g
  have hs : ∀ k ≤ N, g.state k = r.state k := glue_state (sys := colouredSystem (axesAt δ) 6 2)
    (alg := algo δ) (paths := ways δ) r N e a
  have he : ∀ k < N, g.ev k = r.ev k := fun k hk => ite_eq_left hk
  refine ⟨epochs_congr he hs h2 h1, fun i hi => ?_⟩
  obtain ⟨x, y, k1, k2, k3, k4, k5⟩ := h4 i hi
  refine ⟨x, y, k1, k2, by omega, ?_, ?_⟩
  · unfold ERun.Looks; rw [he x (by omega), hs x (by omega)]; exact k4
  · unfold ERun.Completes; rw [he y k3, hs y k3.le]; exact k5

theorem Occurs.step {K : ℕ} {M : Finset (Fin 6)} {s : CexState δ} (h : Occurs δ K M s) (τ : ℝ)
    (e : Ev 6 P) : Occurs δ K M (s.run (algo δ) (ways δ) (stopAdv τ) e) := by
  obtain ⟨r, h0, hf, N0, N, h1, h2, rfl, h4⟩ := h
  obtain ⟨k1, k2⟩ := glue_keeps r h1 h2 h4 (fun _ => e) (fun _ => stopAdv τ) (N + 1) (by omega)
  exact ⟨glue (sys := colouredSystem (axesAt δ) 6 2) (alg := algo δ) (paths := ways δ) r N
    (fun _ => e) (fun _ => stopAdv τ), h0, glue_adv (sys := colouredSystem (axesAt δ) 6 2) (alg := algo δ) (paths := ways δ)
    r N _ _ _ hf fun _ => stopAdv_ok δ τ, N0, N + 1, k1, by omega,
    glue_succ (sys := colouredSystem (axesAt δ) 6 2) (alg := algo δ) (paths := ways δ)
      r N e (stopAdv τ), k2⟩

/-- A complete cycle of a waiting robot. -/
theorem Occurs.turn {K : ℕ} {M : Finset (Fin 6)} {s : CexState δ} (h : Occurs δ K M s) (τ : ℝ)
    (i : Fin 6) (hi : s.phase i = .idle) {y : P}
    (hy : ((s.run (algo δ) (ways δ) (stopAdv τ) (.look i)).run (algo δ) (ways δ) (stopAdv τ)
      (.compute i)).phase i = .moving y) :
    Occurs δ K (insert i M) (((s.run (algo δ) (ways δ) (stopAdv τ) (.look i)).run (algo δ) (ways δ)
      (stopAdv τ) (.compute i)).run (algo δ) (ways δ) (stopAdv τ) (.arrive i)) := by
  obtain ⟨r, h0, hf, N0, N, h1, h2, rfl, h4⟩ := h
  let e : ℕ → Ev 6 P := fun k => if k = 0 then .look i else if k = 1 then .compute i else .arrive i
  obtain ⟨k1, k2⟩ := glue_keeps r h1 h2 h4 e (fun _ => stopAdv τ) (N + 3) (by omega)
  let g : CexRun δ := glue (sys := colouredSystem (axesAt δ) 6 2) (alg := algo δ)
      (paths := ways δ) r N e (fun _ => stopAdv τ)
  have hev : ∀ u, g.ev (N + u) = e u := glue_ev (sys := colouredSystem (axesAt δ) 6 2)
    (alg := algo δ) (paths := ways δ) r N e _
  have had : ∀ u, g.adv (N + u) = stopAdv τ := fun u => ite_eq_right (by omega)
  have s0 : g.state N = r.state N := glue_state (sys := colouredSystem (axesAt δ) 6 2)
    (alg := algo δ) (paths := ways δ) r N e _ N le_rfl
  have s1 : g.state (N + 1) = (r.state N).run (algo δ) (ways δ) (stopAdv τ) (.look i) := by
    show (g.state (N + 0)).run _ _ (g.adv (N + 0)) (g.ev (N + 0)) = _
    rw [hev, had]; exact congrArg (fun s => EState.run (algo δ) (ways δ) (stopAdv τ) s _) s0
  have s2 : g.state (N + 2) = ((r.state N).run (algo δ) (ways δ) (stopAdv τ) (.look i)).run
      (algo δ) (ways δ) (stopAdv τ) (.compute i) := by
    show (g.state (N + 1)).run _ _ (g.adv (N + 1)) (g.ev (N + 1)) = _
    rw [hev, had]; exact congrArg (fun s => EState.run (algo δ) (ways δ) (stopAdv τ) s _) s1
  have s3 : g.state (N + 3) = (((r.state N).run (algo δ) (ways δ) (stopAdv τ) (.look i)).run
      (algo δ) (ways δ) (stopAdv τ) (.compute i)).run (algo δ) (ways δ) (stopAdv τ)
        (.arrive i) := by
    show (g.state (N + 2)).run _ _ (g.adv (N + 2)) (g.ev (N + 2)) = _
    rw [hev, had]; exact congrArg (fun s => EState.run (algo δ) (ways δ) (stopAdv τ) s _) s2
  refine ⟨g, h0, glue_adv (sys := colouredSystem (axesAt δ) 6 2) (alg := algo δ)
    (paths := ways δ) r N _ _ _ hf fun _ => stopAdv_ok δ τ, N0, N + 3, k1, by omega, s3, ?_⟩
  intro j hj
  rcases Finset.mem_insert.1 hj with rfl | hj
  · refine ⟨N, N + 2, h2, by omega, by omega, ⟨hev 0, ?_⟩, hev 2, y, ?_⟩
    · rw [s0]; exact hi
    · rw [s2]; exact hy
  · exact k2 j hj

theorem occurs_admitted {K : ℕ} {M : Finset (Fin 6)} {s : CexState δ} (h : Occurs δ K M s) :
    ∃ r : CexRun δ, EAdmitted (axesAt δ) cexW.1 r ∧
      ∃ N, r.EpochsBetween K 0 N ∧ r.state N = s := by
  obtain ⟨r, h0, hf, N0, N, h1, h2, rfl, h4⟩ := h
  obtain ⟨k1, -⟩ := glue_keeps r h1 h2 h4 tailEv (fun _ => stopAdv 1) N le_rfl
  exact ⟨glue (sys := colouredSystem (axesAt δ) 6 2) (alg := algo δ) (paths := ways δ) r N
    tailEv (fun _ => stopAdv 1), ⟨h0, glue_fair (sys := colouredSystem (axesAt δ) 6 2) (alg := algo δ)
    (paths := ways δ) r N _, glue_adv (sys := colouredSystem (axesAt δ) 6 2) (alg := algo δ)
    (paths := ways δ) r N _ _ _ hf fun _ => stopAdv_ok δ 1⟩, N, epochs_mono h2 k1,
    glue_state (sys := colouredSystem (axesAt δ) 6 2) (alg := algo δ) (paths := ways δ)
      r N _ _ N le_rfl⟩

end glued

/-! ## The states of the counterexample -/

/-- The state with abscissae `x`, heights `y` and pending targets `t`. -/
def stateOf (δ : ℝ) (x y : Fin 6 → ℝ) (t : Fin 6 → Option P) : CexState δ :=
  ⟨fun i => ((cexPos x y i, col6 i), col6 i), fun i => phaseOf δ (t i)⟩

/-- The robots can be at `(x, y)` with the pending targets `t`, after `K` epochs. -/
def Reach (δ : ℝ) (K : ℕ) (M : Finset (Fin 6)) (x y : Fin 6 → ℝ) (t : Fin 6 → Option P) : Prop :=
  Occurs δ K M (stateOf δ x y t)

/-- What robot `i` sees. -/
abbrev sees (x y : Fin 6 → ℝ) (i : Fin 6) : Seen 2 :=
  othersOf (fun j => (cexPos x y j, col6 j)) i

theorem reach_start (δ : ℝ) : Reach δ 0 ∅ startX startY (fun _ => none) := by
  obtain ⟨r, hr⟩ := exists_admitted (axesAt δ) program cexWorld cexW.junk (by decide)
  refine ⟨r, hr.1, hr.2.2, 0, 0, le_rfl, le_rfl, ?_, by simp⟩
  show (⟨r.c₀, fun _ => .idle⟩ : CexState δ) = _
  rw [hr.1]
  rfl

section states

variable {δ : ℝ} {K : ℕ} {M : Finset (Fin 6)} {x y : Fin 6 → ℝ} {t : Fin 6 → Option P}

/-- *Look* and *Compute* of a waiting robot give it the target `q`. -/
theorem state_look (i : Fin 6) (hi : t i = none) (τ : ℝ) {D q : P}
    (hD : worldDest 1 (cexPos x y i) (sees x y i) = D)
    (hq : q = D ∧ τ = 1 ∨ 0 ≤ τ ∧ τ < 1 ∧ δ ≤ τ * dist (cexPos x y i) D ∧
      q = cexPos x y i + τ • (D - cexPos x y i)) :
    ((stateOf δ x y t).run (algo δ) (ways δ) (stopAdv τ) (.look i)).run (algo δ) (ways δ)
      (stopAdv τ) (.compute i) = stateOf δ x y (Function.update t i (some q)) := by
  have hp : (stateOf δ x y t).phase i = .idle := by
    show phaseOf δ (t i) = _
    rw [hi]; rfl
  have hl := program_look δ (stopAdv τ) (fun j => (cexPos x y j, col6 j)) i (stopAdv_ok δ τ)
  have hR : ((stopAdv τ).frames i).R 0 0 = 1 := by simp [stopAdv, compassFrame]
  rw [hR] at hl
  have e := run_look_compute (alg := algo δ) (paths := ways δ) _ (stopAdv τ) (stopAdv τ) i hp
  refine e.trans (EState.ext' (update_ext rfl fun _ _ => rfl) (update_ext ?_ fun j hj => ?_)).symm
  · show phaseOf δ (Function.update t i (some q) i) = _
    rw [Function.update_self]
    refine congrArg Phase.moving ?_
    rw [← stop_eq hq, ← hD, ← hl]
    rfl
  · show phaseOf δ (Function.update t i (some q) j) = phaseOf δ (t j)
    rw [Function.update_of_ne hj]

theorem conf_update (δ : ℝ) (x y : Fin 6 → ℝ) (t : Fin 6 → Option P) (i : Fin 6) (a b : ℝ) :
    (stateOf δ (Function.update x i a) (Function.update y i b) t).conf =
      Function.update (stateOf δ x y t).conf i
        ((pt a b, ((stateOf δ x y t).conf i).1.2), ((stateOf δ x y t).conf i).2) := by
  refine update_ext ?_ fun j hj => ?_
  · show ((pt (Function.update x i a i) (Function.update y i b i), col6 i), col6 i) = _
    rw [Function.update_self, Function.update_self]; rfl
  · show ((pt (Function.update x i a j) (Function.update y i b j), col6 j), col6 j) = _
    rw [Function.update_of_ne hj, Function.update_of_ne hj]; rfl

theorem state_arrive (i : Fin 6) (a b τ : ℝ) (hi : t i = some (pt a b)) :
    (stateOf δ x y t).run (algo δ) (ways δ) (stopAdv τ) (.arrive i) =
      stateOf δ (Function.update x i a) (Function.update y i b) (Function.update t i none) := by
  have hp : (stateOf δ x y t).phase i = .moving (pt a b) := by
    show phaseOf δ (t i) = _
    rw [hi]; rfl
  have e := run_arrive (alg := algo δ) (paths := ways δ) _ (stopAdv τ) i (pt a b) hp
  refine e.trans (EState.ext' (conf_update δ x y t i a b) (update_ext ?_ fun j hj => ?_)).symm
  · show phaseOf δ (Function.update t i none i) = _
    rw [Function.update_self]; rfl
  · show phaseOf δ (Function.update t i none j) = phaseOf δ (t j)
    rw [Function.update_of_ne hj]

theorem Reach.look (h : Reach δ K M x y t) (i : Fin 6) (hi : t i = none) (τ : ℝ) {D q : P}
    (hD : worldDest 1 (cexPos x y i) (sees x y i) = D)
    (hq : q = D ∧ τ = 1 ∨ 0 ≤ τ ∧ τ < 1 ∧ δ ≤ τ * dist (cexPos x y i) D ∧
      q = cexPos x y i + τ • (D - cexPos x y i)) :
    Reach δ K M x y (Function.update t i (some q)) :=
  ((Occurs.step h τ (.look i)).step τ (.compute i)).congr (state_look i hi τ hD hq).symm

/-- A moving robot is seen at a point of its way. -/
theorem Reach.progress (h : Reach δ K M x y t) (i : Fin 6) {z : P} (hi : t i = some z) (a b : ℝ)
    (hq : pt a b ∈ segment ℝ (cexPos x y i) z) :
    Reach δ K M (Function.update x i a) (Function.update y i b) t := by
  have hp : (stateOf δ x y t).phase i = .moving z := by
    show phaseOf δ (t i) = _
    rw [hi]; rfl
  have h2 := Occurs.step h 1 (.progress i (pt a b))
  have e := run_progress (alg := algo δ) (paths := ways δ) _ (stopAdv 1) i z (pt a b) hp hq
  exact (h2.congr e.symm).congr (EState.ext' (conf_update δ x y t i a b) rfl)

/-- A moving robot ends its *Move*. -/
theorem Reach.arrive (h : Reach δ K M x y t) (i : Fin 6) (a b : ℝ) (hi : t i = some (pt a b)) :
    Reach δ K M (Function.update x i a) (Function.update y i b) (Function.update t i none) :=
  (Occurs.step h 1 (.arrive i)).congr (state_arrive i a b 1 hi).symm

/-- A waiting robot does a complete cycle. -/
theorem Reach.turn (h : Reach δ K M x y t) (i : Fin 6) (hi : t i = none) (τ : ℝ) {D : P} {a b : ℝ}
    (hD : worldDest 1 (cexPos x y i) (sees x y i) = D)
    (hq : pt a b = D ∧ τ = 1 ∨ 0 ≤ τ ∧ τ < 1 ∧ δ ≤ τ * dist (cexPos x y i) D ∧
      pt a b = cexPos x y i + τ • (D - cexPos x y i)) :
    Reach δ K (insert i M) (Function.update x i a) (Function.update y i b) t := by
  have e := state_look (δ := δ) i hi τ hD hq
  have h' := Occurs.turn h τ i (by show phaseOf δ (t i) = _; rw [hi]; rfl) (y := pt a b) (by
    rw [e]; show phaseOf δ (Function.update t i (some (pt a b)) i) = _
    rw [Function.update_self]; rfl)
  rw [e, state_arrive i a b τ (Function.update_self ..), Function.update_idem, ← hi,
    Function.update_eq_self] at h'
  exact h'

end states

/-! ## What a robot sees -/

section view

variable {x y : Fin 6 → ℝ}

theorem all_sees {i : Fin 6} {p : P × Fin 2 → Prop} :
    (∀ q ∈ sees x y i, p q) ↔ ∀ j, j ≠ i → p (cexPos x y j, col6 j) := by
  simp [sees, othersOf]

theorem ex_sees {i : Fin 6} {p : P × Fin 2 → Prop} :
    (∃ q ∈ sees x y i, p q) ↔ ∃ j, j ≠ i ∧ p (cexPos x y j, col6 j) := by
  simp [sees, othersOf]

/-- The positions do not depend on the colours; so the lemmas of `Async/Order.lean` apply. -/
theorem pos_sees (i : Fin 6) :
    pos (cexPos x y i) (sees x y i) = pos (cexPos x y i) (Async.sees x y i) := by
  simp only [pos, sees, Async.sees, othersOf, Finset.image_image]
  rfl

theorem all_pos6 {i : Fin 6} {p : P → Prop} :
    (∀ q ∈ pos (cexPos x y i) (sees x y i), p q) ↔ ∀ j, p (cexPos x y j) := by
  rw [pos_sees]; exact Async.all_pos6

theorem ex_pos6 {i : Fin 6} {p : P → Prop} :
    (∃ q ∈ pos (cexPos x y i) (sees x y i), p q) ↔ ∃ j, p (cexPos x y j) := by
  rw [pos_sees]; exact Async.ex_pos6

theorem pal_sees (i : Fin 6) : pal (sees x y i) = Finset.univ := by
  have key : ∀ (i : Fin 6) (c : Fin 2), ∃ j, j ≠ i ∧ col6 j = c := by decide
  ext c
  obtain ⟨j, hj, hc⟩ := key i c
  simp only [pal, sees, othersOf, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    iff_true]
  exact ⟨_, ⟨j, hj, rfl⟩, hc⟩

theorem card_sees (hx : StrictMono x) (i : Fin 6) : (sees x y i).card = 5 := by
  unfold sees othersOf
  rw [Finset.card_image_of_injective _ fun a b h => cexPos_inj hx (congrArg Prod.fst h),
    Finset.filter_ne' Finset.univ i, Finset.card_erase_of_mem (Finset.mem_univ _)]
  rfl

theorem not_shared (hx : StrictMono x) (i : Fin 6) : ¬ Shared (cexPos x y i) (sees x y i) := by
  unfold Shared
  simp only [ex_pos6]
  rintro ⟨j, k, hne, h⟩
  exact hne (by rw [hx.injective (show x j = x k by simpa [cexPos] using h)])

theorem scene6 (hx : StrictMono x) (i : Fin 6) :
    Scene (cexPos x y i) (col6 i) (sees x y i) :=
  scene_of_world cexWorld_wf (cexPos_inj hx) i

theorem dest_of (hx : StrictMono x) {i : Fin 6} {t : P}
    (h : Step 1 (cexPos x y i) (sees x y i) t) : worldDest 1 (cexPos x y i) (sees x y i) = t :=
  only_eq h fun _ h' => step_unique (.inl rfl) (scene6 hx i) h' h

/-- The rules on this instance: no shared column, two colours, six robots. -/
theorem step_sees (hx : StrictMono x) (i : Fin 6) (t : P) :
    Step 1 (cexPos x y i) (sees x y i) t ↔
      Sel (AllRow (cexPos x y i) (sees x y i) ∧
          ¬ ∃ α c, Equi 6 α c (pos (cexPos x y i) (sees x y i)))
        (Line (cexPos x y i) (sees x y i) t)
        (Sel (∃ α c, InFrame 6 α c (pos (cexPos x y i) (sees x y i)))
          (OnFrame 1 (cexPos x y i) (sees x y i) t) (Rise (cexPos x y i) (sees x y i) t)) := by
  have h2 : ¬ (Finset.univ : Finset (Fin 2)).card ≤ 1 := by decide
  unfold Step
  rw [pal_sees, card_sees hx]
  simp only [Sel, not_shared hx, h2, false_and, not_false_eq_true, true_and, false_or,
    show ¬ (5 : ℕ) = 3 by norm_num, show 5 + 1 = 6 from rfl]

/-- **Case `Line`**: all robots on the row `0`, not equidistant, and the way to the spot `z` free. -/
theorem dest_line (hx : StrictMono x) (hy : ∀ j, y j = 0) (i : Fin 6)
    (hne : ¬ ∃ α c : ℝ, ∀ k : Fin 6, x k = c + α * (k - 5 / 2)) {z : ℝ}
    (hz : 5 * z = (5 - (i : ℕ) : ℝ) * x 0 + (i : ℕ) * x 5)
    (hl : ∀ j < i, x j < z) (hr : ∀ j > i, z < x j) :
    worldDest 1 (cexPos x y i) (sees x y i) = pt z 0 := by
  have hrow : AllRow (cexPos x y i) (sees x y i) := by
    unfold AllRow; rw [all_sees]; intro j _; simp [cexPos, hy]
  have heq : ¬ ∃ α c, Equi 6 α c (pos (cexPos x y i) (sees x y i)) := by
    rintro ⟨α, c, h⟩; rw [pos_sees] at h; exact hne ⟨α, c, equi_gaps hx h⟩
  have hfree : ¬ ∃ q ∈ sees x y i, (q.1 0 - cexPos x y i 0) * (q.1 0 - z) ≤ 0 := by
    rw [ex_sees]
    rintro ⟨j, hj, h⟩
    simp only [cexPos, pt_zero] at h
    rcases lt_or_gt_of_ne hj with hj | hj
    · nlinarith [hx hj, hl j hj]
    · nlinarith [hx hj, hr j hj]
  have hi5 : ((5 - (i : ℕ) : ℕ) : ℝ) = 5 - (i : ℕ) := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hspot : IsSpot (pos (cexPos x y i) (sees x y i)) (cexPos x y i) (cexPos x y 0)
      (cexPos x y 5) z := by
    unfold IsSpot
    have e : cexPos x y i 0 = x i := by simp [cexPos]
    rw [pos_sees, e, leftOf_sees hx, rightOf_sees hx, hi5]
    simp only [cexPos, pt_zero]
    linarith
  refine dest_of hx ((step_sees hx i _).2 (.inl ⟨⟨hrow, heq⟩, by simp [cexPos, hy], ?_⟩))
  rw [ex_pos6]
  refine ⟨0, ?_⟩
  rw [ex_pos6]
  refine ⟨5, ?_, z, hspot, .inr ⟨hfree, by simp⟩⟩
  rw [all_pos6]
  intro j
  simp only [cexPos, pt_zero]
  exact ⟨hx.monotone (Fin.zero_le j), hx.monotone (Fin.le_last j)⟩

/-- **Case `Rise`**: the abscissae in no frame whose break is not complete, and not all robots on
one row. -/
theorem dest_rise (hx : StrictMono x) (i j0 j1 : Fin 6) (hj0 : y j0 = 0) (hj1 : y j1 < 0)
    (hy : ∀ j, y j ≤ 0) (hf : ¬ ∃ α c, InFrame 6 α c (pos (cexPos x y i) (sees x y i))) :
    worldDest 1 (cexPos x y i) (sees x y i) = pt (x i) 0 := by
  have hrow : ¬ AllRow (cexPos x y i) (sees x y i) := by
    unfold AllRow; rw [all_sees]; intro h
    have h' : ∀ j, y j = y i := fun j => by
      by_cases hj : j = i
      · rw [hj]
      · simpa [cexPos] using h j hj
    linarith [h' j0, h' j1]
  refine dest_of hx ((step_sees hx i _).2 (.inr ⟨fun h => hrow h.1, .inr ⟨hf, ?_, ?_, ?_⟩⟩))
  · simp [cexPos]
  · rw [ex_pos6]; exact ⟨j0, by simp [cexPos, hj0]⟩
  · rw [all_pos6]; intro j; simpa [cexPos] using hy j

/-! ## Frames on this instance -/

/-- Robots in the order of their abscissae are on the columns of a frame in this order. -/
theorem frame6 (hx : StrictMono x) {i : Fin 6} {α c : ℝ}
    (h : IsFrame 6 α c (pos (cexPos x y i) (sees x y i))) (k : Fin 6) :
    FCol 6 k ((x k - c) / α) := by
  have h' : ∀ k : Fin 6, ∃ j : Fin 6, FCol 6 k ((x j - c) / α) := fun k => by
    have := h.2 k k.isLt
    rw [ex_pos6] at this
    obtain ⟨j, hj⟩ := this
    exact ⟨j, by unfold FCol; simpa [cexPos] using hj⟩
  choose f hf using h'
  have hm : StrictMono f := by
    intro a b hab
    have := (hf a).lt (by norm_num) (hf b) hab
    rw [div_lt_div_iff_of_pos_right h.1] at this
    exact hx.lt_iff_lt.1 (by linarith)
  have hid : f = id := (hm.range_inj_of_wellFoundedLT strictMono_id).1 (by
    rw [Set.range_id, (Finite.injective_iff_surjective.1 hm.injective).range_eq])
  have := hf k
  rwa [hid] at this

theorem frame_gaps (hx : StrictMono x) {i : Fin 6} {α c : ℝ}
    (h : IsFrame 6 α c (pos (cexPos x y i) (sees x y i))) (k : Fin 6) (h0 : k ≠ 0) (h5 : k ≠ 5) :
    x k = c + α * (k - 5 / 2) := by
  rcases frame6 hx h k with ⟨hb, -⟩ | ⟨-, e⟩
  · exfalso
    rw [base6, half6] at hb
    rcases hb with hb | hb
    · have : ((k : ℕ) : ℝ) = (5 : ℕ) := by push_cast; linarith
      exact h5 (Fin.ext (Nat.cast_injective this))
    · have : ((k : ℕ) : ℝ) = (0 : ℕ) := by push_cast; linarith
      exact h0 (Fin.ext (Nat.cast_injective this))
  · rw [half6, div_eq_iff h.1.ne'] at e
    linarith

/-- The followers are on the columns `s - 2a, …, s + a` and the leaders at their bases `s - 3a` and
`s + 2a` in the sense of `Wide`. -/
structure Framed (x : Fin 6 → ℝ) (s a : ℝ) : Prop where
  ha : 0 < a
  h1 : x 1 = s - 2 * a
  h2 : x 2 = s - a
  h3 : x 3 = s
  h4 : x 4 = s + a
  w0 : Wide ((x 0 - (s - a / 2)) / a) (-(5 / 2))
  w5 : Wide ((x 5 - (s - a / 2)) / a) (5 / 2)

namespace Framed

variable {s a : ℝ}

theorem mono (h : Framed x s a) : StrictMono x := by
  have ha := h.ha
  have n0 := (abs_le.1 h.w0.abs).2
  have n5 := (abs_le.1 h.w5.abs).1
  have e0 : (x 0 - (s - a / 2)) / a ≤ -2 := by linarith
  have e5 : 2 ≤ (x 5 - (s - a / 2)) / a := by linarith
  rw [div_le_iff₀ ha] at e0
  rw [le_div_iff₀ ha] at e5
  refine strictMono6 ?_ ?_ ?_ ?_ ?_
  · rw [h.h1]; linarith
  · rw [h.h1, h.h2]; linarith
  · rw [h.h2, h.h3]; linarith
  · rw [h.h3, h.h4]; linarith
  · rw [h.h4]; linarith

theorem isFrame (h : Framed x s a) (i : Fin 6) :
    IsFrame 6 a (s - a / 2) (pos (cexPos x y i) (sees x y i)) := by
  have ha := h.ha
  refine ⟨ha, fun k hk => ?_⟩
  rw [ex_pos6]
  refine ⟨⟨k, hk⟩, ?_⟩
  have e : cexPos x y ⟨k, hk⟩ 0 = x ⟨k, hk⟩ := by simp [cexPos]
  rw [e, half6]
  have hin : ∀ (j : Fin 6), j ≠ 0 → j ≠ 5 → x j = s + ((j : ℕ) - 3) * a →
      Sel (Base 6 ((j : ℕ) - 5 / 2)) (Wide ((x j - (s - a / 2)) / a) ((j : ℕ) - 5 / 2))
        ((x j - (s - a / 2)) / a = (j : ℕ) - 5 / 2) := by
    intro j j0 j5 hj
    refine .inr ⟨?_, ?_⟩
    · rw [base6]
      rintro (hb | hb)
      · have : ((j : ℕ) : ℝ) = (5 : ℕ) := by push_cast; linarith
        exact j5 (Fin.ext (Nat.cast_injective this))
      · have : ((j : ℕ) : ℝ) = (0 : ℕ) := by push_cast; linarith
        exact j0 (Fin.ext (Nat.cast_injective this))
    · rw [div_eq_iff ha.ne', hj]; ring
  interval_cases k
  · refine .inl ⟨(base6 _).2 (.inr (by norm_num)), ?_⟩
    have := h.w0
    simpa using this
  · exact hin 1 (by decide) (by decide) (by rw [h.h1]; norm_num; ring)
  · exact hin 2 (by decide) (by decide) (by rw [h.h2]; norm_num; ring)
  · exact hin 3 (by decide) (by decide) (by rw [h.h3]; norm_num)
  · exact hin 4 (by decide) (by decide) (by rw [h.h4]; norm_num)
  · refine .inl ⟨(base6 _).2 (.inl (by norm_num)), ?_⟩
    have := h.w5
    have e' : (((5 : ℕ) : ℝ) - 5 / 2) = 5 / 2 := by norm_num
    rw [e']
    exact this

theorem unique (h : Framed x s a) {i : Fin 6} {α c : ℝ}
    (hg : IsFrame 6 α c (pos (cexPos x y i) (sees x y i))) : α = a ∧ c = s - a / 2 := by
  have e1 := frame_gaps h.mono hg 1 (by decide) (by decide)
  have e2 := frame_gaps h.mono hg 2 (by decide) (by decide)
  rw [h.h1] at e1
  rw [h.h2] at e2
  norm_num at e1 e2
  constructor <;> linarith

/-- The break is not complete: the left leader is not at `a/2` from its base. -/
theorem inFrame (h : Framed x s a) (i : Fin 6)
    (h0 : |(x 0 - (s - a / 2)) / a - -(5 / 2)| ≠ 1 / 2) :
    InFrame 6 a (s - a / 2) (pos (cexPos x y i) (sees x y i)) := by
  refine ⟨h.isFrame i, fun hb => h0 ?_⟩
  unfold Broken at hb
  rw [all_pos6] at hb
  have e : cexPos x y 0 0 = x 0 := by simp [cexPos]
  have := hb 0 (-(5 / 2)) ((base6 _).2 (.inr rfl)) (by rw [e]; exact h.w0)
  rw [e] at this
  exact this.1

/-- In a frame whose break is not complete, a robot that does not see a row to equalise follows
`GridStep`. -/
theorem step_iff (h : Framed x s a) (i : Fin 6)
    (h0 : |(x 0 - (s - a / 2)) / a - -(5 / 2)| ≠ 1 / 2)
    (hrow : ¬ AllRow (cexPos x y i) (sees x y i) ∨
      ∃ α c, Equi 6 α c (pos (cexPos x y i) (sees x y i))) (t : P) :
    Step 1 (cexPos x y i) (sees x y i) t ↔
      GridStep 1 6 Finset.univ (unitView a (s - a / 2) (y i) (sees x y i))
        ((x i - (s - a / 2)) / a) (unit a (s - a / 2) (y i) t) := by
  have h1 : ¬ (AllRow (cexPos x y i) (sees x y i) ∧
      ¬ ∃ α c, Equi 6 α c (pos (cexPos x y i) (sees x y i))) := by
    rintro ⟨e, e'⟩
    exact hrow.elim (fun f => f e) e'
  have ex : ∃ α c, InFrame 6 α c (pos (cexPos x y i) (sees x y i)) := ⟨_, _, h.inFrame i h0⟩
  have hy : cexPos x y i 1 = y i := by simp [cexPos]
  have hu : (unit a (s - a / 2) (y i) (cexPos x y i)).1 = (x i - (s - a / 2)) / a := by
    simp [unit, cexPos]
  rw [step_sees h.mono]
  unfold Sel
  simp only [h1, false_and, not_false_eq_true, true_and, false_or, ex, not_true_eq_false, or_false]
  unfold OnFrame
  rw [card_sees h.mono, pal_sees, hy]
  constructor
  · rintro ⟨α, c, hg, hs⟩
    obtain ⟨rfl, rfl⟩ := h.unique hg.1
    rwa [hu] at hs
  · intro hs
    exact ⟨_, _, h.inFrame i h0, by rwa [hu]⟩

/-- The destination, from the rules in grid units. -/
theorem dest (h : Framed x s a) (i : Fin 6)
    (h0 : |(x 0 - (s - a / 2)) / a - -(5 / 2)| ≠ 1 / 2)
    (hrow : ¬ AllRow (cexPos x y i) (sees x y i) ∨
      ∃ α c, Equi 6 α c (pos (cexPos x y i) (sees x y i))) {p q : ℝ}
    (hs : GridStep 1 6 Finset.univ (unitView a (s - a / 2) (y i) (sees x y i))
      ((x i - (s - a / 2)) / a) (p, q)) :
    worldDest 1 (cexPos x y i) (sees x y i) = pt (s - a / 2 + a * p) (y i + a * q) := by
  have ha' := h.ha.ne'
  refine dest_of h.mono ((h.step_iff i h0 hrow _).2 ?_)
  have e : unit a (s - a / 2) (y i) (pt (s - a / 2 + a * p) (y i + a * q)) = (p, q) := by
    unfold unit; ext <;> simp <;> field_simp
  rwa [e]

theorem unit_foll (h : Framed x s a) (v : ℝ) (j : Fin 6) (k : ℝ) (hx : x j = s + (k - 3) * a) :
    unit a (s - a / 2) v (cexPos x y j) = (k - 5 / 2, (y j - v) / a) := by
  have := h.ha.ne'
  unfold unit
  ext
  · simp only [cexPos, pt_zero, hx]; field_simp; ring
  · simp only [cexPos, pt_one]

end Framed

end view

/-! ## The robots in grid units -/

/-- The other robots, seen by a leader: the followers at the heights `g, g', g, g`, the other leader at
`(u', h')`. -/
def leadQ (g g' u' h' : ℝ) : GridView 2 :=
  {((-(3 / 2), g), 1), ((-(1 / 2), g'), 1), ((1 / 2, g), 1), ((3 / 2, g), 1), ((u', h'), 0)}

theorem all_leadQ {g g' u' h' : ℝ} {p : (ℝ × ℝ) × Fin 2 → Prop} :
    (∀ q ∈ leadQ g g' u' h', p q) ↔ p ((-(3 / 2), g), 1) ∧ p ((-(1 / 2), g'), 1) ∧
      p ((1 / 2, g), 1) ∧ p ((3 / 2, g), 1) ∧ p ((u', h'), 0) := by
  simp only [leadQ, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]

theorem ex_leadQ {g g' u' h' : ℝ} {p : (ℝ × ℝ) × Fin 2 → Prop} :
    (∃ q ∈ leadQ g g' u' h', p q) ↔ p ((-(3 / 2), g), 1) ∨ p ((-(1 / 2), g'), 1) ∨
      p ((1 / 2, g), 1) ∨ p ((3 / 2, g), 1) ∨ p ((u', h'), 0) := by
  simp only [leadQ, Finset.exists_mem_insert, Finset.mem_singleton, exists_eq_left]

/-- What robot `2` sees: the other followers `3/4` lower, the leaders at `(u, h)` and `(u', h')`. -/
def footQ (u h u' h' : ℝ) : GridView 2 :=
  {((-(3 / 2), -(3 / 4)), 1), ((1 / 2, -(3 / 4)), 1), ((3 / 2, -(3 / 4)), 1), ((u, h), 0),
    ((u', h'), 0)}

theorem all_footQ {u h u' h' : ℝ} {p : (ℝ × ℝ) × Fin 2 → Prop} :
    (∀ q ∈ footQ u h u' h', p q) ↔ p ((-(3 / 2), -(3 / 4)), 1) ∧ p ((1 / 2, -(3 / 4)), 1) ∧
      p ((3 / 2, -(3 / 4)), 1) ∧ p ((u, h), 0) ∧ p ((u', h'), 0) := by
  simp only [footQ, Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]

theorem ex_footQ {u h u' h' : ℝ} {p : (ℝ × ℝ) × Fin 2 → Prop} :
    (∃ q ∈ footQ u h u' h', p q) ↔ p ((-(3 / 2), -(3 / 4)), 1) ∨ p ((1 / 2, -(3 / 4)), 1) ∨
      p ((3 / 2, -(3 / 4)), 1) ∨ p ((u, h), 0) ∨ p ((u', h'), 0) := by
  simp only [footQ, Finset.exists_mem_insert, Finset.mem_singleton, exists_eq_left]

theorem all_pts {Q : GridView 2} {u : ℝ} {p : ℝ × ℝ → Prop} :
    (∀ q ∈ pts Q u, p q) ↔ p (u, 0) ∧ ∀ q ∈ Q, p q.1 := by
  simp only [pts, Finset.forall_mem_insert, Finset.forall_mem_image]

/-- The columns of the followers. -/
def Mid (u : ℝ) : Prop := u = -(3 / 2) ∨ u = -(1 / 2) ∨ u = 1 / 2 ∨ u = 3 / 2

theorem mid_a : Mid (-(3 / 2)) := .inl rfl
theorem mid_b : Mid (-(1 / 2)) := .inr (.inl rfl)
theorem mid_c : Mid (1 / 2) := .inr (.inr (.inl rfl))
theorem mid_d : Mid (3 / 2) := .inr (.inr (.inr rfl))

theorem Mid.inner {u : ℝ} (h : Mid u) : Inner 6 u := by
  intro b hb hw
  have := abs_le.1 hw.abs
  rw [base6] at hb
  rcases hb with rfl | rfl <;> rcases h with rfl | rfl | rfl | rfl <;> norm_num at this

theorem not_inner {u b : ℝ} (hb : Base 6 b) (h : Wide u b) : ¬ Inner 6 u := fun hi => hi b hb h

theorem rk0' : rk (Finset.univ : Finset (Fin 2)) 0 = 1 := by unfold rk; decide
theorem rk1' : rk (Finset.univ : Finset (Fin 2)) 1 = 2 := by unfold rk; decide

/-- A leader at its base or outside gives no signal. -/
theorem not_signals {Q : GridView 2} {b u v Ξ : ℝ} {l : ℝ × ℝ} {k : ℕ} (hb : Base 6 b)
    (hu : Mid u) (hl : 0 ≤ (l.1 - b) * b) : ¬ Signals 6 Finset.univ Q b l Ξ (u, v) k := by
  rintro ⟨e, h1, h2, ho, hf, -⟩
  obtain ⟨hs, ha0, ha1⟩ := ang_lt hb ho hf h2 h1 hu
  have hc : 0 < Real.cos (ang 6 2 b u k) := Real.cos_pos_of_mem_Ioo ⟨by linarith, ha1⟩
  have e1 : l.1 - b = Real.sign (u - b) * (Real.cos (ang 6 2 b u k) / 3) := by
    rw [e]; simp [sig]
  rw [e1] at hl
  have : Real.sign (u - b) * b < 0 := by
    rcases lt_trichotomy (u - b) 0 with hn | hn | hn
    · rw [Real.sign_of_neg hn]; nlinarith
    · rw [hn] at hs; norm_num at hs
    · rw [Real.sign_of_pos hn]; nlinarith
  nlinarith

theorem not_activeAt {Q : GridView 2} {b Ξ : ℝ} {l : ℝ × ℝ} (hQ : ∀ q ∈ Q, Foll 6 q.1.1 → Mid q.1.1)
    (hb : Base 6 b) (hl : 0 ≤ (l.1 - b) * b) : ¬ ActiveAt 6 Finset.univ Q b l Ξ := by
  rintro ⟨q, hq, k, hs, -⟩
  exact not_signals hb (hQ q hq hs.2.2.2.2.1) hl hs

/-- The two leaders of a frame, `u` at the base `b` and `u'` at the base `-b`, both at the base or
outside of it, and the followers at the heights `g, g', g, g` relative to the first leader. -/
structure Leads (b u u' g g' h' : ℝ) : Prop where
  hb : Base 6 b
  hw : Wide u b
  hw' : Wide u' (-b)
  ho : 0 ≤ (u - b) * b
  ho' : 0 ≤ (u' - -b) * -b
  g0 : -2 < g
  g1 : g < 0
  gh : g ≠ h'
  gg : 1 / 2 < |g - g'|

namespace Leads

variable {b u u' g g' h' : ℝ}

theorem hb' (h : Leads b u u' g g' h') : Base 6 (-b) := (base_neg 6 b).2 h.hb

theorem ne (h : Leads b u u' g g' h') : -b ≠ b := by
  have := h.hb
  rw [base6] at this; rcases this with rfl | rfl <;> norm_num

theorem lead (h : Leads b u u' g g' h') :
    ∀ q ∈ leadQ g g' u' h', ∀ b', Base 6 b' → Wide q.1.1 b' → q = ((u', h'), 0) ∧ b' = -b := by
  rw [all_leadQ]
  refine ⟨fun b' hb hw => ?_, fun b' hb hw => ?_, fun b' hb hw => ?_, fun b' hb hw => ?_,
    fun b' hb hw => ⟨rfl, wide_unique (by norm_num) hb h.hb' hw h.hw'⟩⟩
  · exact absurd hw (mid_a.inner b' hb)
  · exact absurd hw (mid_b.inner b' hb)
  · exact absurd hw (mid_c.inner b' hb)
  · exact absurd hw (mid_d.inner b' hb)

theorem mids (h : Leads b u u' g g' h') : ∀ q ∈ leadQ g g' u' h', Inner 6 q.1.1 → Mid q.1.1 := by
  rw [all_leadQ]
  exact ⟨fun _ => mid_a, fun _ => mid_b, fun _ => mid_c, fun _ => mid_d,
    fun hi => absurd hi (not_inner h.hb' h.hw')⟩

theorem inner_pts (h : Leads b u u' g g' h') : ∀ p ∈ pts (leadQ g g' u' h') u, Inner 6 p.1 →
    p = (-(1 / 2), g') ∨ p.2 = g := by
  rw [all_pts, all_leadQ]
  exact ⟨fun hi => absurd hi (not_inner h.hb h.hw), fun _ => .inr rfl, fun _ => .inl rfl,
    fun _ => .inr rfl, fun _ => .inr rfl, fun hi => absurd hi (not_inner h.hb' h.hw')⟩

theorem crowd (h : Leads b u u' g g' h') {v : ℝ} (hc : Crowd 6 (pts (leadQ g g' u' h') u) v) :
    v = g := by
  obtain ⟨p, hp, p', hp', hne, hi, hi', rfl, e⟩ := hc
  rcases h.inner_pts p hp hi with h1 | h1
  · rcases h.inner_pts p' hp' hi' with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [← e, h2]
  · exact h1

theorem high (h : Leads b u u' g g' h') {v : ℝ} :
    High 6 (pts (leadQ g g' u' h') u) v ↔ g + 1 / 2 ≤ v ∧ g' + 1 / 2 ≤ v := by
  unfold High
  rw [all_pts, all_leadQ]
  constructor
  · rintro ⟨-, h1, h2, -⟩
    exact ⟨h1 mid_a.inner, h2 mid_b.inner⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun hi => absurd hi (not_inner h.hb h.hw), fun _ => h1, fun _ => h2, fun _ => h1,
      fun _ => h1, fun hi => absurd hi (not_inner h.hb' h.hw')⟩

theorem mem (_ : Leads b u u' g g' h') :
    (((u', h'), 0) : (ℝ × ℝ) × Fin 2) ∈ leadQ g g' u' h' := by simp [leadQ]

theorem other (h : Leads b u u' g g' h') : Other 6 b (((u', h'), 0) : (ℝ × ℝ) × Fin 2) :=
  ⟨-b, h.hb', h.ne, h.hw'⟩

theorem other_eq (h : Leads b u u' g g' h') {l : (ℝ × ℝ) × Fin 2} (hl : l ∈ leadQ g g' u' h')
    (ho : Other 6 b l) : l = ((u', h'), 0) := by
  obtain ⟨b', hb', -, hw⟩ := ho
  exact (h.lead l hl b' hb' hw).1

/-- No signal, no service and no final phase: the leader breaks the grid. -/
theorem gridStep (h : Leads b u u' g g' h') {t : ℝ × ℝ}
    (hs : UpStep 1 6 (leadQ g g' u' h') b u t) :
    GridStep 1 6 Finset.univ (leadQ g g' u' h') u t := by
  have hfoll : ∀ q ∈ leadQ g g' u' h', Tight 6 (pts (leadQ g g' u' h') u) →
      Foll 6 q.1.1 → Mid q.1.1 := by
    intro q hq ht hf
    refine h.mids q hq fun b' hb' hw => hf b' hb' ?_
    exact ht _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq)) b' hb' hw
  have hact : ¬ (Tight 6 (pts (leadQ g g' u' h') u) ∧
      ∃ Ξ, ActiveAt 6 Finset.univ (leadQ g g' u' h') b (u, 0) Ξ) := by
    rintro ⟨ht, Ξ, ha⟩
    exact not_activeAt (fun q hq => hfoll q hq ht) h.hb h.ho ha
  have hskew : ¬ OtherSkew 6 Finset.univ (leadQ g g' u' h') b u := by
    rintro ⟨b', hb', -, l, hl, hw, -, hc, -⟩
    obtain ⟨rfl, -⟩ := h.lead l hl b' hb' hw
    exact h.gh (h.crowd hc).symm
  refine .inr ⟨not_inner h.hb h.hw, b, h.hb, h.hw, .inr ⟨hact, .inr ⟨?_, .inr ⟨hskew, ?_⟩⟩⟩⟩
  · rintro ⟨-, hc⟩
    exact absurd (h.crowd hc) h.g1.ne'
  by_cases ht : Tight 6 (pts (leadQ g g' u' h') u)
  swap
  · exact .inl ⟨ht, hs⟩
  refine .inr ⟨not_not.2 ht, .inr ⟨?_, .inr ⟨?_, .inr ⟨?_, hs⟩⟩⟩⟩
  · rintro ⟨Ξ, ⟨hg, h1, h2, -⟩, -⟩
    have h1' : (0 : ℝ) ≤ Ξ := h1
    have h2' : |u - b| ^ 2 + (0 - Ξ) ^ 2 ≤ (1 / 3) ^ 2 := h2
    have hΞ : Ξ ≤ 1 / 3 := by nlinarith [sq_nonneg |u - b|]
    rw [all_leadQ] at hg
    have hor : g = Ξ ∨ g = row Ξ (rk (Finset.univ : Finset (Fin 2)) 1) := by
      have := h.hb
      rw [base6] at this
      rcases this with rfl | rfl
      · exact hg.2.2.2.1 mid_d.inner.foll (by unfold Own; norm_num)
      · exact hg.1 mid_a.inner.foll (by unfold Own; norm_num)
    have := h.g0
    have := h.g1
    rcases hor with e | e
    · linarith
    · rw [rk1'] at e; unfold row at e; push_cast at e; linarith
  · rintro ⟨Ξ, b', hb', hne, l, hl, hn, ha⟩
    obtain ⟨rfl, rfl⟩ := h.lead l hl b' hb' (wide_of_near hn)
    exact not_activeAt (fun q hq => hfoll q hq ht) h.hb' h.ho' ha
  · rintro ⟨Ξ, ⟨-, hp, -⟩, -⟩
    rw [all_leadQ] at hp
    have k1 := (hp.1 mid_a.inner.foll).1
    have k2 := (hp.2.1 mid_b.inner.foll).1
    unfold off at k1 k2
    simp only [abs_le] at k1 k2
    have := h.gg
    rcases abs_cases (g - g') with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at this <;> linarith [k1.1, k1.2, k2.1, k2.2]

theorem sign_ne (h : Leads b u u' g g' h') : b ≠ 0 := by
  have := h.hb
  rw [base6] at this; rcases this with rfl | rfl <;> norm_num

/-- Both leaders are high and at one height: the leader goes out. -/
theorem goes_out (h : Leads b u u' g g' h') (h1 : g + 1 / 2 ≤ 0) (h2 : g' + 1 / 2 ≤ 0)
    (h3 : h' = 0) : GridStep 1 6 Finset.univ (leadQ g g' u' h') u (b + Real.sign b / 2, 0) := by
  refine h.gridStep (.inr ⟨?_, .inr ⟨?_, ?_⟩⟩)
  · rintro (h' | ⟨l, hl, ho, hh⟩)
    · exact h' (h.high.2 ⟨h1, h2⟩)
    · rw [h.other_eq hl ho] at hh; exact hh.ne' h3
  · rintro ⟨l, hl, ho, hh⟩
    rw [h.other_eq hl ho] at hh; exact hh.ne h3
  · unfold outward; rw [ite_eq_right h.sign_ne]

/-- The leader is high and the other leader lower: it waits. -/
theorem waits (h : Leads b u u' g g' h') (h1 : g + 1 / 2 ≤ 0) (h2 : g' + 1 / 2 ≤ 0)
    (h3 : h' < 0) : GridStep 1 6 Finset.univ (leadQ g g' u' h') u (u, 0) := by
  refine h.gridStep (.inr ⟨?_, .inl ⟨⟨_, h.mem, h.other, h3⟩, rfl⟩⟩)
  rintro (h' | ⟨l, hl, ho, hh⟩)
  · exact h' (h.high.2 ⟨h1, h2⟩)
  · rw [h.other_eq hl ho] at hh; exact hh.not_gt h3

/-- A follower is less than `1/2` below the leader, which is off its base: it returns. -/
theorem goes_back (h : Leads b u u' g g' h') (h2 : 0 < g' + 1 / 2) (hu : u ≠ b) :
    GridStep 1 6 Finset.univ (leadQ g g' u' h') u (b, 0) :=
  h.gridStep (.inl ⟨.inl fun h' => h2.not_ge (h.high.1 h').2, .inl ⟨hu, rfl⟩⟩)

/-- The leader is in its base column and the other leader is higher: it goes up to its height. -/
theorem goes_up (h : Leads b u u' g g' h') (h1 : g + 1 / 2 ≤ h') (h2 : g' + 1 / 2 ≤ h')
    (h3 : 0 < h') (hu : u = b) : GridStep 1 6 Finset.univ (leadQ g g' u' h') u (b, h') :=
  h.gridStep (.inl ⟨.inr ⟨_, h.mem, h.other, h3⟩, .inr ⟨not_not.2 hu,
    .inl ⟨⟨_, h.mem, h.other, h.high.2 ⟨h1, h2⟩⟩, _, h.mem, h.other, h.high.2 ⟨h1, h2⟩, rfl⟩⟩⟩)

end Leads

/-! ### Robot `2`, which takes the first colour for its own -/

/-- The leaders, as robot `2` sees them: at their bases or outside, and higher than `1/4`. -/
structure Seen2 (u h u' h' : ℝ) : Prop where
  n : Near u (-(5 / 2))
  n' : Near u' (5 / 2)
  o : u ≤ -(5 / 2)
  o' : 5 / 2 ≤ u'
  hh : 1 / 4 < h
  hh' : 1 / 4 < h'

namespace Seen2

variable {u h u' h' : ℝ}

theorem base_l : Base 6 (-(5 / 2)) := (base6 _).2 (.inr rfl)
theorem base_r : Base 6 (5 / 2) := (base6 _).2 (.inl rfl)

theorem lead (s : Seen2 u h u' h') : ∀ q ∈ footQ u h u' h', ∀ b, Base 6 b → Wide q.1.1 b →
    (q = ((u, h), 0) ∧ b = -(5 / 2)) ∨ (q = ((u', h'), 0) ∧ b = 5 / 2) := by
  rw [all_footQ]
  exact ⟨fun b hb hw => absurd hw (mid_a.inner b hb), fun b hb hw => absurd hw (mid_c.inner b hb),
    fun b hb hw => absurd hw (mid_d.inner b hb),
    fun b hb hw => .inl ⟨rfl, wide_unique (by norm_num) hb base_l hw (wide_of_near s.n)⟩,
    fun b hb hw => .inr ⟨rfl, wide_unique (by norm_num) hb base_r hw (wide_of_near s.n')⟩⟩

theorem out (s : Seen2 u h u' h') : ∀ q ∈ footQ u h u' h', ∀ b, Base 6 b → Near q.1.1 b →
    q.2 = 0 ∧ 0 ≤ (q.1.1 - b) * b ∧ 1 / 4 < q.1.2 := by
  intro q hq b hb hn
  have o := s.o
  have o' := s.o'
  rcases s.lead q hq b hb (wide_of_near hn) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, by show 0 ≤ (u - -(5 / 2)) * -(5 / 2); nlinarith, s.hh⟩
  · exact ⟨rfl, by show 0 ≤ (u' - 5 / 2) * (5 / 2); nlinarith, s.hh'⟩

theorem mids (s : Seen2 u h u' h') : ∀ q ∈ footQ u h u' h', Foll 6 q.1.1 →
    Mid q.1.1 ∧ q.1.2 = -(3 / 4) ∧ q.2 = 1 := by
  rw [all_footQ]
  exact ⟨fun _ => ⟨mid_a, rfl, rfl⟩, fun _ => ⟨mid_c, rfl, rfl⟩, fun _ => ⟨mid_d, rfl, rfl⟩,
    fun hf => absurd s.n (hf _ base_l), fun hf => absurd s.n' (hf _ base_r)⟩

/-- All robots, when robot `2` takes the colour `0` for its own. -/
def whole (u h u' h' : ℝ) : GridView 2 := insert ((-(1 / 2), 0), 0) (footQ u h u' h')

theorem mids' (s : Seen2 u h u' h') : ∀ q ∈ whole u h u' h', Foll 6 q.1.1 →
    q = ((-(1 / 2), 0), 0) ∨ (Mid q.1.1 ∧ q.1.2 = -(3 / 4) ∧ q.2 = 1) := by
  unfold whole
  rw [Finset.forall_mem_insert]
  exact ⟨fun _ => .inl rfl, fun q hq hf => .inr (s.mids q hq hf)⟩

theorem out' (s : Seen2 u h u' h') : ∀ q ∈ whole u h u' h', ∀ b, Base 6 b → Near q.1.1 b →
    q.2 = 0 ∧ 0 ≤ (q.1.1 - b) * b ∧ 1 / 4 < q.1.2 := by
  unfold whole
  rw [Finset.forall_mem_insert]
  exact ⟨fun b hb hn => absurd hn (mid_b.inner.foll b hb), s.out⟩

theorem off0 (Ξ : ℝ) : off Finset.univ Ξ ((((-(1 / 2) : ℝ), 0), 0) : (ℝ × ℝ) × Fin 2) = 3 / 2 - Ξ := by
  unfold off row; rw [rk0']; push_cast; ring

theorem off1 (Ξ : ℝ) {q : (ℝ × ℝ) × Fin 2} (h1 : q.1.2 = -(3 / 4)) (h2 : q.2 = 1) :
    off Finset.univ Ξ q = 7 / 4 - Ξ := by
  unfold off row; rw [h1, h2, rk1']; push_cast; ring

theorem in0 : (((-(1 / 2), 0), 0) : (ℝ × ℝ) × Fin 2) ∈ whole u h u' h' :=
  Finset.mem_insert_self _ _

theorem in1 : (((-(3 / 2), -(3 / 4)), 1) : (ℝ × ℝ) × Fin 2) ∈ whole u h u' h' :=
  Finset.mem_insert_of_mem (by simp [footQ])

theorem in4 : (((3 / 2, -(3 / 4)), 1) : (ℝ × ℝ) × Fin 2) ∈ whole u h u' h' :=
  Finset.mem_insert_of_mem (by simp [footQ])

/-- The only reading of the final phase is `Ξ = 7/4`. -/
theorem pattern_val {Ξ : ℝ} (hp : Pattern 6 Finset.univ (whole u h u' h') Ξ) : Ξ = 7 / 4 := by
  have k0 := (hp.2.1 _ in0 mid_b.inner.foll).1
  have k1 := hp.2.1 _ in1 mid_a.inner.foll
  rw [off0, abs_le] at k0
  rw [off1 Ξ rfl rfl] at k1
  by_contra hne
  have hpos : 0 < 7 / 4 - Ξ := lt_of_le_of_ne (by linarith [k0.1]) (fun e => hne (by linarith))
  obtain ⟨b, hb, hc, ho⟩ := k1.2 hpos.ne'
  rw [off1 Ξ rfl rfl] at ho
  rcases ho with ⟨h1, -⟩ | ⟨-, h1⟩
  · exact absurd h1 hpos.not_gt
  · rw [base6] at hb
    rcases hb with rfl | rfl
    · have := hc _ in4 mid_d.inner.foll rfl
      norm_num [abs_of_neg] at this
    · exact h1 (by unfold Own; norm_num)

/-- A caller is robot `2`, and it calls the left leader. -/
theorem calls (s : Seen2 u h u' h') {q : (ℝ × ℝ) × Fin 2} (hq : q ∈ whole u h u' h')
    (hf : Foll 6 q.1.1) {b : ℝ} (hc : Calls 6 Finset.univ (whole u h u' h') (7 / 4) q b) :
    q = ((-(1 / 2), 0), 0) := by
  rcases s.mids' q hq hf with e | ⟨-, h1, h2⟩
  · exact e
  · obtain ⟨-, -, ho⟩ := hc
    rw [off1 _ h1 h2] at ho
    norm_num at ho

theorem closest (s : Seen2 u h u' h') (b : ℝ) :
    Closest 6 (whole u h u' h') ((-(1 / 2), 0), 0) b := by
  intro q hq hf hc
  rcases s.mids' q hq hf with e | ⟨-, -, h2⟩
  · rw [e]
  · rw [h2] at hc; exact absurd hc (by decide)

theorem final (s : Seen2 u h u' h') : Final 6 Finset.univ (whole u h u' h') (7 / 4) := by
  refine ⟨⟨⟨_, in1, mid_a.inner.foll, ?_⟩, fun q hq hf => ?_, fun q hq q' hq' hf hf' b hc hc' => ?_⟩,
    .inl fun q hq hf b hc l hl hn => ?_, fun Ξ' hp _ => (pattern_val hp).le⟩
  · show -(3 / 4) = row (7 / 4) (rk (Finset.univ : Finset (Fin 2)) 1)
    rw [rk1']; unfold row; norm_num
  · rcases s.mids' q hq hf with rfl | ⟨-, h1, h2⟩
    · rw [off0]
      refine ⟨by norm_num [abs_le], fun _ => ⟨-(5 / 2), base_l, s.closest _, .inl ⟨?_, ?_⟩⟩⟩
      · rw [off0]; norm_num
      · unfold Own; norm_num
    · rw [off1 _ h1 h2]; norm_num
  · rw [s.calls hq hf hc, s.calls hq' hf' hc']
  · rw [s.calls hq hf hc]; exact (s.out' l hl b hc.1 hn).1

/-- The guards before the last signals do not apply. -/
theorem step (s : Seen2 u h u' h') {t : ℝ × ℝ}
    (hs : LastAs 6 Finset.univ (whole u h u' h') (-(1 / 2)) 0 (7 / 4) t) :
    GridStep 1 6 Finset.univ (footQ u h u' h') (-(1 / 2)) t := by
  have ht : Tight 6 (pts (footQ u h u' h') (-(1 / 2))) := by
    unfold Tight
    rw [all_pts]
    refine ⟨fun b hb hw => absurd hw (mid_b.inner b hb), fun q hq b hb hw => ?_⟩
    rcases s.lead q hq b hb hw with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact s.n
    · exact s.n'
  refine .inl ⟨mid_b.inner, .inr ⟨not_not.2 ht, .inr ⟨?_, .inr ⟨?_, 0, Finset.mem_univ _, 7 / 4, hs⟩⟩⟩⟩
  · rintro ⟨t', b, hb, l, hl, hn, Ξ, k, hsg, -⟩
    exact not_signals hb mid_b (s.out l hl b hb hn).2.1 hsg
  · rintro ⟨b, hb, l, hl, hw, -, p, hp, p', -, -, hi, -, e, -⟩
    have h1 : 1 / 4 < l.1.2 := by
      rcases s.lead l hl b hb hw with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact s.hh
      · exact s.hh'
    have h2 : ∀ p ∈ pts (footQ u h u' h') (-(1 / 2)), Inner 6 p.1 → p.2 ≤ 0 := by
      rw [all_pts]
      refine ⟨fun _ => le_rfl, fun q hq hi => ?_⟩
      rw [(s.mids q hq hi.foll).2.1]; norm_num
    have := h2 p hp hi
    linarith

theorem quiet (s : Seen2 u h u' h') : ∀ b, Base 6 b → ∀ l ∈ whole u h u' h', Near l.1.1 b →
    ∀ Ξ', ¬ ActiveAt 6 Finset.univ (whole u h u' h') b l.1 Ξ' := by
  intro b hb l hl hn Ξ'
  refine not_activeAt (fun q hq hf => ?_) hb (s.out' l hl b hb hn).2.1
  rcases s.mids' q hq hf with rfl | ⟨h1, -⟩
  · exact mid_b
  · exact h1

theorem row74 : row (7 / 4) (rk (Finset.univ : Finset (Fin 2)) 0) = 1 / 4 := by
  rw [rk0']; unfold row; norm_num

/-- The left leader is in its base column: robot `2` holds its last signal, that is, it stays. -/
theorem stays (s : Seen2 u h u' h') (hu : u = -(5 / 2)) :
    GridStep 1 6 Finset.univ (footQ u h u' h') (-(1 / 2)) (-(1 / 2), 0) := by
  refine s.step ⟨s.final, s.quiet, .inl ⟨⟨-(5 / 2), ⟨base_l, s.closest _, ((u, h), 0), ?_, hu, rfl, ?_⟩,
    by unfold Own; norm_num⟩, ?_⟩⟩
  · exact Finset.mem_insert_of_mem (by simp [footQ])
  · rw [row74]; exact s.hh.ne'
  · rw [row74]; norm_num

/-- No leader is in its base column: robot `2` returns to the row that it takes for its own. -/
theorem rises (s : Seen2 u h u' h') (hu : u ≠ -(5 / 2)) (hu' : u' ≠ 5 / 2) :
    GridStep 1 6 Finset.univ (footQ u h u' h') (-(1 / 2)) (-(1 / 2), 1 / 4) := by
  have hn : ¬ ∃ b, Needs 6 Finset.univ (whole u h u' h') (7 / 4) (-(1 / 2)) 0 b := by
    rintro ⟨b, hb, -, l, hl, e, -⟩
    unfold whole at hl
    rcases Finset.mem_insert.1 hl with rfl | hl
    · have e' : (-(1 / 2) : ℝ) = b := e
      exact mid_b.inner.foll b hb (by unfold Near; rw [← e']; norm_num)
    · rcases s.lead l hl b hb (wide_of_near (by unfold Near; rw [e]; norm_num)) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hu e
      · exact hu' e
  refine s.step ⟨s.final, s.quiet, .inr ⟨fun ⟨b, h1, _⟩ => hn ⟨b, h1⟩, .inr ⟨hn, ?_⟩⟩⟩
  rw [row74]

end Seen2

/-! ### The signal on a clean row -/

theorem clean_leads {b : ℝ} (hb : Base 6 b) :
    ∀ q ∈ leadQ 0 0 (-b) 0, ∀ b', Base 6 b' → Wide q.1.1 b' → q = ((-b, 0), 0) ∧ b' = -b := by
  have hb' : Base 6 (-b) := (base_neg 6 b).2 hb
  have hw : Wide (-b) (-b) := wide_of_near (by unfold Near; norm_num)
  rw [all_leadQ]
  exact ⟨fun b' hb hw => absurd hw (mid_a.inner b' hb), fun b' hb hw => absurd hw (mid_b.inner b' hb),
    fun b' hb hw => absurd hw (mid_c.inner b' hb), fun b' hb hw => absurd hw (mid_d.inner b' hb),
    fun b' hb1 hw1 => ⟨rfl, wide_unique (by norm_num) hb1 hb' hw1 hw⟩⟩

/-- **The signalling phase on a clean row**: a leader at its base signals to the robot next to it. -/
theorem clean_signal {b : ℝ} (hb : Base 6 b) :
    GridStep 1 6 Finset.univ (leadQ 0 0 (-b) 0) b
      (b - Real.sign b * (Real.cos (Real.pi / 6) / 3), -(Real.sin (Real.pi / 6) / 3)) := by
  have hb' : Base 6 (-b) := (base_neg 6 b).2 hb
  have hw : Wide b b := wide_of_near (by unfold Near; norm_num)
  have hl := clean_leads hb
  have hfoll : ∀ q ∈ leadQ 0 0 (-b) 0, Foll 6 q.1.1 → Mid q.1.1 ∧ q.1.2 = 0 ∧ q.2 = 1 := by
    rw [all_leadQ]
    exact ⟨fun _ => ⟨mid_a, rfl, rfl⟩, fun _ => ⟨mid_b, rfl, rfl⟩, fun _ => ⟨mid_c, rfl, rfl⟩,
      fun _ => ⟨mid_d, rfl, rfl⟩, fun hf => absurd (by unfold Near; norm_num) (hf _ hb')⟩
  have ht : Tight 6 (pts (leadQ 0 0 (-b) 0) b) := by
    unfold Tight
    rw [all_pts]
    refine ⟨fun b' hb1 hw1 => ?_, fun q hq b' hb1 hw1 => ?_⟩
    · rw [wide_unique (by norm_num) hb1 hb hw1 hw]; unfold Near; norm_num
    · obtain ⟨rfl, rfl⟩ := hl q hq b' hb1 hw1; unfold Near; norm_num
  have hact : ∀ b' Ξ, Base 6 b' → ¬ ActiveAt 6 Finset.univ (leadQ 0 0 (-b) 0) b' (b', 0) Ξ :=
    fun b' Ξ hb1 => not_activeAt (fun q hq hf => (hfoll q hq hf).1) hb1 (by simp)
  have hoth : ¬ ∃ Ξ, OtherActive 6 Finset.univ (leadQ 0 0 (-b) 0) b Ξ := by
    rintro ⟨Ξ, b', hb1, -, l, hl1, hn, ha⟩
    obtain ⟨rfl, rfl⟩ := hl l hl1 b' hb1 (wide_of_near hn)
    exact hact _ Ξ hb' ha
  have hside : ∀ b', SideOK 6 Finset.univ (leadQ 0 0 (-b) 0) b' (b', 0) 0 := fun b' =>
    ⟨fun q hq hf _ => .inl (hfoll q hq hf).2.1, le_rfl, by norm_num, fun _ => rfl⟩
  have hnr : ∀ w : ℝ, ¬ Right Finset.univ 0 ((w, (0 : ℝ)), (1 : Fin 2)) := by
    intro w
    show ¬ (0 : ℝ) = row 0 (rk Finset.univ 1)
    rw [rk1']; unfold row; norm_num
  have hserv : Service 6 Finset.univ (leadQ 0 0 (-b) 0) b b 0 := by
    refine ⟨hside b, .inr ⟨hoth, fun b' hb1 _ l hl1 hn => ?_, _, ?_, mid_a.inner.foll, hnr _⟩⟩
    · obtain ⟨rfl, rfl⟩ := hl l hl1 b' hb1 (wide_of_near hn)
      exact hside _
    · simp [leadQ]
  have hsig : SignalStep 1 6 Finset.univ (leadQ 0 0 (-b) 0) b b 0
      (b - Real.sign b * (Real.cos (Real.pi / 6) / 3), -(Real.sin (Real.pi / 6) / 3)) := by
    have hang : ∀ w : ℝ, |w - b| = 1 → ang 6 2 b w 2 = Real.pi / 6 := by
      intro w hw; unfold ang; rw [hw]; push_cast; ring
    have hcard : (Finset.univ : Finset (Fin 2)).card = 2 := rfl
    -- the robot at `w`, next to the base
    have key : ∀ w : ℝ, Mid w → |w - b| = 1 → Own b w → Real.sign (w - b) = -Real.sign b →
        (∀ v, Mid v → Own b v → v = w ∨ 1 < |v - b|) →
        SignalStep 1 6 Finset.univ (leadQ 0 0 (-b) 0) b b 0
          (b - Real.sign b * (Real.cos (Real.pi / 6) / 3), -(Real.sin (Real.pi / 6) / 3)) := by
      intro w hw h1 ho hs hmin
      have hm : ((w, (0 : ℝ)), (1 : Fin 2)) ∈ leadQ 0 0 (-b) 0 := by
        rcases hw with rfl | rfl | rfl | rfl <;> simp [leadQ]
      have hT : Todo 6 Finset.univ b 0 ((w, (0 : ℝ)), (1 : Fin 2)) := ⟨hw.inner.foll, ho, hnr _⟩
      refine .inl ⟨⟨rfl, rfl⟩, .inl ⟨⟨_, hm, hT⟩, _, hm, hT, fun q hq hq1 => ?_, ?_⟩⟩
      · rcases hmin _ (hfoll q hq hq1.1).1 hq1.2.1 with e | e
        · right; simp only [e]; exact ⟨trivial, le_rfl⟩
        · left; simp only [h1]; exact e
      · unfold sigOf sig
        rw [rk1', hcard, hang _ h1, hs]
        ext
        · simp; ring
        · simp
    rw [base6] at hb
    rcases hb with rfl | rfl
    · refine key (3 / 2) mid_d (by norm_num [abs_of_neg]) (by unfold Own; norm_num)
        (by rw [Real.sign_of_neg (by norm_num), Real.sign_of_pos (by norm_num)]) ?_
      rintro v (rfl | rfl | rfl | rfl) ho
      · unfold Own at ho; norm_num at ho
      · unfold Own at ho; norm_num at ho
      · right; norm_num [abs_of_neg]
      · exact .inl rfl
    · refine key (-(3 / 2)) mid_a (by norm_num [abs_of_pos]) (by unfold Own; norm_num)
        (by rw [Real.sign_of_pos (by norm_num), Real.sign_of_neg (by norm_num)]; norm_num) ?_
      rintro v (rfl | rfl | rfl | rfl) ho
      · exact .inl rfl
      · right; norm_num [abs_of_pos]
      · unfold Own at ho; norm_num at ho
      · unfold Own at ho; norm_num at ho
  refine .inr ⟨not_inner hb hw, b, hb, hw, .inr ⟨fun ⟨_, Ξ, ha⟩ => hact b Ξ hb ha,
    .inr ⟨fun h => h.1 rfl, .inr ⟨?_, .inr ⟨not_not.2 ht, .inl ⟨⟨0, hserv⟩, 0, hserv, hsig⟩⟩⟩⟩⟩⟩
  rintro ⟨b', hb1, -, l, hl1, hw1, hne, -⟩
  obtain ⟨rfl, rfl⟩ := hl l hl1 b' hb1 hw1
  exact hne rfl

/-! ## The looks in the plane -/

namespace Framed

variable {x y : Fin 6 → ℝ} {s a : ℝ}

theorem view0 (h : Framed x s a) (h3 : y 3 = y 1) (h4 : y 4 = y 1) :
    unitView a (s - a / 2) (y 0) (sees x y 0) = leadQ ((y 1 - y 0) / a) ((y 2 - y 0) / a)
      ((x 5 - (s - a / 2)) / a) ((y 5 - y 0) / a) := by
  have e1 := h.unit_foll (y := y) (y 0) 1 1 (by rw [h.h1]; ring)
  have e2 := h.unit_foll (y := y) (y 0) 2 2 (by rw [h.h2]; ring)
  have e3 := h.unit_foll (y := y) (y 0) 3 3 (by rw [h.h3]; ring)
  have e4 := h.unit_foll (y := y) (y 0) 4 4 (by rw [h.h4]; ring)
  have e5 : unit a (s - a / 2) (y 0) (cexPos x y 5) =
      ((x 5 - (s - a / 2)) / a, (y 5 - y 0) / a) := by simp [unit, cexPos]
  have hf : (Finset.univ.filter (· ≠ (0 : Fin 6))) = {1, 2, 3, 4, 5} := by
    ext j; fin_cases j <;> simp
  rw [h3] at e3
  rw [h4] at e4
  unfold unitView sees othersOf leadQ
  rw [hf]
  simp only [Finset.image_insert, Finset.image_singleton, Prod.map, id, e1, e2, e3, e4, e5]
  norm_num [col6, Matrix.cons_val]

theorem view5 (h : Framed x s a) (h3 : y 3 = y 1) (h4 : y 4 = y 1) :
    unitView a (s - a / 2) (y 5) (sees x y 5) = leadQ ((y 1 - y 5) / a) ((y 2 - y 5) / a)
      ((x 0 - (s - a / 2)) / a) ((y 0 - y 5) / a) := by
  have e1 := h.unit_foll (y := y) (y 5) 1 1 (by rw [h.h1]; ring)
  have e2 := h.unit_foll (y := y) (y 5) 2 2 (by rw [h.h2]; ring)
  have e3 := h.unit_foll (y := y) (y 5) 3 3 (by rw [h.h3]; ring)
  have e4 := h.unit_foll (y := y) (y 5) 4 4 (by rw [h.h4]; ring)
  have e0 : unit a (s - a / 2) (y 5) (cexPos x y 0) =
      ((x 0 - (s - a / 2)) / a, (y 0 - y 5) / a) := by simp [unit, cexPos]
  have hf : (Finset.univ.filter (· ≠ (5 : Fin 6))) = {1, 2, 3, 4, 0} := by
    ext j; fin_cases j <;> simp
  rw [h3] at e3
  rw [h4] at e4
  unfold unitView sees othersOf leadQ
  rw [hf]
  simp only [Finset.image_insert, Finset.image_singleton, Prod.map, id, e1, e2, e3, e4, e0]
  norm_num [col6, Matrix.cons_val]

theorem view2 (h : Framed x s a) (h1 : (y 1 - y 2) / a = -(3 / 4)) (h3 : y 3 = y 1)
    (h4 : y 4 = y 1) : unitView a (s - a / 2) (y 2) (sees x y 2) =
      footQ ((x 0 - (s - a / 2)) / a) ((y 0 - y 2) / a) ((x 5 - (s - a / 2)) / a)
        ((y 5 - y 2) / a) := by
  have e1 := h.unit_foll (y := y) (y 2) 1 1 (by rw [h.h1]; ring)
  have e3 := h.unit_foll (y := y) (y 2) 3 3 (by rw [h.h3]; ring)
  have e4 := h.unit_foll (y := y) (y 2) 4 4 (by rw [h.h4]; ring)
  have e0 : unit a (s - a / 2) (y 2) (cexPos x y 0) =
      ((x 0 - (s - a / 2)) / a, (y 0 - y 2) / a) := by simp [unit, cexPos]
  have e5 : unit a (s - a / 2) (y 2) (cexPos x y 5) =
      ((x 5 - (s - a / 2)) / a, (y 5 - y 2) / a) := by simp [unit, cexPos]
  have hf : (Finset.univ.filter (· ≠ (2 : Fin 6))) = {1, 3, 4, 0, 5} := by
    ext j; fin_cases j <;> simp
  rw [h1] at e1
  rw [h3, h1] at e3
  rw [h4, h1] at e4
  unfold unitView sees othersOf footQ
  rw [hf]
  simp only [Finset.image_insert, Finset.image_singleton, Prod.map, id, e1, e3, e4, e0, e5]
  norm_num [col6, Matrix.cons_val]

end Framed

theorem wide_l {u : ℝ} (h1 : -3 ≤ u) (h2 : u ≤ -(5 / 2)) : Wide u (-(5 / 2)) := by
  unfold Wide
  rw [ite_eq_right (by norm_num), Real.sign_of_neg (by norm_num)]
  constructor <;> linarith

theorem wide_r {u : ℝ} (h1 : 5 / 2 ≤ u) (h2 : u ≤ 3) : Wide u (5 / 2) := by
  unfold Wide
  rw [ite_eq_right (by norm_num), Real.sign_of_pos (by norm_num)]
  constructor <;> linarith

section start

variable {l r h g : ℝ}

theorem framedX (h1 : -(7 / 2) ≤ l) (h2 : l ≤ -3) (h3 : 2 ≤ r) (h4 : r ≤ 5 / 2) :
    Framed (gridX l r) 0 1 where
  ha := one_pos
  h1 := by norm_num [gridX, Matrix.cons_val]
  h2 := by norm_num [gridX, Matrix.cons_val]
  h3 := by norm_num [gridX, Matrix.cons_val]
  h4 := by norm_num [gridX, Matrix.cons_val]
  w0 := by
    show Wide ((l - (0 - 1 / 2)) / 1) _
    exact wide_l (by linarith) (by linarith)
  w5 := by
    show Wide ((r - (0 - 1 / 2)) / 1) _
    exact wide_r (by linarith) (by linarith)

theorem open_l (h1 : -(7 / 2) < l) (h2 : l ≤ -3) :
    |(gridX l r 0 - (0 - 1 / 2)) / 1 - -(5 / 2)| ≠ 1 / 2 := by
  show |(l - (0 - 1 / 2)) / 1 - -(5 / 2)| ≠ 1 / 2
  rw [abs_of_nonpos (by linarith)]
  intro e; linarith

theorem not_row (i : Fin 6) :
    ¬ AllRow (cexPos (gridX l r) (gridY h g) i) (sees (gridX l r) (gridY h g) i) := by
  unfold AllRow; rw [all_sees]; intro h'
  have key : ∀ j, gridY h g j = gridY h g i := fun j => by
    by_cases hj : j = i
    · rw [hj]
    · simpa [cexPos] using h' j hj
  have e : gridY h g 5 = gridY h g 1 := (key 5).trans (key 1).symm
  change (0 : ℝ) = -(5 / 4) at e
  norm_num at e

theorem leadsL (h1 : -(7 / 2) ≤ l) (h2 : l ≤ -3) (h3 : 2 ≤ r) (h4 : r ≤ 5 / 2)
    (h5 : -(1 / 8) ≤ h) (h6 : h ≤ 0) (h7 : -(1 / 2) ≤ g) :
    Leads (-(5 / 2)) ((l - (0 - 1 / 2)) / 1) ((r - (0 - 1 / 2)) / 1) ((-(5 / 4) - h) / 1)
      ((g - h) / 1) ((0 - h) / 1) where
  hb := (base6 _).2 (.inr rfl)
  hw := wide_l (by linarith) (by linarith)
  hw' := by rw [neg_neg]; exact wide_r (by linarith) (by linarith)
  ho := by nlinarith
  ho' := by nlinarith
  g0 := by linarith
  g1 := by linarith
  gh := by intro e; linarith
  gg := by rw [abs_of_neg (by linarith)]; linarith

theorem leadsR (h1 : -(7 / 2) ≤ l) (h2 : l ≤ -3) (h3 : 2 ≤ r) (h4 : r ≤ 5 / 2)
    (h5 : -(1 / 8) ≤ h) (h7 : -(1 / 2) ≤ g) :
    Leads (5 / 2) ((r - (0 - 1 / 2)) / 1) ((l - (0 - 1 / 2)) / 1) ((-(5 / 4) - 0) / 1)
      ((g - 0) / 1) ((h - 0) / 1) where
  hb := (base6 _).2 (.inl rfl)
  hw := wide_r (by linarith) (by linarith)
  hw' := wide_l (by linarith) (by linarith)
  ho := by nlinarith
  ho' := by nlinarith
  g0 := by linarith
  g1 := by linarith
  gh := by intro e; linarith
  gg := by rw [abs_of_neg (by linarith)]; linarith

/-- The left leader, lower than the right one, goes up to its height. -/
theorem look_up (h5 : -(1 / 8) ≤ h) (h6 : h < 0) :
    worldDest 1 (cexPos (gridX (-3) (2 + 1 / 20)) (gridY h (-(1 / 2))) 0)
      (sees (gridX (-3) (2 + 1 / 20)) (gridY h (-(1 / 2))) 0) = pt (-3) 0 := by
  have F := framedX (l := -3) (r := 2 + 1 / 20) (by norm_num) le_rfl (by norm_num) (by norm_num)
  have G := (leadsL (l := -3) (r := 2 + 1 / 20) (g := -(1 / 2)) (by norm_num) le_rfl (by norm_num)
    (by norm_num) h5 h6.le le_rfl).goes_up (by linarith) (by linarith) (by linarith) (by norm_num)
  have := F.dest (y := gridY h (-(1 / 2))) 0 (open_l (by norm_num) le_rfl) (.inl (not_row 0))
    (by rw [F.view0 rfl rfl]; exact G)
  rw [this]
  exact congrArg₂ pt (by norm_num) (by show h + 1 * ((0 - h) / 1) = 0; ring)

/-- The right leader waits for the lower left one. -/
theorem look_wait (h5 : -(1 / 8) ≤ h) (h6 : h < 0) :
    worldDest 1 (cexPos (gridX (-3) (2 + 1 / 20)) (gridY h (-(1 / 2))) 5)
      (sees (gridX (-3) (2 + 1 / 20)) (gridY h (-(1 / 2))) 5) = pt (2 + 1 / 20) 0 := by
  have F := framedX (l := -3) (r := 2 + 1 / 20) (by norm_num) le_rfl (by norm_num) (by norm_num)
  have G := (leadsR (l := -3) (r := 2 + 1 / 20) (g := -(1 / 2)) (by norm_num) le_rfl (by norm_num)
    (by norm_num) h5 le_rfl).waits (by norm_num) (by norm_num) (by linarith)
  have := F.dest (y := gridY h (-(1 / 2))) 5 (open_l (by norm_num) le_rfl) (.inl (not_row 5))
    (by rw [F.view5 rfl rfl]; exact G)
  rw [this]
  exact congrArg₂ pt (by norm_num) (by show (0 : ℝ) + 1 * 0 = 0; norm_num)

/-- Both leaders are high and at one height: the left one goes out. -/
theorem look_out0 : worldDest 1 (cexPos (gridX (-3) (2 + 1 / 20)) (gridY 0 (-(1 / 2))) 0)
      (sees (gridX (-3) (2 + 1 / 20)) (gridY 0 (-(1 / 2))) 0) = pt (-(7 / 2)) 0 := by
  have F := framedX (l := -3) (r := 2 + 1 / 20) (by norm_num) le_rfl (by norm_num) (by norm_num)
  have G := (leadsL (l := -3) (r := 2 + 1 / 20) (g := -(1 / 2)) (h := 0) (by norm_num) le_rfl
    (by norm_num) (by norm_num) (by norm_num) le_rfl le_rfl).goes_out (by norm_num) (by norm_num)
    (by norm_num)
  have := F.dest (y := gridY 0 (-(1 / 2))) 0 (open_l (by norm_num) le_rfl) (.inl (not_row 0))
    (by rw [F.view0 rfl rfl]; exact G)
  rw [this, Real.sign_of_neg (by norm_num)]
  exact congrArg₂ pt (by norm_num) (by show (0 : ℝ) + 1 * 0 = 0; norm_num)

/-- Both leaders are high and at one height: the right one goes out. -/
theorem look_out5 : worldDest 1 (cexPos (gridX (-3) (2 + 1 / 20)) (gridY 0 (-(1 / 2))) 5)
      (sees (gridX (-3) (2 + 1 / 20)) (gridY 0 (-(1 / 2))) 5) = pt (5 / 2) 0 := by
  have F := framedX (l := -3) (r := 2 + 1 / 20) (by norm_num) le_rfl (by norm_num) (by norm_num)
  have G := (leadsR (l := -3) (r := 2 + 1 / 20) (g := -(1 / 2)) (h := 0) (by norm_num) le_rfl
    (by norm_num) (by norm_num) (by norm_num) le_rfl).goes_out (by norm_num) (by norm_num)
    (by norm_num)
  have := F.dest (y := gridY 0 (-(1 / 2))) 5 (open_l (by norm_num) le_rfl) (.inl (not_row 5))
    (by rw [F.view5 rfl rfl]; exact G)
  rw [this, Real.sign_of_pos (by norm_num)]
  exact congrArg₂ pt (by norm_num) (by show (0 : ℝ) + 1 * 0 = 0; norm_num)

/-- **The outdated move**: robot `2` has gone up by `1/4`, the left leader is still on its way out;
the right leader, already at `1/2` from its base, turns back to its base. -/
theorem look_back : worldDest 1 (cexPos (gridX (-3 - 1 / 20) (5 / 2)) (gridY 0 (-(1 / 4))) 5)
      (sees (gridX (-3 - 1 / 20) (5 / 2)) (gridY 0 (-(1 / 4))) 5) = pt 2 0 := by
  have F := framedX (l := -3 - 1 / 20) (r := 5 / 2) (by norm_num) (by norm_num) (by norm_num)
    le_rfl
  have G := (leadsR (l := -3 - 1 / 20) (r := 5 / 2) (g := -(1 / 4)) (h := 0) (by norm_num)
    (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)).goes_back (by norm_num)
    (by norm_num)
  have := F.dest (y := gridY 0 (-(1 / 4))) 5 (open_l (by norm_num) (by norm_num))
    (.inl (not_row 5)) (by rw [F.view5 rfl rfl]; exact G)
  rw [this]
  exact congrArg₂ pt (by norm_num) (by show (0 : ℝ) + 1 * 0 = 0; norm_num)

theorem seen2 (h2 : l ≤ -3) (h3 : 2 ≤ r)
    (h4 : r ≤ 2 + 1 / 20) (h5 : -(1 / 8) ≤ h) (h0 : -(3 + 1 / 20) ≤ l) :
    Seen2 ((l - (0 - 1 / 2)) / 1) ((h - -(1 / 2)) / 1) ((r - (0 - 1 / 2)) / 1)
      ((0 - -(1 / 2)) / 1) where
  n := by unfold Near; rw [abs_lt]; constructor <;> linarith
  n' := by unfold Near; rw [abs_lt]; constructor <;> linarith
  o := by linarith
  o' := by linarith
  hh := by linarith
  hh' := by norm_num

/-- The left leader is in its base column: robot `2` stays. -/
theorem look_hold (h5 : -(1 / 8) ≤ h) :
    worldDest 1 (cexPos (gridX (-3) (2 + 1 / 20)) (gridY h (-(1 / 2))) 2)
      (sees (gridX (-3) (2 + 1 / 20)) (gridY h (-(1 / 2))) 2) = pt (-1) (-(1 / 2)) := by
  have F := framedX (l := -3) (r := 2 + 1 / 20) (by norm_num) le_rfl (by norm_num) (by norm_num)
  have G := (seen2 (l := -3) (r := 2 + 1 / 20) le_rfl (by norm_num)
    le_rfl h5 (by norm_num)).stays (by norm_num)
  have e : (gridX (-3) (2 + 1 / 20) 2 - (0 - 1 / 2)) / 1 = -(1 / 2) := by
    show ((-1 : ℝ) - (0 - 1 / 2)) / 1 = _; norm_num
  have := F.dest (y := gridY h (-(1 / 2))) 2 (open_l (by norm_num) le_rfl) (.inl (not_row 2))
    (by rw [e, F.view2 (by show (-(5 / 4) - -(1 / 2) : ℝ) / 1 = _; norm_num) rfl rfl]; exact G)
  rw [this]
  exact congrArg₂ pt (by norm_num) (by show -(1 / 2) + 1 * (0 : ℝ) = _; norm_num)

/-- The left leader is on its way out: robot `2` goes up by `1/4`. -/
theorem look_rise2 :
    worldDest 1 (cexPos (gridX (-3 - 1 / 20) (2 + 1 / 20)) (gridY 0 (-(1 / 2))) 2)
      (sees (gridX (-3 - 1 / 20) (2 + 1 / 20)) (gridY 0 (-(1 / 2))) 2) = pt (-1) (-(1 / 4)) := by
  have F := framedX (l := -3 - 1 / 20) (r := 2 + 1 / 20) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)
  have G := (seen2 (l := -3 - 1 / 20) (r := 2 + 1 / 20) (h := 0)
    (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)).rises (by norm_num)
    (by norm_num)
  have e : (gridX (-3 - 1 / 20) (2 + 1 / 20) 2 - (0 - 1 / 2)) / 1 = -(1 / 2) := by
    show ((-1 : ℝ) - (0 - 1 / 2)) / 1 = _; norm_num
  have := F.dest (y := gridY 0 (-(1 / 2))) 2 (open_l (by norm_num) (by norm_num))
    (.inl (not_row 2))
    (by rw [e, F.view2 (by show (-(5 / 4) - -(1 / 2) : ℝ) / 1 = _; norm_num) rfl rfl]; exact G)
  rw [this]
  exact congrArg₂ pt (by norm_num) (by show -(1 / 2) + 1 * (1 / 4 : ℝ) = _; norm_num)

/-- The other followers see robot `2` on a wrong row: no rule applies to them, and they stay. -/
theorem look_stay (h : ℝ) (i : Fin 6) (hi : i = 1 ∨ i = 3 ∨ i = 4) :
    worldDest 1 (cexPos (gridX (-3) (2 + 1 / 20)) (gridY h (-(1 / 2))) i)
      (sees (gridX (-3) (2 + 1 / 20)) (gridY h (-(1 / 2))) i) =
      cexPos (gridX (-3) (2 + 1 / 20)) (gridY h (-(1 / 2))) i := by
  set x := gridX (-3) (2 + 1 / 20) with hxdef
  set y := gridY h (-(1 / 2)) with hydef
  have F : Framed x 0 1 :=
    framedX (l := -3) (r := 2 + 1 / 20) (by norm_num) le_rfl (by norm_num) (by norm_num)
  rcases worldDest_spec (.inl rfl) (scene6 (y := y) F.mono i) with hs | ⟨-, hs⟩
  swap
  · exact hs
  rw [F.step_iff i (open_l (by norm_num) le_rfl) (.inl (not_row i))] at hs
  refine unit_inj (α := 1) (c := 0 - 1 / 2) (v := y i) one_pos ?_
  have hown : unit 1 (0 - 1 / 2) (y i) (cexPos x y i) = ((x i - (0 - 1 / 2)) / 1, 0) := by
    unfold unit; ext <;> simp [cexPos]
  rw [hown]
  generalize unit 1 (0 - 1 / 2) (y i) (worldDest 1 (cexPos x y i) (sees x y i)) = t at hs ⊢
  have hu : Mid ((x i - (0 - 1 / 2)) / 1) := by
    rcases hi with rfl | rfl | rfl
    · left; show ((-2 : ℝ) - (0 - 1 / 2)) / 1 = _; norm_num
    · right; right; left; show ((0 : ℝ) - (0 - 1 / 2)) / 1 = _; norm_num
    · right; right; right; show ((1 : ℝ) - (0 - 1 / 2)) / 1 = _; norm_num
  have hall : ∀ p : (ℝ × ℝ) × Fin 2 → Prop,
      (∀ q ∈ unitView 1 (0 - 1 / 2) (y i) (sees x y i), p q) ↔
        ∀ j, j ≠ i → p (((x j - (0 - 1 / 2)) / 1, (y j - y i) / 1), col6 j) := by
    intro p
    unfold unitView
    rw [Finset.forall_mem_image, all_sees]
    simp [unit, cexPos]
  rcases hs with ⟨-, hs⟩ | ⟨hn, -⟩
  swap
  · exact absurd hu.inner hn
  rcases hs with ⟨-, h1⟩ | ⟨-, ⟨-, h1⟩ | ⟨-, ⟨-, h1⟩ | ⟨-, c, -, Ξ, h1, -⟩⟩⟩
  · exact h1
  · exfalso
    obtain ⟨b, hb, l, hl, hn, Ξ, k, hsg, -⟩ := h1
    have key := (hall fun q => ∀ b, Base 6 b → Near q.1.1 b → 0 ≤ (q.1.1 - b) * b).2 (by
      intro j _ b hb hn
      have hmid : ∀ v, Mid v → Near v b → 0 ≤ (v - b) * b := fun v hv hn =>
        absurd hn (hv.inner.foll b hb)
      have hx : j = 0 ∨ j = 5 ∨ Mid ((x j - (0 - 1 / 2)) / 1) := by
        fin_cases j
        · exact .inl rfl
        · right; right; left; show ((-2 : ℝ) - (0 - 1 / 2)) / 1 = _; norm_num
        · right; right; right; left; show ((-1 : ℝ) - (0 - 1 / 2)) / 1 = _; norm_num
        · right; right; right; right; left; show ((0 : ℝ) - (0 - 1 / 2)) / 1 = _; norm_num
        · right; right; right; right; right; show ((1 : ℝ) - (0 - 1 / 2)) / 1 = _; norm_num
        · exact .inr (.inl rfl)
      rcases hx with rfl | rfl | hx
      · have hn' : Near (((-3 : ℝ) - (0 - 1 / 2)) / 1) b := hn
        show 0 ≤ (((-3 : ℝ) - (0 - 1 / 2)) / 1 - b) * b
        unfold Near at hn'
        rw [abs_lt] at hn'
        rw [base6] at hb
        rcases hb with rfl | rfl <;> first | (norm_num at hn'; done) | norm_num
      · have hn' : Near (((2 + 1 / 20 : ℝ) - (0 - 1 / 2)) / 1) b := hn
        show 0 ≤ (((2 + 1 / 20 : ℝ) - (0 - 1 / 2)) / 1 - b) * b
        unfold Near at hn'
        rw [abs_lt] at hn'
        rw [base6] at hb
        rcases hb with rfl | rfl <;> first | (norm_num at hn'; done) | norm_num
      · exact hmid _ hx hn) l hl b hb hn
    exact not_signals hb hu key hsg
  · exact h1
  · exfalso
    obtain ⟨⟨-, hp, -⟩, -⟩ := h1
    rw [Finset.forall_mem_insert] at hp
    have hp2 := (hall _).1 hp.2
    have k2 := (hp2 2 (by rcases hi with rfl | rfl | rfl <;> decide) (by
      show Foll 6 (((-1 : ℝ) - (0 - 1 / 2)) / 1)
      rw [show ((-1 : ℝ) - (0 - 1 / 2)) / 1 = -(1 / 2) by norm_num]; exact mid_b.inner.foll)).1
    obtain ⟨j, hj, hcj, hyj, hxj⟩ : ∃ j, j ≠ i ∧ col6 j = 1 ∧ y j = -(5 / 4) ∧
        Mid ((x j - (0 - 1 / 2)) / 1) := by
      rcases hi with rfl | rfl | rfl
      · refine ⟨3, by decide, rfl, rfl, .inr (.inr (.inl ?_))⟩
        show ((0 : ℝ) - (0 - 1 / 2)) / 1 = _; norm_num
      · refine ⟨1, by decide, rfl, rfl, .inl ?_⟩
        show ((-2 : ℝ) - (0 - 1 / 2)) / 1 = _; norm_num
      · refine ⟨1, by decide, rfl, rfl, .inl ?_⟩
        show ((-2 : ℝ) - (0 - 1 / 2)) / 1 = _; norm_num
    have k1 := (hp2 j hj hxj.inner.foll).1
    unfold off at k1 k2
    simp only [abs_le, hcj, hyj] at k1
    have e2 : y 2 = -(1 / 2) := rfl
    have c2 : col6 2 = 1 := rfl
    simp only [abs_le, e2, c2] at k2
    linarith [k1.1, k2.2]

end start

/-- The break is complete, although a move of the right leader may be pending: all go up. -/
theorem look_top (i : Fin 6) :
    worldDest 1 (cexPos (gridX (-(7 / 2)) (5 / 2)) (gridY 0 (-(1 / 4))) i)
      (sees (gridX (-(7 / 2)) (5 / 2)) (gridY 0 (-(1 / 4))) i) =
      pt (gridX (-(7 / 2)) (5 / 2) i) 0 := by
  have F := framedX (l := -(7 / 2)) (r := 5 / 2) le_rfl (by norm_num) (by norm_num) le_rfl
  have hy : ∀ j, gridY 0 (-(1 / 4)) j ≤ 0 := by
    intro j; fin_cases j <;> norm_num [gridY, Matrix.cons_val]
  refine dest_rise F.mono i 0 1 rfl (by show -(5 / 4 : ℝ) < 0; norm_num) hy ?_
  rintro ⟨α, c, hg, hb⟩
  obtain ⟨rfl, rfl⟩ := F.unique hg
  refine hb ?_
  unfold Broken
  rw [all_pos6]
  have hmid : ∀ j b, Mid ((gridX (-(7 / 2)) (5 / 2) j - (0 - 1 / 2)) / 1) → Base 6 b →
      ¬ Wide ((cexPos (gridX (-(7 / 2)) (5 / 2)) (gridY 0 (-(1 / 4))) j 0 - (0 - 1 / 2)) / 1) b := by
    intro j b hm hb
    have e : cexPos (gridX (-(7 / 2)) (5 / 2)) (gridY 0 (-(1 / 4))) j 0 =
      gridX (-(7 / 2)) (5 / 2) j := by simp [cexPos]
    rw [e]; exact hm.inner b hb
  have top : ∀ j, gridY 0 (-(1 / 4)) j = 0 →
      ∀ q ∈ pos (cexPos (gridX (-(7 / 2)) (5 / 2)) (gridY 0 (-(1 / 4))) i)
        (sees (gridX (-(7 / 2)) (5 / 2)) (gridY 0 (-(1 / 4))) i),
        q 1 ≤ cexPos (gridX (-(7 / 2)) (5 / 2)) (gridY 0 (-(1 / 4))) j 1 := by
    intro j hj
    rw [all_pos6]
    intro k
    simp only [cexPos, pt_one, hj]
    exact hy k
  intro j b hb hw
  have hx : j = 0 ∨ j = 5 ∨ Mid ((gridX (-(7 / 2)) (5 / 2) j - (0 - 1 / 2)) / 1) := by
    fin_cases j
    · exact .inl rfl
    · right; right; left; show ((-2 : ℝ) - (0 - 1 / 2)) / 1 = _; norm_num
    · right; right; right; left; show ((-1 : ℝ) - (0 - 1 / 2)) / 1 = _; norm_num
    · right; right; right; right; left; show ((0 : ℝ) - (0 - 1 / 2)) / 1 = _; norm_num
    · right; right; right; right; right; show ((1 : ℝ) - (0 - 1 / 2)) / 1 = _; norm_num
    · exact .inr (.inl rfl)
  rcases hx with rfl | rfl | hx
  · refine ⟨?_, top 0 rfl⟩
    have e : cexPos (gridX (-(7 / 2)) (5 / 2)) (gridY 0 (-(1 / 4))) 0 0 = -(7 / 2) := by
      simp [cexPos, gridX]
    rw [e] at hw ⊢
    have := abs_le.1 hw.abs
    rw [base6] at hb
    rcases hb with rfl | rfl
    · norm_num at this
    · norm_num [abs_of_neg]
  · refine ⟨?_, top 5 rfl⟩
    have e : cexPos (gridX (-(7 / 2)) (5 / 2)) (gridY 0 (-(1 / 4))) 5 0 = 5 / 2 := by
      show pt (5 / 2) _ 0 = _
      rw [pt_zero]
    rw [e] at hw ⊢
    have := abs_le.1 hw.abs
    rw [base6] at hb
    rcases hb with rfl | rfl
    · norm_num [abs_of_pos]
    · norm_num at this
  · exact absurd hw (hmid j b hx hb)

/-! ## The slow start: any number of epochs before the break -/

/-- The left leader goes up in steps of `δ`; all others look and stay.  So `k` epochs pass. -/
theorem reach_low {δ : ℝ} (hδ : 0 < δ) : ∀ k : ℕ, k * δ ≤ 1 / 10 →
    Reach δ k ∅ (gridX (-3) (2 + 1 / 20)) (gridY (-(1 / 8) + k * δ) (-(1 / 2))) (fun _ => none)
  | 0, _ => by
    have e : -(1 / 8) + ((0 : ℕ) : ℝ) * δ = -(1 / 8) := by simp
    rw [e]
    exact reach_start δ
  | k + 1, hk => by
    push_cast at hk
    have hkδ : 0 ≤ (k : ℝ) * δ := by positivity
    have h := reach_low hδ k (by linarith)
    set v := -(1 / 8) + (k : ℝ) * δ with hv
    have e' : -(1 / 8) + ((k + 1 : ℕ) : ℝ) * δ = v + δ := by push_cast; rw [hv]; ring
    rw [e']
    have hv0 : v < 0 := by rw [hv]; linarith
    have hvδ : v + δ < 0 := by rw [hv]; linarith
    have r0 := h.turn 0 rfl (δ / -v) (a := -3) (b := v + δ) (look_up (by linarith) hv0) (by
      right
      refine ⟨div_nonneg hδ.le (by linarith), (div_lt_one (by linarith)).2 (by linarith), ?_, ?_⟩
      · have h1 : |(pt (-3) 0 - cexPos (gridX (-3) (2 + 1 / 20)) (gridY v (-(1 / 2))) 0 : P) 1| ≤
            dist (cexPos (gridX (-3) (2 + 1 / 20)) (gridY v (-(1 / 2))) 0) (pt (-3) 0) := by
          rw [dist_comm, dist_eq_norm]
          simpa using PiLp.norm_apply_le
            (pt (-3) 0 - cexPos (gridX (-3) (2 + 1 / 20)) (gridY v (-(1 / 2))) 0) 1
        have h2 : (pt (-3) 0 - cexPos (gridX (-3) (2 + 1 / 20)) (gridY v (-(1 / 2))) 0 : P) 1 =
            -v := by simp [cexPos, gridY]
        rw [h2, abs_of_pos (by linarith)] at h1
        calc δ = δ / -v * -v := by rw [div_mul_cancel₀]; linarith
          _ ≤ _ := mul_le_mul_of_nonneg_left h1 (div_nonneg hδ.le (by linarith))
      · symm
        have hv' : v ≠ 0 := hv0.ne
        apply eq_pt
        · simp [cexPos, gridX]
        · simp [cexPos, gridY]; field_simp)
    have ex : ∀ (i : Fin 6), Function.update (gridX (-3) (2 + 1 / 20)) i
        (gridX (-3) (2 + 1 / 20) i) = gridX (-3) (2 + 1 / 20) := fun i => Function.update_eq_self _ _
    have ey : ∀ (i : Fin 6), Function.update (gridY (v + δ) (-(1 / 2))) i
        (gridY (v + δ) (-(1 / 2)) i) = gridY (v + δ) (-(1 / 2)) := fun i =>
      Function.update_eq_self _ _
    have ex0 : Function.update (gridX (-3) (2 + 1 / 20)) 0 (-3) = gridX (-3) (2 + 1 / 20) := ex 0
    have ey0 : Function.update (gridY v (-(1 / 2))) 0 (v + δ) = gridY (v + δ) (-(1 / 2)) := by
      funext j; fin_cases j <;> rfl
    rw [ex0, ey0] at r0
    have hlo : -(1 / 8) ≤ v + δ := by linarith
    have r1 := r0.turn 1 rfl 1 (look_stay _ 1 (.inl rfl)) (.inl ⟨rfl, rfl⟩)
    rw [ex, ey] at r1
    have r2 := r1.turn 2 rfl 1 (look_hold hlo) (.inl ⟨rfl, rfl⟩)
    have ex2 := ex 2
    have ey2 := ey 2
    change Function.update (gridX (-3) (2 + 1 / 20)) 2 (-1) = _ at ex2
    change Function.update (gridY (v + δ) (-(1 / 2))) 2 (-(1 / 2)) = _ at ey2
    rw [ex2, ey2] at r2
    have r3 := r2.turn 3 rfl 1 (look_stay _ 3 (.inr (.inl rfl))) (.inl ⟨rfl, rfl⟩)
    rw [ex, ey] at r3
    have r4 := r3.turn 4 rfl 1 (look_stay _ 4 (.inr (.inr rfl))) (.inl ⟨rfl, rfl⟩)
    rw [ex, ey] at r4
    have r5 := r4.turn 5 rfl 1 (look_wait hlo hvδ) (.inl ⟨rfl, rfl⟩)
    have ex5 := ex 5
    have ey5 := ey 5
    change Function.update (gridX (-3) (2 + 1 / 20)) 5 (2 + 1 / 20) = _ at ex5
    change Function.update (gridY (v + δ) (-(1 / 2))) 5 0 = _ at ey5
    rw [ex5, ey5] at r5
    have hM : (insert 5 (insert 4 (insert 3 (insert 2 (insert 1 (insert 0 ∅))))) :
        Finset (Fin 6)) = Finset.univ := by decide
    rw [hM] at r5
    exact Occurs.epoch r5

/-! ## The breach of `P2_row` -/

/-- All heights `0`, and the right leader still has its outdated move. -/
def staleT : Fin 6 → Option P := ![none, none, none, none, none, some (pt (7 / 3) 0)]

/-- The pending target of the slow robot. -/
def slowT : Fin 6 → Option P := ![none, none, none, some (pt (1 / 10) 0), none, none]

section run

variable {δ : ℝ} {K : ℕ}

/-- **The breach**: all robots are on one row, not equidistant, and the right leader, which is an end
of the row, has a pending move inwards. -/
theorem reach_breach (hδ : δ ≤ 1 / 1000) {h : ℝ} (h5 : -(1 / 8) ≤ h) (h6 : h < 0)
    (hr : Reach δ K ∅ (gridX (-3) (2 + 1 / 20)) (gridY h (-(1 / 2))) (fun _ => none)) :
    Reach δ K ∅ (gridX (-(7 / 2)) (5 / 2)) flat staleT := by
  -- the left leader comes to the height of the right one
  have r1 := (hr.look 0 rfl 1 (look_up h5 h6) (.inl ⟨rfl, rfl⟩)).arrive 0 _ _ rfl
  have ex1 : Function.update (gridX (-3) (2 + 1 / 20)) 0 (-3) = gridX (-3) (2 + 1 / 20) := by
    funext j; fin_cases j <;> rfl
  have ey1 : Function.update (gridY h (-(1 / 2))) 0 0 = gridY 0 (-(1 / 2)) := by
    funext j; fin_cases j <;> rfl
  have et1 : Function.update (Function.update (fun _ => none : Fin 6 → Option P) 0
      (some (pt (-3) 0))) 0 none = fun _ => none := by
    funext j; fin_cases j <;> rfl
  rw [ex1, ey1, et1] at r1
  -- both leaders look and go out; the left one is seen on its way
  have r2 := (r1.look 0 rfl 1 look_out0 (.inl ⟨rfl, rfl⟩)).look 5 rfl 1 look_out5 (.inl ⟨rfl, rfl⟩)
  have r3 := r2.progress 0 (z := pt (-(7 / 2)) 0) rfl (-3 - 1 / 20) 0
    ⟨9 / 10, 1 / 10, by norm_num, by norm_num, by norm_num, eq_pt
      (by simp [cexPos, gridX]; norm_num) (by simp [cexPos, gridY])⟩
  have ex3 : Function.update (gridX (-3) (2 + 1 / 20)) 0 (-3 - 1 / 20) =
      gridX (-3 - 1 / 20) (2 + 1 / 20) := by
    funext j; fin_cases j <;> rfl
  have ey3 : Function.update (gridY 0 (-(1 / 2))) 0 0 = gridY 0 (-(1 / 2)) := by
    funext j; fin_cases j <;> rfl
  rw [ex3, ey3] at r3
  -- robot `2` goes up, the right leader arrives
  have r4 := ((r3.look 2 rfl 1 look_rise2 (.inl ⟨rfl, rfl⟩)).arrive 2 _ _ rfl).arrive 5 _ _ rfl
  have ex4 : Function.update (Function.update (gridX (-3 - 1 / 20) (2 + 1 / 20)) 2 (-1)) 5 (5 / 2) =
      gridX (-3 - 1 / 20) (5 / 2) := by
    funext j; fin_cases j <;> rfl
  have ey4 : Function.update (Function.update (gridY 0 (-(1 / 2))) 2 (-(1 / 4))) 5 0 =
      gridY 0 (-(1 / 4)) := by
    funext j; fin_cases j <;> rfl
  rw [ex4, ey4] at r4
  -- the right leader looks and turns back; its stop will be at `7/3`
  have r5 := r4.look 5 rfl (1 / 3) look_back (q := pt (7 / 3) 0) (.inr ⟨by norm_num, by norm_num, by
      have h1 := abs_le_dist (cexPos (gridX (-3 - 1 / 20) (5 / 2)) (gridY 0 (-(1 / 4))) 5) (pt 2 0)
      have h2 : |pt 2 0 0 - cexPos (gridX (-3 - 1 / 20) (5 / 2)) (gridY 0 (-(1 / 4))) 5 0| =
          1 / 2 := by
        show |pt 2 0 0 - pt (5 / 2) _ 0| = _
        rw [pt_zero, pt_zero]; norm_num [abs_of_neg]
      rw [h2] at h1
      linarith, by
      symm
      show pt (5 / 2) 0 + (1 / 3 : ℝ) • (pt 2 0 - pt (5 / 2) 0) = _
      apply eq_pt
      · simp; norm_num
      · simp⟩)
  -- the left leader arrives: the break is complete
  have r6 := r5.arrive 0 (-(7 / 2)) 0 rfl
  have ex6 : Function.update (gridX (-3 - 1 / 20) (5 / 2)) 0 (-(7 / 2)) =
      gridX (-(7 / 2)) (5 / 2) := by
    funext j; fin_cases j <;> rfl
  have ey6 : Function.update (gridY 0 (-(1 / 4))) 0 0 = gridY 0 (-(1 / 4)) := by
    funext j; fin_cases j <;> rfl
  rw [ex6, ey6] at r6
  -- the followers go up
  have r7 := (((r6.look 1 rfl 1 (look_top 1) (.inl ⟨rfl, rfl⟩)).look 2 rfl 1 (look_top 2)
    (.inl ⟨rfl, rfl⟩)).look 3 rfl 1 (look_top 3) (.inl ⟨rfl, rfl⟩)).look 4 rfl 1 (look_top 4)
    (.inl ⟨rfl, rfl⟩)
  have r8 := (((r7.arrive 1 _ _ rfl).arrive 2 _ _ rfl).arrive 3 _ _ rfl).arrive 4 _ _ rfl
  convert r8 using 1
  · funext j; fin_cases j <;> rfl
  · funext j; fin_cases j <;> rfl
  · funext j; fin_cases j <;> rfl

theorem rowX_framed {s a : ℝ} (ha : 0 < a) : Framed (rowX s a) s a := by
  have e0 : (rowX s a 0 - (s - a / 2)) / a = -(5 / 2) := by
    show (s - 3 * a - (s - a / 2)) / a = _
    field_simp; ring
  have e5 : (rowX s a 5 - (s - a / 2)) / a = 5 / 2 := by
    show (s + 2 * a - (s - a / 2)) / a = _
    field_simp; ring
  exact
    { ha := ha, h1 := rfl, h2 := rfl, h3 := rfl, h4 := rfl
      w0 := by rw [e0]; exact wide_l (by norm_num) le_rfl
      w5 := by rw [e5]; exact wide_r le_rfl (by norm_num) }

set_option linter.unnecessarySeqFocus false in
/-- **After the breach**: robot `3` gets a target from the old end of the row, then the row is
equidistant with spacing `7/6` and robot `3` still has this target. -/
theorem reach_row (hr : Reach δ K ∅ (gridX (-(7 / 2)) (5 / 2)) flat staleT) :
    Reach δ K ∅ (rowX 0 (7 / 6)) flat slowT := by
  have m1 : StrictMono (gridX (-(7 / 2)) (5 / 2)) := by
    apply strictMono6 <;> norm_num [gridX, Matrix.cons_val]
  have m2 : StrictMono (gridX (-(7 / 2)) (7 / 3)) := by
    apply strictMono6 <;> norm_num [gridX, Matrix.cons_val]
  have hne : ∀ e : ℝ, ¬ ∃ α c : ℝ, ∀ k : Fin 6, gridX (-(7 / 2)) e k = c + α * (k - 5 / 2) := by
    rintro e ⟨α, c, h⟩
    have h0 : (-(7 / 2) : ℝ) = c + α * (((0 : Fin 6) : ℕ) - 5 / 2) := h 0
    have h3 : (0 : ℝ) = c + α * (((3 : Fin 6) : ℕ) - 5 / 2) := h 3
    have h4 : (1 : ℝ) = c + α * (((4 : Fin 6) : ℕ) - 5 / 2) := h 4
    norm_num at h0 h3 h4
    linarith
  have l3 := dest_line m1 (y := flat) (fun _ => rfl) 3 (hne _) (z := 1 / 10)
    (by show 5 * (1 / 10 : ℝ) = (5 - ((3 : Fin 6) : ℕ)) * (-(7 / 2)) + ((3 : Fin 6) : ℕ) * (5 / 2)
        norm_num)
    (by intro j hj; fin_cases j <;> simp at hj ⊢ <;> norm_num [gridX, Matrix.cons_val])
    (by intro j hj; fin_cases j <;> simp at hj ⊢ <;> norm_num [gridX, Matrix.cons_val])
  have r1 := (hr.look 3 rfl 1 l3 (.inl ⟨rfl, rfl⟩)).arrive 5 (7 / 3) 0 rfl
  have ex : Function.update (gridX (-(7 / 2)) (5 / 2)) 5 (7 / 3) = gridX (-(7 / 2)) (7 / 3) := by
    funext j; fin_cases j <;> rfl
  have ey : Function.update flat 5 0 = flat := by funext j; fin_cases j <;> rfl
  rw [ex, ey] at r1
  have l1 := dest_line m2 (y := flat) (fun _ => rfl) 1 (hne _) (z := -(7 / 3))
    (by show 5 * (-(7 / 3) : ℝ) =
          (5 - ((1 : Fin 6) : ℕ)) * (-(7 / 2)) + ((1 : Fin 6) : ℕ) * (7 / 3)
        norm_num)
    (by intro j hj; fin_cases j <;> simp at hj ⊢ <;> norm_num [gridX, Matrix.cons_val])
    (by intro j hj; fin_cases j <;> simp at hj ⊢ <;> norm_num [gridX, Matrix.cons_val])
  have l2 := dest_line m2 (y := flat) (fun _ => rfl) 2 (hne _) (z := -(7 / 6))
    (by show 5 * (-(7 / 6) : ℝ) =
          (5 - ((2 : Fin 6) : ℕ)) * (-(7 / 2)) + ((2 : Fin 6) : ℕ) * (7 / 3)
        norm_num)
    (by intro j hj; fin_cases j <;> simp at hj ⊢ <;> norm_num [gridX, Matrix.cons_val])
    (by intro j hj; fin_cases j <;> simp at hj ⊢ <;> norm_num [gridX, Matrix.cons_val])
  have l4 := dest_line m2 (y := flat) (fun _ => rfl) 4 (hne _) (z := 7 / 6)
    (by show 5 * (7 / 6 : ℝ) =
          (5 - ((4 : Fin 6) : ℕ)) * (-(7 / 2)) + ((4 : Fin 6) : ℕ) * (7 / 3)
        norm_num)
    (by intro j hj; fin_cases j <;> simp at hj ⊢ <;> norm_num [gridX, Matrix.cons_val])
    (by intro j hj; fin_cases j <;> simp at hj ⊢ <;> norm_num [gridX, Matrix.cons_val])
  have r2 := ((r1.look 1 rfl 1 l1 (.inl ⟨rfl, rfl⟩)).look 2 rfl 1 l2 (.inl ⟨rfl, rfl⟩)).look 4 rfl 1
    l4 (.inl ⟨rfl, rfl⟩)
  have r3 := ((r2.arrive 1 _ _ rfl).arrive 2 _ _ rfl).arrive 4 _ _ rfl
  convert r3 using 1
  · funext j; fin_cases j <;> norm_num [rowX, gridX, Function.update, Matrix.cons_val]
  · funext j; fin_cases j <;> rfl
  · funext j; fin_cases j <;> rfl

/-! ## The cycle, for the revised rules -/

theorem row_open {s a : ℝ} (ha : 0 < a) : |(rowX s a 0 - (s - a / 2)) / a - -(5 / 2)| ≠ 1 / 2 := by
  have e0 : (rowX s a 0 - (s - a / 2)) / a = -(5 / 2) := by
    show (s - 3 * a - (s - a / 2)) / a = _
    field_simp; ring
  rw [e0]; norm_num

/-- The left leader's signal on the equidistant row. -/
theorem row_look0 {s a : ℝ} (ha : 0 < a) :
    worldDest 1 (cexPos (rowX s a) flat 0) (sees (rowX s a) flat 0) =
      pt (s - 3 * a + a * (Real.cos (Real.pi / 6) / 3)) (-(a * (Real.sin (Real.pi / 6) / 3))) := by
  have F := rowX_framed (s := s) ha
  have e0 : (rowX s a 0 - (s - a / 2)) / a = -(5 / 2) := by
    show (s - 3 * a - (s - a / 2)) / a = _
    field_simp; ring
  have e5 : (rowX s a 5 - (s - a / 2)) / a = - -(5 / 2) := by
    show (s + 2 * a - (s - a / 2)) / a = _
    field_simp; ring
  have ez : ∀ i j, (flat i - flat j) / a = 0 := fun i j => by simp [flat]
  have := F.dest (y := flat) 0 (row_open ha) (.inr (by rw [pos_sees]; exact rowX_equi ha 0))
    (by rw [F.view0 rfl rfl, ez, ez, ez, e0, e5]; exact clean_signal ((base6 _).2 (.inr rfl)))
  rw [this, Real.sign_of_neg (by norm_num)]
  exact congrArg₂ pt (by ring) (by show (0 : ℝ) + _ = _; ring)

/-- The right leader's signal on the equidistant row. -/
theorem row_look5 {s a : ℝ} (ha : 0 < a) :
    worldDest 1 (cexPos (rowX s a) flat 5) (sees (rowX s a) flat 5) =
      pt (s + 2 * a - a * (Real.cos (Real.pi / 6) / 3)) (-(a * (Real.sin (Real.pi / 6) / 3))) := by
  have F := rowX_framed (s := s) ha
  have e0 : (rowX s a 0 - (s - a / 2)) / a = -(5 / 2) := by
    show (s - 3 * a - (s - a / 2)) / a = _
    field_simp; ring
  have e5 : (rowX s a 5 - (s - a / 2)) / a = 5 / 2 := by
    show (s + 2 * a - (s - a / 2)) / a = _
    field_simp; ring
  have ez : ∀ i j, (flat i - flat j) / a = 0 := fun i j => by simp [flat]
  have := F.dest (y := flat) 5 (row_open ha) (.inr (by rw [pos_sees]; exact rowX_equi ha 5))
    (by rw [F.view5 rfl rfl, ez, ez, ez, e0, e5]; exact clean_signal ((base6 _).2 (.inl rfl)))
  rw [this, Real.sign_of_pos (by norm_num)]
  exact congrArg₂ pt (by ring) (by show (0 : ℝ) + _ = _; ring)

/-- The adversary stops a leader on its way to the signal, after the horizontal distance `d a`. -/
theorem stop_on_way {a d e x0 C D : ℝ} (hC : 1 / 6 ≤ C) (hD : 0 < D) (ha : 0 < a) (hd : 0 < d)
    (hd' : d < 1 / 6) (he : e = 1 ∨ e = -1) (hδ : δ ≤ d * a) :
    ∃ τ v : ℝ, v < 0 ∧ 0 ≤ τ ∧ τ < 1 ∧
      δ ≤ τ * dist (pt x0 0) (pt (x0 + e * (a * C)) (-(a * D))) ∧
      pt (x0 + e * (d * a)) v =
        pt x0 0 + τ • (pt (x0 + e * (a * C)) (-(a * D)) - pt x0 0) := by
  have hC0 : 0 < C := by linarith
  refine ⟨d / C, -(d / C * (a * D)), by have : 0 < d / C * (a * D) := by positivity
                                        linarith, by positivity,
    (div_lt_one hC0).2 (by linarith), ?_, ?_⟩
  · have h1 := abs_le_dist (pt x0 0) (pt (x0 + e * (a * C)) (-(a * D)))
    have h2 : |pt (x0 + e * (a * C)) (-(a * D)) 0 - pt x0 0 0| = a * C := by
      simp only [pt_zero, add_sub_cancel_left]
      rcases he with rfl | rfl
      · rw [one_mul, abs_of_pos (by positivity)]
      · rw [neg_one_mul, abs_neg, abs_of_pos (by positivity)]
    rw [h2] at h1
    calc δ ≤ d * a := hδ
      _ = d / C * (a * C) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  · symm
    apply eq_pt
    · simp; field_simp
    · simp

theorem bentX_mono {s a s' a' : ℝ} (ha : 0 < a) (hs : s' = s + a / 2500) (ha' : a' = 19 / 20 * a) :
    StrictMono (bentX s a s' a') := by
  subst hs ha'
  refine strictMono6 ?_ ?_ ?_ ?_ ?_
  · show s + a / 2500 - 3 * (19 / 20 * a) < s - 2 * a; linarith
  · show s - 2 * a < s - a; linarith
  · show s - a < s + a / 2500; linarith
  · show s + a / 2500 < s + a; linarith
  · show s + a < s + a / 2500 + 2 * (19 / 20 * a); linarith

theorem bentX_uneven {s a s' a' : ℝ} (ha : 0 < a) (hs : s' = s + a / 2500) :
    ¬ ∃ α c : ℝ, ∀ k : Fin 6, k ≠ 0 → k ≠ 5 → bentX s a s' a' k = c + α * (k - 5 / 2) := by
  rintro ⟨α, c, h⟩
  have h1 : s - 2 * a = c + α * (((1 : Fin 6) : ℕ) - 5 / 2) := h 1 (by decide) (by decide)
  have h2 : s - a = c + α * (((2 : Fin 6) : ℕ) - 5 / 2) := h 2 (by decide) (by decide)
  have h3 : s' = c + α * (((3 : Fin 6) : ℕ) - 5 / 2) := h 3 (by decide) (by decide)
  norm_num at h1 h2 h3
  linarith

set_option linter.unusedSimpArgs false in
set_option linter.unnecessarySeqFocus false in
/-- **One cycle of the revised program**: from the row with spacing `a` around `s` to the row with
spacing `19/20 a` around `s + a/2500`; the slow robot keeps its old target. -/
theorem Reach.cycle {s a : ℝ} (hr : Reach δ K ∅ (rowX s a) flat slowT) (ha : 0 < a)
    (hz : s + a / 2500 ≤ 1 / 10) (hδ : δ ≤ 249 / 2500 * a) :
    Reach δ K ∅ (rowX (s + a / 2500) (19 / 20 * a)) flat slowT := by
  set s' := s + a / 2500 with hs'
  set a' := 19 / 20 * a with ha'
  have hC : 1 / 6 ≤ Real.cos (Real.pi / 6) / 3 := by
    have : Real.cos (Real.pi / 3) ≤ Real.cos (Real.pi / 6) := by
      apply Real.cos_le_cos_of_nonneg_of_le_pi <;> linarith [Real.pi_pos]
    rw [Real.cos_pi_div_three] at this
    linarith
  have hD : 0 < Real.sin (Real.pi / 6) / 3 := by rw [Real.sin_pi_div_six]; norm_num
  obtain ⟨τ0, v0, hv0, t0, t0', td0, tq0⟩ := stop_on_way (δ := δ) (a := a) (d := 94 / 625) (e := 1)
    (x0 := s - 3 * a) hC hD ha (by norm_num) (by norm_num) (.inl rfl) (by linarith)
  obtain ⟨τ5, v5, hv5, t5, t5', td5, tq5⟩ := stop_on_way (δ := δ) (a := a) (d := 249 / 2500)
    (e := -1) (x0 := s + 2 * a) hC hD ha (by norm_num) (by norm_num) (.inr rfl) (by linarith)
  have x0e : s - 3 * a + 1 * (94 / 625 * a) = s' - 3 * a' := by rw [hs', ha']; ring
  have x5e : s + 2 * a + -1 * (249 / 2500 * a) = s' + 2 * a' := by rw [hs', ha']; ring
  rw [x0e] at tq0
  rw [x5e] at tq5
  -- the leaders look and are stopped on the way
  have r1 := hr.look 0 rfl τ0 (row_look0 ha) (q := pt (s' - 3 * a') v0)
    (.inr ⟨t0, t0', by rw [one_mul] at td0; exact td0, by rw [one_mul] at tq0; exact tq0⟩)
  have r2 := r1.look 5 rfl τ5 (row_look5 ha) (q := pt (s' + 2 * a') v5)
    (.inr ⟨t5, t5', by rw [neg_one_mul, ← sub_eq_add_neg] at td5; exact td5,
      by rw [neg_one_mul, ← sub_eq_add_neg] at tq5; exact tq5⟩)
  have r3 := (r2.arrive 0 _ _ rfl).arrive 5 _ _ rfl
  -- the slow robot is seen a little further
  have r4 := r3.progress 3 (z := pt (1 / 10) 0) rfl s' 0
    (segment_row (p := s) (by rw [hs']; linarith) hz)
  have ex : (Function.update (Function.update (Function.update (rowX s a) 0 (s' - 3 * a')) 5
      (s' + 2 * a')) 3 s') = bentX s a s' a' := by
    funext j; fin_cases j <;> rfl
  have ey : (Function.update (Function.update (Function.update flat 0 v0) 5 v5) 3 0) =
      ![v0, 0, 0, 0, 0, v5] := by
    funext j; fin_cases j <;> rfl
  have et : (Function.update (Function.update (Function.update (Function.update slowT 0
      (some (pt (s' - 3 * a') v0))) 5 (some (pt (s' + 2 * a') v5))) 0 none) 5 none) = slowT := by
    funext j; fin_cases j <;> rfl
  rw [ex, ey, et] at r4
  have hm := bentX_mono (s := s) ha hs' ha'
  have hng := bentX_uneven (s := s) (a' := a') ha hs'
  have hy : ∀ j, (![v0, 0, 0, 0, 0, v5] : Fin 6 → ℝ) j ≤ 0 := by
    intro j; fin_cases j
    · exact hv0.le
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact le_rfl
    · exact hv5.le
  have hnf : ∀ i, ¬ ∃ α c, InFrame 6 α c (pos (cexPos (bentX s a s' a') ![v0, 0, 0, 0, 0, v5] i)
      (sees (bentX s a s' a') ![v0, 0, 0, 0, 0, v5] i)) := by
    rintro i ⟨α, c, h, -⟩; exact hng ⟨α, c, frame_gaps hm h⟩
  -- the leaders rise to the row
  have r5 := r4.look 0 rfl 1 (dest_rise hm 0 1 0 rfl hv0 hy (hnf 0)) (.inl ⟨rfl, rfl⟩)
  have r6 := r5.look 5 rfl 1 (dest_rise hm 5 1 0 rfl hv0 hy (hnf 5)) (.inl ⟨rfl, rfl⟩)
  have r7 := (r6.arrive 0 _ _ rfl).arrive 5 _ _ rfl
  have ex2 : (Function.update (Function.update (bentX s a s' a') 0 (bentX s a s' a' 0)) 5
      (bentX s a s' a' 5)) = bentX s a s' a' := by
    funext j; fin_cases j <;> rfl
  have ey2 : (Function.update (Function.update (![v0, 0, 0, 0, 0, v5] : Fin 6 → ℝ) 0 0) 5 0) =
      flat := by
    funext j; fin_cases j <;> rfl
  have et2 : (Function.update (Function.update (Function.update (Function.update slowT 0
      (some (pt (bentX s a s' a' 0) 0))) 5 (some (pt (bentX s a s' a' 5) 0))) 0 none) 5 none) =
      slowT := by
    funext j; fin_cases j <;> rfl
  rw [ex2, ey2, et2] at r7
  -- the three other followers go to the equidistant places
  have hne : ¬ ∃ α c : ℝ, ∀ k : Fin 6, bentX s a s' a' k = c + α * (k - 5 / 2) := by
    rintro ⟨α, c, h⟩; exact hng ⟨α, c, fun k _ _ => h k⟩
  have b0 : bentX s a s' a' 0 = s' - 3 * a' := rfl
  have b1 : bentX s a s' a' 1 = s - 2 * a := rfl
  have b2 : bentX s a s' a' 2 = s - a := rfl
  have b3 : bentX s a s' a' 3 = s' := rfl
  have b4 : bentX s a s' a' 4 = s + a := rfl
  have b5 : bentX s a s' a' 5 = s' + 2 * a' := rfl
  have l1 := dest_line hm (y := flat) (fun _ => rfl) 1 hne (z := s' - 2 * a')
    (by rw [b0, b5]; norm_num; ring)
    (by intro j hj; fin_cases j <;> simp at hj ⊢ <;>
          simp only [b0, b1, b2, b3, b4, b5, hs', ha'] <;> linarith)
    (by intro j hj; fin_cases j <;> simp at hj ⊢ <;>
          simp only [b0, b1, b2, b3, b4, b5, hs', ha'] <;> linarith)
  have l2 := dest_line hm (y := flat) (fun _ => rfl) 2 hne (z := s' - a')
    (by rw [b0, b5]; norm_num; ring)
    (by intro j hj; fin_cases j <;> simp at hj ⊢ <;>
          simp only [b0, b1, b2, b3, b4, b5, hs', ha'] <;> linarith)
    (by intro j hj; fin_cases j <;> simp at hj ⊢ <;>
          simp only [b0, b1, b2, b3, b4, b5, hs', ha'] <;> linarith)
  have l4 := dest_line hm (y := flat) (fun _ => rfl) 4 hne (z := s' + a')
    (by rw [b0, b5]; norm_num; ring)
    (by intro j hj; fin_cases j <;> simp at hj ⊢ <;>
          simp only [b0, b1, b2, b3, b4, b5, hs', ha'] <;> linarith)
    (by intro j hj; fin_cases j <;> simp at hj ⊢ <;>
          simp only [b0, b1, b2, b3, b4, b5, hs', ha'] <;> linarith)
  have r8 := ((r7.look 1 rfl 1 l1 (.inl ⟨rfl, rfl⟩)).look 2 rfl 1 l2 (.inl ⟨rfl, rfl⟩)).look 4 rfl 1
    l4 (.inl ⟨rfl, rfl⟩)
  have r9 := ((r8.arrive 1 _ _ rfl).arrive 2 _ _ rfl).arrive 4 _ _ rfl
  convert r9 using 1
  · funext j; fin_cases j <;> rfl
  · funext j; fin_cases j <;> rfl
  · funext j; fin_cases j <;> rfl

/-- After `k ≤ 50` cycles the spacing is `7/6 (19/20)^k`, and the slow robot is still before
`7/750`. -/
theorem reach_cycles (hδ : δ ≤ 1 / 1000) (hr : Reach δ K ∅ (rowX 0 (7 / 6)) flat slowT) :
    ∀ k ≤ 50, Reach δ K ∅ (rowX (7 / 750 * (1 - (19 / 20) ^ k)) (7 / 6 * (19 / 20) ^ k)) flat slowT
  | 0, _ => by
    have e : (rowX (7 / 750 * (1 - (19 / 20) ^ 0)) (7 / 6 * (19 / 20) ^ 0)) = rowX 0 (7 / 6) := by
      norm_num
    rw [e]; exact hr
  | k + 1, hk => by
    have hp : (0 : ℝ) < (19 / 20) ^ k := by positivity
    have hp1 : ((19 : ℝ) / 20) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hle : ((19 : ℝ) / 20) ^ 50 ≤ (19 / 20) ^ k :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h50 : (1 : ℝ) / 20 ≤ (19 / 20) ^ 50 := by norm_num
    have h := (reach_cycles hδ hr k (by omega)).cycle (by positivity) (by linarith) (by linarith)
    convert h using 2
    · rw [pow_succ]; ring
    · rw [pow_succ]; ring

/-- After any number of epochs there is a row in which the spacing is less than the way that the slow
robot still has to go. -/
theorem reach_narrow (h0 : 0 < δ) (hδ : δ ≤ 1 / 1000) (hK : K * δ ≤ 1 / 10) :
    ∃ s a : ℝ, 0 < a ∧ s + a < 1 / 10 ∧ Reach δ K ∅ (rowX s a) flat slowT := by
  have hKδ : 0 ≤ (K : ℝ) * δ := by positivity
  refine ⟨_, _, by positivity, ?_, reach_cycles hδ (reach_row (reach_breach hδ (by linarith)
    (by linarith) (reach_low h0 K hK))) 50 le_rfl⟩
  norm_num

/-! ## The refutations -/

theorem state_posAt {r : CexRun δ} {N : ℕ} {x y : Fin 6 → ℝ} {t : Fin 6 → Option P}
    (h : r.state N = stateOf δ x y t) (i : Fin 6) : r.posAt N i = pt (x i) (y i) := by
  show ((r.state N).conf i).1.1 = _
  rw [h]
  rfl

/-- **Two robots meet, after any number `K` of epochs**: an admitted run of the revised program from
six robots with distinct abscissae, for every `δ ≤ 1/1000` with `K δ ≤ 1/10`. -/
theorem exists_meeting (h0 : 0 < δ) (hδ : δ ≤ 1 / 1000) (hK : K * δ ≤ 1 / 10) :
    ∃ r : CexRun δ, EAdmitted (axesAt δ) cexW.1 r ∧
      ∃ N, r.EpochsBetween K 0 N ∧ r.posAt N (3 : Fin 6) = r.posAt N (4 : Fin 6) := by
  obtain ⟨s, a, ha, hz, h⟩ := reach_narrow h0 hδ hK
  have h1 := h.progress 3 (z := pt (1 / 10) 0) rfl (s + a) 0
    (segment_row (p := s) (by linarith) hz.le)
  obtain ⟨r, hr, N, hE, hN⟩ := occurs_admitted h1
  exact ⟨r, hr, N, hE, by rw [state_posAt hN, state_posAt hN]; rfl⟩

/-- **A robot passes its neighbour**, after any number of epochs. -/
theorem exists_passing (h0 : 0 < δ) (hδ : δ ≤ 1 / 1000) (hK : K * δ ≤ 1 / 10) :
    ∃ r : CexRun δ, EAdmitted (axesAt δ) cexW.1 r ∧
      ∃ N, r.EpochsBetween K 0 N ∧ r.posAt N (4 : Fin 6) 0 < r.posAt N (3 : Fin 6) 0 := by
  obtain ⟨s, a, ha, hz, h⟩ := reach_narrow h0 hδ hK
  obtain ⟨r, hr, N, hE, hN⟩ := occurs_admitted (h.arrive 3 _ _ rfl)
  refine ⟨r, hr, N, hE, ?_⟩
  rw [state_posAt hN, state_posAt hN, pt_zero, pt_zero]
  exact hz

end run

/-- **P2, second part, is false** for the revised program. -/
theorem not_P2_collision : ¬ P2_collision := by
  intro h
  obtain ⟨r, hr, N, -, hN⟩ := exists_meeting (δ := 1 / 1000) (K := 0) (by norm_num) le_rfl
    (by norm_num)
  have := h (1 / 1000) (by norm_num) cexW r hr N hN
  have e : (3 : ℕ) = 4 := congrArg Fin.val this
  omega

/-- **P2, first part, is false** for the revised program. -/
theorem not_P2_order : ¬ P2_order := by
  intro h
  obtain ⟨r, hr, N, -, hN⟩ := exists_passing (δ := 1 / 1000) (K := 0) (by norm_num) le_rfl
    (by norm_num)
  have h0 : ∀ i : Fin 6, r.posAt 0 i = pt (startX i) (startY i) := fun i => by
    show (r.c₀ i).1.1 = _
    rw [hr.1]
    rfl
  refine lt_asymm hN (h (1 / 1000) (by norm_num) cexW r hr 0 ?_ N (Nat.zero_le _) (3 : Fin 6)
    (4 : Fin 6) ?_)
  · intro i j hij
    refine startX_mono.injective ?_
    have e : r.posAt 0 i 0 = r.posAt 0 j 0 := hij
    rwa [h0 i, h0 j, pt_zero, pt_zero] at e
  · rw [h0, h0, pt_zero, pt_zero]
    exact startX_mono (by decide)

/-- **P3 is false** for the revised program: "for ever" fails for every constant `C`, since the
meeting can come after any number of epochs. -/
theorem not_P3_columns : ¬ P3_columns := by
  rintro ⟨C, h⟩
  have hp : (0 : ℝ) < 1000 * ((C * 6 : ℕ) + 1) := by positivity
  have h1 : (0 : ℝ) ≤ (C * 6 : ℕ) := Nat.cast_nonneg _
  obtain ⟨r, hr, N, hE, hN⟩ := exists_meeting (δ := 1 / (1000 * ((C * 6 : ℕ) + 1))) (K := C * 6)
    (by positivity) (one_div_le_one_div_of_le (by norm_num) (by linarith)) (by
      rw [mul_one_div, div_le_iff₀ hp]; linarith)
  have := h _ (by positivity) cexW r hr ⟨(0 : Fin 6), (1 : Fin 6), by decide⟩ N hE N le_rfl
    (a₁ := (3 : Fin 6)) (a₂ := (4 : Fin 6)) (by simp only [hN])
  have e : (3 : ℕ) = 4 := congrArg Fin.val this
  omega

/-- **The invariant `P2_row` is false** for the revised program: all robots are on one row, not
equidistant, and the right end robot has a pending move inwards. -/
theorem not_P2_row : ¬ P2_row := by
  intro h
  have hr0 : Reach (1 / 1000) 0 ∅ (gridX (-(7 / 2)) (5 / 2)) flat staleT :=
    reach_breach le_rfl (by norm_num) (by norm_num) (reach_start (1 / 1000))
  obtain ⟨r, hr, N, -, hN⟩ := occurs_admitted hr0
  have hpos : r.posAt N = cexPos (gridX (-(7 / 2)) (5 / 2)) flat := funext fun i => state_posAt hN i
  have hm : StrictMono (gridX (-(7 / 2)) (5 / 2)) := by
    apply strictMono6 <;> norm_num [gridX, Matrix.cons_val]
  have himg : Finset.univ.image (cexPos (gridX (-(7 / 2)) (5 / 2)) flat) =
      pos (cexPos (gridX (-(7 / 2)) (5 / 2)) flat 5)
        (Async.sees (gridX (-(7 / 2)) (5 / 2)) flat 5) := by
    ext p; rw [mem_pos_sees]; simp [eq_comm]
  have hx : ∀ i, cexPos (gridX (-(7 / 2)) (5 / 2)) flat i 0 = gridX (-(7 / 2)) (5 / 2) i :=
    fun i => by simp [cexPos]
  have hspot : IsSpot (Finset.univ.image (cexPos (gridX (-(7 / 2)) (5 / 2)) flat))
      (cexPos (gridX (-(7 / 2)) (5 / 2)) flat 5) (cexPos (gridX (-(7 / 2)) (5 / 2)) flat 0)
      (cexPos (gridX (-(7 / 2)) (5 / 2)) flat 5) (5 / 2) := by
    unfold IsSpot
    rw [himg, hx 5, hx 0, leftOf_sees hm, rightOf_sees hm]
    show (((5 : ℕ) : ℝ) + ((5 - 5 : ℕ) : ℝ)) * (5 / 2) =
      ((5 - 5 : ℕ) : ℝ) * (-(7 / 2)) + ((5 : ℕ) : ℝ) * (5 / 2)
    norm_num
  have key := h (1 / 1000) (by norm_num) cexW r hr (by decide)
    ⟨(0 : Fin 6), (1 : Fin 6), by decide⟩ N
    (by rw [hpos]; intro i j hij; exact hm.injective ((hx i).symm.trans (Eq.trans hij (hx j))))
    (by rw [hpos]; intro i j; simp [cexPos, flat])
    (by
      rw [hpos]
      rintro ⟨α, c, he⟩
      have he' : Equi 6 α c (pos (cexPos (gridX (-(7 / 2)) (5 / 2)) flat 5)
        (Async.sees (gridX (-(7 / 2)) (5 / 2)) flat 5)) := himg ▸ he
      have h0 : (-(7 / 2) : ℝ) = c + α * (((0 : Fin 6) : ℕ) - 5 / 2) := equi_gaps hm he' 0
      have h3 : (0 : ℝ) = c + α * (((3 : Fin 6) : ℕ) - 5 / 2) := equi_gaps hm he' 3
      have h4 : (1 : ℝ) = c + α * (((4 : Fin 6) : ℕ) - 5 / 2) := equi_gaps hm he' 4
      norm_num at h0 h3 h4
      linarith)
    (5 : Fin 6) (0 : Fin 6) (5 : Fin 6)
    (by
      rw [hpos]; intro (j : Fin 6)
      refine ⟨(hx 0).trans_le ((hm.monotone (Fin.zero_le j)).trans_eq (hx j).symm),
        (hx j).trans_le ((hm.monotone (Fin.le_last j)).trans_eq (hx 5).symm)⟩)
    (5 / 2) (by rw [hpos]; exact hspot)
  have h2 := key.2
  have e1 : Columns.aimOf (r.state N) (5 : Fin 6) = pt (7 / 3) 0 := by rw [hN]; rfl
  have e2 : r.posAt N (5 : Fin 6) 0 = 5 / 2 := by rw [hpos, hx]; rfl
  rw [e2, Set.uIcc_self, Set.mem_singleton_iff] at h2
  have h3 : pt (7 / 3) 0 0 = 5 / 2 := (congrArg (fun p : P => p 0) e1).symm.trans h2
  rw [pt_zero] at h3
  norm_num at h3

end

end MobilityMatters.Survey.Separation.Async.Revised

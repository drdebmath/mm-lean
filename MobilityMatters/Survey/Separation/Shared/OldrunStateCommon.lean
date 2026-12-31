module

public import MobilityMatters.Survey.Separation.Async.RevisedOrder

@[expose] public section

/-!
# One proof of `oldRun_state` for the programs of `separation/async`

Hub task 7081.  The five `oldRun_state` proofs of `Async/RevisedOrder.lean`,
`Async/OrderTwo.lean`, `Async/RevisedThree.lean`, `Async/RevisedFour.lean` and
`Async/RevisedFive.lean` agree as text, but `program` and `oldRun` are different
definitions in each file.  This file states the argument once for any program `π`
that agrees with the first program (`Async/Program.lean`) on a shared view
(`dest_same` in each file), with the same events and choices: while two robots
share an abscissa, a run of `π` and the corresponding run of the first program
are in the same state, and a robot that has only looked has seen a frame with
injective, shared places.  Each file's `oldRun_state` is a one-line application;
`Async/RevisedOrder.lean` keeps the original proof as the source.

| source | Lean name | status |
|---|---|---|
| two runs agree while two robots share an abscissa, for any `π` agreeing on shared views | `oldRunOf_state` | PROVED |
| the five `oldRun_state` theorems | `Revised.oldRun_state`, `Revised.Two.oldRun_state`, `Revised.Three.oldRun_state`, `Revised.Three.Four.oldRun_state`, `Revised.Three.Four.Five.oldRun_state` | PROVED (applications) |
-/

namespace MobilityMatters.Survey.Separation.Shared

open MobilityMatters.Common
open MobilityMatters.Plane
open MobilityMatters.Assemble.Plane
open MobilityMatters.Assemble.Plane.Separation
open MobilityMatters.Assemble.Plane.SeparationAsync
open MobilityMatters.Assemble.PlaneEvents
open MobilityMatters.Survey.Separation.AsyncModel
open MobilityMatters.Survey.Separation.Async.Revised

noncomputable section

open scoped Classical

variable {δ : ℝ} {w : SepWorld}
  {π : ColouredProgram PlaneMultiplicity.none.level}

/-- The run of the first program with the same events and choices as a run of `π`. -/
def oldRunOf (r : SepERun (axesAt δ) π w.1 w.junk) :
    SepERun (axesAt δ) Async.program w.1 w.junk := ⟨r.c₀, r.ev, r.adv⟩

theorem oldRunOf_kind (r : SepERun (axesAt δ) π w.1 w.junk) :
    ∀ t i, SameKind ((r.state t).phase i) (((oldRunOf r).state t).phase i)
  | 0, _ => trivial
  | t + 1, i => sameKind_run (oldRunOf_kind r t) (r.adv t) (r.ev t) i

theorem oldRunOf_looks (r : SepERun (axesAt δ) π w.1 w.junk) {t : ℕ} {i : Fin w.1.n}
    (h : r.Looks t i) : (oldRunOf r).Looks t i := by
  refine ⟨h.1, ?_⟩
  have := oldRunOf_kind r t i
  rw [h.2] at this
  cases h' : ((oldRunOf r).state t).phase i with
  | idle => rfl
  | looked a cf => rw [h'] at this; exact this.elim
  | moving y => rw [h'] at this; exact this.elim

theorem oldRunOf_completes (r : SepERun (axesAt δ) π w.1 w.junk) {t : ℕ} {i : Fin w.1.n}
    (h : r.Completes t i) : (oldRunOf r).Completes t i := by
  refine ⟨h.1, ?_⟩
  obtain ⟨y, hy⟩ := h.2
  have := oldRunOf_kind r t i
  rw [hy] at this
  cases h' : ((oldRunOf r).state t).phase i with
  | idle => rw [h'] at this; exact this.elim
  | looked a cf => rw [h'] at this; exact this.elim
  | moving y => exact ⟨y, rfl⟩

theorem oldRunOf_admitted {r : SepERun (axesAt δ) π w.1 w.junk}
    (hr : EAdmitted (axesAt δ) w.1 r) : EAdmitted (axesAt δ) w.1 (oldRunOf r) :=
  ⟨hr.1, fun i T => by
    obtain ⟨t, ht, h⟩ := hr.2.1 i T
    exact ⟨t, ht, oldRunOf_completes r h⟩, hr.2.2⟩

/-- As long as two robots share an abscissa, the runs of `π` and of the first
program are in the same state; `hdes` is `dest_same` of the file using it. -/
theorem oldRunOf_state (hδ : 0 < δ) {r : SepERun (axesAt δ) π w.1 w.junk}
    (hr : EAdmitted (axesAt δ) w.1 r) (h2 : ∃ i j, w.1.col i ≠ w.1.col j)
    (hdes : ∀ {n m : ℕ} {δ' : ℝ} {adv : PlaneAdv n}
      (_hF : FramesOk (framesValue (axesAt δ').frames) adv)
      {cfg : Fin n → P × Fin m} (_hp : Function.Injective fun j => (cfg j).1)
      (_hs : ∃ i j, i ≠ j ∧ (cfg i).1 0 = (cfg j).1 0) (i : Fin n),
      π.dest m (ColouredView.ofSnapshot ((colouredSystem (axesAt δ') n m).look adv cfg i)) =
        Async.program.dest m
          (ColouredView.ofSnapshot ((colouredSystem (axesAt δ') n m).look adv cfg i))) :
    ∀ t, (∀ s < t, ∃ i j, i ≠ j ∧ r.posAt s i 0 = r.posAt s j 0) →
      (oldRunOf r).state t = r.state t ∧ ∀ i a cf, (r.state t).phase i = .looked a cf →
        FramesOk (framesValue (axesAt δ).frames) a ∧ (Function.Injective fun j => (cf j).1) ∧
          SharedIn fun j => (cf j).1
  | 0, _ => ⟨rfl, fun i a cf h => by cases h⟩
  | t + 1, hT => by
    obtain ⟨he, hl⟩ := oldRunOf_state hδ hr h2 hdes t fun s hs => hT s (by omega)
    have hsame : ∀ s ≤ t, (oldRunOf r).state s = r.state s := fun s hs =>
      (oldRunOf_state hδ hr h2 hdes s fun u hu => hT u (by omega)).1
    have hinj : Function.Injective (r.posAt t) := by
      have hI := MobilityMatters.Survey.Separation.Async.Columns.invAt_until hδ (oldRunOf_admitted hr) h2 (T := t) (fun s hs => by
        obtain ⟨i, j, hij, h⟩ := hT s (by omega)
        refine ⟨i, j, hij, ?_⟩
        show MobilityMatters.Survey.Separation.Async.Columns.placeOf ((oldRunOf r).state s) i 0 = MobilityMatters.Survey.Separation.Async.Columns.placeOf ((oldRunOf r).state s) j 0
        rw [hsame s hs]; exact h) t le_rfl
      have h := hI.1.injective w.2.2.1
      have e : (oldRunOf r).posAt t = r.posAt t := by
        funext i
        show (((oldRunOf r).state t).conf i).1.1 = _
        rw [he]; rfl
      rwa [e] at h
    have hsh : SharedIn fun j => ((r.state t).seen j).1 := hT t (by omega)
    have hinj : Function.Injective fun j => ((r.state t).seen j).1 := hinj
    have hF : FramesOk (framesValue (axesAt δ).frames) (r.adv t) := hr.2.2.left t
    show ((oldRunOf r).state t).run _ _ (r.adv t) (r.ev t) = (r.state t).run _ _ (r.adv t) (r.ev t) ∧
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
        have hd := hdes h1 h2 h3 j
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

end

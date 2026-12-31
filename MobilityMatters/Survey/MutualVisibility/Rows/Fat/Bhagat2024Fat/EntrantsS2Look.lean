module

public import MobilityMatters.Survey.MutualVisibility.Rows.Fat.Bhagat2024Fat.Bridge

@[expose] public section

/-!
# Mutual visibility, fat robots ([Bhagat2024Fat]): a colour change of bhagatProg is the Compute of an earlier Look (entry_look)

Piece of hub task #3407 (`entrants_s2`, case S2 of Lemma 3.1, pp. 87-88).

Engine lemma. Prove entry_look: if colAt r (t+1) l ≠ colAt r t l in an admitted event run of bhagatProg, then r.ev t = .compute l with phase looked a cf (only a Compute changes a colour, EState.run); the looked phase was set at a Look at some s ≤ t when l was idle, with cf = (r.state s).seen = fun j => (posAt s j, colAt r s j); the phase stays looked from s+1 to t so l's colour is unchanged (colAt r s l = colAt r t l); Bridge.compute_gRule gives σ and the new colour. Copy fb_step/fb_inv style inductions from Bridge.lean.

| source | Lean name | status |
|---|---|---|
| [Bhagat2024Fat] Lemma 3.1 (piece) | see below | PROVED (this piece, hub task #3440) |
| engine: only a *Compute* changes a colour | `el_col` | PROVED |
| engine: a held snapshot comes from an earlier *Look* of an idle robot, colour unchanged since | `el_step`, `el_inv` | PROVED |
| engine lemma | `entry_look` | PROVED |

Status (hub task #3440): PROVED.  `el_col` and `el_step` are case analyses of `EState.run`
(as `Bridge.fb_step`); `el_inv` is the induction over the run (as `Bridge.fb_inv`); the new
colour comes from `Bridge.compute_gRule`.  Axioms: propext, Classical.choice, Quot.sound.
-/

namespace MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.EntryLook

open MobilityMatters MobilityMatters.Assemble.Plane MobilityMatters.Common
  MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Survey.MutualVisibility.Models
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Stmts
open MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.Program

theorem el_upd {n : ℕ} {α : Type*} {β : Type*} {γ : Type*} (f : Fin n → (α × β) × γ)
    (j i : Fin n) (v : (α × β) × γ) (h : i ≠ j) :
    (Function.update f j v i).1.2 = (f i).1.2 := by
  rw [Function.update_of_ne h]

theorem el_upd_self {n : ℕ} {α : Type*} {β : Type*} {γ : Type*} (f : Fin n → (α × β) × γ)
    (i : Fin n) (q : α) (c : γ) :
    (Function.update f i ((q, (f i).1.2), c) i).1.2 = (f i).1.2 := by
  rw [Function.update_self]

/-- One event: a robot holding a snapshot after the event either held it before (its colour
unchanged by the event), or took its *Look* at this event while idle. -/
theorem el_step {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (s : Assemble.PlaneEvents.EState sys S) (adv : sys.Adv)
    (e : Assemble.PlaneEvents.Ev n sys.Pos) (i : Fin n) (a : sys.Adv)
    (cf : Fin n → sys.Pos × sys.Light)
    (h : (s.run alg paths adv e).phase i = .looked a cf) :
    (s.phase i = .looked a cf ∧ ((s.run alg paths adv e).conf i).1.2 = (s.conf i).1.2) ∨
    (e = .look i ∧ s.phase i = .idle ∧ a = adv ∧ cf = s.seen ∧
      (s.run alg paths adv e).conf = s.conf) := by
  cases e with
  | idle => exact Or.inl ⟨h, rfl⟩
  | look j =>
    rcases hj : s.phase j with _ | ⟨a0, cf0⟩ | y
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self] at h
        cases h
        exact Or.inr ⟨rfl, hj, rfl, rfl, by first | rfl | exact True.intro⟩
      · rw [Function.update_of_ne hij] at h
        exact Or.inl ⟨h, by first | rfl | exact True.intro⟩
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      exact Or.inl ⟨h, by first | rfl | exact True.intro⟩
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      exact Or.inl ⟨h, by first | rfl | exact True.intro⟩
  | compute j =>
    rcases hj : s.phase j with _ | ⟨a0, cf0⟩ | y
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      exact Or.inl ⟨h, by first | rfl | exact True.intro⟩
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self] at h
        cases h
      · rw [Function.update_of_ne hij] at h
        exact Or.inl ⟨h, el_upd _ _ _ _ hij⟩
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      exact Or.inl ⟨h, by first | rfl | exact True.intro⟩
  | progress j q =>
    rcases hj : s.phase j with _ | ⟨a0, cf0⟩ | y
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      exact Or.inl ⟨h, by first | rfl | exact True.intro⟩
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      exact Or.inl ⟨h, by first | rfl | exact True.intro⟩
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      by_cases hon : paths.on (s.conf j).1.1 y q
      · simp only [hon, ↓reduceIte] at h ⊢
        refine Or.inl ⟨h, ?_⟩
        by_cases hij : i = j
        · subst hij
          exact el_upd_self _ _ _ _
        · exact el_upd _ _ _ _ hij
      · simp only [hon, ↓reduceIte] at h ⊢
        exact Or.inl ⟨h, by first | rfl | exact True.intro⟩
  | arrive j =>
    rcases hj : s.phase j with _ | ⟨a0, cf0⟩ | y
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      exact Or.inl ⟨h, by first | rfl | exact True.intro⟩
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      exact Or.inl ⟨h, by first | rfl | exact True.intro⟩
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h ⊢
      by_cases hij : i = j
      · subst hij
        rw [Function.update_self] at h
        cases h
      · rw [Function.update_of_ne hij] at h
        exact Or.inl ⟨h, el_upd _ _ _ _ hij⟩

/-- One event: a robot's colour changes only at its own *Compute*, while it holds a snapshot. -/
theorem el_col {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (s : Assemble.PlaneEvents.EState sys S) (adv : sys.Adv)
    (e : Assemble.PlaneEvents.Ev n sys.Pos) (i : Fin n)
    (h : ((s.run alg paths adv e).conf i).1.2 ≠ (s.conf i).1.2) :
    e = .compute i ∧ ∃ a cf, s.phase i = .looked a cf := by
  cases e with
  | idle => exact (h rfl).elim
  | look j =>
    rcases hj : s.phase j with _ | ⟨a0, cf0⟩ | y
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h
      exact (h rfl).elim
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h
      exact (h rfl).elim
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h
      exact (h rfl).elim
  | compute j =>
    rcases hj : s.phase j with _ | ⟨a0, cf0⟩ | y
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h
      exact (h rfl).elim
    · by_cases hij : i = j
      · subst hij
        exact ⟨rfl, a0, cf0, hj⟩
      · simp only [Assemble.PlaneEvents.EState.run, hj] at h
        exact (h (el_upd _ _ _ _ hij)).elim
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h
      exact (h rfl).elim
  | progress j q =>
    rcases hj : s.phase j with _ | ⟨a0, cf0⟩ | y
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h
      exact (h rfl).elim
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h
      exact (h rfl).elim
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h
      by_cases hon : paths.on (s.conf j).1.1 y q
      · simp only [hon, ↓reduceIte] at h
        by_cases hij : i = j
        · subst hij
          exact (h (el_upd_self _ _ _ _)).elim
        · exact (h (el_upd _ _ _ _ hij)).elim
      · simp only [hon, ↓reduceIte] at h
        exact (h rfl).elim
  | arrive j =>
    rcases hj : s.phase j with _ | ⟨a0, cf0⟩ | y
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h
      exact (h rfl).elim
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h
      exact (h rfl).elim
    · simp only [Assemble.PlaneEvents.EState.run, hj] at h
      by_cases hij : i = j
      · subst hij
        exact (h (el_upd_self _ _ _ _)).elim
      · exact (h (el_upd _ _ _ _ hij)).elim

/-- In an event run, a held snapshot was taken at an earlier *Look* of an idle robot, it is the
configuration of that time, and the robot's colour has not changed since. -/
theorem el_inv {n : ℕ} {sys : MobilityMatters.Common.System (Fin n)} {S : Type*}
    {alg : MobilityMatters.Common.Algorithm sys S} {paths : Assemble.PlaneEvents.Paths sys}
    (r : Assemble.PlaneEvents.ERun sys alg paths) :
    ∀ t i a cf, (r.state t).phase i = .looked a cf →
      ∃ s, s < t ∧ r.ev s = .look i ∧ (r.state s).phase i = .idle ∧ a = r.adv s ∧
        cf = (r.state s).seen ∧ ((r.state t).conf i).1.2 = ((r.state s).conf i).1.2 := by
  intro t
  induction t with
  | zero =>
    intro i a cf h
    simp [Assemble.PlaneEvents.ERun.state] at h
  | succ t ih =>
    intro i a cf h
    rcases el_step (r.state t) (r.adv t) (r.ev t) i a cf h with
      ⟨h1, h2⟩ | ⟨he, hidle, rfl, rfl, hc⟩
    · obtain ⟨s, hs, hl, hi, ha, hcf, hcol⟩ := ih i a cf h1
      exact ⟨s, Nat.lt_succ_of_lt hs, hl, hi, ha, hcf, h2.trans hcol⟩
    · exact ⟨t, Nat.lt_succ_self t, he, hidle, rfl, rfl,
        congrArg (fun c => (c i).1.2) hc⟩

/-- **A colour change is the *Compute* of a *Look***: if robot `l` changes its colour at step
`t`, it took a *Look* at some time `s ≤ t` (idle at `s`), its colour did not change from `s`
to `t`, and its new colour is that of `gRule σ` on its position and global view at time `s`. -/
theorem entry_look {k : ℕ} (inst : PlaneInstance k) (r : Stmts.Run bhagatProg k inst)
    (d : PlaneEventCrash r) (hadm : RunAdmitted bhagatProg inst r d) (t : ℕ) (l : Fin k)
    (hne : colAt r (t + 1) l ≠ colAt r t l) :
    ∃ s, s ≤ t ∧ r.ev s = .look l ∧ (r.state s).phase l = .idle ∧
      colAt r s l = colAt r t l ∧ ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        colAt r (t + 1) l = (gRule σ (r.posAt s l) (colAt r s l)
          (gviewF (fun j => (r.posAt s j, colAt r s j)) l)).1 := by
  obtain ⟨hev, a, cf, hph⟩ := el_col
    (alg := PlaneAlgo.algorithm axes_fat ((bhagatProg.run k).at inst.pattern))
    (paths := Assemble.PlaneEvents.planePaths axes_fat ((bhagatProg.run k).at inst.pattern))
    (r.state t) (r.adv t) (r.ev t) l hne
  obtain ⟨s, hs, hlook, hidle, rfl, rfl, hcol⟩ := el_inv r t l a cf hph
  obtain ⟨-, σ, hσ, hc1, -⟩ := Bridge.compute_gRule inst r d hadm t l _ _ hev hph
  exact ⟨s, hs.le, hlook, hidle, hcol.symm, σ, hσ, hc1⟩

end MobilityMatters.Survey.MutualVisibility.Fat.Bhagat2024Fat.EntryLook

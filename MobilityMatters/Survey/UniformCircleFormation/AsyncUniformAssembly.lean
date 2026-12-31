module

public import MobilityMatters.Survey.UniformCircleFormation.Models.Async
public import MobilityMatters.Assemble.Plane.ComposeFacts

@[expose] public section

/-!
# Assembly of the uniform ASYNC circle-formation program

| Source | Lean statement |
| --- | --- |
| Flocchini et al., Thm 6.1, and Mamino and Viglietta, Thm 8 | `claim_of_local_solvers` |

The team selection uses the cardinality of the support in each stored Look. The
local solver for each team must preserve distinct positions even in unfair runs.
-/

namespace MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

open MobilityMatters.Assemble.Plane
open MobilityMatters.Formalization
open MobilityMatters.Plane
open MobilityMatters.Survey.UniformCircleFormation.Models

/-- Lift a local destination rule to the generated oblivious, deterministic ASYNC program. -/
def localProgram (target : View .none → P) : PlaneUniformProgram axes_async where
  c := 1
  init := idleState axes_async.memory
  initLight := idleLight axes_async.memory
  compute := fun _ v => (idleState axes_async.memory, idleLight axes_async.memory, target v)

/-- Read the local rule on a team of size `k`. The pattern is unused. -/
abbrev localAlgo (k : ℕ) (target : View .none → P) : PlaneAlgo axes_async k :=
  ((localProgram target).run k).at 0

/-- Collision freedom is a safety property of every run. Fair runs must also finish. -/
def SolvesTeam (k : ℕ) (target : View .none → P) : Prop :=
  ∀ r : PlaneEventRun axes_async (localAlgo k target),
    Function.Injective (r.posAt 0) →
    (∀ t, Function.Injective (r.posAt t)) ∧ (r.Fair → UniformCircleFormation.Goal r.posAt)

open MobilityMatters.Common MobilityMatters.Assemble.PlaneEvents in
/-- A stored snapshot after an event is the old one or the configuration seen at that event. -/
theorem looked_of_run {n : ℕ} {sys : System (Fin n)} {S : Type*} (alg : Algorithm sys S)
    (paths : Paths sys) (adv : sys.Adv) (s : EState sys S) (e : Ev n sys.Pos) (i : Fin n)
    (a : sys.Adv) (cf : Fin n → sys.Pos × sys.Light)
    (h : (s.run alg paths adv e).phase i = .looked a cf) :
    s.phase i = .looked a cf ∨ cf = s.seen := by
  cases e with
  | idle => exact Or.inl h
  | look j =>
    rcases hph : s.phase j with _ | ⟨a', cf'⟩ | y
    · simp only [EState.run, hph] at h
      rw [Function.update_apply] at h
      split_ifs at h with hij
      · injection h with _ h2
        exact Or.inr h2.symm
      · exact Or.inl h
    · simp only [EState.run, hph] at h
      exact Or.inl h
    · simp only [EState.run, hph] at h
      exact Or.inl h
  | compute j =>
    rcases hph : s.phase j with _ | ⟨a', cf'⟩ | y
    · simp only [EState.run, hph] at h
      exact Or.inl h
    · simp only [EState.run, hph] at h
      rw [Function.update_apply] at h
      split_ifs at h with hij
      exact Or.inl h
    · simp only [EState.run, hph] at h
      exact Or.inl h
  | progress j q =>
    rcases hph : s.phase j with _ | ⟨a', cf'⟩ | y
    · simp only [EState.run, hph] at h
      exact Or.inl h
    · simp only [EState.run, hph] at h
      exact Or.inl h
    · simp only [EState.run, hph] at h
      split_ifs at h
      · exact Or.inl h
      · exact Or.inl h
  | arrive j =>
    rcases hph : s.phase j with _ | ⟨a', cf'⟩ | y
    · simp only [EState.run, hph] at h
      exact Or.inl h
    · simp only [EState.run, hph] at h
      exact Or.inl h
    · simp only [EState.run, hph] at h
      rw [Function.update_apply] at h
      split_ifs at h with hij
      exact Or.inl h

open MobilityMatters.Common MobilityMatters.Assemble.PlaneEvents in
/-- Two algorithms that compute the same output on every stored snapshot take the same step. -/
theorem run_congr {n : ℕ} {sys : System (Fin n)} {S : Type*} {alg₁ alg₂ : Algorithm sys S}
    {paths₁ paths₂ : Paths sys} {adv : sys.Adv} {s : EState sys S} {e : Ev n sys.Pos}
    (hp : paths₁ = paths₂)
    (h : ∀ j a cf, s.phase j = .looked a cf →
      alg₁.compute (s.conf j).2 (sys.look a cf j) = alg₂.compute (s.conf j).2 (sys.look a cf j)) :
    s.run alg₁ paths₁ adv e = s.run alg₂ paths₂ adv e := by
  subst hp
  cases e with
  | compute j =>
    rcases hph : s.phase j with _ | ⟨a, cf⟩ | y
    · simp only [EState.run, hph]
    · simp only [EState.run, hph]
      rw [h j a cf hph]
    · simp only [EState.run, hph]
  | idle => rfl
  | look j => rfl
  | progress j q => rfl
  | arrive j => rfl

/-- Without multiplicity detection and with unlimited visibility, a robot of an injective
configuration sees exactly `k` points. -/
theorem card_observe_visible {k : ℕ} (F : Frame) (c : Config k) (hc : Function.Injective c)
    (i : Fin k) :
    (Common.Multiplicity.observe .none (visiblePositions .unlimited F c i)).card = k := by
  have hF : Function.Injective F.toLocal :=
    Function.LeftInverse.injective (Frame.toGlobal_toLocal F)
  have he : Common.Multiplicity.observe .none (visiblePositions .unlimited F c i) =
      Finset.univ.image (fun j => F.toLocal (c j)) := by
    ext p
    rw [Common.Multiplicity.observe_none_mem]
    simp only [visiblePositions, Multiset.mem_cons, Multiset.mem_map, Finset.mem_val,
      visibleRobots, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro (rfl | ⟨j, -, rfl⟩)
      · exact ⟨i, rfl⟩
      · exact ⟨j, rfl⟩
    · rintro ⟨j, rfl⟩
      by_cases hj : j = i
      · subst hj
        exact Or.inl rfl
      · exact Or.inr ⟨j, ⟨hj, trivial⟩, rfl⟩
  rw [he, Finset.card_image_of_injective _
    (show Function.Injective (fun j => F.toLocal (c j)) from hF.comp hc)]
  simp

/-- The snapshot of an injective stored configuration has `k` points. -/
theorem card_look {k : ℕ} (T : View .none → P)
    (a : (PlaneAlgo.system axes_async (localAlgo k T)).Adv)
    (cf : Fin k → (PlaneAlgo.system axes_async (localAlgo k T)).Pos ×
      (PlaneAlgo.system axes_async (localAlgo k T)).Light) (j : Fin k)
    (hcf : Function.Injective (fun l => ((cf l).1 : P))) :
    ((PlaneAlgo.system axes_async (localAlgo k T)).look a cf j : Snapshot .none).seen.card = k := by
  show (Common.Multiplicity.observe .none (visiblePositions .unlimited
    ((show PlaneAdv k from a).frames j) (fun l => ((cf l).1 : P)) j)).card = k
  exact card_observe_visible _ _ hcf j

/-- On a snapshot with `k` points the dispatched rule computes the fixed-team output. -/
theorem compute_eq {k : ℕ} (target : ℕ → View .none → P) (st : planeState axes_async.memory)
    (snap : (PlaneAlgo.system axes_async (localAlgo k (target k))).Snap)
    (h : (snap : Snapshot .none).seen.card = k) :
    (PlaneAlgo.algorithm axes_async (localAlgo k (target k))).compute st snap =
      (PlaneAlgo.algorithm axes_async (localAlgo k (fun v => target v.seen.card v))).compute
        st snap := by
  show (idleState axes_async.memory, idleLight axes_async.memory, target k _) =
    (idleState axes_async.memory, idleLight axes_async.memory,
      target (snap : Snapshot .none).seen.card _)
  rw [h]
  rfl

/-- Dispatching by snapshot size preserves the entire event state of a collision-free solver. -/
theorem dispatched_run_state_eq {k : ℕ} (target : ℕ → View .none → P)
    (r : PlaneEventRun axes_async (localAlgo k (fun v => target v.seen.card v)))
    (h₀ : Function.Injective (r.posAt 0))
    (hsafe : ∀ r' : PlaneEventRun axes_async (localAlgo k (target k)),
      Function.Injective (r'.posAt 0) → ∀ t, Function.Injective (r'.posAt t)) :
    ∀ t, (⟨r.c₀, r.ev, r.adv⟩ : PlaneEventRun axes_async (localAlgo k (target k))).state t =
      r.state t := by
  let r' : PlaneEventRun axes_async (localAlgo k (target k)) := ⟨r.c₀, r.ev, r.adv⟩
  have hinj : ∀ t, Function.Injective (r'.posAt t) := hsafe r' h₀
  have hinv : ∀ t i a cf, (r'.state t).phase i = .looked a cf →
      Function.Injective (fun j => ((cf j).1 : P)) := by
    intro t
    induction t with
    | zero =>
      intro i a cf h
      simp [Assemble.PlaneEvents.ERun.state] at h
    | succ t ih =>
      intro i a cf h
      have h2 : ((r'.state t).run (PlaneAlgo.algorithm axes_async (localAlgo k (target k)))
          (Assemble.PlaneEvents.planePaths axes_async (localAlgo k (target k))) (r'.adv t)
          (r'.ev t)).phase i = .looked a cf := h
      rcases looked_of_run _ _ _ _ _ i a cf h2 with h' | h'
      · exact ih i a cf h'
      · subst h'
        exact hinj t
  show ∀ t, r'.state t = r.state t
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show (r'.state t).run (PlaneAlgo.algorithm axes_async (localAlgo k (target k)))
        (Assemble.PlaneEvents.planePaths axes_async (localAlgo k (target k))) (r.adv t) (r.ev t) =
      (r.state t).run (PlaneAlgo.algorithm axes_async (localAlgo k (fun v => target v.seen.card v)))
        (Assemble.PlaneEvents.planePaths axes_async (localAlgo k (fun v => target v.seen.card v)))
        (r.adv t) (r.ev t)
    have hinv' := hinv t
    rw [ih] at hinv' ⊢
    refine run_congr rfl ?_
    intro j a cf hph
    exact compute_eq target _ _ (card_look (target k) a cf j (hinv' j a cf hph))

/-- A fixed-team solver transfers to the dispatched rule along the replayed run. -/
theorem goal_of_dispatched {k : ℕ} (target : ℕ → View .none → P) (hT : SolvesTeam k (target k))
    (r : PlaneEventRun axes_async (localAlgo k (fun v => target v.seen.card v)))
    (h₀ : Function.Injective (r.posAt 0)) (hfair : r.Fair) :
    UniformCircleFormation.Goal r.posAt := by
  let r' : PlaneEventRun axes_async (localAlgo k (target k)) := ⟨r.c₀, r.ev, r.adv⟩
  have hst : ∀ t, r'.state t = r.state t :=
    dispatched_run_state_eq target r h₀ (fun r' h => (hT r' h).1)
  have hpos : r'.posAt = r.posAt := by
    funext t i
    show ((r'.state t).conf i).1.1 = ((r.state t).conf i).1.1
    rw [hst t]
  have hfair' : r'.Fair := by
    intro i T
    obtain ⟨t, ht, hev, y, hy⟩ := hfair i T
    refine ⟨t, ht, hev, y, ?_⟩
    rw [hst t]
    exact hy
  have hg := (hT r' h₀).2 hfair'
  rw [hpos] at hg
  exact hg

/-- The team rule chosen for each legal team. -/
noncomputable def dispatchTarget
    (h : ∀ k, 3 ≤ k → ∃ target : View .none → P, SolvesTeam k target) (k : ℕ) :
    View .none → P :=
  if hk : 3 ≤ k then Classical.choose (h k hk) else fun v => v.own

theorem dispatchTarget_solves
    (h : ∀ k, 3 ≤ k → ∃ target : View .none → P, SolvesTeam k target) {k : ℕ} (hk : 3 ≤ k) :
    SolvesTeam k (dispatchTarget h k) := by
  unfold dispatchTarget
  split
  · exact Classical.choose_spec (h k ‹_›)
  · contradiction

/-- Collision-free team solvers give one zero-colour program over the generated model. -/
theorem claim_of_local_solvers (h : ∀ k, 3 ≤ k → ∃ target : View .none → P, SolvesTeam k target) :
    ClaimT model_async (Bound.atLeast (fun _ => 3)) (Bound.atMost (fun _ => 0)) .finite .finite := by
  let u : Compose.UniformAlgo (parts_async.readings axes_async goal_async) goal_async :=
    ⟨localProgram (fun v => dispatchTarget h v.seen.card v),
      parts_async.uniform_admissible axes_async goal_async rfl _⟩
  let w₀ : model_async.World :=
    ⟨⟨3, ⟨Compose.spreadConfig, 0⟩⟩, ⟨show 3 ≤ 3 from le_refl 3, trivial,
      Compose.spreadConfig_injective⟩⟩
  refine ⟨u, 0, ⟨w₀, @Compose.composeT_admits axes_async goal_async parts_async rfl u w₀,
    show 3 ≤ 3 from le_refl 3⟩, fun _ _ => le_of_eq rfl, trivial, trivial, ?_⟩
  intro w _
  have hk3 : TeamOk goal_async.team w.1.1 := w.2.1
  have hk : 3 ≤ w.1.1 := hk3
  have hrun : Compose.uniformRun axes_async goal_async (parts_async.readings axes_async goal_async)
      (parts_async.admitsIdle axes_async goal_async rfl) u () w.1.1 =
      ⟨w.1.1, u.1.run w.1.1, u.2 _ hk3⟩ := by
    simp only [Compose.uniformRun, hk3, ↓reduceDIte]
    rfl
  show (Compose.modelOf axes_async goal_async (parts_async.readings axes_async goal_async)).Solves
    (Compose.uniformRun axes_async goal_async (parts_async.readings axes_async goal_async)
      (parts_async.admitsIdle axes_async goal_async rfl) u () w.1.1) w
  rw [hrun]
  show _ = _ ∧ (if (parts_async.readings axes_async goal_async).events then _ else _)
  refine ⟨rfl, ?_⟩
  have hev : (parts_async.readings axes_async goal_async).events :=
    (⟨rfl, rfl⟩ : PlaneScheduler.async = PlaneScheduler.async ∧ axes_async.atomicAsync = false)
  simp only [hev, ↓reduceIte]
  intro hw r d hadm
  obtain ⟨hc₀, -, hbud, hfair, -⟩ := hadm
  have hnc : ∀ i, i ∉ d.crashed := by
    intro i hi
    have h0 : d.crashed.ncard = 0 := Nat.le_zero.mp hbud.2
    rw [Set.ncard_eq_zero hbud.1] at h0
    rw [h0] at hi
    exact hi
  have hfair' : r.Fair := fun i T =>
    hfair i (hnc i) (PlaneEventRun.not_halts (PlaneAlgo.noHalt_of_axes _ rfl) r i) T
  have hinj : Function.Injective w.1.2.start := w.2.2.2
  have h₀ : Function.Injective (r.posAt 0) := by
    intro i j hij
    have hi : r.posAt 0 i = w.1.2.start (Fin.cast hw.symm i) := by
      show ((r.c₀ i).1.1 : P) = _
      rw [hc₀]
      rfl
    have hj : r.posAt 0 j = w.1.2.start (Fin.cast hw.symm j) := by
      show ((r.c₀ j).1.1 : P) = _
      rw [hc₀]
      rfl
    rw [hi, hj] at hij
    exact Fin.cast_injective _ (hinj hij)
  exact goal_of_dispatched (dispatchTarget h) (dispatchTarget_solves h hk) r h₀ hfair'

end MobilityMatters.Survey.UniformCircleFormation.AsyncUniformAssembly

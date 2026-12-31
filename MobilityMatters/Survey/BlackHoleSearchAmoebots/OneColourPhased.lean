module
public import MobilityMatters.Survey.BlackHoleSearchAmoebots.OneColourSchedules
@[expose] public section
/-!
# One colour and the proximity goal: at most one enabled particle, all runs of `Solves`, and rules with compass

Hub task #7465 (continues #7455). Model: `model_proximity` of `ParticleModel.lean`, unchanged, with its
declared restrictions (three particles, no Δ start), rotations fixed for the run. Source:
[DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages. The source gives the particles a common
chirality only (p. 3) and a fair asynchronous scheduler (p. 4), so the adversary chooses the three rotations and the
order of the looks and moves.

`OneEnabled rule` (`OneColourSchedules.lean`): in every region, for all rotations and in every configuration on three
different nodes with at most one expanded particle, at most one particle is about to move. `Free rule`: the rule does not
use the compass. New here is `AloneStays rule`: if no boundary is in sight and all three particles are contracted, a
particle without a fellow on a neighbouring node stays, for all rotations. It is a condition on what the particle sees
two hops away; nothing is asked of the rule at the boundary. `tflow … τ` is the motion without a black hole if a look
and its move happen at once, in the order `τ`.

| Source | Lean name | Status |
|---|---|---|
| Corollary 2, second half (p. 6): 3 particles, 1 colour, proximity goal; row `obligation_lb_DiLuna2026Proximity_proximity_1` | `cor2_three_one` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| not in the source, (1) of the task: **every run has the configurations of `tflow` for some order of the turns** | `oneColourPhased_run` | PROVED for every region and all rotations, with or without compass. Hypotheses: `OneEnabled rule`; the start on three different nodes of the region; `CommonChirality`; all three particles alive at time `t`. `Phased` and `Silbot.Fair` are not needed |
| not in the source, (1) of the task: `oneColourSchedules_never_enters` for the runs of `Solves` (p. 4) | `oneColourPhased_never_enters` | PROVED: nobody ever enters the black hole. Hypotheses: `Free rule`; `OneEnabled rule`; all nodes within 19 hops of the black hole are in the region; the start on three different nodes of the region, none within 16 hops of the black hole; `CommonChirality` |
| the same for the proximity goal (Definition 2, p. 4) | `oneColourPhased_never_solved` | PROVED: no time of such a run is solved. The same hypotheses with 21 and 18 in the place of 19 and 16 |
| not in the source, a named case of (3) of the task: **a rule with compass in which an isolated particle stays is no solver** | `oneColourPhased_alone_fails` | PROVED: some admitted instance is not solved for the proximity goal, for every output rule. Hypotheses: `OneEnabled rule`; `AloneStays rule`. The instance is not named: the proof uses that the rule solves all of them |
| not in the source: this class contains a rule that uses the compass and moves | `oneColourPhased_class_moves` | PROVED for the rule `middle`. No hypothesis |
| not in the source, (2) of the task: "at most one enabled particle" only in the configurations that are reached (149 cycles in #7455) | `oneColourReached_of_oneEnabled`, `oneColourReached_larger`, `oneColourReached_run`, `oneColourReached_sweeps`, `oneColourReached_enters`, `oneColourReached_never_solved` (`OneColourReached.lean`) | PROVED in `OneColourReached.lean` for `OneReached A rule` (at most one enabled particle in the configurations reached by `tflow` from the starts in `A`): it contains `OneEnabled` (`oneColourReached_of_oneEnabled`) and is strictly larger by `twoGaits` (`oneColourReached_larger`); every run has the configurations of `tflow` for some order (`oneColourReached_run`); `twoGaits` sweeps strips of width `W ≥ 5` and enters every node beyond the start line (`oneColourReached_sweeps`), is a counterexample to `oneColourSchedules_never_enters` for the class (`oneColourReached_enters`), and from the straight start no rule of the class is ever solved (`oneColourReached_never_solved`). Open: the search count of 149 cycles is not formalised; a rule of the class that enters every node of every area from every bent start; two enabled particles in a reached configuration |
| not in the source, (3) of the task: rules with compass in which an isolated particle moves; one named area for the whole class | - | NOT FORMALISED; open, see the search |
| not in the source, (4) of the task: large steps, the return of the handoff of #7437 | - | NOT FORMALISED; open, not attempted |

**No survey row is proved here.** Theorems about solvers have no instance if Corollary 2 holds. In this file these are the
lemmas with the hypothesis `hsol` ("the rule solves every admitted instance") and those about `Walk` and `Movers`, which
are used only inside a proof by contradiction. The five public theorems do not have this hypothesis.

## What this says about Corollary 2

* A solver with at most one enabled particle uses the compass (`oneColourFixed_solver_uses_compass`), and by
  `oneColourPhased_alone_fails` it has a configuration away from the boundary in which a particle moves that has no
  neighbouring fellow.
* For rules with at most one enabled particle, and until a particle is lost, stale decisions give the adversary nothing
  beyond the order of the atomic turns.

## The proof of (1)

`Atomic`: the state of the run is that of an atomic motion, and a decision that is still to be carried out is the one
the particle would take now. A particle that is not enabled changes nothing, and while the enabled particle has not
moved the configuration does not change (`Atomic.step`, `atomic_run`).

## The proof for the rules with compass

* `want_pair`: two survivors that see only each other stay, since their views are equal up to half a turn and both would
  be enabled. So when a particle is lost the two others must know the black hole at once: a **new** node is entered
  only within two hops of both fellows and next to one of them (`Legal`, `legal_of`; Definition 2, p. 4).
* `walk_of`: so a solver gives, for every start and all rotations, an infinite motion in the plane (`Walk`) that leaves
  every bounded part and enters new nodes only as `Legal` allows.
* Only four shapes let the group move on (`Sh`): `A` and `C`, a pair and an isolated particle two hops from it, the
  straight line `L`, the bent line `B`. In the others the group falls apart (`Walk.near`) or is a Δ, in which all or none
  are enabled (`tri_none`). `opt` lists the moves between the four shapes.
* In each shape one particle moves, the same for all rotations (`Movers.uniq`). In `L` it is the middle one. In `A` and
  `C` it is not the isolated one, by `AloneStays`. This leaves 12 cases (`mo`).
* In each case the rule is a table: shape and rotation of the mover give one of at most four moves. `chk` goes through a
  tree of cases: from a start the walk is followed until an entry is needed that is still open, or until the same
  shape comes back at the same place, which `Walk.no_return` excludes. `chk_sound`: a tree that is accepted refutes
  every solver with this table. The 12 trees are checked by `decide +kernel` (`Trees`, `ok000`, …; about 45 seconds
  together).

## What the search says (a guide, not proved in Lean)

About 30 CPU-minutes, `ownscratch/lane1/t7465`.
* The four shapes in the plane, all 27 choices of the mover in `A`, `C`, `B`: 13 of them have a table that moves the group
  on from every start for all 216 rotations. In each of these the isolated particle moves in `A` or in `C`. The 12
  choices with the isolated particle at rest are the cases above.
* So the plane alone does not exclude the whole class. Regions without a black hole, all rotations, every inner node to be
  entered as `Legal` allows: there are tables for the triangles with 6 and 10 nodes, the rhombus with 9 and the hexagon with
  19 nodes. Not decided in 45 seconds each: areas with 11, 12, 15 and 16 nodes, the hexagons with 37 and 61 nodes.

## What is left

The rules with compass in which an isolated particle moves in `A` or `C`, and point (4) of the task; point (2) is in `OneColourReached.lean`. Import
closure: 60 files (the task allows 66).
-/


namespace MobilityMatters.Survey.BlackHoleSearchAmoebots
open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter
namespace OneColourPhased
open Fresh OneColourFixedOpp OneColourProximity OneColourSide OneColourSchedules
open OneColourFixed (Hex)

variable {rule : View 1 → Option (Fin 1) × Silbot.Action}

/-! ## Every run of a rule with at most one enabled particle is a motion with atomic turns -/

section Runs
variable {K : Fin 3 → ZMod 6} {H : Node → Prop} [DecidablePred H]

/-- What `OneEnabled` asks of a configuration. -/
structure Fit (H : Node → Prop) (c : Cf) : Prop where
  inj : Function.Injective (hd c)
  mem : ∀ i, H (c i).head
  val : ∀ i, Val (c i)
  tl : ∀ i w, (c i).tail = some w → H w
  ex : ∀ i j, (c i).tail ≠ none → (c j).tail ≠ none → i = j

theorem Fit.one (ho : OneEnabled rule) {c : Cf} (h : Fit H c) {i j : Fin 3} (hi : Pend rule K H c i)
    (hj : Pend rule K H c j) : i = j := ho H K c h.inj h.mem h.val h.tl h.ex i j hi hj

/-- A turn of a particle that is not about to move changes nothing. -/
theorem idle_turn {c : Cf} {i : Fin 3} (h : ¬ Pend rule K H c i) : ract rule K H c i = c := by
  unfold Pend at h
  rw [not_or, not_not, not_not] at h
  obtain ⟨h1, h2⟩ := h
  unfold ract mv
  rw [h2, h1]
  exact Function.update_eq_self i c

/-- The three outcomes of a turn. -/
theorem turn_cases (c : Cf) (i : Fin 3) : ract rule K H c i = c ∨
    ((c i).tail = none ∧ ∃ w, rdec rule K H (emb c) i (c i) = .toward w ∧ H w ∧ (∃ d, w = (c i).head + dirVec d) ∧
      ract rule K H c i = Function.update c i ⟨(c i).head, some w⟩) ∨
    ∃ w, (c i).tail = some w ∧ (∀ j, (c j).head ≠ w) ∧ ract rule K H c i = Function.update c i ⟨w, none⟩ := by
  cases ht : (c i).tail with
  | none =>
    cases hdec : rdec rule K H (emb c) i (c i) with
    | stay => exact Or.inl (idle_turn (by unfold Pend; rw [ht, hdec]; simp))
    | toward w =>
      by_cases hg : (∃ d, w = (c i).head + dirVec d) ∧ ¬ Edg (emb c) (c i).head w
      · refine Or.inr (Or.inl ⟨rfl, w, rfl, ?_, hg.1, ?_⟩)
        · unfold rdec at hdec
          rw [ite_eq_left ht] at hdec
          cases ha : aim (c i).head (K i) (rule (rview H (emb c) i ⟨K i, false⟩)).2 with
          | stay => rw [ha] at hdec; cases hdec
          | toward x =>
            rw [ha] at hdec
            simp only [clip] at hdec
            split_ifs at hdec with hH
            cases hdec; exact hH
        · unfold ract mv
          rw [hdec, ht]; dsimp only
          rw [ite_eq_left hg]
      · left
        unfold ract mv
        rw [hdec, ht]; dsimp only
        rw [ite_eq_right hg]
        exact Function.update_eq_self i c
  | some w =>
    by_cases hocc : Occ (emb c) w
    · left
      unfold ract mv
      rw [ht]; dsimp only
      rw [ite_eq_left hocc]
      exact Function.update_eq_self i c
    · refine Or.inr (Or.inr ⟨w, rfl, fun j e => hocc ⟨j, by rw [← e]; rfl⟩, ?_⟩)
      unfold ract mv
      rw [ht]; dsimp only
      rw [ite_eq_right hocc]

/-- `Fit.turn` with the hypothesis only for the configuration `c`. -/
theorem Fit.turn_at {c : Cf} (ho : ∀ i j, Pend rule K H c i → Pend rule K H c j → i = j) (h : Fit H c) (i : Fin 3) :
    Fit H (ract rule K H c i) := by
  rcases turn_cases (rule := rule) (K := K) (H := H) c i with e | ⟨ht, w, hdec, hw, hd1, e⟩ | ⟨w, ht, hfree, e⟩
  · rw [e]; exact h
  · have others : ∀ j, (c j).tail = none := fun j => by
      by_contra hj
      have := ho i j (Or.inr (by rw [hdec]; simp)) (Or.inl hj)
      rw [← this] at hj; exact hj ht
    have hh : ∀ j, (ract rule K H c i j).head = (c j).head := fun j => by
      rw [e]
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]
      · rw [Function.update_of_ne hj]
    have hsh : ∀ j x, (ract rule K H c i j).tail = some x → j = i ∧ x = w := fun j x hx => by
      rw [e] at hx
      by_cases hj : j = i
      · subst hj; rw [Function.update_self] at hx; exact ⟨rfl, (Option.some.inj hx).symm⟩
      · rw [Function.update_of_ne hj, others j] at hx; cases hx
    refine ⟨fun a b hab => h.inj ?_, fun j => by rw [hh]; exact h.mem j, fun j x hx => ?_, fun j x hx => ?_,
      fun j l hj hl => ?_⟩
    · simpa only [hd, hh] using hab
    · obtain ⟨rfl, rfl⟩ := hsh j x hx
      rw [hh]; exact hd1
    · rw [(hsh j x hx).2]; exact hw
    · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 hj
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 hl
      rw [(hsh j x hx).1, (hsh l y hy).1]
  · have hno : ∀ j, (ract rule K H c i j).tail = none := fun j => by
      rw [e]
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]
      · rw [Function.update_of_ne hj]
        by_contra hn
        exact hj (h.ex j i hn (by rw [ht]; simp))
    refine ⟨fun j l hjl => ?_, fun j => ?_, fun j x hx => ?_, fun j x hx => ?_, fun j _ hj => absurd (hno j) hj⟩
    · rw [e] at hjl
      unfold hd at hjl
      by_cases hj : j = i <;> by_cases hl : l = i
      · rw [hj, hl]
      · subst hj; rw [Function.update_self, Function.update_of_ne hl] at hjl; exact absurd hjl.symm (hfree l)
      · subst hl; rw [Function.update_self, Function.update_of_ne hj] at hjl; exact absurd hjl (hfree j)
      · rw [Function.update_of_ne hj, Function.update_of_ne hl] at hjl; exact h.inj hjl
    · rw [e]
      by_cases hj : j = i
      · subst hj; rw [Function.update_self]; exact h.tl j w ht
      · rw [Function.update_of_ne hj]; exact h.mem j
    · rw [hno j] at hx; cases hx
    · rw [hno j] at hx; cases hx

theorem Fit.turn (ho : OneEnabled rule) {c : Cf} (h : Fit H c) (i : Fin 3) : Fit H (ract rule K H c i) :=
  h.turn_at (fun _ _ => h.one ho) i

theorem tflow_congr {τ τ' : ℕ → Fin 3} {c : Cf} : ∀ n, (∀ m < n, τ m = τ' m) →
    tflow rule K H τ c n = tflow rule K H τ' c n
  | 0, _ => rfl
  | n + 1, h => by
    rw [tflow, tflow, tflow_congr n fun m hm => h m (Nat.lt_succ_of_lt hm), h n (Nat.lt_succ_self n)]

/-- One more turn. -/
theorem tflow_more (τ : ℕ → Fin 3) (c : Cf) (n : ℕ) (i : Fin 3) :
    ∃ τ', tflow rule K H τ' c (n + 1) = ract rule K H (tflow rule K H τ c n) i := by
  refine ⟨Function.update τ n i, ?_⟩
  rw [tflow, Function.update_self, tflow_congr (τ' := τ) n fun m hm => Function.update_of_ne (Nat.ne_of_lt hm) _ _]

end Runs

section States
variable {out : View 1 → Finset (List (ZMod 6))} {K : Fin 3 → ZMod 6} {w : World}

/-- The state belongs to a configuration that the motion with atomic turns reaches after at most `t` turns, and a
decision to expand that is not yet executed is the decision that the particle would take now. -/
def Atomic (rule : View 1 → Option (Fin 1) × Silbot.Action) (K : Fin 3 → ZMod 6) (w : World) (t : ℕ)
    (s : State 1) : Prop :=
  ∃ (τ : ℕ → Fin 3) (n : ℕ) (p : Fin 3 → Option Silbot.Decision), n ≤ t ∧
    Rel s (emb (tflow rule K w.area.Has τ (con w.start) n)) p ∧
    Fit w.area.Has (tflow rule K w.area.Has τ (con w.start) n) ∧
    ∀ i y, p i = some (.toward y) → rdec rule K w.area.Has (emb (tflow rule K w.area.Has τ (con w.start) n)) i
      (tflow rule K w.area.Has τ (con w.start) n i) = .toward y

/-- One event: the state still belongs to such a configuration, or a particle has entered the black hole. At most one
particle is enabled in the configurations of the motions from the start; nothing is asked of other configurations. -/
theorem Atomic.step_at (ho : ∀ τ n, Fit w.area.Has (tflow rule K w.area.Has τ (con w.start) n) → ∀ i j,
      Pend rule K w.area.Has (tflow rule K w.area.Has τ (con w.start) n) i →
      Pend rule K w.area.Has (tflow rule K w.area.Has τ (con w.start) n) j → i = j) {t : ℕ} {s : State 1} (h : Atomic rule K w t s)
    (e : Silbot.Event (Fin 3)) : Atomic rule K w (t + 1) (s.step (alg rule out) w (ori K) e) ∨
      ((∃ i, (s.step (alg rule out) w (ori K) e).cfg.alive i = false) ∧
        ∃ τ n i, (tflow rule K w.area.Has τ (con w.start) n i).head = w.hole) := by
  obtain ⟨τ, n, p, hn, hr, hf, hp⟩ := h
  have wfe : ∀ i, wf rule w.area K (emb (tflow rule K w.area.Has τ (con w.start) n)) i =
      rdec rule K w.area.Has (emb (tflow rule K w.area.Has τ (con w.start) n)) i
        (tflow rule K w.area.Has τ (con w.start) n i) := fun i => wf_region rfl fun _ _ => Iff.rfl
  have alive : ∀ i, s.cfg.alive i = true := fun i => hr.1 i
  cases e with
  | idle => exact Or.inl ⟨τ, n, p, by omega, hr, hf, hp⟩
  | look i =>
    left
    by_cases hpi : p i = none
    · refine ⟨τ, n, _, by omega, (st_look hr i fun _ => hpi).2, hf, fun j y hj => ?_⟩
      by_cases hji : j = i
      · subst hji
        rw [Function.update_self, wfe] at hj
        exact Option.some.inj hj
      · rw [Function.update_of_ne hji] at hj; exact hp j y hj
    · rw [step_look_idle]
      · exact ⟨τ, n, p, by omega, hr, hf, hp⟩
      · rintro ⟨-, h2⟩
        have := hr.2.2 i (by simp [emb])
        rw [h2] at this; exact hpi this.symm
  | move i =>
    cases hpi : p i with
    | none =>
      left
      rw [step_move_idle]
      · exact ⟨τ, n, p, by omega, hr, hf, hp⟩
      · right
        have := hr.2.2 i (by simp [emb])
        rw [hpi] at this; simpa using this
    | some a =>
      have hs := (st_move (rule := rule) (out := out) (w := w) (K := K) hr i fun _ => hpi).2
      have h1 := ho τ n hf
      clear ho
      generalize hc : tflow rule K w.area.Has τ (con w.start) n = c at *
      obtain ⟨τ', hτ⟩ := tflow_more (rule := rule) (K := K) (H := w.area.Has) τ (con w.start) n i
      rw [hc] at hτ
      -- the shape after the move is that of the turn, or nothing changes
      have key : mv (emb c) (c i) a = c i ∨ mv (emb c) (c i) a = ract rule K w.area.Has c i i ∧
          Pend rule K w.area.Has c i := by
        have hra : ract rule K w.area.Has c i i = mv (emb c) (c i) (rdec rule K w.area.Has (emb c) i (c i)) := by
          unfold ract; rw [Function.update_self]
        cases ht : (c i).tail with
        | some x =>
          refine Or.inr ⟨?_, Or.inl (by rw [ht]; simp)⟩
          rw [hra]; unfold mv; rw [ht]
        | none =>
          cases a with
          | stay => left; unfold mv; rw [ht]
          | toward y =>
            have := hp i y hpi
            exact Or.inr ⟨by rw [hra, this], Or.inr (by rw [this]; simp)⟩
      have hpu : push w.hole (emb c) i a = Function.update (emb c) i
          (if (mv (emb c) (c i) a).head = w.hole then none else some (mv (emb c) (c i) a)) := rfl
      have p' : ∀ j y, Function.update p i none j = some (.toward y) → j ≠ i ∧ p j = some (.toward y) := by
        intro j y hj
        by_cases hji : j = i
        · subst hji; rw [Function.update_self] at hj; cases hj
        · rw [Function.update_of_ne hji] at hj; exact ⟨hji, hj⟩
      by_cases hb : (mv (emb c) (c i) a).head = w.hole
      · right
        refine ⟨⟨i, ?_⟩, ?_⟩
        · rw [hs.1 i, hpu, ite_eq_left hb, Function.update_self]; rfl
        · rcases key with k | ⟨k, -⟩
          · exact ⟨τ, n, i, by rw [hc, ← k]; exact hb⟩
          · exact ⟨τ', n + 1, i, by rw [hτ, ← k]; exact hb⟩
      · left
        rw [hpu, ite_eq_right hb] at hs
        rcases key with k | ⟨k, hP⟩
        · refine ⟨τ, n, Function.update p i none, by omega, ?_, by rw [hc]; exact hf, fun j y hj => ?_⟩
          · rw [k] at hs
            rw [hc]
            have : Function.update (emb c) i (some (c i)) = emb c := Function.update_eq_self i (emb c)
            rw [this] at hs; exact hs
          · rw [hc]; exact hp j y (p' j y hj).2
        · refine ⟨τ', n + 1, Function.update p i none, by omega, ?_, by rw [hτ]; exact hf.turn_at h1 i, fun j y hj => ?_⟩
          · rw [hτ]
            have : emb (ract rule K w.area.Has c i) =
                Function.update (emb c) i (some (mv (emb c) (c i) a)) := by
              funext j
              by_cases hji : j = i
              · subst hji; rw [Function.update_self, k]; rfl
              · rw [Function.update_of_ne hji]; unfold emb ract; rw [Function.update_of_ne hji]
            rw [this]; exact hs
          · obtain ⟨h3, h2⟩ := p' j y hj
            exact absurd (h1 _ _ (Or.inr (by rw [hp j y h2]; simp)) hP) h3

theorem Atomic.step (ho : OneEnabled rule) {t : ℕ} {s : State 1} (h : Atomic rule K w t s)
    (e : Silbot.Event (Fin 3)) : Atomic rule K w (t + 1) (s.step (alg rule out) w (ori K) e) ∨
      ((∃ i, (s.step (alg rule out) w (ori K) e).cfg.alive i = false) ∧
        ∃ τ n i, (tflow rule K w.area.Has τ (con w.start) n i).head = w.hole) :=
  h.step_at (fun _ _ hf _ _ => hf.one ho) e

theorem atomic_start (hi : Function.Injective w.start) (hm : ∀ i, w.area.Has (w.start i)) :
    Atomic rule K w 0 (initial (alg rule out) w) :=
  ⟨tn, 0, fun _ => none, le_rfl, ⟨fun _ => rfl, fun _ _ h => Option.some.inj h, fun _ _ => rfl⟩,
    ⟨hi, hm, fun _ _ h => (Option.some_ne_none _ h.symm).elim, fun _ _ h => (Option.some_ne_none _ h.symm).elim,
      fun _ _ h => absurd rfl h⟩, fun _ _ h => by cases h⟩

theorem orient_eq {r : Silbot.Run (Fin 3)} (hr : CommonChirality r.orient) :
    r.orient = ori fun i => (r.orient i).rot := by
  funext i
  have := hr i
  unfold ori
  cases h : r.orient i with
  | mk a b => 
    rw [h] at this; simp only at this; subst this
    show _ = LocalOrientation.mk (r.orient i).rot false
    rw [h]

/-- `atomic_run` with the hypothesis only for the configurations that the motions from the start reach. Along a run:
atomic, or somebody is dead and some motion with atomic turns enters the black hole. -/
theorem atomic_run_at {r : Silbot.Run (Fin 3)}
    (ho : ∀ τ n, Fit w.area.Has (tflow rule (fun i => (r.orient i).rot) w.area.Has τ (con w.start) n) → ∀ i j,
      Pend rule (fun i => (r.orient i).rot) w.area.Has
        (tflow rule (fun i => (r.orient i).rot) w.area.Has τ (con w.start) n) i →
      Pend rule (fun i => (r.orient i).rot) w.area.Has
        (tflow rule (fun i => (r.orient i).rot) w.area.Has τ (con w.start) n) j → i = j)
    (hi : Function.Injective w.start) (hm : ∀ i, w.area.Has (w.start i)) (hr : CommonChirality r.orient) (t : ℕ) :
    Atomic rule (fun i => (r.orient i).rot) w t (states (alg rule out) w r t) ∨
      ((∃ i, (states (alg rule out) w r t).cfg.alive i = false) ∧
        ∃ τ n i, (tflow rule (fun i => (r.orient i).rot) w.area.Has τ (con w.start) n i).head = w.hole) := by
  induction t with
  | zero => exact Or.inl (atomic_start hi hm)
  | succ t ih =>
    have e : states (alg rule out) w r (t + 1) = (states (alg rule out) w r t).step (alg rule out) w
        (ori fun i => (r.orient i).rot) (r.ev t) := by rw [← orient_eq hr]; rfl
    rw [e]
    rcases ih with h | ⟨⟨i, h1⟩, h2⟩
    · exact h.step_at ho _
    · refine Or.inr ⟨⟨i, ?_⟩, h2⟩
      generalize states (alg rule out) w r t = s at h1
      cases r.ev t with
      | idle => exact h1
      | look j =>
        by_cases hj : s.cfg.alive j = true ∧ s.pending j = none
        · rw [step_look _ _ _ hj.1 hj.2]; exact h1
        · rw [step_look_idle _ _ _ hj]; exact h1
      | move j =>
        by_cases hj : s.cfg.alive j = true
        · cases hq : s.pending j with
          | none => rw [step_move_idle _ _ _ (Or.inr hq)]; exact h1
          | some a =>
            rw [step_move _ _ _ hj hq]
            have : i ≠ j := by rintro rfl; rw [h1] at hj; cases hj
            simp only [Config.act, Function.update_of_ne this]; exact h1
        · rw [step_move_idle _ _ _ (Or.inl (by simpa using hj))]; exact h1

/-- Along a run: atomic, or somebody is dead and some motion with atomic turns enters the black hole. -/
theorem atomic_run (ho : OneEnabled rule) (hi : Function.Injective w.start) (hm : ∀ i, w.area.Has (w.start i))
    {r : Silbot.Run (Fin 3)} (hr : CommonChirality r.orient) (t : ℕ) :
    Atomic rule (fun i => (r.orient i).rot) w t (states (alg rule out) w r t) ∨
      ((∃ i, (states (alg rule out) w r t).cfg.alive i = false) ∧
        ∃ τ n i, (tflow rule (fun i => (r.orient i).rot) w.area.Has τ (con w.start) n i).head = w.hole) :=
  atomic_run_at (fun _ _ hf _ _ => hf.one ho) hi hm hr t

end States

/-! ## The decision in the plane, for a rule that may use the compass -/

/-- The direction in which a particle with rotation `k` expands in the plane, if its fellows are contracted, at `a` and
`b` seen from it. -/
def want (rule : View 1 → Option (Fin 1) × Silbot.Action) (k : ZMod 6) (a b : Node) : Option (ZMod 6) :=
  out0 k (rule (vue a b k)).2

theorem want_sym (k : ZMod 6) (a b : Node) : want rule k a b = want rule k b a := by
  have : vue a b k = vue b a k := by simp only [vue, cel, or_comm]
  unfold want; rw [this]

/-- If the plane and the particle are turned together, the direction turns with them. -/
theorem want_turn (r k : ZMod 6) (a b : Node) :
    want rule (r + k) (R r a) (R r b) = (want rule k a b).map (r + ·) := by
  have : vue (R r a) (R r b) (r + k) = vue a b k := by
    have e1 : ∀ d, dirVec (r + k + d) = R r (dirVec (k + d)) := fun d => by rw [R_dir, add_assoc]
    simp only [vue, e1, ← R_add, cel_R]
  unfold want
  rw [this]
  cases (rule (vue a b k)).2 <;> simp [out0, add_assoc]

theorem want_far (k : ZMod 6) (a : Node) {b b' : Node} (h : ¬ Hex 2 b) (h' : ¬ Hex 2 b') :
    want rule k a b = want rule k a b' := by
  have key : ∀ x, Hex 2 x → cel a b x = cel a b' x := fun x hx => by
    have h1 : x ≠ b := fun e => h (e ▸ hx)
    have h2 : x ≠ b' := fun e => h' (e ▸ hx)
    simp only [cel, h1, h2]
  have : vue a b k = vue a b' k := by
    unfold vue
    congr 1
    · funext d
      exact key _ (by have := hex_dir (k + d); simp only [Hex] at *; omega)
    · funext d e
      exact key _ (hex_plus (hex_dir _) (hex_dir _))
  unfold want; rw [this]

/-- The direction in which particle `i` expands in the contracted configuration `s`. -/
def dc (rule : View 1 → Option (Fin 1) × Silbot.Action) (K : Fin 3 → ZMod 6) (s : Fin 3 → Node) (i : Fin 3) :
    Option (ZMod 6) := want rule (K i) (s (i + 1) - s i) (s (i + 2) - s i)

theorem rdec_dc (K : Fin 3 → ZMod 6) (s : Fin 3 → Node) (i : Fin 3) :
    rdec rule K Un (emb (con s)) i (con s i) =
      match dc rule K s i with
      | none => .stay
      | some d => .toward (s i + dirVec d) := by
  unfold rdec
  rw [view_con s ⟨(fin_ne i).1.symm, (fin_ne i).2.1.symm, (fin_ne i).2.2⟩, aim_out]
  rfl

theorem dc_congr {K K' : Fin 3 → ZMod 6} {i : Fin 3} (h : K i = K' i) (s : Fin 3 → Node) :
    dc rule K s i = dc rule K' s i := by unfold dc; rw [h]

/-- At most one particle is enabled, also if the rotations are different in the two hypotheses. -/
theorem dc_one (ho : OneEnabled rule) {s : Fin 3 → Node} (hs : Function.Injective s) {K K' : Fin 3 → ZMod 6}
    {i j : Fin 3} (hi : dc rule K s i ≠ none) (hj : dc rule K' s j ≠ none) : i = j := by
  by_contra hij
  let Q : Fin 3 → ZMod 6 := fun m => if m = i then K m else K' m
  have pend : ∀ m, dc rule Q s m ≠ none → Pend rule Q Un (con s) m := fun m hm => by
    refine Or.inr ?_
    rw [rdec_dc]
    cases h : dc rule Q s m with
    | none => exact absurd h hm
    | some d => simp
  refine hij (ho Un Q (con s) hs (fun _ => trivial) (con_val s) (fun _ _ h => (Option.some_ne_none _ h.symm).elim)
    (fun _ _ h => absurd rfl h) i j (pend i ?_) (pend j ?_))
  · rwa [dc_congr (K' := K) (by simp [Q])]
  · rwa [dc_congr (K' := K') (by simp [Q, Ne.symm hij])]

theorem dc_perm {π : Fin 3 → Fin 3} (hπ : π ∈ perms) (K : Fin 3 → ZMod 6) (s : Fin 3 → Node) (i : Fin 3) :
    dc rule (fun j => K (π j)) (fun j => s (π j)) i = dc rule K s (π i) := by
  unfold dc
  rcases perm_next π hπ i with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [a, b]
  exact want_sym _ _ _

/-- **A particle that does not see both fellows stays**, for all rotations. -/
theorem want_pair (ho : OneEnabled rule) (k : ZMod 6) {a b : Node} (ha : a ≠ 0) (hb : ¬ Hex 2 b) :
    want rule k a b = none := by
  by_contra hG
  have main : ∀ p q : Node, p ≠ 0 → q ≠ 0 → p ≠ q → ¬ Hex 2 (q - p) → ¬ Hex 2 (-q) → want rule k p q ≠ none →
      False := by
    intro p q h1 h2 h3 h4 h5 h6
    have e : want rule (3 + k) (-p) (q - p) ≠ none := by
      rw [want_far _ _ h4 h5, ← R_three, ← R_three, want_turn]
      simpa using h6
    refine absurd (dc_one ho (s := ![0, p, q]) ?_ (K := fun _ => k) (K' := fun _ => 3 + k) (i := 0) (j := 1) ?_ ?_)
      (by decide)
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
    · show want rule k (p - 0) (q - 0) ≠ none
      rwa [sub_zero, sub_zero]
    · show want rule (3 + k) (q - p) (0 - p) ≠ none
      rwa [zero_sub, want_sym]
  by_cases h2 : Hex 2 a
  · refine main a (10, 0) ha (by decide) ?_ ?_ (by decide) ?_
    · rintro rfl; exact absurd h2 (by decide)
    · simp only [Hex, Prod.fst_sub, Prod.snd_sub] at *; omega
    · rwa [← want_far k a hb (by decide)]
  · refine main (0, 10) (10, 0) (by decide) (by decide) (by decide) (by decide) (by decide) ?_
    rwa [want_sym, want_far _ _ (b := (0, 10)) (b' := a) (by decide) h2, want_sym, ← want_far k a hb (by decide)]

/-- An enabled particle sees both fellows. -/
theorem dc_sees (ho : OneEnabled rule) {K : Fin 3 → ZMod 6} {s : Fin 3 → Node} (hs : Function.Injective s)
    {i : Fin 3} (h : dc rule K s i ≠ none) (j : Fin 3) : Hex 2 (s j - s i) := by
  obtain ⟨a, b, -⟩ := Gat_ne hs i
  by_cases hj : i = j
  · rw [hj, sub_self]; decide
  · rcases fin_two i j hj with rfl | rfl
    · by_contra hn; exact h (by unfold dc; rw [want_sym]; exact want_pair ho _ b hn)
    · by_contra hn; exact h (want_pair ho _ a hn)

/-! ## The motion in the plane without the looks: walks -/

section Plane
variable {K : Fin 3 → ZMod 6}

theorem act_un (c : Cf) (i : Fin 3) : act rule K c i = ract rule K Un c i := by
  unfold act ract
  rw [OneColourSide.rdec_deep (H := Un) rfl fun _ => ⟨trivial, fun _ => trivial⟩]

/-- Particle `i` is expanded in direction `d`; the others are contracted. -/
def Xp (c : Fin 3 → Node) (i : Fin 3) (d : ZMod 6) : Cf := Function.update (con c) i ⟨c i, some (c i + dirVec d)⟩

theorem xp_head (c : Fin 3 → Node) (i : Fin 3) (d : ZMod 6) (j : Fin 3) : (Xp c i d j).head = c j := by
  unfold Xp
  by_cases h : j = i
  · subst h; rw [Function.update_self]
  · rw [Function.update_of_ne h]; rfl

theorem xp_tail (c : Fin 3 → Node) (i : Fin 3) (d : ZMod 6) : (Xp c i d i).tail = some (c i + dirVec d) := by
  unfold Xp; rw [Function.update_self]

theorem xp_other (c : Fin 3 → Node) {i j : Fin 3} (d : ZMod 6) (h : j ≠ i) : Xp c i d j = ⟨c j, none⟩ := by
  unfold Xp; rw [Function.update_of_ne h]; rfl

theorem act_none {c : Fin 3 → Node} {i : Fin 3} (h : dc rule K c i = none) : act rule K (con c) i = con c := by
  rw [act_un]
  refine idle_turn ?_
  rintro (h' | h')
  · exact h' rfl
  · rw [rdec_dc, h] at h'; exact h' rfl

theorem act_some {c : Fin 3 → Node} {i : Fin 3} {d : ZMod 6} (h : dc rule K c i = some d) :
    act rule K (con c) i = Xp c i d := by
  rw [act_un]
  unfold ract mv
  rw [rdec_dc, h]
  have : ¬ Edg (emb (con c)) (con c i).head (c i + dirVec d) := by
    rintro ⟨j, h | h⟩ <;> exact Option.some_ne_none _ (congrArg (fun S => S.tail) (Option.some.inj h)).symm
  have h2 : (∃ e, c i + dirVec d = (con c i).head + dirVec e) ∧ ¬ Edg (emb (con c)) (con c i).head (c i + dirVec d) :=
    ⟨⟨d, rfl⟩, this⟩
  show Function.update (con c) i (if _ then _ else _) = _
  rw [ite_eq_left h2]; rfl

theorem xp_fit {c : Fin 3 → Node} (hc : Function.Injective c) (i : Fin 3) (d : ZMod 6) : Fit Un (Xp c i d) := by
  have ht : ∀ j, (Xp c i d j).tail ≠ none → j = i := fun j hj => by
    by_contra h; rw [xp_other c d h] at hj; exact hj rfl
  refine ⟨fun a b hab => hc ?_, fun _ => trivial, fun j w hw => ?_, fun _ _ _ => trivial, fun j l hj hl => by
    rw [ht j hj, ht l hl]⟩
  · simpa only [hd, xp_head] using hab
  · obtain rfl := ht j (by rw [hw]; simp)
    rw [xp_tail] at hw
    rw [xp_head]; exact ⟨d, (Option.some.inj hw).symm⟩

theorem act_other (ho : OneEnabled rule) {c : Fin 3 → Node} (hc : Function.Injective c) {i j : Fin 3} (d : ZMod 6)
    (h : j ≠ i) : act rule K (Xp c i d) j = Xp c i d := by
  rw [act_un]
  exact idle_turn fun hj => h ((xp_fit hc i d).one ho hj (Or.inl (by rw [xp_tail]; simp)))

theorem act_occ {c : Fin 3 → Node} {i j : Fin 3} {d : ZMod 6} (h : c j = c i + dirVec d) :
    act rule K (Xp c i d) i = Xp c i d := by
  have ho : Occ (emb (Xp c i d)) (c i + dirVec d) := ⟨j, by
    show some (Xp c i d j).head = _
    rw [xp_head, h]⟩
  unfold act mv
  rw [xp_tail]; dsimp only
  rw [ite_eq_left ho]
  exact Function.update_eq_self i _

theorem act_go {c : Fin 3 → Node} {i : Fin 3} {d : ZMod 6} (h : ∀ j, c j ≠ c i + dirVec d) :
    act rule K (Xp c i d) i = con (Function.update c i (c i + dirVec d)) := by
  have ho : ¬ Occ (emb (Xp c i d)) (c i + dirVec d) := by
    rintro ⟨j, hj⟩
    have : (Xp c i d j).head = c i + dirVec d := Option.some.inj hj
    rw [xp_head] at this; exact h j this
  unfold act mv
  rw [xp_tail]; dsimp only
  rw [ite_eq_right ho]
  funext j
  by_cases hj : j = i
  · subst hj; simp [con]
  · rw [Function.update_of_ne hj, xp_other c d hj]; simp [con, Function.update_of_ne hj]

theorem stay_flow {C0 C : Cf} {t : ℕ} (ht : flow rule K C0 t = C) {i : Fin 3} (h : ∀ j, j ≠ i → act rule K C j = C)
    {u : ℕ} (hu : t ≤ u) (hn : ∀ v, t ≤ v → v < u → tn v ≠ i) : flow rule K C0 u = C := by
  induction u, hu using Nat.le_induction with
  | base => exact ht
  | succ u hu ih =>
    rw [flow, ih fun v h1 h2 => hn v h1 (Nat.lt_succ_of_lt h2)]
    exact h _ (hn u hu (Nat.lt_succ_self u))

/-- The next turn of particle `i`. -/
theorem next_turn (t : ℕ) (i : Fin 3) : ∃ u, t ≤ u ∧ tn u = i ∧ ∀ v, t ≤ v → v < u → tn v ≠ i := by
  have hi := i.isLt
  refine ⟨t + (i + 3 - t % 3) % 3, by omega, Fin.ext (by simp only [tn]; omega), fun v h1 h2 h => ?_⟩
  have := congrArg Fin.val h
  simp only [tn] at this
  omega

variable {out : View 1 → Finset (List (ZMod 6))}

/-- The group of a solver never rests in the plane. -/
theorem no_rest {s : Fin 3 → Node} (hst : Start s)
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) {t : ℕ} {C : Cf}
    (ht : flow rule K (con s) t = C) (h : ∀ j, act rule K C j = C) : False := by
  obtain ⟨n, -, hn⟩ := start_box s
  have hall : ∀ m, flow rule K (con s) (t + m) = C := by
    intro m
    induction m with
    | zero => exact ht
    | succ m ih => rw [← add_assoc, flow, ih]; exact h _
  obtain ⟨w, hw, hf⟩ := bounded_fails (rule := rule) (out := out) (K := K) hst (N := n + t) fun u i => by
    by_cases hu : u ≤ t
    · exact (flow_box hn u i).mono (by omega)
    · have e : flow rule K (con s) u = flow rule K (con s) t := by
        rw [show u = t + (u - t) by omega, hall, ht]
      rw [e]; exact flow_box hn t i
  exact hf (hsol w hw)

/-- The survivors of a solver know the black hole: within two hops of each and next to one of them. -/
def Legal (c : Fin 3 → Node) (i : Fin 3) (x : Node) : Prop :=
  (∀ j, j ≠ i → Hex 2 (x - c j)) ∧ ∃ j, j ≠ i ∧ ∃ e, x = c j + dirVec e

/-- **The proximity goal with its second clause**: in the round robin a solver comes to rest, every survivor is within
two hops of the black hole, and the black hole is next to a survivor. -/
theorem solved_next {w : World} (hs : Solves .proximity (alg rule out) w) :
    ∃ t, (∀ u ≥ t, sq rule w.area K w.hole rr (strt w) u = sq rule w.area K w.hole rr (strt w) t) ∧
      ∀ i S, sq rule w.area K w.hole rr (strt w) t i = some S → InN2 S.head w.hole ∧
        ∃ j T, sq rule w.area K w.hole rr (strt w) t j = some T ∧ ∃ e, w.hole = T.head + dirVec e := by
  let r : Silbot.Run (Fin 3) := ⟨roundRobin.ev, ori K⟩
  have e0 : ∀ n, r.ev (2 * n) = .look (tn n) := fun n => by
    have : MobilityMatters.Survey.BlackHoleSearchAmoebots.turn (2 * n) = tn n :=
      Fin.ext (by simp only [MobilityMatters.Survey.BlackHoleSearchAmoebots.turn, tn]; omega)
    show (if 2 * n % 2 = 0 then _ else _) = _
    rw [ite_eq_left (by omega), this]
  have e1 : ∀ n, r.ev (2 * n + 1) = .move (tn n) := fun n => by
    have : MobilityMatters.Survey.BlackHoleSearchAmoebots.turn (2 * n + 1) = tn n :=
      Fin.ext (by simp only [MobilityMatters.Survey.BlackHoleSearchAmoebots.turn, tn]; omega)
    show (if (2 * n + 1) % 2 = 0 then _ else _) = _
    rw [ite_eq_right (by omega), this]
  have hst : ∀ t, states (alg rule out) w r (t + 1) =
      (states (alg rule out) w r t).step (alg rule out) w (ori K) (r.ev t) := fun _ => rfl
  have two : ∀ n, Rel (states (alg rule out) w r (2 * n)) (sq rule w.area K w.hole rr (strt w) n) (fun _ => none) →
      (Ph (states (alg rule out) w r (2 * n)) (r.ev (2 * n)) ∧
        Ph (states (alg rule out) w r (2 * n + 1)) (r.ev (2 * n + 1))) ∧
      Rel (states (alg rule out) w r (2 * (n + 1))) (sq rule w.area K w.hole rr (strt w) (n + 1)) fun _ => none := by
    intro n h
    have a := st_look (rule := rule) (out := out) (w := w) (K := K) h (tn n) fun _ => rfl
    have b := st_move (rule := rule) (out := out) (w := w) (K := K) a.2 (tn n)
      (a := wf rule w.area K (sq rule w.area K w.hole rr (strt w) n) (tn n)) fun _ => Function.update_self _ _ _
    rw [Function.update_idem, Function.update_eq_self_iff.2 rfl] at b
    refine ⟨⟨by rw [e0]; exact a.1, by rw [e1, hst, e0]; exact b.1⟩, ?_⟩
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, hst, hst, e0, e1]
    exact b.2
  have main : ∀ n, Rel (states (alg rule out) w r (2 * n)) (sq rule w.area K w.hole rr (strt w) n)
      fun _ => none := by
    intro n
    induction n with
    | zero => exact ⟨fun i => rfl, fun i S hS => Option.some.inj hS, fun _ _ => rfl⟩
    | succ n ih => exact (two n ih).2
  have hph : ∀ t, Ph (states (alg rule out) w r t) (r.ev t) := by
    intro t
    rcases Nat.even_or_odd' t with ⟨n, h | h⟩ <;> rw [h]
    · exact (two n (main n)).1.1
    · exact (two n (main n)).1.2
  obtain ⟨t, -, hc, hg⟩ := hs r ⟨fun _ => rfl, hph, roundRobin_fair⟩
  obtain ⟨ha, hsh, -⟩ := main t
  have hcc := hc (2 * t) (by omega)
  rw [hcc] at ha hsh
  refine ⟨t, fun u hu => ?_, fun i S hS => ?_⟩
  · exact rel_unique (main u) (main t) ((hc (2 * u) (by omega)).trans (hc (2 * t) (by omega)).symm)
  · have h1 := hg i (by rw [ha, hS]; rfl)
    have h2 := h1.2 _ h1.1
    refine ⟨by have := h2.1; rwa [hsh i S hS] at this, ?_⟩
    obtain ⟨j, hj, e, he⟩ := h2.2
    rw [ha] at hj
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hj
    exact ⟨j, T, hT, e, by rw [← hsh j T hT]; exact he⟩

/-- With one fellow alive, a particle reads the same as with the third one out of sight. -/
theorem view_two {f : Conf} {y z i : Fin 3} (h : y ≠ z ∧ y ≠ i ∧ z ≠ i) {p q : Node} (hy : f y = some ⟨p, none⟩)
    (hz : f z = some ⟨q, none⟩) (hi : f i = none) (hpq : p ≠ q) (k : ZMod 6) {b : Node} (hb : ¬ Hex 2 b) :
    pview f y ⟨k, false⟩ = vue (q - p) b k := by
  have cover : ∀ j : Fin 3, j = y ∨ j = z ∨ j = i :=
    (by decide : ∀ y z i : Fin 3, (y ≠ z ∧ y ≠ i ∧ z ≠ i) → ∀ j, j = y ∨ j = z ∨ j = i) y z i h
  have hinj : Inj f := by
    intro a c S T ha hc hST
    rcases cover a with rfl | rfl | rfl <;> rcases cover c with rfl | rfl | rfl <;>
      simp_all [eq_comm]
  have s1 : (full f).shape y = ⟨p, none⟩ := by simp [full, hy]
  have s2 : (full f).shape z = ⟨q, none⟩ := by simp [full, hz]
  have hcell : ∀ o x, Hex 2 x → pcell f p o (p + x) = cel (q - p) b x := by
    intro o x hx
    have hxb : x ≠ b := fun e => hb (e ▸ hx)
    unfold pcell cel
    by_cases h0 : x = 0
    · subst h0; simp
    · have h1 : p + x ≠ p := fun e => h0 (add_eq_left.1 e)
      rw [ite_eq_right h1, ite_eq_right h0]
      by_cases h2 : x = q - p
      · have e : p + x = q := by rw [h2]; abel
        have hat : (full f).at q = some z := at_some hinj hz
        rw [e, hat]
        simp only [s2, h2, true_or, ite_true]
      · have hat : (full f).at (p + x) = none := by
          refine at_none fun j S hj => ?_
          rcases cover j with rfl | rfl | rfl
          · rw [hy] at hj; cases hj; exact h1.symm
          · rw [hz] at hj; cases hj
            intro e; exact h2 (by rw [show q = p + x from e]; abel)
          · rw [hi] at hj; cases hj
        rw [hat]
        simp only [h2, hxb, or_self, ite_false]
  have g : ∀ d : ZMod 6, (⟨k, false⟩ : LocalOrientation).toGlobal d = k + d := fun _ => rfl
  unfold pview vue
  simp only [s1, g, View.mk.injEq]
  refine ⟨funext fun d => hcell _ _ ?_, funext fun d => funext fun e => ?_, rfl⟩
  · have := hex_dir (k + d); simp only [Hex] at *; omega
  · rw [add_assoc]; exact hcell _ _ (hex_plus (hex_dir _) (hex_dir _))

/-- **A new node is entered next to a fellow and in sight of both.** The node could be the black hole; then the two
survivors never move again. -/
theorem legal_of (ho : OneEnabled rule) {s : Fin 3 → Node} (hst : Start s)
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) {v : ℕ} {c : Fin 3 → Node} {i : Fin 3}
    {d : ZMod 6} (hc : Function.Injective c) (hv : flow rule K (con s) v = Xp c i d) (hi : tn v = i)
    (hx : (flow rule K (con s) (v + 1) i).head = c i + dirVec d)
    (hnew : ∀ u ≤ v, ∀ j, (flow rule K (con s) u j).head ≠ c i + dirVec d) : Legal c i (c i + dirVec d) := by
  obtain ⟨n, hn, hsn⟩ := start_box s
  generalize hb : c i + dirVec d = b at *
  have hbB : Box (n + (v + 1 : ℕ)) b := hx ▸ flow_box hsn (v + 1) i
  let N : ℤ := n + v
  have hN : ∀ u ≤ v, ∀ i, Box N (flow rule K (con s) u i).head := fun u hu i =>
    (flow_box hsn u i).mono (by simp only [N]; omega)
  have hsol' := hsol ⟨sy (N + 1 + 2) 0, b, s⟩ (admitted hst (by simp only [N]; omega)
    (fun i => (hsn i).mono (by simp only [N]; omega))
    (hbB.mono (by simp only [N]; push_cast; omega)) (fun i => hnew 0 (by omega) i))
  obtain ⟨u, hrest, hg⟩ := solved_next (K := K) hsol'
  change ∀ v ≥ u, sq rule (sy (N + 1 + 2) 0) K b rr (emb (con s)) v =
    sq rule (sy (N + 1 + 2) 0) K b rr (emb (con s)) u at hrest
  change ∀ i S, sq rule (sy (N + 1 + 2) 0) K b rr (emb (con s)) u i = some S → InN2 S.head b ∧
    ∃ j T, sq rule (sy (N + 1 + 2) 0) K b rr (emb (con s)) u j = some T ∧ ∃ e, b = T.head + dirVec e at hg
  have hr : ∀ m ≤ v, sq rule (sy (N + 1 + 2) 0) K b rr (emb (con s)) m = emb (flow rule K (con s) m) :=
    run_plane (fun m hm i => (hN m hm.le i).mono (by omega)) fun m hm i => hnew (m + 1) hm i
  -- the two survivors
  let f : Conf := Function.update (emb (con c)) i none
  have fi : f i = none := Function.update_self _ _ _
  have fj : ∀ j, j ≠ i → f j = some ⟨c j, none⟩ := fun j hj => Function.update_of_ne hj _ _
  have hcN : ∀ j, Box N (c j) := fun j => by have := hN v le_rfl j; rwa [hv, xp_head] at this
  have hcb : ∀ j, c j ≠ b := fun j => by have := hnew v le_rfl j; rwa [hv, xp_head] at this
  have frozen : ∀ y, ap rule (sy (N + 1 + 2) 0) K b f (.one y) = f := by
    intro y
    by_cases hy : y = i
    · subst hy; exact ap_dead fi
    obtain ⟨z, hz1, hz2⟩ : ∃ z : Fin 3, y ≠ z ∧ z ≠ i :=
      (by decide : ∀ y i : Fin 3, y ≠ i → ∃ z, y ≠ z ∧ z ≠ i) y i hy
    have hw := wf_plane (rule := rule) (K := K) (N := N + 1) (fj y hy) ((hcN y).mono (by omega))
    have hyz : c y ≠ c z := fun e => hz1 (hc e)
    have hp : pdec rule K f y ⟨c y, none⟩ = .stay := by
      unfold pdec
      rw [view_two ⟨hz1, hy, hz2⟩ (fj y hy) (fj z hz2) fi hyz (K y) (b := (10, 0)) (by decide)]
      have := want_pair ho (K y) (sub_ne_zero.2 hyz.symm) (b := (10, 0)) (by decide)
      unfold want at this
      cases ha : (rule (vue (c z - c y) (10, 0) (K y))).2 with
      | stay => rfl
      | expand e => rw [ha] at this; cases this
    simp only [ap]
    rw [hw, hp]
    have e : push b f y .stay = Function.update f y (some ⟨c y, none⟩) := by
      unfold push
      rw [fj y hy]
      exact congrArg (Function.update f y) (ite_eq_right (hcb y))
    rw [e, ← fj y hy]
    exact Function.update_eq_self y f
  have hdead : ∀ m, sq rule (sy (N + 1 + 2) 0) K b rr (emb (con s)) (v + 1 + m) = f := by
    intro m
    induction m with
    | zero =>
      have hw := wf_plane (rule := rule) (K := K) (N := N + 1) (f := emb (flow rule K (con s) v))
        (i := i) rfl ((hN v le_rfl i).mono (by omega))
      rw [add_zero, OneColourFixedOpp.sq, hr v le_rfl, rr, hi, ap, hw]
      simp only [push, emb]
      have h1 : (mv (emb (flow rule K (con s) v)) (flow rule K (con s) v i)
          (pdec rule K (emb (flow rule K (con s) v)) i (flow rule K (con s) v i))).head = b := by
        have := flow_self (rule := rule) (K := K) (con s) v
        rw [hi] at this
        rw [← hx, this]
      rw [ite_eq_left h1, hv]
      funext j
      by_cases hj : j = i
      · subst hj; rw [Function.update_self, fi]
      · rw [Function.update_of_ne hj, fj j hj]; exact congrArg some (xp_other c d hj)
    | succ m ih => rw [← add_assoc, OneColourFixedOpp.sq, ih]; exact frozen _
  have hend := hrest (v + 1 + u) (by omega)
  rw [hdead u] at hend
  refine ⟨fun j hj => ?_, ?_⟩
  · obtain ⟨-, e, h | ⟨e', h⟩⟩ := (hg j ⟨c j, none⟩ (by rw [← hend]; exact fj j hj)).1
    · have := hex_dir e
      rw [show b = c j + dirVec e from h, add_sub_cancel_left]; simp only [Hex] at *; omega
    · rw [show b = c j + dirVec e + dirVec e' from h, add_assoc, add_sub_cancel_left]
      exact hex_plus (hex_dir _) (hex_dir _)
  · obtain ⟨j0, hj0⟩ : ∃ j : Fin 3, j ≠ i := (by decide : ∀ i : Fin 3, ∃ j, j ≠ i) i
    obtain ⟨j, T, hT, e, he⟩ := (hg j0 ⟨c j0, none⟩ (by rw [← hend]; exact fj j0 hj0)).2
    rw [← hend] at hT
    have hj : j ≠ i := by rintro rfl; rw [fi] at hT; cases hT
    rw [fj j hj] at hT; cases hT
    exact ⟨j, hj, e, he⟩

/-- **A walk**: the configurations of the group in the plane, one after the other, without the looks. The group never
rests, does not stay in a bounded part, and enters new nodes only as `Legal` allows. -/
structure Walk (rule : View 1 → Option (Fin 1) × Silbot.Action) (K : Fin 3 → ZMod 6) (w : ℕ → Fin 3 → Node) :
    Prop where
  inj : ∀ n, Function.Injective (w n)
  step : ∀ n, ∃ i d, dc rule K (w n) i = some d ∧ (∀ j, w n j ≠ w n i + dirVec d) ∧
    w (n + 1) = Function.update (w n) i (w n i + dirVec d) ∧
    ((∃ m ≤ n, ∃ j, w m j = w n i + dirVec d) ∨ Legal (w n) i (w n i + dirVec d))
  unb : ∀ N : ℤ, ∃ n i, ¬ Box N (w n i)

/-- From a contracted configuration of a solver to the next one. -/
theorem next_conf (ho : OneEnabled rule) {s : Fin 3 → Node} (hst : Start s)
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) {t : ℕ} {c : Fin 3 → Node}
    (ht : flow rule K (con s) t = con c) (hc : Function.Injective c) :
    ∃ v i d, t ≤ v ∧ dc rule K c i = some d ∧ (∀ j, c j ≠ c i + dirVec d) ∧
      flow rule K (con s) (v + 1) = con (Function.update c i (c i + dirVec d)) ∧
      (∀ u, t ≤ u → u ≤ v → ∀ j, (flow rule K (con s) u j).head = c j) ∧
      ((∀ u ≤ v, ∀ j, (flow rule K (con s) u j).head ≠ c i + dirVec d) → Legal c i (c i + dirVec d)) := by
  by_cases hq : ∀ i, dc rule K c i = none
  · exact (no_rest hst hsol ht fun j => act_none (hq j)).elim
  obtain ⟨i, hi⟩ := not_forall.1 hq
  obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 hi
  have others : ∀ j, j ≠ i → act rule K (con c) j = con c := fun j hj => act_none (by
    by_contra h; exact hj (dc_one ho hc h hi))
  obtain ⟨u, u1, u2, u3⟩ := next_turn t i
  have hu := stay_flow ht others u1 u3
  have hu' : flow rule K (con s) (u + 1) = Xp c i d := by rw [flow, hu, u2]; exact act_some hd
  by_cases hf : ∃ j, c j = c i + dirVec d
  · obtain ⟨j, hj⟩ := hf
    refine (no_rest hst hsol hu' fun l => ?_).elim
    by_cases hl : l = i
    · subst hl; exact act_occ hj
    · exact act_other ho hc d hl
  have hf : ∀ j, c j ≠ c i + dirVec d := fun j h => hf ⟨j, h⟩
  obtain ⟨v, v1, v2, v3⟩ := next_turn (u + 1) i
  have mid : ∀ m, u + 1 ≤ m → m ≤ v → flow rule K (con s) m = Xp c i d := fun m h1 h2 =>
    stay_flow hu' (fun j hj => act_other ho hc d hj) h1 fun x h3 h4 => v3 x h3 (by omega)
  have hv := mid v v1 le_rfl
  have hv' : flow rule K (con s) (v + 1) = con (Function.update c i (c i + dirVec d)) := by
    rw [flow, hv, v2]; exact act_go hf
  refine ⟨v, i, d, by omega, hd, hf, hv', fun m h1 h2 j => ?_, fun h => ?_⟩
  · by_cases hm : m ≤ u
    · rw [stay_flow ht others h1 fun x h3 h4 => u3 x h3 (by omega)]; rfl
    · rw [mid m (by omega) h2, xp_head]
  · exact legal_of ho hst hsol hc hv v2 (by rw [hv']; simp [con]) h

theorem upd_inj {c : Fin 3 → Node} (hc : Function.Injective c) (i : Fin 3) {x : Node} (h : ∀ j, c j ≠ x) :
    Function.Injective (Function.update c i x) := fun j l hjl => by
  by_cases hj : j = i <;> by_cases hl : l = i
  · rw [hj, hl]
  · subst hj; rw [Function.update_self, Function.update_of_ne hl] at hjl; exact absurd hjl.symm (h l)
  · subst hl; rw [Function.update_self, Function.update_of_ne hj] at hjl; exact absurd hjl (h j)
  · rw [Function.update_of_ne hj, Function.update_of_ne hl] at hjl; exact hc hjl

/-- **A solver with at most one enabled particle walks**, from every start and for all rotations. -/
theorem walk_of (ho : OneEnabled rule) (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w)
    {s : Fin 3 → Node} (hst : Start s) (K : Fin 3 → ZMod 6) : ∃ w, w 0 = s ∧ Walk rule K w := by
  let Q := {p : ℕ × (Fin 3 → Node) // flow rule K (con s) p.1 = con p.2 ∧ Function.Injective p.2}
  have nxt : ∀ p : Q, ∃ q : Q, ∃ i d, p.1.1 < q.1.1 ∧ dc rule K p.1.2 i = some d ∧
      (∀ j, p.1.2 j ≠ p.1.2 i + dirVec d) ∧ q.1.2 = Function.update p.1.2 i (p.1.2 i + dirVec d) ∧
      (∀ u, p.1.1 ≤ u → u < q.1.1 → ∀ j, (flow rule K (con s) u j).head = p.1.2 j) ∧
      ((∀ u < q.1.1, ∀ j, (flow rule K (con s) u j).head ≠ p.1.2 i + dirVec d) →
        Legal p.1.2 i (p.1.2 i + dirVec d)) := by
    rintro ⟨⟨t, c⟩, h1, h2⟩
    obtain ⟨v, i, d, a1, a2, a3, a4, a5, a6⟩ := next_conf ho hst hsol h1 h2
    exact ⟨⟨⟨v + 1, _⟩, a4, upd_inj h2 i a3⟩, i, d, Nat.lt_succ_of_le a1, a2, a3, rfl,
      fun u b1 b2 => a5 u b1 (Nat.le_of_lt_succ b2), fun h => a6 fun u hu => h u (Nat.lt_succ_of_le hu)⟩
  choose N hN using nxt
  let q0 : Q := ⟨(0, s), rfl, hst.distinct⟩
  let q : ℕ → Q := fun n => N^[n] q0
  have hq : ∀ n, q (n + 1) = N (q n) := fun n => Function.iterate_succ_apply' N n q0
  -- the nodes on which somebody has been
  have seen : ∀ n u, u < (q (n + 1)).1.1 → ∃ m ≤ n, ∀ j, (flow rule K (con s) u j).head = (q m).1.2 j := by
    intro n
    induction n with
    | zero =>
      intro u hu
      obtain ⟨i, d, -, -, -, -, h, -⟩ := hN (q 0)
      rw [hq] at hu
      exact ⟨0, le_rfl, h u (Nat.zero_le u) hu⟩
    | succ n ih =>
      intro u hu
      by_cases h' : u < (q (n + 1)).1.1
      · obtain ⟨m, hm, h⟩ := ih u h'
        exact ⟨m, by omega, h⟩
      · obtain ⟨i, d, -, -, -, -, h, -⟩ := hN (q (n + 1))
        rw [hq (n + 1)] at hu
        exact ⟨n + 1, le_rfl, h u (Nat.le_of_not_lt h') hu⟩
  have grow : ∀ n, n ≤ (q n).1.1 := by
    intro n
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      obtain ⟨i, d, h, -⟩ := hN (q n)
      rw [← hq] at h; omega
  refine ⟨fun n => (q n).1.2, rfl, fun n => (q n).2.2, fun n => ?_, fun B => ?_⟩
  · obtain ⟨i, d, h1, h2, h3, h4, h5, h6⟩ := hN (q n)
    rw [← hq] at h1 h4 h5 h6
    refine ⟨i, d, h2, h3, h4, ?_⟩
    by_cases hv : ∃ m ≤ n, ∃ j, (q m).1.2 j = (q n).1.2 i + dirVec d
    · exact Or.inl hv
    · refine Or.inr (h6 fun u hu j hj => hv ?_)
      obtain ⟨m, hm, h⟩ := seen n u hu
      exact ⟨m, hm, j, by rw [← h j]; exact hj⟩
  · by_contra hB
    have hB : ∀ n i, Box B ((q n).1.2 i) := fun n i => by
      by_contra h; exact hB ⟨n, i, h⟩
    obtain ⟨w, hw, hf⟩ := bounded_fails (rule := rule) (out := out) (K := K) hst (N := B) fun u i => by
      obtain ⟨m, -, h⟩ := seen u u (by have := grow (u + 1); omega)
      rw [h i]; exact hB m i
    exact hf (hsol w hw)

end Plane

/-! ## The four shapes in which the group can move on -/

/-- The names of the shapes: `A` and `C` are a pair and an isolated particle, `L` is the straight line, `B` is bent. -/
inductive Sh | A | C | L | B
  deriving DecidableEq

/-- The nodes of a shape. In `A` and `C` particle `2` has no neighbouring fellow; in `L` and `B` particle `1` is between
the two others. -/
def sh : Sh → Fin 3 → Node
  | .A => ![(-2, 0), (-2, 1), (0, 0)]
  | .C => ![(-2, 0), (-1, -1), (0, 0)]
  | .L => ![(-2, 0), (-1, 0), (0, 0)]
  | .B => ![(-2, 1), (-1, 0), (0, 0)]

/-- A move from one shape to another: the direction `e`; the new shape `s`; the new place of the shape, turned by `dr` and
moved by `d`; particle `l` of the new shape is particle `i0`, `i1` or `i2` of the old one. -/
structure Mo where
  e : ℕ
  s : Sh
  dr : ℕ
  i0 : Fin 3
  i1 : Fin 3
  i2 : Fin 3
  dx : ℤ
  dy : ℤ

/-- The moves of particle `j` in a shape that are left. -/
def opt : Sh → Fin 3 → ℕ → Option Mo
  | .A, 0, 0 => some ⟨0, .B, 0, 1, 0, 2, 0, 0⟩
  | .A, 1, 0 => some ⟨0, .C, 3, 2, 1, 0, -2, 0⟩
  | .A, 1, 1 => some ⟨5, .L, 0, 0, 1, 2, 0, 0⟩
  | .C, 0, 0 => some ⟨0, .B, 4, 2, 0, 1, -1, -1⟩
  | .C, 1, 0 => some ⟨0, .A, 3, 2, 1, 0, -2, 0⟩
  | .C, 1, 1 => some ⟨1, .L, 0, 0, 1, 2, 0, 0⟩
  | .L, 1, 0 => some ⟨1, .C, 3, 2, 1, 0, -2, 0⟩
  | .L, 1, 1 => some ⟨2, .A, 0, 0, 1, 2, 0, 0⟩
  | .L, 1, 2 => some ⟨4, .C, 0, 0, 1, 2, 0, 0⟩
  | .L, 1, 3 => some ⟨5, .A, 3, 2, 1, 0, -2, 0⟩
  | .B, 0, 0 => some ⟨4, .L, 0, 0, 1, 2, 0, 0⟩
  | .B, 1, 0 => some ⟨1, .B, 3, 2, 1, 0, -2, 1⟩
  | .B, 1, 1 => some ⟨3, .A, 0, 1, 0, 2, 0, 0⟩
  | .B, 1, 2 => some ⟨5, .C, 2, 1, 2, 0, -2, 1⟩
  | .B, 2, 0 => some ⟨4, .L, 2, 2, 1, 0, -2, 1⟩
  | _, _, _ => none

/-- Particle `j` has only one move in this shape. -/
def single : Sh → Fin 3 → Bool
  | .A, 0 => true
  | .C, 0 => true
  | .B, 0 => true
  | .B, 2 => true
  | _, _ => false

/-! ### A check by computation

The state is written with natural numbers: the shape, its rotation `r`, for each particle of the shape the number
`r - rotation of the particle`, and the place. All numbers are reduced at once (`fz`). -/

/-- Continue with the remainder modulo 6. -/
def fz {α : Type} (n : ℕ) (k : ℕ → α) : α :=
  match n % 6 with
  | 0 => k 0
  | 1 => k 1
  | 2 => k 2
  | 3 => k 3
  | 4 => k 4
  | _ => k 5

theorem fz_eq {α : Type} (n : ℕ) (k : ℕ → α) : fz n k = k (n % 6) := by
  have h : n % 6 < 6 := Nat.mod_lt _ (by decide)
  unfold fz
  generalize n % 6 = m at h
  interval_cases m <;> rfl

structure St where
  s : Sh
  r : ℕ
  k0 : ℕ
  k1 : ℕ
  k2 : ℕ
  x : ℤ
  y : ℤ

def pk {α : Type} : Fin 3 → α → α → α → α
  | 0, a, _, _ => a
  | 1, _, b, _ => b
  | 2, _, _, c => c

/-- The turned vector. -/
def ro : ℕ → ℤ → ℤ → Node
  | 0, x, y => (x, y)
  | 1, x, y => (-y, x + y)
  | 2, x, y => (-(x + y), x)
  | 3, x, y => (-x, -y)
  | 4, x, y => (y, -(x + y))
  | _, x, y => (x + y, -x)

/-- For the straight line the views with opposite rotations are the same. -/
def flip4 : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 0
  | 3 => 1
  | n => n

/-- A table of moves: the entry of a shape and a relative rotation; `7` if it is open. -/
def lk (tab : ℕ → ℕ) : Sh → ℕ → ℕ
  | .A, k => tab k
  | .C, k => tab (6 + k)
  | .L, k => match Nat.blt k 3 with
    | true => tab (12 + k)
    | false => flip4 (tab (9 + k))
  | .B, k => tab (18 + k)

variable (M : Sh → Fin 3)

/-- The move of the table in a state. -/
def mvt (tab : ℕ → ℕ) (s : Sh) (k : ℕ) : Option Mo :=
  match single s (M s) with
  | true => opt s (M s) 0
  | false => opt s (M s) (lk tab s k)

/-- The next state. -/
def nx {α : Type} (m : Mo) (S : St) (k : St → α) : α :=
  match m, S with
  | ⟨_, s', dr, i0, i1, i2, dx, dy⟩, ⟨_, r, k0, k1, k2, x, y⟩ =>
    fz (r + dr) fun r' => fz (pk i0 k0 k1 k2 + dr) fun a => fz (pk i1 k0 k1 k2 + dr) fun b =>
      fz (pk i2 k0 k1 k2 + dr) fun c => k ⟨s', r', a, b, c, x + (ro r dx dy).1, y + (ro r dx dy).2⟩

/-- The state after `n` moves, if the table has all entries. -/
def run (tab : ℕ → ℕ) : ℕ → St → Option St
  | 0, S => some S
  | n + 1, S => match mvt M tab S.s (pk (M S.s) S.k0 S.k1 S.k2) with
    | none => none
    | some m => nx m S (run tab n)

/-- The starts: the straight line for `q < 216`, the bent start from there on. -/
def stq {α : Type} (q : ℕ) (k : St → α) : α :=
  fz (q / 36) fun a => fz (q / 6) fun b => fz q fun c => match Nat.blt q 216 with
    | true => k ⟨.L, 0, a, b, c, 0, 0⟩
    | false => k ⟨.B, 0, a, b, c, 0, 0⟩

/-- The same state. -/
def same (S T : St) : Bool := decide (S.s = T.s) && Nat.beq S.r T.r && Nat.beq S.k0 T.k0 && Nat.beq S.k1 T.k1 &&
  Nat.beq S.k2 T.k2 && decide (S.x = T.x) && decide (S.y = T.y)

/-- **A refutation**: `b q n t0 t1 t2 t3`: from start `q` the entry that is needed after `n` moves is open; the tables with
its possible values are refuted by `t0`, …; `l q m n`: from start `q` the states after `m` and `n` moves are the same;
`w c t`: the table with all rotations shifted by `c` is refuted by `t`. -/
inductive Tr
  | z
  | b (q n : ℕ) (t0 t1 t2 t3 : Tr)
  | l (q m n : ℕ)
  | w (c : ℕ) (t : Tr)

/-- Set an entry. -/
def st1 (tab : ℕ → ℕ) (j v : ℕ) : ℕ → ℕ := fun i => match Nat.beq i j with
  | true => v
  | false => tab i

/-- The number of the entry. -/
def en : Sh → ℕ → ℕ
  | .A, k => k
  | .C, k => 6 + k
  | .L, k => 12 + k % 3
  | .B, k => 18 + k

/-- The table for shifted rotations. -/
def sft (tab : ℕ → ℕ) (c : ℕ) : ℕ → ℕ := fun i =>
  match i / 6 with
  | 0 => fz (i + c) (lk tab .A)
  | 1 => fz (i + c) (lk tab .C)
  | 2 => fz (i + c) (lk tab .L)
  | _ => fz (i + c) (lk tab .B)

def chk : Tr → (ℕ → ℕ) → Bool
  | .z, _ => false
  | .b q n t0 t1 t2 t3, tab => stq q fun S0 => match run M tab n S0 with
    | none => false
    | some S => fz (en S.s (pk (M S.s) S.k0 S.k1 S.k2) % 6) fun _ =>
      !(single S.s (M S.s)) &&
      (chk t0 (st1 tab (en S.s (pk (M S.s) S.k0 S.k1 S.k2)) 0) &&
      chk t1 (st1 tab (en S.s (pk (M S.s) S.k0 S.k1 S.k2)) 1) &&
      ((opt S.s (M S.s) 2).isNone || chk t2 (st1 tab (en S.s (pk (M S.s) S.k0 S.k1 S.k2)) 2)) &&
      ((opt S.s (M S.s) 3).isNone || chk t3 (st1 tab (en S.s (pk (M S.s) S.k0 S.k1 S.k2)) 3)))
  | .l q m n, tab => stq q fun S0 => match run M tab m S0 with
    | none => false
    | some S => match run M tab (n - m) S with
      | none => false
      | some S' => Nat.blt m n && same S S'
  | .w c t, tab => chk t (sft tab c)

/-- The mover in each shape. -/
def mo (a c b : Fin 3) : Sh → Fin 3
  | .A => a
  | .C => c
  | .L => 1
  | .B => b

namespace Trees
open Tr

/-! ### The refutations -/

/-- Refutation of one choice for the bent shape. -/ 
def p0 : Tr :=
  (b 238 1 (b 239 1 (b 236 1 (b 235 1 (b 237 1 (l 242 0 42) (b 12 0 (l 30 0 2) (l 69 0 45) (b 12 1 (l 215 0 11) (l
  12 0 2) z z) (l 215 0 10)) z z) (b 234 1 (b 237 1 (b 0 0 (l 18 0 2) (l 199 0 45) (l 59 0 26) (l 59 0 24)) (b 12 0
  (l 30 0 2) (b 0 0 (l 18 0 2) (l 69 0 48) (l 59 0 27) (l 59 0 25)) (l 215 0 11) (l 215 0 10)) z z) (b 237 1 (b 0 0
  (l 18 0 2) (l 199 0 45) (b 12 0 (l 16 0 63) (l 16 0 60) (l 12 0 2) (l 16 0 27)) (b 12 0 (l 16 0 57) (l 16 0 54)
  (l 12 0 2) (l 16 0 25))) (b 12 0 (l 30 0 2) (b 0 0 (l 18 0 2) (l 69 0 48) (l 16 0 60) (l 16 0 54)) (l 12 0 2) (l
  215 0 10)) z z) z z) z z) (b 6 0 (l 24 0 2) (b 235 1 (b 237 1 (l 26 0 45) (b 12 0 (l 30 0 2) (l 26 0 48) (b 12 1
  (l 215 0 11) (l 12 0 2) z z) (l 215 0 10)) z z) (b 234 1 (b 237 1 (b 0 0 (l 18 0 2) (l 26 0 48) (l 26 0 27) (l 26
  0 25)) (b 12 0 (l 30 0 2) (b 0 0 (l 18 0 2) (l 26 0 51) (l 26 0 28) (l 26 0 26)) (l 215 0 11) (l 215 0 10)) z z)
  (b 237 1 (b 0 0 (l 18 0 2) (l 26 0 48) (b 12 0 (l 16 0 63) (l 16 0 60) (l 12 0 2) (l 16 0 28)) (b 12 0 (l 16 0
  57) (l 16 0 54) (l 12 0 2) (l 16 0 26))) (b 12 0 (l 30 0 2) (b 0 0 (l 18 0 2) (l 26 0 51) (l 16 0 60) (l 16 0
  54)) (l 12 0 2) (l 215 0 10)) z z) z z) z z) (l 209 0 11) (l 209 0 10)) z z) (b 236 1 (b 237 1 (b 6 0 (l 189 0
  27) (l 189 0 24) (l 6 0 2) (b 235 1 (l 189 0 45) (b 234 1 (b 0 0 (l 18 0 2) (l 189 0 48) (l 59 0 27) (l 59 0 25))
  (b 0 0 (l 18 0 2) (l 189 0 48) (b 12 0 (l 16 0 66) (l 16 0 63) (l 12 0 2) (l 16 0 28)) (b 12 0 (l 16 0 60) (l 16
  0 57) (l 12 0 2) (l 16 0 26))) z z) z z)) (b 12 0 (l 30 0 2) (b 6 0 (l 69 0 30) (l 69 0 27) (l 6 0 2) (b 235 1 (l
  69 0 48) (b 234 1 (b 0 0 (l 18 0 2) (l 69 0 51) (l 59 0 28) (l 59 0 26)) (b 0 0 (l 18 0 2) (l 69 0 51) (l 16 0
  63) (l 16 0 57)) z z) z z)) (b 12 1 (l 69 0 27) (l 12 0 2) z z) (l 69 0 24)) z z) (b 6 0 (l 24 0 2) (b 237 1 (l
  189 0 24) (b 12 0 (l 30 0 2) (l 69 0 27) (b 12 1 (l 26 0 30) (l 12 0 2) z z) (l 26 0 27)) z z) (l 6 0 2) (l 42 0
  11)) z z) z z) (b 239 1 (b 234 1 (b 235 1 (b 236 1 (b 237 1 (l 242 0 42) (b 12 0 (l 30 0 2) (l 69 0 45) (l 69 0
  27) (l 69 0 24)) z z) (b 6 0 (l 24 0 2) (b 237 1 (l 26 0 45) (b 12 0 (l 30 0 2) (l 26 0 48) (l 26 0 30) (l 26 0
  27)) z z) (l 26 0 27) (l 26 0 24)) z z) (b 236 1 (b 237 1 (b 0 0 (l 18 0 2) (l 199 0 45) (l 0 0 2) (l 59 0 24))
  (b 12 0 (l 30 0 2) (b 0 0 (l 18 0 2) (l 69 0 48) (l 0 0 2) (l 59 0 25)) (l 69 0 27) (l 69 0 24)) z z) (b 0 0 (l
  18 0 2) (b 6 0 (l 24 0 2) (b 237 1 (l 26 0 48) (b 12 0 (l 30 0 2) (l 26 0 51) (l 26 0 30) (l 26 0 27)) z z) (l 26
  0 30) (l 26 0 27)) (l 0 0 2) (b 6 0 (l 24 0 2) (b 237 1 (l 26 0 25) (b 12 0 (l 30 0 2) (l 26 0 26) (l 0 0 12) (l
  0 0 11)) z z) (l 180 0 12) (l 180 0 11))) z z) z z) (b 235 1 (b 236 1 (b 237 1 (l 242 0 42) (b 12 0 (l 30 0 2) (l
  69 0 45) (l 12 0 2) (l 69 0 24)) z z) (b 6 0 (l 24 0 2) (b 237 1 (l 26 0 45) (b 12 0 (l 30 0 2) (l 26 0 48) (l 12
  0 2) (l 26 0 27)) z z) (l 26 0 27) (l 26 0 24)) z z) (b 236 1 (b 237 1 (b 0 0 (l 18 0 2) (l 199 0 45) (l 0 0 2)
  (b 12 0 (l 16 0 57) (l 16 0 54) (l 12 0 2) (l 16 0 25))) (b 12 0 (l 30 0 2) (b 0 0 (l 18 0 2) (l 69 0 48) (l 0 0
  2) (l 16 0 54)) (l 12 0 2) (l 69 0 24)) z z) (b 0 0 (l 18 0 2) (b 6 0 (l 24 0 2) (b 237 1 (l 26 0 48) (b 12 0 (l
  30 0 2) (l 26 0 51) (l 12 0 2) (l 26 0 27)) z z) (l 26 0 30) (l 26 0 27)) (l 0 0 2) (b 6 0 (l 24 0 2) (b 237 1 (b
  12 0 (l 16 0 57) (l 16 0 54) (l 12 0 2) (l 16 0 26)) (b 12 0 (l 30 0 2) (l 16 0 54) (l 12 0 2) (l 0 0 11)) z z)
  (l 180 0 12) (l 180 0 11))) z z) z z) z z) (b 234 1 (b 235 1 (b 236 1 (b 237 1 (b 6 0 (l 189 0 27) (l 189 0 24)
  (l 6 0 2) (l 189 0 45)) (b 12 0 (l 30 0 2) (b 6 0 (l 69 0 30) (l 69 0 27) (l 6 0 2) (l 69 0 48)) (l 69 0 27) (l
  69 0 24)) z z) (b 6 0 (l 24 0 2) (b 237 1 (l 189 0 24) (b 12 0 (l 30 0 2) (l 69 0 27) (l 26 0 30) (l 26 0 27)) z
  z) (l 6 0 2) (l 26 0 24)) z z) (b 236 1 (b 237 1 (b 6 0 (l 189 0 27) (l 189 0 24) (l 6 0 2) (b 0 0 (l 18 0 2) (l
  189 0 48) (l 0 0 2) (l 59 0 25))) (b 12 0 (l 30 0 2) (b 6 0 (l 69 0 30) (l 69 0 27) (l 6 0 2) (b 0 0 (l 18 0 2)
  (l 69 0 51) (l 0 0 2) (l 59 0 26))) (l 69 0 27) (l 69 0 24)) z z) (b 6 0 (l 24 0 2) (b 237 1 (l 189 0 24) (b 12 0
  (l 30 0 2) (l 69 0 27) (l 26 0 30) (l 26 0 27)) z z) (l 6 0 2) (b 0 0 (l 18 0 2) (l 26 0 27) (l 0 0 2) (l 42 0
  12))) z z) z z) (b 235 1 (b 236 1 (b 237 1 (b 6 0 (l 189 0 27) (l 189 0 24) (l 6 0 2) (l 189 0 45)) (b 12 0 (l 30
  0 2) (b 6 0 (l 69 0 30) (l 69 0 27) (l 6 0 2) (l 69 0 48)) (l 12 0 2) (l 69 0 24)) z z) (b 6 0 (l 24 0 2) (b 237
  1 (l 189 0 24) (b 12 0 (l 30 0 2) (l 69 0 27) (l 12 0 2) (l 26 0 27)) z z) (l 6 0 2) (l 26 0 24)) z z) (b 236 1
  (b 237 1 (b 6 0 (l 189 0 27) (l 189 0 24) (l 6 0 2) (b 0 0 (l 18 0 2) (l 189 0 48) (l 0 0 2) (b 12 0 (l 16 0 60)
  (l 16 0 57) (l 12 0 2) (l 16 0 26)))) (b 12 0 (l 30 0 2) (b 6 0 (l 69 0 30) (l 69 0 27) (l 6 0 2) (b 0 0 (l 18 0
  2) (l 69 0 51) (l 0 0 2) (l 16 0 57))) (l 12 0 2) (l 69 0 24)) z z) (b 6 0 (l 24 0 2) (b 237 1 (l 189 0 24) (b 12
  0 (l 30 0 2) (l 69 0 27) (l 12 0 2) (l 26 0 27)) z z) (l 6 0 2) (b 0 0 (l 18 0 2) (l 26 0 27) (l 0 0 2) (l 42 0
  12))) z z) z z) z z) z z) z z)

/-- Refutation of one choice for the bent shape. -/ 
def p1 : Tr :=
  (b 232 1 (b 229 1 (l 229 0 18) (b 233 1 (b 0 0 (l 18 0 2) (l 56 0 21) (l 203 0 11) (l 203 0 10)) (b 231 1 (b 0 0
  (l 18 0 2) (l 56 0 21) (l 166 0 11) (l 166 0 10)) (b 12 0 (l 30 0 2) (b 0 0 (l 18 0 2) (l 56 0 21) (l 166 0 12)
  (l 166 0 11)) (b 12 1 (b 230 1 (l 69 0 27) (b 6 0 (l 24 0 2) (l 26 0 30) (l 6 0 2) (l 42 0 11)) z z) (l 12 0 2) z
  z) (b 230 1 (l 69 0 24) (b 6 0 (l 24 0 2) (l 26 0 27) (l 6 0 2) (l 42 0 11)) z z)) z z) z z) z z) (b 233 1 (b 229
  1 (b 230 1 (b 231 1 (l 242 0 42) (b 12 0 (l 30 0 2) (l 69 0 45) (b 12 1 (l 69 0 27) (l 12 0 2) z z) (l 69 0 24))
  z z) (b 6 0 (l 24 0 2) (b 231 1 (l 26 0 45) (b 12 0 (l 30 0 2) (l 26 0 48) (b 12 1 (l 26 0 30) (l 12 0 2) z z) (l
  26 0 27)) z z) (l 26 0 27) (l 26 0 24)) z z) (b 0 0 (l 18 0 2) (b 230 1 (b 231 1 (l 199 0 45) (b 12 0 (l 30 0 2)
  (l 69 0 48) (b 12 1 (l 69 0 27) (l 12 0 2) z z) (l 69 0 24)) z z) (b 6 0 (l 24 0 2) (b 231 1 (l 26 0 48) (b 12 0
  (l 30 0 2) (l 26 0 51) (b 12 1 (l 26 0 30) (l 12 0 2) z z) (l 26 0 27)) z z) (l 26 0 30) (l 26 0 27)) z z) (l 0 0
  2) (l 144 0 11)) z z) (b 228 1 (b 229 1 (b 230 1 (b 231 1 (b 6 0 (l 189 0 27) (l 189 0 24) (l 6 0 2) (l 189 0
  45)) (b 12 0 (l 30 0 2) (b 6 0 (l 69 0 30) (l 69 0 27) (l 6 0 2) (l 69 0 48)) (l 69 0 27) (l 69 0 24)) z z) (b 6
  0 (l 24 0 2) (b 231 1 (l 189 0 24) (b 12 0 (l 30 0 2) (l 69 0 27) (l 26 0 30) (l 26 0 27)) z z) (l 6 0 2) (l 26 0
  24)) z z) (b 231 1 (b 0 0 (l 18 0 2) (b 230 1 (b 6 0 (l 189 0 27) (l 189 0 24) (l 6 0 2) (l 189 0 48)) (b 6 0 (l
  24 0 2) (l 189 0 24) (l 6 0 2) (l 26 0 27)) z z) (l 0 0 2) (l 5 0 11)) (b 230 1 (b 12 0 (l 30 0 2) (b 0 0 (l 18 0
  2) (b 6 0 (l 69 0 30) (l 69 0 27) (l 6 0 2) (l 69 0 51)) (l 0 0 2) (l 5 0 12)) (l 69 0 27) (l 69 0 24)) (b 6 0 (l
  24 0 2) (b 12 0 (l 30 0 2) (l 69 0 27) (l 26 0 30) (l 26 0 27)) (l 6 0 2) (b 0 0 (l 18 0 2) (l 26 0 27) (l 0 0 2)
  (l 42 0 12))) z z) z z) z z) (b 229 1 (b 230 1 (b 231 1 (b 6 0 (l 189 0 27) (l 189 0 24) (l 6 0 2) (l 189 0 45))
  (b 12 0 (l 30 0 2) (b 6 0 (l 69 0 30) (l 69 0 27) (l 6 0 2) (l 69 0 48)) (l 12 0 2) (l 69 0 24)) z z) (b 6 0 (l
  24 0 2) (b 231 1 (l 189 0 24) (b 12 0 (l 30 0 2) (l 69 0 27) (l 12 0 2) (l 26 0 27)) z z) (l 6 0 2) (l 26 0 24))
  z z) (b 231 1 (b 0 0 (l 18 0 2) (b 230 1 (b 6 0 (l 189 0 27) (l 189 0 24) (l 6 0 2) (l 189 0 48)) (b 6 0 (l 24 0
  2) (l 189 0 24) (l 6 0 2) (l 26 0 27)) z z) (l 0 0 2) (l 5 0 11)) (b 12 0 (l 30 0 2) (b 0 0 (l 18 0 2) (b 230 1
  (b 6 0 (l 69 0 30) (l 69 0 27) (l 6 0 2) (l 69 0 51)) (b 6 0 (l 24 0 2) (l 69 0 27) (l 6 0 2) (l 26 0 27)) z z)
  (l 0 0 2) (l 5 0 12)) (l 12 0 2) (b 230 1 (l 69 0 24) (b 6 0 (l 24 0 2) (l 26 0 27) (l 6 0 2) (b 0 0 (l 18 0 2)
  (l 26 0 27) (l 0 0 2) (l 0 0 12))) z z)) z z) z z) z z) z z) z z)

/-- Refutation of one choice for the bent shape. -/ 
def p2 : Tr :=
  (b 226 1 (b 222 1 (b 224 1 (l 252 0 12) (b 227 1 (b 6 0 (l 24 0 2) (l 61 0 13) (l 209 0 11) (l 209 0 10)) (b 6 0
  (l 24 0 2) (l 61 0 13) (l 6 0 2) (l 42 0 11)) z z) z z) (b 12 0 (b 12 1 (b 227 1 (l 197 0 11) (b 224 1 (l 123 0
  11) (b 6 0 (l 24 0 2) (l 123 0 12) (l 6 0 2) (l 42 0 11)) z z) z z) (l 30 0 2) z z) (b 227 1 (l 197 0 10) (b 224
  1 (b 225 1 (l 123 0 10) (l 123 0 11) z z) (b 6 0 (l 24 0 2) (b 225 1 (l 123 0 11) (l 123 0 12) z z) (l 6 0 2) (l
  42 0 11)) z z) z z) (l 12 0 2) (b 224 1 (l 49 0 13) (b 227 1 (b 6 0 (l 24 0 2) (l 49 0 14) (l 209 0 11) (l 209 0
  10)) (b 6 0 (l 24 0 2) (l 49 0 14) (l 6 0 2) (l 42 0 11)) z z) z z)) z z) (b 227 1 (b 223 1 (b 225 1 (l 216 0 12)
  (b 12 0 (l 30 0 2) (l 67 0 13) (b 12 1 (l 139 0 27) (l 12 0 2) z z) (l 139 0 24)) z z) (b 0 0 (l 18 0 2) (b 222 1
  (l 37 0 11) (b 225 1 (l 55 0 13) (b 12 0 (l 30 0 2) (l 55 0 14) (l 12 0 2) (l 37 0 12)) z z) z z) (l 0 0 2) (l 59
  0 24)) z z) (b 222 1 (b 0 0 (b 0 1 (l 37 0 11) (l 18 0 2) z z) (b 223 1 (l 37 0 10) (l 37 0 11) z z) (l 0 0 2) (b
  224 1 (l 37 0 13) (b 6 0 (l 24 0 2) (l 37 0 14) (l 6 0 2) (l 42 0 12)) z z)) (b 223 1 (b 225 1 (b 6 0 (b 6 1 (l
  189 0 27) (l 24 0 2) z z) (l 189 0 24) (l 6 0 2) (l 43 0 13)) (b 12 0 (l 30 0 2) (b 224 1 (l 123 0 11) (b 6 0 (l
  24 0 2) (l 123 0 12) (l 6 0 2) (l 43 0 14)) z z) (l 12 0 2) (l 139 0 24)) z z) (b 6 0 (b 6 1 (b 225 1 (l 189 0
  27) (b 12 0 (l 30 0 2) (l 123 0 11) (l 12 0 2) (b 0 0 (l 18 0 2) (l 37 0 12) (l 0 0 2) (l 43 0 13))) z z) (l 24 0
  2) z z) (b 225 1 (l 189 0 24) (b 12 0 (l 30 0 2) (l 69 0 27) (l 12 0 2) (b 0 0 (l 18 0 2) (l 37 0 12) (l 0 0 2)
  (l 43 0 12))) z z) (l 6 0 2) (b 0 0 (l 18 0 2) (b 225 1 (l 43 0 14) (b 12 0 (l 30 0 2) (l 43 0 15) (l 12 0 2) (l
  37 0 12)) z z) (l 0 0 2) (l 59 0 27))) z z) z z) z z) z z)

/-- Refutation of one choice for the bent shape. -/ 
def p3 : Tr :=
  (b 222 1 (b 225 1 (l 294 0 18) (b 223 1 (b 12 0 (l 30 0 2) (l 31 0 21) (l 67 0 11) (l 67 0 10)) (b 0 0 (l 18 0 2)
  (b 12 0 (l 30 0 2) (l 31 0 21) (l 67 0 12) (l 67 0 11)) (b 0 1 (b 227 1 (l 59 0 27) (b 6 0 (b 6 1 (b 12 0 (l 30 0
  2) (l 31 0 21) (l 43 0 15) (l 43 0 14)) (l 24 0 2) z z) (b 12 0 (l 30 0 2) (l 31 0 21) (l 43 0 14) (l 43 0 13))
  (l 6 0 2) (l 59 0 30)) z z) (l 0 0 2) z z) (b 227 1 (l 59 0 24) (b 6 0 (b 6 1 (b 12 0 (l 30 0 2) (l 31 0 21) (l
  43 0 14) (l 43 0 13)) (l 24 0 2) z z) (b 12 0 (l 30 0 2) (l 31 0 21) (l 43 0 13) (l 43 0 12)) (l 6 0 2) (l 59 0
  27)) z z)) z z) z z) (b 226 1 (b 12 0 (b 12 1 (b 227 1 (l 197 0 11) (b 224 1 (l 123 0 11) (b 6 0 (l 24 0 2) (l
  123 0 12) (l 6 0 2) (l 42 0 11)) z z) z z) (l 30 0 2) z z) (b 227 1 (l 197 0 10) (b 224 1 (b 225 1 (l 123 0 10)
  (l 123 0 11) z z) (b 6 0 (l 24 0 2) (b 225 1 (l 123 0 11) (l 123 0 12) z z) (l 6 0 2) (l 42 0 11)) z z) z z) (l
  12 0 2) (b 225 1 (l 13 0 21) (b 227 1 (l 215 0 10) (b 223 1 (l 14 0 11) (b 6 0 (b 6 1 (b 0 0 (l 18 0 2) (l 14 0
  12) (l 43 0 14) (l 43 0 13)) (l 24 0 2) z z) (b 0 0 (l 18 0 2) (l 14 0 12) (l 43 0 13) (l 43 0 12)) (l 6 0 2) (l
  43 0 11)) z z) z z) z z)) (b 227 1 (b 223 1 (b 224 1 (b 225 1 (l 242 0 42) (b 12 0 (l 30 0 2) (l 123 0 11) (l 12
  0 2) (l 14 0 11)) z z) (b 6 0 (l 24 0 2) (b 225 1 (l 26 0 45) (b 12 0 (l 30 0 2) (l 123 0 12) (l 12 0 2) (l 14 0
  11)) z z) (l 26 0 27) (l 26 0 24)) z z) (b 0 0 (l 18 0 2) (b 224 1 (b 225 1 (l 111 0 10) (b 12 0 (l 30 0 2) (l
  111 0 11) (l 12 0 2) (l 14 0 12)) z z) (b 6 0 (l 24 0 2) (b 225 1 (l 64 0 11) (b 12 0 (l 30 0 2) (l 64 0 12) (l
  12 0 2) (l 14 0 12)) z z) (l 26 0 30) (l 26 0 27)) z z) (l 0 0 2) (l 59 0 24)) z z) (b 223 1 (b 224 1 (b 225 1 (b
  6 0 (l 189 0 27) (l 189 0 24) (l 6 0 2) (l 189 0 45)) (b 12 0 (l 30 0 2) (l 123 0 11) (l 12 0 2) (l 14 0 11)) z
  z) (b 6 0 (l 24 0 2) (b 225 1 (l 189 0 24) (b 12 0 (l 30 0 2) (l 123 0 12) (l 12 0 2) (l 14 0 11)) z z) (l 6 0 2)
  (l 26 0 24)) z z) (b 6 0 (b 6 1 (b 225 1 (l 189 0 27) (b 12 0 (l 30 0 2) (l 123 0 11) (l 12 0 2) (b 0 0 (l 18 0
  2) (l 14 0 12) (l 0 0 2) (l 43 0 13))) z z) (l 24 0 2) z z) (b 225 1 (l 189 0 24) (b 12 0 (l 30 0 2) (l 69 0 27)
  (l 12 0 2) (b 0 0 (l 18 0 2) (l 14 0 12) (l 0 0 2) (l 43 0 12))) z z) (l 6 0 2) (b 0 0 (l 18 0 2) (b 224 1 (b 225
  1 (l 111 0 10) (b 12 0 (l 30 0 2) (l 111 0 11) (l 12 0 2) (l 14 0 12)) z z) (l 26 0 27) z z) (l 0 0 2) (l 59 0
  27))) z z) z z) z z) z z)

/-- Refutation of one choice for the bent shape. -/ 
def p4 : Tr :=
  (b 226 1 (b 223 1 (l 229 0 18) (b 227 1 (b 0 0 (l 18 0 2) (l 56 0 21) (l 203 0 11) (l 203 0 10)) (b 225 1 (b 0 0
  (l 18 0 2) (l 56 0 21) (l 166 0 11) (l 166 0 10)) (b 222 1 (b 224 1 (b 0 0 (l 18 0 2) (l 56 0 21) (b 6 0 (b 12 0
  (l 30 0 2) (l 129 0 12) (l 43 0 15) (l 43 0 14)) (b 12 0 (l 30 0 2) (l 129 0 12) (l 43 0 14) (l 43 0 13)) (l 6 0
  2) (l 47 0 12)) (b 6 0 (b 12 0 (l 30 0 2) (l 129 0 11) (l 43 0 14) (l 43 0 13)) (b 12 0 (l 30 0 2) (l 129 0 11)
  (l 43 0 13) (l 43 0 12)) (l 6 0 2) (l 47 0 11))) (b 6 0 (l 24 0 2) (b 0 0 (l 18 0 2) (l 56 0 21) (b 12 0 (l 30 0
  2) (l 166 0 12) (l 43 0 14) (l 43 0 13)) (b 12 0 (l 30 0 2) (l 166 0 11) (l 43 0 13) (l 43 0 12))) (l 6 0 2) (l
  42 0 11)) z z) (b 12 0 (l 30 0 2) (l 143 0 11) (l 12 0 2) (b 6 0 (b 6 1 (b 0 0 (l 18 0 2) (l 14 0 12) (l 43 0 14)
  (l 43 0 13)) (l 24 0 2) z z) (b 0 0 (l 18 0 2) (l 14 0 12) (l 43 0 13) (l 43 0 12)) (l 6 0 2) (l 43 0 11))) z z)
  z z) z z) z z) (b 222 1 (b 225 1 (l 294 0 18) (b 223 1 (b 0 0 (l 37 0 11) (l 37 0 10) (l 0 0 2) (l 38 0 21)) (b 0
  0 (l 18 0 2) (l 37 0 11) (l 0 0 2) (b 227 1 (l 144 0 11) (b 6 0 (b 6 1 (b 12 0 (l 30 0 2) (l 129 0 11) (l 43 0
  14) (l 43 0 13)) (l 24 0 2) z z) (b 12 0 (l 30 0 2) (l 5 0 12) (l 43 0 13) (l 43 0 12)) (l 6 0 2) (l 47 0 12)) z
  z)) z z) z z) (b 227 1 (b 223 1 (b 224 1 (b 225 1 (l 242 0 42) (b 12 0 (l 30 0 2) (l 123 0 11) (l 12 0 2) (l 14 0
  11)) z z) (b 6 0 (l 24 0 2) (b 225 1 (l 26 0 45) (b 12 0 (l 30 0 2) (l 123 0 12) (l 12 0 2) (l 14 0 11)) z z) (l
  26 0 27) (l 26 0 24)) z z) (b 0 0 (l 18 0 2) (b 224 1 (b 225 1 (l 111 0 10) (b 12 0 (l 30 0 2) (l 111 0 11) (l 12
  0 2) (l 14 0 12)) z z) (b 6 0 (l 24 0 2) (b 225 1 (l 64 0 11) (b 12 0 (l 30 0 2) (l 64 0 12) (l 12 0 2) (l 14 0
  12)) z z) (l 26 0 30) (l 26 0 27)) z z) (l 0 0 2) (l 144 0 11)) z z) (b 223 1 (b 224 1 (b 225 1 (b 0 0 (l 111 0
  11) (l 111 0 10) (l 0 0 2) (l 38 0 21)) (b 12 0 (l 30 0 2) (l 123 0 11) (l 12 0 2) (l 14 0 11)) z z) (b 6 0 (l 24
  0 2) (b 225 1 (l 189 0 24) (b 12 0 (l 30 0 2) (l 123 0 12) (l 12 0 2) (l 14 0 11)) z z) (l 6 0 2) (l 26 0 24)) z
  z) (b 225 1 (b 0 0 (l 18 0 2) (b 224 1 (l 111 0 10) (b 6 0 (l 24 0 2) (l 64 0 11) (l 6 0 2) (l 26 0 27)) z z) (l
  0 0 2) (l 5 0 11)) (b 0 0 (l 18 0 2) (b 12 0 (l 30 0 2) (b 224 1 (l 111 0 11) (b 6 0 (l 24 0 2) (l 64 0 12) (l 6
  0 2) (l 36 0 12)) z z) (l 12 0 2) (l 14 0 12)) (l 0 0 2) (b 12 0 (l 30 0 2) (l 4 0 12) (l 12 0 2) (b 6 0 (b 6 1
  (l 43 0 13) (l 24 0 2) z z) (l 43 0 12) (l 6 0 2) (l 0 0 12)))) z z) z z) z z) z z) z z)

/-- Refutation of one choice for the bent shape. -/ 
def p5 : Tr :=
  (b 220 1 (b 217 1 (l 229 0 18) (b 221 1 (b 0 0 (l 18 0 2) (l 56 0 21) (l 203 0 11) (l 203 0 10)) (b 219 1 (b 0 0
  (l 18 0 2) (l 56 0 21) (l 166 0 11) (l 166 0 10)) (b 216 1 (b 218 1 (b 0 0 (l 18 0 2) (l 56 0 21) (b 6 0 (b 12 0
  (l 30 0 2) (l 107 0 12) (l 7 0 15) (l 7 0 14)) (b 12 0 (l 30 0 2) (l 107 0 11) (l 7 0 14) (l 7 0 13)) (l 6 0 2)
  (l 18 0 12)) (b 6 0 (b 12 0 (l 30 0 2) (l 129 0 11) (l 7 0 14) (l 7 0 13)) (b 12 0 (l 30 0 2) (l 107 0 11) (l 7 0
  13) (l 7 0 12)) (l 6 0 2) (l 18 0 11))) (b 6 0 (l 24 0 2) (b 0 0 (l 18 0 2) (l 43 0 11) (b 12 0 (l 30 0 2) (l 107
  0 11) (l 7 0 14) (l 7 0 13)) (b 12 0 (l 30 0 2) (l 107 0 11) (l 7 0 13) (l 7 0 12))) (l 6 0 2) (l 24 0 11)) z z)
  (b 12 0 (l 30 0 2) (l 143 0 11) (l 12 0 2) (b 6 0 (b 6 1 (b 0 0 (l 18 0 2) (l 21 0 11) (l 7 0 14) (l 7 0 13)) (l
  24 0 2) z z) (b 0 0 (l 18 0 2) (l 14 0 12) (l 7 0 13) (l 7 0 12)) (l 6 0 2) (l 43 0 11))) z z) z z) z z) z z) (b
  221 1 (b 218 1 (l 254 0 18) (b 216 1 (b 6 0 (l 24 0 2) (l 96 0 21) (l 24 0 11) (l 24 0 10)) (b 217 1 (b 219 1 (b
  0 0 (b 6 0 (l 24 0 2) (l 64 0 12) (b 12 0 (l 0 0 15) (l 0 0 14) (l 12 0 2) (l 0 0 12)) (b 12 0 (l 0 0 14) (l 0 0
  13) (l 12 0 2) (l 24 0 11))) (b 6 0 (l 24 0 2) (l 64 0 11) (b 12 0 (l 0 0 14) (l 0 0 13) (l 12 0 2) (l 0 0 11))
  (b 12 0 (l 0 0 13) (l 0 0 12) (l 12 0 2) (l 0 0 11))) (l 0 0 2) (l 38 0 21)) (b 12 0 (l 30 0 2) (b 0 0 (b 6 0 (l
  24 0 2) (l 86 0 11) (l 0 0 14) (l 0 0 13)) (b 6 0 (l 24 0 2) (l 74 0 11) (l 0 0 13) (l 0 0 12)) (l 0 0 2) (l 108
  0 11)) (l 12 0 2) (l 14 0 11)) z z) (b 0 0 (l 18 0 2) (b 12 0 (b 12 1 (b 6 0 (l 24 0 2) (l 64 0 11) (l 0 0 14) (l
  0 0 13)) (l 30 0 2) z z) (b 6 0 (l 24 0 2) (l 57 0 12) (l 0 0 13) (l 0 0 12)) (l 12 0 2) (l 0 0 11)) (l 0 0 2) (l
  144 0 11)) z z) z z) z z) (b 216 1 (b 219 1 (l 294 0 18) (b 217 1 (b 0 0 (l 37 0 11) (l 37 0 10) (l 0 0 2) (l 38
  0 21)) (b 0 0 (l 18 0 2) (l 37 0 11) (l 0 0 2) (b 6 0 (b 6 1 (b 12 0 (l 30 0 2) (l 129 0 11) (l 7 0 14) (l 7 0
  13)) (l 24 0 2) z z) (b 12 0 (l 30 0 2) (l 3 0 12) (l 7 0 13) (l 7 0 12)) (l 6 0 2) (l 18 0 11))) z z) z z) (b
  217 1 (b 218 1 (b 0 0 (l 74 0 11) (l 74 0 10) (l 0 0 2) (l 38 0 21)) (b 6 0 (l 24 0 2) (l 80 0 11) (l 6 0 2) (b
  12 0 (b 12 1 (b 0 0 (l 0 0 14) (l 0 0 13) (l 0 0 2) (l 0 0 11)) (l 30 0 2) z z) (b 0 0 (l 0 0 13) (l 0 0 12) (l 0
  0 2) (l 42 0 12)) (l 12 0 2) (l 61 0 11))) z z) (b 0 0 (l 18 0 2) (b 218 1 (l 57 0 11) (b 6 0 (l 24 0 2) (l 57 0
  12) (l 6 0 2) (b 12 0 (b 12 1 (l 0 0 13) (l 30 0 2) z z) (l 0 0 12) (l 12 0 2) (l 0 0 12))) z z) (l 0 0 2) (b 219
  1 (l 5 0 11) (b 12 0 (l 30 0 2) (l 4 0 12) (l 12 0 2) (b 6 0 (b 6 1 (l 7 0 13) (l 24 0 2) z z) (l 7 0 12) (l 6 0
  2) (l 0 0 12))) z z)) z z) z z) z z) z z)

/-- Refutation for the movers 011. -/ 
def t011 : Tr :=
  (b 216 0 (b 222 0 (b 228 0 (b 234 0 (l 216 0 2) (l 234 0 2) (b 240 0 (l 222 0 2) (l 240 0 2) (b 246 0 (l 228 0 2)
  (l 246 0 2) (w 0 p0) z) z) z) (l 228 0 2) (b 234 0 (l 216 0 2) (l 234 0 2) (b 240 0 (l 222 0 2) (l 240 0 2) (b
  246 0 (w 5 p0) (l 246 0 2) (w 0 p1) z) z) z) z) (l 222 0 2) (b 228 0 (b 234 0 (l 216 0 2) (l 234 0 2) (b 240 0 (b
  246 0 (l 228 0 2) (l 246 0 2) (w 0 p2) z) (l 240 0 2) (b 246 0 (l 228 0 2) (l 246 0 2) (w 0 p3) z) z) z) (l 228 0
  2) (b 234 0 (l 216 0 2) (l 234 0 2) (b 240 0 (b 246 0 (w 4 p0) (l 246 0 2) (w 4 p3) z) (l 240 0 2) (b 246 0 (w 5
  p1) (l 246 0 2) (w 0 p4) z) z) z) z) z) (l 216 0 2) (b 222 0 (b 228 0 (b 234 0 (b 240 0 (l 222 0 2) (l 240 0 2)
  (b 246 0 (l 228 0 2) (l 246 0 2) (w 1 p0) z) z) (l 234 0 2) (b 240 0 (l 222 0 2) (l 240 0 2) (b 246 0 (l 228 0 2)
  (l 246 0 2) (w 1 p1) z) z) z) (l 228 0 2) (b 234 0 (b 240 0 (l 222 0 2) (l 240 0 2) (b 246 0 (w 1 p2) (l 246 0 2)
  (w 1 p3) z) z) (l 234 0 2) (b 240 0 (l 222 0 2) (l 240 0 2) (b 246 0 (w 5 p3) (l 246 0 2) (w 1 p4) z) z) z) z) (l
  222 0 2) (b 228 0 (b 234 0 (b 240 0 (b 246 0 (l 228 0 2) (l 246 0 2) (w 2 p0) z) (l 240 0 2) (b 246 0 (l 228 0 2)
  (l 246 0 2) (w 2 p1) z) z) (l 234 0 2) (b 240 0 (b 246 0 (l 228 0 2) (l 246 0 2) (w 2 p3) z) (l 240 0 2) (b 246 0
  (l 228 0 2) (l 246 0 2) (w 2 p4) z) z) z) (l 228 0 2) (b 234 0 (b 240 0 (b 246 0 (w 3 p0) (l 246 0 2) (w 3 p1) z)
  (l 240 0 2) (b 246 0 (w 3 p3) (l 246 0 2) (w 3 p4) z) z) (l 234 0 2) (b 240 0 (b 246 0 (w 4 p1) (l 246 0 2) (w 4
  p4) z) (l 240 0 2) (b 246 0 (w 5 p4) (l 246 0 2) (w 0 p5) z) z) z) z) z) z)

/-- Refutation of one choice for the bent shape. -/ 
def q0 : Tr :=
  (b 234 1 (b 270 1 (b 342 1 (b 414 1 (l 232 0 42) (b 12 0 (l 139 0 24) (b 12 1 (l 139 0 27) (l 12 0 2) z z) (l 139
  0 45) (l 30 0 2)) z z) (b 414 1 (b 0 0 (l 199 0 24) (l 199 0 27) (l 199 0 45) (l 18 0 2)) (b 12 0 (l 139 0 24) (b
  12 1 (l 139 0 27) (l 12 0 2) z z) (b 0 0 (l 139 0 27) (l 139 0 30) (l 139 0 48) (l 18 0 2)) (l 30 0 2)) z z) z z)
  (b 306 1 (b 414 1 (b 342 1 (b 6 0 (l 189 0 45) (l 6 0 2) (l 119 0 24) (b 6 1 (l 119 0 26) (l 24 0 2) z z)) (b 0 0
  (l 199 0 24) (l 199 0 27) (b 6 0 (l 189 0 48) (l 6 0 2) (l 119 0 25) (b 6 1 (l 119 0 27) (l 24 0 2) z z)) (l 18 0
  2)) z z) (b 12 0 (l 139 0 24) (l 139 0 27) (b 342 1 (b 6 0 (l 139 0 48) (l 6 0 2) (l 119 0 25) (b 6 1 (l 119 0
  27) (l 24 0 2) z z)) (b 0 0 (l 139 0 27) (l 139 0 30) (b 6 0 (l 139 0 51) (l 6 0 2) (l 119 0 26) (b 6 1 (l 119 0
  28) (l 24 0 2) z z)) (l 18 0 2)) z z) (l 30 0 2)) z z) (b 414 1 (b 342 1 (b 6 0 (l 189 0 45) (l 6 0 2) (b 12 0 (l
  119 0 25) (l 12 0 2) (l 119 0 54) (l 119 0 57)) (b 6 1 (b 12 0 (l 119 0 27) (l 12 0 2) (l 119 0 60) (l 119 0 63))
  (l 24 0 2) z z)) (b 0 0 (l 199 0 24) (l 199 0 27) (b 6 0 (l 189 0 48) (l 6 0 2) (b 12 0 (l 119 0 26) (l 12 0 2)
  (l 119 0 57) (l 119 0 60)) (b 6 1 (b 12 0 (l 119 0 28) (l 12 0 2) (l 119 0 63) (l 119 0 66)) (l 24 0 2) z z)) (l
  18 0 2)) z z) (b 12 0 (l 139 0 24) (l 12 0 2) (b 342 1 (b 6 0 (l 139 0 48) (l 6 0 2) (l 119 0 54) (b 6 1 (l 119 0
  60) (l 24 0 2) z z)) (b 0 0 (l 139 0 27) (l 139 0 30) (b 6 0 (l 139 0 51) (l 6 0 2) (l 119 0 57) (b 6 1 (l 119 0
  63) (l 24 0 2) z z)) (l 18 0 2)) z z) (l 30 0 2)) z z) z z) z z) (b 270 1 (b 342 1 (b 0 0 (b 414 1 (l 146 0 45)
  (b 12 0 (l 139 0 27) (b 12 1 (l 139 0 30) (l 12 0 2) z z) (l 139 0 48) (l 30 0 2)) z z) (l 0 0 2) (l 146 0 24) (l
  146 0 27)) (b 0 0 (b 414 1 (l 199 0 24) (b 12 0 (l 139 0 27) (b 12 1 (l 139 0 30) (l 12 0 2) z z) (l 139 0 27) (l
  30 0 2)) z z) (l 0 0 2) (l 146 0 24) (l 18 0 2)) z z) (b 306 1 (b 342 1 (b 378 1 (b 0 0 (b 414 1 (b 6 0 (l 146 0
  48) (l 6 0 2) (l 119 0 25) (l 119 0 27)) (b 12 0 (l 215 0 10) (l 215 0 11) (b 6 0 (l 139 0 51) (l 6 0 2) (l 119 0
  26) (l 119 0 28)) (l 30 0 2)) z z) (l 0 0 2) (l 185 0 10) (l 185 0 11)) (b 6 0 (b 0 0 (b 414 1 (l 146 0 48) (b 12
  0 (l 139 0 27) (l 139 0 30) (l 139 0 51) (l 30 0 2)) z z) (l 0 0 2) (l 146 0 27) (l 146 0 30)) (l 6 0 2) (b 0 0
  (b 414 1 (l 119 0 25) (b 12 0 (l 172 0 11) (l 172 0 12) (l 119 0 26) (l 30 0 2)) z z) (l 0 0 2) (l 185 0 11) (l
  185 0 12)) (l 24 0 2)) z z) (b 0 0 (b 414 1 (l 199 0 24) (b 12 0 (l 139 0 27) (l 139 0 30) (l 139 0 27) (l 30 0
  2)) z z) (l 0 0 2) (b 378 1 (l 130 0 11) (b 6 0 (l 146 0 27) (l 6 0 2) (l 130 0 12) (l 24 0 2)) z z) (l 18 0 2))
  z z) (b 342 1 (b 378 1 (b 0 0 (b 414 1 (b 6 0 (l 146 0 48) (l 6 0 2) (b 12 0 (l 119 0 26) (l 12 0 2) (l 119 0 54)
  (l 119 0 57)) (b 12 0 (l 119 0 28) (l 12 0 2) (l 119 0 60) (l 119 0 63))) (b 12 0 (l 215 0 10) (l 12 0 2) (b 6 0
  (l 139 0 51) (l 6 0 2) (l 119 0 54) (l 119 0 60)) (l 30 0 2)) z z) (l 0 0 2) (l 185 0 10) (l 185 0 11)) (b 6 0 (b
  0 0 (b 414 1 (l 146 0 48) (b 12 0 (l 139 0 27) (l 12 0 2) (l 139 0 51) (l 30 0 2)) z z) (l 0 0 2) (l 146 0 27) (l
  146 0 30)) (l 6 0 2) (b 0 0 (b 414 1 (b 12 0 (l 119 0 26) (l 12 0 2) (l 119 0 54) (l 119 0 57)) (b 12 0 (l 172 0
  11) (l 12 0 2) (l 119 0 54) (l 30 0 2)) z z) (l 0 0 2) (l 185 0 11) (l 185 0 12)) (l 24 0 2)) z z) (b 0 0 (b 414
  1 (l 199 0 24) (b 12 0 (l 139 0 27) (l 12 0 2) (l 139 0 27) (l 30 0 2)) z z) (l 0 0 2) (b 378 1 (l 130 0 11) (b 6
  0 (l 146 0 27) (l 6 0 2) (l 130 0 12) (l 24 0 2)) z z) (l 18 0 2)) z z) z z) z z) z z)

/-- Refutation of one choice for the bent shape. -/ 
def q1 : Tr :=
  (b 228 1 (b 336 1 (l 229 0 18) (b 264 1 (b 300 1 (b 408 1 (b 372 1 (l 242 0 42) (b 6 0 (l 96 0 24) (l 96 0 27) (l
  96 0 45) (l 24 0 2)) z z) (b 12 0 (l 139 0 24) (l 139 0 27) (b 372 1 (l 139 0 45) (b 6 0 (l 96 0 27) (l 96 0 30)
  (l 96 0 48) (l 24 0 2)) z z) (l 30 0 2)) z z) (b 408 1 (b 372 1 (b 12 0 (l 156 0 45) (l 12 0 2) (l 156 0 24) (l
  156 0 27)) (b 6 0 (l 96 0 24) (l 96 0 27) (b 12 0 (l 96 0 48) (l 12 0 2) (l 96 0 27) (l 96 0 30)) (l 24 0 2)) z
  z) (b 12 0 (l 139 0 24) (l 12 0 2) (b 372 1 (l 156 0 24) (b 6 0 (l 96 0 27) (l 96 0 30) (l 96 0 27) (l 24 0 2)) z
  z) (l 30 0 2)) z z) z z) (b 300 1 (b 408 1 (b 372 1 (l 242 0 42) (b 6 0 (l 96 0 24) (l 6 0 2) (l 96 0 45) (l 24 0
  2)) z z) (b 12 0 (l 139 0 24) (l 139 0 27) (b 372 1 (l 139 0 45) (b 6 0 (l 96 0 27) (l 6 0 2) (l 96 0 48) (l 24 0
  2)) z z) (l 30 0 2)) z z) (b 408 1 (b 372 1 (b 12 0 (l 156 0 45) (l 12 0 2) (l 156 0 24) (l 156 0 27)) (b 6 0 (l
  96 0 24) (l 6 0 2) (b 12 0 (l 96 0 48) (l 12 0 2) (l 96 0 27) (l 96 0 30)) (l 24 0 2)) z z) (b 12 0 (l 139 0 24)
  (l 12 0 2) (b 372 1 (l 156 0 24) (b 6 0 (l 96 0 27) (l 6 0 2) (l 96 0 27) (l 24 0 2)) z z) (l 30 0 2)) z z) z z)
  z z) z z) (b 264 1 (b 300 1 (b 336 1 (b 0 0 (l 73 0 21) (l 0 0 2) (l 148 0 10) (l 148 0 11)) (b 0 0 (b 408 1 (b
  372 1 (l 146 0 45) (b 6 0 (l 96 0 24) (l 96 0 27) (l 96 0 48) (l 24 0 2)) z z) (b 12 0 (l 139 0 27) (l 139 0 30)
  (b 372 1 (l 139 0 48) (b 6 0 (l 96 0 27) (l 96 0 30) (l 96 0 51) (l 24 0 2)) z z) (l 30 0 2)) z z) (l 0 0 2) (l
  148 0 11) (l 18 0 2)) z z) (b 336 1 (b 372 1 (b 0 0 (l 73 0 21) (l 0 0 2) (l 185 0 10) (l 185 0 11)) (b 408 1 (b
  6 0 (l 96 0 24) (l 96 0 27) (b 0 0 (l 73 0 21) (l 0 0 2) (l 185 0 11) (l 185 0 12)) (l 24 0 2)) (b 12 0 (l 87 0
  11) (l 12 0 2) (b 6 0 (l 96 0 27) (l 96 0 30) (l 96 0 27) (l 24 0 2)) (l 30 0 2)) z z) z z) (b 372 1 (b 0 0 (b
  408 1 (b 12 0 (l 146 0 48) (l 12 0 2) (l 156 0 24) (l 156 0 27)) (b 12 0 (l 139 0 27) (l 12 0 2) (l 156 0 24) (l
  30 0 2)) z z) (l 0 0 2) (l 130 0 11) (l 18 0 2)) (b 408 1 (b 6 0 (l 96 0 24) (l 96 0 27) (b 0 0 (b 12 0 (l 96 0
  51) (l 12 0 2) (l 96 0 27) (l 96 0 30)) (l 0 0 2) (l 130 0 12) (l 18 0 2)) (l 24 0 2)) (b 12 0 (b 0 0 (l 139 0
  27) (l 0 0 2) (l 87 0 12) (l 18 0 2)) (l 12 0 2) (b 6 0 (l 96 0 27) (l 96 0 30) (l 96 0 27) (l 24 0 2)) (l 30 0
  2)) z z) z z) z z) z z) (b 300 1 (b 336 1 (b 0 0 (l 73 0 21) (l 0 0 2) (l 148 0 10) (l 148 0 11)) (b 0 0 (b 408 1
  (b 372 1 (l 146 0 45) (b 6 0 (l 96 0 24) (l 6 0 2) (l 96 0 48) (l 24 0 2)) z z) (b 12 0 (l 139 0 27) (l 139 0 30)
  (b 372 1 (l 139 0 48) (b 6 0 (l 96 0 27) (l 6 0 2) (l 96 0 51) (l 24 0 2)) z z) (l 30 0 2)) z z) (l 0 0 2) (l 148
  0 11) (l 18 0 2)) z z) (b 336 1 (b 372 1 (b 0 0 (l 73 0 21) (l 0 0 2) (l 185 0 10) (l 185 0 11)) (b 6 0 (b 408 1
  (l 96 0 24) (b 12 0 (l 86 0 11) (l 12 0 2) (l 96 0 27) (l 30 0 2)) z z) (l 6 0 2) (b 0 0 (l 73 0 21) (l 0 0 2) (l
  185 0 11) (l 185 0 12)) (l 24 0 2)) z z) (b 372 1 (b 0 0 (b 408 1 (b 12 0 (l 146 0 48) (l 12 0 2) (l 156 0 24) (l
  156 0 27)) (b 12 0 (l 139 0 27) (l 12 0 2) (l 156 0 24) (l 30 0 2)) z z) (l 0 0 2) (l 130 0 11) (l 18 0 2)) (b 6
  0 (b 408 1 (l 96 0 24) (b 12 0 (b 0 0 (l 139 0 27) (l 0 0 2) (l 86 0 12) (l 18 0 2)) (l 12 0 2) (l 96 0 27) (l 30
  0 2)) z z) (l 6 0 2) (b 0 0 (b 408 1 (b 12 0 (l 96 0 51) (l 12 0 2) (l 96 0 27) (l 96 0 30)) (b 12 0 (l 139 0 27)
  (l 12 0 2) (l 96 0 27) (l 30 0 2)) z z) (l 0 0 2) (l 130 0 12) (l 18 0 2)) (l 24 0 2)) z z) z z) z z) z z) z z)

/-- Refutation of one choice for the bent shape. -/ 
def q2 : Tr :=
  (b 222 1 (b 294 1 (b 366 1 (l 217 0 12) (b 258 1 (b 6 0 (l 135 0 10) (l 135 0 11) (l 61 0 13) (l 24 0 2)) (b 6 0
  (l 44 0 11) (l 6 0 2) (l 61 0 13) (l 24 0 2)) z z) z z) (b 12 0 (b 366 1 (l 49 0 13) (b 258 1 (b 6 0 (l 122 0 11)
  (l 122 0 12) (l 49 0 14) (l 24 0 2)) (b 6 0 (l 44 0 12) (l 6 0 2) (l 49 0 14) (l 24 0 2)) z z) z z) (l 12 0 2) (b
  402 1 (l 49 0 10) (l 49 0 11) z z) (b 12 1 (l 49 0 11) (l 30 0 2) z z)) z z) (b 258 1 (b 330 1 (b 402 1 (l 216 0
  12) (b 12 0 (l 69 0 24) (b 12 1 (l 69 0 27) (l 12 0 2) z z) (l 67 0 13) (l 30 0 2)) z z) (b 402 1 (b 0 0 (l 199 0
  24) (l 0 0 2) (l 55 0 13) (l 18 0 2)) (b 12 0 (l 69 0 24) (b 12 1 (l 69 0 27) (l 12 0 2) z z) (b 0 0 (l 139 0 27)
  (l 0 0 2) (l 55 0 14) (l 18 0 2)) (l 30 0 2)) z z) z z) (b 294 1 (b 366 1 (b 330 1 (b 0 0 (l 37 0 13) (l 0 0 2)
  (l 185 0 10) (l 185 0 11)) (b 0 0 (l 37 0 13) (l 0 0 2) (l 130 0 11) (l 18 0 2)) z z) (b 6 0 (l 44 0 11) (l 6 0
  2) (b 330 1 (l 119 0 24) (b 0 0 (l 37 0 14) (l 0 0 2) (l 130 0 12) (l 18 0 2)) z z) (l 24 0 2)) z z) (b 330 1 (b
  6 0 (b 402 1 (l 43 0 13) (b 12 0 (l 69 0 27) (l 12 0 2) (l 43 0 14) (l 30 0 2)) z z) (l 6 0 2) (l 119 0 24) (b 6
  1 (l 119 0 27) (l 24 0 2) z z)) (b 0 0 (b 402 1 (l 199 0 24) (b 12 0 (b 366 1 (l 37 0 14) (b 6 0 (l 44 0 12) (l 6
  0 2) (l 43 0 12) (l 24 0 2)) z z) (l 12 0 2) (l 36 0 12) (l 30 0 2)) z z) (l 0 0 2) (b 366 1 (l 130 0 11) (b 6 0
  (b 402 1 (l 43 0 14) (b 12 0 (l 44 0 12) (l 12 0 2) (l 36 0 12) (l 30 0 2)) z z) (l 6 0 2) (l 130 0 12) (l 24 0
  2)) z z) (l 18 0 2)) z z) z z) z z) z z)

/-- Refutation of one choice for the bent shape. -/ 
def q3 : Tr :=
  (b 294 1 (b 402 1 (l 294 0 18) (b 258 1 (b 12 0 (l 141 0 10) (l 141 0 11) (l 66 0 21) (l 30 0 2)) (b 6 0 (b 12 0
  (l 45 0 11) (l 45 0 12) (l 66 0 21) (l 30 0 2)) (l 6 0 2) (b 330 1 (l 119 0 24) (b 0 0 (b 12 0 (l 43 0 12) (l 43
  0 13) (l 66 0 21) (l 30 0 2)) (b 0 1 (b 12 0 (l 43 0 13) (l 43 0 14) (l 66 0 21) (l 30 0 2)) (l 0 0 2) z z) (l 59
  0 27) (l 18 0 2)) z z) (b 6 1 (b 330 1 (l 119 0 27) (b 0 0 (b 12 0 (l 43 0 13) (l 43 0 14) (l 66 0 21) (l 30 0
  2)) (b 0 1 (b 12 0 (l 43 0 14) (l 43 0 15) (l 66 0 21) (l 30 0 2)) (l 0 0 2) z z) (l 59 0 30) (l 18 0 2)) z z) (l
  24 0 2) z z)) z z) z z) (b 222 1 (b 402 1 (b 12 0 (l 48 0 21) (l 12 0 2) (l 49 0 10) (l 49 0 11)) (b 12 0 (b 258
  1 (l 141 0 11) (b 366 1 (b 330 1 (l 215 0 10) (b 0 0 (b 6 0 (l 45 0 12) (l 6 0 2) (l 43 0 12) (l 43 0 13)) (b 6 0
  (l 45 0 12) (l 6 0 2) (l 43 0 13) (l 43 0 14)) (l 129 0 11) (l 18 0 2)) z z) (b 6 0 (l 44 0 12) (l 6 0 2) (b 330
  1 (l 172 0 11) (b 0 0 (l 43 0 12) (l 43 0 13) (l 129 0 12) (l 18 0 2)) z z) (l 24 0 2)) z z) z z) (l 12 0 2) (l
  49 0 11) (l 30 0 2)) z z) (b 258 1 (b 330 1 (b 0 0 (b 402 1 (l 146 0 45) (b 12 0 (l 141 0 11) (l 12 0 2) (l 36 0
  12) (l 30 0 2)) z z) (l 0 0 2) (l 146 0 24) (l 146 0 27)) (b 0 0 (b 402 1 (l 199 0 24) (b 12 0 (l 141 0 11) (l 12
  0 2) (l 36 0 12) (l 30 0 2)) z z) (l 0 0 2) (l 146 0 24) (l 18 0 2)) z z) (b 330 1 (b 6 0 (b 0 0 (b 402 1 (l 146
  0 48) (b 12 0 (l 45 0 12) (l 12 0 2) (l 36 0 12) (l 30 0 2)) z z) (l 0 0 2) (l 146 0 27) (l 146 0 30)) (l 6 0 2)
  (l 119 0 24) (b 6 1 (l 119 0 27) (l 24 0 2) z z)) (b 0 0 (b 402 1 (l 199 0 24) (b 12 0 (b 6 0 (l 45 0 12) (l 6 0
  2) (l 43 0 12) (b 6 1 (l 43 0 13) (l 24 0 2) z z)) (l 12 0 2) (l 36 0 12) (l 30 0 2)) z z) (l 0 0 2) (b 366 1 (l
  130 0 11) (b 6 0 (l 146 0 27) (l 6 0 2) (l 130 0 12) (l 24 0 2)) z z) (l 18 0 2)) z z) z z) z z) z z)

/-- Refutation of one choice for the bent shape. -/ 
def q4 : Tr :=
  (b 222 1 (b 330 1 (l 229 0 18) (b 402 1 (b 0 0 (l 55 0 10) (l 55 0 11) (l 91 0 21) (l 18 0 2)) (b 12 0 (b 258 1
  (l 69 0 42) (b 6 0 (l 69 0 45) (l 6 0 2) (b 0 0 (l 43 0 12) (l 43 0 13) (l 91 0 21) (l 18 0 2)) (b 6 1 (b 0 0 (l
  43 0 13) (l 43 0 14) (l 129 0 11) (l 18 0 2)) (l 24 0 2) z z)) z z) (b 12 1 (b 258 1 (l 141 0 11) (b 6 0 (l 45 0
  12) (l 6 0 2) (b 0 0 (l 43 0 13) (l 43 0 14) (l 165 0 12) (l 18 0 2)) (b 6 1 (b 0 0 (l 43 0 14) (l 43 0 15) (l
  129 0 12) (l 18 0 2)) (l 24 0 2) z z)) z z) (l 12 0 2) z z) (b 294 1 (l 66 0 21) (l 49 0 11) z z) (l 30 0 2)) z
  z) z z) (b 294 1 (b 402 1 (l 294 0 18) (b 330 1 (b 0 0 (l 73 0 21) (l 0 0 2) (l 148 0 10) (l 148 0 11)) (b 0 0 (b
  258 1 (l 129 0 10) (b 6 0 (l 43 0 11) (l 6 0 2) (b 12 0 (l 43 0 12) (l 43 0 13) (l 55 0 12) (l 30 0 2)) (b 6 1 (b
  12 0 (l 43 0 13) (l 43 0 14) (l 55 0 12) (l 30 0 2)) (l 24 0 2) z z)) z z) (l 0 0 2) (l 148 0 11) (l 18 0 2)) z
  z) z z) (b 258 1 (b 402 1 (b 330 1 (b 366 1 (l 275 0 42) (b 6 0 (l 96 0 24) (l 96 0 27) (l 96 0 45) (l 24 0 2)) z
  z) (b 0 0 (l 55 0 11) (l 0 0 2) (b 366 1 (l 130 0 11) (b 6 0 (l 96 0 24) (l 96 0 27) (l 130 0 12) (l 24 0 2)) z
  z) (l 18 0 2)) z z) (b 12 0 (l 141 0 11) (l 12 0 2) (b 330 1 (b 366 1 (l 197 0 10) (b 6 0 (l 96 0 27) (l 96 0 30)
  (l 64 0 11) (l 24 0 2)) z z) (b 0 0 (l 36 0 12) (l 0 0 2) (b 366 1 (l 126 0 11) (b 6 0 (l 36 0 12) (l 36 0 13) (l
  64 0 12) (l 24 0 2)) z z) (l 18 0 2)) z z) (l 30 0 2)) z z) (b 330 1 (b 366 1 (b 0 0 (l 73 0 21) (l 0 0 2) (l 185
  0 10) (l 185 0 11)) (b 6 0 (b 402 1 (l 96 0 24) (b 12 0 (l 86 0 11) (l 12 0 2) (l 96 0 27) (l 30 0 2)) z z) (l 6
  0 2) (l 119 0 24) (l 24 0 2)) z z) (b 0 0 (b 402 1 (l 55 0 11) (b 12 0 (b 6 0 (l 43 0 12) (l 6 0 2) (l 43 0 12)
  (b 6 1 (l 43 0 13) (l 24 0 2) z z)) (l 12 0 2) (l 36 0 12) (l 30 0 2)) z z) (l 0 0 2) (b 366 1 (l 130 0 11) (b 6
  0 (b 402 1 (l 96 0 24) (b 12 0 (l 44 0 12) (l 12 0 2) (l 36 0 12) (l 30 0 2)) z z) (l 6 0 2) (l 130 0 12) (l 24 0
  2)) z z) (l 18 0 2)) z z) z z) z z) z z)

/-- Refutation of one choice for the bent shape. -/ 
def q5 : Tr :=
  (b 216 1 (b 324 1 (l 229 0 18) (b 252 1 (b 0 0 (l 92 0 10) (l 92 0 11) (l 91 0 21) (l 18 0 2)) (b 396 1 (b 0 0 (l
  55 0 10) (l 55 0 11) (l 91 0 21) (l 18 0 2)) (b 288 1 (b 360 1 (b 0 0 (b 6 0 (l 43 0 11) (l 6 0 2) (b 12 0 (l 7 0
  12) (l 7 0 13) (l 6 0 11) (l 30 0 2)) (b 12 0 (l 7 0 13) (l 7 0 14) (l 18 0 11) (l 30 0 2))) (b 6 0 (l 43 0 12)
  (l 6 0 2) (b 12 0 (l 7 0 13) (l 7 0 14) (l 6 0 11) (l 30 0 2)) (b 12 0 (l 7 0 14) (l 7 0 15) (l 6 0 12) (l 30 0
  2))) (l 91 0 21) (l 18 0 2)) (b 6 0 (l 44 0 11) (l 6 0 2) (b 0 0 (b 12 0 (l 7 0 12) (l 7 0 13) (l 43 0 11) (l 30
  0 2)) (b 12 0 (l 7 0 13) (l 7 0 14) (l 43 0 11) (l 30 0 2)) (l 21 0 11) (l 18 0 2)) (l 24 0 2)) z z) (b 12 0 (b 6
  0 (l 104 0 11) (l 6 0 2) (b 0 0 (l 7 0 12) (l 7 0 13) (l 21 0 12) (l 18 0 2)) (b 6 1 (b 0 0 (l 7 0 13) (l 7 0 14)
  (l 129 0 11) (l 18 0 2)) (l 24 0 2) z z)) (l 12 0 2) (l 49 0 11) (l 30 0 2)) z z) z z) z z) z z) (b 252 1 (b 360
  1 (l 254 0 18) (b 288 1 (b 6 0 (l 135 0 10) (l 135 0 11) (l 26 0 21) (l 24 0 2)) (b 324 1 (b 396 1 (b 0 0 (l 73 0
  21) (l 0 0 2) (b 6 0 (b 12 0 (l 86 0 11) (l 12 0 2) (l 0 0 12) (l 0 0 13)) (b 12 0 (l 88 0 11) (l 12 0 2) (l 0 0
  13) (l 0 0 14)) (l 0 0 11) (l 24 0 2)) (b 6 0 (b 12 0 (l 86 0 11) (l 12 0 2) (l 0 0 13) (l 0 0 14)) (b 12 0 (l 86
  0 12) (l 12 0 2) (l 0 0 14) (l 0 0 15)) (l 0 0 12) (l 24 0 2))) (b 12 0 (l 87 0 11) (l 12 0 2) (b 0 0 (l 0 0 11)
  (l 0 0 2) (b 6 0 (l 0 0 12) (l 0 0 13) (l 64 0 11) (l 24 0 2)) (b 6 0 (l 0 0 13) (l 0 0 14) (l 64 0 11) (l 24 0
  2))) (l 30 0 2)) z z) (b 0 0 (l 1 0 11) (l 0 0 2) (b 12 0 (l 111 0 11) (l 12 0 2) (b 6 0 (l 0 0 12) (l 0 0 13) (l
  64 0 12) (l 24 0 2)) (b 12 1 (b 6 0 (l 0 0 13) (l 0 0 14) (l 0 0 11) (l 24 0 2)) (l 30 0 2) z z)) (l 18 0 2)) z
  z) z z) z z) (b 288 1 (b 396 1 (l 294 0 18) (b 324 1 (b 0 0 (l 73 0 21) (l 0 0 2) (l 148 0 10) (l 148 0 11)) (b 0
  0 (b 6 0 (l 43 0 11) (l 6 0 2) (b 12 0 (l 7 0 12) (l 7 0 13) (l 0 0 12) (l 30 0 2)) (b 6 1 (b 12 0 (l 7 0 13) (l
  7 0 14) (l 18 0 11) (l 30 0 2)) (l 24 0 2) z z)) (l 0 0 2) (l 148 0 11) (l 18 0 2)) z z) z z) (b 324 1 (b 360 1
  (b 0 0 (l 73 0 21) (l 0 0 2) (l 185 0 10) (l 185 0 11)) (b 6 0 (b 12 0 (l 86 0 11) (l 12 0 2) (b 0 0 (l 0 0 12)
  (l 0 0 2) (l 0 0 12) (l 0 0 13)) (b 12 1 (b 0 0 (l 61 0 11) (l 0 0 2) (l 0 0 13) (l 0 0 14)) (l 30 0 2) z z)) (l
  6 0 2) (l 28 0 11) (l 24 0 2)) z z) (b 0 0 (b 396 1 (l 55 0 11) (b 12 0 (b 6 0 (l 1 0 12) (l 6 0 2) (l 7 0 12) (b
  6 1 (l 7 0 13) (l 24 0 2) z z)) (l 12 0 2) (l 36 0 12) (l 30 0 2)) z z) (l 0 0 2) (b 360 1 (l 130 0 11) (b 6 0 (b
  12 0 (l 44 0 12) (l 12 0 2) (l 0 0 12) (b 12 1 (l 0 0 13) (l 30 0 2) z z)) (l 6 0 2) (l 28 0 12) (l 24 0 2)) z z)
  (l 18 0 2)) z z) z z) z z) z z)

/-- Refutation for the movers 101. -/ 
def t101 : Tr :=
  (b 216 0 (b 222 0 (b 228 0 (b 234 0 (l 216 0 2) (b 240 0 (l 222 0 2) (b 246 0 (l 228 0 2) (w 0 q0) (l 246 0 2) z)
  (l 240 0 2) z) (l 234 0 2) z) (b 234 0 (l 216 0 2) (b 240 0 (l 222 0 2) (b 246 0 (w 5 q0) (w 0 q1) (l 246 0 2) z)
  (l 240 0 2) z) (l 234 0 2) z) (l 228 0 2) z) (b 228 0 (b 234 0 (l 216 0 2) (b 240 0 (b 246 0 (l 228 0 2) (w 0 q2)
  (l 246 0 2) z) (b 246 0 (l 228 0 2) (w 0 q3) (l 246 0 2) z) (l 240 0 2) z) (l 234 0 2) z) (b 234 0 (l 216 0 2) (b
  240 0 (b 246 0 (w 4 q0) (w 4 q3) (l 246 0 2) z) (b 246 0 (w 5 q1) (w 0 q4) (l 246 0 2) z) (l 240 0 2) z) (l 234 0
  2) z) (l 228 0 2) z) (l 222 0 2) z) (b 222 0 (b 228 0 (b 234 0 (b 240 0 (l 222 0 2) (b 246 0 (l 228 0 2) (w 1 q0)
  (l 246 0 2) z) (l 240 0 2) z) (b 240 0 (l 222 0 2) (b 246 0 (l 228 0 2) (w 1 q1) (l 246 0 2) z) (l 240 0 2) z) (l
  234 0 2) z) (b 234 0 (b 240 0 (l 222 0 2) (b 246 0 (w 1 q2) (w 1 q3) (l 246 0 2) z) (l 240 0 2) z) (b 240 0 (l
  222 0 2) (b 246 0 (w 5 q3) (w 1 q4) (l 246 0 2) z) (l 240 0 2) z) (l 234 0 2) z) (l 228 0 2) z) (b 228 0 (b 234 0
  (b 240 0 (b 246 0 (l 228 0 2) (w 2 q0) (l 246 0 2) z) (b 246 0 (l 228 0 2) (w 2 q1) (l 246 0 2) z) (l 240 0 2) z)
  (b 240 0 (b 246 0 (l 228 0 2) (w 2 q3) (l 246 0 2) z) (b 246 0 (l 228 0 2) (w 2 q4) (l 246 0 2) z) (l 240 0 2) z)
  (l 234 0 2) z) (b 234 0 (b 240 0 (b 246 0 (w 3 q0) (w 3 q1) (l 246 0 2) z) (b 246 0 (w 3 q3) (w 3 q4) (l 246 0 2)
  z) (l 240 0 2) z) (b 240 0 (b 246 0 (w 4 q1) (w 4 q4) (l 246 0 2) z) (b 246 0 (w 5 q4) (w 0 q5) (l 246 0 2) z) (l
  240 0 2) z) (l 234 0 2) z) (l 228 0 2) z) (l 222 0 2) z) (l 216 0 2) z)

/-- Refutation for the movers 000. -/ 
def t000 : Tr :=
  (b 0 0 (l 199 0 9) (l 0 0 3) (l 76 0 9) (l 126 0 3))

/-- Refutation for the movers 001. -/ 
def t001 : Tr :=
  (b 216 0 (b 234 0 (l 216 0 2) (l 234 0 2) (l 234 0 2) z) (l 216 0 2) (l 216 0 2) z)

/-- Refutation for the movers 002. -/ 
def t002 : Tr :=
  (b 0 0 (l 126 0 3) (l 146 0 9) (l 0 0 3) (l 59 0 9))

/-- Refutation for the movers 010. -/ 
def t010 : Tr :=
  (b 0 0 (b 0 1 (l 0 0 4) (l 18 0 2) z z) (l 0 0 3) (b 0 1 (l 126 0 4) (l 0 0 2) z z) (l 126 0 3))

/-- Refutation for the movers 012. -/ 
def t012 : Tr :=
  (b 0 0 (b 0 1 (l 146 0 12) (l 18 0 2) z z) (l 146 0 9) (b 0 1 (l 59 0 12) (l 0 0 2) z z) (l 59 0 9))

/-- Refutation for the movers 100. -/ 
def t100 : Tr :=
  (b 0 0 (l 199 0 9) (b 0 1 (l 199 0 12) (l 0 0 2) z z) (l 76 0 9) (b 0 1 (l 76 0 12) (l 18 0 2) z z))

/-- Refutation for the movers 102. -/ 
def t102 : Tr :=
  (b 0 0 (l 126 0 3) (b 0 1 (l 126 0 4) (l 0 0 2) z z) (l 0 0 3) (b 0 1 (l 0 0 4) (l 18 0 2) z z))

/-- Refutation for the movers 110. -/ 
def t110 : Tr :=
  (b 0 0 (b 0 1 (b 0 2 (l 0 1 3) (l 0 0 3) z z) (l 18 0 2) z z) (b 0 1 (b 0 2 (l 0 1 3) (l 18 0 3) z z) (l 0 0 2) z
  z) (b 0 1 (b 0 2 (l 0 1 3) (l 18 0 3) z z) (l 0 0 2) z z) (b 0 1 (b 0 2 (l 0 1 3) (l 0 0 3) z z) (l 18 0 2) z z))

/-- Refutation for the movers 111. -/ 
def t111 : Tr :=
  (b 0 0 (b 0 1 (b 0 2 (l 0 1 3) (l 0 0 3) z z) (l 18 0 2) z z) (b 0 1 (b 0 2 (l 0 1 3) (l 18 0 3) z z) (l 0 0 2) z
  z) (b 0 1 (b 0 2 (l 0 1 3) (l 18 0 3) z z) (l 0 0 2) z z) (b 0 1 (b 0 2 (l 0 1 3) (l 0 0 3) z z) (l 18 0 2) z z))

/-- Refutation for the movers 112. -/ 
def t112 : Tr :=
  (b 0 0 (b 0 1 (b 0 2 (l 0 1 3) (l 0 0 3) z z) (l 18 0 2) z z) (b 0 1 (b 0 2 (l 0 1 3) (l 18 0 3) z z) (l 0 0 2) z
  z) (b 0 1 (b 0 2 (l 0 1 3) (l 18 0 3) z z) (l 0 0 2) z z) (b 0 1 (b 0 2 (l 0 1 3) (l 0 0 3) z z) (l 18 0 2) z z))

end Trees


theorem ok000 : chk (mo 0 0 0) Trees.t000 (fun _ => 7) = true := by decide +kernel
theorem ok001 : chk (mo 0 0 1) Trees.t001 (fun _ => 7) = true := by decide +kernel
theorem ok002 : chk (mo 0 0 2) Trees.t002 (fun _ => 7) = true := by decide +kernel
theorem ok010 : chk (mo 0 1 0) Trees.t010 (fun _ => 7) = true := by decide +kernel
theorem ok011 : chk (mo 0 1 1) Trees.t011 (fun _ => 7) = true := by decide +kernel
theorem ok012 : chk (mo 0 1 2) Trees.t012 (fun _ => 7) = true := by decide +kernel
theorem ok100 : chk (mo 1 0 0) Trees.t100 (fun _ => 7) = true := by decide +kernel
theorem ok101 : chk (mo 1 0 1) Trees.t101 (fun _ => 7) = true := by decide +kernel
theorem ok102 : chk (mo 1 0 2) Trees.t102 (fun _ => 7) = true := by decide +kernel
theorem ok110 : chk (mo 1 1 0) Trees.t110 (fun _ => 7) = true := by decide +kernel
theorem ok111 : chk (mo 1 1 1) Trees.t111 (fun _ => 7) = true := by decide +kernel
theorem ok112 : chk (mo 1 1 2) Trees.t112 (fun _ => 7) = true := by decide +kernel

/-! ### Walks: no separation, no Δ, no return -/

section Walks
variable {K : Fin 3 → ZMod 6} {w : ℕ → Fin 3 → Node}

theorem Walk.box (h : Walk rule K w) : ∃ B : ℤ, ∀ (n : ℕ) (i : Fin 3), Box (B + (n : ℤ)) (w n i) := by
  obtain ⟨B, -, hB⟩ := start_box (w 0)
  refine ⟨B, fun n => ?_⟩
  induction n with
  | zero => intro i; simpa using hB i
  | succ n ih =>
    intro i
    obtain ⟨j, d, -, -, e, -⟩ := h.step n
    rw [e]
    by_cases hi : i = j
    · subst hi
      rw [Function.update_self]
      have := (ih i).add d
      push_cast; rwa [← add_assoc]
    · rw [Function.update_of_ne hi]; exact (ih i).mono (by push_cast; omega)

/-- Two particles that do not see each other never move again, so the walk would be bounded. -/
theorem Walk.near (ho : OneEnabled rule) (h : Walk rule K w) (n : ℕ) : ¬ OneColourSchedules.Apart (w n) := by
  rintro ⟨i, j, hij, hf⟩
  have main : ∀ k, w (n + k) i = w n i ∧ w (n + k) j = w n j ∧ ∀ l, l ≠ i → l ≠ j →
      w (n + k) l = w n l ∨ Hex 3 (w (n + k) l - w n i) := by
    intro k
    induction k with
    | zero => exact ⟨rfl, rfl, fun _ _ _ => Or.inl rfl⟩
    | succ k ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      obtain ⟨m, d, g, -, e, -⟩ := h.step (n + k)
      have sees := dc_sees ho (h.inj (n + k)) (i := m) (by rw [g]; simp)
      have mi : m ≠ i := by rintro rfl; have := sees j; rw [i1, i2] at this; exact hf this
      have mj : m ≠ j := by
        rintro rfl; have := sees i; rw [i1, i2] at this
        exact hf (by simp only [Hex, Prod.fst_sub, Prod.snd_sub] at *; omega)
      rw [← add_assoc, e]
      refine ⟨by rw [Function.update_of_ne mi.symm, i1], by rw [Function.update_of_ne mj.symm, i2], fun l li lj => ?_⟩
      obtain rfl : l = m := (by decide : ∀ i j m l : Fin 3, i ≠ j → m ≠ i → m ≠ j → l ≠ i → l ≠ j → l = m)
        i j m l hij mi mj li lj
      right
      rw [Function.update_self]
      have h1 := hex_dir d
      have h2 := sees i
      rw [i1] at h2
      simp only [Hex, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at *; omega
  obtain ⟨B, hB⟩ := h.box
  obtain ⟨m, l, hm⟩ := h.unb (B + n + 3)
  by_cases hmn : m ≤ n
  · exact hm ((hB m l).mono (by omega))
  obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
  obtain ⟨i1, i2, i3⟩ := main k
  refine hm ?_
  by_cases li : l = i
  · rw [li, i1]; exact (hB n i).mono (by omega)
  by_cases lj : l = j
  · rw [lj, i2]; exact (hB n j).mono (by omega)
  rcases i3 l li lj with e | e
  · rw [e]; exact (hB n l).mono (by omega)
  · have := hB n i
    simp only [Hex, Box, Prod.fst_sub, Prod.snd_sub] at *; omega

/-- The views of all three particles are equal up to rotations. -/
def Tri (s : Fin 3 → Node) : Prop := ∀ i : Fin 3, ∃ ρ : ZMod 6, R ρ (s (i + 1) - s i) = s (i + 2) - s (i + 1) ∧
  R ρ (s (i + 2) - s i) = s i - s (i + 1)
instance (s : Fin 3 → Node) : Decidable (Tri s) := by unfold Tri; infer_instance

theorem tri_none (ho : OneEnabled rule) {s : Fin 3 → Node} (hs : Function.Injective s) (h : Tri s)
    (K : Fin 3 → ZMod 6) (i : Fin 3) : dc rule K s i = none := by
  by_contra hd
  obtain ⟨ρ, h1, h2⟩ := h i
  have e : ∀ i : Fin 3, i + 1 + 1 = i + 2 ∧ i + 1 + 2 = i := by decide
  have : dc rule (fun _ => ρ + K i) s (i + 1) ≠ none := by
    unfold dc
    rw [(e i).1, (e i).2, ← h1, ← h2, want_turn]
    unfold dc at hd
    simpa using hd
  exact (fin_ne i).1 (dc_one ho hs hd this).symm

/-- A place: `v + R r (u j)`. -/
def pl (v : Node) (r : ZMod 6) (u : Fin 3 → Node) : Fin 3 → Node := fun j => v + R r (u j)

theorem pl_sub (v : Node) (r : ZMod 6) (u : Fin 3 → Node) (i j : Fin 3) :
    pl v r u i - pl v r u j = R r (u i - u j) := by unfold pl; rw [R_sub]; abel

theorem tri_pl {u : Fin 3 → Node} (h : Tri u) (v : Node) (r : ZMod 6) : Tri (pl v r u) := fun i => by
  obtain ⟨ρ, h1, h2⟩ := h i
  refine ⟨ρ, ?_, ?_⟩ <;> rw [pl_sub, pl_sub, R_mul, add_comm, ← R_mul]
  · rw [h1]
  · rw [h2]

theorem apart_pl {u : Fin 3 → Node} (h : OneColourSchedules.Apart u) (v : Node) (r : ZMod 6) :
    OneColourSchedules.Apart (pl v r u) := by
  obtain ⟨i, j, hij, hf⟩ := h
  refine ⟨i, j, hij, fun hx => hf ?_⟩
  rw [pl_sub] at hx
  have := R_hex hx (-r)
  rwa [R_mul, neg_add_cancel, R_zero] at this

theorem perm_inv : ∀ p ∈ perms, ∃ q ∈ perms, ∀ i : Fin 3, p (q i) = i := by decide

/-- **No return**: a configuration does not come back, not even with the particles exchanged, if the exchanged particles
have equal rotations. -/
theorem Walk.no_return (ho : OneEnabled rule) (h : Walk rule K w) {m n : ℕ} (hmn : m < n) {π : Fin 3 → Fin 3}
    (hπ : π ∈ perms) (hw : ∀ i, w n i = w m (π i)) (hK : ∀ i, K i = K (π i)) : False := by
  have key : ∀ k i, w (n + k) i = w (m + k) (π i) := by
    intro k
    induction k with
    | zero => exact hw
    | succ k ih =>
      obtain ⟨i0, d, a1, -, a3, -⟩ := h.step (m + k)
      obtain ⟨j, d', b1, -, b3, -⟩ := h.step (n + k)
      obtain ⟨i1, rfl⟩ := perm_onto π hπ i0
      have e : dc rule K (w (n + k)) i1 = dc rule K (w (m + k)) (π i1) := by
        rw [← dc_perm hπ, show w (n + k) = fun j => w (m + k) (π j) from funext ih]
        exact dc_congr (hK i1) _
      obtain rfl := dc_one ho (h.inj (n + k)) (i := i1) (j := j) (K := K) (K' := K) (by rw [e, a1]; simp)
        (by rw [b1]; simp)
      have hd : d' = d := by rw [e, a1] at b1; exact (Option.some.inj b1).symm
      subst hd
      intro i
      rw [← add_assoc, ← add_assoc, a3, b3]
      by_cases hi : i = i1
      · subst hi; rw [Function.update_self, Function.update_self, ih]
      · rw [Function.update_of_ne hi, Function.update_of_ne fun e => hi (perm_inj π hπ _ _ e), ih]
  obtain ⟨B, hB⟩ := h.box
  have hB' : 0 ≤ B := by have := hB 0 0; simp only [Box] at this; omega
  have all : ∀ k i, Box (B + n) (w k i) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro i
      by_cases hk : k ≤ n
      · exact (hB k i).mono (by omega)
      · have := key (k - n) i
        rw [show n + (k - n) = k by omega] at this
        rw [this]; exact ih _ (by omega) _
  obtain ⟨k, i, hk⟩ := h.unb (B + n)
  exact hk (all k i)

end Walks

/-! ### Moves of the shapes -/

/-- The movers that are left. -/
def okm : Sh → Fin 3 → Bool
  | .A, j => decide (j ≠ 2)
  | .C, j => decide (j ≠ 2)
  | .L, j => decide (j = 1)
  | .B, _ => true

/-- The particles of the new shape, as particles of the old one. -/
def Mo.i (m : Mo) : Fin 3 → Fin 3 := ![m.i0, m.i1, m.i2]

theorem opt_lt {σ : Sh} {j : Fin 3} {v : ℕ} {m : Mo} (h : opt σ j v = some m) : v < 4 := by
  by_contra hv
  obtain ⟨u, rfl⟩ : ∃ u, v = u + 4 := ⟨v - 4, by omega⟩
  cases σ <;> fin_cases j <;> cases h

theorem opt_next {σ : Sh} {j : Fin 3} {v : ℕ} {m : Mo} (h : opt σ j v = some m) : m.i ∈ perms ∧
    ∀ l, ((m.dx, m.dy) : Node) + R (m.dr : ZMod 6) (sh m.s l) = upd (sh σ) j (m.e : ZMod 6) (m.i l) := by
  have hv := opt_lt h
  interval_cases v <;> cases σ <;> fin_cases j <;>
    first
      | (cases h; done)
      | (obtain rfl := Option.some.inj h; decide)

theorem opt_inj : ∀ (j : Fin 3), ∀ v < 4, ∀ v' < 4, ∀ σ ∈ [Sh.A, Sh.C, Sh.L, Sh.B], (opt σ j v).isSome = true →
    (opt σ j v).map (fun m => (m.e : ZMod 6)) = (opt σ j v').map (fun m => (m.e : ZMod 6)) → v = v' := by decide

theorem single_opt : ∀ (j : Fin 3), ∀ v < 4, ∀ σ ∈ [Sh.A, Sh.C, Sh.L, Sh.B], single σ j = true →
    (opt σ j v).isSome = true → v = 0 := by decide

theorem sh_all (σ : Sh) : σ ∈ [Sh.A, Sh.C, Sh.L, Sh.B] := by cases σ <;> decide

theorem opt_eq {σ : Sh} {j : Fin 3} {v v' : ℕ} {m m' : Mo} (h : opt σ j v = some m) (h' : opt σ j v' = some m')
    (e : (m.e : ZMod 6) = m'.e) : v = v' ∧ m = m' := by
  have := opt_inj j v (opt_lt h) v' (opt_lt h') σ (sh_all σ) (by rw [h]; rfl) (by rw [h, h']; simp [e])
  subst this
  exact ⟨rfl, Option.some.inj (h.symm.trans h')⟩

/-- **All moves of the movers that are left**: the target is occupied, or the group separates, or it becomes a Δ, or the
move is one of the table. The exception is a move of an end of the bent shape to a node without a neighbour. -/
theorem opt_all : ∀ σ ∈ [Sh.A, Sh.C, Sh.L, Sh.B], ∀ j : Fin 3, okm σ j = true → ∀ e : ZMod 6,
    (∃ l, sh σ l = sh σ j + dirVec e) ∨ OneColourSchedules.Apart (upd (sh σ) j e) ∨ Tri (upd (sh σ) j e) ∨
      (σ = .B ∧ j ≠ 1 ∧ e = 1) ∨ ∃ v ∈ [0, 1, 2, 3], (opt σ j v).any (fun m => decide ((m.e : ZMod 6) = e)) = true := by
  decide +kernel

/-! ### The check is sound -/

/-- The direction, relative to the shape, in which particle `j` of the shape expands, if the rotation of the shape is `ρ`
as this particle sees it. -/
def rel (rule : View 1 → Option (Fin 1) × Silbot.Action) (σ : Sh) (j : Fin 3) (ρ : ZMod 6) : Option (ZMod 6) :=
  dc rule (fun _ => -ρ) (sh σ) j

theorem ro_eq {r : ℕ} (hr : r < 6) (x y : ℤ) : ro r x y = R (r : ZMod 6) (x, y) := by
  have key : ∀ r : Fin 6, (dirVec ((r : ℕ) : ZMod 6), dirVec (((r : ℕ) : ZMod 6) + 1)) = ((ro r 1 0, ro r 0 1) : Node × Node) := by
    decide
  have h := key ⟨r, hr⟩
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  dsimp only at h1 h2
  unfold R
  rw [h1, h2]
  interval_cases r <;> simp only [ro] <;> refine Prod.ext ?_ ?_ <;> dsimp only <;> ring

/-- The state describes the configuration `u`: particle `p j` of the group is particle `j` of the shape. The number `c` is
a shift of all rotations. -/
def Cor (K : Fin 3 → ZMod 6) (c : ZMod 6) (S : St) (u : Fin 3 → Node) : Prop :=
  S.r < 6 ∧ (∀ j, pk j S.k0 S.k1 S.k2 < 6) ∧ ∃ p ∈ perms, ∀ j, u (p j) = pl (S.x, S.y) (S.r : ZMod 6) (sh S.s) j ∧
    K (p j) = (S.r : ZMod 6) - ((pk j S.k0 S.k1 S.k2 : ℕ) : ZMod 6) - c

theorem nx_eq {α : Type} (m : Mo) (S : St) (k : St → α) : nx m S k = k (nx m S id) := by
  unfold nx
  simp only [fz_eq, id]

section Sound
variable {M : Sh → Fin 3} {K : Fin 3 → ZMod 6} {w : ℕ → Fin 3 → Node} {c : ZMod 6}

/-- What the proof uses of the rule. -/
structure Movers (rule : View 1 → Option (Fin 1) × Silbot.Action) (M : Sh → Fin 3) : Prop where
  one : OneEnabled rule
  uniq : ∀ σ j ρ, rel rule σ j ρ ≠ none → j = M σ
  left : ∀ σ, okm σ (M σ) = true
  ends : ∀ j ρ, j ≠ 1 → rel rule .B j ρ ≠ some 1
  walks : ∀ s, Start s → ∀ K : Fin 3 → ZMod 6, ∃ w, w 0 = s ∧ Walk rule K w

theorem dc_pl {p : Fin 3 → Fin 3} (hp : p ∈ perms) {u : Fin 3 → Node} {v : Node} {r ρ : ZMod 6} {σ : Sh}
    (h : ∀ j, u (p j) = pl v r (sh σ) j) {j : Fin 3} (hK : K (p j) = r - ρ) :
    dc rule K u (p j) = (rel rule σ j ρ).map (r + ·) := by
  rw [← dc_perm hp, show (fun j => u (p j)) = pl v r (sh σ) from funext h]
  unfold rel dc
  rw [pl_sub, pl_sub]
  show want rule (K (p j)) _ _ = (want rule (-ρ) _ _).map _
  rw [hK, sub_eq_add_neg, want_turn]

/-- One step of a walk is a move of the table. -/
theorem cor_step (hM : Movers rule M) (hw : Walk rule K w) {S : St} {n : ℕ} (h : Cor K c S (w n)) :
    ∃ v m, opt S.s (M S.s) v = some m ∧
      rel rule S.s (M S.s) (((pk (M S.s) S.k0 S.k1 S.k2 : ℕ) : ZMod 6) + c) = some (m.e : ZMod 6) ∧
      Cor K c (nx m S id) (w (n + 1)) := by
  obtain ⟨h1, h2, p, hp, h3⟩ := h
  obtain ⟨i, d, g1, g2, g3, -⟩ := hw.step n
  obtain ⟨j, rfl⟩ := perm_onto p hp i
  have hdc := dc_pl (rule := rule) (K := K) hp (fun j => (h3 j).1) (j := j)
    (ρ := ((pk j S.k0 S.k1 S.k2 : ℕ) : ZMod 6) + c) (by rw [(h3 j).2]; ring)
  rw [g1] at hdc
  obtain ⟨e, he, hde⟩ := Option.map_eq_some_iff.1 hdc.symm
  obtain rfl := hM.uniq S.s j _ (by rw [he]; simp)
  generalize hj : M S.s = j at *
  have tgt : w n (p j) + dirVec d = ((S.x, S.y) : Node) + R (S.r : ZMod 6) (sh S.s j + dirVec e) := by
    rw [(h3 j).1, ← hde, R_add, R_dir]; unfold pl; rw [add_assoc]
  have hnew : ∀ l, w (n + 1) (p l) = pl (S.x, S.y) (S.r : ZMod 6) (upd (sh S.s) j e) l := by
    intro l
    rw [g3]
    by_cases hl : l = j
    · subst hl
      rw [Function.update_self, tgt]; unfold pl upd; rw [Function.update_self]
    · rw [Function.update_of_ne fun e => hl (perm_inj p hp _ _ e), (h3 l).1]
      unfold pl upd; rw [Function.update_of_ne hl]
  rcases opt_all S.s (sh_all _) j (hj ▸ hM.left S.s) e with ⟨l, t⟩ | t | t | ⟨t1, t2, t3⟩ | ⟨v, -, t⟩
  · refine absurd ?_ (g2 (p l))
    rw [tgt, (h3 l).1, ← t]; rfl
  · obtain ⟨a, b, hab, hf⟩ := apart_pl t (S.x, S.y) (S.r : ZMod 6)
    exact absurd ⟨p a, p b, fun e => hab (perm_inj p hp _ _ e), by rw [hnew, hnew]; exact hf⟩ (hw.near hM.one (n + 1))
  · obtain ⟨i', d', b1, -⟩ := hw.step (n + 1)
    obtain ⟨j', rfl⟩ := perm_onto p hp i'
    rw [← dc_perm hp] at b1
    have hi : Function.Injective fun j => w (n + 1) (p j) := fun a b h => perm_inj p hp _ _ (hw.inj (n + 1) h)
    rw [tri_none hM.one hi (by rw [show (fun j => w (n + 1) (p j)) = _ from funext hnew]; exact tri_pl t _ _)] at b1
    cases b1
  · rw [t1, t3] at he
    exact absurd he (hM.ends j _ t2)
  · cases ho : opt S.s j v with
    | none => rw [ho] at t; cases t
    | some m =>
      rw [ho] at t
      have t : (m.e : ZMod 6) = e := of_decide_eq_true t
      subst t
      refine ⟨v, m, ho, he, ?_⟩
      obtain ⟨hi, hg⟩ := opt_next ho
      have lt : ∀ a : ℕ, a % 6 < 6 := fun a => Nat.mod_lt _ (by decide)
      have hpk : ∀ l, pk l (nx m S id).k0 (nx m S id).k1 (nx m S id).k2 = (pk (m.i l) S.k0 S.k1 S.k2 + m.dr) % 6 := by
        intro l
        unfold nx
        simp only [fz_eq, id]
        fin_cases l <;> rfl
      have hr : (nx m S id).r = (S.r + m.dr) % 6 := by unfold nx; simp only [fz_eq, id]
      have hs : (nx m S id).s = m.s := by unfold nx; simp only [fz_eq, id]
      have hxy : (((nx m S id).x, (nx m S id).y) : Node) = (S.x, S.y) + R (S.r : ZMod 6) (m.dx, m.dy) := by
        rw [← ro_eq h1]; unfold nx; simp only [fz_eq, id]; rfl
      refine ⟨by rw [hr]; exact lt _, fun l => by rw [hpk]; exact lt _, _, perm_comp p hp m.i hi, fun l => ⟨?_, ?_⟩⟩
      · rw [hnew, hxy, hr, hs, ZMod.natCast_mod, Nat.cast_add]
        unfold pl
        rw [← hg l, R_add, R_mul, add_assoc]
      · rw [(h3 (m.i l)).2, hpk, hr, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add]; ring

/-- The entries of the table that are set are those of the rule, with all rotations shifted by `c`. -/
def Ok (rule : View 1 → Option (Fin 1) × Silbot.Action) (M : Sh → Fin 3) (c : ZMod 6) (tab : ℕ → ℕ) : Prop :=
  ∀ σ k, k < 6 → single σ (M σ) = false → ∀ m, opt σ (M σ) (lk tab σ k) = some m →
    rel rule σ (M σ) ((k : ZMod 6) + c) = some (m.e : ZMod 6)

theorem run_ok (hM : Movers rule M) (hw : Walk rule K w) {tab : ℕ → ℕ} (ht : Ok rule M c tab) :
    ∀ (N : ℕ) {S S' : St} {n : ℕ}, Cor K c S (w n) → run M tab N S = some S' → Cor K c S' (w (n + N))
  | 0, S, S', n, h, e => by cases e; exact h
  | N + 1, S, S', n, h, e => by
    obtain ⟨v, m, a1, a2, a3⟩ := cor_step hM hw h
    unfold run at e
    cases hm : mvt M tab S.s (pk (M S.s) S.k0 S.k1 S.k2) with
    | none => rw [hm] at e; cases e
    | some m' =>
      rw [hm] at e
      dsimp only at e
      rw [nx_eq] at e
      have : m' = m := by
        unfold mvt at hm
        cases hs : single S.s (M S.s) with
        | true =>
          rw [hs] at hm
          dsimp only at hm
          have := single_opt (M S.s) v (opt_lt a1) S.s (sh_all _) hs (by rw [a1]; rfl)
          rw [this, hm] at a1
          exact Option.some.inj a1
        | false =>
          rw [hs] at hm
          dsimp only at hm
          have := ht S.s _ (h.2.1 (M S.s)) hs m' hm
          rw [a2] at this
          exact (opt_eq a1 hm (Option.some.inj this)).2.symm
      subst this
      have := run_ok hM hw ht N a3 e
      rwa [add_assoc, add_comm 1 N] at this

theorem flip_flip (n : ℕ) : flip4 (flip4 n) = n := by
  rcases n with _ | _ | _ | _ | n <;> rfl

theorem lk_en (tab : ℕ → ℕ) (σ : Sh) {k : ℕ} (hk : k < 6) :
    lk tab σ k = if σ = .L ∧ 3 ≤ k then flip4 (tab (en σ k)) else tab (en σ k) := by
  cases σ
  · simp [lk, en]
  · simp [lk, en]
  · interval_cases k <;> rfl
  · simp [lk, en]

theorem lk_flip (tab : ℕ → ℕ) {k : ℕ} (hk : k < 6) : lk tab .L ((k + 3) % 6) = flip4 (lk tab .L k) := by
  interval_cases k <;> first | rfl | exact (flip_flip _).symm

/-- The straight line looks the same from both sides. -/
theorem rel_line (ρ : ZMod 6) : rel rule .L 1 (ρ + 3) = (rel rule .L 1 ρ).map (· + 3) := by
  have h : ∀ ρ, rel rule .L 1 ρ = want rule (-ρ) (1, 0) (-1, 0) := fun ρ => by
    unfold rel dc; congr 1
  have e : (-(ρ + 3) : ZMod 6) = 3 + -ρ := by
    rw [neg_add]; rw [show (-3 : ZMod 6) = 3 by decide]; ring
  have k := want_turn (rule := rule) 3 (-ρ) (-1, 0) (1, 0)
  rw [show R 3 ((-1, 0) : Node) = (1, 0) by decide, show R 3 ((1, 0) : Node) = (-1, 0) by decide] at k
  rw [h, h, e, k, want_sym]
  congr 1
  funext x
  exact add_comm _ _

theorem opt_flip {v : ℕ} {m : Mo} (h : opt .L 1 v = some m) : ∃ m', opt .L 1 (flip4 v) = some m' ∧
    (m'.e : ZMod 6) = m.e + 3 := by
  have hv := opt_lt h
  interval_cases v <;> obtain rfl := Option.some.inj h <;> exact ⟨_, rfl, rfl⟩

theorem en_eq {σ σ' : Sh} {k k' : ℕ} (hk : k < 6) (hk' : k' < 6) (h : en σ k = en σ' k') :
    σ = σ' ∧ (k = k' ∨ (σ = .L ∧ k' = (k + 3) % 6)) := by
  cases σ <;> cases σ' <;> simp only [en] at h <;> simp <;> omega

/-- Setting an entry to the value of the rule. -/
theorem Ok.set (hL : M .L = 1) {tab : ℕ → ℕ} (ht : Ok rule M c tab) {σ : Sh} {k v : ℕ} (hk : k < 6) {m : Mo}
    (hv : opt σ (M σ) v = some m) (hr : rel rule σ (M σ) ((k : ZMod 6) + c) = some (m.e : ZMod 6)) :
    Ok rule M c (st1 tab (en σ k) (if σ = .L ∧ 3 ≤ k then flip4 v else v)) := by
  generalize hu : (if σ = .L ∧ 3 ≤ k then flip4 v else v) = u
  have same1 : ∀ j, st1 tab j u j = u := fun j => by unfold st1; rw [Nat.beq_refl]
  have h0 : lk (st1 tab (en σ k) u) σ k = v := by
    rw [lk_en _ _ hk, same1, ← hu]
    split_ifs
    · exact flip_flip v
    · rfl
  intro σ' k' hk' hs m' hm'
  by_cases he : en σ k = en σ' k'
  · obtain ⟨rfl, rfl | ⟨rfl, rfl⟩⟩ := en_eq hk hk' he
    · rw [h0] at hm'
      rw [hr, Option.some.inj (hv.symm.trans hm')]
    · rw [lk_flip _ hk, h0, hL] at hm'
      rw [hL] at hv hr ⊢
      obtain ⟨m2, e1, e2⟩ := opt_flip hv
      rw [Option.some.inj (hm'.symm.trans e1), e2, ZMod.natCast_mod, Nat.cast_add,
        show ((k : ZMod 6) + ((3 : ℕ) : ZMod 6) + c) = k + c + 3 by push_cast; ring, rel_line, hr]
      rfl
  · have : lk (st1 tab (en σ k) u) σ' k' = lk tab σ' k' := by
      have hn : st1 tab (en σ k) u (en σ' k') = tab (en σ' k') := by
        unfold st1
        rw [show Nat.beq (en σ' k') (en σ k) = false from by
          cases hb : Nat.beq (en σ' k') (en σ k) with
          | false => rfl
          | true => exact absurd (Nat.eq_of_beq_eq_true hb).symm he]
      rw [lk_en _ _ hk', lk_en _ _ hk', hn]
    rw [this] at hm'
    exact ht σ' k' hk' hs m' hm'

theorem lk_sft (tab : ℕ → ℕ) (a : ℕ) (σ : Sh) {k : ℕ} (hk : k < 6) : lk (sft tab a) σ k = lk tab σ ((k + a) % 6) := by
  have e : ∀ q, q < 4 → ∀ k < 6, (6 * q + k) / 6 = q := by omega
  cases σ
  · show sft tab a k = _
    unfold sft
    rw [show k / 6 = 0 by omega]; exact fz_eq _ _
  · show sft tab a (6 + k) = _
    unfold sft
    rw [show (6 + k) / 6 = 1 by omega]
    show fz _ _ = _
    rw [fz_eq]; congr 1; omega
  · have h2 : ∀ k < 3, sft tab a (12 + k) = lk tab .L ((k + a) % 6) := fun k hk => by
      unfold sft
      rw [show (12 + k) / 6 = 2 by omega]
      show fz _ _ = _
      rw [fz_eq]; congr 1; omega
    by_cases h3 : k < 3
    · have : lk (sft tab a) .L k = sft tab a (12 + k) := by
        interval_cases k <;> rfl
      rw [this, h2 k h3]
    · have : lk (sft tab a) .L k = flip4 (sft tab a (12 + (k - 3))) := by
        interval_cases k <;> rfl
      rw [this, h2 _ (by omega), ← lk_flip _ (Nat.mod_lt _ (by decide))]
      congr 1; omega
  · show sft tab a (18 + k) = _
    unfold sft
    rw [show (18 + k) / 6 = 3 by omega]
    show fz _ _ = _
    rw [fz_eq]; congr 1; omega

theorem Ok.shift {tab : ℕ → ℕ} (ht : Ok rule M c tab) (a : ℕ) : Ok rule M (c + a) (sft tab a) := by
  intro σ k hk hs m hm
  rw [lk_sft tab a σ hk] at hm
  have := ht σ _ (Nat.mod_lt _ (by decide)) hs m hm
  rw [ZMod.natCast_mod, Nat.cast_add] at this
  rw [← this]; congr 1; ring

theorem start_mid {s : Fin 3 → Node} (h0 : Function.Injective s) (h1 : ∃ d, s 0 = s 1 + dirVec d)
    (h2 : ∃ d, s 2 = s 1 + dirVec d) (h3 : ¬ ∃ d, s 2 = s 0 + dirVec d) : Start s := by
  have m0 : s 0 ∈ Set.range s := ⟨0, rfl⟩
  have m1 : s 1 ∈ Set.range s := ⟨1, rfl⟩
  have m2 : s 2 ∈ Set.range s := ⟨2, rfl⟩
  have a0 : (induced (Set.range s)).Adj ⟨_, m1⟩ ⟨_, m0⟩ := show lattice.Adj (s 1) (s 0) from h1
  have a2 : (induced (Set.range s)).Adj ⟨_, m1⟩ ⟨_, m2⟩ := show lattice.Adj (s 1) (s 2) from h2
  refine ⟨h0, SimpleGraph.connected_iff_exists_forall_reachable _ |>.2 ⟨⟨_, m1⟩, ?_⟩, fun h => h3 (h 0 2 (by decide))⟩
  rintro ⟨_, ⟨i, rfl⟩⟩
  fin_cases i
  · exact a0.reachable
  · exact SimpleGraph.Reachable.refl _
  · exact a2.reachable

theorem start_L : Start (sh .L) := start_mid (s := sh .L) (by decide) (by decide) (by decide) (by decide)
theorem start_B : Start (sh .B) := start_mid (s := sh .B) (by decide) (by decide) (by decide) (by decide)

/-- Every start of the check is the start of a walk. -/
theorem stq_ex (hM : Movers rule M) (c : ZMod 6) (q : ℕ) : ∃ S0, (∀ k : St → Bool, stq q k = k S0) ∧
    ∃ (K : Fin 3 → ZMod 6) (w : ℕ → Fin 3 → Node), Walk rule K w ∧ Cor K c S0 (w 0) := by
  have lt : ∀ a : ℕ, a % 6 < 6 := fun a => Nat.mod_lt _ (by decide)
  have go : ∀ σ, Start (sh σ) → ∃ (K : Fin 3 → ZMod 6) (w : ℕ → Fin 3 → Node), Walk rule K w ∧
      Cor K c ⟨σ, 0, q / 36 % 6, q / 6 % 6, q % 6, 0, 0⟩ (w 0) := by
    intro σ hσ
    obtain ⟨w, h0, hw⟩ := hM.walks _ hσ fun j => ((0 : ℕ) : ZMod 6) - ((pk j (q / 36 % 6) (q / 6 % 6) (q % 6) : ℕ) : ZMod 6) - c
    refine ⟨_, w, hw, Nat.zero_lt_succ 5, fun j => ?_, ![0, 1, 2], by decide, fun j => ?_⟩
    · fin_cases j
      · exact lt _
      · exact lt _
      · exact lt _
    · have e : (![0, 1, 2] : Fin 3 → Fin 3) j = j := by fin_cases j <;> rfl
      rw [e, h0]
      refine ⟨?_, rfl⟩
      unfold pl
      rw [Nat.cast_zero, R_zero]
      exact (zero_add _).symm
  cases hb : Nat.blt q 216 with
  | true => exact ⟨_, fun k => by unfold stq; simp only [fz_eq, hb], go .L start_L⟩
  | false => exact ⟨_, fun k => by unfold stq; simp only [fz_eq, hb], go .B start_B⟩

theorem same_eq {S T : St} (h : same S T = true) : S = T := by
  unfold same at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩, f⟩, g⟩ := h
  cases S; cases T
  simp only at a b c d e f g
  rw [a, Nat.eq_of_beq_eq_true b, Nat.eq_of_beq_eq_true c, Nat.eq_of_beq_eq_true d, Nat.eq_of_beq_eq_true e, f, g]

/-- **The check is sound**: no solver with these movers has a table that is refuted. -/
theorem chk_sound (hM : Movers rule M) : ∀ (t : Tr) (tab : ℕ → ℕ) (c : ZMod 6), Ok rule M c tab →
    chk M t tab = true → False
  | .z, _, _, _, h => by cases h
  | .w a t, tab, c, ht, h => chk_sound hM t _ _ (ht.shift a) h
  | .l q m n, tab, c, ht, h => by
    obtain ⟨S0, e, K, w, hw, h0⟩ := stq_ex hM c q
    unfold chk at h
    rw [e] at h
    cases h1 : run M tab m S0 with
    | none => rw [h1] at h; cases h
    | some S =>
      rw [h1] at h
      dsimp only at h
      cases h2 : run M tab (n - m) S with
      | none => rw [h2] at h; cases h
      | some S' =>
        rw [h2] at h
        simp only [Bool.and_eq_true] at h
        obtain rfl := same_eq h.2
        have hmn : m < n := Nat.le_of_ble_eq_true h.1
        have c1 := run_ok hM hw ht m h0 h1
        have c2 := run_ok hM hw ht (n - m) c1 h2
        rw [zero_add] at c1
        rw [show 0 + m + (n - m) = n by omega] at c2
        obtain ⟨-, -, p, hp, a1⟩ := c1
        obtain ⟨-, -, p', hp', a2⟩ := c2
        obtain ⟨g, hg, hgi⟩ := perm_inv p' hp'
        refine hw.no_return hM.one hmn (perm_comp p hp g hg) (fun i => ?_) fun i => ?_
        · rw [(a1 (g i)).1, ← (a2 (g i)).1, hgi]
        · rw [(a1 (g i)).2, ← (a2 (g i)).2, hgi]
  | .b q n t0 t1 t2 t3, tab, c, ht, h => by
    obtain ⟨S0, e, K, w, hw, h0⟩ := stq_ex hM c q
    unfold chk at h
    rw [e] at h
    cases h1 : run M tab n S0 with
    | none => rw [h1] at h; cases h
    | some S =>
      rw [h1] at h
      dsimp only at h
      rw [fz_eq] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Option.isNone_iff_eq_none] at h
      obtain ⟨-, ⟨⟨g0, g1⟩, g2⟩, g3⟩ := h
      have c1 := run_ok hM hw ht n h0 h1
      obtain ⟨v, m, a1, a2, -⟩ := cor_step hM hw c1
      have hL : M .L = 1 := of_decide_eq_true (hM.left .L)
      have hset := ht.set hL (c1.2.1 (M S.s)) a1 a2
      have hu : ∃ m', opt S.s (M S.s) (if S.s = .L ∧ 3 ≤ pk (M S.s) S.k0 S.k1 S.k2 then flip4 v else v) = some m' := by
        split_ifs with hc
        · rw [hc.1, hL] at a1 ⊢
          obtain ⟨m', h, -⟩ := opt_flip a1
          exact ⟨m', h⟩
        · exact ⟨m, a1⟩
      generalize (if S.s = .L ∧ 3 ≤ pk (M S.s) S.k0 S.k1 S.k2 then flip4 v else v) = u at hset hu
      obtain ⟨m', hu⟩ := hu
      have := opt_lt hu
      interval_cases u
      · exact chk_sound hM t0 _ _ hset g0
      · exact chk_sound hM t1 _ _ hset g1
      · rcases g2 with g2 | g2
        · rw [g2] at hu; cases hu
        · exact chk_sound hM t2 _ _ hset g2
      · rcases g3 with g3 | g3
        · rw [g3] at hu; cases hu
        · exact chk_sound hM t3 _ _ hset g3

end Sound

/-! ## Rules whose isolated particles stay -/

/-- **An isolated particle stays**: if no boundary is in sight and all three particles are contracted, a particle without
a fellow on a neighbouring node does not move, whatever its rotation. -/
def AloneStays (rule : View 1 → Option (Fin 1) × Silbot.Action) : Prop :=
  ∀ (K : Fin 3 → ZMod 6) (s : Fin 3 → Node), Function.Injective s → ∀ i, (∀ j d, s j ≠ s i + dirVec d) →
    rdec rule K Un (emb (con s)) i (con s i) = .stay

theorem alone_dc (h : AloneStays rule) {K : Fin 3 → ZMod 6} {s : Fin 3 → Node} (hs : Function.Injective s)
    {i : Fin 3} (hi : ∀ j d, s j ≠ s i + dirVec d) : dc rule K s i = none := by
  have := h K s hs i hi
  rw [rdec_dc] at this
  cases hd : dc rule K s i with
  | none => rfl
  | some d => rw [hd] at this; cases this

theorem sh_inj (σ : Sh) : Function.Injective (sh σ) := by cases σ <;> decide

/-- The movers of a solver of the class are among those of the table. -/
theorem movers (ho : OneEnabled rule) (ha : AloneStays rule)
    (hW : ∀ s, Start s → ∀ K : Fin 3 → ZMod 6, ∃ w, w 0 = s ∧ Walk rule K w) : ∃ M, Movers rule M := by
  have uniq : ∀ σ i j ρ ρ', rel rule σ i ρ ≠ none → rel rule σ j ρ' ≠ none → i = j := fun σ i j ρ ρ' h h' =>
    dc_one ho (sh_inj σ) h h'
  have hA : ∀ ρ, rel rule .A 2 ρ = none := fun ρ => alone_dc ha (sh_inj .A) (by decide)
  have hC : ∀ ρ, rel rule .C 2 ρ = none := fun ρ => alone_dc ha (sh_inj .C) (by decide)
  have hL : ∀ j ρ, j ≠ 1 → rel rule .L j ρ = none := by
    have e0 : ∀ ρ, rel rule .L 0 ρ = want rule (-ρ) (1, 0) (2, 0) := fun ρ => by
      unfold rel dc; congr 1
    have e2 : ∀ ρ, rel rule .L 2 ρ = want rule (-ρ) (-2, 0) (-1, 0) := fun ρ => by
      unfold rel dc; congr 1
    have key : ∀ ρ, rel rule .L 2 (ρ - 3) = (rel rule .L 0 ρ).map (3 + ·) := fun ρ => by
      rw [e0, e2, ← want_turn, show R 3 ((1, 0) : Node) = (-1, 0) by decide,
        show R 3 ((2, 0) : Node) = (-2, 0) by decide, want_sym]
      congr 1; ring
    have h0 : ∀ ρ, rel rule .L 0 ρ = none := fun ρ => by
      by_contra h
      refine absurd (uniq .L 0 2 ρ (ρ - 3) h ?_) (by decide)
      rw [key]; simpa using h
    intro j ρ hj
    fin_cases j
    · exact h0 ρ
    · exact absurd rfl hj
    · have := key (ρ + 3)
      rw [add_sub_cancel_right, h0] at this; exact this
  have pick : ∀ σ, ∃ j, okm σ j = true ∧ ∀ i ρ, rel rule σ i ρ ≠ none → i = j := by
    intro σ
    by_cases hx : ∃ j ρ, rel rule σ j ρ ≠ none
    · obtain ⟨j, ρ, h⟩ := hx
      refine ⟨j, ?_, fun i ρ' h' => uniq σ i j ρ' ρ h' h⟩
      cases σ
      · exact decide_eq_true fun e => h (e ▸ hA ρ)
      · exact decide_eq_true fun e => h (e ▸ hC ρ)
      · by_contra hj; exact h (hL j ρ fun e => hj (decide_eq_true e))
      · rfl
    · refine ⟨1, by cases σ <;> rfl, fun i ρ h => absurd ⟨i, ρ, h⟩ hx⟩
  choose M h1 h2 using pick
  refine ⟨M, ho, h2, h1, fun j ρ hj he => ?_, hW⟩
  -- an end of the bent start would enter a new node without a neighbour
  obtain ⟨w, h0, hw⟩ := hW (sh .B) start_B fun _ => -ρ
  obtain ⟨i, d, g1, -, -, g4⟩ := hw.step 0
  rw [h0] at g1 g4
  have he' : dc rule (fun _ => -ρ) (sh .B) j = some 1 := he
  obtain rfl := dc_one ho (sh_inj .B) (i := i) (j := j) (K := fun _ => -ρ) (K' := fun _ => -ρ) (by rw [g1]; simp)
    (by rw [he']; simp)
  obtain rfl : d = 1 := by rw [he'] at g1; exact (Option.some.inj g1).symm
  have t1 : ∀ i : Fin 3, i ≠ 1 → ∀ j, sh .B j ≠ sh .B i + dirVec 1 := by decide
  have t2 : ∀ i : Fin 3, i ≠ 1 → ∀ j, j ≠ i → ∀ e, sh .B i + dirVec 1 ≠ sh .B j + dirVec e := by decide
  rcases g4 with ⟨m, hm, l, hl⟩ | ⟨-, l, hl, e, h⟩
  · obtain rfl : m = 0 := Nat.le_zero.1 hm
    rw [h0] at hl; exact t1 i hj l hl
  · exact t2 i hj l hl e h

/-- **No table is left.** -/
theorem no_movers {M : Sh → Fin 3} (hM : Movers rule M) : False := by
  have h0 : Ok rule M 0 fun _ => 7 := by
    intro σ k hk _ m hm
    have : lk (fun _ => 7) σ k = 7 := by
      cases σ <;> interval_cases k <;> rfl
    rw [this] at hm
    exact absurd (opt_lt hm) (by decide)
  have hA := of_decide_eq_true (hM.left .A)
  have hC := of_decide_eq_true (hM.left .C)
  have hL := of_decide_eq_true (hM.left .L)
  have e : M = mo (M .A) (M .C) (M .B) := by funext σ; cases σ <;> first | rfl | exact hL
  have no : ∀ t, chk (mo (M .A) (M .C) (M .B)) t (fun _ => 7) = true → False := fun t h =>
    chk_sound hM t _ 0 h0 (by rw [e]; exact h)
  generalize M .A = a at *
  generalize M .C = c at *
  generalize M .B = b at *
  have two : ∀ x : Fin 3, x ≠ 2 → x = 0 ∨ x = 1 := by decide
  have three : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases two a hA with rfl | rfl <;> rcases two c hC with rfl | rfl <;> rcases three b with rfl | rfl | rfl
  · exact no _ ok000
  · exact no _ ok001
  · exact no _ ok002
  · exact no _ ok010
  · exact no _ ok011
  · exact no _ ok012
  · exact no _ ok100
  · exact no _ ok101
  · exact no _ ok102
  · exact no _ ok110
  · exact no _ ok111
  · exact no _ ok112

/-! ## A rule of the class that uses the compass and moves -/

/-- **The rule** (ours): a particle between two contracted fellows that are next to it in its directions `0` and `3`
expands in its direction `1`. Nobody else moves. -/
def middle (v : View 1) : Option (Fin 1) × Silbot.Action :=
  (none, if v.near 0 = .contracted 0 ∧ v.near 3 = .contracted 0 then .expand 1 else .stay)

theorem middle_sees {H : Node → Prop} [DecidablePred H] {K : Fin 3 → ZMod 6} {c : Cf} {i : Fin 3}
    (h : rdec middle K H (emb c) i (c i) ≠ .stay) : ∃ a : ZMod 6,
      (∃ m, (c m).head = (c i).head + dirVec a ∧ (c m).tail = none) ∧
      ∃ m, (c m).head = (c i).head + dirVec (a + 3) ∧ (c m).tail = none := by
  have hc : ∀ u o x, rcell H (emb c) u o x = .contracted 0 → ∃ m, (c m).head = x ∧ (c m).tail = none := by
    intro u o x hx
    unfold rcell pcell at hx
    split_ifs at hx
    cases hat : (full (emb c)).at x with
    | none => rw [hat] at hx; cases hx
    | some m =>
      rw [hat] at hx
      refine ⟨m, ?_, ?_⟩
      · have := List.find?_some hat
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact this.2
      · cases ht : ((full (emb c)).shape m).tail with
        | none => exact ht
        | some y => dsimp only at hx; rw [ht] at hx; cases hx
  unfold rdec at h
  split_ifs at h with ht
  · unfold middle at h
    split_ifs at h with hs
    · have g : ∀ d : ZMod 6, (⟨K i, false⟩ : LocalOrientation).toGlobal d = K i + d := fun d => rfl
      have h1 := hc _ _ _ hs.1
      have h2 := hc _ _ _ hs.2
      rw [g] at h1 h2
      rw [add_zero] at h1
      exact ⟨K i, h1, h2⟩
    · exact absurd rfl h
  · exact absurd rfl h

theorem middle_one : OneEnabled middle := by
  intro H _ K c hinj _ _ _ hex i j hi hj
  by_contra hij
  have opp : ∀ a : ZMod 6, dirVec (a + 3) = -dirVec a := dirVec_add_three
  have nz : ∀ a : ZMod 6, dirVec a ≠ 0 := by decide
  have two : ∀ {i}, rdec middle K H (emb c) i (c i) ≠ .stay → ∃ a : ZMod 6, ∀ l, l ≠ i → (c l).tail = none ∧
      ((c l).head = (c i).head + dirVec a ∨ (c l).head = (c i).head - dirVec a) := by
    intro i h
    obtain ⟨a, ⟨m, h1, h2⟩, ⟨n, h3, h4⟩⟩ := middle_sees h
    rw [opp, ← sub_eq_add_neg] at h3
    have mi : m ≠ i := by rintro rfl; exact nz a (left_eq_add.1 h1)
    have ni : n ≠ i := by rintro rfl; exact nz a (sub_eq_self.1 h3.symm)
    have mn : m ≠ n := by
      rintro rfl
      rw [h1, sub_eq_add_neg] at h3
      exact (by decide : ∀ a : ZMod 6, dirVec a ≠ -dirVec a) a (add_left_cancel h3)
    refine ⟨a, fun l hl => ?_⟩
    rcases (by decide : ∀ i m n l : Fin 3, m ≠ i → n ≠ i → m ≠ n → l ≠ i → l = m ∨ l = n) i m n l mi ni mn hl
      with rfl | rfl
    · exact ⟨h2, Or.inl h1⟩
    · exact ⟨h4, Or.inr h3⟩
  have moves : ∀ {i j}, i ≠ j → Pend middle K H c i → Pend middle K H c j →
      rdec middle K H (emb c) i (c i) ≠ .stay := by
    intro i j hij hi hj
    rcases hi with hi | hi
    · rcases hj with hj | hj
      · exact absurd (hex i j hi hj) hij
      · obtain ⟨a, h⟩ := two hj
        exact absurd (h i hij).1 hi
    · exact hi
  obtain ⟨a, ha⟩ := two (moves hij hi hj)
  obtain ⟨b, hb⟩ := two (moves (Ne.symm hij) hj hi)
  obtain ⟨l, li, lj⟩ : ∃ l : Fin 3, l ≠ i ∧ l ≠ j := (by decide : ∀ i j : Fin 3, ∃ l, l ≠ i ∧ l ≠ j) i j
  have e1 := (ha l li).2
  have e2 := (ha j (Ne.symm hij)).2
  have e3 := (hb l lj).2
  have hne : (c l).head ≠ (c j).head := fun h => lj (hinj h)
  have far : ∀ a b : ZMod 6, dirVec a + dirVec a ≠ dirVec b ∧ dirVec a + dirVec a ≠ -dirVec b := by decide
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2
  · exact hne (by rw [e1, e2])
  · rcases e3 with e3 | e3 <;> rw [e1, e2] at e3
    · exact (far a b).1 (by linear_combination (exp := 1) e3)
    · exact (far a b).2 (by linear_combination (exp := 1) e3)
  · rcases e3 with e3 | e3 <;> rw [e1, e2] at e3
    · exact (far a b).2 (by linear_combination (exp := 1) -e3)
    · exact (far a b).1 (by linear_combination (exp := 1) -e3)
  · exact hne (by rw [e1, e2])

theorem middle_alone : AloneStays middle := by
  intro K s _ i hi
  by_contra h
  obtain ⟨a, ⟨m, h1, -⟩, -⟩ := middle_sees (c := con s) h
  exact hi m a h1

end OneColourPhased

open OneColourPhased OneColourSchedules OneColourProximity Fresh in
/-- **From atomic turns to all runs.** Let the rule have at most one enabled particle. In every run with common
chirality, where a look and its move are separate events and a decision can be stale, the configuration at each time `t` at
which all three particles are alive is one of the motion with atomic turns, `tflow`, for some order `τ` of the turns and after
at most `t` turns. Neither `Phased` nor `Silbot.Fair` is needed. The rule may use the compass. -/
theorem oneColourPhased_run (rule : View 1 → Option (Fin 1) × Silbot.Action) (ho : OneEnabled rule)
    (out : View 1 → Finset (List (ZMod 6))) (w : World) (hi : Function.Injective w.start)
    (hm : ∀ i, w.area.Has (w.start i)) (r : Silbot.Run (Fin 3)) (hr : CommonChirality r.orient) (t : ℕ)
    (ha : ∀ i, (states (alg rule out) w r t).cfg.alive i = true) :
    ∃ (τ : ℕ → Fin 3) (n : ℕ), n ≤ t ∧ (states (alg rule out) w r t).cfg.shape =
      tflow rule (fun i => (r.orient i).rot) w.area.Has τ (con w.start) n := by
  rcases atomic_run (out := out) ho hi hm hr t with ⟨τ, n, p, hn, h, -⟩ | ⟨⟨i, h⟩, -⟩
  · exact ⟨τ, n, hn, funext fun i => h.2.1 i _ rfl⟩
  · rw [ha i] at h; cases h

open OneColourPhased OneColourSchedules OneColourProximity Fresh in
/-- **`oneColourSchedules_never_enters` for the runs of `Solves`.** The rule does not use the compass and has at most one
enabled particle. The black hole has 19 hops to the boundary, and all starts are more than 16 hops away. Then in every
run with common chirality nobody ever enters the black hole: all three particles stay alive. -/
theorem oneColourPhased_never_enters (rule : View 1 → Option (Fin 1) × Silbot.Action) (hf : Free rule)
    (ho : OneEnabled rule) (out : View 1 → Finset (List (ZMod 6))) (w : World)
    (hx : ∀ y, OneColourFixed.Hex 19 y → w.area.Has (w.hole + y)) (hi : Function.Injective w.start)
    (hm : ∀ i, w.area.Has (w.start i)) (hfar : ∀ i, ¬ OneColourFixed.Hex 16 (w.start i - w.hole))
    (r : Silbot.Run (Fin 3)) (hr : CommonChirality r.orient) (t : ℕ) (i : Fin 3) :
    (states (alg rule out) w r t).cfg.alive i = true ∧ ((states (alg rule out) w r t).cfg.shape i).head ≠ w.hole := by
  have h0 := fun τ n i => oneColourSchedules_never_enters rule hf ho w.area.Has hx hi hm hfar
    (fun i => (r.orient i).rot) τ n i
  rcases atomic_run (out := out) ho hi hm hr t with ⟨τ, n, p, hn, h, -⟩ | ⟨-, τ, n, j, h⟩
  · exact ⟨h.1 i, by rw [h.2.1 i _ rfl]; exact h0 τ n i⟩
  · exact absurd h (h0 τ n j)

open OneColourPhased OneColourSchedules OneColourProximity Fresh in
/-- **No run is ever solved.** With two more hops on both sides, nobody comes within two hops of the black hole, so no
time of any run with common chirality meets the proximity goal, whatever the schedule. -/
theorem oneColourPhased_never_solved (rule : View 1 → Option (Fin 1) × Silbot.Action) (hf : Free rule)
    (ho : OneEnabled rule) (out : View 1 → Finset (List (ZMod 6))) (w : World)
    (hx : ∀ y, OneColourFixed.Hex 21 y → w.area.Has (w.hole + y)) (hi : Function.Injective w.start)
    (hm : ∀ i, w.area.Has (w.start i)) (hfar : ∀ i, ¬ OneColourFixed.Hex 18 (w.start i - w.hole))
    (r : Silbot.Run (Fin 3)) (hr : CommonChirality r.orient) (t : ℕ) :
    ¬ SolvedFrom .proximity (alg rule out) w r t := by
  rintro ⟨-, -, hg⟩
  have h1 := oneColourPhased_never_enters rule hf ho out w
    (fun y hy => hx y (by simp only [OneColourFixed.Hex] at *; omega)) hi hm
    (fun i h => hfar i (by simp only [OneColourFixed.Hex] at *; omega)) r hr t
  obtain ⟨τ, n, -, e⟩ := oneColourPhased_run rule ho out w hi hm r hr t fun i => (h1 i).1
  have h2 := hg 0 (h1 0).1
  have h3 := box_of_inN2 (h2.2 _ h2.1).1
  have h4 := (h2.2 _ h2.1).1
  have near : OneColourFixed.Hex 2 (((states (alg rule out) w r t).cfg.shape 0).head - w.hole) := by
    obtain ⟨-, d, h | ⟨f, h⟩⟩ := h4
    · have := hex_dir d
      rw [h]; simp only [OneColourFixed.Hex, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at *; omega
    · have := hex_dir d
      have := hex_dir f
      rw [h]; simp only [OneColourFixed.Hex, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at *; omega
  rw [e] at near
  refine oneColourSchedules_never_enters rule hf ho w.area.Has
    (x := (tflow rule (fun i => (r.orient i).rot) w.area.Has τ (con w.start) n 0).head) (fun y hy => ?_) hi hm
    (fun i h => hfar i ?_) (fun i => (r.orient i).rot) τ n 0 rfl
  · rw [show ∀ a : Node, a + y = w.hole + (a - w.hole + y) by intro a; abel]
    refine hx _ ?_
    simp only [OneColourFixed.Hex, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at *; omega
  · simp only [OneColourFixed.Hex, Prod.fst_sub, Prod.snd_sub] at *; omega

open OneColourPhased OneColourSchedules OneColourProximity Fresh in
/-- **[DiLuna2026Proximity] Corollary 2, second half, for one class of rules with compass.** Let the rule have at most one
enabled particle (`OneEnabled`), and let a particle without a neighbouring fellow stay when no boundary is in sight
(`AloneStays`). The rule may use the compass, and nothing is assumed about what it does at the boundary. Then for every output
rule there is an admitted instance that it does not solve for the proximity goal. -/
theorem oneColourPhased_alone_fails (rule : View 1 → Option (Fin 1) × Silbot.Action) (ho : OneEnabled rule)
    (ha : AloneStays rule) (out : View 1 → Finset (List (ZMod 6))) :
    ∃ w : World, w.Admitted ∧ ¬ Solves .proximity (alg rule out) w := by
  by_contra h
  have hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w := fun w hw => by
    by_contra hs; exact h ⟨w, hw, hs⟩
  obtain ⟨M, hM⟩ := movers ho ha fun s hs K => walk_of ho hsol hs K
  exact no_movers hM

open OneColourPhased OneColourSchedules OneColourProximity OneColourSide Fresh in
/-- **The class has a rule that uses the compass and moves**: `middle`. On the straight line the particle in the middle
enters another node for another rotation. -/
theorem oneColourPhased_class_moves : OneEnabled middle ∧ AloneStays middle ∧ ¬ Free middle ∧
    (rflow middle (fun _ => 0) Un (con ![(-1, 0), (0, 0), (1, 0)]) 5 1).head = (0, 1) ∧
    (rflow middle (fun _ => 3) Un (con ![(-1, 0), (0, 0), (1, 0)]) 5 1).head = (0, -1) := by
  refine ⟨middle_one, middle_alone, fun h => ?_, by decide +kernel, by decide +kernel⟩
  exact absurd (h Un (emb (con ![(-1, 0), (0, 0), (1, 0)])) 1 ⟨(0, 0), none⟩ (fun _ => 0) (fun _ => 3))
    (by decide +kernel)

end MobilityMatters.Survey.BlackHoleSearchAmoebots

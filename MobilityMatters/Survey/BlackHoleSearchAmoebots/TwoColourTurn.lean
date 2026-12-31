module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourWalkers

@[expose] public section

/-!
# Two colours and the exact goal: starts, and two row ends that are half-turns of each other

Hub task #7395 (continues #7388). Model: `ParticleModel.lean`, unchanged, with its declared restrictions
(three particles, no Δ start, "exact" means that every survivor names the black hole), and rotations fixed
for the run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages.
`Walks P` (`TwoColourExact.lean`): a particle that sees nobody and no boundary expands.
*Idle*: the particle stays and keeps its colour. *Enabled*: not idle.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| Theorem 4 for walkers | `twoColourExact_left_walk` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| not in the source: from a straight start with the ends in opposite frames the middle particle expands first | `twoColourTurn_start` | PROVED (CONDITIONAL: `P` solves the three worlds `lineW d (spot m)`; the ends have opposite frames; in the row, for each colour of the middle particle, at most one of the two ends is enabled). All colours, walkers and stayers |
| not in the source: this first move is a push toward an occupied node | `twoColourTurn_push` | PROVED (CONDITIONAL: `Walks P`; `P` solves every admitted world; frames and ends as above) |
| not in the source: a rule that solves one straight start without this push | `twoColourTurn_relay` | PROVED: for `relay` on `lane d` the middle particle stays, and both ends are enabled once it has colour 1 |
| not in the source: at the row ends `endR` and `endL` a particle must use its compass | `twoColourTurn_compass` | PROVED for every algorithm, all colours, frames and schedules (CONDITIONAL: from both ends the trio leaves the rows 2 and 3 upward, `LeavesUp`; the holes are half-turns of each other) |
| not in the source: the clash of the two row ends | `twoColourTurn_half_fails` | PROVED for a named class: rules whose decisions are the same in opposite frames |
| the two hypotheses `LeavesUp` can hold together | `twoColourTurn_climber` | PROVED, for a rule that uses the compass |
| a two-colour rule that solves every admitted world | - | NOT STATED; no such rule was found |

**No survey row is proved here**: `obligation_lb_DiLuna2026Proximity_exact_1` needs `thm4`.

## The start

The half-turn about the middle particle exchanges the ends, so in opposite frames both ends are idle or
both are enabled (`idle_ends`). If at most one of them is enabled, both are idle, whatever the colour of
the middle particle. The middle particle does not see its own colour, so if its first decision is to stay,
it repeats this decision for ever. Then nobody moves and at most two configurations occur, but there are
three places for the hole. So the middle particle expands. For a walker the node is not free, by
`twoColourWalkers_hasty_fails`. This settles the hand argument of #7388 for rules that enable one particle
at a time. Without the condition on the ends the argument does not apply: `relay` recolours the middle
particle and then enables both ends. `relay` solves these six worlds only, so whether an algorithm that
solves every world can avoid the push is open. An exact-goal version of `solves_of_hitsT` (#7379) for
walkers that enable one particle at a time therefore needs pushes.

## The two row ends

`endR`: the leader at `(2,2)`, the others at `(2,3)` and `(3,2)`, in the area with the side `x + y ≤ 5`.
`endL`: the leader at `(3,3)`, the others on the same two nodes, in the area with the side `x + y ≥ 5`. The
half-turn `x ↦ (5,5) - x` takes one to the other, with the area. As long as nobody tells its frame from the
opposite one, the two runs stay half-turns of each other (`go_half`): one trio goes up when the other goes
down. `LeavesUp` asks that the first exit from the two rows is upward; a rule that first goes back down and
then up is not covered. That a sweep reaches these two states was seen in the search only.

## The search (a guide, not a proof; no certificate was checked)

Programs `r5.cpp`, `r6.cpp`, `r7.cpp` in ownscratch/lane7/7395, about 13 CPU-minutes. Class as in #7388:
one leader of colour 1, two followers of colour 0 that do not use the compass, one particle enabled at a
time, each entry into a node not known to be visited named by the two others; 18 areas with extents 5 and 6.
* Pairs of gaits 17-81 and 8-87, with the half-turn assumption: the two row ends that clash are `endR` and
  `endL`, and other pairs of this kind.
* Without the assumption (the leader keeps its full compass, the followers do not): for 17-81 no two row
  ends clash with turns of at most 8 moves; for 8-87 and 22-72 some do at 8 moves, none at 10 moves.
* All row ends of the upward sweep and the turn into the downward sweep, without the assumption: of the 74
  compatible pairs 8 had a row end without a usable turn or with too many nodes left, and 66 were searched
  with 3 seconds each: 34 were exhausted within the chosen length and slack, 32 ran out of time,
  none was solved. The best partial result has 122 of 184 row ends (22-72, turns of at most 10 moves).
* At the start of each new row the search checks that no node of the rows swept so far is left behind.
* Not covered: the row ends of the downward sweep, a way back along a wall, starts, other extents, gaits
  with more than five moves, pushes, several particles enabled at a time.
This is no evidence for Theorem 4.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter TwoColourExact TwoColourWalkers

namespace TwoColourTurn

/-! ## A straight start whose ends have opposite frames -/

/-- A straight start along direction `d` in the centre of the rhombus with 25 nodes on each side. -/
def lineW (d : ZMod 6) (b : Node) : World := ⟨Fresh.field, b, ![-dirVec d, 0, dirVec d]⟩

/-- The three particles in a line, contracted; the ends have colour 0 and the middle one has colour `c`. -/
def row {n : ℕ} (d : ZMod 6) (c : Fin (n + 1)) : Config (n + 1) :=
  ⟨![⟨-dirVec d, none⟩, ⟨0, none⟩, ⟨dirVec d, none⟩], ![0, c, 0], fun _ => true⟩

/-- **Particle `i` is idle**: it stays and keeps its colour. Otherwise it is *enabled*. -/
def Idle (P : Algo) (A : Area) (s : Config (P.extra + 1)) (i : Fin 3) (o : LocalOrientation) : Prop :=
  (decision P A s i o).2 = .stay ∧ (decision P A s i o).1.getD (s.colour i) = s.colour i

instance (P : Algo) (A : Area) (s : Config (P.extra + 1)) (i : Fin 3) (o : LocalOrientation) :
    Decidable (Idle P A s i o) := by unfold Idle; infer_instance

theorem three (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide

theorem lineW_admitted (d : ZMod 6) {b : Node} (hb : Fresh.field.Has b) (h0 : b ≠ 0)
    (h1 : b ≠ -dirVec d) (h2 : b ≠ dirVec d) : (lineW d b).Admitted := by
  refine ⟨field_proper, hb, ?_, fun i => ?_, ?_, star_connected ⟨d + 3, ?_⟩ ⟨d, ?_⟩, fun h => ?_⟩
  · change ∀ i, Fresh.field.Has ((![-dirVec d, 0, dirVec d] : Fin 3 → Node) i)
    clear * -
    revert d; decide
  · obtain rfl | rfl | rfl := three i
    · exact h1.symm
    · exact h0.symm
    · exact h2.symm
  · change Function.Injective (![-dirVec d, 0, dirVec d] : Fin 3 → Node)
    clear * -
    revert d; decide
  · change -dirVec d = 0 + dirVec (d + 3)
    clear * -
    revert d; decide
  · change dirVec d = 0 + dirVec d
    rw [zero_add]
  · obtain ⟨e, he⟩ := h 0 2 (by decide)
    change dirVec d = -dirVec d + dirVec e at he
    clear * - he
    revert d e; decide

theorem initial_row (P : Algo) (d : ZMod 6) (b : Node) : (initial P (lineW d b)).cfg = row d 0 := by
  change Config.mk _ _ _ = Config.mk _ _ _
  simp only [Config.mk.injEq, and_true]
  constructor <;> funext i <;> obtain rfl | rfl | rfl := three i <;> rfl

theorem row_sound {n : ℕ} (d : ZMod 6) (c : Fin (n + 1)) : Sound (row d c) := by
  refine ⟨fun i j _ _ h => ?_, fun i w h => ?_⟩
  · have key : ∀ (d : ZMod 6) (i j : Fin 3), ((![⟨-dirVec d, none⟩, ⟨0, none⟩, ⟨dirVec d, none⟩] :
        Fin 3 → Silbot.Shape) i).head = ((![⟨-dirVec d, none⟩, ⟨0, none⟩, ⟨dirVec d, none⟩] :
        Fin 3 → Silbot.Shape) j).head → i = j := by decide
    exact key d i j h
  · obtain rfl | rfl | rfl := three i <;> exact nomatch h

/-- The half-turn about the middle particle exchanges the two ends. -/
theorem row_half {n : ℕ} (d : ZMod 6) (c : Fin (n + 1)) : TwinC (halfTurn 0 0 2) (row d c) (row d c) := by
  intro i
  refine ⟨rfl, fun _ => ?_⟩
  obtain rfl | rfl | rfl := three i
  · exact ⟨by simp [row, halfTurn, Motion.sh], by simp [row, halfTurn]⟩
  · have : (halfTurn 0 0 2).π 1 = 1 := by decide
    rw [this]
    exact ⟨by simp [row, halfTurn, Motion.sh], rfl⟩
  · exact ⟨by simp [row, halfTurn, Motion.sh], by simp [row, halfTurn]⟩

/-- In opposite frames the two ends are idle together. -/
theorem idle_ends (P : Algo) (d : ZMod 6) (c : Fin (P.extra + 1)) (ρ : ZMod 6) :
    Idle P Fresh.field (row d c) 2 ⟨ρ + 3, false⟩ ↔ Idle P Fresh.field (row d c) 0 ⟨ρ, false⟩ := by
  have hA : ∀ x, Fresh.field.Has ((halfTurn 0 0 2).T x) ↔ Fresh.field.Has x := by
    intro x
    change Fresh.field.Has (0 - x) ↔ _
    simp only [Area.Has, Fresh.field, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]
    omega
  have h := decision_twin hA (row_sound d c) (row_sound d c) (row_half d c) (P := P) (i := 0) rfl ρ
  have e : (halfTurn 0 0 2).π 0 = 2 := by decide
  rw [e] at h
  change decision P Fresh.field (row d c) 2 ⟨ρ + 3, false⟩ = _ at h
  unfold Idle
  rw [h]
  refine and_congr ?_ Iff.rfl
  cases (decision P Fresh.field (row d c) 0 ⟨ρ, false⟩).2 with
  | stay => exact Iff.rfl
  | toward x => exact ⟨nofun, nofun⟩

/-- The middle particle does not see its own colour. -/
theorem middle_blind (P : Algo) (d : ZMod 6) (c : Fin (P.extra + 1)) (o : LocalOrientation) :
    decision P Fresh.field (row d c) 1 o = decision P Fresh.field (row d 0) 1 o := by
  have hc : ∀ x, cell Fresh.field (row d c) 0 o x = cell Fresh.field (row d (0 : Fin (P.extra + 1))) 0 o x := by
    intro x
    unfold cell
    by_cases h1 : Fresh.field.Has x
    swap
    · simp only [h1, not_false_eq_true, ↓reduceIte]
    by_cases h2 : x = 0
    · simp only [h2, ↓reduceIte]
    simp only [h1, h2, not_true_eq_false, ↓reduceIte]
    change (match (row d (0 : Fin (P.extra + 1))).at x with | none => _ | some j => _) = _
    cases h : (row d (0 : Fin (P.extra + 1))).at x with
    | none => rfl
    | some j =>
      obtain rfl | rfl | rfl := three j
      · rfl
      · have := List.find?_some h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        exact absurd this.2.symm h2
      · rfl
  have hl : look Fresh.field (row d c) 1 o = look Fresh.field (row d 0) 1 o := by
    unfold look
    simp only [View.mk.injEq]
    exact ⟨funext fun _ => hc _, funext fun _ => funext fun _ => hc _, rfl⟩
  unfold decision
  rw [hl]
  rfl

/-- A particle of the row that stays, away from the hole, only changes its colour. -/
theorem act_row {n : ℕ} (d : ZMod 6) (c : Fin (n + 1)) {b : Node} (i : Fin 3)
    (hb : ((row d c).shape i).head ≠ b) {a : Decided (n + 1)} (ha : a.2 = .stay) :
    actS (row d c) b i a = ⟨(row d c).shape, Function.update (row d c).colour i
      (a.1.getD ((row d c).colour i)), (row d c).alive⟩ := by
  have hm : mvS (row d c) i a.2 = (row d c).shape i := by
    rw [ha]
    obtain rfl | rfl | rfl := three i <;> rfl
  simp only [actS, hm, Function.update_eq_self, Config.mk.injEq, true_and]
  have : decide (((row d c).shape i).head ≠ b) = (row d c).alive i := decide_eq_true hb
  rw [this, Function.update_eq_self]

/-- What is known of a state when the ends are idle and the middle particle only recolours. -/
structure Still (P : Algo) (d : ZMod 6) (x : Option (Fin (P.extra + 1))) (s : State (P.extra + 1)) : Prop where
  cfg : s.cfg = row d 0 ∨ s.cfg = row d (x.getD 0)
  ends : ∀ i, i ≠ 1 → ∀ a, s.pending i = some a → a.2 = .stay ∧ a.1.getD 0 = 0
  mid : ∀ a, s.pending 1 = some a → a = (x, .stay)

theorem Still.step {P : Algo} {d : ZMod 6} {x : Option (Fin (P.extra + 1))} {b : Node}
    (hb : ∀ i, ((row d (0 : Fin 1)).shape i).head ≠ b) {o : Fin 3 → LocalOrientation}
    (h0 : ∀ c, Idle P Fresh.field (row d c) 0 (o 0)) (h2 : ∀ c, Idle P Fresh.field (row d c) 2 (o 2))
    (h1 : decision P Fresh.field (row d 0) 1 (o 1) = (x, .stay)) {s : State (P.extra + 1)}
    (h : Still P d x s) (e : Silbot.Event (Fin 3)) : Still P d x (stepS P (lineW d b) o s e) := by
  obtain ⟨C, pend⟩ := s
  obtain ⟨hc, he, hm⟩ := h
  simp only at hc he hm
  obtain ⟨c, rfl, hx⟩ : ∃ c, C = row d c ∧ (c = 0 ∨ c = x.getD 0) :=
    hc.elim (fun h => ⟨_, h, Or.inl rfl⟩) fun h => ⟨_, h, Or.inr rfl⟩
  cases e with
  | idle => exact ⟨hc, he, hm⟩
  | look i =>
    simp only [stepS]
    split_ifs
    swap
    · exact ⟨hc, he, hm⟩
    refine ⟨hc, fun j hj a ha => ?_, fun a ha => ?_⟩
    · by_cases hij : j = i
      · subst hij
        simp only [Function.update_self, Option.some.injEq] at ha
        rw [← ha]
        obtain rfl | rfl | rfl := three j
        · exact h0 c
        · exact absurd rfl hj
        · exact h2 c
      · exact he j hj a (by simpa only [Function.update_of_ne hij] using ha)
    · by_cases hij : (1 : Fin 3) = i
      · subst hij
        simp only [Function.update_self, Option.some.injEq] at ha
        rw [← ha, ← h1, ← middle_blind P d c]
        rfl
      · exact hm a (by simpa only [Function.update_of_ne hij] using ha)
  | move i =>
    simp only [stepS]
    split_ifs
    swap
    · exact ⟨hc, he, hm⟩
    cases hp : pend i with
    | none => exact ⟨hc, he, hm⟩
    | some a =>
      have hs : a.2 = .stay := by
        by_cases hi : i = 1
        · subst hi; rw [hm a hp]
        · exact (he i hi a hp).1
      have hh : ((row d c).shape i).head ≠ b := hb i
      refine ⟨?_, fun j hj a' ha => ?_, fun a' ha => ?_⟩
      · change actS (row d c) b i a = _ ∨ actS (row d c) b i a = _
        rw [act_row d c i hh hs]
        by_cases hi : i = 1
        · subst hi
          obtain rfl := hm a hp
          right
          simp only [row, Config.mk.injEq, and_true, true_and]
          funext j
          obtain rfl | rfl | rfl := three j
          · rfl
          · change x.getD c = x.getD 0
            cases x with
            | some y => rfl
            | none => exact hx.elim id id
          · rfl
        · have h3 := (he i hi a hp).2
          have hk : (row d c).colour i = 0 := by
            obtain rfl | rfl | rfl := three i
            · rfl
            · exact absurd rfl hi
            · rfl
          have hu : Function.update (row d c).colour i 0 = (row d c).colour := by
            funext j
            by_cases hj : j = i
            · subst hj; rw [Function.update_self, hk]
            · rw [Function.update_of_ne hj]
          rw [hk, h3, hu]
          exact hc
      · by_cases hij : j = i
        · subst hij; simp at ha
        · exact he j hj a' (by simpa only [Function.update_of_ne hij] using ha)
      · by_cases hij : (1 : Fin 3) = i
        · subst hij; simp at ha
        · exact hm a' (by simpa only [Function.update_of_ne hij] using ha)

/-- Three nodes for the hole, far from the boundary and from the start. -/
def spot : Fin 3 → Node := ![(0, 5), (0, 6), (0, 7)]

theorem spot_free : ∀ (d : ZMod 6) (m i : Fin 3), ((row d (0 : Fin 1)).shape i).head ≠ spot m := by decide

theorem spot_admitted (d : ZMod 6) (m : Fin 3) : (lineW d (spot m)).Admitted := by
  refine lineW_admitted d ?_ (spot_free d m 1).symm (spot_free d m 0).symm (spot_free d m 2).symm
  revert m; decide

end TwoColourTurn

open TwoColourTurn

/-- **A straight start with its ends in opposite frames.** Let `P` solve the three worlds `lineW d (spot m)`.
If in the row, for each colour of the middle particle, at most one of the two ends is enabled, then the
first decision of the middle particle is to expand. Every number of colours; walkers and stayers. -/
theorem twoColourTurn_start (P : Algo) (d : ZMod 6) (hS : ∀ m, Solves .exact P (lineW d (spot m)))
    {o : Fin 3 → LocalOrientation} (ho : CommonChirality o) (hopp : (o 2).rot = (o 0).rot + 3)
    (one : ∀ c, Idle P Fresh.field (row d c) 0 (o 0) ∨ Idle P Fresh.field (row d c) 2 (o 2)) :
    ∃ x, (decision P Fresh.field (row d 0) 1 (o 1)).2 = .toward x := by
  have e2 : o 2 = ⟨(o 0).rot + 3, false⟩ := by rw [← hopp]; exact oriented (ho 2)
  have e0 := oriented (ho 0)
  have i0 : ∀ c, Idle P Fresh.field (row d c) 0 (o 0) := fun c =>
    (one c).elim id fun h => by rw [e2, idle_ends] at h; rw [e0]; exact h
  have i2 : ∀ c, Idle P Fresh.field (row d c) 2 (o 2) := fun c => by
    rw [e2, idle_ends, ← e0]; exact i0 c
  cases h : (decision P Fresh.field (row d 0) 1 (o 1)).2 with
  | toward x => exact ⟨x, rfl⟩
  | stay =>
    exfalso
    obtain ⟨x, hx⟩ : ∃ x, decision P Fresh.field (row d 0) 1 (o 1) = (x, .stay) := ⟨_, Prod.ext rfl h⟩
    have key : ∀ m, candidates P Fresh.field (row d 0) 0 (o 0) = {spot m} ∨
        candidates P Fresh.field (row d (x.getD 0)) 0 (o 0) = {spot m} := by
      intro m
      let p : ℕ → Fin 3 := fun n => ⟨n % 3, Nat.mod_lt _ (by decide)⟩
      have hr : Admissible P (lineW d (spot m)) (turns p o) := by
        refine turns_admissible P _ ho fun i n => ⟨3 * n + i.val, by omega, ?_⟩
        have := i.isLt
        exact Fin.ext (by simp only [p]; omega)
      have inv : ∀ t, Still P d x (states P (lineW d (spot m)) (turns p o) t) := by
        intro t
        induction t with
        | zero => exact ⟨Or.inl (initial_row P d _), (fun _ _ _ h => nomatch h), (fun _ h => nomatch h)⟩
        | succ t ih => rw [states_succ]; exact ih.step (spot_free d m) i0 i2 hx _
      obtain ⟨t, -, -, ht⟩ := hS m _ hr
      have hg := ht 0
      rcases (inv t).cfg with hc | hc <;> rw [hc] at hg
      · exact Or.inl (hg rfl)
      · exact Or.inr (hg rfl)
    have inj : ∀ m m', m ≠ m' → ({spot m} : Finset Node) ≠ {spot m'} := by decide
    rcases key 0 with h0 | h0 <;> rcases key 1 with h1 | h1 <;> rcases key 2 with h2 | h2
    all_goals first
      | exact inj 0 1 (by decide) (h0.symm.trans h1)
      | exact inj 0 2 (by decide) (h0.symm.trans h2)
      | exact inj 1 2 (by decide) (h1.symm.trans h2)

/-- **The first move from such a start is a push, for walkers.** If `P` walks and solves every admitted
world, and at most one of the two ends is enabled (as above), then the middle particle decides to expand
toward one of the two ends, a node that is occupied. -/
theorem twoColourTurn_push (P : Algo) (hW : Walks P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (d : ZMod 6) {o : Fin 3 → LocalOrientation} (ho : CommonChirality o)
    (hopp : (o 2).rot = (o 0).rot + 3)
    (one : ∀ c, Idle P Fresh.field (row d c) 0 (o 0) ∨ Idle P Fresh.field (row d c) 2 (o 2)) :
    (decision P Fresh.field (row d 0) 1 (o 1)).2 = .toward (-dirVec d) ∨
      (decision P Fresh.field (row d 0) 1 (o 1)).2 = .toward (dirVec d) := by
  obtain ⟨x, hx⟩ := twoColourTurn_start P d (fun m => hS _ (spot_admitted d m)) ho hopp one
  by_cases hf : ∀ j, x ≠ (lineW d (spot 0)).start j
  · have hH : Hasty P := by
      refine ⟨lineW d (spot 0), 1, (o 1).rot, x, spot_admitted d 0, fun v hv => ?_, ?_, hf⟩
      · apply Fresh.Box.has
        change Fresh.Box 12 (0 + v)
        rw [zero_add]
        exact hv.mono (by norm_num)
      · rw [initial_row, ← oriented (ho 1)]; exact hx
    obtain ⟨w, hw, hn⟩ := twoColourWalkers_hasty_fails P hW hH
    exact absurd (hS w hw) hn
  · push Not at hf
    obtain ⟨j, hj⟩ := hf
    obtain rfl | rfl | rfl := three j
    · left; rw [hx, hj]; rfl
    · obtain ⟨e, he⟩ := toward_next hx
      rw [hj] at he
      change (0 : Node) = 0 + dirVec e at he
      rw [zero_add] at he
      exact absurd he.symm (Fresh.dirVec_ne e)
    · right; rw [hx, hj]; rfl

/-- **The hypothesis on the ends is needed for a push when only one instance is solved.** `relay` solves
`lane d`, a straight start, in every admissible run (`twoColourWalkers_relay`); there the middle particle
stays, and after it has taken colour 1 both ends are enabled, in all frames. -/
theorem twoColourTurn_relay (d ρ : ZMod 6) :
    (decision relay Fresh.field (row (n := 1) d 0) 1 ⟨ρ, false⟩).2 = .stay ∧
    ¬ Idle relay Fresh.field (row (n := 1) d 1) 0 ⟨ρ, false⟩ ∧
    ¬ Idle relay Fresh.field (row (n := 1) d 1) 2 ⟨ρ, false⟩ := by
  revert d ρ; decide +kernel

/-! ## Two row ends that are half-turns of each other -/

namespace TwoColourTurn

/-- The half-turn `x ↦ σ - x`; the particles keep their names. -/
def about (σ : Node) : Motion where
  T x := σ - x
  τ := 3
  π := 1
  add x d := by rw [dirVec_add_three]; abel
  inj := fun _ _ h => sub_right_injective h

/-- The states from `s` on, under the events `ev` and the frames `o`. -/
def go (P : Algo) (w : World) (o : Fin 3 → LocalOrientation) (ev : ℕ → Silbot.Event (Fin 3))
    (s : State (P.extra + 1)) : ℕ → State (P.extra + 1)
  | 0 => s
  | t + 1 => stepS P w o (go P w o ev s t) (ev t)

/-- `go` continues a run. -/
theorem go_states (P : Algo) (w : World) (r : Silbot.Run (Fin 3)) (t n : ℕ) :
    go P w r.orient (fun m => r.ev (t + m)) (states P w r t) n = states P w r (t + n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change stepS _ _ _ (go _ _ _ _ _ n) _ = states P w r (t + n + 1)
    rw [ih, states_succ]

theorem go_sound {P : Algo} {w : World} {o : Fin 3 → LocalOrientation} {ev : ℕ → Silbot.Event (Fin 3)}
    {s : State (P.extra + 1)} (h : Sound s.cfg) (t : ℕ) : Sound (go P w o ev s t).cfg := by
  induction t with
  | zero => exact h
  | succ t ih => exact ih.step _

/-- At time `u` a particle looks, and it would decide otherwise with the opposite frame. -/
def Tells (P : Algo) (w : World) (o : Fin 3 → LocalOrientation) (ev : ℕ → Silbot.Event (Fin 3))
    (s : State (P.extra + 1)) (u : ℕ) (i : Fin 3) : Prop :=
  ev u = .look i ∧ (go P w o ev s u).cfg.alive i = true ∧ (go P w o ev s u).pending i = none ∧
    decision P w.area (go P w o ev s u).cfg i ⟨(o i).rot + 3, false⟩ ≠
      decision P w.area (go P w o ev s u).cfg i (o i)

/-- A living particle meets the hole in one world exactly if its copy meets the moved hole. -/
theorem alive_twin {P : Algo} {w w' : World} {o o' : Fin 3 → LocalOrientation} {g : Motion}
    (hh : w'.hole = g.T w.hole) {s s' : State (P.extra + 1)} (tw : Twin g s s')
    (e : Silbot.Event (Fin 3)) (i : Fin 3) :
    (stepS P w' o' s' (g.evt e)).cfg.alive (g.π i) = (stepS P w o s e).cfg.alive i := by
  cases e with
  | idle => exact (tw.1 i).1
  | look j =>
    simp only [Motion.evt, stepS]
    split_ifs <;> exact (tw.1 i).1
  | move j =>
    simp only [Motion.evt, stepS, (tw.1 j).1]
    split_ifs with hj
    · have hp := tw.2 j hj
      cases h0 : s.pending j with
      | none =>
        rw [h0] at hp
        rw [show s'.pending (g.π j) = none from hp]
        exact (tw.1 i).1
      | some a =>
        rw [h0] at hp
        rw [show s'.pending (g.π j) = some (a.1, g.de a.2) from hp]
        by_cases hij : i = j
        · subst hij
          simp only [actS, Function.update_self, mvS_twin tw.1 hj, hh]
          refine decide_eq_decide.2 ?_
          change g.T _ ≠ g.T _ ↔ _
          rw [g.inj.ne_iff]
        · simp only [actS, Function.update_of_ne hij, Function.update_of_ne (g.π.injective.ne hij)]
          exact (tw.1 i).1
    · exact (tw.1 i).1

/-- **The half-turned run.** Two states that are half-turns of each other, areas and holes included, stay
so under the same events and the same frames, as long as no particle tells its frame from the opposite one. -/
theorem go_half {P : Algo} {w w' : World} {σ : Node} (hA : ∀ x, w'.area.Has (σ - x) ↔ w.area.Has x)
    (hh : w'.hole = σ - w.hole) {o : Fin 3 → LocalOrientation} (ho : CommonChirality o)
    {ev : ℕ → Silbot.Event (Fin 3)} {s s' : State (P.extra + 1)} (hs : Sound s.cfg) (hs' : Sound s'.cfg)
    (tw : Twin (about σ) s s') {T : ℕ} (hb : ∀ u < T, ∀ i, ¬ Tells P w o ev s u i) :
    ∀ t ≤ T, Twin (about σ) (go P w o ev s t) (go P w' o ev s' t) := by
  intro t ht
  induction t with
  | zero => exact tw
  | succ t ih =>
    have ih := ih (by omega)
    have hb := hb t (by omega)
    have k1 := go_sound (P := P) (w := w) (o := o) (ev := ev) hs t
    have k2 := go_sound (P := P) (w := w') (o := o) (ev := ev) hs' t
    let o' : Fin 3 → LocalOrientation := fun i => ⟨(o i).rot + 3, false⟩
    have key := step_twin (g := about σ) (w := w) (w' := w') (o := o) (o' := o') hA k1 k2 ih ho
      (fun i _ => rfl) (ev t) (alive_twin (g := about σ) hh ih _)
    have ee : (about σ).evt (ev t) = ev t := by cases ev t <;> rfl
    rw [ee] at key
    change Twin _ (stepS P w o _ (ev t)) (stepS P w' o _ (ev t))
    have same : stepS P w' o (go P w' o ev s' t) (ev t) = stepS P w' o' (go P w' o ev s' t) (ev t) := by
      cases he : ev t with
      | idle => rfl
      | move i => rfl
      | look i =>
        simp only [stepS]
        split_ifs with hc
        · have hi : (go P w o ev s t).cfg.alive i = true := by rw [← (ih.1 i).1]; exact hc.1
          have hp : (go P w o ev s t).pending i = none := by
            have := ih.2 i hi
            rw [show (go P w' o ev s' t).pending ((about σ).π i) = none from hc.2] at this
            cases h : (go P w o ev s t).pending i with
            | none => rfl
            | some a => rw [h] at this; exact nomatch this
          have hd : decision P w.area (go P w o ev s t).cfg i ⟨(o i).rot + 3, false⟩ =
              decision P w.area (go P w o ev s t).cfg i ⟨(o i).rot, false⟩ := by
            by_contra hne
            exact hb i ⟨he, hi, hp, by rw [oriented (ho i)]; exact hne⟩
          have d1 := decision_twin (g := about σ) (P := P) hA k1 k2 ih.1 hi ((o i).rot + 3)
          have d2 := decision_twin (g := about σ) (P := P) hA k1 k2 ih.1 hi (o i).rot
          rw [hd, ← d2] at d1
          have r : (o i).rot + 3 + (about σ).τ = (o i).rot := by
            change (o i).rot + 3 + 3 = _
            generalize (o i).rot = z
            revert z; decide
          rw [r] at d1
          rw [oriented (ho i)]
          exact congrArg (fun z => State.mk _ (Function.update _ i (some z))) d1
        · rfl
    rw [same]
    exact key

/-- **The trio leaves the rows 2 and 3 upward**, at time `t` of the sequence `S`: some living particle is
above them, and no living particle was below them up to then. -/
def LeavesUp {c : ℕ} (S : ℕ → State c) (t : ℕ) : Prop :=
  (∃ i, (S t).cfg.alive i = true ∧ 3 < ((S t).cfg.shape i).head.2) ∧
    ∀ u ≤ t, ∀ i, (S u).cfg.alive i = true → 2 ≤ ((S u).cfg.shape i).head.2

/-- A right end: the area is a triangle with the side `x + y = 5`. -/
def areaR : Area := ⟨0, 5, 0, 5, 0, 5⟩
/-- A left end: the area is the other half of the rhombus, with the side `x + y = 5`. -/
def areaL : Area := ⟨0, 5, 0, 5, 5, 10⟩

/-- The end of a row at the right side: the leader, of colour `c`, at `(2,2)`, the others, of colour `c'`,
next to it on the side. -/
def endR {n : ℕ} (c c' : Fin n) : State n :=
  ⟨⟨![⟨(2, 2), none⟩, ⟨(2, 3), none⟩, ⟨(3, 2), none⟩], ![c, c', c'], fun _ => true⟩, fun _ => none⟩

/-- The end of a row at the left side: the leader at `(3,3)`, the others next to it on the side. -/
def endL {n : ℕ} (c c' : Fin n) : State n :=
  ⟨⟨![⟨(3, 3), none⟩, ⟨(3, 2), none⟩, ⟨(2, 3), none⟩], ![c, c', c'], fun _ => true⟩, fun _ => none⟩

/-- The worlds of the two row ends; the holes are half-turns of each other. The start plays no role. -/
def worldR (b : Node) : World := ⟨areaR, b, ![(2, 2), (2, 3), (3, 2)]⟩
/-- See `worldR`. -/
def worldL (b : Node) : World := ⟨areaL, (5, 5) - b, ![(3, 3), (3, 2), (2, 3)]⟩

theorem areas_proper : areaR.Proper ∧ areaL.Proper := by decide +kernel

theorem ends_sound {n : ℕ} (c c' : Fin n) : Sound (endR c c').cfg ∧ Sound (endL c c').cfg := by
  have k1 : ∀ i j : Fin 3, ((![⟨(2, 2), none⟩, ⟨(2, 3), none⟩, ⟨(3, 2), none⟩] : Fin 3 → Silbot.Shape) i).head =
      ((![⟨(2, 2), none⟩, ⟨(2, 3), none⟩, ⟨(3, 2), none⟩] : Fin 3 → Silbot.Shape) j).head → i = j := by decide
  have k2 : ∀ i j : Fin 3, ((![⟨(3, 3), none⟩, ⟨(3, 2), none⟩, ⟨(2, 3), none⟩] : Fin 3 → Silbot.Shape) i).head =
      ((![⟨(3, 3), none⟩, ⟨(3, 2), none⟩, ⟨(2, 3), none⟩] : Fin 3 → Silbot.Shape) j).head → i = j := by decide
  refine ⟨⟨fun i j _ _ h => k1 i j h, fun i w h => ?_⟩, ⟨fun i j _ _ h => k2 i j h, fun i w h => ?_⟩⟩ <;>
    obtain rfl | rfl | rfl := three i <;> exact nomatch h

theorem ends_twin {n : ℕ} (c c' : Fin n) : Twin (about (5, 5)) (endR c c') (endL c c') := by
  refine ⟨fun i => ⟨rfl, fun _ => ?_⟩, fun i _ => rfl⟩
  obtain rfl | rfl | rfl := three i <;> exact ⟨rfl, rfl⟩

end TwoColourTurn

/-- **At one of these two row ends a particle must use its compass.** For every algorithm, all colours, all
frames and every schedule: if the trio leaves the rows 2 and 3 upward from the right end `endR` and also
from the left end `endL`, then in the first run, before either exit, a particle takes a decision that it
would not take with the opposite frame. -/
theorem twoColourTurn_compass (P : Algo) (c c' : Fin (P.extra + 1)) (b : Node)
    {o : Fin 3 → LocalOrientation} (ho : CommonChirality o) (ev : ℕ → Silbot.Event (Fin 3)) {t t' : ℕ}
    (hR : LeavesUp (go P (worldR b) o ev (endR c c')) t)
    (hL : LeavesUp (go P (worldL b) o ev (endL c c')) t') :
    ∃ u i, u < t ∧ u < t' ∧ Tells P (worldR b) o ev (endR c c') u i := by
  by_contra hcon
  push Not at hcon
  have hA : ∀ x, (worldL b).area.Has ((5, 5) - x) ↔ (worldR b).area.Has x := by
    intro x
    simp only [worldL, worldR, areaL, areaR, Area.Has, Prod.fst_sub, Prod.snd_sub]
    omega
  have tw := go_half (P := P) (w := worldR b) (w' := worldL b) hA rfl ho (ev := ev) (ends_sound c c').1
    (ends_sound c c').2 (ends_twin c c') (T := min t t') fun u hu i => hcon u i (by omega) (by omega)
  -- the heights of the two copies of a living particle add up to 5
  have sum : ∀ u ≤ min t t', ∀ i, (go P (worldR b) o ev (endR c c') u).cfg.alive i = true →
      (go P (worldL b) o ev (endL c c') u).cfg.alive i = true ∧
      ((go P (worldL b) o ev (endL c c') u).cfg.shape i).head.2 =
        5 - ((go P (worldR b) o ev (endR c c') u).cfg.shape i).head.2 := by
    intro u hu i hi
    have h := (tw u hu).1 i
    refine ⟨h.1.trans hi, ?_⟩
    have h2 := (h.2 hi).1
    change (go P (worldL b) o ev (endL c c') u).cfg.shape i = _ at h2
    rw [h2]; rfl
  rcases le_total t t' with hle | hle
  · obtain ⟨⟨i, hi, hy⟩, -⟩ := hR
    obtain ⟨h1, h2⟩ := sum t (by omega) i hi
    have := hL.2 t hle i h1
    omega
  · obtain ⟨⟨i, hi, hy⟩, -⟩ := hL
    have hi' : (go P (worldR b) o ev (endR c c') t').cfg.alive i = true := by
      rw [← ((tw t' (by omega)).1 i).1]; exact hi
    obtain ⟨-, h2⟩ := sum t' (by omega) i hi'
    have := hR.2 t' hle i hi'
    omega

/-- **The clash of the search of #7388.** No rule that commutes with the half-turn leaves both row ends
upward. -/
theorem twoColourTurn_half_fails (P : Algo)
    (hP : ∀ (A : Area) (s : Config (P.extra + 1)) (i : Fin 3) (ρ : ZMod 6),
      decision P A s i ⟨ρ + 3, false⟩ = decision P A s i ⟨ρ, false⟩)
    (c c' : Fin (P.extra + 1)) (b : Node) {o : Fin 3 → LocalOrientation} (ho : CommonChirality o)
    (ev : ℕ → Silbot.Event (Fin 3)) :
    ¬ ((∃ t, LeavesUp (go P (worldR b) o ev (endR c c')) t) ∧
      ∃ t, LeavesUp (go P (worldL b) o ev (endL c c')) t) := by
  rintro ⟨⟨t, hR⟩, t', hL⟩
  obtain ⟨u, i, -, -, -, -, -, h⟩ := twoColourTurn_compass P c c' b ho ev hR hL
  exact h (by rw [hP, ← oriented (ho i)])

namespace TwoColourTurn

/-- The rule "expand in your direction 2, whatever you see". -/
def climber : Algo := ⟨1, fun _ => (none, .expand 2), fun _ => ∅⟩

/-- Particle 1 acts twice, then particle 2 acts twice; then nothing happens. -/
def climb (t : ℕ) : Silbot.Event (Fin 3) :=
  [.look 1, .move 1, .look 1, .move 1, .look 2, .move 2, .look 2, .move 2].getD t .idle

instance {c : ℕ} (S : ℕ → State c) (t : ℕ) : Decidable (LeavesUp S t) := by unfold LeavesUp; infer_instance

end TwoColourTurn

/-- **With a compass both exits are possible**: with all frames equal to the global one, `climber` leaves
both row ends upward. So the two hypotheses of `twoColourTurn_compass` can hold together. -/
theorem twoColourTurn_climber :
    LeavesUp (go climber (worldR (0, 5)) (fun _ => ⟨0, false⟩) climb (endR (1 : Fin 2) 0)) 4 ∧
    LeavesUp (go climber (worldL (0, 5)) (fun _ => ⟨0, false⟩) climb (endL (1 : Fin 2) 0)) 8 := by
  decide +kernel

end MobilityMatters.Survey.BlackHoleSearchAmoebots

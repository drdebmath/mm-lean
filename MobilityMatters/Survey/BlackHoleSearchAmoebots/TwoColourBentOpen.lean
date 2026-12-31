module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourFixedTarget

@[expose] public section

/-!
# Two-colour stayers and the exact goal: the first actions on the straight and on the bent starts

Hub task #7429 (continues #7414). Model: `ParticleModel.lean`, unchanged, with its declared restrictions
(three particles, no Δ start, "exact" means that every survivor names the black hole), and rotations fixed
for the run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages. A *stayer* is a rule
in which a particle that sees nobody and no boundary does not expand. `OneSearches P`
(`TwoColourSearching.lean`): of two survivors at most one ever moves. *`P` solves* means: `P` solves the
exact goal on every admitted world.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY |
| Theorem 4 for stayers | `twoColourExact_left_stay` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| row `obligation_lb_DiLuna2026Proximity_exact_1` | - | NOT PROVED here: it needs `thm4` |
| not in the source: the same survivors with free rotations have one hole | `TwoColourBentOpen.one_target` | PROVED (CONDITIONAL: `OneSearches P`; `P` solves; `Takes P r q a x` and `Takes P r' q a x'`) |
| not in the source: rules that enter a free node at once fail | `twoColourBentOpen_hasty_fails` | PROVED (CONDITIONAL: `OneSearches P`; `Hasty P`) |
| not in the source: rules that are quiet on one start fail | `twoColourBentOpen_quiet_fails` | PROVED (CONDITIONAL: for some three rotations nobody `Acts` on the start) |
| not in the source: complete list of the first actions, any number of colours | `twoColourBentOpen_list` | PROVED (CONDITIONAL: `OneSearches P`; `P` solves) |
| not in the source: the six openings of two colours, and one target for all | `twoColourBentOpen_cases` | PROVED (CONDITIONAL: two colours; `OneSearches P`; `P` solves; `¬ Blocked P`) |
| not in the source: what follows if an end opens the bent start | `twoColourBentOpen_second` | PROVED (CONDITIONAL: `OneSearches P`; `P` solves; `Marks` for the middle of the straight start and for an end of the other start, same colour; an end enters a free node on the straight start) |
| not in the source: a class of opener-like rules that fails | `twoColourBentOpen_ends_fails` | PROVED (CONDITIONAL: `OneSearches P`; the same two `Marks`; the other end enters a free node on both starts) |
| not in the source: `opener` fails; a rule of the last class | `TwoColourBentOpen.opener_fails`, `TwoColourBentOpen.pivot_fails` | PROVED |
| the other openings of the list below; first expansions toward an occupied node; two survivors that both move | - | NOT PROVED, and not stated here |

Except in `twoColourBentOpen_cases` the number of colours is arbitrary. No theorem has a hypothesis on lone
particles or on clashes. **No survey row is proved here, and Theorem 4 is not refuted here.** No rule that
solves every admitted world is known; if there is none, the theorems with "`P` solves" are vacuous, and
their content is that the rules outside their conclusions fail.

## The half-turn about two survivors

Let a particle enter a free node `x` before the two others have acted. The two others, on `p` and `q`, have
colour 0 and any rotations. Turn the start by a half-turn about their midpoint: they change places, the first
particle comes from another node, and it enters `p + q - x`. So the same two survivors are left for two
holes. The holes are different, because `x` is not the midpoint. By `entry_death` of
`TwoColourFixedTarget.lean` a second particle dies in one of the two worlds, and with `OneSearches` a
survivor points at one of the two holes by its rotation alone. Six rotations do not fit on two nodes
(`no_six`), and here both survivors have all six. So `Hasty` rules fail.

The same holds if particle 1 has first taken a colour, provided that it does so in every rotation (`Marks`).
Then all openings that leave particle 1 with this colour and particle 2 with colour 0, on the same nodes,
have one common target, for all places and all compasses of the first victim (`one_target`).

## The list for two colours

If `P` solves, on each start one particle acts in all six rotations; otherwise the adversary picks a quiet
rotation for each and nothing ever happens. It takes a new colour, or expands toward an occupied node. With
two colours and no such expansion it takes colour 1 (`Marks`). The particle that recolours is put on the
origin, and its neighbour on the right on `(1,0)`.

| Straight start | Bent start | What is known |
|---|---|---|
| the middle | the middle | #7411 (`twoColourSearching_one_fails`): on the straight start the target of an end does not depend on its compass. #7414 (`twoColourFixedTarget_one_fails`): the first end does not enter a free node from all three of its places. Here: all targets are one node |
| the middle | an end (two cases, by chirality) | #7411 as above. Here: if an end enters a free node on the straight start after the change of colour, the other end does not on the bent start (`twoColourBentOpen_second`). OPEN: the middle acts next, or the other end recolours too |
| an end | the middle | one target; otherwise OPEN |
| an end | an end (two cases) | one target; otherwise OPEN |

`opener` of `TwoColourOpens.lean` is in no line of the table: nobody acts on its bent starts, so it fails
without any hypothesis.

## Search (made before the proof)

`ownscratch/lane3/t7429` (`game.py`, `game2.py`; `cadical`; under 1 CPU minute). It is a finite game on the
start nodes only: two colours, no expansion toward an occupied node, a look and its move are one event, all
216 rotations of each start; no fair run may stay on the start nodes for ever, and two holes for the same
survivors are allowed only if a survivor points at one of them. It is a necessary condition for a solver, not
a sufficient one: what happens after a particle has entered a node without dying is not looked at.
* No particle recolours in every rotation on the bent start: UNSAT, as the list says.
* The class of `twoColourBentOpen_ends_fails`: UNSAT. No certificate was checked; Lean proves this case.
* The lines of the table: SAT, also the second one with an end that enters a free node on the straight start,
  with and without a middle that enters a free node next on the bent start. So the start nodes alone do not
  exclude them, and a proof must follow a particle that has survived its first step.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace TwoColourBentOpen

open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourOpens TwoColourSearching
open TwoColourFixedTarget

/-! ## Starts of three particles, and their moved copies -/

/-- Neighbours in the lattice. -/
def Nb (u v : Node) : Prop := ∃ d, v = u + dirVec d

instance (u v : Node) : Decidable (Nb u v) := by unfold Nb; infer_instance

theorem Nb.symm {u v : Node} (h : Nb u v) : Nb v u := by
  obtain ⟨d, rfl⟩ := h
  exact ⟨d + 3, by rw [dirVec_add_three]; abel⟩

/-- Three nodes that are an admitted start: connected, and not a Δ. -/
def Trip (u v t : Node) : Prop := (u ≠ v ∧ u ≠ t ∧ v ≠ t) ∧
  ((Nb u v ∧ Nb v t ∧ ¬ Nb u t) ∨ (Nb u v ∧ Nb u t ∧ ¬ Nb v t) ∨ (Nb u t ∧ Nb v t ∧ ¬ Nb u v))

instance (u v t : Node) : Decidable (Trip u v t) := by unfold Trip; infer_instance

theorem Trip.map (g : Motion) {u v t : Node} (h : Trip u v t) : Trip (g.T u) (g.T v) (g.T t) := by
  have e : ∀ x y, Nb (g.T x) (g.T y) ↔ Nb x y := fun x y => g.nbr_ex x y
  unfold Trip at h ⊢
  simp only [e, ne_eq, g.inj.eq_iff]
  exact h

/-- Every admitted start is of this kind, in every order of the particles. -/
theorem trip_of {w : World} (hw : w.Admitted) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Trip (w.start i) (w.start j) (w.start k) := by
  have hs := hw.distinct
  have : Nontrivial (Set.range w.start) :=
    ⟨⟨w.start j, j, rfl⟩, ⟨w.start k, k, rfl⟩, fun h => hjk (hs (Subtype.ext_iff.1 h))⟩
  have nb : ∀ m, ∃ n, n ≠ m ∧ Nb (w.start m) (w.start n) := by
    intro m
    obtain ⟨⟨_, n, rfl⟩, d, h⟩ := hw.connected.preconnected.exists_adj_of_nontrivial ⟨w.start m, m, rfl⟩
    refine ⟨n, ?_, d, h⟩
    rintro rfl
    exact Fresh.dirVec_ne d (by simpa using h.symm)
  have hi : Nb (w.start i) (w.start j) ∨ Nb (w.start i) (w.start k) := by
    obtain ⟨n, h1, h2⟩ := nb i
    rcases three hij hik hjk n with rfl | rfl | rfl
    · exact absurd rfl h1
    · exact Or.inl h2
    · exact Or.inr h2
  have hj : Nb (w.start i) (w.start j) ∨ Nb (w.start j) (w.start k) := by
    obtain ⟨n, h1, h2⟩ := nb j
    rcases three hij hik hjk n with rfl | rfl | rfl
    · exact Or.inl h2.symm
    · exact absurd rfl h1
    · exact Or.inr h2
  have hk : Nb (w.start i) (w.start k) ∨ Nb (w.start j) (w.start k) := by
    obtain ⟨n, h1, h2⟩ := nb k
    rcases three hij hik hjk n with rfl | rfl | rfl
    · exact Or.inl h2.symm
    · exact Or.inr h2.symm
    · exact absurd rfl h1
  have hd : ¬ (Nb (w.start i) (w.start j) ∧ Nb (w.start i) (w.start k) ∧ Nb (w.start j) (w.start k)) := by
    rintro ⟨h1, h2, h3⟩
    refine hw.not_delta fun a b hab => ?_
    change Nb (w.start a) (w.start b)
    rcases three hij hik hjk a with rfl | rfl | rfl <;> rcases three hij hik hjk b with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hab
      | assumption
      | exact Nb.symm (by assumption)
  refine ⟨⟨hs.ne hij, hs.ne hik, hs.ne hjk⟩, ?_⟩
  tauto

/-- Particle 0 on `r`, particle 1 on the origin, particle 2 on `q`. -/
def trio (r q : Node) : Fin 3 → Node := ![r, (0, 0), q]

/-- This start in the centre of the rhombus with 25 nodes on each side, the hole at `b`. -/
def trioW (r q b : Node) : World := ⟨Fresh.field, b, trio r q⟩

/-- All three are contracted; particle 1 has colour `a`, the two others have colour 0. -/
def team (P : Algo) (r q : Node) (a : Fin (P.extra + 1)) : Config (P.extra + 1) :=
  ⟨fun m => ⟨trio r q m, none⟩, ![0, a, 0], fun _ => true⟩

theorem nb_box {u v : Node} (h : Nb u v) {n : ℤ} (hu : Fresh.Box n u) : Fresh.Box (n + 1) v := by
  obtain ⟨d, rfl⟩ := h; exact hu.add d

theorem trip_box {r q : Node} (h : Trip r (0, 0) q) (m : Fin 3) : Fresh.Box 2 (trio r q m) := by
  have h0 : Fresh.Box 0 (0, 0) := by simp [Fresh.Box]
  have h1 : ∀ {v}, Nb (0, 0) v → Fresh.Box 1 v := fun hv => nb_box hv h0
  have h2 : ∀ {v}, Fresh.Box 1 v → Fresh.Box 2 v := fun hv => hv.mono (by norm_num)
  obtain ⟨-, h | h | h⟩ := h <;> fin_cases m
  · exact h2 (h1 h.1.symm)
  · exact h0.mono (by norm_num)
  · exact h2 (h1 h.2.1)
  · exact h2 (h1 h.1.symm)
  · exact h0.mono (by norm_num)
  · exact nb_box h.2.1 (h1 h.1.symm)
  · exact nb_box h.1.symm (h1 h.2.1)
  · exact h0.mono (by norm_num)
  · exact h2 (h1 h.2.1)

theorem box_clear {n : ℤ} {v : Node} (h : Fresh.Box n v) (hn : n ≤ 10) : Clear Fresh.field v := by
  intro x hx
  simp only [Fresh.Box] at h hx
  simp only [Area.Has, Fresh.field, Prod.fst_add, Prod.snd_add]
  omega

theorem trip_inj {r q : Node} (h : Trip r (0, 0) q) : Function.Injective (trio r q) := by
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := h
  intro a b hab
  fin_cases a <;> fin_cases b
  · rfl
  · exact absurd hab h1
  · exact absurd hab h2
  · exact absurd hab.symm h1
  · rfl
  · exact absurd hab h3
  · exact absurd hab.symm h2
  · exact absurd hab.symm h3
  · rfl

theorem star_any {s : Fin 3 → Node} (c a b : Fin 3) (hc : ∀ x, x = a ∨ x = c ∨ x = b)
    (h0 : Nb (s c) (s a)) (h2 : Nb (s c) (s b)) : ConnectedShape (Set.range s) := by
  have := star_connected (s := ![s a, s c, s b]) h0 h2
  have e : Set.range ![s a, s c, s b] = Set.range s := by
    ext x
    constructor
    · rintro ⟨m, rfl⟩
      fin_cases m
      · exact ⟨a, rfl⟩
      · exact ⟨c, rfl⟩
      · exact ⟨b, rfl⟩
    · rintro ⟨m, rfl⟩
      rcases hc m with rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
  rwa [e] at this

theorem trip_admitted {r q b : Node} (h : Trip r (0, 0) q) (hb : Fresh.Box 8 b) (hf : ∀ m, trio r q m ≠ b) :
    (trioW r q b).Admitted := by
  refine ⟨field_proper, ?_, fun i => ?_, hf, trip_inj h, ?_, fun hd => ?_⟩
  · have := box_clear hb (by norm_num) 0 (by simp [Fresh.Box])
    rwa [add_zero] at this
  · have := box_clear (trip_box h i) (by norm_num) 0 (by simp [Fresh.Box])
    rwa [add_zero] at this
  · obtain ⟨-, h | h | h⟩ := h
    · exact star_any (s := trio r q) 1 0 2 (by decide) h.1.symm h.2.1
    · exact star_any (s := trio r q) 0 1 2 (by decide) h.1 h.2.1
    · exact star_any (s := trio r q) 2 0 1 (by decide) h.1.symm h.2.1.symm
  · have a1 : Nb r (0, 0) := hd 0 1 (by decide)
    have a2 : Nb r q := hd 0 2 (by decide)
    have a3 : Nb (0, 0) q := hd 1 2 (by decide)
    obtain ⟨-, h | h | h⟩ := h
    · exact h.2.2 a2
    · exact h.2.2 a3
    · exact h.2.2 a1

section Move
variable {P : Algo} {g : Motion}

/-- A contracted particle far from the boundary decides the same in a moved copy of the configuration. Its
own colour may differ in the copy. -/
theorem carry {A A' : Area} {s s' : Config (P.extra + 1)} (hs : Sound s) (hs' : Sound s') {i : Fin 3}
    (hal : ∀ m, s'.alive (g.π m) = s.alive m)
    (hsh : ∀ m, s.alive m = true → s'.shape (g.π m) = g.sh (s.shape m))
    (hco : ∀ m, m ≠ i → s.alive m = true → s'.colour (g.π m) = s.colour m) (hi : s.alive i = true)
    (hA : Clear A (s.shape i).head) (hA' : Clear A' (g.T (s.shape i).head)) (k : ZMod 6) :
    decision P A' s' (g.π i) ⟨k + g.τ, false⟩ =
      ((decision P A s i ⟨k, false⟩).1, g.de (decision P A s i ⟨k, false⟩).2) := by
  have hS := hsh i hi
  unfold decision
  rw [look_local hs hs' hal hsh hco hi hA hA' k, hS]
  simp only [Motion.sh, Option.map_eq_none_iff]
  split_ifs
  · simp only [Prod.mk.injEq, true_and]
    cases (P.rule (look A s i ⟨k, false⟩)).2 with
    | stay => rfl
    | expand d =>
      have e : g.T (s.shape i).head + dirVec (k + g.τ + d) = g.T ((s.shape i).head + dirVec (k + d)) := by
        rw [g.add]; congr 2; ring
      have b2 := hA'.one (k + g.τ + d)
      rw [e] at b2
      simp only [resolve, LocalOrientation.toGlobal, Bool.false_eq_true, ↓reduceIte, e, hA.one, b2, Motion.de]
  · rfl

theorem flat_sound {c : ℕ} {C : Config c} {p : Fin 3 → Node} (hp : Function.Injective p)
    (h : ∀ m, C.shape m = ⟨p m, none⟩) : Sound C :=
  ⟨fun i j _ _ he => hp (by rw [h, h] at he; exact he), fun i w hw => by rw [h] at hw; exact nomatch hw⟩

theorem team_zero (P : Algo) (r q : Node) (m : Fin 3) : (team P r q 0).colour m = 0 := by
  fin_cases m <;> rfl

/-- The decision at a start is the decision at the moved start. -/
theorem carry_start {A : Area} {s : Config (P.extra + 1)} {p : Fin 3 → Node} (hp : Function.Injective p)
    (h1 : ∀ m, s.shape m = ⟨p m, none⟩) (h2 : ∀ m, s.alive m = true) (h3 : ∀ m, s.colour m = 0)
    {r q : Node} (ht : Trip r (0, 0) q) (hg : ∀ m, trio r q (g.π m) = g.T (p m)) {i : Fin 3}
    (hA : Clear A (p i)) (k : ZMod 6) :
    decision P Fresh.field (team P r q 0) (g.π i) ⟨k + g.τ, false⟩ =
      ((decision P A s i ⟨k, false⟩).1, g.de (decision P A s i ⟨k, false⟩).2) := by
  refine carry (flat_sound hp h1) (flat_sound (trip_inj ht) fun _ => rfl) (fun m => (h2 m).symm)
    (fun m _ => ?_) (fun m _ _ => ?_) (h2 i) (by rw [h1]; exact hA) ?_ k
  · rw [h1]; change (⟨trio r q (g.π m), none⟩ : Silbot.Shape) = _; rw [hg]; rfl
  · rw [team_zero, h3]
  · rw [h1]; change Clear _ (g.T (p i)); rw [← hg]; exact box_clear (trip_box ht _) (by norm_num)

end Move

/-- The motion `g` with other names for the particles. -/
def named (g : Motion) (π : Equiv.Perm (Fin 3)) : Motion := ⟨g.T, g.τ, π, g.add, g.inj⟩

theorem perm_exists : ∀ i j k : Fin 3, i ≠ j → i ≠ k → j ≠ k →
    ∃ π : Equiv.Perm (Fin 3), π i = 0 ∧ π j = 1 ∧ π k = 2 := by decide

/-! ## One pair of survivors has one hole -/

/-- In every rotation particle 1, on the origin, first takes the colour `c` and stays. -/
def Marks (P : Algo) (r q : Node) (c : Fin (P.extra + 1)) : Prop :=
  ∀ g : ZMod 6, decision P Fresh.field (team P r q 0) 1 ⟨g, false⟩ = (some c, .stay)

/-- **An opening with free survivors.** Particle 1 has colour `a`, from the start (`a = 0`) or by its first
action, which is the same in every rotation. Then particle 0 enters the free node `x` in some rotation. So
the two survivors, particle 1 with colour `a` and particle 2 with colour 0, may have any two rotations. -/
structure Takes (P : Algo) (r q : Node) (a : Fin (P.extra + 1)) (x : Node) : Prop where
  trip : Trip r (0, 0) q
  mark : a = 0 ∨ Marks P r q a
  goes : ∃ f : ZMod 6, (decision P Fresh.field (team P r q a) 0 ⟨f, false⟩).2 = .toward x
  off : x ≠ (0, 0) ∧ x ≠ q

theorem Takes.free {P : Algo} {r q : Node} {a : Fin (P.extra + 1)} {x : Node} (h : Takes P r q a x) :
    ∀ m, trio r q m ≠ x := by
  obtain ⟨f, hf⟩ := h.goes
  obtain ⟨d, hd⟩ := toward_next hf
  intro m
  fin_cases m
  · intro he
    change r = x at he
    change x = r + dirVec d at hd
    exact Fresh.dirVec_ne d (by rw [he] at hd; simpa using hd.symm)
  · exact h.off.1.symm
  · exact h.off.2.symm

theorem Takes.admitted {P : Algo} {r q : Node} {a : Fin (P.extra + 1)} {x : Node} (h : Takes P r q a x) :
    (trioW r q x).Admitted := by
  obtain ⟨f, hf⟩ := h.goes
  obtain ⟨d, hd⟩ := toward_next hf
  refine trip_admitted h.trip ?_ h.free
  rw [hd]
  exact ((trip_box h.trip 0).add d).mono (by norm_num)

section Runs
variable {P : Algo} {r q b : Node}

theorem start_eq : initial P (trioW r q b) = ⟨team P r q 0, fun _ => none⟩ := by
  simp only [initial, team, State.mk.injEq, Config.mk.injEq, and_true]
  refine ⟨rfl, ?_⟩
  funext m
  fin_cases m <;> rfl

/-- Only particle 1 acts, once. -/
theorem reach_team (hb : ∀ m, trio r q m ≠ b) (o : Fin 3 → LocalOrientation) {c : Fin (P.extra + 1)}
    (hd : decision P Fresh.field (team P r q 0) 1 (o 1) = (some c, .stay)) :
    Reached P (trioW r q b) o ⟨team P r q c, fun _ => none⟩ := by
  have r0 : Reached P (trioW r q b) o ⟨team P r q 0, fun _ => none⟩ := start_eq ▸ .start
  have r1 := r0.step (a := .look 1) (fun x _ => ⟨fun _ => rfl, nofun⟩)
  have e1 : stepS P (trioW r q b) o ⟨team P r q 0, fun _ => none⟩ (.look 1) =
      ⟨team P r q 0, Function.update (fun _ => none) 1 (some (some c, .stay))⟩ := by
    simp only [stepS]
    rw [ite_eq_left ⟨rfl, trivial⟩]
    exact congrArg (fun z => (⟨team P r q 0, Function.update (fun _ => none) 1 (some z)⟩ : State (P.extra + 1))) hd
  rw [e1] at r1
  have r2 := r1.step (a := .move 1) (by
    intro x _
    refine ⟨nofun, fun he => ?_⟩
    obtain rfl := Silbot.Event.move.inj he
    simp)
  have al : (team P r q 0).alive 1 = true := rfl
  have e2 : stepS P (trioW r q b) o ⟨team P r q 0, Function.update (fun _ => none) 1 (some (some c, .stay))⟩
      (.move 1) = ⟨team P r q c, fun _ => none⟩ := by
    simp only [stepS, al, ↓reduceIte, Function.update_self, Function.update_idem]
    rw [TwoColourClash.act_stay (b := (trioW r q b).hole) (p := (0, 0)) al rfl (hb 1)]
    simp only [team, State.mk.injEq, Config.mk.injEq, true_and, and_true, Option.getD_some]
    constructor <;> funext m <;> fin_cases m <;> simp [Function.update]
  rw [e2] at r2
  exact r2

theorem Takes.reached {a : Fin (P.extra + 1)} {x : Node} (h : Takes P r q a x) (o : Fin 3 → LocalOrientation)
    (ho : CommonChirality o) : Reached P (trioW r q x) o ⟨team P r q a, fun _ => none⟩ := by
  rcases h.mark with rfl | hm
  · exact start_eq ▸ .start
  · refine reach_team h.free o ?_
    rw [oriented (ho 1)]; exact hm _

end Runs

/-- Six rotations of one path do not fit on two nodes. -/
theorem no_six {l : List (ZMod 6)} {y y' : Node} (hy : y ≠ 0) (hy' : y' ≠ 0)
    (h : ∀ ρ, Fresh.disp ρ l = y ∨ Fresh.disp ρ l = y') : False := by
  have q3 := h (0 + 3)
  have q4 := h (1 + 3)
  have q2 := h 2
  rw [Fresh.disp_opp] at q3 q4
  rw [disp_two] at q2
  exact six_two hy hy' (h 0) q3 (h 1) q4 q2

/-- **One target.** If at most one of two survivors ever moves and the algorithm solves every admitted world,
then all openings that leave the same two survivors with free rotations have the same target. The first
victim may come from different nodes `r` and `r'` and may have any compass. Any number of colours. -/
theorem one_target {P : Algo} (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    {r r' q : Node} {a : Fin (P.extra + 1)} {x x' : Node} (h : Takes P r q a x) (h' : Takes P r' q a x') :
    x' = x := by
  by_contra hne
  let o : ZMod 6 → ZMod 6 → ZMod 6 → Fin 3 → LocalOrientation :=
    fun f g ρ => ![⟨f, false⟩, ⟨g, false⟩, ⟨ρ, false⟩]
  have ho : ∀ f g ρ, CommonChirality (o f g ρ) := by
    intro f g ρ m; fin_cases m <;> rfl
  have a1 := h.admitted
  have a2 := h'.admitted
  obtain ⟨f, hf⟩ := h.goes
  obtain ⟨f', hf'⟩ := h'.goes
  have clr : ∀ {r}, Trip r (0, 0) q → ∀ m, Clear Fresh.field (trio r q m) := fun ht m =>
    box_clear (trip_box ht m) (by norm_num)
  have key : ∀ g ρ, (P.out (seesNobody _)).Nonempty ∧ ∀ l ∈ P.out (seesNobody _),
      (Fresh.disp g l = x ∨ Fresh.disp g l = x') ∨ (q + Fresh.disp ρ l = x ∨ q + Fresh.disp ρ l = x') := by
    intro g ρ
    obtain ⟨j, hj, h1, h2⟩ := starts_point hP (w := trioW r q x) (w' := trioW r' q x') (o := o f g ρ)
      (o' := o f' g ρ) (i := 0) (hS _ a1) (hS _ a2) rfl hne a1 a2 (ho _ _ _) (ho _ _ _) (by
        intro m hm
        fin_cases m
        · exact absurd rfl hm
        · rfl
        · rfl) (h.reached _ (ho _ _ _)) (h'.reached _ (ho _ _ _))
      (by
        intro m hm
        fin_cases m
        · exact absurd rfl hm
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩) (clr h.trip) (clr h'.trip)
      ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, h.free, hf⟩
      ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, h'.free, hf'⟩
    refine ⟨h1, fun l hl => ?_⟩
    have := h2 l hl
    fin_cases j
    · exact absurd rfl hj
    · left
      change (0 : Node) + Fresh.disp g l = x ∨ (0 : Node) + Fresh.disp g l = x' at this
      rwa [zero_add] at this
    · exact Or.inr this
  obtain ⟨l, hl⟩ := (key 0 0).1
  by_cases hM : ∀ g, Fresh.disp g l = x ∨ Fresh.disp g l = x'
  · exact no_six h.off.1 h'.off.1 hM
  · push Not at hM
    obtain ⟨g, n1, n2⟩ := hM
    refine no_six (l := l) (sub_ne_zero.2 h.off.2) (sub_ne_zero.2 h'.off.2) fun ρ => ?_
    rcases ((key g ρ).2 l hl).resolve_left (not_or.2 ⟨n1, n2⟩) with h | h
    · exact Or.inl (by rw [← h]; abel)
    · exact Or.inr (by rw [← h]; abel)

/-! ## Nobody enters a free node at once -/

/-- A hasty decision, moved so that a chosen one of the two others stands on the origin. -/
theorem hasty_takes {P : Algo} {w : World} (hw : w.Admitted) {i : Fin 3} {ρ : ZMod 6} {x : Node}
    (hc : Clear w.area (w.start i)) (hd : (decision P w.area (initial P w).cfg i ⟨ρ, false⟩).2 = .toward x)
    (hx : ∀ j, x ≠ w.start j) (g : Motion) {j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h0 : g.T (w.start j) = (0, 0)) : Takes P (g.T (w.start i)) (g.T (w.start k)) 0 (g.T x) := by
  obtain ⟨π, p1, p2, p3⟩ := perm_exists i j k hij hik hjk
  have ht : Trip (g.T (w.start i)) (0, 0) (g.T (w.start k)) := h0 ▸ (trip_of hw hij hik hjk).map g
  have key := carry_start (P := P) (g := named g π) (s := (initial P w).cfg) hw.distinct (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl) ht (fun m => by
      change trio _ _ (π m) = g.T (w.start m)
      rcases three hij hik hjk m with rfl | rfl | rfl
      · rw [p1]; rfl
      · rw [p2, h0]; rfl
      · rw [p3]; rfl) hc ρ
  change decision P _ _ (π i) _ = _ at key
  rw [p1] at key
  exact ⟨ht, Or.inl rfl, ⟨ρ + g.τ, by change (decision P _ _ 0 ⟨ρ + (named g π).τ, false⟩).2 = _; rw [key, hd]; rfl⟩,
    fun h => hx j (g.inj (h.trans h0.symm)), fun h => hx k (g.inj h)⟩

end TwoColourBentOpen

/-- **Hasty rules fail if at most one survivor searches.** If from some admitted start some particle, in some
rotation, enters a free node before anybody else has acted, then the algorithm fails. The half-turn about the
midpoint of the two others exchanges them; they have the same colour, so the same two survivors are left for
two different holes. Any number of colours; no hypothesis on lone particles or on clashes. -/
theorem twoColourBentOpen_hasty_fails (P : Algo) (hP : TwoColourSearching.OneSearches P)
    (h : TwoColourWalkers.Hasty P) : ∃ w : World, w.Admitted ∧ ¬ Solves .exact P w := by
  open TwoColourBentOpen TwoColourStayers TwoColourExact in
  by_contra hcon
  push Not at hcon
  obtain ⟨w, i, ρ, x, hw, hc, hd, hx⟩ := h
  obtain ⟨j, k, hij, hik, hjk⟩ : ∃ j k : Fin 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    clear * -; revert i; decide
  have t1 := hasty_takes hw hc hd hx (shift (-w.start j)) hij hik hjk (add_neg_cancel _)
  have t2 := hasty_takes hw hc hd hx (halfTurn (w.start k) j k) hik hij hjk.symm (sub_self _)
  have e : (halfTurn (w.start k) j k).T (w.start j) = (shift (-w.start j)).T (w.start k) := by
    change w.start k - w.start j = w.start k + -w.start j
    exact sub_eq_add_neg _ _
  rw [e] at t2
  have := one_target hP hcon t1 t2
  change w.start k - x = x + -w.start j at this
  refine TwoColourWalkers.no_midpoint hw.distinct hw.connected hij hik hjk (hx i) ?_
  have h2 : w.start k = x + -w.start j + x := by rw [← this]; abel
  rw [h2]; abel

namespace TwoColourBentOpen

open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourOpens TwoColourSearching
open TwoColourFixedTarget

/-! ## Somebody acts in every rotation -/

/-- The particle changes its colour or decides to expand. -/
def Acts (P : Algo) (C : Config (P.extra + 1)) (m : Fin 3) (ρ : ZMod 6) : Prop :=
  decision P Fresh.field C m ⟨ρ, false⟩ ≠ (none, .stay) ∧
    decision P Fresh.field C m ⟨ρ, false⟩ ≠ (some (C.colour m), .stay)

instance (P : Algo) (C : Config (P.extra + 1)) (m : Fin 3) (ρ : ZMod 6) : Decidable (Acts P C m ρ) := by
  unfold Acts; infer_instance

/-- If nobody acts, the configuration stays for ever, and two holes look the same. -/
theorem stall {P : Algo} (hS : ∀ w : World, w.Admitted → Solves .exact P w) {r q : Node}
    (ht : Trip r (0, 0) q) {a : Fin (P.extra + 1)} (ρ : Fin 3 → ZMod 6)
    (hr : ∀ b, (∀ m, trio r q m ≠ b) →
      Reached P (trioW r q b) (fun m => ⟨ρ m, false⟩) ⟨team P r q a, fun _ => none⟩)
    (hq : ∀ m, ¬ Acts P (team P r q a) m (ρ m)) : False := by
  have hq' : ∀ m, (decision P Fresh.field (team P r q a) m ⟨ρ m, false⟩).2 = .stay ∧
      (decision P Fresh.field (team P r q a) m ⟨ρ m, false⟩).1.getD ((team P r q a).colour m) =
        (team P r q a).colour m := by
    intro m
    have := hq m
    unfold Acts at this
    rw [not_and_or, not_not, not_not] at this
    rcases this with h | h <;> rw [h] <;> exact ⟨rfl, rfl⟩
  have main : ∀ b, Fresh.Box 8 b → (∀ m, trio r q m ≠ b) →
      candidates P Fresh.field (team P r q a) 0 ⟨ρ 0, false⟩ = {b} := by
    intro b hb hf
    have hw := trip_admitted ht hb hf
    have hpl := plays_cyc (P := P) (w := trioW r q b) (o := fun m => ⟨ρ m, false⟩) (i := 0) (j := 1) (k := 2)
      (s := ⟨team P r q a, fun _ => none⟩) (by decide) (by decide) (by decide) (fun _ _ => rfl)
    obtain ⟨T, hT⟩ := ((hr b hf).good (hS _ hw) fun _ => rfl) _ hpl.1 hpl.2
    have inv : ∀ n, (go P (trioW r q b) (fun m => ⟨ρ m, false⟩) (cyc 0 1 2) ⟨team P r q a, fun _ => none⟩ n).cfg =
        team P r q a ∧ ∀ m z, (go P (trioW r q b) (fun m => ⟨ρ m, false⟩) (cyc 0 1 2)
          ⟨team P r q a, fun _ => none⟩ n).pending m = some z →
          z.2 = .stay ∧ z.1.getD ((team P r q a).colour m) = (team P r q a).colour m := by
      intro n
      induction n with
      | zero => exact ⟨rfl, nofun⟩
      | succ n ih =>
        obtain ⟨i1, i2⟩ := ih
        rw [go]
        generalize go P (trioW r q b) (fun m => ⟨ρ m, false⟩) (cyc 0 1 2) _ n = s at i1 i2
        cases cyc 0 1 2 n with
        | idle => exact ⟨i1, i2⟩
        | look y =>
          simp only [stepS]
          split_ifs
          swap
          · exact ⟨i1, i2⟩
          refine ⟨i1, fun m z hz => ?_⟩
          by_cases hm : m = y
          · subst hm
            simp only [Function.update_self, Option.some.injEq] at hz
            rw [← hz, i1]
            exact hq' m
          · simp only [Function.update_of_ne hm] at hz
            exact i2 m z hz
        | move y =>
          simp only [stepS]
          split_ifs with hy
          swap
          · exact ⟨i1, i2⟩
          cases hp : s.pending y with
          | none => exact ⟨i1, i2⟩
          | some z =>
            obtain ⟨z1, z2⟩ := z
            obtain ⟨h1, h2⟩ := i2 y _ hp
            simp only at h1 h2
            subst h1
            refine ⟨?_, fun m z hz => ?_⟩
            · simp only
              have hs := TwoColourClash.act_stay (s := team P r q a) (b := (trioW r q b).hole) (i := y)
                (p := trio r q y) rfl rfl (hf y) z1
              rw [i1, hs, h2, Function.update_eq_self]
            · by_cases hm : m = y
              · subst hm; simp only [Function.update_self] at hz; exact nomatch hz
              · simp only [Function.update_of_ne hm] at hz; exact i2 m z hz
    have h1 := (hT T le_rfl).2 0
    rw [(inv T).1] at h1
    exact h1 rfl
  have far : ∀ (z : ℤ), 5 ≤ z → ∀ m, trio r q m ≠ (z, z) := by
    intro z hz m he
    have := trip_box ht m
    rw [he] at this
    simp only [Fresh.Box] at this
    omega
  have e := (main (5, 5) (by simp [Fresh.Box]) (far 5 le_rfl)).symm.trans
    (main (6, 6) (by simp [Fresh.Box]) (far 6 (by norm_num)))
  exact absurd (Finset.singleton_injective e) (by decide)

/-- At the start of a solver one particle acts in all six rotations. -/
theorem starter {P : Algo} (hS : ∀ w : World, w.Admitted → Solves .exact P w) {r q : Node}
    (ht : Trip r (0, 0) q) : ∃ m, ∀ ρ, Acts P (team P r q 0) m ρ := by
  by_contra hcon
  push Not at hcon
  choose ρ hρ using hcon
  exact stall hS ht ρ (fun b _ => start_eq ▸ .start) hρ

/-- After particle 1 has taken the colour `c`, one of the two others acts in all six rotations. -/
theorem second {P : Algo} (hS : ∀ w : World, w.Admitted → Solves .exact P w) {r q : Node}
    (ht : Trip r (0, 0) q) {c : Fin (P.extra + 1)} (hm : Marks P r q c) :
    (∀ ρ, Acts P (team P r q c) 0 ρ) ∨ ∀ ρ, Acts P (team P r q c) 2 ρ := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h0, h2⟩ := hcon
  push Not at h0 h2
  obtain ⟨a, ha⟩ := h0
  obtain ⟨b, hb⟩ := h2
  refine stall hS ht ![a, 0, b] (fun x hx => reach_team hx _ (hm 0)) fun m => ?_
  fin_cases m
  · exact ha
  · intro h
    have := carry (P := P) (g := rest) (A := Fresh.field) (A' := Fresh.field) (s := team P r q 0)
      (s' := team P r q c) (i := 1) (flat_sound (trip_inj ht) fun _ => rfl)
      (flat_sound (trip_inj ht) fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun m hm _ => by
        change (team P r q c).colour m = _
        fin_cases m
        · rfl
        · exact absurd rfl hm
        · rfl) rfl (box_clear (trip_box ht 1) (by norm_num)) (box_clear (trip_box ht 1) (by norm_num)) 0
    rw [hm 0] at this
    exact h.2 this
  · exact hb

/-- What the particle `m` can do first: take a new colour and stay, or decide to expand toward the node of
another particle (then it is blocked as long as that particle stays there). -/
def First (P : Algo) (r q : Node) (m : Fin 3) (ρ : ZMod 6) : Prop :=
  (∃ c, c ≠ 0 ∧ decision P Fresh.field (team P r q 0) m ⟨ρ, false⟩ = (some c, .stay)) ∨
    ∃ j, j ≠ m ∧ (decision P Fresh.field (team P r q 0) m ⟨ρ, false⟩).2 = .toward (trio r q j)

/-- In some rotation a particle that is the first to act decides to expand toward an occupied node. -/
def Blocked (P : Algo) : Prop := ∃ (r q : Node) (m j : Fin 3) (ρ : ZMod 6), Trip r (0, 0) q ∧ j ≠ m ∧
  (decision P Fresh.field (team P r q 0) m ⟨ρ, false⟩).2 = .toward (trio r q j)

end TwoColourBentOpen

/-- **A rule that is quiet on one start fails**: if for some rotations nobody recolours or expands on the
start `r, (0,0), q`, two holes look the same. No other hypothesis. -/
theorem twoColourBentOpen_quiet_fails (P : Algo) {r q : Node} (ht : TwoColourBentOpen.Trip r (0, 0) q)
    (ρ : Fin 3 → ZMod 6)
    (hq : ∀ m, ¬ TwoColourBentOpen.Acts P (TwoColourBentOpen.team P r q 0) m (ρ m)) :
    ∃ w : World, w.Admitted ∧ ¬ Solves .exact P w := by
  by_contra hcon
  push Not at hcon
  exact TwoColourBentOpen.stall hcon ht ρ (fun _ _ => TwoColourBentOpen.start_eq ▸ .start) hq

/-- **The first actions, a complete list.** Let `P` solve every admitted world, and let at most one of two
survivors ever move. Then on every start, straight or bent, there is one particle that acts in all six
rotations, and each time it takes a new colour and stays, or decides to expand toward an occupied node.
Any number of colours. -/
theorem twoColourBentOpen_list (P : Algo) (hP : TwoColourSearching.OneSearches P)
    (hS : ∀ w : World, w.Admitted → Solves .exact P w) {r q : Node}
    (ht : TwoColourBentOpen.Trip r (0, 0) q) : ∃ m, ∀ ρ, TwoColourBentOpen.First P r q m ρ := by
  open TwoColourBentOpen TwoColourWalkers in
  obtain ⟨m, hm⟩ := starter hS ht
  refine ⟨m, fun ρ => ?_⟩
  obtain ⟨h1, h2⟩ := hm ρ
  obtain ⟨c, a, hca⟩ : ∃ c a, decision P Fresh.field (team P r q 0) m ⟨ρ, false⟩ = (c, a) := ⟨_, _, rfl⟩
  rw [hca] at h1 h2
  rw [team_zero] at h2
  cases a with
  | stay =>
    left
    cases c with
    | none => exact absurd rfl h1
    | some c => exact ⟨c, fun h => h2 (by rw [h]), hca⟩
  | toward x =>
    right
    by_contra hn
    push Not at hn
    have hx : ∀ j, x ≠ trio r q j := by
      intro j he
      by_cases hj : j = m
      · subst hj
        obtain ⟨d, hd⟩ := toward_next (congrArg Prod.snd hca)
        change x = trio r q j + dirVec d at hd
        exact Fresh.dirVec_ne d (by rw [he] at hd; simpa using hd.symm)
      · exact hn j hj (by rw [hca, he])
    have far : ∀ j, trio r q j ≠ (5, 5) := by
      intro j he
      have := trip_box ht j
      rw [he] at this
      simp only [Fresh.Box] at this
      omega
    obtain ⟨w, hw, hw'⟩ := twoColourBentOpen_hasty_fails P hP
      ⟨trioW r q (5, 5), m, ρ, x, trip_admitted ht (by simp [Fresh.Box]) far,
        box_clear (trip_box ht m) (by norm_num), by
          change (decision P Fresh.field (initial P (trioW r q (5, 5))).cfg m ⟨ρ, false⟩).2 = _
          rw [start_eq]; exact congrArg Prod.snd hca, hx⟩
    exact hw' (hS w hw)

namespace TwoColourBentOpen

open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourOpens TwoColourSearching
open TwoColourFixedTarget

/-! ## Two colours: six openings -/

/-- A first change of colour in all rotations, moved so that the particle stands on the origin. -/
theorem marks_move {P : Algo} {r q r' q' : Node} {c : Fin (P.extra + 1)} (g : Motion) {m : Fin 3}
    (hm : g.π m = 1) (ht : Trip r (0, 0) q) (ht' : Trip r' (0, 0) q')
    (hg : ∀ i, trio r' q' (g.π i) = g.T (trio r q i))
    (h : ∀ ρ : ZMod 6, decision P Fresh.field (team P r q 0) m ⟨ρ, false⟩ = (some c, .stay)) :
    Marks P r' q' c := by
  intro k
  have := carry_start (P := P) (g := g) (A := Fresh.field) (s := team P r q 0) (trip_inj ht) (fun _ => rfl)
    (fun _ => rfl) (team_zero P r q) ht' hg (i := m) (box_clear (trip_box ht m) (by norm_num)) (k - g.τ)
  rw [h, hm, sub_add_cancel] at this
  exact this

/-- One step of 60 degrees about the origin, then a translation by `v`. -/
def swing (v : Node) (π : Equiv.Perm (Fin 3)) : Motion where
  T x := (-x.2, x.1 + x.2) + v
  τ := 1
  π := π
  add x d := by
    have : ∀ d, ((-(dirVec d).2, (dirVec d).1 + (dirVec d).2) : Node) = dirVec (d + 1) := by decide
    rw [← this]
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  inj x y h := by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_add, Prod.snd_add] at h1 h2
    ext <;> omega

/-- Four steps of 60 degrees about the origin; they exchange the two bent starts, and the names 0 and 2. -/
def swap4 : Motion where
  T x := (x.2, -x.1 - x.2)
  τ := 4
  π := Equiv.swap 0 2
  add x d := by
    have : ∀ d, (((dirVec d).2, -(dirVec d).1 - (dirVec d).2) : Node) = dirVec (d + 4) := by decide
    rw [← this]
    ext
    · rfl
    · simp only [Prod.fst_add, Prod.snd_add]; ring
  inj x y h := by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only at h1 h2
    ext <;> omega

/-- 0 becomes 1, 1 becomes 2, 2 becomes 0. -/
def round3 : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

theorem two_one {P : Algo} (h2 : P.colours = 2) {c : Fin (P.extra + 1)} (hc : c ≠ 0) : c = 1 := by
  have he : P.extra = 1 := by unfold Algo.colours at h2; omega
  obtain ⟨n, rule, out⟩ := P
  subst he
  change Fin 2 at c
  change c = (1 : Fin 2)
  change c ≠ (0 : Fin 2) at hc
  omega

/-- The places of the first victim that are next to `(1,0)` and not next to the origin. -/
def Far (r : Node) : Prop := r = (2, 0) ∨ r = (1, 1) ∨ r = (2, -1)

theorem far_trip {r : Node} (h : Far r) : Trip r (0, 0) (1, 0) := by
  rcases h with rfl | rfl | rfl <;> decide

/-- The end of the straight start and a far place have no common neighbour. -/
theorem far_apart {r : Node} (h : Far r) (d e : ZMod 6) : (-1, 0) + dirVec d ≠ r + dirVec e := by
  rcases h with rfl | rfl | rfl <;> revert d e <;> decide

end TwoColourBentOpen

/-- **The openings of two colours.** `P` has two colours, solves every admitted world, at most one of two
survivors ever moves, and nobody first expands toward an occupied node. Then
* on the straight start the middle takes colour 1 in every rotation, or an end does (the two ends see the same
  up to a half-turn);
* on the bent start the middle does, or the end before the bend, or the end after it;
* there is one node `x` such that, whenever particle 1 on the origin has taken colour 1 and particle 2 on
  `(1,0)` has colour 0, particle 0 enters no free node but `x`, from any of its six places, in any rotation.
The coordinates put the particle that recolours on the origin. -/
theorem twoColourBentOpen_cases (P : Algo) (h2 : P.colours = 2) (hP : TwoColourSearching.OneSearches P)
    (hS : ∀ w : World, w.Admitted → Solves .exact P w) (hB : ¬ TwoColourBentOpen.Blocked P) :
    (TwoColourBentOpen.Marks P (-1, 0) (1, 0) 1 ∨ TwoColourBentOpen.Marks P (2, 0) (1, 0) 1) ∧
    ((TwoColourBentOpen.Marks P (-1, 1) (1, 0) 1 ∧ TwoColourBentOpen.Marks P (0, -1) (1, 0) 1) ∨
      TwoColourBentOpen.Marks P (1, 1) (1, 0) 1 ∨ TwoColourBentOpen.Marks P (2, -1) (1, 0) 1) ∧
    ∃ x, ∀ r, TwoColourBentOpen.Trip r (0, 0) (1, 0) → TwoColourBentOpen.Marks P r (1, 0) 1 →
      ∀ (f : ZMod 6) (y : Node),
        (decision P Fresh.field (TwoColourBentOpen.team P r (1, 0) 1) 0 ⟨f, false⟩).2 = .toward y →
        y ≠ (0, 0) → y ≠ (1, 0) → y = x := by
  open TwoColourBentOpen TwoColourStayers TwoColourExact in
  have key : ∀ {r q}, Trip r (0, 0) q → ∃ m, ∀ ρ : ZMod 6,
      decision P Fresh.field (team P r q 0) m ⟨ρ, false⟩ = (some 1, .stay) := by
    intro r q ht
    obtain ⟨m, hm⟩ := twoColourBentOpen_list P hP hS ht
    refine ⟨m, fun ρ => ?_⟩
    rcases hm ρ with ⟨c, hc, h⟩ | ⟨j, hj, h⟩
    · rw [h, two_one h2 hc]
    · exact absurd ⟨r, q, m, j, ρ, ht, hj, h⟩ hB
  refine ⟨?_, ?_, ?_⟩
  · have ht : Trip (-1, 0) (0, 0) (1, 0) := by decide
    obtain ⟨m, hm⟩ := key ht
    fin_cases m
    · exact Or.inr (marks_move (named (shift (1, 0)) round3) rfl ht (by decide) (by decide) hm)
    · exact Or.inl hm
    · exact Or.inr (marks_move (halfTurn (1, 0) 1 2) (by decide) ht (by decide) (by decide) hm)
  · have ht : Trip (-1, 1) (0, 0) (1, 0) := by decide
    obtain ⟨m, hm⟩ := key ht
    fin_cases m
    · exact Or.inr (Or.inl (marks_move (swing (1, 0) round3) rfl ht (by decide) (by decide) hm))
    · exact Or.inl ⟨hm, marks_move swap4 (m := 1) (by decide) ht (by decide) (by decide) hm⟩
    · exact Or.inr (Or.inr (marks_move (halfTurn (1, 0) 1 2) (by decide) ht (by decide) (by decide) hm))
  · by_cases h : ∃ r x, Takes P r (1, 0) 1 x
    · obtain ⟨r, x, h⟩ := h
      exact ⟨x, fun r' ht hm f y hy y0 y1 => one_target hP hS h ⟨ht, Or.inr hm, ⟨f, hy⟩, y0, y1⟩⟩
    · push Not at h
      exact ⟨(0, 0), fun r' ht hm f y hy y0 y1 => absurd ⟨ht, Or.inr hm, ⟨f, hy⟩, y0, y1⟩ (h r' y)⟩

/-- **After the bent start has been opened by an end.** On the straight start the middle takes the colour `c`
in every rotation, and then an end enters a free node (as `opener` does). On another start, bent (or
straight, `r = (2,0)`), an end on the origin takes `c` in every rotation; its neighbour is on `(1,0)` and the
other end on `r`. Then that other end enters no free node, in any rotation; and the next to act, in every
rotation, is the middle particle, or it is that other end, which recolours or is blocked. -/
theorem twoColourBentOpen_second (P : Algo) (hP : TwoColourSearching.OneSearches P)
    (hS : ∀ w : World, w.Admitted → Solves .exact P w) {c : Fin (P.extra + 1)} {x r : Node} {f : ZMod 6}
    (h3 : TwoColourBentOpen.Marks P (-1, 0) (1, 0) c)
    (hx : (decision P Fresh.field (TwoColourBentOpen.team P (-1, 0) (1, 0) c) 0 ⟨f, false⟩).2 = .toward x)
    (h0 : x ≠ (0, 0)) (hr : TwoColourBentOpen.Far r) (hm : TwoColourBentOpen.Marks P r (1, 0) c) :
    (∀ (f' : ZMod 6) (y : Node),
      (decision P Fresh.field (TwoColourBentOpen.team P r (1, 0) c) 0 ⟨f', false⟩).2 = .toward y → y = (1, 0)) ∧
    ((∀ ρ, TwoColourBentOpen.Acts P (TwoColourBentOpen.team P r (1, 0) c) 0 ρ) ∨
      ∀ ρ, TwoColourBentOpen.Acts P (TwoColourBentOpen.team P r (1, 0) c) 2 ρ) := by
  open TwoColourBentOpen TwoColourWalkers in
  refine ⟨fun f' y hy => ?_, second hS (far_trip hr) hm⟩
  by_contra y1
  obtain ⟨d, hd⟩ := toward_next hx
  obtain ⟨e, he⟩ := toward_next hy
  change x = (-1, 0) + dirVec d at hd
  change y = r + dirVec e at he
  have x1 : x ≠ (1, 0) := by
    rw [hd]; clear * -; revert d; decide
  have y0 : y ≠ (0, 0) := by
    rw [he]; clear * - hr
    rcases hr with rfl | rfl | rfl <;> revert e <;> decide
  have := one_target hP hS ⟨by decide, Or.inr h3, ⟨f, hx⟩, h0, x1⟩
    ⟨far_trip hr, Or.inr hm, ⟨f', hy⟩, y0, y1⟩
  rw [hd, he] at this
  exact far_apart hr d e this.symm

/-- **A class of opener-like rules that fails.** The middle of the straight start takes the colour `c` in every
rotation and an end then enters a free node. On a bent start (or on the straight one) an end takes `c` in
every rotation, and then the other end enters a free node. The survivors are the same, a particle of colour
`c` next to one of colour 0, but the two targets differ. Any number of colours. -/
theorem twoColourBentOpen_ends_fails (P : Algo) (hP : TwoColourSearching.OneSearches P)
    {c : Fin (P.extra + 1)} {x y r : Node} {f f' : ZMod 6}
    (h3 : TwoColourBentOpen.Marks P (-1, 0) (1, 0) c)
    (hx : (decision P Fresh.field (TwoColourBentOpen.team P (-1, 0) (1, 0) c) 0 ⟨f, false⟩).2 = .toward x)
    (h0 : x ≠ (0, 0)) (hr : TwoColourBentOpen.Far r) (hm : TwoColourBentOpen.Marks P r (1, 0) c)
    (hy : (decision P Fresh.field (TwoColourBentOpen.team P r (1, 0) c) 0 ⟨f', false⟩).2 = .toward y)
    (h1 : y ≠ (1, 0)) : ∃ w : World, w.Admitted ∧ ¬ Solves .exact P w := by
  by_contra hcon
  push Not at hcon
  exact h1 ((twoColourBentOpen_second P hP hcon h3 hx h0 hr hm).1 f' y hy)

namespace TwoColourBentOpen

open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourOpens TwoColourSearching
open TwoColourFixedTarget

/-! ## `opener`, and a rule of the class that fails -/

/-- **`opener` fails**, because nobody acts on a bent start. -/
theorem opener_fails : ∃ w : World, w.Admitted ∧ ¬ Solves .exact opener w :=
  twoColourBentOpen_quiet_fails opener (r := (-1, 1)) (q := (1, 0)) (by decide) (fun _ => 0) (by decide +kernel)

/-- The middle of a straight start, and one end of a bent start, take colour 1 if the others have colour 0. A
particle that sees both colours goes straight away from its neighbour. Everybody else stays. -/
def pivotRule (v : View 2) : Option (Fin 2) × Silbot.Action :=
  if ∃ a b, a ≠ b ∧ v.near a = .contracted 0 ∧ (v.near b = .contracted 0 ∧ b = a + 3 ∨
      v.far a b = .contracted 0 ∧ b = a + 1) then (some 1, .stay)
  else match dirs.find? fun a => decide (v.near a = .contracted 1 ∧ ∃ d e, v.far d e = .contracted 0) with
    | some a => (none, .expand (a + 3))
    | none => match dirs.find? fun a => decide (v.near a = .contracted 0 ∧ ∃ d e, v.far d e = .contracted 1) with
      | some a => (none, .expand (a + 3))
      | none => (none, .stay)

/-- The algorithm with this rule and the output rule of `relay`. -/
abbrev pivot : Algo := ⟨1, pivotRule, relayOut⟩

theorem pivot_settled : Settled pivot := by
  intro A s o i j k hij hik hjk hi hj hk _ _
  have two : ∀ {x y : Node} {a b : Fin 2}, a ≠ b → cell A s (s.shape i).head o x = .contracted a →
      cell A s (s.shape i).head o y = .contracted b → False := by
    intro x y a b hab h1 h2
    obtain ⟨m, m1, m2, m3, m4⟩ := cell_live h1
    obtain ⟨n, n1, n2, n3, n4⟩ := cell_live h2
    have only : ∀ l, s.alive l = true → (s.shape l).head ≠ (s.shape i).head → l = j := by
      intro l hl hne
      rcases three hij hik hjk l with rfl | rfl | rfl
      · exact absurd rfl hne
      · rfl
      · rw [hk] at hl; exact nomatch hl
    have e1 := only m m1 (m2 ▸ m3)
    have e2 := only n n1 (n2 ▸ n3)
    rw [e1] at m4
    rw [e2] at n4
    exact hab (m4.symm.trans n4)
  unfold decision
  split_ifs
  · change resolve _ _ _ (pivotRule _).2 = _
    unfold pivotRule
    split_ifs with h1
    · rfl
    · split
      · rename_i a ha
        have := List.find?_some ha
        simp only [decide_eq_true_eq] at this
        obtain ⟨h1, d, e, h2⟩ := this
        exact (two (by decide) h1 h2).elim
      · split
        · rename_i a ha
          have := List.find?_some ha
          simp only [decide_eq_true_eq] at this
          obtain ⟨h1, d, e, h2⟩ := this
          exact (two (by decide) h1 h2).elim
        · rfl

theorem pivot_stays : (pivot.rule (seesNobody _)).2 = .stay := by
  have h1 : ¬ ∃ a b, a ≠ b ∧ (seesNobody 2).near a = .contracted 0 ∧ ((seesNobody 2).near b = .contracted 0 ∧
      b = a + 3 ∨ (seesNobody 2).far a b = .contracted 0 ∧ b = a + 1) := by decide
  have h2 : (dirs.find? fun a => decide ((seesNobody 2).near a = .contracted 1 ∧
      ∃ d e, (seesNobody 2).far d e = .contracted 0)) = none := by decide
  have h3 : (dirs.find? fun a => decide ((seesNobody 2).near a = .contracted 0 ∧
      ∃ d e, (seesNobody 2).far d e = .contracted 1)) = none := by decide
  change (pivotRule (seesNobody 2)).2 = _
  unfold pivotRule
  rw [ite_eq_right h1, h2, h3]

theorem pivot_marks : ∀ g : ZMod 6,
    decision pivot Fresh.field (team pivot (-1, 0) (1, 0) 0) 1 ⟨g, false⟩ = (some 1, .stay) ∧
    decision pivot Fresh.field (team pivot (1, 1) (1, 0) 0) 1 ⟨g, false⟩ = (some 1, .stay) := by decide +kernel

theorem pivot_goes :
    (decision pivot Fresh.field (team pivot (-1, 0) (1, 0) 1) 0 ⟨0, false⟩).2 = .toward (-2, 0) ∧
    (decision pivot Fresh.field (team pivot (1, 1) (1, 0) 1) 0 ⟨0, false⟩).2 = .toward (1, 2) := by
  decide +kernel

/-- **The class of `twoColourBentOpen_ends_fails` is not empty**: `pivot` has two colours, is a stayer, at most
one of its survivors moves (in fact none does), and it satisfies all the hypotheses, so it fails. -/
theorem pivot_fails : pivot.colours = 2 ∧ (pivot.rule (seesNobody _)).2 = .stay ∧ OneSearches pivot ∧
    ∃ w : World, w.Admitted ∧ ¬ Solves .exact pivot w :=
  ⟨rfl, pivot_stays, settled_one pivot_settled, twoColourBentOpen_ends_fails pivot
    (settled_one pivot_settled) (fun g => (pivot_marks g).1) pivot_goes.1 (by decide) (Or.inr (Or.inl rfl))
    (fun g => (pivot_marks g).2) pivot_goes.2 (by decide)⟩

end TwoColourBentOpen

end MobilityMatters.Survey.BlackHoleSearchAmoebots

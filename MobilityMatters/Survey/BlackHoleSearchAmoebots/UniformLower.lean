module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.Lower

@[expose] public section

/-!
# One colour does not suffice for exact black hole search: Theorem 3 of [DiLuna2026Proximity]

Hub task #6812 (Step-1 contract and coordinator ruling of 23 Dec 2026). Model: `ParticleModel.lean`,
unchanged, with its declared restrictions (three particles, no Δ start, "exact" means that every
survivor names the black hole). Source: arXiv 2611.12170v1; pages are PDF pages.

| Source | Lean name | Status |
|---|---|---|
| Theorem 3 (p. 5): "With 3 particles and 1 color, it is impossible to identify the black hole vertex, even though particles share a common chirality" | `thm3_fresh` | PROVED, with rotations chosen anew at each look (ruling R1) |
| Theorem 3 with rotations fixed for the whole run | `thm3` (`Lower.lean`) | PROVED in `OneColourFixed.lean` (`oneColourFixed_thm3`, hub task #7367); not proved in this file |
| Corollary 2, second half (p. 6): 3 particles, 1 colour, proximity goal | `cor2_three_one_fresh`; fixed rotations: `cor2_three_one` | STATED ONLY |
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4_fresh`; fixed rotations: `thm4` | STATED ONLY |
| proof of Theorem 3, "they continue to ignore the precise location of the BH, since they have the same view" (p. 5) | `Fresh.equal_views_name_hole` | the step is REFUTED, not the theorem |
| proof of Theorem 3, one survivor expanded toward the other "can only happen" after "two particles expanded toward the same one" (p. 5) | `Fresh.blocked_survivor` | the step is REFUTED, not the theorem |
| fresh rotations against fixed rotations | `SolvesFresh.solves`, `cor2_three_one_fresh_of`, `thm4_fresh_of` | PROVED |
| an admitted instance; admissible runs; a solver of one instance | `line_admitted`; `exists_freshAdmissible`; `fitted_solvesFresh` (on `near`) | PROVED |

## The frames

In `ParticleModel.lean` the adversary fixes the rotation of each particle for the whole run. A rule
reads local labels, so each particle then owns a private compass: a lone particle with the rule
"expand in direction 0" walks straight for ever. The source does not say outright whether the
rotations are fixed. Its proofs assume that a particle has no compass: isolated particles are
"oscillating between just a few vertices being disoriented" (Theorem 2, p. 5), and the boundary "is
approached in the same way as before and particles only share chirality" (Theorem 4, p. 6). So
`SolvesFresh` lets the adversary choose the rotations again at every event, always with a common
chirality, and asks that the output is right in every frame. `SolvesFresh` implies `Solves`; the
converse is not claimed.

`thm3_fresh` is about all algorithms of the model. In particular the rule may keep its colour (`none`)
and may treat the six frames differently, and the output may name nodes outside `N₂(p)`.

## The proof of `thm3_fresh` (it is not the proof of the source)

Start with `y`, `m`, `z` in a line, far from the boundary (`Fresh.line`, 25 × 25 nodes).

* **Two survivors.** `win_single`: one survivor loses, because its view is symmetric. `win_mirror`:
  two contracted survivors have equal views in opposite frames, so the adversary keeps them opposite
  to each other, and they lose unless the black hole is their midpoint (`win_adjacent`, `win_pair`).
  `win_or_names`: if one is expanded toward the other, they lose or the black hole is at the one
  displacement that the output names there; so this view can be right for one node only
  (`Names.unique`). `win_both`: if both are expanded toward the node between them, they lose.
* **Three particles.** Suppose that no black hole defeats the algorithm. The ends stay
  (`end_stays`), so `m` expands toward an end, and the adversary makes it `z` (`first`). From then on
  `z` stays (`z_still`), so `m` is blocked. Only `y` can move. If it enters a new node `w`, that is
  the node named by the output of `win_or_names`. A second new node would have to be named too
  (`y_dies`), so `y` stays, is blocked behind `m` (`y_not_in`), or oscillates between two nodes. In
  each case at most one new node is ever entered, and the algorithm is wrong for a black hole
  elsewhere (`no_still`).

This settles step (iii) of the contract. No search is used: every `decide` checks a fact about given
configurations, over directions and frames.

## What is open, and what was tried

Corollary 2 and Theorem 4 are neither proved nor refuted here. The printed proofs have the gap
recorded in `Lower.lean`. The proof above does not carry over, because its lemmas on survivors are
false there:
* for the proximity goal one survivor next to the black hole can meet the goal
  (`Fresh.single_meets_proximity`), so `win_single` fails;
* with two colours, two contracted neighbours of different colours can both name the black hole
  (`Fresh.adjacent_meets_exact`), so `win_adjacent` fails.

Moreover #6801 found straight-line modes in the interior for both cases, so a start far from the
boundary may not be enough, and a proof would have to follow the particles along the boundary.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

/-! ## Rotations chosen anew at each look -/

/-- A run in which the adversary chooses the rotations again at every event. -/
structure FreshRun where
  ev : ℕ → Silbot.Event (Fin 3)
  orient : ℕ → Fin 3 → LocalOrientation

/-- The events of the run, with the rotations of time `0`. Only the events are used. -/
def FreshRun.events (r : FreshRun) : Silbot.Run (Fin 3) := ⟨r.ev, r.orient 0⟩

/-- The states of a run from a given state. -/
noncomputable def freshFrom (P : Algo) (w : World) (r : FreshRun) (s : State (P.extra + 1)) :
    ℕ → State (P.extra + 1)
  | 0 => s
  | t + 1 => (freshFrom P w r s t).step P w (r.orient t) (r.ev t)

/-- **The admissible fresh runs**: at every time the frames have a common chirality; the phase
discipline and fairness are those of `Admissible`. -/
def FreshAdmissible (P : Algo) (w : World) (r : FreshRun) : Prop :=
  (∀ t, CommonChirality (r.orient t)) ∧ Phased r.events (freshFrom P w r (initial P w)) ∧
    Silbot.Fair r.events

/-- Some particle is alive, and every survivor meets the goal in every frame of the common
chirality. -/
def FreshGood (g : Goal) (P : Algo) (w : World) (s : Config (P.extra + 1)) : Prop :=
  (∃ i, s.alive i = true) ∧
    ∀ i, s.alive i = true → ∀ o : LocalOrientation, o.flip = false → GoalAt P w s i o g

/-- The run from `s` is solved from time `t` on. -/
def FreshSolvedFrom (g : Goal) (P : Algo) (w : World) (r : FreshRun) (s : State (P.extra + 1))
    (t : ℕ) : Prop :=
  (∀ u ≥ t, (freshFrom P w r s u).cfg = (freshFrom P w r s t).cfg) ∧
    FreshGood g P w (freshFrom P w r s t).cfg

/-- **The algorithm solves the instance when no particle keeps a compass.** -/
def SolvesFresh (g : Goal) (P : Algo) (w : World) : Prop :=
  ∀ r, FreshAdmissible P w r → ∃ t, FreshSolvedFrom g P w r (initial P w) t

/-- A run with fixed rotations is a fresh run. -/
def constFrames (r : Silbot.Run (Fin 3)) : FreshRun := ⟨r.ev, fun _ => r.orient⟩

theorem freshFrom_const (P : Algo) (w : World) (r : Silbot.Run (Fin 3)) (t : ℕ) :
    freshFrom P w (constFrames r) (initial P w) t = states P w r t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [freshFrom, states, ih]; rfl

theorem constFrames_admissible {P : Algo} {w : World} {r : Silbot.Run (Fin 3)}
    (h : Admissible P w r) : FreshAdmissible P w (constFrames r) := by
  refine ⟨fun _ => h.1, ?_, h.2.2⟩
  intro t i ha
  rw [freshFrom_const] at ha ⊢
  exact h.2.1 t i ha

/-- **The bridge**: an algorithm that solves an instance with fresh rotations solves it with fixed
rotations. So a lower bound for fixed rotations implies the one for fresh rotations, and an upper
bound for fresh rotations implies the one for fixed rotations. -/
theorem SolvesFresh.solves {g : Goal} {P : Algo} {w : World} (h : SolvesFresh g P w) :
    Solves g P w := by
  intro r hr
  obtain ⟨t, hq, ha, hg⟩ := h _ (constFrames_admissible hr)
  simp only [freshFrom_const] at hq ha hg
  exact ⟨t, ha, hq, fun i hi => hg i hi _ (hr.1 i)⟩

/-- Every algorithm has an admissible fresh run on every world. -/
theorem exists_freshAdmissible (P : Algo) (w : World) : ∃ r, FreshAdmissible P w r :=
  ⟨_, constFrames_admissible (exists_admissible P w)⟩

/-! ## Finite pieces of a run, and traps -/

namespace Fresh

section Engine
variable (P : Algo) (w : World)

/-- An event with the common rotation used for it. -/
abbrev Ev := Silbot.Event (Fin 3) × ZMod 6

/-- One event. -/
noncomputable def stp (s : State (P.extra + 1)) (e : Ev) : State (P.extra + 1) :=
  s.step P w (fun _ => ⟨e.2, false⟩) e.1

/-- The event respects the phase discipline. -/
def OkE (s : State (P.extra + 1)) (e : Ev) : Prop := ∀ i, s.cfg.alive i = true →
  (e.1 = .look i → s.pending i = none) ∧ (e.1 = .move i → s.pending i ≠ none)

/-- The state after a list of events. -/
noncomputable def runL (s : State (P.extra + 1)) (l : List Ev) : State (P.extra + 1) :=
  l.foldl (stp P w) s

/-- Every event of the list respects the phase discipline. -/
def OkL : State (P.extra + 1) → List Ev → Prop
  | _, [] => True
  | s, e :: l => OkE P s e ∧ OkL (stp P w s e) l

theorem runL_append (s : State (P.extra + 1)) (l m : List Ev) :
    runL P w s (l ++ m) = runL P w (runL P w s l) m := by simp [runL]

theorem okL_append {s : State (P.extra + 1)} {l m : List Ev} (h : OkL P w s l)
    (h' : OkL P w (runL P w s l) m) : OkL P w s (l ++ m) := by
  induction l generalizing s with
  | nil => exact h'
  | cons e l ih => exact ⟨h.1, ih h.2 h'⟩

/-- **The adversary defeats the algorithm from the state `s`**: some fair continuation is never
solved (exact goal). -/
def Lose (s : State (P.extra + 1)) : Prop :=
  ∃ r : FreshRun, (∀ t, CommonChirality (r.orient t)) ∧ Phased r.events (freshFrom P w r s) ∧
    Silbot.Fair r.events ∧ ∀ t, ¬ FreshSolvedFrom .exact P w r s t

theorem Lose.step {s : State (P.extra + 1)} {e : Ev} (he : OkE P s e) (h : Lose P w (stp P w s e)) :
    Lose P w s := by
  obtain ⟨r, hc, hp, hf, hn⟩ := h
  let r' : FreshRun := ⟨fun t => Nat.casesOn t e.1 r.ev,
    fun t => Nat.casesOn t (fun _ => ⟨e.2, false⟩) r.orient⟩
  have hs : ∀ t, freshFrom P w r' s (t + 1) = freshFrom P w r (stp P w s e) t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih => rw [freshFrom, ih]; rfl
  refine ⟨r', ?_, ?_, ?_, ?_⟩
  · intro t
    cases t with
    | zero => exact fun _ => rfl
    | succ t => exact hc t
  · intro t i ha
    cases t with
    | zero => exact he i ha
    | succ t => rw [hs] at ha ⊢; exact hp t i ha
  · intro i t
    obtain ⟨⟨u, hu, h1⟩, ⟨v, hv, h2⟩⟩ := hf i t
    exact ⟨⟨u + 1, by omega, h1⟩, ⟨v + 1, by omega, h2⟩⟩
  · rintro t ⟨hq, hg⟩
    refine hn t ⟨fun u hu => ?_, ?_⟩
    · rw [← hs, ← hs, hq (u + 1) (by omega), hq (t + 1) (by omega)]
    · rw [← hs, hq (t + 1) (by omega)]; exact hg

theorem Lose.of_list {s : State (P.extra + 1)} {l : List Ev} (hl : OkL P w s l)
    (h : Lose P w (runL P w s l)) : Lose P w s := by
  induction l generalizing s with
  | nil => exact h
  | cons e l ih => exact (ih hl.2 h).step P w hl.1

/-- **Traps.** `Z` is a set of states. From each of them a finite piece of a run leads back to `Z`,
gives every particle a look and a move, and either starts in a configuration that does not meet the
goal or changes the configuration on the way. Then the adversary wins from `Z`. -/
theorem lose_of_trap (Z : State (P.extra + 1) → Prop)
    (h : ∀ s, Z s → ∃ l, OkL P w s l ∧ Z (runL P w s l) ∧
      (∀ i, (∃ k, (Silbot.Event.look i, k) ∈ l) ∧ ∃ k, (Silbot.Event.move i, k) ∈ l) ∧
      (¬ FreshGood .exact P w s.cfg ∨ ∃ n, (runL P w s (l.take n)).cfg ≠ s.cfg))
    {s : State (P.extra + 1)} (hs : Z s) : Lose P w s := by
  classical
  choose! B hB1 hB2 hB3 hB4 using h
  let nx : State (P.extra + 1) × List Ev → State (P.extra + 1) × List Ev := fun x =>
    match x.2 with
    | [] => (x.1, B x.1)
    | e :: l => (stp P w x.1 e, l)
  let X : ℕ → State (P.extra + 1) × List Ev := fun t => nx^[t] (s, [])
  have hX : ∀ t, X (t + 1) = nx (X t) := fun t => Function.iterate_succ_apply' _ _ _
  let cur : ℕ → Ev := fun t => ((X t).2.head?).getD (.idle, 0)
  let r : FreshRun := ⟨fun t => (cur t).1, fun t _ => ⟨(cur t).2, false⟩⟩
  have hst : ∀ t, freshFrom P w r s t = (X t).1 := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [freshFrom, ih, hX]
      change stp P w (X t).1 (cur t) = _
      rcases hx : (X t).2 with _ | ⟨e, l⟩
      · simp [cur, nx, hx, stp, State.step]
      · simp [cur, nx, hx]
  have hinv : ∀ t, OkL P w (X t).1 (X t).2 ∧ Z (runL P w (X t).1 (X t).2) := by
    intro t
    induction t with
    | zero => exact ⟨trivial, hs⟩
    | succ t ih =>
      rw [hX]
      rcases hx : (X t).2 with _ | ⟨e, l⟩
      · rw [hx] at ih
        have hz : Z (X t).1 := ih.2
        simp only [nx, hx]
        exact ⟨hB1 _ hz, hB2 _ hz⟩
      · rw [hx] at ih
        simp only [nx, hx]
        exact ⟨ih.1.2, ih.2⟩
  have hadv : ∀ n t, n ≤ (X t).2.length → (X (t + n)).1 = runL P w (X t).1 ((X t).2.take n) ∧
      (X (t + n)).2 = (X t).2.drop n := by
    intro n
    induction n with
    | zero => intro t _; exact ⟨by simp [runL], by simp⟩
    | succ n ih =>
      intro t hn
      rcases hx : (X t).2 with _ | ⟨e, l⟩
      · simp [hx] at hn
      · have h1 : X (t + 1) = (stp P w (X t).1 e, l) := by rw [hX]; simp only [nx, hx]
        have h2 := ih (t + 1) (by rw [h1]; simp only [hx, List.length_cons] at hn; simp; omega)
        rw [h1] at h2
        rw [show t + (n + 1) = t + 1 + n by omega]
        exact ⟨by rw [h2.1]; rfl, by rw [h2.2]; rfl⟩
  have hbd : ∀ t, ∃ u ≥ t, (X u).2 = [] := fun t =>
    ⟨t + (X t).2.length, by omega, by rw [(hadv _ t le_rfl).2]; simp⟩
  have hblock : ∀ u, (X u).2 = [] → Z (X u).1 ∧ X (u + 1) = ((X u).1, B (X u).1) := by
    intro u hu
    have := (hinv u).2
    rw [hu] at this
    exact ⟨this, by rw [hX]; simp only [nx, hu]⟩
  have hocc : ∀ t e, (∀ s, Z s → ∃ k, (e, k) ∈ B s) → ∃ u ≥ t, r.ev u = e := by
    intro t e he
    obtain ⟨u, hu, h0⟩ := hbd t
    obtain ⟨hz, h1⟩ := hblock u h0
    obtain ⟨k, hk⟩ := he _ hz
    obtain ⟨a, c, hac⟩ := List.append_of_mem hk
    have h2 := (hadv a.length (u + 1) (by rw [h1, hac]; simp)).2
    rw [h1, hac] at h2
    refine ⟨u + 1 + a.length, by omega, ?_⟩
    change (cur _).1 = e
    simp [cur, h2]
  refine ⟨r, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro t i ha
    rw [hst] at ha ⊢
    have hok := (hinv t).1
    change (((cur t).1 = _ → _) ∧ ((cur t).1 = _ → _))
    rcases hx : (X t).2 with _ | ⟨e, l⟩
    · simp [cur, hx]
    · rw [hx] at hok
      simpa [cur, hx] using hok.1 i ha
  · intro i t
    exact ⟨hocc t _ fun s hz => (hB3 s hz i).1, hocc t _ fun s hz => (hB3 s hz i).2⟩
  · rintro t ⟨hq, hg⟩
    obtain ⟨u, hu, h0⟩ := hbd t
    obtain ⟨hz, h1⟩ := hblock u h0
    have hcu := hq u hu
    rw [hst u] at hcu
    rcases hB4 _ hz with hb | ⟨n, hn⟩
    · exact hb (hcu ▸ hg)
    · apply hn
      by_cases hle : n ≤ (B (X u).1).length
      · have h2 := (hadv n (u + 1) (by rw [h1]; exact hle)).1
        rw [h1] at h2
        rw [← h2, ← hst, hq _ (by omega), hcu]
      · have h2 := (hadv (B (X u).1).length (u + 1) (by rw [h1])).1
        rw [h1] at h2
        rw [List.take_of_length_le (by omega)]
        rw [List.take_length] at h2
        rw [← h2, ← hst, hq _ (by omega), hcu]

end Engine
end Fresh

/-- The solver of the world `near` also works with fresh rotations. -/
theorem fitted_solvesFresh (g : Goal) : SolvesFresh g fitted near := by
  rintro r ⟨ho, -, hf⟩
  have hinv : ∀ t, Inv (freshFrom fitted near r (initial fitted near) t) (phase r.events t) := by
    intro t
    induction t with
    | zero => exact inv_states r.events (ho 0) 0
    | succ t ih => exact inv_step ih _ (ho t) _
  obtain ⟨t, ht⟩ := phase_reaches r.events hf 4 le_rfl
  have hlast : ∀ u ≥ t, (freshFrom fitted near r (initial fitted near) u).cfg = cfgDead := by
    intro u hu
    have h4 : phase r.events u = 4 := by
      have h1 : (phase r.events t).val ≤ (phase r.events u).val := phase_mono r.events hu
      have h2 := (phase r.events u).isLt
      exact Fin.ext (by show (phase r.events u).val = 4; omega)
    have := (hinv u).cfg
    rw [h4] at this
    exact this
  refine ⟨t, fun u hu => (hlast u hu).trans (hlast t le_rfl).symm, ?_⟩
  rw [hlast t le_rfl]
  refine ⟨⟨0, rfl⟩, fun i hi o hoo => ?_⟩
  have hn := fitted_names_hole i hi o.rot
  rw [← oriented hoo] at hn
  cases g with
  | exact => exact hn
  | proximity =>
    refine ⟨?_, ?_⟩
    · show (2, 0) ∈ candidates fitted rhombus cfgDead i o
      rw [hn]; exact Finset.mem_singleton_self _
    · intro x hx
      change x ∈ candidates fitted rhombus cfgDead i o at hx
      rw [hn, Finset.mem_singleton] at hx
      subst hx
      refine ⟨?_, 2, rfl, 5, by decide⟩
      clear hn; revert i; decide

namespace Fresh

/-! ## One colour: configurations without labels for the dead -/

deriving instance DecidableEq for Matter.Amp

/-- The area of the lower bound: the rhombus with 25 nodes on each side. -/
def field : Area := ⟨-12, 12, -12, 12, -24, 24⟩

/-- The world of the lower bound: a straight start in the centre, the black hole at `b`. -/
def line (b : Node) : World := ⟨field, b, ![(-1, 0), (0, 0), (1, 0)]⟩

/-- The shapes of the living particles; `none` for a destroyed particle. -/
abbrev Conf := Fin 3 → Option Silbot.Shape

/-- The configuration with these living particles. -/
def full (f : Conf) : Config 1 :=
  ⟨fun i => (f i).getD ⟨(0, 0), none⟩, fun _ => 0, fun i => (f i).isSome⟩

/-- What particle `i` sees when its label `0` points in direction `k`. -/
def vw (f : Conf) (i : Fin 3) (k : ZMod 6) : View 1 := look field (full f) i ⟨k, false⟩

/-- The node is occupied. -/
def Occ (f : Conf) (t : Node) : Prop := ∃ j, (f j).map (·.head) = some t

/-- The edge is occupied. -/
def Edg (f : Conf) (h t : Node) : Prop := ∃ j, f j = some ⟨h, some t⟩ ∨ f j = some ⟨t, some h⟩

instance (f : Conf) (t : Node) : Decidable (Occ f t) := by unfold Occ; infer_instance
instance (f : Conf) (h t : Node) : Decidable (Edg f h t) := by unfold Edg; infer_instance

/-- The new shape of a particle of shape `S` that executes the decision `a`. -/
def mv (f : Conf) (S : Silbot.Shape) (a : Silbot.Decision) : Silbot.Shape :=
  match S.tail, a with
  | some w, _ => if Occ f w then S else ⟨w, none⟩
  | none, .stay => S
  | none, .toward w => if (∃ d, w = S.head + dirVec d) ∧ ¬ Edg f S.head w then ⟨S.head, some w⟩ else S

/-- The configuration after `i` executes the decision `a`, with the black hole at `b`. -/
def push (b : Node) (f : Conf) (i : Fin 3) (a : Silbot.Decision) : Conf :=
  match f i with
  | none => f
  | some S => Function.update f i (if (mv f S a).head = b then none else some (mv f S a))

section OneColour
variable (rule : View 1 → Option (Fin 1) × Silbot.Action) (out : View 1 → Finset (List (ZMod 6)))

/-- The one-colour algorithm with this rule and this output. -/
abbrev alg : Algo := ⟨0, rule, out⟩

/-- The decision of particle `i` in frame `k`. -/
def want (f : Conf) (i : Fin 3) (k : ZMod 6) : Silbot.Decision :=
  match f i with
  | none => .stay
  | some S => if S.tail = none then resolve field S ⟨k, false⟩ (rule (vw f i k)).2 else .stay

/-- The state has the living particles `f` and the pending decisions `p`. -/
def Rel (s : State 1) (f : Conf) (p : Fin 3 → Option Silbot.Decision) : Prop :=
  (∀ i, s.cfg.alive i = (f i).isSome) ∧ (∀ i S, f i = some S → s.cfg.shape i = S) ∧
    ∀ i, f i ≠ none → (s.pending i).map (·.2) = p i

variable {rule out}

theorem look_full {s : Config 1} {f : Conf} (ha : ∀ i, s.alive i = (f i).isSome)
    (hs : ∀ i S, f i = some S → s.shape i = S) {i : Fin 3} (hi : f i ≠ none)
    (o : LocalOrientation) : look field s i o = look field (full f) i o := by
  have hsh : ∀ j, f j ≠ none → s.shape j = (full f).shape j := by
    intro j hj
    obtain ⟨S, hS⟩ := Option.ne_none_iff_exists'.1 hj
    rw [hs j S hS]; simp [full, hS]
  have hat : ∀ x, s.at x = (full f).at x := by
    intro x
    unfold Config.at
    congr 1
    funext j
    by_cases hj : f j = none
    · simp [ha, full, hj]
    · rw [hsh j hj, ha]; rfl
  have hc : ∀ u x, cell field s u o x = cell field (full f) u o x := by
    intro u x
    unfold cell
    rw [hat]
    cases hx : (full f).at x with
    | none => rfl
    | some j =>
      have hj : f j ≠ none := by
        intro h0
        have := List.find?_some hx
        simp [full, h0] at this
      simp only [hsh j hj]
      congr 1
      congr 1
      cases ((full f).shape j).tail with
      | none => exact congrArg Cell.contracted (Subsingleton.elim (α := Fin 1) _ _)
      | some y => exact congrArg (Cell.expanded · _) (Subsingleton.elim (α := Fin 1) _ _)
  unfold look
  simp only [hsh i hi, hc]

theorem mv_eq {s : State 1} {f : Conf} (ha : ∀ i, s.cfg.alive i = (f i).isSome)
    (hs : ∀ i S, f i = some S → s.cfg.shape i = S) {i : Fin 3} {S : Silbot.Shape}
    (hi : f i = some S) (h : s.cfg.alive i = true) (a : Silbot.Decision) :
    Silbot.moveShape s.cfg.living ⟨i, h⟩ a = mv f S a := by
  have hS : s.cfg.living ⟨i, h⟩ = S := hs i S hi
  have hocc : ∀ t, Silbot.occupiedAt s.cfg.living t ↔ Occ f t := by
    intro t
    constructor
    · rintro ⟨⟨j, hj⟩, e⟩
      rw [ha] at hj
      obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hj
      exact ⟨j, by rw [hT]; exact congrArg some ((congrArg Amp.head (hs j T hT)).symm.trans e)⟩
    · rintro ⟨j, e⟩
      obtain ⟨T, hT, e⟩ := Option.map_eq_some_iff.1 e
      exact ⟨⟨j, by rw [ha, hT]; rfl⟩, (congrArg Amp.head (hs j T hT)).trans e⟩
  have hedg : ∀ x t, Silbot.edgeOccupied s.cfg.living x t ↔ Edg f x t := by
    intro x t
    constructor
    · rintro ⟨⟨j, hj⟩, e⟩
      rw [ha] at hj
      obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hj
      have hl : s.cfg.living ⟨j, by rw [ha]; exact hj⟩ = T := hs j T hT
      refine ⟨j, ?_⟩
      rw [hT]
      rw [hl] at e
      obtain ⟨p, q⟩ := T
      rcases e with ⟨rfl, e⟩ | ⟨rfl, e⟩
      · exact Or.inl (by simpa using e)
      · exact Or.inr (by simpa using e)
    · rintro ⟨j, e | e⟩
      · have hl : s.cfg.living ⟨j, by rw [ha, e]; rfl⟩ = _ := hs j _ e
        exact ⟨_, Or.inl (by rw [hl]; exact ⟨rfl, rfl⟩)⟩
      · have hl : s.cfg.living ⟨j, by rw [ha, e]; rfl⟩ = _ := hs j _ e
        exact ⟨_, Or.inr (by rw [hl]; exact ⟨rfl, rfl⟩)⟩
  obtain ⟨p, q⟩ := S
  unfold Silbot.moveShape mv
  simp only [hS, hocc, hedg]
  cases q with
  | some w => simp
  | none =>
    cases a with
    | stay => rfl
    | toward w => simp only [hS, hedg, lattice]

theorem rel_look {b : Node} {s : State 1} {f : Conf} {p : Fin 3 → Option Silbot.Decision}
    (h : Rel s f p) {i : Fin 3} (hi : f i ≠ none) (hp : p i = none) (k : ZMod 6) :
    OkE (alg rule out) s (.look i, k) ∧ Rel (stp (alg rule out) (line b) s (.look i, k)) f
      (Function.update p i (some (want rule f i k))) := by
  obtain ⟨ha, hs, hq⟩ := h
  have hn : s.pending i = none := by have := hq i hi; rw [hp] at this; simpa using this
  have hal : s.cfg.alive i = true := by
    rw [ha]; exact Option.isSome_iff_ne_none.2 hi
  refine ⟨fun j _ => ⟨fun e => ?_, fun e => ?_⟩, ?_⟩
  · cases e; exact hn
  · cases e
  · have e : stp (alg rule out) (line b) s (.look i, k) = _ :=
      step_look (alg rule out) (line b) (fun _ => ⟨k, false⟩) hal hn
    rw [e]
    refine ⟨ha, hs, fun j hj => ?_⟩
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self, Option.map_some, Option.some.injEq]
      obtain ⟨S, hS⟩ := Option.ne_none_iff_exists'.1 hi
      have hl := look_full ha hs hi ⟨k, false⟩
      unfold decision want
      rw [hs j S hS]
      simp only [hS]
      split_ifs with ht
      · show resolve field S ⟨k, false⟩ (rule (look field s.cfg j ⟨k, false⟩)).2 = _
        rw [hl]; rfl
      · rfl
    · simp only [Function.update_of_ne hji]; exact hq j hj

theorem rel_move {b : Node} {s : State 1} {f : Conf} {p : Fin 3 → Option Silbot.Decision}
    (h : Rel s f p) {i : Fin 3} (hi : f i ≠ none) {a : Silbot.Decision} (hp : p i = some a)
    (k : ZMod 6) :
    OkE (alg rule out) s (.move i, k) ∧
      Rel (stp (alg rule out) (line b) s (.move i, k)) (push b f i a) (Function.update p i none) := by
  obtain ⟨ha, hs, hq⟩ := h
  obtain ⟨S, hS⟩ := Option.ne_none_iff_exists'.1 hi
  have hn := hq i hi
  rw [hp] at hn
  obtain ⟨c, hc, hca⟩ := Option.map_eq_some_iff.1 hn
  have hal : s.cfg.alive i = true := by
    rw [ha]; exact Option.isSome_iff_ne_none.2 hi
  refine ⟨fun j _ => ⟨fun e => ?_, fun e => ?_⟩, ?_⟩
  · cases e
  · cases e; rw [hc]; simp
  · have e : stp (alg rule out) (line b) s (.move i, k) = _ :=
      step_move (alg rule out) (line b) (fun _ => ⟨k, false⟩) hal hc
    rw [e]
    have hm := mv_eq ha hs hS hal a
    have hpu : push b f i a =
        Function.update f i (if (mv f S a).head = b then none else some (mv f S a)) := by
      simp only [push, hS]
    rw [hpu]
    refine ⟨fun j => ?_, fun j T hT => ?_, fun j hj => ?_⟩
    · by_cases hji : j = i
      · subst hji
        simp only [Config.act, Function.update_self, hca, hm]
        show decide ((mv f S a).head ≠ b) = _
        split_ifs with hb <;> simp [hb]
      · simp only [Config.act, Function.update_of_ne hji]; exact ha j
    · by_cases hji : j = i
      · subst hji
        simp only [Function.update_self] at hT
        simp only [Config.act, Function.update_self, hca, hm]
        split_ifs at hT with hb
        exact Option.some.inj hT
      · simp only [Function.update_of_ne hji] at hT
        simp only [Config.act, Function.update_of_ne hji]; exact hs j T hT
    · by_cases hji : j = i
      · subst hji; simp
      · simp only [Function.update_of_ne hji] at hj ⊢; exact hq j hj

/-- No decision is pending. -/
abbrev Rest (s : State 1) (f : Conf) : Prop := Rel s f fun _ => none

variable (rule out) in
/-- The adversary can lead every state with the particles `f` to one with the particles `g`, by a
finite piece of a run in which every particle of `S` looks and moves. -/
def Go (b : Node) (S : Finset (Fin 3)) (f g : Conf) : Prop :=
  ∀ s : State 1, Rest s f → ∃ l, OkL (alg rule out) (line b) s l ∧
    Rest (runL (alg rule out) (line b) s l) g ∧
    ∀ i ∈ S, (∃ k, (Silbot.Event.look i, k) ∈ l) ∧ ∃ k, (Silbot.Event.move i, k) ∈ l

variable (rule out) in
/-- The adversary wins from the particles `f`. -/
def Win (b : Node) (f : Conf) : Prop := ∀ s : State 1, Rest s f → Lose (alg rule out) (line b) s

variable (rule out) in
/-- The survivors `f` all name the black hole `b`, in every frame. -/
def Gd (b : Node) (f : Conf) : Prop := FreshGood .exact (alg rule out) (line b) (full f)

theorem Go.trans {b : Node} {S T : Finset (Fin 3)} {f g h : Conf} (h1 : Go rule out b S f g)
    (h2 : Go rule out b T g h) : Go rule out b (S ∪ T) f h := by
  intro s hs
  obtain ⟨l, a1, a2, a3⟩ := h1 s hs
  obtain ⟨m, b1, b2, b3⟩ := h2 _ a2
  refine ⟨l ++ m, okL_append _ _ a1 b1, by rw [runL_append]; exact b2, fun i hi => ?_⟩
  rcases Finset.mem_union.1 hi with hi | hi
  · obtain ⟨⟨k, hk⟩, ⟨k', hk'⟩⟩ := a3 i hi
    exact ⟨⟨k, List.mem_append_left _ hk⟩, ⟨k', List.mem_append_left _ hk'⟩⟩
  · obtain ⟨⟨k, hk⟩, ⟨k', hk'⟩⟩ := b3 i hi
    exact ⟨⟨k, List.mem_append_right _ hk⟩, ⟨k', List.mem_append_right _ hk'⟩⟩

theorem Go.win {b : Node} {S : Finset (Fin 3)} {f g : Conf} (h : Go rule out b S f g)
    (hg : Win rule out b g) : Win rule out b f := by
  intro s hs
  obtain ⟨l, a1, a2, -⟩ := h s hs
  exact Lose.of_list _ _ a1 (hg _ a2)

/-- One particle looks and moves at once. -/
theorem go_one (b : Node) (f : Conf) (i : Fin 3) (k : ZMod 6) :
    Go rule out b {i} f (push b f i (want rule f i k)) := by
  intro s hs
  by_cases hi : f i = none
  · have hal : s.cfg.alive i = false := by rw [hs.1, hi]; rfl
    have e1 : stp (alg rule out) (line b) s (.look i, k) = s :=
      step_look_idle _ _ _ (by simp [hal])
    have e2 : stp (alg rule out) (line b) s (.move i, k) = s :=
      step_move_idle _ _ _ (Or.inl hal)
    refine ⟨[(.look i, k), (.move i, k)], ⟨?_, ?_, trivial⟩, ?_, ?_⟩
    · intro j hj
      refine ⟨fun e => ?_, fun e => ?_⟩ <;> cases e
      simp [hal] at hj
    · rw [e1]
      intro j hj
      refine ⟨fun e => ?_, fun e => ?_⟩ <;> cases e
      simp [hal] at hj
    · simp only [runL, List.foldl, e1, e2, push, hi]; exact hs
    · intro j hj
      obtain rfl := Finset.mem_singleton.1 hj
      exact ⟨⟨k, by simp⟩, ⟨k, by simp⟩⟩
  · obtain ⟨o1, r1⟩ := rel_look (rule := rule) (out := out) (b := b) hs hi rfl k
    obtain ⟨o2, r2⟩ := rel_move (rule := rule) (out := out) (b := b) r1 hi
      (Function.update_self _ _ _) k
    refine ⟨[(.look i, k), (.move i, k)], ⟨o1, o2, trivial⟩, ?_, ?_⟩
    · simp only [Function.update_idem] at r2
      rw [show Function.update (fun _ => none) i none = fun _ : Fin 3 => (none : Option Silbot.Decision)
        from Function.update_eq_self _ _] at r2
      exact r2
    · intro j hj
      obtain rfl := Finset.mem_singleton.1 hj
      exact ⟨⟨k, by simp⟩, ⟨k, by simp⟩⟩

/-- Two particles look at the same configuration, then both move. -/
theorem go_two (b : Node) (f : Conf) {i j : Fin 3} (hij : i ≠ j) (hi : f i ≠ none)
    (hj : f j ≠ none) (k m : ZMod 6) :
    Go rule out b {i, j} f (push b (push b f i (want rule f i k)) j (want rule f j m)) := by
  intro s hs
  have hj' : push b f i (want rule f i k) j ≠ none := by
    obtain ⟨S, hS⟩ := Option.ne_none_iff_exists'.1 hi
    simp only [push, hS]
    rw [Function.update_of_ne hij.symm]; exact hj
  obtain ⟨o1, r1⟩ := rel_look (rule := rule) (out := out) (b := b) hs hi rfl k
  obtain ⟨o2, r2⟩ := rel_look (rule := rule) (out := out) (b := b) r1 hj
    (by rw [Function.update_of_ne hij.symm]) m
  obtain ⟨o3, r3⟩ := rel_move (rule := rule) (out := out) (b := b) r2 hi
    (a := want rule f i k) (by rw [Function.update_of_ne hij, Function.update_self]) k
  obtain ⟨o4, r4⟩ := rel_move (rule := rule) (out := out) (b := b) r3 hj'
    (a := want rule f j m) (by rw [Function.update_of_ne hij.symm, Function.update_self]) m
  refine ⟨[(.look i, k), (.look j, m), (.move i, k), (.move j, m)], ⟨o1, o2, o3, o4, trivial⟩, ?_, ?_⟩
  · obtain ⟨c1, c2, c3⟩ := r4
    refine ⟨c1, c2, fun x hne => (c3 x hne).trans ?_⟩
    by_cases hx : x = j
    · subst hx; simp
    · by_cases hy : x = i
      · subst hy; rw [Function.update_of_ne hij, Function.update_self]
      · simp [hx, hy]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact ⟨⟨k, by simp⟩, ⟨k, by simp⟩⟩
    · exact ⟨⟨m, by simp⟩, ⟨m, by simp⟩⟩

theorem go_refl (b : Node) (f : Conf) : Go rule out b ∅ f f :=
  fun s hs => ⟨[], trivial, hs, by simp⟩

/-- Destroyed particles can be scheduled at no cost. -/
theorem Go.all {b : Node} {S : Finset (Fin 3)} {f g : Conf} (h : Go rule out b S f g)
    (hS : ∀ i, i ∉ S → f i = none) : Go rule out b Finset.univ f g := by
  have hd : ∀ i, f i = none → Go rule out b {i} f f := by
    intro i hi
    have := go_one (rule := rule) (out := out) b f i 0
    simpa only [push, hi] using this
  have hc : ∀ i, Go rule out b (if i ∈ S then ∅ else {i}) f f := by
    intro i
    split_ifs with hi
    · exact go_refl b f
    · exact hd i (hS i hi)
  have h4 := (((hc 0).trans (hc 1)).trans (hc 2)).trans h
  convert h4 using 1
  ext i
  simp only [Finset.mem_univ, true_iff, Finset.mem_union]
  by_cases hi : i ∈ S
  · exact Or.inr hi
  · left
    fin_cases i
    · left; left; simp [show (0 : Fin 3) ∉ S from hi]
    · left; right; simp [show (1 : Fin 3) ∉ S from hi]
    · right; simp [show (2 : Fin 3) ∉ S from hi]

theorem gd_iff {b : Node} {s : State 1} {f : Conf} (h : Rest s f) :
    FreshGood .exact (alg rule out) (line b) s.cfg ↔ Gd rule out b f := by
  obtain ⟨ha, hs, -⟩ := h
  have hal : ∀ i, s.cfg.alive i = (full f).alive i := ha
  unfold Gd FreshGood
  simp only [hal]
  refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun hi =>
    forall_congr' fun o => forall_congr' fun _ => ?_
  have hi' : f i ≠ none := Option.isSome_iff_ne_none.1 hi
  obtain ⟨S, hS⟩ := Option.ne_none_iff_exists'.1 hi'
  have h1 : s.cfg.shape i = (full f).shape i := by rw [hs i S hS]; simp [full, hS]
  show Finset.image _ (out (look field s.cfg i o)) = _ ↔ Finset.image _ (out (look field _ i o)) = _
  rw [look_full ha hs hi', h1]

/-- The trap lemma for sets of configurations. -/
theorem win_of_trap {b : Node} (Z : Conf → Prop)
    (h : ∀ f, Z f → ∃ g f' S T, Go rule out b S f g ∧ Go rule out b T g f' ∧
      (∀ i, i ∉ S ∪ T → f i = none) ∧ Z f' ∧ (¬ Gd rule out b f ∨ g ≠ f))
    {f : Conf} (hf : Z f) : Win rule out b f := by
  intro s hs
  refine lose_of_trap _ _ (fun s => ∃ f, Z f ∧ Rest s f) ?_ ⟨f, hf, hs⟩
  clear hs s hf f
  rintro s ⟨f, hf, hs⟩
  obtain ⟨g, f', S, T, h1, h2, hST, hf', hne⟩ := h f hf
  -- the destroyed particles are scheduled first
  have h0 : Go rule out b (Finset.univ.filter fun i => f i = none) f f := by
    have := (go_refl (rule := rule) (out := out) b f)
    have hd : ∀ i, Go rule out b (if f i = none then {i} else ∅) f f := by
      intro i
      split_ifs with hi
      · have := go_one (rule := rule) (out := out) b f i 0
        simpa only [push, hi] using this
      · exact go_refl b f
    have h4 := ((hd 0).trans (hd 1)).trans (hd 2)
    convert h4 using 1
    ext i
    fin_cases i <;> by_cases e0 : f 0 = none <;> by_cases e1 : f 1 = none <;>
      by_cases e2 : f 2 = none <;> simp [e0, e1, e2]
  obtain ⟨l1, a1, a2, a3⟩ := (h0.trans h1) s hs
  obtain ⟨l2, b1, b2, b3⟩ := h2 _ a2
  refine ⟨l1 ++ l2, okL_append _ _ a1 b1, ⟨f', hf', by rw [runL_append]; exact b2⟩, fun i => ?_, ?_⟩
  · by_cases hi : i ∈ S ∪ T
    · rcases Finset.mem_union.1 hi with hi | hi
      · obtain ⟨⟨k, hk⟩, ⟨k', hk'⟩⟩ := a3 i (Finset.mem_union_right _ hi)
        exact ⟨⟨k, List.mem_append_left _ hk⟩, ⟨k', List.mem_append_left _ hk'⟩⟩
      · obtain ⟨⟨k, hk⟩, ⟨k', hk'⟩⟩ := b3 i hi
        exact ⟨⟨k, List.mem_append_right _ hk⟩, ⟨k', List.mem_append_right _ hk'⟩⟩
    · obtain ⟨⟨k, hk⟩, ⟨k', hk'⟩⟩ := a3 i (Finset.mem_union_left _ (by simp [hST i hi]))
      exact ⟨⟨k, List.mem_append_left _ hk⟩, ⟨k', List.mem_append_left _ hk'⟩⟩
  · rcases hne with hne | hne
    · exact Or.inl fun hg => hne ((gd_iff hs).1 hg)
    · refine Or.inr ⟨l1.length, fun e => hne ?_⟩
      rw [List.take_left] at e
      funext i
      have h1 := a2.1 i
      have h2 := hs.1 i
      rw [e, h2] at h1
      cases hfi : f i with
      | none => rw [hfi] at h1; simpa using h1.symm
      | some S =>
        rw [hfi] at h1
        obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 h1.symm
        rw [hT, ← hs.2.1 i S hfi, ← a2.2.1 i T hT, e]

/-- A configuration in which the adversary can keep everything as it is, and which does not meet the
goal. -/
theorem win_of_frozen {b : Node} {S : Finset (Fin 3)} {f : Conf} (h : Go rule out b S f f)
    (hS : ∀ i, i ∉ S → f i = none) (hg : ¬ Gd rule out b f) : Win rule out b f :=
  win_of_trap (fun g => g = f) (by
    rintro g rfl
    exact ⟨g, g, S, ∅, h, go_refl b g, by simpa using hS, rfl, Or.inl hg⟩) rfl

/-! ## Paths and directions -/

/-- The displacement of a path in frame `k`. -/
def disp (k : ZMod 6) (l : List (ZMod 6)) : Node := (l.map fun d => dirVec (k + d)).sum

theorem walk_eq (k : ZMod 6) (u : Node) (l : List (ZMod 6)) : walk ⟨k, false⟩ u l = u + disp k l := by
  induction l generalizing u with
  | nil => simp [walk, disp]
  | cons d l ih =>
    have : walk ⟨k, false⟩ u (d :: l) = walk ⟨k, false⟩ (u + dirVec (k + d)) l := rfl
    rw [this, ih]
    simp [disp, add_assoc]

theorem dirVec_opp (k d : ZMod 6) : dirVec (k + 3 + d) = -dirVec (k + d) := by
  rw [← dirVec_add_three]; congr 1; ring

theorem disp_opp (k : ZMod 6) (l : List (ZMod 6)) : disp (k + 3) l = -disp k l := by
  induction l with
  | nil => simp [disp]
  | cons d l ih =>
    simp only [disp, List.map_cons, List.sum_cons, neg_add] at ih ⊢
    rw [ih, dirVec_opp]

theorem dirVec_le : ∀ d, (-1 ≤ (dirVec d).1 ∧ (dirVec d).1 ≤ 1) ∧ -1 ≤ (dirVec d).2 ∧ (dirVec d).2 ≤ 1 := by
  decide

theorem dirVec_ne : ∀ d, dirVec d ≠ 0 := by decide

/-- Both coordinates have absolute value at most `n`. -/
def Box (n : ℤ) (p : Node) : Prop := (-n ≤ p.1 ∧ p.1 ≤ n) ∧ -n ≤ p.2 ∧ p.2 ≤ n

theorem Box.add {n : ℤ} {p : Node} (h : Box n p) (d : ZMod 6) : Box (n + 1) (p + dirVec d) := by
  have := dirVec_le d
  simp only [Box, Prod.fst_add, Prod.snd_add] at h ⊢
  omega

theorem Box.mono {n m : ℤ} {p : Node} (h : Box n p) (hn : n ≤ m) : Box m p := by
  simp only [Box] at h ⊢; omega

theorem Box.has {p : Node} (h : Box 12 p) : field.Has p := by
  simp only [Box] at h; simp only [Area.Has, field]; omega

/-- A survivor of a configuration that meets the goal names the black hole. -/
theorem Gd.named {b : Node} {f : Conf} (h : Gd rule out b f) {i : Fin 3} {S : Silbot.Shape}
    (hi : f i = some S) (k : ZMod 6) :
    (out (vw f i k)).Nonempty ∧ ∀ l ∈ out (vw f i k), b = S.head + disp k l := by
  have h1 := h.2 i (by simp [full, hi]) ⟨k, false⟩ rfl
  change (out (vw f i k)).image (walk ⟨k, false⟩ ((full f).shape i).head) = {b} at h1
  have hh : (full f).shape i = S := by simp [full, hi]
  rw [hh] at h1
  refine ⟨?_, fun l hl => ?_⟩
  · have : b ∈ (out (vw f i k)).image (walk ⟨k, false⟩ S.head) := by rw [h1]; simp
    obtain ⟨l, hl, -⟩ := Finset.mem_image.1 this
    exact ⟨l, hl⟩
  · have := Finset.mem_image_of_mem (walk ⟨k, false⟩ S.head) hl
    rw [h1, Finset.mem_singleton, walk_eq] at this
    exact this.symm

/-- One configuration does not meet the goal for two black holes. -/
theorem Gd.unique {b b' : Node} {f : Conf} (h : Gd rule out b f) (h' : Gd rule out b' f) : b = b' := by
  obtain ⟨i, hi⟩ := h.1
  obtain ⟨S, hS⟩ := Option.isSome_iff_exists.1 hi
  obtain ⟨⟨l, hl⟩, h1⟩ := h.named hS 0
  rw [h1 l hl, (h'.named hS 0).2 l hl]

/-! ## Two survivors -/

/-- The particles `i` and `j` have shapes `a` and `c`; the third one is destroyed. -/
def pr (i j : Fin 3) (a c : Option Silbot.Shape) : Conf :=
  fun x => if x = i then a else if x = j then c else none

theorem pr_comm {i j : Fin 3} (hij : i ≠ j) (a c : Option Silbot.Shape) : pr i j a c = pr j i c a := by
  funext x
  by_cases h1 : x = i
  · subst h1; simp [pr, hij]
  · simp [pr, h1]

theorem pr_left (i j : Fin 3) (a c : Option Silbot.Shape) : pr i j a c i = a := by simp [pr]

theorem pr_right {i j : Fin 3} (hij : i ≠ j) (a c : Option Silbot.Shape) : pr i j a c j = c := by
  simp [pr, hij.symm]

theorem occ_pr {i j : Fin 3} (hij : i ≠ j) (a c : Option Silbot.Shape) (t : Node) :
    Occ (pr i j a c) t ↔ a.map (·.head) = some t ∨ c.map (·.head) = some t := by
  constructor
  · rintro ⟨x, hx⟩
    unfold pr at hx
    split_ifs at hx
    · exact Or.inl hx
    · exact Or.inr hx
    · simp at hx
  · rintro (h | h)
    · exact ⟨i, by rw [pr_left]; exact h⟩
    · exact ⟨j, by rw [pr_right hij]; exact h⟩

theorem edg_pr {i j : Fin 3} (hij : i ≠ j) (a c : Option Silbot.Shape) (p t : Node) :
    Edg (pr i j a c) p t ↔ (a = some ⟨p, some t⟩ ∨ a = some ⟨t, some p⟩) ∨
      (c = some ⟨p, some t⟩ ∨ c = some ⟨t, some p⟩) := by
  constructor
  · rintro ⟨x, hx⟩
    unfold pr at hx
    split_ifs at hx
    · exact Or.inl hx
    · exact Or.inr hx
    · simp at hx
  · rintro (h | h)
    · exact ⟨i, by rw [pr_left]; exact h⟩
    · exact ⟨j, by rw [pr_right hij]; exact h⟩

theorem push_pr (b : Node) (i j : Fin 3) (S : Silbot.Shape) (T : Option Silbot.Shape)
    (a : Silbot.Decision) : push b (pr i j (some S) T) i a =
      pr i j (if (mv (pr i j (some S) T) S a).head = b then none
        else some (mv (pr i j (some S) T) S a)) T := by
  simp only [push, pr_left]
  funext x
  by_cases h1 : x = i
  · subst h1; simp [pr]
  · simp [pr, h1]

section Push
variable {b : Node} {i j : Fin 3} (hij : i ≠ j) {p t : Node} {T : Option Silbot.Shape}
include hij

omit hij in
theorem push_stay (hb : p ≠ b) :
    push b (pr i j (some ⟨p, none⟩) T) i .stay = pr i j (some ⟨p, none⟩) T := by
  rw [push_pr]; simp [mv, hb]

theorem push_out (hb : p ≠ b) (d : ZMod 6) (hT : T ≠ some ⟨p + dirVec d, some p⟩)
    (hT' : T ≠ some ⟨p, some (p + dirVec d)⟩) :
    push b (pr i j (some ⟨p, none⟩) T) i (.toward (p + dirVec d)) =
      pr i j (some ⟨p, some (p + dirVec d)⟩) T := by
  rw [push_pr]
  have h1 : ¬ Edg (pr i j (some ⟨p, none⟩) T) p (p + dirVec d) := by
    rw [edg_pr hij]; simp [hT, hT']
  have h2 : mv (pr i j (some ⟨p, none⟩) T) ⟨p, none⟩ (.toward (p + dirVec d)) =
      ⟨p, some (p + dirVec d)⟩ := by
    simp only [mv]; rw [ite_eq_left ⟨⟨d, rfl⟩, h1⟩]
  rw [h2]; simp [hb]

theorem push_taken (hb : p ≠ b) (t : Node) :
    push b (pr i j (some ⟨p, none⟩) (some ⟨t, some p⟩)) i (.toward t) =
      pr i j (some ⟨p, none⟩) (some ⟨t, some p⟩) := by
  rw [push_pr]
  have h1 : Edg (pr i j (some ⟨p, none⟩) (some ⟨t, some p⟩)) p t := by
    rw [edg_pr hij]; simp
  simp [mv, h1, hb]

theorem push_in (hp : p ≠ t) (hT : T.map (·.head) ≠ some t) (a : Silbot.Decision) :
    push b (pr i j (some ⟨p, some t⟩) T) i a =
      pr i j (if t = b then none else some ⟨t, none⟩) T := by
  rw [push_pr]
  have h1 : ¬ Occ (pr i j (some ⟨p, some t⟩) T) t := by
    rw [occ_pr hij]; simp [hp, hT]
  simp [mv, h1]

theorem push_block (hb : p ≠ b) (hT : T.map (·.head) = some t) (a : Silbot.Decision) :
    push b (pr i j (some ⟨p, some t⟩) T) i a = pr i j (some ⟨p, some t⟩) T := by
  rw [push_pr]
  have h1 : Occ (pr i j (some ⟨p, some t⟩) T) t := by
    rw [occ_pr hij]; exact Or.inr hT
  simp [mv, h1, hb]

end Push

variable (rule) in
theorem want_con {f : Conf} {i : Fin 3} {p : Node} (hf : f i = some ⟨p, none⟩) (k : ZMod 6) :
    want rule f i k = resolve field ⟨p, none⟩ ⟨k, false⟩ (rule (vw f i k)).2 := by
  simp [want, hf]

variable (rule) in
theorem want_exp {f : Conf} {i : Fin 3} {p t : Node} (hf : f i = some ⟨p, some t⟩) (k : ZMod 6) :
    want rule f i k = .stay := by
  simp [want, hf]

theorem want_stay {f : Conf} {i : Fin 3} {p : Node} (hf : f i = some ⟨p, none⟩) {k : ZMod 6}
    (hr : (rule (vw f i k)).2 = .stay) : want rule f i k = .stay := by
  rw [want_con rule hf, hr]; rfl

theorem want_out {f : Conf} {i : Fin 3} {p : Node} (hf : f i = some ⟨p, none⟩) {k d : ZMod 6}
    (hr : (rule (vw f i k)).2 = .expand d) (hp : Box 11 p) :
    want rule f i k = .toward (p + dirVec (k + d)) := by
  rw [want_con rule hf, hr]
  show (if field.Has (p + dirVec (k + d)) then _ else _) = _
  rw [ite_eq_left ((hp.add _).mono (by norm_num)).has]; rfl

/-! ### The views of two survivors -/

theorem at_pr {i j : Fin 3} (hij : i ≠ j) (S : Silbot.Shape) (T : Option Silbot.Shape)
    (hST : ∀ U, T = some U → U.head ≠ S.head) (x : Node) :
    (full (pr i j (some S) T)).at x = if S.head = x then some i else
      if T.map (·.head) = some x then some j else none := by
  have h := hST
  rcases T with _ | U
  · fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    all_goals
      by_cases h1 : S.head = x <;> simp [Config.at, full, pr, List.find?, h1]
  · have hU := h U rfl
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | skip
    all_goals
      by_cases h1 : S.head = x <;> by_cases h2 : U.head = x <;>
        first
        | exact absurd (h2.trans h1.symm) hU
        | simp [Config.at, full, pr, List.find?, h1, h2]

/-- What `i` at `p` reads at a node of the area. -/
theorem cell_pr {i j : Fin 3} (hij : i ≠ j) (p : Node) (T : Option Silbot.Shape)
    (hST : ∀ U, T = some U → U.head ≠ p) (o : LocalOrientation) {x : Node} (hx : field.Has x) :
    cell field (full (pr i j (some ⟨p, none⟩) T)) p o x = if x = p then .self else
      match T with
      | none => .empty
      | some ⟨q, none⟩ => if q = x then .contracted 0 else .empty
      | some ⟨q, some y⟩ => if q = x then
          .expanded 0 (if y = p ∨ InN2 p y then dirTo o x y else none) else .empty := by
  unfold cell
  rw [ite_eq_right (not_not.2 hx), at_pr hij _ _ hST]
  by_cases h1 : x = p
  · simp [h1]
  · simp only [h1, ite_false, Ne.symm h1]
    rcases T with _ | ⟨q, _ | y⟩
    · simp
    · by_cases h2 : q = x
      · simp [h2, full, pr, hij.symm]
      · simp [h2]
    · by_cases h2 : q = x
      · simp [h2, full, pr, hij.symm]
      · simp [h2]

theorem has_near {p : Node} (hp : Box 10 p) (d : ZMod 6) : field.Has (p + dirVec d) :=
  ((hp.add d).mono (by norm_num)).has

theorem has_far {p : Node} (hp : Box 10 p) (d e : ZMod 6) : field.Has (p + dirVec d + dirVec e) :=
  (((hp.add d).add e).mono (by norm_num)).has

/-- The view that shows nobody. -/
def seesNone : View 1 :=
  ⟨fun _ => .empty, fun d e => if dirVec d + dirVec e = 0 then .self else .empty, none⟩

/-- The view that shows one contracted neighbour, in direction `0`. -/
def seesOne : View 1 :=
  ⟨fun d => if d = 0 then .contracted 0 else .empty, fun d e => if dirVec d + dirVec e = 0 then .self
    else if dirVec d + dirVec e = dirVec 0 then .contracted 0 else .empty, none⟩

/-- The view that shows one neighbour, in direction `0`, that is expanded toward the viewer. -/
def seesPush : View 1 :=
  ⟨fun d => if d = 0 then .expanded 0 (some 3) else .empty, fun d e =>
    if dirVec d + dirVec e = 0 then .self
    else if dirVec d + dirVec e = dirVec 0 then .expanded 0 (some 3) else .empty, none⟩

theorem rot_zero : ∀ k d e : ZMod 6, dirVec (k + d) + dirVec (k + e) = 0 ↔ dirVec d + dirVec e = 0 := by
  decide

theorem rot_eq : ∀ k d e : ZMod 6,
    dirVec (k + d) + dirVec (k + e) = dirVec k ↔ dirVec d + dirVec e = dirVec 0 := by
  decide

theorem dirVec_inj : ∀ k d : ZMod 6, dirVec (k + d) = dirVec k ↔ d = 0 := by decide

theorem two_hop : ∀ d : ZMod 6, dirVec (d + 1) + dirVec (d + 5) = dirVec d := by decide

section Views
variable {i j : Fin 3} (hij : i ≠ j) {p : Node} (hp : Box 10 p)
include hij hp

theorem vw_none {T : Option Silbot.Shape}
    (hT : ∀ U, T = some U → ∀ d e, U.head ≠ p + dirVec d + dirVec e) (k : ZMod 6) :
    vw (pr i j (some ⟨p, none⟩) T) i k = seesNone := by
  have h0 : ∀ U, T = some U → U.head ≠ p := fun U hU h => by
    have := hT U hU 0 3
    exact this (h.trans (by simp [dirVec, Prod.ext_iff]))
  have h1 : ∀ U, T = some U → ∀ d, U.head ≠ p + dirVec d := fun U hU d h => by
    refine hT U hU (d + 1) (d + 5) ?_
    rw [h, add_assoc, two_hop]
  have hT' : ∀ x, field.Has x → (∀ U, T = some U → U.head ≠ x) →
      cell field (full (pr i j (some ⟨p, none⟩) T)) p ⟨k, false⟩ x = if x = p then .self else .empty := by
    intro x hx hU
    rw [cell_pr hij p T h0 _ hx]
    rcases T with _ | ⟨q, _ | y⟩
    · rfl
    · have := hU _ rfl; simp only at this; simp [this]
    · have := hU _ rfl; simp only at this; simp [this]
  have hs : (full (pr i j (some ⟨p, none⟩) T)).shape i = ⟨p, none⟩ := by simp [full, pr]
  unfold vw look seesNone
  simp only [hs, View.mk.injEq]
  refine ⟨?_, ?_, rfl⟩
  · funext d
    rw [hT' _ (has_near hp _) (fun U hU => h1 U hU _)]
    simp [dirVec_ne]
  · funext d e
    rw [hT' _ (has_far hp _ _) (fun U hU => hT U hU _ _)]
    simp only [add_assoc, add_eq_left]
    exact if_congr (rot_zero k d e) rfl rfl

theorem vw_one (e : ZMod 6) :
    vw (pr i j (some ⟨p, none⟩) (some ⟨p + dirVec e, none⟩)) i e = seesOne := by
  have h0 : ∀ U, some (⟨p + dirVec e, none⟩ : Silbot.Shape) = some U → U.head ≠ p := by
    rintro U h; cases h; simp [dirVec_ne]
  have hs : (full (pr i j (some ⟨p, none⟩) (some ⟨p + dirVec e, none⟩))).shape i = ⟨p, none⟩ := by
    simp [full, pr]
  unfold vw look seesOne
  simp only [hs, View.mk.injEq]
  refine ⟨?_, ?_, rfl⟩
  · funext d
    rw [cell_pr hij p _ h0 _ (has_near hp _)]
    simp only [add_eq_left, dirVec_ne, ite_false, add_right_inj]
    exact if_congr (eq_comm.trans (dirVec_inj e d)) rfl rfl
  · funext d d'
    rw [cell_pr hij p _ h0 _ (has_far hp _ _)]
    simp only [add_assoc, add_eq_left, add_right_inj]
    exact if_congr (rot_zero e d d') rfl (if_congr (eq_comm.trans (rot_eq e d d')) rfl rfl)

omit hij hp in
theorem dirTo_back (p : Node) (e : ZMod 6) : dirTo ⟨e, false⟩ (p + dirVec e) p = some 3 := by
  unfold dirTo
  have h : ∀ d : ZMod 6, (p = p + dirVec e + dirVec ((⟨e, false⟩ : LocalOrientation).toGlobal d)) ↔
      d = 3 := by
    intro d
    rw [add_assoc, left_eq_add]
    show dirVec e + dirVec (e + d) = 0 ↔ _
    revert e d; decide
  simp only [h]
  rfl

theorem vw_push (e : ZMod 6) :
    vw (pr i j (some ⟨p, none⟩) (some ⟨p + dirVec e, some p⟩)) i e = seesPush := by
  have h0 : ∀ U, some (⟨p + dirVec e, some p⟩ : Silbot.Shape) = some U → U.head ≠ p := by
    rintro U h; cases h; simp [dirVec_ne]
  have hs : (full (pr i j (some ⟨p, none⟩) (some ⟨p + dirVec e, some p⟩))).shape i = ⟨p, none⟩ := by
    simp [full, pr]
  have hc : ∀ x, field.Has x → cell field (full (pr i j (some ⟨p, none⟩)
      (some ⟨p + dirVec e, some p⟩))) p ⟨e, false⟩ x = if x = p then .self else
        if p + dirVec e = x then .expanded 0 (some 3) else .empty := by
    intro x hx
    rw [cell_pr hij p _ h0 _ hx]
    by_cases h : p + dirVec e = x
    · subst h; simp [dirTo_back]
    · simp [h]
  unfold vw look seesPush
  simp only [hs, View.mk.injEq]
  refine ⟨?_, ?_, rfl⟩
  · funext d
    rw [hc _ (has_near hp _)]
    simp only [add_eq_left, dirVec_ne, ite_false, add_right_inj]
    exact if_congr (eq_comm.trans (dirVec_inj e d)) rfl rfl
  · funext d d'
    rw [hc _ (has_far hp _ _)]
    simp only [add_assoc, add_eq_left, add_right_inj]
    exact if_congr (rot_zero e d d') rfl (if_congr (eq_comm.trans (rot_eq e d d')) rfl rfl)

/-- **Equal views of two contracted survivors**, in opposite frames. -/
theorem vw_mirror {q : Node} (hq : Box 10 q) (hpq : p ≠ q) (k : ZMod 6) :
    vw (pr i j (some ⟨p, none⟩) (some ⟨q, none⟩)) j (k + 3) =
      vw (pr i j (some ⟨p, none⟩) (some ⟨q, none⟩)) i k := by
  have h0 : ∀ U, some (⟨q, none⟩ : Silbot.Shape) = some U → U.head ≠ p := by
    rintro U h; cases h; exact hpq.symm
  have h0' : ∀ U, some (⟨p, none⟩ : Silbot.Shape) = some U → U.head ≠ q := by
    rintro U h; cases h; exact hpq
  have hs : (full (pr i j (some ⟨p, none⟩) (some ⟨q, none⟩))).shape i = ⟨p, none⟩ := by
    simp [full, pr]
  have hs' : (full (pr i j (some ⟨p, none⟩) (some ⟨q, none⟩))).shape j = ⟨q, none⟩ := by
    simp [full, pr, hij.symm]
  have key : ∀ (v : Node) (o o' : LocalOrientation), field.Has (p + v) → field.Has (q - v) →
      cell field (full (pr i j (some ⟨p, none⟩) (some ⟨q, none⟩))) q o' (q - v) =
      cell field (full (pr i j (some ⟨p, none⟩) (some ⟨q, none⟩))) p o (p + v) := by
    intro v o o' h1 h2
    rw [cell_pr hij p _ h0 _ h1]
    rw [pr_comm hij, cell_pr hij.symm q _ h0' _ h2]
    have e1 : q - v = q ↔ p + v = p := by simp
    have e2 : p = q - v ↔ q = p + v := by
      constructor <;> intro h
      · rw [h]; abel
      · rw [h]; abel
    simp only [e1, e2]
  unfold vw look
  simp only [hs, hs', View.mk.injEq]
  refine ⟨?_, ?_, rfl⟩
  · funext d
    show cell _ _ q _ (q + dirVec (k + 3 + d)) = cell _ _ p _ (p + dirVec (k + d))
    have h2 := has_near hq (k + 3 + d)
    rw [dirVec_opp, ← sub_eq_add_neg] at h2 ⊢
    exact key _ _ _ (has_near hp _) h2
  · funext d e
    show cell _ _ q _ (q + dirVec (k + 3 + d) + dirVec (k + 3 + e)) =
      cell _ _ p _ (p + dirVec (k + d) + dirVec (k + e))
    have h2 := has_far hq (k + 3 + d) (k + 3 + e)
    have e3 : q + dirVec (k + 3 + d) + dirVec (k + 3 + e) = q - (dirVec (k + d) + dirVec (k + e)) := by
      rw [dirVec_opp, dirVec_opp]; abel
    rw [e3] at h2 ⊢
    rw [add_assoc]
    exact key _ _ _ (by rw [← add_assoc]; exact has_far hp _ _) h2

end Views

/-! ### Moves of one of two survivors -/

section Moves
variable {b : Node} {i j : Fin 3} (hij : i ≠ j) {p : Node} {T : Option Silbot.Shape}
include hij

omit hij in
theorem go_stay (hb : p ≠ b) {k : ZMod 6}
    (hr : (rule (vw (pr i j (some ⟨p, none⟩) T) i k)).2 = .stay) :
    Go rule out b {i} (pr i j (some ⟨p, none⟩) T) (pr i j (some ⟨p, none⟩) T) := by
  have h := go_one (rule := rule) (out := out) b (pr i j (some ⟨p, none⟩) T) i k
  rwa [want_stay (pr_left _ _ _ _) hr, push_stay hb] at h

theorem go_out (hb : p ≠ b) (hp : Box 11 p) {k d : ZMod 6}
    (hr : (rule (vw (pr i j (some ⟨p, none⟩) T) i k)).2 = .expand d)
    (hT : T ≠ some ⟨p + dirVec (k + d), some p⟩) (hT' : ∀ U, T = some U → U.head ≠ p) :
    Go rule out b {i} (pr i j (some ⟨p, none⟩) T) (pr i j (some ⟨p, some (p + dirVec (k + d))⟩) T) := by
  have h := go_one (rule := rule) (out := out) b (pr i j (some ⟨p, none⟩) T) i k
  rwa [want_out (pr_left _ _ _ _) hr hp, push_out hij hb _ hT (fun h => hT' _ h rfl)] at h

theorem go_in {t : Node} (hp : p ≠ t) (hT : T.map (·.head) ≠ some t) :
    Go rule out b {i} (pr i j (some ⟨p, some t⟩) T) (pr i j (if t = b then none else some ⟨t, none⟩) T) := by
  have h := go_one (rule := rule) (out := out) b (pr i j (some ⟨p, some t⟩) T) i 0
  rwa [push_in hij hp hT] at h

theorem go_block {t : Node} (hb : p ≠ b) (hT : T.map (·.head) = some t) :
    Go rule out b {i} (pr i j (some ⟨p, some t⟩) T) (pr i j (some ⟨p, some t⟩) T) := by
  have h := go_one (rule := rule) (out := out) b (pr i j (some ⟨p, some t⟩) T) i 0
  rwa [push_block hij hb hT] at h

end Moves

theorem ne_add_dirVec (p : Node) (d : ZMod 6) : p ≠ p + dirVec d := by
  simp [dirVec_ne]

theorem dirVec_back (p : Node) (d : ZMod 6) : p + dirVec d + dirVec (d + 3) = p := by
  rw [dirVec_add_three]; abel

/-- **A single survivor loses** (interior): its view is symmetric, so it cannot name `b`, and if it
moves then the adversary makes it oscillate. -/
theorem win_single {b : Node} {i j : Fin 3} (hij : i ≠ j) {p : Node} (hb : p ≠ b) (hp : Box 9 p) :
    Win rule out b (pr i j (some ⟨p, none⟩) none) := by
  have hv : ∀ q, Box 10 q → ∀ k, vw (pr i j (some ⟨q, none⟩) none) i k = seesNone :=
    fun q hq k => vw_none hij hq (by simp) k
  have hS : ∀ q x, x ∉ ({i} : Finset (Fin 3)) → pr i j (some ⟨q, none⟩) none x = none := by
    intro q x hx
    simp only [Finset.mem_singleton] at hx
    simp [pr, hx]
  rcases ha : (rule seesNone).2 with _ | d
  · refine win_of_frozen (go_stay hb (k := 0) (by rw [hv p (hp.mono (by norm_num))]; exact ha)) (hS p) ?_
    intro hg
    obtain ⟨⟨l, hl⟩, h1⟩ := hg.named (pr_left _ _ _ _) 0
    have h2 := (hg.named (pr_left _ _ _ _) (0 + 3)).2
    rw [hv p (hp.mono (by norm_num))] at hl h1 h2
    have e1 := h1 l hl
    have e2 := h2 l hl
    rw [disp_opp] at e2
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg] at e1 e2
    exact hb (Prod.ext (by omega) (by omega))
  · obtain ⟨d0, hd0⟩ : ∃ d0, p + dirVec d0 ≠ b := by
      by_cases h : p + dirVec 0 = b
      · refine ⟨1, fun h' => ?_⟩
        have := add_left_cancel (h.trans h'.symm)
        exact absurd this (by decide)
      · exact ⟨0, h⟩
    have hstep : ∀ q e, q ≠ b → Box 10 q → q + dirVec e ≠ b → ∃ g,
        Go rule out b {i} (pr i j (some ⟨q, none⟩) none) g ∧
        Go rule out b {i} g (pr i j (some ⟨q + dirVec e, none⟩) none) ∧
        g ≠ pr i j (some ⟨q, none⟩) none := by
      intro q e hq hbq hqe
      have h1 := go_out (out := out) hij hq (hbq.mono (by norm_num)) (k := e - d) (d := d)
        (by rw [hv q hbq]; exact ha) (by simp) (by simp)
      rw [sub_add_cancel] at h1
      have h2 := go_in (rule := rule) (out := out) (b := b) hij (T := none) (ne_add_dirVec q e) (by simp)
      rw [ite_eq_right hqe] at h2
      refine ⟨_, h1, h2, fun h => ?_⟩
      have := congrFun h i
      simp [pr] at this
    refine win_of_trap (fun f => f = pr i j (some ⟨p, none⟩) none ∨
      f = pr i j (some ⟨p + dirVec d0, none⟩) none) ?_ (Or.inl rfl)
    rintro f (rfl | rfl)
    · obtain ⟨g, h1, h2, h3⟩ := hstep p d0 hb (hp.mono (by norm_num)) hd0
      exact ⟨g, _, _, _, h1, h2, by simpa using hS p, Or.inr rfl, Or.inr h3⟩
    · obtain ⟨g, h1, h2, h3⟩ := hstep (p + dirVec d0) (d0 + 3) hd0 ((hp.add _).mono (by norm_num))
        (by rw [dirVec_back]; exact hb)
      rw [dirVec_back] at h2
      exact ⟨g, _, _, _, h1, h2, by simpa using hS (p + dirVec d0), Or.inl rfl, Or.inr h3⟩

/-- An expanded survivor that is alone. -/
theorem win_single_out {b : Node} {i j : Fin 3} (hij : i ≠ j) {p t : Node} (hpt : p ≠ t)
    (ht : t ≠ b) (hp : Box 9 t) : Win rule out b (pr i j (some ⟨p, some t⟩) none) := by
  have h := go_in (rule := rule) (out := out) (b := b) hij (T := none) hpt (by simp)
  rw [ite_eq_right ht] at h
  exact h.win (win_single hij ht hp)

/-! ### Two survivors at opposite places -/

variable (out) in
/-- The output at `seesPush`, in frame `e`, names the node at displacement `D`. -/
def Names (e : ZMod 6) (D : Node) : Prop :=
  (out seesPush).Nonempty ∧ ∀ l ∈ out seesPush, D = disp e l

theorem Names.unique {e : ZMod 6} {D D' : Node} (h : Names out e D) (h' : Names out e D') : D = D' := by
  obtain ⟨⟨l, hl⟩, h1⟩ := h
  rw [h1 l hl, h'.2 l hl]

theorem Names.opp {e : ZMod 6} {D D' : Node} (h : Names out e D) (h' : Names out (e + 3) D') :
    D' = -D := by
  obtain ⟨⟨l, hl⟩, h1⟩ := h
  rw [h1 l hl, h'.2 l hl, disp_opp]

/-- The offsets of the mirror trap. -/
def Off (v : Node) : Prop := v ≠ 0 ∧ (-4 ≤ v.1 ∧ v.1 ≤ 4) ∧ (-4 ≤ v.2 ∧ v.2 ≤ 4) ∧
  -4 ≤ v.1 + v.2 ∧ v.1 + v.2 ≤ 4

instance (v : Node) : Decidable (Off v) := by unfold Off; infer_instance

/-- `v` is the displacement of a path of length two. -/
def Vis (v : Node) : Prop := ∃ d e, v = dirVec d + dirVec e

instance (v : Node) : Decidable (Vis v) := by unfold Vis; infer_instance

theorem off_visible : ∀ d e a, dirVec d + dirVec e - dirVec a - dirVec a ≠ 0 →
    Off (dirVec d + dirVec e - dirVec a - dirVec a) := by decide +kernel

theorem off_hidden (v : Node) (hv : Off v) (hn : ¬ Vis v) : ∃ a, Off (v - dirVec a - dirVec a) := by
  have key : ∀ x ∈ Finset.Icc (-4 : ℤ) 4, ∀ y ∈ Finset.Icc (-4 : ℤ) 4, Off (x, y) → ¬ Vis (x, y) →
      ∃ a, Off ((x, y) - dirVec a - dirVec a) := by decide +kernel
  exact key v.1 (Finset.mem_Icc.2 hv.2.1) v.2 (Finset.mem_Icc.2 hv.2.2.1) hv hn

/-- **The mirror lemma** ((i) of the contract). Two contracted survivors at `p` and `q` have equal
views in opposite frames. If the black hole is not their midpoint, the adversary wins, provided it
wins the two conflicts: both expand toward each other (`h1`), or toward the node between them
(`h2`). -/
theorem win_mirror {b σ : Node} {i j : Fin 3} (hij : i ≠ j) (hσ : Box 13 σ) (hb : b + b ≠ σ)
    (h1 : ∀ p d, p + (p + dirVec d) = σ → p ≠ b → p + dirVec d ≠ b →
      (rule seesOne).2 = .expand 0 →
      Win rule out b (pr i j (some ⟨p, none⟩) (some ⟨p + dirVec d, none⟩)))
    (h2 : ∀ m d, m + m = σ → m + dirVec d ≠ b → m + dirVec (d + 3) ≠ b →
      Win rule out b (pr i j (some ⟨m + dirVec (d + 3), some m⟩) (some ⟨m + dirVec d, some m⟩)))
    {p q : Node} (hpq : p + q = σ) (hoff : Off (q - p)) (hpb : p ≠ b) (hqb : q ≠ b) :
    Win rule out b (pr i j (some ⟨p, none⟩) (some ⟨q, none⟩)) := by
  by_contra hcon
  refine hcon ?_
  refine win_of_trap (fun f => ¬ Win rule out b f ∧ ∃ p q, p + q = σ ∧ Off (q - p) ∧ p ≠ b ∧ q ≠ b ∧
    f = pr i j (some ⟨p, none⟩) (some ⟨q, none⟩)) ?_ ⟨hcon, p, q, hpq, hoff, hpb, hqb, rfl⟩
  clear hcon hpq hoff hpb hqb p q
  rintro f ⟨hnw, p, q, hpq, hoff, hpb, hqb, rfl⟩
  have hne : p ≠ q := fun h => hoff.1 (by rw [h, sub_self])
  have hbox : Box 8 p ∧ Box 8 q := by
    have e1 := congrArg Prod.fst hpq
    have e2 := congrArg Prod.snd hpq
    obtain ⟨-, o1, o2, -⟩ := hoff
    simp only [Box, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at *
    omega
  obtain ⟨hbp, hbq⟩ := hbox
  have hp10 : Box 10 p := hbp.mono (by norm_num)
  have hq10 : Box 10 q := hbq.mono (by norm_num)
  have hS : ∀ x, x ∉ ({i, j} : Finset (Fin 3)) →
      pr i j (some ⟨p, none⟩) (some ⟨q, none⟩) x = none := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    simp [pr, hx.1, hx.2]
  have hSy := vw_mirror hij hp10 hq10 hne
  -- the adversary picks a frame `k` in which the particles stay, or move to an allowed offset
  obtain ⟨k, hk⟩ : ∃ k, (rule (vw (pr i j (some ⟨p, none⟩) (some ⟨q, none⟩)) i k)).2 = .stay ∨
      ∃ d, (rule (vw (pr i j (some ⟨p, none⟩) (some ⟨q, none⟩)) i k)).2 = .expand d ∧
        q ≠ p + dirVec (k + d) ∧
        (q - dirVec (k + d) ≠ p + dirVec (k + d) →
          Off (q - dirVec (k + d) - (p + dirVec (k + d)))) := by
    have hvis : ∀ k d, Vis (q - p) → q - dirVec (k + d) ≠ p + dirVec (k + d) →
        Off (q - dirVec (k + d) - (p + dirVec (k + d))) := by
      rintro k d ⟨x, y, hxy⟩ h
      have e : q - dirVec (k + d) - (p + dirVec (k + d)) =
          dirVec x + dirVec y - dirVec (k + d) - dirVec (k + d) := by rw [← hxy]; abel
      rw [e]
      exact off_visible _ _ _ (by rw [← e]; exact sub_ne_zero.2 h)
    by_cases hv : Vis (q - p)
    · by_cases hadj : ∃ e, q = p + dirVec e
      · obtain ⟨e, rfl⟩ := hadj
        refine ⟨e, ?_⟩
        have hve := vw_one hij hp10 e
        rcases ha : (rule (vw (pr i j (some ⟨p, none⟩) (some ⟨p + dirVec e, none⟩)) i e)).2 with _ | d
        · exact Or.inl rfl
        · refine Or.inr ⟨d, rfl, fun h => ?_, hvis e d hv⟩
          have hd : d = 0 := (dirVec_inj e d).1 (add_left_cancel h).symm
          subst hd
          rw [hve] at ha
          exact hnw (h1 p e hpq hpb hqb ha)
      · refine ⟨0, ?_⟩
        rcases ha : (rule (vw (pr i j (some ⟨p, none⟩) (some ⟨q, none⟩)) i 0)).2 with _ | d
        · exact Or.inl rfl
        · exact Or.inr ⟨d, rfl, fun h => hadj ⟨_, h⟩, hvis 0 d hv⟩
    · have hn : ∀ k, vw (pr i j (some ⟨p, none⟩) (some ⟨q, none⟩)) i k = seesNone := by
        refine vw_none hij hp10 ?_
        rintro U hU d e h
        cases hU
        refine hv ⟨d, e, ?_⟩
        simp only at h
        rw [h]; abel
      obtain ⟨a, ha⟩ := off_hidden _ hoff hv
      rcases hr : (rule seesNone).2 with _ | d
      · exact ⟨0, Or.inl (by rw [hn]; exact hr)⟩
      · refine ⟨a - d, Or.inr ⟨d, by rw [hn]; exact hr, fun h => hv ?_, fun _ => ?_⟩⟩
        · rw [sub_add_cancel] at h
          exact ⟨a + 1, a + 5, by rw [two_hop, h]; abel⟩
        · rw [sub_add_cancel]
          have e : q - dirVec a - (p + dirVec a) = q - p - dirVec a - dirVec a := by abel
          rw [e]; exact ha
  rcases hk with hk | ⟨d, hk, hd1, hd2⟩
  · -- both stay for ever
    have hk' : (rule (vw (pr i j (some ⟨p, none⟩) (some ⟨q, none⟩)) j (k + 3))).2 = .stay := by
      rw [hSy]; exact hk
    have g1 := go_stay (out := out) hpb hk
    rw [pr_comm hij] at hk'
    have g2 := go_stay (out := out) hqb hk'
    rw [← pr_comm hij] at g2
    refine ⟨_, _, {i}, {j}, g1, g2, by simpa using hS, ⟨hnw, p, q, hpq, hoff, hpb, hqb, rfl⟩, Or.inl ?_⟩
    intro hg
    obtain ⟨⟨l, hl⟩, e1⟩ := hg.named (pr_left _ _ _ _) k
    have e2 := (hg.named (pr_right hij _ _) (k + 3)).2
    rw [hSy] at e2
    have e1 := e1 l hl
    have e2 := e2 l hl
    rw [disp_opp] at e2
    refine hb ?_
    nth_rewrite 1 [e1]
    rw [e2, ← hpq]
    show p + disp k l + (q + -disp k l) = p + q
    abel
  · -- both expand, in opposite directions
    set D := dirVec (k + d) with hD
    have hD0 : D ≠ 0 := dirVec_ne _
    have hk' : (rule (vw (pr i j (some ⟨p, none⟩) (some ⟨q, none⟩)) j (k + 3))).2 = .expand d := by
      rw [hSy]; exact hk
    have hq' : q + dirVec (k + 3 + d) = q - D := by rw [dirVec_opp, ← sub_eq_add_neg]
    have hpD : p ≠ p + D := ne_add_dirVec p _
    have hqD : q ≠ q - D := by intro h; exact hD0 (by simpa using (congrArg (q - ·) h).symm)
    have g1 : Go rule out b {i, j} (pr i j (some ⟨p, none⟩) (some ⟨q, none⟩))
        (pr i j (some ⟨p, some (p + D)⟩) (some ⟨q, some (q - D)⟩)) := by
      have h := go_two (rule := rule) (out := out) b (pr i j (some ⟨p, none⟩) (some ⟨q, none⟩)) hij
        (by rw [pr_left]; simp) (by rw [pr_right hij]; simp) k (k + 3)
      rw [want_out (pr_left _ _ _ _) hk (hbp.mono (by norm_num)),
        want_out (pr_right hij _ _) hk' (hbq.mono (by norm_num)),
        push_out hij hpb _ (by simp) (by intro h; exact hne (by simpa using h.symm)),
        pr_comm hij (some ⟨p, some _⟩), push_out hij.symm hqb _ ?_ ?_, ← pr_comm hij, hq'] at h
      · exact h
      · intro h
        simp only [Option.some.injEq, Amp.mk.injEq] at h
        exact hd1 h.2.symm
      · intro h
        simp only [Option.some.injEq, Amp.mk.injEq] at h
        exact hne h.1
    have hbox' : Box 9 (p + D) ∧ Box 9 (q - D) := by
      refine ⟨hbp.add _, ?_⟩
      rw [← hq']; exact hbq.add _
    by_cases hm : q - D = p + D
    · -- both toward the node between them
      exfalso
      refine hnw (g1.win ?_)
      have e1 : p = p + D + dirVec (k + d + 3) := (dirVec_back p _).symm
      have e2 : q = p + D + dirVec (k + d) := by rw [← hm]; simp [hD]
      have hw := h2 (p + D) (k + d) (by rw [← hpq]; nth_rewrite 2 [← hm]; abel)
        (by rw [← e2]; exact hqb) (by rw [← e1]; exact hpb)
      rw [← e2, ← e1] at hw
      rw [hm]
      exact hw
    · have hqp : q ≠ p + D := hd1
      have hpq' : p ≠ q - D := by
        intro h; apply hd1; rw [h]; abel
      -- `i` contracts
      have g2 := go_in (rule := rule) (out := out) (b := b) hij (p := p) (t := p + D)
        (T := some ⟨q, some (q - D)⟩) hpD (by simpa using hqp)
      by_cases hb1 : p + D = b
      · exfalso
        rw [ite_eq_left hb1] at g2
        have hb2 : q - D ≠ b := by
          intro h
          apply hb
          nth_rewrite 1 [← hb1]
          rw [← h, ← hpq]; abel
        refine hnw ((g1.trans g2).win ?_)
        rw [pr_comm hij]
        exact win_single_out hij.symm hqD hb2 hbox'.2
      · rw [ite_eq_right hb1] at g2
        have g3 := go_in (rule := rule) (out := out) (b := b) hij.symm (p := q) (t := q - D)
          (T := some ⟨p + D, none⟩) hqD (by simpa using Ne.symm hm)
        rw [← pr_comm hij, ← pr_comm hij] at g3
        by_cases hb2 : q - D = b
        · exfalso
          rw [ite_eq_left hb2] at g3
          exact hnw (((g1.trans g2).trans g3).win (win_single hij hb1 hbox'.1))
        · rw [ite_eq_right hb2] at g3
          refine ⟨_, _, {i, j}, {i} ∪ {j}, g1, g2.trans g3, fun x hx => hS x (by
            simp only [Finset.mem_union, not_or] at hx; exact hx.1), ⟨?_, p + D, q - D, ?_, hd2 hm, hb1, hb2, rfl⟩,
            Or.inr ?_⟩
          · intro h
            exact hnw (((g1.trans g2).trans g3).win h)
          · rw [← hpq]; abel
          · intro h
            have := congrFun h i
            simp [pr] at this

theorem dirVec_odd (x : Node) (d : ZMod 6) (y : Node) : x + x ≠ y + (y + dirVec d) := by
  intro h
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.fst_add, Prod.snd_add] at h1 h2
  have : ∀ d, (dirVec d).1 % 2 ≠ 0 ∨ (dirVec d).2 % 2 ≠ 0 := by decide
  have := this d
  omega

/-! ### One survivor expanded toward the other -/

section Pair
variable {b : Node} {i j : Fin 3} (hij : i ≠ j) {p : Node} {e : ZMod 6} (hp : Box 6 p) (hb : p ≠ b)
include hij hp hb

/-- If the contracted survivor does not move away, nothing changes any more: the adversary wins, or
the output at this view names `b`. -/
theorem stuck_or (hb' : p + dirVec e ≠ b)
    (hβ : (rule seesPush).2 = .stay ∨ (rule seesPush).2 = .expand 0) :
    Win rule out b (pr i j (some ⟨p, none⟩) (some ⟨p + dirVec e, some p⟩)) ∨ Names out e (b - p) := by
  have hv := vw_push hij (hp.mono (by norm_num : (6 : ℤ) ≤ 10)) e
  have g1 : Go rule out b {i} (pr i j (some ⟨p, none⟩) (some ⟨p + dirVec e, some p⟩))
      (pr i j (some ⟨p, none⟩) (some ⟨p + dirVec e, some p⟩)) := by
    rcases hβ with h | h
    · exact go_stay hb (k := e) (by rw [hv]; exact h)
    · have g := go_one (rule := rule) (out := out) b
        (pr i j (some ⟨p, none⟩) (some ⟨p + dirVec e, some p⟩)) i e
      rwa [want_out (pr_left _ _ _ _) (by rw [hv]; exact h) (hp.mono (by norm_num)), add_zero,
        push_taken hij hb] at g
  have g2 := go_block (rule := rule) (out := out) (b := b) hij.symm (p := p + dirVec e) (t := p)
    (T := some ⟨p, none⟩) hb' (by simp)
  rw [← pr_comm hij] at g2
  by_cases hg : Gd rule out b (pr i j (some ⟨p, none⟩) (some ⟨p + dirVec e, some p⟩))
  · right
    have h1 := hg.named (pr_left _ _ _ _) e
    rw [hv] at h1
    exact ⟨h1.1, fun l hl => by rw [h1.2 l hl]; simp⟩
  · left
    refine win_of_frozen (g1.trans g2) (fun x hx => ?_) hg
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx
    simp [pr, hx.1, hx.2]

/-- If the contracted survivor moves away, the other one follows: the adversary wins, or it leads the
pair to two contracted neighbours, one of them at `p`. -/
theorem follow {d : ZMod 6} (hd : d ≠ 0) (hβ : (rule seesPush).2 = .expand d) :
    Win rule out b (pr i j (some ⟨p, none⟩) (some ⟨p + dirVec e, some p⟩)) ∨
      p + dirVec (e + d) ≠ b ∧
      Go rule out b ({i} ∪ {i} ∪ {j}) (pr i j (some ⟨p, none⟩) (some ⟨p + dirVec e, some p⟩))
        (pr j i (some ⟨p, none⟩) (some ⟨p + dirVec (e + d), none⟩)) := by
  have hv := vw_push hij (hp.mono (by norm_num : (6 : ℤ) ≤ 10)) e
  have hw : p + dirVec e ≠ p + dirVec (e + d) := fun h =>
    hd ((dirVec_inj e d).1 (add_left_cancel h).symm)
  have g1 := go_out (rule := rule) (out := out) hij hb (hp.mono (by norm_num)) (k := e) (d := d)
    (T := some ⟨p + dirVec e, some p⟩) (by rw [hv]; exact hβ)
    (by intro h; simp only [Option.some.injEq, Amp.mk.injEq] at h; exact hw h.1)
    (by rintro U h; cases h; exact (ne_add_dirVec p e).symm)
  have g2 := go_in (rule := rule) (out := out) (b := b) hij (p := p) (t := p + dirVec (e + d))
    (T := some ⟨p + dirVec e, some p⟩) (ne_add_dirVec p _) (by simpa using fun h => hw (by rw [h]))
  by_cases h : p + dirVec (e + d) = b
  · left
    rw [ite_eq_left h, pr_comm hij none] at g2
    exact (g1.trans g2).win (win_single_out hij.symm (ne_add_dirVec p e).symm hb (hp.mono (by norm_num)))
  · right
    refine ⟨h, ?_⟩
    rw [ite_eq_right h, pr_comm hij (some ⟨_, none⟩)] at g2
    have g3 := go_in (rule := rule) (out := out) (b := b) hij.symm (p := p + dirVec e) (t := p)
      (T := some ⟨p + dirVec (e + d), none⟩) (ne_add_dirVec p e).symm
      (by simpa using (ne_add_dirVec p (e + d)).symm)
    rw [ite_eq_right hb] at g3
    exact (g1.trans g2).trans g3

omit hb in
/-- Two contracted neighbours that expand toward each other: the adversary chooses who succeeds. -/
theorem toward (hb' : p + dirVec e ≠ b) (ha : (rule seesOne).2 = .expand 0) :
    Go rule out b {j} (pr i j (some ⟨p, none⟩) (some ⟨p + dirVec e, none⟩))
      (pr i j (some ⟨p, none⟩) (some ⟨p + dirVec e, some p⟩)) := by
  have hv := vw_one hij.symm ((hp.add e).mono (by norm_num : (6 + 1 : ℤ) ≤ 10)) (e + 3)
  rw [dirVec_back] at hv
  have g := go_out (rule := rule) (out := out) hij.symm hb' ((hp.add e).mono (by norm_num)) (k := e + 3)
    (d := 0) (T := some ⟨p, none⟩) (by rw [hv]; exact ha) (by simp)
    (by rintro U h; cases h; exact ne_add_dirVec p e)
  rw [add_zero, dirVec_back, ← pr_comm hij, ← pr_comm hij] at g
  exact g

/-- **Two contracted neighbours lose**, wherever the black hole is. -/
theorem win_adjacent (hb' : p + dirVec e ≠ b) :
    Win rule out b (pr i j (some ⟨p, none⟩) (some ⟨p + dirVec e, none⟩)) := by
  by_cases ha : (rule seesOne).2 = .expand 0
  · by_cases hβ : (rule seesPush).2 = .stay ∨ (rule seesPush).2 = .expand 0
    · have g1 := toward (out := out) hij hp hb' ha
      have hb2 : p + dirVec e + dirVec (e + 3) ≠ b := by rw [dirVec_back]; exact hb
      have hv := vw_one hij (hp.mono (by norm_num : (6 : ℤ) ≤ 10)) e
      have g2 := go_out (rule := rule) (out := out) hij hb (hp.mono (by norm_num)) (k := e) (d := 0)
        (T := some ⟨p + dirVec e, none⟩) (by rw [hv]; exact ha) (by simp)
        (by rintro U h; cases h; exact (ne_add_dirVec p e).symm)
      rw [add_zero] at g2
      rcases stuck_or (out := out) hij hp hb hb' hβ with h | h1
      · exact g1.win h
      · -- the other orientation; its contracted survivor stands at `p + dirVec e`
        have hv' := vw_push hij.symm ((hp.add e).mono (by norm_num : (6 + 1 : ℤ) ≤ 10)) (e + 3)
        by_cases hW : Win rule out b (pr i j (some ⟨p, some (p + dirVec e)⟩) (some ⟨p + dirVec e, none⟩))
        · exact g2.win hW
        · exfalso
          rw [dirVec_back] at hv'
          have s1 : Go rule out b {j} (pr j i (some ⟨p + dirVec e, none⟩) (some ⟨p, some (p + dirVec e)⟩))
              (pr j i (some ⟨p + dirVec e, none⟩) (some ⟨p, some (p + dirVec e)⟩)) := by
            rcases hβ with h | h
            · exact go_stay hb' (k := e + 3) (by rw [hv']; exact h)
            · have g := go_one (rule := rule) (out := out) b
                (pr j i (some ⟨p + dirVec e, none⟩) (some ⟨p, some (p + dirVec e)⟩)) j (e + 3)
              rwa [want_out (pr_left _ _ _ _) (by rw [hv']; exact h) ((hp.add e).mono (by norm_num)),
                add_zero, dirVec_back, push_taken hij.symm hb'] at g
          have s2 := go_block (rule := rule) (out := out) (b := b) hij (p := p) (t := p + dirVec e)
            (T := some ⟨p + dirVec e, none⟩) hb (by simp)
          rw [← pr_comm hij] at s1
          by_cases hg : Gd rule out b (pr i j (some ⟨p, some (p + dirVec e)⟩) (some ⟨p + dirVec e, none⟩))
          · have h2 := hg.named (pr_right hij _ _) (e + 3)
            rw [pr_comm hij, hv'] at h2
            have h2' : Names out (e + 3) (b - (p + dirVec e)) :=
              ⟨h2.1, fun l hl => by rw [h2.2 l hl]; simp⟩
            have := h1.opp h2'
            refine dirVec_odd b e p ?_
            rw [sub_eq_iff_eq_add] at this
            nth_rewrite 1 [this]
            abel
          · refine hW (win_of_frozen (s1.trans s2) (fun x hx => ?_) hg)
            simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx
            simp [pr, hx.1, hx.2]
    · -- the pair turns around the node `p` for ever
      obtain ⟨d, hd, hd0⟩ : ∃ d, (rule seesPush).2 = .expand d ∧ d ≠ 0 := by
        rcases h : (rule seesPush).2 with _ | d
        · exact absurd (Or.inl h) hβ
        · exact ⟨d, rfl, fun h0 => hβ (Or.inr (by rw [h, h0]))⟩
      by_contra hcon
      refine hcon (win_of_trap (fun f => ¬ Win rule out b f ∧ ∃ i j : Fin 3, i ≠ j ∧ ∃ e,
        p + dirVec e ≠ b ∧ f = pr i j (some ⟨p, none⟩) (some ⟨p + dirVec e, none⟩)) ?_
        ⟨hcon, i, j, hij, e, hb', rfl⟩)
      clear hcon hb' hij
      rintro f ⟨hnw, i, j, hij, e, he, rfl⟩
      have g1 := toward (out := out) hij hp he ha
      rcases follow (out := out) hij hp hb (e := e) hd0 hd with h | ⟨hw, g2⟩
      · exact absurd (g1.win h) hnw
      · refine ⟨_, _, _, _, g1, g2, fun x hx => ?_,
          ⟨fun h => hnw ((g1.trans g2).win h), j, i, hij.symm, e + d, hw, rfl⟩, Or.inr fun h => ?_⟩
        · simp only [Finset.mem_union, Finset.mem_singleton, not_or] at hx
          simp [pr, hx.1, hx.2.1.1]
        · have := congrFun h j
          rw [pr_right hij, pr_right hij] at this
          simp at this
  · refine win_mirror hij (σ := p + (p + dirVec e)) ?_ (dirVec_odd b e p)
      (fun _ _ _ _ _ h => absurd h ha) (fun m d h => absurd h (dirVec_odd m e p)) rfl ?_ hb hb'
    · have := dirVec_le e
      simp only [Box, Prod.fst_add, Prod.snd_add] at hp ⊢
      omega
    · have : ∀ e, Off (dirVec e) := by decide
      simpa using this e

/-- **One survivor expanded toward the other**: the adversary wins, or the output names `b`. -/
theorem win_or_names (hb' : p + dirVec e ≠ b) :
    Win rule out b (pr i j (some ⟨p, none⟩) (some ⟨p + dirVec e, some p⟩)) ∨ Names out e (b - p) := by
  by_cases hβ : (rule seesPush).2 = .stay ∨ (rule seesPush).2 = .expand 0
  · exact stuck_or hij hp hb hb' hβ
  · obtain ⟨d, hd, hd0⟩ : ∃ d, (rule seesPush).2 = .expand d ∧ d ≠ 0 := by
      rcases h : (rule seesPush).2 with _ | d
      · exact absurd (Or.inl h) hβ
      · exact ⟨d, rfl, fun h0 => hβ (Or.inr (by rw [h, h0]))⟩
    rcases follow (out := out) hij hp hb (e := e) hd0 hd with h | ⟨hw, g⟩
    · exact Or.inl h
    · exact Or.inl (g.win (win_adjacent hij.symm hp hb hw))

/-- **Both survivors expanded toward the node `p` between them**: the adversary chooses who enters it,
and the output cannot be right both times. -/
theorem win_both (h1 : p + dirVec e ≠ b) (h2 : p + dirVec (e + 3) ≠ b) :
    Win rule out b (pr i j (some ⟨p + dirVec (e + 3), some p⟩) (some ⟨p + dirVec e, some p⟩)) := by
  have hne : dirVec (e + 3) ≠ dirVec e := fun h => absurd ((dirVec_inj e 3).1 h) (by decide)
  have g1 := go_in (rule := rule) (out := out) (b := b) hij (p := p + dirVec (e + 3)) (t := p)
    (T := some ⟨p + dirVec e, some p⟩) (ne_add_dirVec p _).symm
    (by simpa using dirVec_ne e)
  have g2 := go_in (rule := rule) (out := out) (b := b) hij.symm (p := p + dirVec e) (t := p)
    (T := some ⟨p + dirVec (e + 3), some p⟩) (ne_add_dirVec p _).symm
    (by simpa using dirVec_ne (e + 3))
  rw [ite_eq_right hb] at g1 g2
  rcases win_or_names (rule := rule) (out := out) hij hp hb h1 with h | n1
  · exact g1.win h
  rcases win_or_names (rule := rule) (out := out) hij.symm hp hb h2 with h | n2
  · rw [pr_comm hij]; exact g2.win h
  · exfalso
    have := n1.opp n2
    simp only [Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg] at this
    exact hb (Prod.ext (by omega) (by omega))

end Pair

/-- **Two contracted survivors lose, unless the black hole is their midpoint.** -/
theorem win_pair {b p q : Node} {i j : Fin 3} (hij : i ≠ j) (hσ : Box 12 (p + q))
    (hb : b + b ≠ p + q) (hoff : Off (q - p)) (hp : p ≠ b) (hq : q ≠ b) :
    Win rule out b (pr i j (some ⟨p, none⟩) (some ⟨q, none⟩)) := by
  refine win_mirror hij (hσ.mono (by norm_num)) hb (fun p d hs h1 h2 _ => win_adjacent hij ?_ h1 h2)
    (fun m d hm h1 h2 => win_both hij ?_ ?_ h1 h2) rfl hoff hp hq
  · rw [← hs] at hσ
    have := dirVec_le d
    simp only [Box, Prod.fst_add, Prod.snd_add] at hσ ⊢
    omega
  · rw [← hm] at hσ
    simp only [Box, Prod.fst_add, Prod.snd_add] at hσ ⊢
    omega
  · rintro rfl; exact hb hm

/-! ## Three particles in a line -/

/-- A contracted particle at `p`. -/
abbrev C (p : Node) : Option Silbot.Shape := some ⟨p, none⟩

/-- A particle at `p` expanded toward `t`. -/
abbrev X (p t : Node) : Option Silbot.Shape := some ⟨p, some t⟩

/-- The straight start: `y = (-1,0)`, `m = (0,0)`, `z = (1,0)`. -/
abbrev row : Conf := ![C (-1, 0), C (0, 0), C (1, 0)]

theorem dir_cases : ∀ d : ZMod 6, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by decide

theorem pr_zero_one (a c : Option Silbot.Shape) : ![a, c, none] = pr 0 1 a c := by
  funext x; fin_cases x <;> rfl
theorem pr_zero_two (a c : Option Silbot.Shape) : ![a, none, c] = pr 0 2 a c := by
  funext x; fin_cases x <;> rfl
theorem pr_one_two (a c : Option Silbot.Shape) : ![none, a, c] = pr 1 2 a c := by
  funext x; fin_cases x <;> rfl

theorem one_out {b : Node} {f f' : Conf} (i : Fin 3) {p : Node} {k d : ZMod 6}
    (hf : f i = some ⟨p, none⟩) (hr : (rule (vw f i k)).2 = .expand d)
    (h : push b f i (resolve field ⟨p, none⟩ ⟨k, false⟩ (.expand d)) = f') : Go rule out b {i} f f' := by
  have g := go_one (rule := rule) (out := out) b f i k
  rwa [want_con rule hf, hr, h] at g

theorem one_stay {b : Node} {f f' : Conf} (i : Fin 3) {p : Node} {k : ZMod 6}
    (hf : f i = some ⟨p, none⟩) (hr : (rule (vw f i k)).2 = .stay)
    (h : push b f i .stay = f') : Go rule out b {i} f f' := by
  have g := go_one (rule := rule) (out := out) b f i k
  rwa [want_stay hf hr, h] at g

theorem one_in {b : Node} {f f' : Conf} (i : Fin 3) {p t : Node}
    (hf : f i = some ⟨p, some t⟩) (h : push b f i .stay = f') : Go rule out b {i} f f' := by
  have g := go_one (rule := rule) (out := out) b f i 0
  rwa [want_exp rule hf, h] at g

theorem push_alive {b : Node} {f : Conf} {i : Fin 3} {S N : Silbot.Shape} {a : Silbot.Decision}
    (hf : f i = some S) (e : mv f S a = N) (hN : N.head ≠ b) :
    push b f i a = Function.update f i (some N) := by
  simp only [push, hf, e, ite_eq_right hN]

theorem push_dead {b : Node} {f : Conf} {i : Fin 3} {S N : Silbot.Shape} {a : Silbot.Decision}
    (hf : f i = some S) (e : mv f S a = N) (hN : N.head = b) :
    push b f i a = Function.update f i none := by
  simp only [push, hf, e, ite_eq_left hN]

/-- The two far nodes at which the black hole may lie without being met. -/
def Far (b : Node) : Prop := b = (5, 0) ∨ b = (6, 0)

variable (rule out) in
/-- Particle `i` does not change the configuration `f`, when the black hole is far away. -/
def Still (f : Conf) (i : Fin 3) : Prop := ∀ b, Far b → Go rule out b {i} f f

/-- The nodes at which the lower bound puts the black hole. -/
def Free (b : Node) : Prop := Box 8 b ∧ b ≠ (-1, 0) ∧ b ≠ (0, 0) ∧ b ≠ (1, 0)

instance (b : Node) : Decidable (Free b) := by unfold Free Box; infer_instance

section Main
variable (H : ∀ b, Free b → ¬ Win rule out b row)
include H

/-- **Two worlds**: a configuration that never changes cannot be right for two black holes. -/
theorem no_still {f : Conf} (hr : ∀ b, Far b → ∃ S, Go rule out b S row f)
    (h0 : Still rule out f 0) (h1 : Still rule out f 1) (h2 : Still rule out f 2) : False := by
  have key : ∀ b, Far b → Gd rule out b f := by
    intro b hb
    by_contra hg
    obtain ⟨S, g⟩ := hr b hb
    refine H b ?_ (g.win (win_of_frozen (((h0 b hb).trans (h1 b hb)).trans (h2 b hb)) ?_ hg))
    · rcases hb with rfl | rfl <;> decide
    · intro i hi; exfalso; revert hi; fin_cases i <;> simp
  exact absurd ((key _ (Or.inl rfl)).unique (key _ (Or.inr rfl))) (by decide)

/-- The end `y` stays, or expands toward the middle. -/
theorem end_cases : (rule (vw row 0 0)).2 = .stay ∨ (rule (vw row 0 0)).2 = .expand 0 := by
  rcases hr : (rule (vw row 0 0)).2 with _ | d
  · exact Or.inl rfl
  by_cases hd : d = 0
  · exact Or.inr (by rw [hd])
  exfalso
  refine H ((-1, 0) + dirVec d) (by clear hr; revert d; decide) ?_
  have g1 : Go rule out ((-1, 0) + dirVec d) {0} row
      ![X (-1, 0) ((-1, 0) + dirVec d), C (0, 0), C (1, 0)] :=
    one_out 0 rfl hr (by clear hr; revert d; decide +kernel)
  have g2 : Go rule out ((-1, 0) + dirVec d) {0}
      ![X (-1, 0) ((-1, 0) + dirVec d), C (0, 0), C (1, 0)] ![none, C (0, 0), C (1, 0)] :=
    one_in 0 rfl (by clear hr g1; revert d; decide +kernel)
  refine (g1.trans g2).win ?_
  rw [pr_one_two]
  exact win_adjacent (e := 0) (by decide) (by unfold Box; decide)
    (by clear hr g1 g2; revert d; decide) (by clear hr g1 g2; revert d; decide)

omit H in
theorem row_mirror : vw row 2 3 = vw row 0 0 := by
  unfold vw look
  rw [View.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

omit H in
theorem row_middle : vw row 1 3 = vw row 1 0 := by
  unfold vw look
  rw [View.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

/-- The ends do not expand toward the middle: otherwise both do, and then the middle is stuck. -/
theorem end_stays : (rule (vw row 0 0)).2 = .stay := by
  rcases end_cases H with h | h
  · exact h
  exfalso
  have h' : (rule (vw row 2 3)).2 = .expand 0 := by rw [row_mirror]; exact h
  have g : ∀ b, (b ≠ (-1, 0) ∧ b ≠ (1, 0)) → Go rule out b {0, 2} row
      ![X (-1, 0) (0, 0), C (0, 0), X (1, 0) (0, 0)] := by
    intro b hb
    have g := go_two (rule := rule) (out := out) b row (i := 0) (j := 2) (by decide) (by simp)
      (by simp) 0 3
    rw [want_con rule (p := (-1, 0)) rfl, want_con rule (p := (1, 0)) rfl, h, h'] at g
    convert g using 1
    have e1 : push b row 0 (resolve field ⟨(-1, 0), none⟩ ⟨0, false⟩ (.expand 0)) =
        ![X (-1, 0) (0, 0), C (0, 0), C (1, 0)] := by
      have e : mv row ⟨(-1, 0), none⟩ (resolve field ⟨(-1, 0), none⟩ ⟨0, false⟩ (.expand 0)) =
        ⟨(-1, 0), some (0, 0)⟩ := by decide +kernel
      rw [push_alive rfl e (Ne.symm hb.1)]
      funext x; fin_cases x <;> rfl
    rw [e1]
    have e : mv ![X (-1, 0) (0, 0), C (0, 0), C (1, 0)] ⟨(1, 0), none⟩
        (resolve field ⟨(1, 0), none⟩ ⟨3, false⟩ (.expand 0)) = ⟨(1, 0), some (0, 0)⟩ := by
      decide +kernel
    rw [push_alive rfl e (Ne.symm hb.2)]
    funext x; fin_cases x <;> rfl
  have s0 : Still rule out ![X (-1, 0) (0, 0), C (0, 0), X (1, 0) (0, 0)] 0 := by
    rintro b (rfl | rfl) <;> exact one_in 0 rfl (by decide +kernel)
  have s2 : Still rule out ![X (-1, 0) (0, 0), C (0, 0), X (1, 0) (0, 0)] 2 := by
    rintro b (rfl | rfl) <;> exact one_in 2 rfl (by decide +kernel)
  have hreach : ∀ b, Far b → ∃ S, Go rule out b S row ![X (-1, 0) (0, 0), C (0, 0), X (1, 0) (0, 0)] :=
    fun b hb => ⟨_, g b (by rcases hb with rfl | rfl <;> decide)⟩
  rcases hr : (rule (vw ![X (-1, 0) (0, 0), C (0, 0), X (1, 0) (0, 0)] 1 0)).2 with _ | d
  · refine no_still H hreach s0 ?_ s2
    rintro b (rfl | rfl) <;> exact one_stay 1 rfl hr (by decide +kernel)
  by_cases hd : d = 0 ∨ d = 3
  · refine no_still H hreach s0 ?_ s2
    rintro b (rfl | rfl) <;> exact one_out 1 rfl hr (by clear hr; revert d; decide +kernel)
  · refine H ((0, 0) + dirVec d) (by clear hr; revert d; decide) ?_
    have g1 : Go rule out ((0, 0) + dirVec d) {1} ![X (-1, 0) (0, 0), C (0, 0), X (1, 0) (0, 0)]
        ![X (-1, 0) (0, 0), X (0, 0) ((0, 0) + dirVec d), X (1, 0) (0, 0)] :=
      one_out 1 rfl hr (by clear hr; revert d; decide +kernel)
    have g2 : Go rule out ((0, 0) + dirVec d) {1}
        ![X (-1, 0) (0, 0), X (0, 0) ((0, 0) + dirVec d), X (1, 0) (0, 0)]
        ![X (-1, 0) (0, 0), none, X (1, 0) (0, 0)] :=
      one_in 1 rfl (by clear hr g1; revert d; decide +kernel)
    refine (((g _ ?_).trans g1).trans g2).win ?_
    · clear hr g1 g2; revert d; decide
    rw [pr_zero_two]
    have hw := win_both (rule := rule) (out := out) (b := (0, 0) + dirVec d) (i := 0) (j := 2)
      (p := (0, 0)) (e := 0) (by decide) (by unfold Box; decide)
      (by clear hr g1 g2; revert d; decide) (by clear hr g1 g2; revert d; decide)
      (by clear hr g1 g2; revert d; decide)
    exact hw

/-- The first move: the middle expands toward an end. The adversary makes it the end `z`. -/
theorem first (b : Node) (hb : b ≠ (0, 0)) :
    Go rule out b {1} row ![C (-1, 0), X (0, 0) (1, 0), C (1, 0)] := by
  have hs := end_stays H
  have s0 : Still rule out row 0 := by
    rintro b (rfl | rfl) <;> exact one_stay 0 rfl hs (by decide +kernel)
  have s2 : Still rule out row 2 := by
    rintro b (rfl | rfl) <;> exact one_stay 2 rfl (k := 3) (by rw [row_mirror]; exact hs)
      (by decide +kernel)
  have fin : ∀ k d : ZMod 6, k + d = 0 → (rule (vw row 1 k)).2 = .expand d →
      Go rule out b {1} row ![C (-1, 0), X (0, 0) (1, 0), C (1, 0)] := by
    intro k d hkd hr
    refine one_out 1 rfl hr ?_
    have e : mv row ⟨(0, 0), none⟩ (resolve field ⟨(0, 0), none⟩ ⟨k, false⟩ (.expand d)) =
        ⟨(0, 0), some (1, 0)⟩ := by clear hr; revert k d; decide +kernel
    rw [push_alive rfl e (Ne.symm hb)]
    funext x; fin_cases x <;> rfl
  rcases hr : (rule (vw row 1 0)).2 with _ | d
  · refine (no_still H (fun b _ => ⟨∅, go_refl b row⟩) s0 ?_ s2).elim
    rintro b (rfl | rfl) <;> exact one_stay 1 rfl hr (by decide +kernel)
  by_cases h0 : d = 0
  · exact fin 0 d (by rw [h0]; rfl) hr
  by_cases h3 : d = 3
  · exact fin 3 d (by rw [h3]; rfl) (by rw [row_middle]; exact hr)
  exfalso
  refine H ((0, 0) + dirVec d) (by clear hr fin; revert d; decide) ?_
  have g1 : Go rule out ((0, 0) + dirVec d) {1} row
      ![C (-1, 0), X (0, 0) ((0, 0) + dirVec d), C (1, 0)] :=
    one_out 1 rfl hr (by clear hr; revert d; decide +kernel)
  have g2 : Go rule out ((0, 0) + dirVec d) {1} ![C (-1, 0), X (0, 0) ((0, 0) + dirVec d), C (1, 0)]
      ![C (-1, 0), none, C (1, 0)] :=
    one_in 1 rfl (by clear hr g1; revert d; decide +kernel)
  refine (g1.trans g2).win ?_
  rw [pr_zero_two]
  refine win_pair (by decide) (by unfold Box; decide) ?_ (by decide) ?_ ?_ <;>
    (clear hr g1 g2 fin; revert d; decide)

/-- The node `(-1,0)` or one of its neighbours. -/
def spot : Option (ZMod 6) → Node
  | none => (-1, 0)
  | some d => (-1, 0) + dirVec d

/-- While `m` is expanded toward `z`, the particle `z` never leaves: if it did, it could die, and the
two survivors would lose. Here `y` stands at `(-1,0)` or at a neighbour `w` of it. -/
theorem z_still (w : Node) (hw : w = (-1, 0) ∨ ∃ d, d ≠ 0 ∧ w = (-1, 0) + dirVec d)
    (hr : ∀ b, b ≠ (0, 0) → b ≠ (-1, 0) → b ≠ w → ∃ S, Go rule out b S row ![C w, X (0, 0) (1, 0), C (1, 0)]) :
    Still rule out ![C w, X (0, 0) (1, 0), C (1, 0)] 2 := by
  obtain ⟨e, he⟩ : ∃ e : Option (ZMod 6), e ≠ some 0 ∧ w = spot e := by
    rcases hw with h | ⟨d, h0, h⟩
    · exact ⟨none, by simp, h⟩
    · exact ⟨some d, by simpa using h0, h⟩
  clear hw
  obtain ⟨he0, rfl⟩ := he
  rcases ha : (rule (vw ![C (spot e), X (0, 0) (1, 0), C (1, 0)] 2 0)).2 with _ | d
  · rintro b (rfl | rfl) <;> exact one_stay 2 rfl ha (by clear ha hr; revert e; decide +kernel)
  by_cases hd : d = 3
  · rintro b (rfl | rfl) <;> exact one_out 2 rfl ha (by clear ha hr; subst hd; revert e; decide +kernel)
  exfalso
  obtain ⟨S, g0⟩ := hr ((1, 0) + dirVec d) (by clear ha hr; revert d; decide)
    (by clear ha hr; revert d; decide) (by clear ha hr; revert e d; decide +kernel)
  refine H ((1, 0) + dirVec d) (by clear ha hr g0; revert d; decide) (g0.win ?_)
  have g1 : Go rule out ((1, 0) + dirVec d) {2} _ ![C (spot e), X (0, 0) (1, 0),
      X (1, 0) ((1, 0) + dirVec d)] :=
    one_out 2 rfl ha (by clear ha hr g0; revert e d; decide +kernel)
  have g2 : Go rule out ((1, 0) + dirVec d) {2} ![C (spot e), X (0, 0) (1, 0),
      X (1, 0) ((1, 0) + dirVec d)] ![C (spot e), X (0, 0) (1, 0), none] :=
    one_in 2 rfl (by clear ha hr g0 g1; revert e d; decide +kernel)
  have g3 : Go rule out ((1, 0) + dirVec d) {1} ![C (spot e), X (0, 0) (1, 0), none] ![C (spot e), C (1, 0), none] :=
    one_in 1 rfl (by clear ha hr g0 g1 g2; revert e d; decide +kernel)
  refine ((g1.trans g2).trans g3).win ?_
  rw [pr_zero_one]
  refine win_pair (by decide) ?_ ?_ ?_ ?_ ?_
  all_goals clear ha hr g0 g1 g2 g3
  · unfold Box; revert e; decide +kernel
  · revert e d; decide +kernel
  · revert e; decide +kernel
  · revert e d; decide +kernel
  · revert d; decide +kernel

omit H in
/-- `m` is blocked while `z` stays. -/
theorem m_still (a : Option Silbot.Shape) : Still rule out ![a, X (0, 0) (1, 0), C (1, 0)] 1 := by
  intro b hb
  refine one_in 1 rfl ?_
  have e : mv ![a, X (0, 0) (1, 0), C (1, 0)] ⟨(0, 0), some (1, 0)⟩ .stay = ⟨(0, 0), some (1, 0)⟩ := by
    have : Occ ![a, X (0, 0) (1, 0), C (1, 0)] (1, 0) := ⟨2, rfl⟩
    simp only [mv, this, ite_true]
  rw [push_alive rfl e (by rcases hb with rfl | rfl <;> decide)]
  funext x; fin_cases x <;> rfl

/-- `y` does not expand toward the node `(0,0)` of `m`. -/
theorem y_not_in (w : Node) (hw : w = (-1, 0) ∨ w = (-1, 1) ∨ w = (0, -1))
    (hr : ∀ b, b ≠ (0, 0) → b ≠ (-1, 0) → b ≠ w → ∃ S, Go rule out b S row ![X w (0, 0), X (0, 0) (1, 0), C (1, 0)]) :
    False := by
  have s0 : Still rule out ![X w (0, 0), X (0, 0) (1, 0), C (1, 0)] 0 := by
    rintro b (rfl | rfl) <;> rcases hw with rfl | rfl | rfl <;> exact one_in 0 rfl (by decide +kernel)
  have hreach : ∀ b, Far b → ∃ S, Go rule out b S row ![X w (0, 0), X (0, 0) (1, 0), C (1, 0)] := by
    intro b hb
    refine hr b ?_ ?_ ?_ <;> rcases hb with rfl | rfl <;> rcases hw with rfl | rfl | rfl <;> decide
  rcases ha : (rule (vw ![X w (0, 0), X (0, 0) (1, 0), C (1, 0)] 2 0)).2 with _ | d
  · refine no_still H hreach s0 (m_still _) ?_
    rintro b (rfl | rfl) <;> exact one_stay 2 rfl ha
      (by clear ha hr hreach s0; rcases hw with rfl | rfl | rfl <;> decide +kernel)
  by_cases hd : d = 3
  · refine no_still H hreach s0 (m_still _) ?_
    rintro b (rfl | rfl) <;> exact one_out 2 rfl ha
      (by clear ha hr hreach s0; subst hd; rcases hw with rfl | rfl | rfl <;> decide +kernel)
  obtain ⟨S, g0⟩ := hr ((1, 0) + dirVec d) (by clear ha hr hreach s0; revert d; decide)
    (by clear ha hr hreach s0; revert d; decide)
    (by clear ha hr hreach s0; rcases hw with rfl | rfl | rfl <;> revert d <;> decide)
  refine H ((1, 0) + dirVec d) (by clear ha hr hreach s0 g0; revert d; decide) (g0.win ?_)
  have g1 : Go rule out ((1, 0) + dirVec d) {2} _
      ![X w (0, 0), X (0, 0) (1, 0), X (1, 0) ((1, 0) + dirVec d)] :=
    one_out 2 rfl ha
      (by clear ha hr hreach s0 g0; rcases hw with rfl | rfl | rfl <;> revert d <;> decide +kernel)
  have g2 : Go rule out ((1, 0) + dirVec d) {2}
      ![X w (0, 0), X (0, 0) (1, 0), X (1, 0) ((1, 0) + dirVec d)] ![X w (0, 0), X (0, 0) (1, 0), none] :=
    one_in 2 rfl
      (by clear ha hr hreach s0 g0 g1; rcases hw with rfl | rfl | rfl <;> revert d <;> decide +kernel)
  have g3 : Go rule out ((1, 0) + dirVec d) {1}
      ![X w (0, 0), X (0, 0) (1, 0), none] ![X w (0, 0), C (1, 0), none] :=
    one_in 1 rfl
      (by clear ha hr hreach s0 g0 g1 g2; rcases hw with rfl | rfl | rfl <;> revert d <;> decide +kernel)
  have g4 : Go rule out ((1, 0) + dirVec d) {0}
      ![X w (0, 0), C (1, 0), none] ![C (0, 0), C (1, 0), none] :=
    one_in 0 rfl
      (by clear ha hr hreach s0 g0 g1 g2 g3; rcases hw with rfl | rfl | rfl <;> revert d <;> decide +kernel)
  refine (((g1.trans g2).trans g3).trans g4).win ?_
  rw [pr_zero_one]
  exact win_adjacent (e := 0) (by decide) (by unfold Box; decide)
    (by clear ha hr hreach s0 g0 g1 g2 g3 g4; revert d; decide)
    (by clear ha hr hreach s0 g0 g1 g2 g3 g4; revert d; decide)

/-- If `y` enters the black hole at `t` while `m` is expanded toward `z`, the output names `t`. -/
theorem y_dies (w t : Node) (hwt : w ≠ t) (ht : Free t)
    (hr : ∃ S, Go rule out t S row ![X w t, X (0, 0) (1, 0), C (1, 0)]) :
    Names out 3 (t - (1, 0)) := by
  obtain ⟨S, g⟩ := hr
  obtain ⟨h0, h1, h2, h3⟩ := ht
  have g1 : Go rule out t {0} ![X w t, X (0, 0) (1, 0), C (1, 0)] ![none, X (0, 0) (1, 0), C (1, 0)] := by
    refine one_in 0 rfl ?_
    have e : mv ![X w t, X (0, 0) (1, 0), C (1, 0)] ⟨w, some t⟩ .stay = ⟨t, none⟩ := by
      have : ¬ Occ ![X w t, X (0, 0) (1, 0), C (1, 0)] t := by
        rintro ⟨x, hx⟩
        fin_cases x
        · exact hwt (by simpa using hx)
        · exact h2 (by simpa using hx.symm)
        · exact h3 (by simpa using hx.symm)
      simp only [mv, this, ite_false]
    rw [push_dead rfl e rfl]
    funext x; fin_cases x <;> rfl
  have hw := win_or_names (rule := rule) (out := out) (b := t) (i := 2) (j := 1) (p := (1, 0)) (e := 3)
    (by decide) (by unfold Box; decide) (Ne.symm h3) (by
      have e : ((1, 0) : Node) + dirVec 3 = (0, 0) := by decide
      rw [e]; exact Ne.symm h2)
  refine hw.resolve_left fun h => H t ⟨h0, h1, h2, h3⟩ ((g.trans g1).win ?_)
  rw [pr_one_two, pr_comm (by decide)]
  exact h

end Main

/-- **Every one-colour algorithm loses from the straight start**, for some black hole. -/
theorem exists_win : ∃ b, Free b ∧ Win rule out b row := by
  by_contra hcon
  have H : ∀ b, Free b → ¬ Win rule out b row := fun b hb hw => hcon ⟨b, hb, hw⟩
  clear hcon
  have hr1 : ∀ b, b ≠ (0, 0) → ∃ S, Go rule out b S row ![C (-1, 0), X (0, 0) (1, 0), C (1, 0)] :=
    fun b hb => ⟨_, first H b hb⟩
  have z1 := z_still H (-1, 0) (Or.inl rfl) (fun b h _ _ => hr1 b h)
  have hfar : ∀ b, Far b → b ≠ (0, 0) := by rintro b (rfl | rfl) <;> decide
  rcases ha : (rule (vw ![C (-1, 0), X (0, 0) (1, 0), C (1, 0)] 0 0)).2 with _ | d
  · refine no_still H (fun b hb => hr1 b (hfar b hb)) ?_ (m_still _) z1
    rintro b (rfl | rfl) <;> exact one_stay 0 rfl ha (by decide +kernel)
  -- `y` expands toward `w`
  have e1 : ∀ b, b ≠ (-1, 0) → Go rule out b {0} ![C (-1, 0), X (0, 0) (1, 0), C (1, 0)]
      ![X (-1, 0) ((-1, 0) + dirVec d), X (0, 0) (1, 0), C (1, 0)] := by
    intro b hb
    refine one_out 0 rfl ha ?_
    have e : mv ![C (-1, 0), X (0, 0) (1, 0), C (1, 0)] ⟨(-1, 0), none⟩
        (resolve field ⟨(-1, 0), none⟩ ⟨0, false⟩ (.expand d)) = ⟨(-1, 0), some ((-1, 0) + dirVec d)⟩ := by
      clear ha; revert d; decide +kernel
    rw [push_alive rfl e (Ne.symm hb)]
    funext x; fin_cases x <;> rfl
  have hr2 : ∀ b, b ≠ (0, 0) → b ≠ (-1, 0) → ∃ S, Go rule out b S row
      ![X (-1, 0) ((-1, 0) + dirVec d), X (0, 0) (1, 0), C (1, 0)] := by
    intro b h0 h1
    obtain ⟨S, g⟩ := hr1 b h0
    exact ⟨_, g.trans (e1 b h1)⟩
  by_cases hd0 : d = 0
  · subst hd0
    exact y_not_in H (-1, 0) (Or.inl rfl) (fun b h0 h1 _ => hr2 b h0 h1)
  have hwF : Free ((-1, 0) + dirVec d) := by clear ha e1 hr2; revert d; decide
  have n1 := y_dies H (-1, 0) _ (ne_add_dirVec _ _) hwF (hr2 _ hwF.2.2.1 hwF.2.1)
  -- `y` enters `w`
  set w : Node := (-1, 0) + dirVec d with hw
  have e2 : ∀ b, b ≠ w → Go rule out b {0} ![X (-1, 0) w, X (0, 0) (1, 0), C (1, 0)]
      ![C w, X (0, 0) (1, 0), C (1, 0)] := by
    intro b hb
    refine one_in 0 rfl ?_
    have e : mv ![X (-1, 0) w, X (0, 0) (1, 0), C (1, 0)] ⟨(-1, 0), some w⟩ .stay = ⟨w, none⟩ := by
      have : ¬ Occ ![X (-1, 0) w, X (0, 0) (1, 0), C (1, 0)] w := by
        rintro ⟨x, hx⟩
        fin_cases x
        · exact hwF.2.1 (by simpa using hx.symm)
        · exact hwF.2.2.1 (by simpa using hx.symm)
        · exact hwF.2.2.2 (by simpa using hx.symm)
      simp only [mv, this, ite_false]
    rw [push_alive rfl e (Ne.symm hb)]
    funext x; fin_cases x <;> rfl
  have hr3 : ∀ b, b ≠ (0, 0) → b ≠ (-1, 0) → b ≠ w → ∃ S, Go rule out b S row
      ![C w, X (0, 0) (1, 0), C (1, 0)] := by
    intro b h0 h1 h2
    obtain ⟨S, g⟩ := hr2 b h0 h1
    exact ⟨_, g.trans (e2 b h2)⟩
  have z2 := z_still H w (Or.inr ⟨d, hd0, rfl⟩) hr3
  have hwfar : ∀ b, Far b → b ≠ (0, 0) ∧ b ≠ (-1, 0) ∧ b ≠ w := by
    clear ha e1 hr2 n1 e2 hr3 z2 hwF
    rintro b (rfl | rfl) <;> (rw [hw]; clear hw w; revert d; decide)
  rcases hc : (rule (vw ![C w, X (0, 0) (1, 0), C (1, 0)] 0 0)).2 with _ | a
  · refine no_still H (fun b hb => hr3 b (hwfar b hb).1 (hwfar b hb).2.1 (hwfar b hb).2.2) ?_
      (m_still _) z2
    rintro b (rfl | rfl) <;> exact one_stay 0 rfl hc
      (by rw [hw]; clear hwfar hc ha e1 hr2 n1 e2 hr3 z2 hwF hw w; revert d; decide +kernel)
  -- `y` expands from `w` toward `t`
  have e3 : ∀ b, b ≠ w → Go rule out b {0} ![C w, X (0, 0) (1, 0), C (1, 0)]
      ![X w (w + dirVec a), X (0, 0) (1, 0), C (1, 0)] := by
    intro b hb
    refine one_out 0 rfl hc ?_
    have e : mv ![C w, X (0, 0) (1, 0), C (1, 0)] ⟨w, none⟩
        (resolve field ⟨w, none⟩ ⟨0, false⟩ (.expand a)) = ⟨w, some (w + dirVec a)⟩ := by
      rw [hw]
      clear hb hwfar hc ha e1 hr2 n1 e2 hr3 z2 hwF hw w
      revert d a; decide +kernel
    rw [push_alive rfl e (Ne.symm hb)]
    funext x; fin_cases x <;> rfl
  have hr4 : ∀ b, b ≠ (0, 0) → b ≠ (-1, 0) → b ≠ w → ∃ S, Go rule out b S row
      ![X w (w + dirVec a), X (0, 0) (1, 0), C (1, 0)] := by
    intro b h0 h1 h2
    obtain ⟨S, g⟩ := hr3 b h0 h1 h2
    exact ⟨_, g.trans (e3 b h2)⟩
  by_cases ht0 : w + dirVec a = (0, 0)
  · rw [ht0] at hr4
    refine y_not_in H w (Or.inr ?_) hr4
    rw [hw] at ht0 ⊢
    clear hwfar hc ha e1 hr2 n1 e2 hr3 z2 hwF e3 hr4 hw w
    revert d a; decide +kernel
  by_cases ht1 : w + dirVec a = (-1, 0)
  · -- `y` oscillates between `(-1,0)` and `w`
    rw [ht1] at e3
    have hb : Far (5, 0) := Or.inl rfl
    obtain ⟨b0, b1, b2⟩ := hwfar _ hb
    have e4 : Go rule out (5, 0) {0} ![X w (-1, 0), X (0, 0) (1, 0), C (1, 0)]
        ![C (-1, 0), X (0, 0) (1, 0), C (1, 0)] :=
      one_in 0 rfl (by
        rw [hw]
        clear hwfar hc ha e1 hr2 n1 e2 hr3 z2 hwF e3 hr4 ht0 ht1 b2 hw w
        revert d; decide +kernel)
    obtain ⟨S, g⟩ := hr1 _ b0
    refine H (5, 0) (by decide) (g.win ?_)
    refine win_of_trap (fun f => f = ![C (-1, 0), X (0, 0) (1, 0), C (1, 0)]) ?_ rfl
    rintro f rfl
    refine ⟨_, _, _, _, ((z1 _ hb).trans (m_still _ _ hb)).trans ((e1 _ b1).trans (e2 _ b2)),
      (e3 _ b2).trans e4, fun x hx => ?_, rfl, Or.inr fun h => ?_⟩
    · exfalso; revert hx; fin_cases x <;> simp
    · have := congrFun h 0
      exact hwF.2.1 (by simpa using this)
  · -- a second new node: the output would have to name both
    have hwt : w ≠ w + dirVec a := ne_add_dirVec _ _
    have htF : Free (w + dirVec a) := by
      rw [hw] at ht0 ht1 ⊢
      clear hwfar hc ha e1 hr2 n1 e2 hr3 z2 hwF e3 hr4 hwt hw w
      revert d a; decide +kernel
    have n2 := y_dies H w _ hwt htF (hr4 _ htF.2.2.1 htF.2.1 (Ne.symm hwt))
    exact hwt (sub_left_injective (n1.unique n2))
end OneColour
end Fresh

/-! ## Theorem 3 with fresh rotations -/

theorem field_proper : Fresh.field.Proper := by decide +kernel

/-- The start of the lower bound: three nodes in a line. -/
def rowStart : Fin 3 → Node := ![(-1, 0), (0, 0), (1, 0)]

theorem row_connected : ConnectedShape (Set.range rowStart) := by
  have h0 : rowStart 0 ∈ Set.range rowStart := ⟨0, rfl⟩
  have h1 : rowStart 1 ∈ Set.range rowStart := ⟨1, rfl⟩
  have h2 : rowStart 2 ∈ Set.range rowStart := ⟨2, rfl⟩
  have a0 : (induced (Set.range rowStart)).Adj ⟨_, h1⟩ ⟨_, h0⟩ :=
    show lattice.Adj (rowStart 1) (rowStart 0) from ⟨3, by decide⟩
  have a2 : (induced (Set.range rowStart)).Adj ⟨_, h1⟩ ⟨_, h2⟩ :=
    show lattice.Adj (rowStart 1) (rowStart 2) from ⟨0, by decide⟩
  refine SimpleGraph.connected_iff_exists_forall_reachable _ |>.2 ⟨⟨_, h1⟩, ?_⟩
  rintro ⟨_, ⟨i, rfl⟩⟩
  fin_cases i
  · exact a0.reachable
  · exact SimpleGraph.Reachable.refl _
  · exact a2.reachable

theorem row_not_delta : ¬ IsDelta rowStart := by
  intro h
  obtain ⟨d, hd⟩ := h 0 2 (by decide)
  revert d
  decide

/-- The worlds of the lower bound are admitted. -/
theorem line_admitted {b : Node} (hb : Fresh.Free b) : (Fresh.line b).Admitted := by
  obtain ⟨h0, h1, h2, h3⟩ := hb
  refine ⟨field_proper, (h0.mono (by norm_num)).has, ?_, ?_, ?_, row_connected, row_not_delta⟩
  · show ∀ i, Fresh.field.Has (rowStart i)
    decide
  · intro i
    fin_cases i
    · exact Ne.symm h1
    · exact Ne.symm h2
    · exact Ne.symm h3
  · show Function.Injective rowStart
    decide

/-- **[DiLuna2026Proximity], Theorem 3 (p. 5), when no particle keeps a compass**: for every
algorithm with one colour there is an admitted instance on which it does not identify the black hole,
although the particles share a common chirality. -/
theorem thm3_fresh (P : Algo) (hP : P.colours = 1) :
    ∃ w : World, w.Admitted ∧ ¬ SolvesFresh .exact P w := by
  obtain ⟨extra, rule, out⟩ := P
  obtain rfl : extra = 0 := by simpa [Algo.colours] using hP
  obtain ⟨b, hb, hw⟩ := Fresh.exists_win (rule := rule) (out := out)
  refine ⟨_, line_admitted hb, fun hs => ?_⟩
  obtain ⟨r, h1, h2, h3, h4⟩ := hw (initial ⟨0, rule, out⟩ (Fresh.line b)) (by
    refine ⟨fun i => ?_, fun i S hS => ?_, fun _ _ => rfl⟩
    · fin_cases i <;> rfl
    · fin_cases i <;> exact Option.some.inj hS)
  obtain ⟨t, ht⟩ := hs r ⟨h1, h2, h3⟩
  exact h4 t ht

/-- Corollary 2 (p. 6), three particles and one colour, with fresh rotations. STATED ONLY. -/
def cor2_three_one_fresh : Prop :=
  ∀ P : Algo, P.colours = 1 → ∃ w : World, w.Admitted ∧ ¬ SolvesFresh .proximity P w

/-- Theorem 4 (p. 6), three particles and two colours, with fresh rotations. STATED ONLY. -/
def thm4_fresh : Prop :=
  ∀ P : Algo, P.colours = 2 → ∃ w : World, w.Admitted ∧ ¬ SolvesFresh .exact P w

/-- The statements for fixed rotations imply those for fresh rotations. -/
theorem cor2_three_one_fresh_of (h : cor2_three_one) : cor2_three_one_fresh := fun P hP =>
  let ⟨w, hw, hn⟩ := h P hP
  ⟨w, hw, fun hs => hn hs.solves⟩

theorem thm4_fresh_of (h : thm4) : thm4_fresh := fun P hP =>
  let ⟨w, hw, hn⟩ := h P hP
  ⟨w, hw, fun hs => hn hs.solves⟩

/-! ## Two steps of the printed proof of Theorem 3 are false -/

namespace Fresh

/-- The output of `equal_views_name_hole`: the node between me and the other one. -/
def betweenOut (v : View 1) : Finset (List (ZMod 6)) :=
  match dirs.find? fun d => decide (v.far d d = .contracted 0) with
  | some d => {[d]}
  | none => ∅

/-- **Step (a) is false.** The source (p. 5) says that two contracted survivors that see each other
"continue to ignore the precise location of the BH, since they have the same view". Survivors at
`(0,0)` and `(2,0)` have the same view, and both name the black hole `(1,0)`, in every frame. -/
theorem equal_views_name_hole :
    (∀ k, vw (pr 0 1 (C (0, 0)) (C (2, 0))) 1 (k + 3) = vw (pr 0 1 (C (0, 0)) (C (2, 0))) 0 k) ∧
      Gd (fun _ => (none, .stay)) betweenOut (1, 0) (pr 0 1 (C (0, 0)) (C (2, 0))) := by
  refine ⟨vw_mirror (by decide) (by unfold Box; decide) (by unfold Box; decide) (by decide),
    ⟨0, rfl⟩, fun i hi o ho => ?_⟩
  rw [oriented ho]
  have key : ∀ i, (full (pr 0 1 (C (0, 0)) (C (2, 0)))).alive i = true → ∀ k : ZMod 6,
      candidates (alg (fun _ => (none, .stay)) betweenOut) field (full (pr 0 1 (C (0, 0)) (C (2, 0)))) i
        ⟨k, false⟩ = {(1, 0)} := by decide +kernel
  exact key i hi _

/-- The rule of `blocked_survivor`. A particle that sees a contracted neighbour at `d` and a contracted
particle at `d, d + 1` expands toward the neighbour. One that sees a contracted neighbour at `d` and an
expanded particle at `d, d - 1` expands away from the neighbour. Every other particle stays. -/
def pushRule (v : View 1) : Option (Fin 1) × Silbot.Action :=
  match dirs.find? fun d => decide (v.near d = .contracted 0 ∧ v.far d (d + 1) = .contracted 0) with
  | some d => (none, .expand d)
  | none => match dirs.find? fun d => decide (v.near d = .contracted 0 ∧
      ∃ t, v.far d (d + 5) = .expanded 0 t) with
    | some d => (none, .expand (d + 3))
    | none => (none, .stay)

/-- The output of `blocked_survivor`. -/
def pushOut (v : View 1) : Finset (List (ZMod 6)) :=
  match v.own with
  | some d => {[d, d + 1, d + 1]}
  | none => match dirs.find? fun d => decide (∃ t, v.near d = .expanded 0 t) with
    | some d => {[d + 4, d + 4]}
    | none => ∅

/-- The configurations of `blocked_survivor`, from the bent start. -/
def pushConf : Fin 4 → Conf := ![![C (0, 0), C (1, 0), C (1, 1)], ![X (0, 0) (1, 0), C (1, 0), C (1, 1)],
  ![X (0, 0) (1, 0), C (1, 0), X (1, 1) (1, 2)], ![X (0, 0) (1, 0), C (1, 0), none]]

/-- **Step (b) is false.** The source (p. 5) says that one survivor expanded toward the other "can only
happen" from a configuration "where two particles expanded toward the same one". Here `p = (0,0)`
expands toward `q = (1,0)`; then `r = (1,1)` expands to the black hole `(1,2)` and dies. The particle
`q` stays in every frame, `r` stays until `p` has expanded, and nobody but `p` expands toward `q`. At
the end the survivors stay for ever and both name the black hole. -/
theorem blocked_survivor :
    (∀ n : Fin 4, ∀ k, want pushRule (pushConf n) 1 k = .stay) ∧
      (∀ k, want pushRule (pushConf 0) 2 k = .stay) ∧
      (∀ k, want pushRule (pushConf 0) 0 k = .toward (1, 0)) ∧
      (∀ k, want pushRule (pushConf 1) 2 k = .toward (1, 2)) ∧
      Go pushRule pushOut (1, 2) {0} (pushConf 0) (pushConf 1) ∧
      Go pushRule pushOut (1, 2) {2} (pushConf 1) (pushConf 2) ∧
      Go pushRule pushOut (1, 2) {2} (pushConf 2) (pushConf 3) ∧
      (∀ i k, push (1, 2) (pushConf 3) i (want pushRule (pushConf 3) i k) = pushConf 3) ∧
      Gd pushRule pushOut (1, 2) (pushConf 3) := by
  have go : ∀ (m n : Fin 4) (i : Fin 3),
      push (1, 2) (pushConf m) i (want pushRule (pushConf m) i 0) = pushConf n →
        Go pushRule pushOut (1, 2) {i} (pushConf m) (pushConf n) :=
    fun m n i h => h ▸ go_one (1, 2) (pushConf m) i 0
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    go 0 1 0 (by decide +kernel), go 1 2 2 (by decide +kernel), go 2 3 2 (by decide +kernel),
    by decide +kernel, ⟨0, rfl⟩, fun i hi o ho => ?_⟩
  rw [oriented ho]
  have key : ∀ i, (full (pushConf 3)).alive i = true → ∀ k : ZMod 6,
      candidates (alg pushRule pushOut) field (full (pushConf 3)) i ⟨k, false⟩ = {(1, 2)} := by
    decide +kernel
  exact key i hi _

/-! ## Why the proof of Theorem 3 does not carry over -/

/-- **Proximity**: a single survivor next to the black hole can meet the goal, by naming its six
neighbours. So `win_single` is false for this goal, and Corollary 2 needs another argument. -/
theorem single_meets_proximity :
    FreshGood .proximity (alg (fun _ => (none, .stay)) fun _ => Finset.univ.image fun d => [d])
      (line (1, 0)) (full (pr 0 1 (C (0, 0)) none)) := by
  refine ⟨⟨0, rfl⟩, fun i hi o ho => ?_⟩
  obtain rfl : i = 0 := by revert i; decide
  rw [oriented ho]
  have key : ∀ k : ZMod 6, candidates
      (alg (fun _ => (none, .stay)) fun _ => Finset.univ.image fun d => [d]) field
      (full (pr 0 1 (C (0, 0)) none)) 0 ⟨k, false⟩ = Finset.univ.image dirVec := by decide +kernel
  refine ⟨?_, ?_⟩
  · show (1, 0) ∈ candidates _ field _ _ _
    rw [key]; decide
  · intro x hx
    change x ∈ candidates _ field _ _ _ at hx
    rw [key] at hx
    obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 hx
    refine ⟨?_, 0, rfl, d, ?_⟩
    · show InN2 (0, 0) (dirVec d)
      clear hx; revert d; decide
    · show dirVec d = (0, 0) + dirVec d
      exact (zero_add _).symm

/-- Two contracted neighbours with different colours. -/
def twoColours : Config 2 := ⟨![⟨(0, 0), none⟩, ⟨(1, 0), none⟩, ⟨(0, 0), none⟩], ![0, 1, 0],
  ![true, true, false]⟩

/-- The output of `adjacent_meets_exact`. -/
def colourOut (v : View 2) : Finset (List (ZMod 6)) :=
  match dirs.find? fun d => decide (v.near d = .contracted 1) with
  | some d => {[d + 1]}
  | none => match dirs.find? fun d => decide (v.near d = .contracted 0) with
    | some d => {[d + 5]}
    | none => ∅

/-- **Two colours**: two contracted neighbours of different colours can both name the black hole
exactly. So `win_adjacent` is false with two colours, and Theorem 4 needs another argument. -/
theorem adjacent_meets_exact :
    FreshGood .exact ⟨1, fun _ => (none, .stay), colourOut⟩ (line (0, 1)) twoColours := by
  refine ⟨⟨0, rfl⟩, fun i hi o ho => ?_⟩
  rw [oriented ho]
  have key : ∀ i, twoColours.alive i = true → ∀ k : ZMod 6,
      candidates ⟨1, fun _ => (none, .stay), colourOut⟩ field twoColours i ⟨k, false⟩ = {(0, 1)} := by
    decide +kernel
  exact key i hi _

end Fresh

end MobilityMatters.Survey.BlackHoleSearchAmoebots

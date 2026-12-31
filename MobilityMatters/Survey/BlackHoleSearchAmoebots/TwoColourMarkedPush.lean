module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourBothMarked

@[expose] public section

/-!
# Two-colour stayers and the exact goal: pushes after both ends have recoloured

Hub task #7444 (continues #7440). Model: `ParticleModel.lean`, unchanged, with its declared restrictions
(three particles, no Δ start, "exact" means that every survivor names the black hole), and rotations fixed
for the run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1, Theorem 4 (p. 6); the rule that an expanded
particle contracts into its target as soon as that is free is on pp. 3-4; pages are PDF pages.
`OneSearches P` (`TwoColourSearching.lean`): of two contracted survivors at most one ever moves. *`P` solves*
means: `P` solves the exact goal on every admitted world. The start is `r, (0,0), (1,0)` with `Far r`:
particle 0 is on `r`, particle 1 (the end on the origin) on `(0,0)`, the middle particle 2 on `(1,0)`.
Particle `j` *pushes* particle `i`: `j` expands toward the node of `i`, and goes there when `i` has left.

Names of hypotheses. `hm`, `hm2`: the end on the origin, then the end on `r`, takes `c`, in every rotation.
`h3`, `hx`, `h0`: on the straight start the middle takes `c` in every rotation, and then an end enters a free
node `x`. `hB` with `Many B`: the pusher decides so in at least three rotations and then has the named colour.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY |
| Theorem 4 for stayers | `twoColourExact_left_stay` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| row `obligation_lb_DiLuna2026Proximity_exact_1` | - | NOT PROVED here: it needs `thm4` |
| not in the source: the same survivors have one target, whatever happened before the death | `TwoColourMarkedPush.one_left` | PROVED (CONDITIONAL: `OneSearches P`; `P` solves; equal nodes and colours of the survivors, both contracted; three common rotations for each) |
| not in the source: pusher and third particle of equal colour, any start, any history | `TwoColourMarkedPush.push_equal` | PROVED (CONDITIONAL: `OneSearches P`; `P` solves; a history `Hist`; only the pusher is expanded; three common rotations up to a half-turn) |
| item (1): the end on the origin pushes the middle and keeps `c`: the middle enters no free node | `twoColourMarkedPush_keeps` | PROVED (CONDITIONAL: `OneSearches P`; `P` solves; `Far r`; `hm`; `hm2`; `hB`) |
| item (1), the pusher goes back to colour 0: the same | `twoColourMarkedPush_back` | PROVED (CONDITIONAL: as before, and `h3`, `hx`, `h0`) |
| item (1), two colours, any colours of the pusher | `twoColourMarkedPush_origin` | PROVED (CONDITIONAL: two colours; `OneSearches P`; `P` solves; `Far r`; `hm`, `hm2`, `h3`, `hx`, `h0` with colour 1; the push in every rotation; the conclusion is for the colours that the pusher takes in three rotations) |
| item (2): the middle pushes an end and takes `c`: that end enters no free node | `twoColourMarkedPush_middle` | PROVED (CONDITIONAL: `OneSearches P`; `P` solves; `Far r`; `hm`; `hm2`; `hB`) |
| item (2): the middle pushes an end and keeps colour 0 | - | NOT PROVED |
| items (1), (2): two colours, any changes of colour before and after one push | `twoColourMarkedPush_list` | PROVED (CONDITIONAL: two colours; `OneSearches P`; `P` solves; `Far r`; `h3`, `hx`, `h0` with colour 1; `Hist`, every step in all rotations) |
| item (1): what can happen after the push | `twoColourMarkedPush_after` | PROVED (CONDITIONAL: `OneSearches P`; `P` solves; `Far r`; `hm`; `hm2`; `h3`, `hx`, `h0`; the push in every rotation with the one colour `c` or 0) |
| item (3): the rule `detour` of #7440 does not solve every admitted world | `twoColourMarkedPush_detour_fails` | PROVED |
| item (4): `c` in one or two rotations only | - | NOT PROVED (not attempted): `one_left` needs three rotations |

Except where two colours are named, the number of colours is arbitrary. **No survey row is proved here, and
Theorem 4 is not refuted here.** If no rule solves every admitted world, the theorems with "`P` solves" are
vacuous; their content is that the rules outside their conclusions fail.

## The argument

`Hist P p R C`: the configuration `C` is reached from the start `p`, for all rotations in `R`, by changes of
colour and pushes, one particle after the other. `Leaves P i u a S y`: particle `i` can die on `y` and leave
two contracted survivors on the nodes `u` with the colours `a`. This forgets the history, so two different
histories, with or without a push, can be compared (`one_left`; the core is `pair_death` of #7429).
1. *The pushed particle enters `y`.* Then the pusher goes to its node (`Hist.leaves_push`).
2. *Equal colours.* The half-turn that exchanges the pusher's new node with the third particle's node gives
   the same survivors and the hole `u + v - y`, which is not `y` (`no_midpoint`).
3. *The pusher has colour 0, the end on `r` has `c`.* These are the survivors of the straight start, turned
   about `(1,0)`. Its target `x` is next to `(-1,0)`, so moved it is not next to `(1,0)`, but `y` is.

What is left after the push (`twoColourMarkedPush_after`): the middle recolours or pushes the end on `r`, or
the end on `r` recolours or expands. If the end on `r` enters a free node, one survivor is still expanded, and
`OneSearches` says nothing about it. If the middle pushes too, two particles follow; `leaves_push` treats one.

## Search

A Python program ran `detour` with one activation at a time and all rotations 0, for 78 holes near each of
three starts (straight, `(1,1)`, `(2,-1)`), in under one second. In every one of these 234 worlds it reached a
configuration in which nobody acts and a survivor names a wrong set, or nobody lives. The shortest such run is the one proved
here, on the straight start. So `detour` does not show which order of activation a proof must use: it fails
before the bent start matters. Whether another rule with the same first steps solves is not claimed.
No program was run for the pushes; their geometry was worked out by hand and is checked by Lean.
Import closure: 56 files (budget 64), by `scripts/check_closure.py`.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace TwoColourMarkedPush

open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourOpens TwoColourSearching
open TwoColourFixedTarget TwoColourBentOpen TwoColourSecondOpen TwoColourBothMarked

/-! ## One activation at a time -/

section Act
variable {P : Algo} {w : World} {o : Fin 3 → LocalOrientation} {C : Config (P.extra + 1)}

/-- A particle looks and moves at once. -/
theorem one_act (hr : Reached P w o ⟨C, fun _ => none⟩) {m : Fin 3} (hm : C.alive m = true) :
    Reached P w o ⟨actS C w.hole m (decision P w.area C m (o m)), fun _ => none⟩ := by
  have r1 := hr.step (a := .look m) (fun x _ => ⟨fun _ => rfl, nofun⟩)
  have e1 : stepS P w o ⟨C, fun _ => none⟩ (.look m) =
      ⟨C, Function.update (fun _ => none) m (some (decision P w.area C m (o m)))⟩ := by
    simp only [stepS]
    rw [ite_eq_left ⟨hm, trivial⟩]
  rw [e1] at r1
  have r2 := r1.step (a := .move m) (by
    intro x _
    refine ⟨nofun, fun he => ?_⟩
    obtain rfl := Silbot.Event.move.inj he
    simp)
  have e2 : stepS P w o ⟨C, Function.update (fun _ => none) m (some (decision P w.area C m (o m)))⟩ (.move m) =
      ⟨actS C w.hole m (decision P w.area C m (o m)), fun _ => none⟩ := by
    simp only [stepS, hm, ↓reduceIte, Function.update_self, Function.update_idem, State.mk.injEq, true_and]
    funext x; by_cases hx : x = m <;> simp [hx]
  rwa [e2] at r2

/-- An expanded particle is committed. -/
theorem committed {A : Area} {m : Fin 3} {v : Node} {ρ : LocalOrientation} (h : (C.shape m).tail = some v) :
    decision P A C m ρ = (none, .stay) := by
  unfold decision; rw [h]; simp

/-- If the activation of every particle changes nothing, a solver has already named the hole. -/
theorem stuck (hS : Solves .exact P w) (ho : CommonChirality o) (hr : Reached P w o ⟨C, fun _ => none⟩)
    (hal : ∀ m, C.alive m = true) (K : ∀ m, actS C w.hole m (decision P w.area C m (o m)) = C) (m : Fin 3) :
    candidates P w.area C m (o m) = {w.hole} := by
  have hpl := plays_cyc (P := P) (w := w) (o := o) (i := 0) (j := 1) (k := 2) (s := ⟨C, fun _ => none⟩)
    (by decide) (by decide) (by decide) (fun _ _ => rfl)
  obtain ⟨T, hT⟩ := (hr.good hS ho) _ hpl.1 hpl.2
  have inv : ∀ n, (go P w o (cyc 0 1 2) ⟨C, fun _ => none⟩ n).cfg = C ∧
      ∀ m z, (go P w o (cyc 0 1 2) ⟨C, fun _ => none⟩ n).pending m = some z → actS C w.hole m z = C := by
    intro n
    induction n with
    | zero => exact ⟨rfl, nofun⟩
    | succ n ih =>
      obtain ⟨i1, i2⟩ := ih
      rw [go]
      generalize go P w o (cyc 0 1 2) _ n = s at i1 i2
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
          exact K m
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
          refine ⟨by simp only; rw [i1]; exact i2 y z hp, fun m z' hz => ?_⟩
          by_cases hm : m = y
          · subst hm; simp only [Function.update_self] at hz; exact nomatch hz
          · simp only [Function.update_of_ne hm] at hz; exact i2 m z' hz
  have h1 := (hT T le_rfl).2 m
  rw [(inv T).1] at h1
  exact h1 (hal m)

/-- An activation that changes neither the shape nor the colour changes nothing. -/
theorem act_id {b : Node} {m : Fin 3} {d : Decided (P.extra + 1)} (hm : C.alive m = true)
    (hb : (C.shape m).head ≠ b) (h1 : mvS C m d.2 = C.shape m) (h2 : d.1.getD (C.colour m) = C.colour m) :
    actS C b m d = C := by
  unfold actS
  rw [h1, h2]
  simp only [Function.update_eq_self, ne_eq, hb, not_false_eq_true, decide_true]
  rw [← hm, Function.update_eq_self]

/-- **Particle `i` enters the hole.** The two others keep nodes, expansions and colours. -/
theorem enter (hr : Reached P w o ⟨C, fun _ => none⟩) (hal : ∀ m, C.alive m = true) {i : Fin 3}
    (hi : (C.shape i).tail = none) (hf : ∀ m, (C.shape m).head ≠ w.hole)
    (ht : ∀ m, (C.shape m).tail ≠ some w.hole)
    (hd : (decision P w.area C i (o i)).2 = .toward w.hole) :
    ∃ D : Config (P.extra + 1), Reached P w o ⟨D, fun _ => none⟩ ∧ D.alive i = false ∧
      ∀ m, m ≠ i → D.alive m = true ∧ D.shape m = C.shape m ∧ D.colour m = C.colour m := by
  have r1 := one_act hr (hal i)
  have hx := toward_next hd
  generalize decision P w.area C i (o i) = d at r1 hd
  have m1 : mvS C i d.2 = ⟨(C.shape i).head, some w.hole⟩ := by
    have hu : ¬ Used C (C.shape i).head w.hole := by
      rintro ⟨m, -, h | h⟩
      · exact ht m h.2
      · exact hf m h.1
    unfold mvS
    rw [hi, hd]
    simp only
    rw [ite_eq_left ⟨hx, hu⟩]
  generalize hS : actS C w.hole i d = S at r1
  have a2 : S.shape i = ⟨(C.shape i).head, some w.hole⟩ := by
    rw [← hS]; simp only [actS, m1, Function.update_self]
  have a1 : S.alive i = true := by
    rw [← hS]; simp only [actS, m1, Function.update_self]; simpa using hf i
  have a3 : ∀ m, m ≠ i → S.alive m = true ∧ S.shape m = C.shape m ∧ S.colour m = C.colour m := by
    intro m hm
    rw [← hS]; simp only [actS, Function.update_of_ne hm]; exact ⟨hal m, trivial, trivial⟩
  have r2 := one_act r1 a1
  rw [committed (by rw [a2])] at r2
  have m2 : mvS S i .stay = ⟨w.hole, none⟩ := by
    have hn : ¬ Full S w.hole := by
      rintro ⟨m, -, h⟩
      by_cases hm : m = i
      · subst hm; rw [a2] at h; exact hf m h
      · rw [(a3 m hm).2.1] at h; exact hf m h
    unfold mvS
    rw [a2]
    simp only [hn, ↓reduceIte]
  refine ⟨_, r2, by simp only [actS, m2, Function.update_self]; simp, fun m hm => ?_⟩
  simp only [actS, Function.update_of_ne hm]; exact a3 m hm

/-- **The pusher follows**: particle `j`, expanded toward the node `u` that has become free, goes there. -/
theorem follow (hr : Reached P w o ⟨C, fun _ => none⟩) {j : Fin 3} {v u : Node} (hj : C.alive j = true)
    (hs : C.shape j = ⟨v, some u⟩) (hu : u ≠ w.hole) (hn : ¬ Full C u) :
    ∃ D : Config (P.extra + 1), Reached P w o ⟨D, fun _ => none⟩ ∧ D.alive j = true ∧
      D.shape j = ⟨u, none⟩ ∧ D.colour j = C.colour j ∧
      ∀ m, m ≠ j → D.alive m = C.alive m ∧ D.shape m = C.shape m ∧ D.colour m = C.colour m := by
  have r1 := one_act hr hj
  rw [committed (by rw [hs])] at r1
  have m1 : mvS C j .stay = ⟨u, none⟩ := by
    unfold mvS; rw [hs]; simp only [hn, ↓reduceIte]
  refine ⟨_, r1, ?_, ?_, ?_, fun m hm => ?_⟩
  · simp only [actS, m1, Function.update_self]; simpa using hu
  · simp only [actS, m1, Function.update_self]
  · simp only [actS, Function.update_self]; rfl
  · simp only [actS, Function.update_of_ne hm]; exact ⟨trivial, trivial, trivial⟩

end Act

/-! ## Histories with changes of colour and pushes -/

/-- The start `p` with the hole at `b`, in the rhombus with 25 nodes on each side. -/
def spotAt (p : Fin 3 → Node) (b : Node) : World := ⟨Fresh.field, b, p⟩

/-- **Histories.** The configurations that are reached from the start `p`, for all rotations in `R`, by one
particle after the other: a contracted particle takes a colour in place, or (when all are contracted) particle
`j` expands toward its neighbour `i` and then has the colour `c`. -/
inductive Hist (P : Algo) (p : Fin 3 → Node) (R : Fin 3 → ZMod 6 → Prop) : Config (P.extra + 1) → Prop
  | start : Hist P p R ⟨fun m => ⟨p m, none⟩, fun _ => 0, fun _ => true⟩
  | mark {C : Config (P.extra + 1)} {m : Fin 3} {c : Fin (P.extra + 1)} : Hist P p R C →
      (C.shape m).tail = none → (∀ ρ, R m ρ → decision P Fresh.field C m ⟨ρ, false⟩ = (some c, .stay)) →
      Hist P p R ⟨C.shape, Function.update C.colour m c, C.alive⟩
  | push {C : Config (P.extra + 1)} {i j : Fin 3} {c : Fin (P.extra + 1)} : Hist P p R C →
      (∀ m, (C.shape m).tail = none) → i ≠ j → Nb (p j) (p i) →
      (∀ ρ, R j ρ → (decision P Fresh.field C j ⟨ρ, false⟩).2 = .toward (p i) ∧
        (decision P Fresh.field C j ⟨ρ, false⟩).1.getD (C.colour j) = c) →
      Hist P p R ⟨Function.update C.shape j ⟨p j, some (p i)⟩, Function.update C.colour j c, C.alive⟩

/-- In some allowed rotation particle `i` decides to expand toward `y`. -/
def Enters (P : Algo) (R : Fin 3 → ZMod 6 → Prop) (C : Config (P.extra + 1)) (i : Fin 3) (y : Node) : Prop :=
  ∃ f, R i f ∧ (decision P Fresh.field C i ⟨f, false⟩).2 = .toward y

/-- The moved configuration. -/
def carried {c : ℕ} (g : Motion) (C : Config c) : Config c :=
  ⟨fun m => g.sh (C.shape (g.π.symm m)), fun m => C.colour (g.π.symm m), fun m => C.alive (g.π.symm m)⟩

section Histories
variable {P : Algo} {p : Fin 3 → Node} {R : Fin 3 → ZMod 6 → Prop} {C : Config (P.extra + 1)}

/-- Everybody lives on its start node, and an expanded particle points at a neighbour that is occupied. -/
theorem Hist.inv (h : Hist P p R C) (m : Fin 3) : C.alive m = true ∧ (C.shape m).head = p m ∧
    ∀ v, (C.shape m).tail = some v → Nb (p m) v ∧ ∃ i, i ≠ m ∧ v = p i := by
  induction h with
  | start => exact ⟨rfl, rfl, nofun⟩
  | mark _ _ _ ih => exact ih
  | @push C i j c _ _ hij hn _ ih =>
    refine ⟨ih.1, ?_⟩
    by_cases hm : m = j
    · subst hm
      simp only [Function.update_self, Option.some.injEq, true_and]
      rintro v rfl
      exact ⟨hn, i, hij, rfl⟩
    · simp only [Function.update_of_ne hm]; exact ih.2

theorem Hist.sound (h : Hist P p R C) (hp : Function.Injective p) : Sound C :=
  ⟨fun i j _ _ he => hp (by rw [← (h.inv i).2.1, ← (h.inv j).2.1, he]),
    fun i v hv => by rw [(h.inv i).2.1]; exact ((h.inv i).2.2 v hv).1⟩

theorem Hist.mono (h : Hist P p R C) {R' : Fin 3 → ZMod 6 → Prop} (hR : ∀ m k, R' m k → R m k) :
    Hist P p R' C := by
  induction h with
  | start => exact .start
  | mark _ h1 h2 ih => exact ih.mark h1 fun ρ hρ => h2 ρ (hR _ _ hρ)
  | push _ h1 h2 h3 h4 ih => exact ih.push h1 h2 h3 fun ρ hρ => h4 ρ (hR _ _ hρ)

/-- Changes of colour alone (`Runs`) are histories. -/
theorem hist_runs {r q : Node} {col : Fin 3 → Fin (P.extra + 1)} (h : Runs P r q R col) :
    Hist P (trio r q) R (pose P r q col) := by
  induction h with
  | start => exact .start
  | mark _ hd ih => exact ih.mark rfl hd

theorem Hist.reached (h : Hist P p R C) {b : Node} (hb : ∀ m, p m ≠ b)
    {ρ : Fin 3 → ZMod 6} (hρ : ∀ m, R m (ρ m)) :
    Reached P (spotAt p b) (fun m => ⟨ρ m, false⟩) ⟨C, fun _ => none⟩ := by
  induction h with
  | start => exact .start
  | @mark C m c h' h1 h2 ih =>
    have r := one_act ih (h'.inv m).1
    have hs : C.shape m = ⟨p m, none⟩ := by rw [← (h'.inv m).2.1, ← h1]
    change Reached P _ _ ⟨actS C b m (decision P Fresh.field C m ⟨ρ m, false⟩), _⟩ at r
    rw [h2 _ (hρ m), TwoColourClash.act_stay (h'.inv m).1 hs (hb m)] at r
    exact r
  | @push C i j c h' h1 h2 h3 h4 ih =>
    have r := one_act ih (h'.inv j).1
    change Reached P _ _ ⟨actS C b j (decision P Fresh.field C j ⟨ρ j, false⟩), _⟩ at r
    obtain ⟨e1, e2⟩ := h4 _ (hρ j)
    have m1 : mvS C j (.toward (p i)) = ⟨p j, some (p i)⟩ := by
      have hu : ¬ Used C (p j) (p i) := by
        rintro ⟨m, -, h | h⟩ <;> rw [h1 m] at h <;> exact nomatch h.2
      unfold mvS
      rw [h1 j]
      simp only
      rw [(h'.inv j).2.1, ite_eq_left ⟨h3, hu⟩]
    have al : Function.update C.alive j (decide (p j ≠ b)) = C.alive := by
      simp only [ne_eq, hb j, not_false_eq_true, decide_true]
      rw [← (h'.inv j).1, Function.update_eq_self]
    unfold actS at r
    rw [e1, e2, m1] at r
    simp only [al] at r
    exact r

theorem carried_decision (h : Hist P p R C) (hp : Function.Injective p) (g : Motion)
    (hb : ∀ m, Fresh.Box 10 (p m)) (hb' : ∀ m, Fresh.Box 10 (g.T (p m))) (m : Fin 3) (k : ZMod 6) :
    decision P Fresh.field (carried g C) (g.π m) ⟨k + g.τ, false⟩ =
      ((decision P Fresh.field C m ⟨k, false⟩).1, g.de (decision P Fresh.field C m ⟨k, false⟩).2) := by
  have hs' : Sound (carried g C) := by
    refine ⟨fun i j _ _ he => ?_, fun i v hv => ?_⟩
    · have := g.inj (show g.T (C.shape _).head = g.T (C.shape _).head from he)
      rw [(h.inv _).2.1, (h.inv _).2.1] at this
      exact g.π.symm.injective (hp this)
    · simp only [carried, Motion.sh, Option.map_eq_some_iff] at hv ⊢
      obtain ⟨u, hu, rfl⟩ := hv
      exact (g.nbr_ex _ _).2 ((h.sound hp).next _ u hu)
  refine carry (h.sound hp) hs' (fun i => ?_) (fun i _ => ?_) (fun i _ _ => ?_) (h.inv m).1
    (by rw [(h.inv m).2.1]; exact box_clear (hb m) le_rfl)
    (by rw [(h.inv m).2.1]; exact box_clear (hb' m) le_rfl) k <;>
  simp only [carried, Equiv.symm_apply_apply]

/-- A history can be moved, with other names for the particles. -/
theorem Hist.move (h : Hist P p R C) (hp : Function.Injective p) (g : Motion)
    (hb : ∀ m, Fresh.Box 10 (p m)) (hb' : ∀ m, Fresh.Box 10 (g.T (p m))) :
    Hist P (fun m => g.T (p (g.π.symm m))) (fun m k => R (g.π.symm m) (k - g.τ)) (carried g C) := by
  have up : ∀ {α : Type} (f : Fin 3 → α) (m : Fin 3) (a : α),
      (fun x => Function.update f m a (g.π.symm x)) = Function.update (fun x => f (g.π.symm x)) (g.π m) a := by
    intro α f m a
    funext x
    by_cases hx : x = g.π m
    · subst hx; simp
    · rw [Function.update_of_ne hx, Function.update_of_ne]
      rintro rfl; exact hx (Equiv.apply_symm_apply _ _).symm
  induction h with
  | start => exact .start
  | @mark C m c h' h1 h2 ih =>
    have := ih.mark (m := g.π m) (c := c) (by simp [carried, Motion.sh, h1]) fun ρ hρ => by
      have e := carried_decision h' hp g hb hb' m (ρ - g.τ)
      rw [h2 _ (by simpa using hρ), sub_add_cancel] at e
      exact e
    unfold carried at this ⊢
    simp only [up]
    exact this
  | @push C i j c h' h1 h2 h3 h4 ih =>
    have := ih.push (i := g.π i) (j := g.π j) (c := c) (fun m => by simp [carried, Motion.sh, h1])
      (fun he => h2 (g.π.injective he)) (by simp only [Equiv.symm_apply_apply]; exact (g.nbr_ex _ _).2 h3)
      fun ρ hρ => by
        have e := carried_decision h' hp g hb hb' j (ρ - g.τ)
        obtain ⟨e1, e2⟩ := h4 (ρ - g.τ) (by simpa using hρ)
        rw [sub_add_cancel] at e
        rw [e, e1]
        exact ⟨by simp [Motion.de], by simpa [carried] using e2⟩
    have hsh : (fun m => g.sh (Function.update C.shape j ⟨p j, some (p i)⟩ (g.π.symm m))) =
        Function.update (fun m => g.sh (C.shape (g.π.symm m))) (g.π j) ⟨g.T (p j), some (g.T (p i))⟩ := by
      rw [← up (fun m => g.sh (C.shape m)) j]
      funext m
      by_cases hm : g.π.symm m = j
      · rw [hm]; simp [Motion.sh]
      · simp only [Function.update_of_ne hm]
    unfold carried at this ⊢
    simp only [Equiv.symm_apply_apply] at this
    simp only [up, hsh]
    exact this

theorem Enters.move (h : Hist P p R C) (hp : Function.Injective p) (g : Motion)
    (hb : ∀ m, Fresh.Box 10 (p m)) (hb' : ∀ m, Fresh.Box 10 (g.T (p m))) {i : Fin 3} {y : Node}
    (hy : Enters P R C i y) :
    Enters P (fun m k => R (g.π.symm m) (k - g.τ)) (carried g C) (g.π i) (g.T y) := by
  obtain ⟨f, h1, h2⟩ := hy
  refine ⟨f + g.τ, by simpa using h1, ?_⟩
  rw [carried_decision h hp g hb hb', h2]; rfl

theorem Enters.next (h : Hist P p R C) {i : Fin 3} {y : Node} (hy : Enters P R C i y) :
    ∃ d, y = p i + dirVec d := by
  obtain ⟨f, -, h2⟩ := hy
  rw [← (h.inv i).2.1]
  exact toward_next h2

end Histories

/-! ## Admitted starts in any place -/

theorem trip_all {p : Fin 3 → Node} (h : Trip (p 0) (p 1) (p 2)) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) : Trip (p i) (p j) (p k) := by
  have s1 : ∀ {u v t}, Trip u v t → Trip u t v := fun h => trip_swap h
  have s2 : ∀ {u v t}, Trip u v t → Trip v u t := by
    intro u v t h
    have s : ∀ {x y}, Nb x y ↔ Nb y x := ⟨Nb.symm, Nb.symm⟩
    obtain ⟨⟨a, b, c⟩, h⟩ := h
    refine ⟨⟨a.symm, c, b⟩, ?_⟩
    rw [s (x := v) (y := u)]
    tauto
  fin_cases i <;> fin_cases j <;> fin_cases k <;> first
    | exact absurd rfl hij
    | exact absurd rfl hik
    | exact absurd rfl hjk
    | exact h
    | exact s1 h
    | exact s2 h
    | exact s1 (s2 h)
    | exact s2 (s1 h)
    | exact s1 (s2 (s1 h))

theorem all_inj {p : Fin 3 → Node} (h : Trip (p 0) (p 1) (p 2)) : Function.Injective p := by
  intro a b hab
  by_contra hne
  obtain ⟨c, h1, h2⟩ : ∃ c, a ≠ c ∧ b ≠ c := by clear * -; revert a b; decide
  exact (trip_all h hne h1 h2).1.1 hab

theorem spot_adm {p : Fin 3 → Node} (h : Trip (p 0) (p 1) (p 2)) {b : Node} (hp : ∀ m, Fresh.Box 10 (p m))
    (hb : Fresh.Box 10 b) (hf : ∀ m, p m ≠ b) : (spotAt p b).Admitted := by
  have inA : ∀ {v}, Fresh.Box 10 v → Fresh.field.Has v := fun hv => (hv.mono (by norm_num)).has
  refine ⟨field_proper, inA hb, fun i => inA (hp i), hf, all_inj h, ?_, fun hd => ?_⟩
  · obtain ⟨-, h | h | h⟩ := h
    · exact star_any (s := p) 1 0 2 (by decide) h.1.symm h.2.1
    · exact star_any (s := p) 0 1 2 (by decide) h.1 h.2.1
    · exact star_any (s := p) 2 0 1 (by decide) h.1.symm h.2.1.symm
  · have a1 : Nb (p 0) (p 1) := hd 0 1 (by decide)
    have a2 : Nb (p 0) (p 2) := hd 0 2 (by decide)
    have a3 : Nb (p 1) (p 2) := hd 1 2 (by decide)
    obtain ⟨-, h | h | h⟩ := h
    · exact h.2.2 a2
    · exact h.2.2 a3
    · exact h.2.2 a1

/-! ## Two survivors, whatever happened before the death -/

/-- **Particle `i` can die on `y` and leave these survivors**: the two others are contracted on the nodes `u`
with the colours `a`, nothing is decided, and they may have any rotations in `S`. How they came there is not
recorded: they may have recoloured, and one may have pushed. -/
def Leaves (P : Algo) (i : Fin 3) (u : Fin 3 → Node) (a : Fin 3 → Fin (P.extra + 1))
    (S : Fin 3 → ZMod 6 → Prop) (y : Node) : Prop :=
  ∀ ρ : Fin 3 → ZMod 6, (∀ m, m ≠ i → S m (ρ m)) → ∃ (w : World) (o : Fin 3 → LocalOrientation)
    (t : State (P.extra + 1)), w.area = Fresh.field ∧ w.hole = y ∧ w.Admitted ∧ CommonChirality o ∧
      (∀ m, m ≠ i → o m = ⟨ρ m, false⟩) ∧ Reached P w o t ∧ t.cfg.alive i = false ∧
      (∀ m, m ≠ i → t.cfg.alive m = true ∧ t.cfg.shape m = ⟨u m, none⟩ ∧ t.cfg.colour m = a m) ∧
      ∀ m, t.pending m = none

section Left
variable {P : Algo}

/-- `left_names` for a state after the first death, however it was reached. -/
theorem left_lone (hP : OneSearches P) {w : World} {o : Fin 3 → LocalOrientation} {i : Fin 3}
    {e : ℕ → Silbot.Event (Fin 3)} (hS : Solves .exact P w) (hw : w.Admitted)
    (ho : CommonChirality o) {t : State (P.extra + 1)} (hr : Reached P w o t) {u : Fin 3 → Node}
    (hq : ∀ m, m ≠ i → Clear w.area (u m)) (hi : t.cfg.alive i = false)
    (hu : ∀ m, m ≠ i → t.cfg.alive m = true ∧ t.cfg.shape m = ⟨u m, none⟩) (hp : ∀ m, t.pending m = none)
    (he : Plays P w o t e) {n : ℕ} {m : Fin 3} (hm : m ≠ i) (hd : (go P w o e t n).cfg.alive m = false) :
    ∃ j, j ≠ i ∧ (P.out (seesNobody _)).Nonempty ∧
      ∀ l ∈ P.out (seesNobody _), u j + Fresh.disp (o j).rot l = w.hole  := TwoColourSearching.searching_left_lone hP hS hw ho hr hq hi hu hp he hm hd
/-- **Two holes for the same survivors: one of them is named by a lone particle.** As `one_left`, for one rotation
of each survivor instead of three. -/
theorem markedPush_one_good (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w) {i : Fin 3}
    {u u' : Fin 3 → Node} {a a' : Fin 3 → Fin (P.extra + 1)} {S S' : Fin 3 → ZMod 6 → Prop} {y y' : Node}
    (h : Leaves P i u a S y) (h' : Leaves P i u' a' S' y') (hu : ∀ m, m ≠ i → u' m = u m ∧ a' m = a m)
    (hb : ∀ m, m ≠ i → Fresh.Box 10 (u m)) (hne : y' ≠ y) {ρ : Fin 3 → ZMod 6}
    (hρ : ∀ m, m ≠ i → S m (ρ m) ∧ S' m (ρ m)) : ∃ j, j ≠ i ∧ (P.out (seesNobody _)).Nonempty ∧
      ∀ l ∈ P.out (seesNobody _), u j + Fresh.disp (ρ j) l = y ∨ u j + Fresh.disp (ρ j) l = y' := by
  obtain ⟨w, o, t, e1, rfl, hw, ho, hO, hr, hi, hs, hp⟩ := h ρ fun m hm => (hρ m hm).1
  obtain ⟨w', o', t', e1', rfl, hw', ho', hO', hr', hi', hs', hp'⟩ := h' ρ fun m hm => (hρ m hm).2
  have hs1 : ∀ m, m ≠ i → t.cfg.alive m = true ∧ t.cfg.shape m = ⟨u m, none⟩ :=
    fun m hm => ⟨(hs m hm).1, (hs m hm).2.1⟩
  have hs2 : ∀ m, m ≠ i → t'.cfg.alive m = true ∧ t'.cfg.shape m = ⟨u m, none⟩ := fun m hm => by
    rw [← (hu m hm).1]; exact ⟨(hs' m hm).1, (hs' m hm).2.1⟩
  obtain ⟨x, z, hxz, hx, hz⟩ : ∃ x z, x ≠ z ∧ x ≠ i ∧ z ≠ i := by clear * -; revert i; decide
  have he : Plays P w o t (cyc x z i) := plays_cyc hxz hx hz fun m _ => hp m
  have he' : Plays P w' o' t' (cyc x z i) := plays_cyc hxz hx hz fun m _ => hp' m
  obtain ⟨n, m, hm, hd | hd⟩ := pair_death (hS _ hw) (hS _ hw') (e1'.trans e1.symm) hne hw.distinct
    hw'.distinct ho ho' (fun m hm => (hO' m hm).trans (hO m hm).symm) hr hr' hi hi'
    (fun m hm => by
      rw [(hs1 m hm).1, (hs1 m hm).2, (hs2 m hm).1, (hs2 m hm).2, (hs m hm).2.2, (hs' m hm).2.2, (hu m hm).2]
      exact ⟨rfl, rfl, rfl⟩) hp hp' he he'
  · obtain ⟨j, hj, h1, h2⟩ := left_lone hP (hS _ hw) hw ho hr
      (fun m hm => by rw [e1]; exact box_clear (hb m hm) le_rfl) hi hs1 hp he hm hd
    rw [hO j hj] at h2
    exact ⟨j, hj, h1, fun l hl => Or.inl (h2 l hl)⟩
  · obtain ⟨j, hj, h1, h2⟩ := left_lone hP (hS _ hw') hw' ho' hr'
      (fun m hm => by rw [e1']; exact box_clear (hb m hm) le_rfl) hi' hs2 hp' he' hm hd
    rw [hO' j hj] at h2
    exact ⟨j, hj, h1, fun l hl => Or.inr (h2 l hl)⟩

/-- **The same survivors have one target, also after a push.** The nodes, the colours and three common rotations of each survivor fix the hole, whatever happened before. -/
theorem one_left (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w) {i : Fin 3}
    {u u' : Fin 3 → Node} {a a' : Fin 3 → Fin (P.extra + 1)} {S S' : Fin 3 → ZMod 6 → Prop} {y y' : Node}
    (h : Leaves P i u a S y) (h' : Leaves P i u' a' S' y') (hu : ∀ m, m ≠ i → u' m = u m ∧ a' m = a m)
    (hb : ∀ m, m ≠ i → Fresh.Box 10 (u m)) (hM : ∀ m, m ≠ i → Many fun k => S m k ∧ S' m k) : y' = y := by
  by_contra hne
  have key : ∀ ρ : Fin 3 → ZMod 6, (∀ m, m ≠ i → S m (ρ m) ∧ S' m (ρ m)) →
      (∀ m, m ≠ i → u m ≠ y ∧ u m ≠ y') ∧ ∃ j, j ≠ i ∧ (P.out (seesNobody _)).Nonempty ∧
        ∀ l ∈ P.out (seesNobody _), u j + Fresh.disp (ρ j) l = y ∨ u j + Fresh.disp (ρ j) l = y' := by
    intro ρ hρ
    obtain ⟨w, o, t, _, rfl, hw, -, -, hr, -, hs, -⟩ := h ρ fun m hm => (hρ m hm).1
    obtain ⟨w', o', t', _, rfl, hw', -, -, hr', -, hs', -⟩ := h' ρ fun m hm => (hρ m hm).2
    refine ⟨fun m hm => ⟨?_, ?_⟩, markedPush_one_good hP hS h h' hu hb hne hρ⟩
    · have := off_hole hw hr m (hs m hm).1
      rwa [(hs m hm).2.1] at this
    · have := off_hole hw' hr' m (hs' m hm).1
      rw [(hs' m hm).2.1, (hu m hm).1] at this
      exact this
  obtain ⟨x, z, hxz, hx, hz⟩ : ∃ x z, x ≠ z ∧ x ≠ i ∧ z ≠ i := by clear * -; revert i; decide
  have key2 : ∀ k κ, S x k ∧ S' x k → S z κ ∧ S' z κ →
      ((u x ≠ y ∧ u x ≠ y') ∧ u z ≠ y ∧ u z ≠ y') ∧ (P.out (seesNobody _)).Nonempty ∧
      ∀ l ∈ P.out (seesNobody _), (u x + Fresh.disp k l = y ∨ u x + Fresh.disp k l = y') ∨
        (u z + Fresh.disp κ l = y ∨ u z + Fresh.disp κ l = y') := by
    intro k κ hk hκ
    obtain ⟨n, j, hj, h1, h2⟩ := key (fun m => if m = x then k else κ) (by
      intro m hm
      rcases three hxz hx hz m with rfl | rfl | rfl
      · simpa using hk
      · simp only [hxz.symm, ↓reduceIte]; exact hκ
      · exact absurd rfl hm)
    refine ⟨⟨n x hx, n z hz⟩, h1, fun l hl => ?_⟩
    have := h2 l hl
    rcases three hxz hx hz j with rfl | rfl | rfl
    · simp only [↓reduceIte] at this; exact Or.inl this
    · simp only [hxz.symm, ↓reduceIte] at this; exact Or.inr this
    · exact absurd rfl hj
  have mx := hM x hx
  have mz := hM z hz
  obtain ⟨⟨⟨n1, n2⟩, n3, n4⟩, l, hl⟩ : ((u x ≠ y ∧ u x ≠ y') ∧ u z ≠ y ∧ u z ≠ y') ∧
      (P.out (seesNobody _)).Nonempty := by
    obtain ⟨a, -, -, -, s, -⟩ := mx
    obtain ⟨b, -, -, -, s', -⟩ := mz
    exact ⟨(key2 a b s s').1, (key2 a b s s').2.1⟩
  by_cases hA : ∀ k, S x k ∧ S' x k → u x + Fresh.disp k l = y ∨ u x + Fresh.disp k l = y'
  · exact pin3 n1 n2 mx hA
  · push Not at hA
    obtain ⟨k, hk, q1, q2⟩ := hA
    exact pin3 n3 n4 mz fun κ hκ => ((key2 k κ hk hκ).2.2 l hl).resolve_left (not_or.2 ⟨q1, q2⟩)

variable {p : Fin 3 → Node} {R : Fin 3 → ZMod 6 → Prop} {C : Config (P.extra + 1)} {i j k : Fin 3} {y : Node}

/-- **The pushed particle enters `y`, and the pusher follows**: it ends on the node of the pushed particle. -/
theorem Hist.leaves_push (h : Hist P p R C) (ht : Trip (p 0) (p 1) (p 2)) (hb : ∀ m, Fresh.Box 9 (p m))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (sj : C.shape j = ⟨p j, some (p i)⟩)
    (si : (C.shape i).tail = none) (sk : (C.shape k).tail = none) (hy : Enters P R C i y) (yj : y ≠ p j)
    (yk : y ≠ p k) : Leaves P i (Function.update p j (p i)) C.colour R y := by
  have hp := all_inj ht
  obtain ⟨d, hd⟩ := hy.next h
  have yi : y ≠ p i := fun he => Fresh.dirVec_ne d (by rw [he] at hd; simpa using hd.symm)
  have hf : ∀ m, p m ≠ y := by
    intro m
    rcases three hij hik hjk m with rfl | rfl | rfl
    exacts [yi.symm, yj.symm, yk.symm]
  obtain ⟨f, Rf, hf'⟩ := hy
  intro ρ hρ
  have hw : (spotAt p y).Admitted := spot_adm ht (fun m => (hb m).mono (by norm_num)) (hd ▸ (hb i).add d) hf
  have r0 := h.reached hf (ρ := Function.update ρ i f) (fun m => by
    by_cases hm : m = i
    · subst hm; simpa using Rf
    · rw [Function.update_of_ne hm]; exact hρ m hm)
  obtain ⟨D, r1, d1, d2⟩ := enter r0 (fun m => (h.inv m).1) si
    (fun m => by rw [(h.inv m).2.1]; exact hf m) (fun m hm => by
      obtain ⟨-, n, -, hn⟩ := (h.inv m).2.2 _ hm
      exact hf n hn.symm) (by simp only [Function.update_self]; exact hf')
  have nf : ¬ Full D (p i) := by
    rintro ⟨m, hm, he⟩
    by_cases hmi : m = i
    · subst hmi; rw [d1] at hm; exact nomatch hm
    · rw [(d2 m hmi).2.1, (h.inv m).2.1] at he; exact hmi (hp he)
  obtain ⟨E, r2, g1, g2, g3, g4⟩ := follow r1 (d2 j hij.symm).1 ((d2 j hij.symm).2.1.trans sj) (hf i) nf
  refine ⟨_, _, _, rfl, rfl, hw, fun _ => rfl, fun m hm => by rw [Function.update_of_ne hm], r2,
    (g4 i hij).1.trans d1, fun m hm => ?_, fun _ => rfl⟩
  rcases three hij hik hjk m with rfl | rfl | rfl
  · exact absurd rfl hm
  · rw [Function.update_self]; exact ⟨g1, g2, g3.trans (d2 _ hm).2.2⟩
  · rw [Function.update_of_ne hjk.symm]
    obtain ⟨q1, q2, q3⟩ := g4 m hjk.symm
    obtain ⟨q4, q5, q6⟩ := d2 m hm
    exact ⟨q1.trans q4, by rw [q2, q5, ← (h.inv m).2.1, ← sk], q3.trans q6⟩

/-- Nobody is expanded, and particle `i` enters `y`. -/
theorem Hist.leaves_flat (h : Hist P p R C) (ht : Trip (p 0) (p 1) (p 2)) (hb : ∀ m, Fresh.Box 9 (p m))
    (hs : ∀ m, (C.shape m).tail = none) (hy : Enters P R C i y) (hf : ∀ m, p m ≠ y) :
    Leaves P i p C.colour R y := by
  have hp := all_inj ht
  obtain ⟨d, hd⟩ := hy.next h
  obtain ⟨f, Rf, hf'⟩ := hy
  intro ρ hρ
  have hw : (spotAt p y).Admitted := spot_adm ht (fun m => (hb m).mono (by norm_num)) (hd ▸ (hb i).add d) hf
  have r0 := h.reached hf (ρ := Function.update ρ i f) (fun m => by
    by_cases hm : m = i
    · subst hm; simpa using Rf
    · rw [Function.update_of_ne hm]; exact hρ m hm)
  obtain ⟨D, r1, d1, d2⟩ := enter r0 (fun m => (h.inv m).1) (hs i)
    (fun m => by rw [(h.inv m).2.1]; exact hf m) (fun m hm => by rw [hs m] at hm; exact nomatch hm)
    (by simp only [Function.update_self]; exact hf')
  refine ⟨_, _, _, rfl, rfl, hw, fun _ => rfl, fun m hm => by rw [Function.update_of_ne hm], r1, d1,
    fun m hm => ?_, fun _ => rfl⟩
  obtain ⟨q4, q5, q6⟩ := d2 m hm
  exact ⟨q4, by rw [q5, ← (h.inv m).2.1, ← hs m], q6⟩

/-- **A pusher and a third particle of equal colour.** Then the pushed particle enters no free node: the
half-turn that exchanges its node with the node of the third particle exchanges the survivors. -/
theorem push_equal (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (h : Hist P p R C) (ht : Trip (p 0) (p 1) (p 2)) (hb : ∀ m, Fresh.Box 2 (p m))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (sj : C.shape j = ⟨p j, some (p i)⟩)
    (si : (C.shape i).tail = none) (sk : (C.shape k).tail = none) (hc : C.colour j = C.colour k)
    (m1 : Many fun ρ => R j ρ ∧ R k (ρ - 3)) (m2 : Many fun ρ => R k ρ ∧ R j (ρ - 3))
    (hy : Enters P R C i y) : y = p j ∨ y = p k := by
  by_contra hcon
  push Not at hcon
  obtain ⟨yj, yk⟩ := hcon
  have hp := all_inj ht
  have b10 : ∀ m, Fresh.Box 10 (p m) := fun m => (hb m).mono (by norm_num)
  let g : Motion := halfTurn (p i + p k) j k
  have b6 : ∀ m, Fresh.Box 6 (g.T (p m)) := by
    intro m
    have h1 := hb i
    have h2 := hb k
    have h3 := hb m
    change Fresh.Box 6 (p i + p k - p m)
    simp only [Fresh.Box, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at *
    omega
  have b10' : ∀ m, Fresh.Box 10 (g.T (p m)) := fun m => (b6 m).mono (by norm_num)
  have πi : g.π.symm i = i := Equiv.swap_apply_of_ne_of_ne hij hik
  have πj : g.π.symm j = k := Equiv.swap_apply_left j k
  have πk : g.π.symm k = j := Equiv.swap_apply_right j k
  have Ti : g.T (p i) = p k := by change p i + p k - p i = p k; abel
  have Tk : g.T (p k) = p i := by change p i + p k - p k = p i; abel
  have H := h.move hp g b10 b10'
  have E := hy.move h hp g b10 b10'
  rw [show g.π i = i from πi] at E
  have ht' : Trip (g.T (p (g.π.symm 0))) (g.T (p (g.π.symm 1))) (g.T (p (g.π.symm 2))) :=
    (trip_all ht (g.π.symm.injective.ne (by decide)) (g.π.symm.injective.ne (by decide))
      (g.π.symm.injective.ne (by decide))).map g
  have L1 := h.leaves_push ht (fun m => (hb m).mono (by norm_num)) hij hik hjk sj si sk hy yj yk
  have L2 := H.leaves_push ht' (fun m => (b6 _).mono (by norm_num)) hik hij hjk.symm
    (by simp only [carried, πk, πi, sj, Motion.sh, Option.map_some])
    (by simp only [carried, πi, Motion.sh, si, Option.map_none])
    (by simp only [carried, πj, Motion.sh, sk, Option.map_none]) E
    (by simp only [πk]; exact fun he => yj (g.inj he)) (by simp only [πj]; exact fun he => yk (g.inj he))
  have key : p i + p k - y = y := by
    refine one_left hP hS L1 L2 (fun m hm => ?_) (fun m hm => ?_) fun m hm => ?_
    · rcases three hij hik hjk m with rfl | rfl | rfl
      · exact absurd rfl hm
      · rw [Function.update_self, Function.update_of_ne hjk]
        simp only [carried, πj]
        exact ⟨Tk, hc.symm⟩
      · rw [Function.update_self, Function.update_of_ne hjk.symm]
        simp only [carried, πk, πi]
        exact ⟨Ti, hc⟩
    · by_cases hmj : m = j
      · subst hmj; rw [Function.update_self]; exact b10 i
      · rw [Function.update_of_ne hmj]; exact b10 m
    · rcases three hij hik hjk m with rfl | rfl | rfl
      · exact absurd rfl hm
      · simp only [πj]; exact m1
      · simp only [πk]; exact m2
  have hf : ∀ m, p m ≠ (9, 9) := by
    intro m he
    have := hb m
    rw [he] at this
    simp [Fresh.Box] at this
  have hw := spot_adm ht b10 (b := (9, 9)) (by simp [Fresh.Box]) hf
  exact no_midpoint (s := p) hp hw.connected hij.symm hjk hik yj (sub_eq_iff_eq_add.1 key).symm

end Left

/-! ## Somebody acts, also after a push -/

/-- The decision of particle `m`, carried out at once, changes its shape or its colour. -/
def Alters (P : Algo) (C : Config (P.extra + 1)) (m : Fin 3) (ρ : ZMod 6) : Prop :=
  mvS C m (decision P Fresh.field C m ⟨ρ, false⟩).2 ≠ C.shape m ∨
    (decision P Fresh.field C m ⟨ρ, false⟩).1.getD (C.colour m) ≠ C.colour m

/-- **After every history a contracted particle changes something, in all its rotations.** This is
`some_acts` with pushes. A decision that is not carried out, toward the pusher, does not count. -/
theorem some_alters {P : Algo} (hS : ∀ w : World, w.Admitted → Solves .exact P w) {p : Fin 3 → Node}
    {R : Fin 3 → ZMod 6 → Prop} {C : Config (P.extra + 1)} (h : Hist P p R C) (ht : Trip (p 0) (p 1) (p 2))
    (hb : ∀ m, Fresh.Box 2 (p m)) (hR : ∀ m, ∃ ρ, R m ρ) :
    ∃ m, (C.shape m).tail = none ∧ ∀ ρ, R m ρ → Alters P C m ρ := by
  have hp := all_inj ht
  -- an expanded particle waits
  have wait : ∀ m ρ, (C.shape m).tail ≠ none → ¬ Alters P C m ρ := by
    intro m ρ hm
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hm
    obtain ⟨-, n, -, hn⟩ := (h.inv m).2.2 v hv
    unfold Alters
    rw [committed hv, not_or, not_not, not_not]
    refine ⟨?_, rfl⟩
    have hF : Full C v := ⟨n, (h.inv n).1, by rw [(h.inv n).2.1, hn]⟩
    unfold mvS
    rw [hv]
    simp only [hF, ↓reduceIte]
  by_contra hcon
  push Not at hcon
  have ex : ∀ m, (∃ ρ, R m ρ) → ∃ ρ, R m ρ ∧ ¬ Alters P C m ρ := by
    rintro m ⟨ρ, hρ⟩
    by_cases hm : (C.shape m).tail = none
    · exact hcon m hm
    · exact ⟨ρ, hρ, wait m ρ hm⟩
  choose ρ hρ hq using fun m => ex m (hR m)
  have main : ∀ b, Fresh.Box 10 b → (∀ m, p m ≠ b) → candidates P Fresh.field C 0 ⟨ρ 0, false⟩ = {b} := by
    intro b hb' hf
    have hw := spot_adm ht (fun m => (hb m).mono (by norm_num)) hb' hf
    refine stuck (hS _ hw) (fun _ => rfl) (h.reached hf hρ) (fun m => (h.inv m).1) (fun m => ?_) 0
    have := hq m
    unfold Alters at this
    rw [not_or, not_not, not_not] at this
    exact act_id (h.inv m).1 (by rw [(h.inv m).2.1]; exact hf m) this.1 this.2
  have far : ∀ (z : ℤ), 5 ≤ z → ∀ m, p m ≠ (z, z) := by
    intro z hz m he
    have := hb m
    rw [he] at this
    simp only [Fresh.Box] at this
    omega
  have e := (main (5, 5) (by simp [Fresh.Box]) (far 5 le_rfl)).symm.trans
    (main (6, 6) (by simp [Fresh.Box]) (far 6 (by norm_num)))
  exact absurd (Finset.singleton_injective e) (by decide)

/-! ## The start `r, (0,0), (1,0)` -/

/-- The straight start is laid on the survivors of a push: its middle on `r`, its other end on `(1,0)`. Then
the first end's free targets are not next to `(1,0)`. -/
theorem lay {r : Node} (hr : Far r) : ∃ g : Motion, (g.π 0 = 2 ∧ g.π.symm 0 = 1 ∧ g.π.symm 1 = 2) ∧
    (g.T (0, 0) = r ∧ g.T (1, 0) = (1, 0)) ∧ (∀ m, Fresh.Box 9 (g.T (trio (-1, 0) (1, 0) m))) ∧
    ∀ d e, (-1, 0) + dirVec e ≠ (0, 0) → g.T ((-1, 0) + dirVec e) ≠ (1, 0) + dirVec d := by
  let π : Equiv.Perm (Fin 3) := ⟨![2, 0, 1], ![1, 2, 0], by decide, by decide⟩
  rcases hr with rfl | rfl | rfl
  · exact ⟨named (halfTurn (2, 0) 0 1) π, ⟨rfl, rfl, rfl⟩, by decide, by unfold Fresh.Box; decide, by decide⟩
  · exact ⟨spin4 (1, 1) π, ⟨rfl, rfl, rfl⟩, by decide, by unfold Fresh.Box; decide, by decide⟩
  · exact ⟨spin2 (2, -1) π, ⟨rfl, rfl, rfl⟩, by decide, by unfold Fresh.Box; decide, by decide⟩

section Named
variable {P : Algo} {r : Node} {C : Config (P.extra + 1)} {R : Fin 3 → ZMod 6 → Prop}

theorem far_box {r : Node} (hr : Far r) (m : Fin 3) : Fresh.Box 2 (trio r (1, 0) m) := trip_box (far_trip hr) m

/-- **The survivors of the straight start.** After the origin end has pushed the middle, the survivors are on
`(1,0)` and `r`. If they have the colours of the end and the middle of the straight start, the middle enters no
free node: the target of the straight start, moved, is not next to `(1,0)`. -/
theorem push_straight (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    {cs : Fin 3 → Fin (P.extra + 1)} {x y : Node} (hs : Runs P (-1, 0) (1, 0) Every cs)
    (hx : Goes P (-1, 0) (1, 0) Every cs 0 x) (x0 : x ≠ (0, 0)) (hr : Far r) (h : Hist P (trio r (1, 0)) R C)
    (s1 : C.shape 1 = ⟨(0, 0), some (1, 0)⟩) (s0 : (C.shape 0).tail = none) (s2 : (C.shape 2).tail = none)
    (e0 : C.colour 0 = cs 1) (e1 : C.colour 1 = cs 2) (m0 : Many (R 0)) (m1 : Many (R 1))
    (hy : Enters P R C 2 y) : y = (0, 0) ∨ y = r := by
  by_contra hcon
  push Not at hcon
  obtain ⟨g, ⟨p0, p1, p2⟩, ⟨g0, g1⟩, gb, gn⟩ := lay hr
  have hf := hx.free x0 (straight_ne hx)
  have ti : Function.Injective (trio (-1, 0) (1, 0)) := trip_inj (by decide)
  have b1 : ∀ m, Fresh.Box 10 (trio (-1, 0) (1, 0) m) :=
    fun m => (trip_box (by decide) m).mono (by norm_num)
  have gb' := fun m => (gb m).mono (show (9 : ℤ) ≤ 10 by norm_num)
  have h0 := hist_runs hs
  have E := Enters.move h0 ti g b1 gb' (i := 0) hx
  rw [p0] at E
  have T0 : Trip (trio (-1, 0) (1, 0) 0) (trio (-1, 0) (1, 0) 1) (trio (-1, 0) (1, 0) 2) := by decide
  have L2 := (h0.move ti g b1 gb').leaves_flat ((trip_all T0 (g.π.symm.injective.ne (by decide))
    (g.π.symm.injective.ne (by decide)) (g.π.symm.injective.ne (by decide))).map g) (fun m => gb _)
    (fun m => rfl) E (fun m he => hf _ (g.inj he))
  have L1 := h.leaves_push (far_trip hr) (fun m => (far_box hr m).mono (by norm_num)) (i := 2) (j := 1) (k := 0)
    (by decide) (by decide) (by decide) s1 s2 s0 hy hcon.1 hcon.2
  have key : g.T x = y := by
    refine one_left hP hS L1 L2 (fun m hm => ?_) (fun m hm => ?_) fun m hm => ?_
    · fin_cases m
      · refine ⟨?_, ?_⟩
        · change g.T (trio (-1, 0) (1, 0) (g.π.symm 0)) = r
          rw [p1]; exact g0
        · change cs (g.π.symm 0) = C.colour 0
          rw [p1]; exact e0.symm
      · refine ⟨?_, ?_⟩
        · change g.T (trio (-1, 0) (1, 0) (g.π.symm 1)) = (1, 0)
          rw [p2]; exact g1
        · change cs (g.π.symm 1) = C.colour 1
          rw [p2]; exact e1.symm
      · exact absurd rfl hm
    · fin_cases m
      · exact (far_box hr 0).mono (by norm_num)
      · exact (far_box hr 2).mono (by norm_num)
      · exact absurd rfl hm
    · fin_cases m
      · exact m0.mono fun _ h => ⟨h, trivial⟩
      · exact m1.mono fun _ h => ⟨h, trivial⟩
      · exact absurd rfl hm
  obtain ⟨d, hd⟩ := hy.next h
  obtain ⟨e, he⟩ := Enters.next h0 (i := 0) (R := Every) hx
  change x = (-1, 0) + dirVec e at he
  change y = (1, 0) + dirVec d at hd
  exact gn d e (he ▸ x0) (by rw [← he, ← hd]; exact key)

end Named

/-- The start `r, (0,0), (1,0)` with the colours `col`, after particle `j` has expanded toward particle `i` and
has taken the colour `a`. -/
def shoved (P : Algo) (r : Node) (col : Fin 3 → Fin (P.extra + 1)) (j i : Fin 3) (a : Fin (P.extra + 1)) :
    Config (P.extra + 1) :=
  ⟨Function.update (fun m => ⟨trio r (1, 0) m, none⟩) j ⟨trio r (1, 0) j, some (trio r (1, 0) i)⟩,
    Function.update col j a, fun _ => true⟩

/-- Particle `j` with rotation `ρ` decides to push particle `i`, and then has the colour `a`. -/
def Pushes (P : Algo) (r : Node) (col : Fin 3 → Fin (P.extra + 1)) (j i : Fin 3) (a : Fin (P.extra + 1))
    (ρ : ZMod 6) : Prop :=
  (decision P Fresh.field (pose P r (1, 0) col) j ⟨ρ, false⟩).2 = .toward (trio r (1, 0) i) ∧
    (decision P Fresh.field (pose P r (1, 0) col) j ⟨ρ, false⟩).1.getD (col j) = a

/-- All rotations, but `B` for particle `j`. -/
def But (j : Fin 3) (B : ZMod 6 → Prop) : Fin 3 → ZMod 6 → Prop := fun m ρ => m = j → B ρ

theorem but_self {j : Fin 3} {B : ZMod 6 → Prop} (h : Many B) : Many (But j B j) := h.mono fun _ h _ => h

theorem but_ne {j m : Fin 3} {B : ZMod 6 → Prop} (hm : m ≠ j) (ρ : ZMod 6) : But j B m ρ := fun h => absurd h hm

theorem Many.turn {B : ZMod 6 → Prop} (h : Many B) : Many fun ρ => B (ρ - 3) := by
  obtain ⟨a, b, d, ⟨n1, n2, n3⟩, s1, s2, s3⟩ := h
  exact ⟨a + 3, b + 3, d + 3, ⟨fun h => n1 (add_right_cancel h), fun h => n2 (add_right_cancel h),
    fun h => n3 (add_right_cancel h)⟩, by simpa using s1, by simpa using s2, by simpa using s3⟩

theorem hist_shoved {P : Algo} {r : Node} {col : Fin 3 → Fin (P.extra + 1)} {j i : Fin 3}
    {a : Fin (P.extra + 1)} {B : ZMod 6 → Prop} (h : Runs P r (1, 0) Every col) (hij : i ≠ j)
    (hn : Nb (trio r (1, 0) j) (trio r (1, 0) i)) (hB : ∀ ρ, B ρ → Pushes P r col j i a ρ) :
    Hist P (trio r (1, 0)) (But j B) (shoved P r col j i a) :=
  ((hist_runs h).mono fun _ _ _ => trivial).push (fun _ => rfl) hij hn fun ρ hρ => hB ρ (hρ rfl)

/-- Two particles of the start push and are pushed, and the third one has the pusher's colour. -/
theorem shoved_equal {P : Algo} (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    {r : Node} (hr : Far r) {col : Fin 3 → Fin (P.extra + 1)} {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) {B : ZMod 6 → Prop} (hM : Many B) (h : Runs P r (1, 0) Every col)
    (hn : Nb (trio r (1, 0) j) (trio r (1, 0) i)) (hB : ∀ ρ, B ρ → Pushes P r col j i (col k) ρ)
    {f : ZMod 6} {y : Node}
    (hy : (decision P Fresh.field (shoved P r col j i (col k)) i ⟨f, false⟩).2 = .toward y) :
    y = trio r (1, 0) j ∨ y = trio r (1, 0) k :=
  push_equal hP hS (hist_shoved h hij hn hB) (far_trip hr) (far_box hr) hij hik hjk
    (by simp [shoved]) (by simp [shoved, Function.update_of_ne hij])
    (by simp [shoved, Function.update_of_ne hjk.symm]) (by simp [shoved, Function.update_of_ne hjk.symm])
    ((but_self hM).mono fun _ h => ⟨h, but_ne hjk.symm _⟩)
    ((Many.turn (but_self hM)).mono fun _ h => ⟨but_ne hjk.symm _, h⟩) ⟨f, but_ne hij _, hy⟩

/-- Six rotations and two colours: three rotations have the same colour. -/
theorem six_colours {n : ℕ} (hn : n + 1 = 2) (F : ZMod 6 → Fin (n + 1)) : ∃ a, Many fun ρ => F ρ = a := by
  obtain rfl : n = 1 := by omega
  have key : ∀ x0 x1 x2 x3 x4 : Fin 2, (x0 = x1 ∧ x0 = x2) ∨ (x0 = x1 ∧ x0 = x3) ∨ (x0 = x1 ∧ x0 = x4) ∨
      (x0 = x2 ∧ x0 = x3) ∨ (x0 = x2 ∧ x0 = x4) ∨ (x0 = x3 ∧ x0 = x4) ∨ (x1 = x2 ∧ x1 = x3) ∨
      (x1 = x2 ∧ x1 = x4) ∨ (x1 = x3 ∧ x1 = x4) ∨ (x2 = x3 ∧ x2 = x4) := by decide
  rcases key (F 0) (F 1) (F 2) (F 3) (F 4) with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ |
    ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
  · exact ⟨F 0, 0, 1, 2, by decide, rfl, a.symm, b.symm⟩
  · exact ⟨F 0, 0, 1, 3, by decide, rfl, a.symm, b.symm⟩
  · exact ⟨F 0, 0, 1, 4, by decide, rfl, a.symm, b.symm⟩
  · exact ⟨F 0, 0, 2, 3, by decide, rfl, a.symm, b.symm⟩
  · exact ⟨F 0, 0, 2, 4, by decide, rfl, a.symm, b.symm⟩
  · exact ⟨F 0, 0, 3, 4, by decide, rfl, a.symm, b.symm⟩
  · exact ⟨F 1, 1, 2, 3, by decide, rfl, a.symm, b.symm⟩
  · exact ⟨F 1, 1, 2, 4, by decide, rfl, a.symm, b.symm⟩
  · exact ⟨F 1, 1, 3, 4, by decide, rfl, a.symm, b.symm⟩
  · exact ⟨F 2, 2, 3, 4, by decide, rfl, a.symm, b.symm⟩

/-- Both ends have the colour `c`, the middle has colour 0. -/
theorem runs_both {P : Algo} {r : Node} {c : Fin (P.extra + 1)} (hm : Marks P r (1, 0) c)
    (hm2 : ∀ ρ : ZMod 6, decision P Fresh.field (team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay)) :
    Runs P r (1, 0) Every ![c, c, 0] := by
  rw [← upd0]
  exact (runs_one Every hm).mark fun ρ _ => hm2 ρ

theorem far_nb {r : Node} (hr : Far r) : Nb (1, 0) r := by rcases hr with rfl | rfl | rfl <;> decide

end TwoColourMarkedPush

section Results
open TwoColourMarkedPush TwoColourBothMarked TwoColourBentOpen TwoColourSearching TwoColourSecondOpen
variable (P : Algo) (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
  {c : Fin (P.extra + 1)} {x r : Node} {f : ZMod 6}

include hP hS

/-- **Item (1): the end on the origin pushes the middle and keeps `c`.** Both ends have taken `c`; in at least
three rotations (`B`) the end on the origin then decides to push the middle and still has colour `c`. Then the
middle, which sees the expanded pusher, enters no free node, in any rotation. No hypothesis on the straight
start. Any number of colours. -/
theorem twoColourMarkedPush_keeps (hr : Far r) (hm : Marks P r (1, 0) c)
    (hm2 : ∀ ρ : ZMod 6, decision P Fresh.field (team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay))
    {B : ZMod 6 → Prop} (hM : Many B) (hB : ∀ ρ, B ρ → Pushes P r ![c, c, 0] 1 2 c ρ) (k : ZMod 6) (y : Node)
    (hy : (decision P Fresh.field (shoved P r ![c, c, 0] 1 2 c) 2 ⟨k, false⟩).2 = .toward y) :
    y = (0, 0) ∨ y = r :=
  shoved_equal hP hS hr (i := 2) (j := 1) (k := 0) (by decide) (by decide) (by decide) hM (runs_both hm hm2)
    (show Nb (0, 0) (1, 0) by decide) hB hy

/-- **The end on the origin pushes the middle and goes back to colour 0.** If the straight start is opened by
the middle (colour `c`) and an end that enters a free node `x`, the middle enters no free node either. Any
number of colours. -/
theorem twoColourMarkedPush_back (h3 : Marks P (-1, 0) (1, 0) c)
    (hx : (decision P Fresh.field (team P (-1, 0) (1, 0) c) 0 ⟨f, false⟩).2 = .toward x) (h0 : x ≠ (0, 0))
    (hr : Far r) (hm : Marks P r (1, 0) c)
    (hm2 : ∀ ρ : ZMod 6, decision P Fresh.field (team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay))
    {B : ZMod 6 → Prop} (hM : Many B) (hB : ∀ ρ, B ρ → Pushes P r ![c, c, 0] 1 2 0 ρ) (k : ZMod 6) (y : Node)
    (hy : (decision P Fresh.field (shoved P r ![c, c, 0] 1 2 0) 2 ⟨k, false⟩).2 = .toward y) :
    y = (0, 0) ∨ y = r :=
  push_straight hP hS (runs_one Every h3) ⟨f, trivial, hx⟩ h0 hr
    (hist_shoved (i := 2) (j := 1) (runs_both hm hm2) (by decide) (show Nb (0, 0) (1, 0) by decide) hB) rfl
    (by simp [shoved]) (by simp [shoved]) (by simp [shoved]) (by simp [shoved])
    (many_all.mono fun _ _ => but_ne (by decide) _) (but_self hM) ⟨k, but_ne (by decide) _, hy⟩

/-- **Two colours, whatever colour the pusher takes, also a different one in different rotations.** If the end
on the origin pushes the middle in every rotation, there is a colour `a` that it has afterwards in at least
three rotations; and for every such colour the middle then enters no free node. -/
theorem twoColourMarkedPush_origin (h2 : P.colours = 2) (h3 : Marks P (-1, 0) (1, 0) 1)
    (hx : (decision P Fresh.field (team P (-1, 0) (1, 0) 1) 0 ⟨f, false⟩).2 = .toward x) (h0 : x ≠ (0, 0))
    (hr : Far r) (hm : Marks P r (1, 0) 1)
    (hm2 : ∀ ρ : ZMod 6, decision P Fresh.field (team P r (1, 0) 1) 0 ⟨ρ, false⟩ = (some 1, .stay))
    (hp : ∀ ρ : ZMod 6, (decision P Fresh.field (pose P r (1, 0) ![1, 1, 0]) 1 ⟨ρ, false⟩).2 =
      .toward (1, 0)) :
    (∃ a, Many (Pushes P r ![1, 1, 0] 1 2 a)) ∧ ∀ a, Many (Pushes P r ![1, 1, 0] 1 2 a) →
      ∀ (k : ZMod 6) (y : Node),
        (decision P Fresh.field (shoved P r ![1, 1, 0] 1 2 a) 2 ⟨k, false⟩).2 = .toward y →
        y = (0, 0) ∨ y = r := by
  refine ⟨?_, fun a ha k y hy => ?_⟩
  · obtain ⟨a, ha⟩ := six_colours h2 fun ρ =>
      (decision P Fresh.field (pose P r (1, 0) ![1, 1, 0]) 1 ⟨ρ, false⟩).1.getD 1
    exact ⟨a, ha.mono fun ρ h => ⟨hp ρ, h⟩⟩
  · by_cases h : a = 0
    · subst h
      exact twoColourMarkedPush_back P hP hS h3 hx h0 hr hm hm2 ha (fun _ h => h) k y hy
    · obtain rfl := two_one h2 h
      exact twoColourMarkedPush_keeps P hP hS hr hm hm2 ha (fun _ h => h) k y hy

/-- **Item (2): the middle pushes an end and takes `c`.** Then the pushed end enters no free node: the end on
the origin (first part) or the end on `r` (second part). Any number of colours. -/
theorem twoColourMarkedPush_middle (hr : Far r) (hm : Marks P r (1, 0) c)
    (hm2 : ∀ ρ : ZMod 6, decision P Fresh.field (team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay))
    {B : ZMod 6 → Prop} (hM : Many B) (k : ZMod 6) (y : Node) :
    ((∀ ρ, B ρ → Pushes P r ![c, c, 0] 2 1 c ρ) →
      (decision P Fresh.field (shoved P r ![c, c, 0] 2 1 c) 1 ⟨k, false⟩).2 = .toward y →
      y = (1, 0) ∨ y = r) ∧
    ((∀ ρ, B ρ → Pushes P r ![c, c, 0] 2 0 c ρ) →
      (decision P Fresh.field (shoved P r ![c, c, 0] 2 0 c) 0 ⟨k, false⟩).2 = .toward y →
      y = (1, 0) ∨ y = (0, 0)) :=
  ⟨fun hB hy => shoved_equal hP hS hr (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide) hM
      (runs_both hm hm2) (show Nb (1, 0) (0, 0) by decide) hB hy,
    fun hB hy => shoved_equal hP hS hr (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide) hM
      (runs_both hm hm2) (far_nb hr) hB hy⟩

/-- **Two colours, any history with one push.** The straight start is opened by the middle (colour 1) and an
end that enters a free node. `C` is reached from the start `r, (0,0), (1,0)` by changes of colour, before and
after one push, each in every rotation (`Hist`). Then
* if the end on the origin has pushed the middle, the middle enters a free node only if the pusher has colour 1
  and the end on `r` has colour 0;
* if the middle has pushed the end on the origin, that end enters a free node only if the middle and the end on
  `r` have different colours;
* if the middle has pushed the end on `r`, that end enters a free node only if the middle and the end on the
  origin have different colours. -/
theorem twoColourMarkedPush_list (h2 : P.colours = 2) (h3 : Marks P (-1, 0) (1, 0) 1)
    (hx : (decision P Fresh.field (team P (-1, 0) (1, 0) 1) 0 ⟨f, false⟩).2 = .toward x) (h0 : x ≠ (0, 0))
    (hr : Far r) {C : Config (P.extra + 1)} (h : Hist P (trio r (1, 0)) Every C) (y : Node) :
    (C.shape 1 = ⟨(0, 0), some (1, 0)⟩ → (C.shape 0).tail = none → (C.shape 2).tail = none →
      Enters P Every C 2 y → y ≠ (0, 0) → y ≠ r → C.colour 1 = 1 ∧ C.colour 0 = 0) ∧
    (C.shape 2 = ⟨(1, 0), some (0, 0)⟩ → (C.shape 0).tail = none → (C.shape 1).tail = none →
      Enters P Every C 1 y → y ≠ (1, 0) → y ≠ r → C.colour 2 ≠ C.colour 0) ∧
    (C.shape 2 = ⟨(1, 0), some r⟩ → (C.shape 0).tail = none → (C.shape 1).tail = none →
      Enters P Every C 0 y → y ≠ (1, 0) → y ≠ (0, 0) → C.colour 2 ≠ C.colour 1) := by
  have ma : Many fun _ : ZMod 6 => True ∧ True := many_all.mono fun _ _ => ⟨trivial, trivial⟩
  refine ⟨fun s1 s0 s2 hy y0 y1 => ?_, fun s2 s0 s1 hy y0 y1 hc => ?_, fun s2 s0 s1 hy y0 y1 hc => ?_⟩
  · have n1 : C.colour 1 ≠ C.colour 0 := fun hc =>
      (push_equal hP hS h (far_trip hr) (far_box hr) (i := 2) (j := 1) (k := 0) (by decide) (by decide)
        (by decide) s1 s2 s0 hc ma ma hy).elim y0 y1
    have n2 : ¬ (C.colour 0 = 1 ∧ C.colour 1 = 0) := fun hc =>
      (push_straight hP hS (runs_one Every h3) ⟨f, trivial, hx⟩ h0 hr h s1 s0 s2 hc.1 hc.2 many_all many_all
        hy).elim y0 y1
    by_cases a0 : C.colour 0 = 0
    · exact ⟨two_one h2 fun a1 => n1 (a1.trans a0.symm), a0⟩
    · have a0' := two_one h2 a0
      by_cases a1 : C.colour 1 = 0
      · exact absurd ⟨a0', a1⟩ n2
      · exact absurd ((two_one h2 a1).trans a0'.symm) n1
  · exact (push_equal hP hS h (far_trip hr) (far_box hr) (i := 1) (j := 2) (k := 0) (by decide) (by decide)
      (by decide) s2 s1 s0 hc ma ma hy).elim y0 y1
  · exact (push_equal hP hS h (far_trip hr) (far_box hr) (i := 0) (j := 2) (k := 1) (by decide) (by decide)
      (by decide) s2 s0 s1 hc ma ma hy).elim y0 y1

/-- **What is left after the end on the origin has pushed the middle**, in every rotation, with colour `c` or 0
afterwards. Either the middle, in every rotation, takes another colour or decides to push the end on `r`; or
the end on `r`, in every rotation, takes another colour or decides to expand. Any number of colours. -/
theorem twoColourMarkedPush_after (h3 : Marks P (-1, 0) (1, 0) c)
    (hx : (decision P Fresh.field (team P (-1, 0) (1, 0) c) 0 ⟨f, false⟩).2 = .toward x) (h0 : x ≠ (0, 0))
    (hr : Far r) (hm : Marks P r (1, 0) c)
    (hm2 : ∀ ρ : ZMod 6, decision P Fresh.field (team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay))
    {a : Fin (P.extra + 1)} (ha : a = c ∨ a = 0) (hB : ∀ ρ, Pushes P r ![c, c, 0] 1 2 a ρ) :
    (∀ ρ : ZMod 6,
      (∃ b, b ≠ 0 ∧ (decision P Fresh.field (shoved P r ![c, c, 0] 1 2 a) 2 ⟨ρ, false⟩).1 = some b) ∨
      (decision P Fresh.field (shoved P r ![c, c, 0] 1 2 a) 2 ⟨ρ, false⟩).2 = .toward r) ∨
    ∀ ρ : ZMod 6,
      (∃ b, b ≠ c ∧ (decision P Fresh.field (shoved P r ![c, c, 0] 1 2 a) 0 ⟨ρ, false⟩).1 = some b) ∨
      ∃ y, (decision P Fresh.field (shoved P r ![c, c, 0] 1 2 a) 0 ⟨ρ, false⟩).2 = .toward y := by
  have H := hist_shoved (B := fun _ => True) (runs_both hm hm2) (i := 2) (j := 1) (by decide)
    (show Nb (0, 0) (1, 0) by decide) fun ρ _ => hB ρ
  have blocked : ∀ k y, (decision P Fresh.field (shoved P r ![c, c, 0] 1 2 a) 2 ⟨k, false⟩).2 = .toward y →
      y = (0, 0) ∨ y = r := by
    rcases ha with rfl | rfl
    · exact twoColourMarkedPush_keeps P hP hS hr hm hm2 many_all fun ρ _ => hB ρ
    · exact twoColourMarkedPush_back P hP hS h3 hx h0 hr hm hm2 many_all fun ρ _ => hB ρ
  have colour : ∀ {d : Option (Fin (P.extra + 1))} {e : Fin (P.extra + 1)}, d.getD e ≠ e →
      ∃ b, b ≠ e ∧ d = some b := by
    intro d e h
    cases d with
    | none => exact absurd rfl h
    | some b => exact ⟨b, h, rfl⟩
  obtain ⟨m, t, h⟩ := some_alters hS H (far_trip hr) (far_box hr) fun m => ⟨0, fun _ => trivial⟩
  fin_cases m
  · refine Or.inr fun ρ => ?_
    rcases h ρ (fun _ => trivial) with h | h
    · right
      change TwoColourExact.mvS _ 0 (decision P Fresh.field (shoved P r ![c, c, 0] 1 2 a) 0 ⟨ρ, false⟩).2 ≠ _ at h
      cases hd : (decision P Fresh.field (shoved P r ![c, c, 0] 1 2 a) 0 ⟨ρ, false⟩).2 with
      | stay => rw [hd] at h; exact absurd rfl h
      | toward y => exact ⟨y, rfl⟩
    · exact Or.inl (colour h)
  · exact absurd t (by simp [shoved])
  · refine Or.inl fun ρ => ?_
    rcases h ρ (fun _ => trivial) with h | h
    · right
      change TwoColourExact.mvS _ 2 (decision P Fresh.field (shoved P r ![c, c, 0] 1 2 a) 2 ⟨ρ, false⟩).2 ≠ _ at h
      cases hd : (decision P Fresh.field (shoved P r ![c, c, 0] 1 2 a) 2 ⟨ρ, false⟩).2 with
      | stay => rw [hd] at h; exact absurd rfl h
      | toward y =>
        rcases blocked ρ y hd with rfl | rfl
        · exfalso
          rw [hd] at h
          have hu : TwoColourExact.Used (shoved P r ![c, c, 0] 1 2 a) (1, 0) (0, 0) := ⟨1, rfl, Or.inr ⟨rfl, rfl⟩⟩
          refine h ?_
          exact ite_eq_right fun hc => hc.2 hu
        · rfl
    · exact Or.inl (colour h)

end Results

namespace TwoColourMarkedPush

open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourOpens TwoColourSearching
open TwoColourFixedTarget TwoColourBentOpen TwoColourSecondOpen TwoColourBothMarked

/-! ## The rule `detour` does not solve -/

/-- The straight start under `detour`, after the middle has taken colour 1 and particle 0 has gone one step
straight away: the nodes are `(-2,0), (0,0), (1,0)`. -/
def halted : Config 2 := ⟨fun m => ⟨![(-2, 0), (0, 0), (1, 0)] m, none⟩, ![0, 1, 0], fun _ => true⟩

theorem halted_quiet : ∀ m : Fin 3,
    (decision detour Fresh.field halted m ⟨0, false⟩).2 = .stay ∧
    (decision detour Fresh.field halted m ⟨0, false⟩).1.getD (halted.colour m) = halted.colour m ∧
    (halted.shape m).head ≠ (5, 5) := by decide +kernel

/-- `halted` is reached on the straight start with the hole at `(5,5)`. -/
theorem halted_reached :
    Reached detour (trioW (-1, 0) (1, 0) (5, 5)) (fun _ => ⟨0, false⟩) ⟨halted, fun _ => none⟩ := by
  have h1 : Runs detour (-1, 0) (1, 0) Every ![0, 1, 0] := runs_one Every fun g => (detour_marks g).1
  have r1 := h1.reached (b := (5, 5)) (by decide) (fun _ => 0) fun _ => trivial
  have r2 := one_act (m := 0) (one_act (m := 0) r1 rfl) (by decide +kernel)
  have e : actS (actS (pose detour (-1, 0) (1, 0) ![0, 1, 0]) (5, 5) 0
      (decision detour Fresh.field (pose detour (-1, 0) (1, 0) ![0, 1, 0]) 0 ⟨0, false⟩)) (5, 5) 0
      (decision detour Fresh.field (actS (pose detour (-1, 0) (1, 0) ![0, 1, 0]) (5, 5) 0
        (decision detour Fresh.field (pose detour (-1, 0) (1, 0) ![0, 1, 0]) 0 ⟨0, false⟩)) 0 ⟨0, false⟩) =
      halted := by
    have ext : ∀ C D : Config 2, (∀ m, C.shape m = D.shape m) → (∀ m, C.colour m = D.colour m) →
        (∀ m, C.alive m = D.alive m) → C = D := by
      rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h1 h2 h3
      obtain rfl : a = a' := funext h1
      obtain rfl : b = b' := funext h2
      obtain rfl : c = c' := funext h3
      rfl
    exact ext _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel)
  rw [← e]
  exact r2

end TwoColourMarkedPush

/-- **Item (3): `detour` fails, already on the straight start.** With the hole at `(5,5)` and all rotations 0,
the middle takes colour 1, an end goes one step away, and then nobody ever acts again: three particles live and
do not name the hole. So its decisions after the step of the end are wrong, whatever it does on the bent start. -/
theorem twoColourMarkedPush_detour_fails :
    ∃ w : World, w.Admitted ∧ ¬ Solves .exact TwoColourBothMarked.detour w := by
  open TwoColourMarkedPush TwoColourBothMarked TwoColourBentOpen TwoColourExact in
  refine ⟨trioW (-1, 0) (1, 0) (5, 5), trip_admitted (by decide) (by simp [Fresh.Box]) (by decide),
    fun hS => ?_⟩
  have := stuck hS (fun _ => rfl) halted_reached (fun _ => rfl) (fun m => by
    obtain ⟨q1, q2, q3⟩ := halted_quiet m
    exact act_id (P := detour) rfl q3 (by
      change mvS halted m (decision detour Fresh.field halted m ⟨0, false⟩).2 = _
      rw [q1]; rfl) q2) 0
  revert this
  change ¬ candidates detour Fresh.field halted 0 ⟨0, false⟩ = {(5, 5)}
  decide +kernel

end MobilityMatters.Survey.BlackHoleSearchAmoebots

module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourMarkedPush

@[expose] public section

/-!
# Two-colour stayers and the exact goal: two pushes in a row, and a middle that pushes with colour 0

Hub task #7451 (continues #7444). Model: `ParticleModel.lean`, unchanged, with its declared restrictions
(three particles, no Δ start, "exact" means that every survivor names the black hole), and rotations fixed
for the run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1, Theorem 4 (p. 6); the rule that an expanded
particle contracts into its target as soon as that is free is on pp. 3-4; pages are PDF pages.
`OneSearches P` (`TwoColourSearching.lean`): of two contracted survivors at most one ever moves. *`P` solves*
means: `P` solves the exact goal on every admitted world. The start is `r, (0,0), (1,0)` with `Far r`:
particle 0 is on `r`, particle 1 (the end on the origin) on `(0,0)`, the middle particle 2 on `(1,0)`.
Particle `j` *pushes* particle `i`: `j` expands toward the node of `i`, and goes there when `i` has left.

Names of hypotheses. `hm`, `hm2`: the end on the origin, then the end on `r`, takes `c`, in every rotation.
`h3`, `hx`, `h0`: on the straight start the middle takes `c` in every rotation, and then an end enters a free
node `x`. `hA`, `hB`: the first and the second pusher decide so in the rotations of `A` and `B`. `hM`: three
rotations of `B` are opposite to rotations of `A` (true if one of the sets is everything and the other has three
elements). `g`: the motion with `g (0,0) = r` and `g (1,0) = (1,0)`.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY |
| Theorem 4 for stayers | `twoColourExact_left_stay` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| row `obligation_lb_DiLuna2026Proximity_exact_1` | - | NOT PROVED here: it needs `thm4` |
| not in the source: after two pushes in a row the front particle enters a free node in every rotation; any start, any history | `TwoColourTwoPushes.Chain.must` | PROVED (CONDITIONAL: `P` solves; a history `Chain`; the three shapes) |
| not in the source: then the two pushers have different colours | `TwoColourTwoPushes.Chain.unequal` | PROVED (CONDITIONAL: as before, and `OneSearches P`; three common rotations up to a half-turn) |
| item (1): the middle pushes an end with colour 0: that end has at most one free target, and the targets of the two pushes have the sum `r` | `twoColourTwoPushes_targets` | PROVED (CONDITIONAL: `OneSearches P`; `P` solves; `Far r`; `hm`; `hm2`; `hB`, `hB'`; three rotations as stated) |
| item (1): then the other end does not push the middle | `twoColourTwoPushes_middle` | PROVED (CONDITIONAL: `OneSearches P`; `P` solves; `Far r`; `hm`, `hm2`, `h3`, `hx`, `h0`; `c ≠ 0`; `hM`; the other end has colour 0 or `c` afterwards) |
| item (1): the middle does not push with colour 0 at all | - | NOT PROVED |
| item (2): the end on the origin pushes the middle, the middle pushes the end on `r`: colours 0 and `c`, and the end on `r` enters `g x` in every rotation | `twoColourTwoPushes_origin` | PROVED (CONDITIONAL: `OneSearches P`; `P` solves; `Far r`; `hm`, `hm2`, `h3`, `hx`, `h0`; `hA`, `hB`, `hM`; colours of the pushers in `{0, c}`) |
| item (2), two colours: if the end on the origin keeps colour 1, the middle does not push on in every rotation | `twoColourTwoPushes_stops` | PROVED (CONDITIONAL: two colours; as before with colour 1; the first push in every rotation) |
| items (1), (2): two colours, any order of changes of colour and pushes, both directions | `twoColourTwoPushes_list` | PROVED (CONDITIONAL: two colours; `OneSearches P`; `P` solves; `Far r`; `h3`, `hx`, `h0` with colour 1; `Chain`, every step in all rotations) |
| item (2): the remaining case, pushers of colours 0 and `c` | - | NOT PROVED: not excluded, its target is named |
| item (3): the end on `r` enters a free node while the pusher is still expanded | - | NOT PROVED (not attempted) |
| item (4): `c` in one or two rotations only | - | NOT PROVED (not attempted): `one_left` needs three rotations |

Except where two colours are named, the number of colours is arbitrary. **No survey row is proved here, and
Theorem 4 is not refuted here.** If no rule solves every admitted world, the theorems with "`P` solves" are
vacuous; their content is that the rules outside their conclusions fail.

## The argument

`Chain P p R C` extends `Hist` (#7444): a contracted particle may act while others are expanded.
1. *The front particle must leave (`Chain.must`).* Both pushers wait. If the front particle only changes its
   colour, it sees the same as before (`Chain.own`), decides the same again, and nothing changes any more. Then
   the first particle names two different holes (`Chain.no_stop`).
2. *Two survivors on neighbouring nodes.* When it enters the hole, both pushers follow (`Chain.leaves`).
   If they have equal colours, the half-turn that exchanges their nodes `u`, `v` gives the hole `u + v - y`; by
   `one_left` it is `y`, but `u + v` is odd in one coordinate (`Chain.unequal`).
3. *Colours 0 and `c`.* These are the survivors of the straight start, whose target is `x`. If the particle of
   colour `c` is behind, the moved `x` is not next to the front particle. If it is in front, the target is the
   moved `x` (`Chain.target`, `chain_front`, `chain_back`).
4. *One push of the middle with colour 0.* The survivors are not neighbours, so the straight start says nothing.
   `one_left` compares the push with itself (`push_target`) and with the push of the other end (`push_both`).

## Search

A C++ program (about 9 CPU-minutes) looked for two-colour rules that decide alike in all rotations and let a
lone particle stay, with one activation at a time. It followed every order of activation from the straight start
and the start with `r`, with the first steps of `h3`, `hx`, `hm`, `hm2` and a push of the middle with colour 0
fixed, and rejected a rule if a pair of survivors had two targets, was out of sight of each other or lost a second
particle, or if the three could go on for ever without a new node.
* Up to the entry of a second new node, rules pass for the push of the end on `r` (all three `r`) and, with
  `r = (2,0)`, of the end on the origin, for `x = (-2,1), (-2,0), (-1,-1)`. So these tests, to this depth, do not
  exclude item (1) there. That such a rule solves is not claimed.
* The other cases, and all cases one new node further, ran into the time limit (8 s each): undecided.
Nothing in the proofs rests on the search. Import closure: 57 files (budget 64), by `scripts/check_closure.py`.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace TwoColourTwoPushes

open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourOpens TwoColourSearching
open TwoColourFixedTarget TwoColourBentOpen TwoColourSecondOpen TwoColourBothMarked TwoColourMarkedPush

/-! ## Histories with any number of pushes -/

/-- **Histories with several pushes.** After a history `Hist`, one contracted particle after the other looks and
moves at once, for all rotations in `R` with the same effect: it stays in place or expands toward another
particle (its shape is then `S`), and it has the colour `c`. Others may be expanded meanwhile. -/
inductive Chain (P : Algo) (p : Fin 3 → Node) (R : Fin 3 → ZMod 6 → Prop) : Config (P.extra + 1) → Prop
  | hist {C : Config (P.extra + 1)} : Hist P p R C → Chain P p R C
  | act {C : Config (P.extra + 1)} {m : Fin 3} {S : Silbot.Shape} {c : Fin (P.extra + 1)} : Chain P p R C →
      (C.shape m).tail = none →
      (S.head = p m ∧ ∀ v, S.tail = some v → Nb (p m) v ∧ ∃ i, i ≠ m ∧ v = p i) →
      (∀ ρ, R m ρ → mvS C m (decision P Fresh.field C m ⟨ρ, false⟩).2 = S ∧
        (decision P Fresh.field C m ⟨ρ, false⟩).1.getD (C.colour m) = c) →
      Chain P p R ⟨Function.update C.shape m S, Function.update C.colour m c, C.alive⟩

section Chains
variable {P : Algo} {p : Fin 3 → Node} {R : Fin 3 → ZMod 6 → Prop} {C : Config (P.extra + 1)}

/-- Everybody lives on its start node, and an expanded particle points at a neighbour that is occupied. -/
theorem Chain.inv (h : Chain P p R C) (m : Fin 3) : C.alive m = true ∧ (C.shape m).head = p m ∧
    ∀ v, (C.shape m).tail = some v → Nb (p m) v ∧ ∃ i, i ≠ m ∧ v = p i := by
  induction h with
  | hist h => exact h.inv m
  | @act C n S c _ _ hS _ ih =>
    refine ⟨ih.1, ?_⟩
    by_cases hm : m = n
    · subst hm; simp only [Function.update_self]; exact hS
    · simp only [Function.update_of_ne hm]; exact ih.2

theorem Chain.sound (h : Chain P p R C) (hp : Function.Injective p) : Sound C :=
  ⟨fun i j _ _ he => hp (by rw [← (h.inv i).2.1, ← (h.inv j).2.1, he]),
    fun i v hv => by rw [(h.inv i).2.1]; exact ((h.inv i).2.2 v hv).1⟩

theorem Chain.mono (h : Chain P p R C) {R' : Fin 3 → ZMod 6 → Prop} (hR : ∀ m k, R' m k → R m k) :
    Chain P p R' C := by
  induction h with
  | hist h => exact .hist (h.mono hR)
  | act _ h1 h2 h3 ih => exact ih.act h1 h2 fun ρ hρ => h3 ρ (hR _ _ hρ)

theorem Chain.reached (h : Chain P p R C) {b : Node} (hb : ∀ m, p m ≠ b)
    {ρ : Fin 3 → ZMod 6} (hρ : ∀ m, R m (ρ m)) :
    Reached P (spotAt p b) (fun m => ⟨ρ m, false⟩) ⟨C, fun _ => none⟩ := by
  induction h with
  | hist h => exact h.reached hb hρ
  | @act C m S c h' h1 h2 h3 ih =>
    have r := one_act ih (h'.inv m).1
    change Reached P _ _ ⟨actS C b m (decision P Fresh.field C m ⟨ρ m, false⟩), _⟩ at r
    obtain ⟨e1, e2⟩ := h3 _ (hρ m)
    have al : Function.update C.alive m (decide (S.head ≠ b)) = C.alive := by
      rw [h2.1]
      simp only [ne_eq, hb m, not_false_eq_true, decide_true]
      rw [← (h'.inv m).1, Function.update_eq_self]
    unfold actS at r
    rw [e1, e2, al] at r
    exact r

theorem Chain.decision_moved (h : Chain P p R C) (hp : Function.Injective p) (g : Motion)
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

/-- A history with several pushes can be moved, with other names for the particles. -/
theorem Chain.move (h : Chain P p R C) (hp : Function.Injective p) (g : Motion)
    (hb : ∀ m, Fresh.Box 10 (p m)) (hb' : ∀ m, Fresh.Box 10 (g.T (p m))) :
    Chain P (fun m => g.T (p (g.π.symm m))) (fun m k => R (g.π.symm m) (k - g.τ)) (carried g C) := by
  have up : ∀ {α : Type} (f : Fin 3 → α) (m : Fin 3) (a : α),
      (fun x => Function.update f m a (g.π.symm x)) = Function.update (fun x => f (g.π.symm x)) (g.π m) a := by
    intro α f m a
    funext x
    by_cases hx : x = g.π m
    · subst hx; simp
    · rw [Function.update_of_ne hx, Function.update_of_ne]
      rintro rfl; exact hx (Equiv.apply_symm_apply _ _).symm
  induction h with
  | hist h => exact .hist (h.move hp g hb hb')
  | @act C m S c h' h1 h2 h3 ih =>
    have tw : TwinC g C (carried g C) := fun i => by simp [carried]
    have := ih.act (m := g.π m) (S := g.sh S) (c := c) (by simp [carried, Motion.sh, h1]) (by
        simp only [Equiv.symm_apply_apply, Motion.sh, Option.map_eq_some_iff]
        refine ⟨by rw [h2.1], ?_⟩
        rintro v ⟨u, hu, rfl⟩
        obtain ⟨n1, i, hi, rfl⟩ := h2.2 u hu
        exact ⟨(g.nbr_ex _ _).2 n1, g.π i, fun he => hi (g.π.injective he), by simp⟩) fun ρ hρ => by
      have e := h'.decision_moved hp g hb hb' m (ρ - g.τ)
      obtain ⟨e1, e2⟩ := h3 (ρ - g.τ) (by simpa using hρ)
      rw [sub_add_cancel] at e
      rw [e]
      exact ⟨by rw [← e1]; exact mvS_twin tw (h'.inv m).1 _, by simpa [carried] using e2⟩
    have hsh : (fun m' => g.sh (Function.update C.shape m S (g.π.symm m'))) =
        Function.update (fun m' => g.sh (C.shape (g.π.symm m'))) (g.π m) (g.sh S) := by
      rw [← up (fun m' => g.sh (C.shape m')) m]
      funext m'
      by_cases hm : g.π.symm m' = m
      · rw [hm]; simp
      · simp only [Function.update_of_ne hm]
    unfold carried at this ⊢
    simp only [up, hsh]
    exact this

/-- A particle does not see its own colour (`TwoColourBothMarked.own`, after every history). -/
theorem Chain.own (h : Chain P p R C) (hp : Function.Injective p) (hb : ∀ m, Fresh.Box 10 (p m)) (m : Fin 3)
    (a : Fin (P.extra + 1)) (k : ZMod 6) :
    decision P Fresh.field ⟨C.shape, Function.update C.colour m a, C.alive⟩ m ⟨k, false⟩ =
      decision P Fresh.field C m ⟨k, false⟩ := by
  have sh : ∀ S : Silbot.Shape, rest.sh S = S := by rintro ⟨u, _ | v⟩ <;> rfl
  have hc : Clear Fresh.field (C.shape m).head := by rw [(h.inv m).2.1]; exact box_clear (hb m) le_rfl
  have := carry (P := P) (g := rest) (A := Fresh.field) (A' := Fresh.field) (s := C)
    (s' := ⟨C.shape, Function.update C.colour m a, C.alive⟩) (i := m) (h.sound hp)
    ⟨(h.sound hp).apart, (h.sound hp).next⟩ (fun _ => rfl) (fun i _ => (sh _).symm)
    (fun i hi _ => Function.update_of_ne hi _ _) (h.inv m).1 hc hc k
  rw [rest_de] at this
  change decision P Fresh.field _ m ⟨k + 0, false⟩ = _ at this
  rwa [add_zero] at this

/-- **After every history somebody changes something**, whatever the rotations: otherwise the first particle
names two different holes. -/
theorem Chain.no_stop (hS : ∀ w : World, w.Admitted → Solves .exact P w) (h : Chain P p R C)
    (ht : Trip (p 0) (p 1) (p 2)) (hb : ∀ m, Fresh.Box 2 (p m)) {ρ : Fin 3 → ZMod 6} (hρ : ∀ m, R m (ρ m))
    (hq : ∀ m, ¬ Alters P C m (ρ m)) : False := by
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

/-- An expanded particle waits. -/
theorem Chain.waits (h : Chain P p R C) {m n : Fin 3} (hm : C.shape m = ⟨p m, some (p n)⟩) (ρ : ZMod 6) :
    ¬ Alters P C m ρ := by
  unfold Alters
  rw [committed (v := p n) (by rw [hm]), not_or, not_not, not_not]
  refine ⟨?_, rfl⟩
  have hF : Full C (p n) := ⟨n, (h.inv n).1, (h.inv n).2.1⟩
  unfold mvS
  rw [hm]
  simp only [hF, ↓reduceIte]

variable {i j k : Fin 3} {y : Node}

/-- **After two pushes in a row the front particle leaves, in every rotation.** Particle `k` is expanded toward
`j`, and `j` toward `i`. Only `i` can act. A change of its colour changes nothing that it sees, so it decides the
same again; hence it decides to enter a free node. -/
theorem Chain.must (hS : ∀ w : World, w.Admitted → Solves .exact P w) (h : Chain P p R C)
    (ht : Trip (p 0) (p 1) (p 2)) (hb : ∀ m, Fresh.Box 2 (p m)) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (sj : C.shape j = ⟨p j, some (p i)⟩) (sk : C.shape k = ⟨p k, some (p j)⟩) (si : (C.shape i).tail = none)
    (hR : ∀ m, ∃ ρ, R m ρ) {ρ : ZMod 6} (hρ : R i ρ) :
    ∃ y, (decision P Fresh.field C i ⟨ρ, false⟩).2 = .toward y ∧ y ≠ p j ∧ y ≠ p k := by
  by_contra hcon
  push Not at hcon
  have hp := all_inj ht
  have hik' : ¬ Nb (p i) (p k) := by
    have n1 : Nb (p i) (p j) := ((h.inv j).2.2 (p i) (by rw [sj])).1.symm
    have n2 : Nb (p j) (p k) := ((h.inv k).2.2 (p j) (by rw [sk])).1.symm
    obtain ⟨-, H | H | H⟩ := trip_all ht hij hik hjk
    · exact H.2.2
    · exact absurd n2 H.2.2
    · exact absurd n1 H.2.2
  have key : mvS C i (decision P Fresh.field C i ⟨ρ, false⟩).2 = C.shape i := by
    cases hd : (decision P Fresh.field C i ⟨ρ, false⟩).2 with
    | stay => unfold mvS; rw [si]
    | toward y =>
      unfold mvS
      rw [si]
      refine ite_eq_right fun hc => ?_
      rw [(h.inv i).2.1] at hc
      by_cases hy : y = p j
      · subst hy
        exact hc.2 ⟨j, (h.inv j).1, Or.inr ⟨by rw [sj], by rw [sj]⟩⟩
      · rw [hcon y hd hy] at hc
        exact hik' hc.1
  choose σ hσ using hR
  let ρs : Fin 3 → ZMod 6 := Function.update σ i ρ
  have hρs : ∀ m, R m (ρs m) := by
    intro m
    by_cases hm : m = i
    · subst hm; simpa [ρs] using hρ
    · simpa [ρs, Function.update_of_ne hm] using hσ m
  have h1 : Chain P p (fun m κ => κ = ρs m) C := h.mono fun m κ hκ => by rw [hκ]; exact hρs m
  have h2 := h1.act (m := i) (S := C.shape i)
    (c := (decision P Fresh.field C i ⟨ρ, false⟩).1.getD (C.colour i)) si (h.inv i).2 fun κ hκ => by
      have : κ = ρ := by simpa [ρs] using hκ
      subst this; exact ⟨key, rfl⟩
  rw [Function.update_eq_self] at h2
  refine h2.no_stop hS ht hb (ρ := ρs) (fun _ => rfl) fun m => ?_
  rcases three hij hik hjk m with rfl | rfl | rfl
  · unfold Alters
    rw [show ρs m = ρ by simp [ρs], h.own hp (fun m => (hb m).mono (by norm_num)), not_or, not_not, not_not]
    refine ⟨key, ?_⟩
    simp only [Function.update_self]
    cases (decision P Fresh.field C m ⟨ρ, false⟩).1 <;> rfl
  · exact h2.waits (n := i) sj _
  · exact h2.waits (n := j) sk _

/-- The nodes of the survivors after two particles have followed: `j` on the node of `i`, `k` on that of `j`. -/
def shifted (p : Fin 3 → Node) (i j k : Fin 3) : Fin 3 → Node :=
  Function.update (Function.update p j (p i)) k (p j)

/-- **The front particle enters `y`, and both pushers follow.** -/
theorem Chain.leaves (h : Chain P p R C) (ht : Trip (p 0) (p 1) (p 2)) (hb : ∀ m, Fresh.Box 9 (p m))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (sj : C.shape j = ⟨p j, some (p i)⟩)
    (sk : C.shape k = ⟨p k, some (p j)⟩) (si : (C.shape i).tail = none) (hy : Enters P R C i y) (yj : y ≠ p j)
    (yk : y ≠ p k) : Leaves P i (shifted p i j k) C.colour R y := by
  have hp := all_inj ht
  obtain ⟨f, Rf, hf'⟩ := hy
  obtain ⟨d, hd⟩ := toward_next hf'
  rw [(h.inv i).2.1] at hd
  have yi : y ≠ p i := fun he => Fresh.dirVec_ne d (by rw [he] at hd; simpa using hd.symm)
  have hf : ∀ m, p m ≠ y := by
    intro m
    rcases three hij hik hjk m with rfl | rfl | rfl
    exacts [yi.symm, yj.symm, yk.symm]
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
  have ke : E.shape k = ⟨p k, some (p j)⟩ := by rw [(g4 k hjk.symm).2.1, (d2 k hik.symm).2.1, sk]
  have nf' : ¬ Full E (p j) := by
    rintro ⟨m, hm, he⟩
    rcases three hij hik hjk m with rfl | rfl | rfl
    · rw [(g4 m hij).1, d1] at hm; exact nomatch hm
    · rw [g2] at he; exact hij (hp he)
    · rw [ke] at he; exact hjk (hp he).symm
  obtain ⟨F, r3, q1, q2, q3, q4⟩ := follow r2 ((g4 k hjk.symm).1.trans (d2 k hik.symm).1) ke (hf j) nf'
  refine ⟨_, _, _, rfl, rfl, hw, fun _ => rfl, fun m hm => by rw [Function.update_of_ne hm], r3,
    ((q4 i hik).1.trans (g4 i hij).1).trans d1, fun m hm => ?_, fun _ => rfl⟩
  unfold shifted
  rcases three hij hik hjk m with rfl | rfl | rfl
  · exact absurd rfl hm
  · rw [Function.update_of_ne hjk, Function.update_self]
    obtain ⟨t1, t2, t3⟩ := q4 m hjk
    exact ⟨t1.trans g1, t2.trans g2, t3.trans (g3.trans (d2 m hm).2.2)⟩
  · rw [Function.update_self]
    exact ⟨q1, q2, q3.trans ((g4 m hjk.symm).2.2.trans (d2 m hm).2.2)⟩

theorem shifted_box {n : ℤ} (hb : ∀ m, Fresh.Box n (p m)) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (m : Fin 3) (hm : m ≠ i) : Fresh.Box n (shifted p i j k m) := by
  unfold shifted
  rcases three hij hik hjk m with rfl | rfl | rfl
  · exact absurd rfl hm
  · rw [Function.update_of_ne hjk, Function.update_self]; exact hb i
  · rw [Function.update_self]; exact hb j

/-- Three common rotations up to a half-turn, seen from the other particle. -/
theorem many_swap {A B : ZMod 6 → Prop} (h : Many fun ρ => A ρ ∧ B (ρ - 3)) : Many fun ρ => B ρ ∧ A (ρ - 3) :=
  (Many.turn h).mono fun ρ hρ => ⟨by
    have : ρ - 3 - 3 = ρ := (by decide : ∀ ρ : ZMod 6, ρ - 3 - 3 = ρ) ρ
    rw [← this]; exact hρ.2, hρ.1⟩

/-- **Two pushers of equal colour: impossible.** The half-turn that exchanges the nodes of the two survivors
exchanges the survivors, and their target would be the midpoint of two neighbours. -/
theorem Chain.unequal (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (h : Chain P p R C) (ht : Trip (p 0) (p 1) (p 2)) (hb : ∀ m, Fresh.Box 2 (p m))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (sj : C.shape j = ⟨p j, some (p i)⟩)
    (sk : C.shape k = ⟨p k, some (p j)⟩) (si : (C.shape i).tail = none)
    (hM : Many fun ρ => R j ρ ∧ R k (ρ - 3)) (hR : ∃ ρ, R i ρ) : C.colour j ≠ C.colour k := by
  intro hc
  have hM' := many_swap hM
  have hR' : ∀ m, ∃ ρ, R m ρ := by
    intro m
    rcases three hij hik hjk m with rfl | rfl | rfl
    · exact hR
    · obtain ⟨a, -, -, -, s, -⟩ := hM; exact ⟨a, s.1⟩
    · obtain ⟨a, -, -, -, s, -⟩ := hM'; exact ⟨a, s.1⟩
  obtain ⟨f, Rf⟩ := hR
  obtain ⟨y, hy, yj, yk⟩ := h.must hS ht hb hij hik hjk sj sk si hR' Rf
  have E0 : Enters P R C i y := ⟨f, Rf, hy⟩
  have hp := all_inj ht
  have b10 : ∀ m, Fresh.Box 10 (p m) := fun m => (hb m).mono (by norm_num)
  let g : Motion := halfTurn (p i + p j) j k
  have b6 : ∀ m, Fresh.Box 6 (g.T (p m)) := by
    intro m
    have h1 := hb i
    have h2 := hb j
    have h3 := hb m
    change Fresh.Box 6 (p i + p j - p m)
    simp only [Fresh.Box, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at *
    omega
  have b10' : ∀ m, Fresh.Box 10 (g.T (p m)) := fun m => (b6 m).mono (by norm_num)
  have πi : g.π.symm i = i := Equiv.swap_apply_of_ne_of_ne hij hik
  have πj : g.π.symm j = k := Equiv.swap_apply_left j k
  have πk : g.π.symm k = j := Equiv.swap_apply_right j k
  have Ti : g.T (p i) = p j := by change p i + p j - p i = p j; abel
  have Tj : g.T (p j) = p i := by change p i + p j - p j = p i; abel
  have H := h.move hp g b10 b10'
  have E : Enters P (fun m κ => R (g.π.symm m) (κ - g.τ)) (carried g C) i (g.T y) := by
    refine ⟨f + g.τ, by simpa [πi] using Rf, ?_⟩
    have e := h.decision_moved hp g b10 b10' i f
    rw [show g.π i = i from πi] at e
    rw [e, hy]; rfl
  have ht' : Trip (g.T (p (g.π.symm 0))) (g.T (p (g.π.symm 1))) (g.T (p (g.π.symm 2))) :=
    (trip_all ht (g.π.symm.injective.ne (by decide)) (g.π.symm.injective.ne (by decide))
      (g.π.symm.injective.ne (by decide))).map g
  have L1 := h.leaves ht (fun m => (hb m).mono (by norm_num)) hij hik hjk sj sk si E0 yj yk
  have L2 := H.leaves ht' (fun m => (b6 _).mono (by norm_num)) hik hij hjk.symm
    (by simp only [carried, πk, πi, sj, Motion.sh, Option.map_some])
    (by simp only [carried, πj, πk, sk, Motion.sh, Option.map_some])
    (by simp only [carried, πi, Motion.sh, si, Option.map_none]) E
    (by simp only [πk]; exact fun he => yj (g.inj he)) (by simp only [πj]; exact fun he => yk (g.inj he))
  have key : p i + p j - y = y := by
    refine one_left hP hS L1 L2 (fun m hm => ?_) (shifted_box b10 hij hik hjk) fun m hm => ?_
    · unfold shifted
      rcases three hij hik hjk m with rfl | rfl | rfl
      · exact absurd rfl hm
      · rw [Function.update_self, Function.update_of_ne hjk, Function.update_self]
        simp only [carried, πj, πk]
        exact ⟨Tj, hc.symm⟩
      · rw [Function.update_self, Function.update_of_ne hjk.symm, Function.update_self]
        simp only [carried, πk, πi]
        exact ⟨Ti, hc⟩
    · rcases three hij hik hjk m with rfl | rfl | rfl
      · exact absurd rfl hm
      · simp only [πj]; exact hM
      · simp only [πk]; exact hM'
  obtain ⟨d, hd⟩ := ((h.inv j).2.2 (p i) (by rw [sj])).1
  have e1 := congrArg Prod.fst key
  have e2 := congrArg Prod.snd key
  rw [hd] at e1 e2
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at e1 e2
  have odd : ∀ d : ZMod 6, (dirVec d).1 % 2 = 1 ∨ (dirVec d).2 % 2 = 1 := by decide
  rcases odd d with o | o <;> omega

/-! ## The survivors of the straight start -/

variable {cs : Fin 3 → Fin (P.extra + 1)} {x : Node}

/-- The survivors of the straight start, moved, when its first end enters the free node `x`. -/
theorem straight_leaves (hs : Runs P (-1, 0) (1, 0) Every cs) (hx : Goes P (-1, 0) (1, 0) Every cs 0 x)
    (x0 : x ≠ (0, 0)) (g : Motion) (gb : ∀ m, Fresh.Box 9 (g.T (trio (-1, 0) (1, 0) m))) :
    Leaves P (g.π 0) (fun m => g.T (trio (-1, 0) (1, 0) (g.π.symm m))) (fun m => cs (g.π.symm m))
      (fun _ _ => True) (g.T x) := by
  have hf := hx.free x0 (straight_ne hx)
  have ti : Function.Injective (trio (-1, 0) (1, 0)) := trip_inj (by decide)
  have b1 : ∀ m, Fresh.Box 10 (trio (-1, 0) (1, 0) m) := fun m => (trip_box (by decide) m).mono (by norm_num)
  have gb' := fun m => (gb m).mono (show (9 : ℤ) ≤ 10 by norm_num)
  have h0 := hist_runs hs
  have T0 : Trip (trio (-1, 0) (1, 0) 0) (trio (-1, 0) (1, 0) 1) (trio (-1, 0) (1, 0) 2) := by decide
  exact (h0.move ti g b1 gb').leaves_flat ((trip_all T0 (g.π.symm.injective.ne (by decide))
    (g.π.symm.injective.ne (by decide)) (g.π.symm.injective.ne (by decide))).map g) (fun m => gb _)
    (fun m => rfl) (Enters.move h0 ti g b1 gb' (i := 0) hx) (fun m he => hf _ (g.inj he))

/-- **The front particle's only free target.** If a motion lays the survivors of the straight start on those of
the two pushes, colours included, it lays the target of the straight start on that of the front particle. -/
theorem Chain.target (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (hs : Runs P (-1, 0) (1, 0) Every cs) (hx : Goes P (-1, 0) (1, 0) Every cs 0 x) (x0 : x ≠ (0, 0))
    (h : Chain P p R C) (ht : Trip (p 0) (p 1) (p 2)) (hb : ∀ m, Fresh.Box 2 (p m))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (sj : C.shape j = ⟨p j, some (p i)⟩)
    (sk : C.shape k = ⟨p k, some (p j)⟩) (si : (C.shape i).tail = none) (mj : Many (R j)) (mk : Many (R k))
    (g : Motion) (g0 : g.π 0 = i) (gb : ∀ m, Fresh.Box 9 (g.T (trio (-1, 0) (1, 0) m)))
    (gj : g.T (trio (-1, 0) (1, 0) (g.π.symm j)) = p i ∧ cs (g.π.symm j) = C.colour j)
    (gk : g.T (trio (-1, 0) (1, 0) (g.π.symm k)) = p j ∧ cs (g.π.symm k) = C.colour k)
    {ρ : ZMod 6} (hρ : R i ρ) : (decision P Fresh.field C i ⟨ρ, false⟩).2 = .toward (g.T x) := by
  obtain ⟨y, hy, yj, yk⟩ := h.must hS ht hb hij hik hjk sj sk si (fun m => by
    rcases three hij hik hjk m with rfl | rfl | rfl
    · exact ⟨ρ, hρ⟩
    · obtain ⟨a, -, -, -, s, -⟩ := mj; exact ⟨a, s⟩
    · obtain ⟨a, -, -, -, s, -⟩ := mk; exact ⟨a, s⟩) hρ
  have L1 := h.leaves ht (fun m => (hb m).mono (by norm_num)) hij hik hjk sj sk si ⟨ρ, hρ, hy⟩ yj yk
  have L2 := straight_leaves hs hx x0 g gb
  rw [g0] at L2
  rw [hy, one_left hP hS L1 L2 (fun m hm => ?_)
    (shifted_box (fun m => (hb m).mono (by norm_num)) hij hik hjk) fun m hm => ?_]
  · unfold shifted
    rcases three hij hik hjk m with rfl | rfl | rfl
    · exact absurd rfl hm
    · rw [Function.update_of_ne hjk, Function.update_self]; exact gj
    · rw [Function.update_self]; exact gk
  · rcases three hij hik hjk m with rfl | rfl | rfl
    · exact absurd rfl hm
    · exact mj.mono fun _ h => ⟨h, trivial⟩
    · exact mk.mono fun _ h => ⟨h, trivial⟩

end Chains

/-- A motion followed by the half-turn `v ↦ s - v`, with new names for the particles. -/
def flip (s : Node) (g : Motion) (π : Equiv.Perm (Fin 3)) : Motion where
  T x := s - g.T x
  τ := g.τ + 3
  π := π
  add x d := by rw [g.add, ← add_assoc, dirVec_add_three]; abel
  inj := fun _ _ h => g.inj (sub_right_injective h)

theorem many_left {A B : ZMod 6 → Prop} (h : Many fun ρ => A ρ ∧ B (ρ - 3)) : Many A := h.mono fun _ h => h.1

section Named
variable {P : Algo} {r x : Node} {C : Config (P.extra + 1)} {R : Fin 3 → ZMod 6 → Prop} {c : Fin (P.extra + 1)}

/-- **The end on the origin pushes the middle, and the middle pushes the end on `r`**, in any order and with any
changes of colour. If the pushers have colours in `{0, c}`, then the end on the origin has colour 0, the middle
has colour `c`, and the end on `r` decides in every rotation to enter the one node `g x`, where `g` lays the
straight start with its middle on `r` and its far end on `(1,0)`. -/
theorem chain_front (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (hs : Runs P (-1, 0) (1, 0) Every ![0, c, 0]) (hx : Goes P (-1, 0) (1, 0) Every ![0, c, 0] 0 x)
    (x0 : x ≠ (0, 0)) (hr : Far r) (h : Chain P (trio r (1, 0)) R C)
    (s1 : C.shape 1 = ⟨(0, 0), some (1, 0)⟩) (s2 : C.shape 2 = ⟨(1, 0), some r⟩) (s0 : (C.shape 0).tail = none)
    (hM : Many fun ρ => R 2 ρ ∧ R 1 (ρ - 3)) (hR : ∃ ρ, R 0 ρ) (c1 : C.colour 1 = 0 ∨ C.colour 1 = c)
    (c2 : C.colour 2 = 0 ∨ C.colour 2 = c) :
    C.colour 1 = 0 ∧ C.colour 2 = c ∧ ∃ g : Motion, (g.T (0, 0) = r ∧ g.T (1, 0) = (1, 0)) ∧
      ∀ ρ, R 0 ρ → (decision P Fresh.field C 0 ⟨ρ, false⟩).2 = .toward (g.T x) := by
  have ne := h.unequal hP hS (far_trip hr) (far_box hr) (i := 0) (j := 2) (k := 1) (by decide) (by decide)
    (by decide) s2 s1 s0 hM hR
  have m2 := many_left hM
  have m1 := many_left (many_swap hM)
  obtain ⟨g, -, ⟨g0, g1⟩, gb, gn⟩ := lay hr
  have T := h.target hP hS hs hx x0 (far_trip hr) (far_box hr) (i := 0) (j := 2) (k := 1) (by decide) (by decide)
    (by decide) s2 s1 s0 m2 m1
  have hback : ¬ (C.colour 1 = c ∧ C.colour 2 = 0) := by
    rintro ⟨e1, e2⟩
    obtain ⟨ρ, hρ⟩ := hR
    have t := T (flip (r + (1, 0)) g (Equiv.refl _)) rfl (fun m => by
        have h1 := far_box hr 0
        have h2 : Fresh.Box 9 (r + (1, 0) - g.T (trio (-1, 0) (1, 0) m)) := by
          clear * - hr g0 g1
          have e : g.T (-1, 0) = r + r - (1, 0) := by
            have a1 := g.add (0, 0) 0
            have a2 := g.add (0, 0) 3
            rw [show (3 : ZMod 6) + g.τ = (0 + g.τ) + 3 by ring, dirVec_add_three] at a2
            rw [show ((0, 0) : Node) + dirVec 0 = (1, 0) by decide, g0, g1] at a1
            rw [show ((0, 0) : Node) + dirVec 3 = (-1, 0) by decide, g0] at a2
            rw [a2, show dirVec (0 + g.τ) = (1, 0) - r from (sub_eq_iff_eq_add'.2 a1).symm]
            abel
          fin_cases m
          · change Fresh.Box 9 (r + (1, 0) - g.T (-1, 0))
            rw [e]; rcases hr with rfl | rfl | rfl <;> simp [Fresh.Box]
          · change Fresh.Box 9 (r + (1, 0) - g.T (0, 0))
            rw [g0]; rcases hr with rfl | rfl | rfl <;> simp [Fresh.Box]
          · change Fresh.Box 9 (r + (1, 0) - g.T (1, 0))
            rw [g1]; rcases hr with rfl | rfl | rfl <;> simp [Fresh.Box]
        exact h2)
      ⟨by change r + (1, 0) - g.T (1, 0) = r; rw [g1]; abel, by rw [e2]; rfl⟩
      ⟨by change r + (1, 0) - g.T (0, 0) = (1, 0); rw [g0]; abel, by rw [e1]; rfl⟩ hρ
    obtain ⟨d, hd⟩ := toward_next t
    rw [(h.inv 0).2.1] at hd
    change r + (1, 0) - g.T x = r + dirVec d at hd
    obtain ⟨e, he⟩ := Enters.next (hist_runs hs) (i := 0) (R := Every) hx
    change x = (-1, 0) + dirVec e at he
    refine gn (d + 3) e (he ▸ x0) ?_
    rw [← he, dirVec_add_three, ← sub_eq_add_neg]
    have : g.T x = r + (1, 0) - (r + dirVec d) := by rw [← hd]; abel
    rw [this]; abel
  have h1 : C.colour 1 = 0 := by
    rcases c1 with e | e
    · exact e
    · rcases c2 with e' | e'
      · exact absurd ⟨e, e'⟩ hback
      · exact absurd (e'.trans e.symm) ne
  have h2 : C.colour 2 = c := c2.resolve_left fun e => ne (e.trans h1.symm)
  refine ⟨h1, h2, g, ⟨g0, g1⟩, fun ρ hρ => ?_⟩
  exact T (named g (Equiv.swap 1 2)) (show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide) gb ⟨g0, h2.symm⟩ ⟨g1, h1.symm⟩ hρ

/-- **The end on `r` pushes the middle, and the middle pushes the end on the origin.** Then the end on `r` has
colour 0, the middle has colour `c`, and the end on the origin decides in every rotation to enter `x`, the free
target of the straight start. -/
theorem chain_back (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (hs : Runs P (-1, 0) (1, 0) Every ![0, c, 0]) (hx : Goes P (-1, 0) (1, 0) Every ![0, c, 0] 0 x)
    (x0 : x ≠ (0, 0)) (hr : Far r) (h : Chain P (trio r (1, 0)) R C)
    (s0 : C.shape 0 = ⟨r, some (1, 0)⟩) (s2 : C.shape 2 = ⟨(1, 0), some (0, 0)⟩) (s1 : (C.shape 1).tail = none)
    (hM : Many fun ρ => R 2 ρ ∧ R 0 (ρ - 3)) (hR : ∃ ρ, R 1 ρ) (c0 : C.colour 0 = 0 ∨ C.colour 0 = c)
    (c2 : C.colour 2 = 0 ∨ C.colour 2 = c) :
    C.colour 0 = 0 ∧ C.colour 2 = c ∧
      ∀ ρ, R 1 ρ → (decision P Fresh.field C 1 ⟨ρ, false⟩).2 = .toward x := by
  have ne := h.unequal hP hS (far_trip hr) (far_box hr) (i := 1) (j := 2) (k := 0) (by decide) (by decide)
    (by decide) s2 s0 s1 hM hR
  have m2 := many_left hM
  have m0 := many_left (many_swap hM)
  have T := h.target hP hS hs hx x0 (far_trip hr) (far_box hr) (i := 1) (j := 2) (k := 0) (by decide) (by decide)
    (by decide) s2 s0 s1 m2 m0
  let π : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩
  have hback : ¬ (C.colour 0 = c ∧ C.colour 2 = 0) := by
    rintro ⟨e0, e2⟩
    obtain ⟨ρ, hρ⟩ := hR
    have t := T (flip (1, 0) rest (Equiv.swap 0 1)) (by decide) (by unfold Fresh.Box; decide)
      ⟨show (flip (1, 0) rest (Equiv.swap 0 1)).T
        (trio (-1, 0) (1, 0) ((flip (1, 0) rest (Equiv.swap 0 1)).π.symm 2)) = (0, 0) by decide, e2.symm⟩
      ⟨show (flip (1, 0) rest (Equiv.swap 0 1)).T
        (trio (-1, 0) (1, 0) ((flip (1, 0) rest (Equiv.swap 0 1)).π.symm 0)) = (1, 0) by decide, e0.symm⟩ hρ
    obtain ⟨d, hd⟩ := toward_next t
    rw [(h.inv 1).2.1] at hd
    change (1, 0) - x = (0, 0) + dirVec d at hd
    obtain ⟨e, he⟩ := Enters.next (hist_runs hs) (i := 0) (R := Every) hx
    change x = (-1, 0) + dirVec e at he
    subst he
    clear * - hd x0
    revert d e
    decide
  have h0 : C.colour 0 = 0 := by
    rcases c0 with e | e
    · exact e
    · rcases c2 with e' | e'
      · exact absurd ⟨e, e'⟩ hback
      · exact absurd (e'.trans e.symm) ne
  have h2 : C.colour 2 = c := c2.resolve_left fun e => ne (e.trans h0.symm)
  refine ⟨h0, h2, fun ρ hρ => ?_⟩
  exact T (named rest π) (by decide) (by unfold Fresh.Box; decide) 
    ⟨show ((0, 0) : Node) = (0, 0) from rfl, h2.symm⟩ ⟨show ((1, 0) : Node) = (1, 0) from rfl, h0.symm⟩ hρ

end Named

/-- Particle `j` with rotation `ρ` decides in `C` to expand toward `v`, and then has the colour `a`. -/
def Next (P : Algo) (C : Config (P.extra + 1)) (j : Fin 3) (v : Node) (a : Fin (P.extra + 1)) (ρ : ZMod 6) :
    Prop :=
  (decision P Fresh.field C j ⟨ρ, false⟩).2 = .toward v ∧
    (decision P Fresh.field C j ⟨ρ, false⟩).1.getD (C.colour j) = a

/-- Particle `j` has expanded toward `v` and has taken the colour `a`. -/
def pushed {c : ℕ} (C : Config c) (j : Fin 3) (u v : Node) (a : Fin c) : Config c :=
  ⟨Function.update C.shape j ⟨u, some v⟩, Function.update C.colour j a, C.alive⟩

/-- **A second push is carried out**: particle `j1` has pushed `i1`, and then `j` pushes `i` over another edge. -/
theorem second {P : Algo} {r : Node} (hr : Far r) {col : Fin 3 → Fin (P.extra + 1)} {j1 i1 j i : Fin 3}
    {a b : Fin (P.extra + 1)} {A B : ZMod 6 → Prop} (h : Runs P r (1, 0) Every col) (h1 : i1 ≠ j1)
    (n1 : Nb (trio r (1, 0) j1) (trio r (1, 0) i1)) (hA : ∀ ρ, A ρ → Pushes P r col j1 i1 a ρ) (hj : j ≠ j1)
    (hij : i ≠ j) (hi : ¬ (i = j1 ∧ i1 = j)) (n2 : Nb (trio r (1, 0) j) (trio r (1, 0) i))
    (hB : ∀ ρ, B ρ → Next P (shoved P r col j1 i1 a) j (trio r (1, 0) i) b ρ) :
    Chain P (trio r (1, 0)) (fun m ρ => (m = j1 → A ρ) ∧ (m = j → B ρ))
      (pushed (shoved P r col j1 i1 a) j (trio r (1, 0) j) (trio r (1, 0) i) b) := by
  have inj := all_inj (p := trio r (1, 0)) (far_trip hr)
  have H := (hist_shoved h h1 n1 hA).mono (R' := fun m ρ => (m = j1 → A ρ) ∧ (m = j → B ρ)) fun m ρ hρ => hρ.1
  refine (Chain.hist H).act (by simp [shoved, Function.update_of_ne hj]) ⟨rfl, ?_⟩ fun ρ hρ => ?_
  · rintro v hv
    obtain rfl := Option.some.inj hv
    exact ⟨n2, i, hij, rfl⟩
  obtain ⟨e1, e2⟩ := hB ρ (hρ.2 rfl)
  refine ⟨?_, e2⟩
  rw [e1]
  have sj : (shoved P r col j1 i1 a).shape j = ⟨trio r (1, 0) j, none⟩ := by
    simp [shoved, Function.update_of_ne hj]
  have hu : ¬ Used (shoved P r col j1 i1 a) (trio r (1, 0) j) (trio r (1, 0) i) := by
    rintro ⟨m, -, hm⟩
    by_cases e : m = j1
    · subst e
      simp only [shoved, Function.update_self, Option.some.injEq] at hm
      rcases hm with hm | hm
      · exact hj (inj hm.1).symm
      · exact hi ⟨(inj hm.1).symm, inj hm.2⟩
    · simp only [shoved, Function.update_of_ne e] at hm
      rcases hm with hm | hm <;> exact nomatch hm.2
  unfold mvS
  rw [sj]
  exact ite_eq_left ⟨n2, hu⟩

/-! ## One push: the target is one node -/

section Single
variable {P : Algo} {p : Fin 3 → Node} {R R' : Fin 3 → ZMod 6 → Prop} {C C' : Config (P.extra + 1)}
  {i j k : Fin 3} {y y' : Node}

/-- **A pushed particle has at most one free target**, over all its rotations and all histories that leave the
pusher and the third particle with the same colours. -/
theorem push_target (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (h : Hist P p R C) (h' : Hist P p R' C') (ht : Trip (p 0) (p 1) (p 2)) (hb : ∀ m, Fresh.Box 9 (p m))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (sj : C.shape j = ⟨p j, some (p i)⟩)
    (si : (C.shape i).tail = none) (sk : (C.shape k).tail = none) (sj' : C'.shape j = ⟨p j, some (p i)⟩)
    (si' : (C'.shape i).tail = none) (sk' : (C'.shape k).tail = none)
    (hc : C'.colour j = C.colour j ∧ C'.colour k = C.colour k)
    (hM : ∀ m, m ≠ i → Many fun ρ => R m ρ ∧ R' m ρ) (hy : Enters P R C i y) (yj : y ≠ p j) (yk : y ≠ p k)
    (hy' : Enters P R' C' i y') (yj' : y' ≠ p j) (yk' : y' ≠ p k) : y' = y := by
  refine one_left hP hS (h.leaves_push ht hb hij hik hjk sj si sk hy yj yk)
    (h'.leaves_push ht hb hij hik hjk sj' si' sk' hy' yj' yk') (fun m hm => ⟨rfl, ?_⟩) (fun m hm => ?_) hM
  · rcases three hij hik hjk m with rfl | rfl | rfl
    exacts [absurd rfl hm, hc.1, hc.2]
  · by_cases hmj : m = j
    · subst hmj; rw [Function.update_self]; exact (hb i).mono (by norm_num)
    · rw [Function.update_of_ne hmj]; exact (hb m).mono (by norm_num)

/-- **The same particle pushes `i` in one history and `k` in the other**, with the same colour, and the third
particle has the same colour both times. Then the two free targets are exchanged by the half-turn that exchanges
the nodes of `i` and `k`. -/
theorem push_both (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (h : Hist P p R C) (h' : Hist P p R' C') (ht : Trip (p 0) (p 1) (p 2)) (hb : ∀ m, Fresh.Box 2 (p m))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (sj : C.shape j = ⟨p j, some (p i)⟩)
    (si : (C.shape i).tail = none) (sk : (C.shape k).tail = none) (sj' : C'.shape j = ⟨p j, some (p k)⟩)
    (si' : (C'.shape i).tail = none) (sk' : (C'.shape k).tail = none)
    (hc : C'.colour j = C.colour j ∧ C'.colour i = C.colour k)
    (mj : Many fun ρ => R j ρ ∧ R' j (ρ - 3)) (mk : Many fun ρ => R k ρ ∧ R' i (ρ - 3))
    (hy : Enters P R C i y) (yj : y ≠ p j) (yk : y ≠ p k)
    (hy' : Enters P R' C' k y') (yj' : y' ≠ p j) (yi' : y' ≠ p i) : y' = p i + p k - y := by
  have hp := all_inj ht
  have b10 : ∀ m, Fresh.Box 10 (p m) := fun m => (hb m).mono (by norm_num)
  let g : Motion := halfTurn (p i + p k) i k
  have b6 : ∀ m, Fresh.Box 6 (g.T (p m)) := by
    intro m
    have h1 := hb i
    have h2 := hb k
    have h3 := hb m
    change Fresh.Box 6 (p i + p k - p m)
    simp only [Fresh.Box, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at *
    omega
  have b10' : ∀ m, Fresh.Box 10 (g.T (p m)) := fun m => (b6 m).mono (by norm_num)
  have πi : g.π.symm i = k := Equiv.swap_apply_left i k
  have πj : g.π.symm j = j := Equiv.swap_apply_of_ne_of_ne hij.symm hjk
  have πk : g.π.symm k = i := Equiv.swap_apply_right i k
  have Ti : g.T (p i) = p k := by change p i + p k - p i = p k; abel
  have Tk : g.T (p k) = p i := by change p i + p k - p k = p i; abel
  have H := h'.move hp g b10 b10'
  have E := hy'.move h' hp g b10 b10'
  rw [show g.π k = i from πk] at E
  have ht' : Trip (g.T (p (g.π.symm 0))) (g.T (p (g.π.symm 1))) (g.T (p (g.π.symm 2))) :=
    (trip_all ht (g.π.symm.injective.ne (by decide)) (g.π.symm.injective.ne (by decide))
      (g.π.symm.injective.ne (by decide))).map g
  have L1 := h.leaves_push ht (fun m => (hb m).mono (by norm_num)) hij hik hjk sj si sk hy yj yk
  have L2 := H.leaves_push ht' (fun m => (b6 _).mono (by norm_num)) hij hik hjk
    (by simp only [carried, πj, πi, sj', Motion.sh, Option.map_some])
    (by simp only [carried, πi, Motion.sh, sk', Option.map_none])
    (by simp only [carried, πk, Motion.sh, si', Option.map_none]) E
    (by simp only [πj]; exact fun he => yj' (g.inj he)) (by simp only [πk]; exact fun he => yi' (g.inj he))
  have key : p i + p k - y' = y := by
    refine one_left hP hS L1 L2 (fun m hm => ?_) (fun m hm => ?_) fun m hm => ?_
    · rcases three hij hik hjk m with rfl | rfl | rfl
      · exact absurd rfl hm
      · rw [Function.update_self, Function.update_self]
        simp only [carried, πj, πi]
        exact ⟨Tk, hc.1⟩
      · rw [Function.update_of_ne hjk.symm, Function.update_of_ne hjk.symm]
        simp only [carried, πk]
        exact ⟨Ti, hc.2⟩
    · by_cases hmj : m = j
      · subst hmj; rw [Function.update_self]; exact b10 i
      · rw [Function.update_of_ne hmj]; exact b10 m
    · rcases three hij hik hjk m with rfl | rfl | rfl
      · exact absurd rfl hm
      · simp only [πj]; exact mj
      · simp only [πk]; exact mk
  rw [← key]; abel

end Single

theorem but_swap {A B : ZMod 6 → Prop} {j1 j : Fin 3} (hj : j ≠ j1) (h : Many fun ρ => B ρ ∧ A (ρ - 3)) :
    Many fun ρ => ((j = j1 → A ρ) ∧ (j = j → B ρ)) ∧ (j1 = j1 → A (ρ - 3)) ∧ (j1 = j → B (ρ - 3)) :=
  h.mono fun _ h => ⟨⟨fun e => absurd e hj, fun _ => h.1⟩, fun _ => h.2, fun e => absurd e.symm hj⟩

theorem but_swap' {A B : ZMod 6 → Prop} {j1 j : Fin 3} (hj : j ≠ j1) (h : Many fun ρ => B ρ ∧ A (ρ - 3)) :
    Many fun ρ => ((j1 = j1 → A ρ) ∧ (j1 = j → B ρ)) ∧ (j = j1 → A (ρ - 3)) ∧ (j = j → B (ρ - 3)) :=
  (many_swap h).mono fun _ h => ⟨⟨fun _ => h.1, fun e => absurd e.symm hj⟩, fun e => absurd e hj, fun _ => h.2⟩

end TwoColourTwoPushes

section Results
open TwoColourMarkedPush TwoColourBothMarked TwoColourBentOpen TwoColourSearching TwoColourSecondOpen
open TwoColourTwoPushes
variable (P : Algo) (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
  {c : Fin (P.extra + 1)} {x r : Node} {f : ZMod 6}

include hP hS

/-- **Item (1): the targets of the two pushes of the middle.** Both ends have taken `c`. In the rotations of `B`
the middle pushes the end on the origin, in those of `B'` the end on `r`, and it has colour 0 afterwards.
* The pushed end on the origin has at most one free target, over all its rotations; so has the end on `r`.
* If three rotations of `B` are opposite to rotations of `B'`, the two targets have the sum `r`: they are
  exchanged by the half-turn that exchanges the two ends. Any number of colours. -/
theorem twoColourTwoPushes_targets (hr : Far r) (hm : Marks P r (1, 0) c)
    (hm2 : ∀ ρ : ZMod 6, decision P Fresh.field (team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay))
    {B B' : ZMod 6 → Prop} (hB : ∀ ρ, B ρ → Pushes P r ![c, c, 0] 2 1 0 ρ)
    (hB' : ∀ ρ, B' ρ → Pushes P r ![c, c, 0] 2 0 0 ρ) :
    (Many B → ∀ (k k' : ZMod 6) (y y' : Node),
      (decision P Fresh.field (shoved P r ![c, c, 0] 2 1 0) 1 ⟨k, false⟩).2 = .toward y → y ≠ (1, 0) → y ≠ r →
      (decision P Fresh.field (shoved P r ![c, c, 0] 2 1 0) 1 ⟨k', false⟩).2 = .toward y' → y' ≠ (1, 0) →
        y' ≠ r → y' = y) ∧
    (Many B' → ∀ (k k' : ZMod 6) (y y' : Node),
      (decision P Fresh.field (shoved P r ![c, c, 0] 2 0 0) 0 ⟨k, false⟩).2 = .toward y → y ≠ (1, 0) →
        y ≠ (0, 0) →
      (decision P Fresh.field (shoved P r ![c, c, 0] 2 0 0) 0 ⟨k', false⟩).2 = .toward y' → y' ≠ (1, 0) →
        y' ≠ (0, 0) → y' = y) ∧
    ((Many fun ρ => B ρ ∧ B' (ρ - 3)) → ∀ (k k' : ZMod 6) (y y' : Node),
      (decision P Fresh.field (shoved P r ![c, c, 0] 2 1 0) 1 ⟨k, false⟩).2 = .toward y → y ≠ (1, 0) → y ≠ r →
      (decision P Fresh.field (shoved P r ![c, c, 0] 2 0 0) 0 ⟨k', false⟩).2 = .toward y' → y' ≠ (1, 0) →
        y' ≠ (0, 0) → y' = r - y) := by
  have H := hist_shoved (runs_both hm hm2) (i := 1) (j := 2) (by decide) (show Nb (1, 0) (0, 0) by decide) hB
  have H' := hist_shoved (runs_both hm hm2) (i := 0) (j := 2) (by decide) (far_nb hr) hB'
  have b9 : ∀ m, Fresh.Box 9 (trio r (1, 0) m) := fun m => (far_box hr m).mono (by norm_num)
  have dbl : ∀ {A : ZMod 6 → Prop}, Many A → ∀ m : Fin 3, Many fun ρ => But 2 A m ρ ∧ But 2 A m ρ := by
    intro A hA m
    by_cases e : m = 2
    · subst e; exact (but_self hA).mono fun _ h => ⟨h, h⟩
    · exact many_all.mono fun ρ _ => ⟨but_ne e ρ, but_ne e ρ⟩
  refine ⟨fun hM k k' y y' h1 h2 h3 h1' h2' h3' => ?_, fun hM k k' y y' h1 h2 h3 h1' h2' h3' => ?_,
    fun hM k k' y y' h1 h2 h3 h1' h2' h3' => ?_⟩
  · exact push_target hP hS H H (far_trip hr) b9 (i := 1) (j := 2) (k := 0) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl rfl rfl ⟨rfl, rfl⟩ (fun m _ => dbl hM m) ⟨k, but_ne (by decide) _, h1⟩ h2 h3
      ⟨k', but_ne (by decide) _, h1'⟩ h2' h3'
  · exact push_target hP hS H' H' (far_trip hr) b9 (i := 0) (j := 2) (k := 1) (by decide) (by decide) (by decide)
      rfl rfl rfl rfl rfl rfl ⟨rfl, rfl⟩ (fun m _ => dbl hM m) ⟨k, but_ne (by decide) _, h1⟩ h2 h3
      ⟨k', but_ne (by decide) _, h1'⟩ h2' h3'
  · have := push_both hP hS H H' (far_trip hr) (far_box hr) (i := 1) (j := 2) (k := 0) (by decide) (by decide)
      (by decide) rfl rfl rfl rfl rfl rfl ⟨rfl, rfl⟩ (hM.mono fun _ h => ⟨fun _ => h.1, fun _ => h.2⟩)
      (many_all.mono fun ρ _ => ⟨but_ne (by decide) _, but_ne (by decide) _⟩) ⟨k, but_ne (by decide) _, h1⟩ h2 h3
      ⟨k', but_ne (by decide) _, h1'⟩ h2' h3'
    change y' = (0, 0) + r - y at this
    rw [this, show ((0, 0) : Node) = 0 from rfl, zero_add]

/-- **Item (2): the end on the origin pushes the middle, and then the middle pushes the end on `r`.** The end on
the origin has the colour `a` afterwards (rotations `A`), the middle the colour `b` (rotations `B`), both 0 or
`c`; three rotations of `B` are opposite to rotations of `A`. Then `a = 0` and `b = c`, and the end on `r` enters
in every rotation the one node `g x`. So `a = c`, and `b = 0`, are impossible. Any number of colours. -/
theorem twoColourTwoPushes_origin (h3 : Marks P (-1, 0) (1, 0) c)
    (hx : (decision P Fresh.field (team P (-1, 0) (1, 0) c) 0 ⟨f, false⟩).2 = .toward x) (h0 : x ≠ (0, 0))
    (hr : Far r) (hm : Marks P r (1, 0) c)
    (hm2 : ∀ ρ : ZMod 6, decision P Fresh.field (team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay))
    {a b : Fin (P.extra + 1)} (ha : a = 0 ∨ a = c) (hb : b = 0 ∨ b = c) {A B : ZMod 6 → Prop}
    (hM : Many fun ρ => B ρ ∧ A (ρ - 3)) (hA : ∀ ρ, A ρ → Pushes P r ![c, c, 0] 1 2 a ρ)
    (hB : ∀ ρ, B ρ → Next P (shoved P r ![c, c, 0] 1 2 a) 2 r b ρ) :
    a = 0 ∧ b = c ∧ ∃ g : TwoColourExact.Motion, (g.T (0, 0) = r ∧ g.T (1, 0) = (1, 0)) ∧ ∀ ρ : ZMod 6,
      (decision P Fresh.field (pushed (shoved P r ![c, c, 0] 1 2 a) 2 (1, 0) r b) 0 ⟨ρ, false⟩).2 =
        .toward (g.T x) := by
  have H := second hr (runs_both hm hm2) (j1 := 1) (i1 := 2) (j := 2) (i := 0) (by decide)
    (show Nb (0, 0) (1, 0) by decide) hA (by decide) (by decide) (by decide) (far_nb hr) hB
  obtain ⟨h1, h2, g, hg, h⟩ := chain_front hP hS (runs_one Every h3) ⟨f, trivial, hx⟩ h0 hr H rfl rfl rfl
    (but_swap (by decide) hM) ⟨0, fun e => absurd e (by decide), fun e => absurd e (by decide)⟩ ha hb
  exact ⟨h1, h2, g, hg, fun ρ => h ρ ⟨fun e => absurd e (by decide), fun e => absurd e (by decide)⟩⟩

/-- **A middle that pushes with colour 0 is not pushed by the other end.** Both ends have taken `c`; the middle
pushes an end (rotations `A`) and keeps colour 0. Then the other end does not push the middle with colour 0 or `c`
in three rotations opposite to rotations of `A`. Any number of colours. -/
theorem twoColourTwoPushes_middle (h3 : Marks P (-1, 0) (1, 0) c) (hc : c ≠ 0)
    (hx : (decision P Fresh.field (team P (-1, 0) (1, 0) c) 0 ⟨f, false⟩).2 = .toward x) (h0 : x ≠ (0, 0))
    (hr : Far r) (hm : Marks P r (1, 0) c)
    (hm2 : ∀ ρ : ZMod 6, decision P Fresh.field (team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay))
    {b : Fin (P.extra + 1)} (hb : b = 0 ∨ b = c) {A B : ZMod 6 → Prop} (hM : Many fun ρ => B ρ ∧ A (ρ - 3)) :
    ((∀ ρ, A ρ → Pushes P r ![c, c, 0] 2 1 0 ρ) →
      ¬ ∀ ρ, B ρ → Next P (shoved P r ![c, c, 0] 2 1 0) 0 (1, 0) b ρ) ∧
    ((∀ ρ, A ρ → Pushes P r ![c, c, 0] 2 0 0 ρ) →
      ¬ ∀ ρ, B ρ → Next P (shoved P r ![c, c, 0] 2 0 0) 1 (1, 0) b ρ) := by
  refine ⟨fun hA hB => ?_, fun hA hB => ?_⟩
  · have H := second hr (runs_both hm hm2) (j1 := 2) (i1 := 1) (j := 0) (i := 2) (by decide)
      (show Nb (1, 0) (0, 0) by decide) hA (by decide) (by decide) (by decide) (far_nb hr).symm hB
    exact hc (chain_back hP hS (runs_one Every h3) ⟨f, trivial, hx⟩ h0 hr H rfl rfl rfl
      (but_swap' (by decide) hM) ⟨0, fun e => absurd e (by decide), fun e => absurd e (by decide)⟩ hb
      (Or.inl rfl)).2.1.symm
  · have H := second hr (runs_both hm hm2) (j1 := 2) (i1 := 0) (j := 1) (i := 2) (by decide)
      (far_nb hr) hA (by decide) (by decide) (by decide) (show Nb (0, 0) (1, 0) by decide) hB
    exact hc (chain_front hP hS (runs_one Every h3) ⟨f, trivial, hx⟩ h0 hr H rfl rfl rfl
      (but_swap' (by decide) hM) ⟨0, fun e => absurd e (by decide), fun e => absurd e (by decide)⟩ hb
      (Or.inl rfl)).2.1.symm

/-- **Two colours, any history with two pushes in a row.** The straight start is opened by the middle (colour 1)
and an end that enters a free node `x`. `C` is reached from the start `r, (0,0), (1,0)` by changes of colour and
pushes in any order, each with one effect in all rotations (`Chain`). Then
* if the end on the origin pushes the middle and the middle pushes the end on `r`, the end on the origin has
  colour 0, the middle has colour 1, and the end on `r` enters in every rotation the one node `g x`;
* if the end on `r` pushes the middle and the middle pushes the end on the origin, the end on `r` has colour 0,
  the middle has colour 1, and the end on the origin enters `x` in every rotation. -/
theorem twoColourTwoPushes_list (h2 : P.colours = 2) (h3 : Marks P (-1, 0) (1, 0) 1)
    (hx : (decision P Fresh.field (team P (-1, 0) (1, 0) 1) 0 ⟨f, false⟩).2 = .toward x) (h0 : x ≠ (0, 0))
    (hr : Far r) {C : Config (P.extra + 1)} (h : Chain P (trio r (1, 0)) Every C) :
    (C.shape 1 = ⟨(0, 0), some (1, 0)⟩ → C.shape 2 = ⟨(1, 0), some r⟩ → (C.shape 0).tail = none →
      C.colour 1 = 0 ∧ C.colour 2 = 1 ∧ ∃ g : TwoColourExact.Motion,
        (g.T (0, 0) = r ∧ g.T (1, 0) = (1, 0)) ∧
        ∀ ρ : ZMod 6, (decision P Fresh.field C 0 ⟨ρ, false⟩).2 = .toward (g.T x)) ∧
    (C.shape 0 = ⟨r, some (1, 0)⟩ → C.shape 2 = ⟨(1, 0), some (0, 0)⟩ → (C.shape 1).tail = none →
      C.colour 0 = 0 ∧ C.colour 2 = 1 ∧
        ∀ ρ : ZMod 6, (decision P Fresh.field C 1 ⟨ρ, false⟩).2 = .toward x) := by
  have ma : Many fun _ : ZMod 6 => True ∧ True := many_all.mono fun _ _ => ⟨trivial, trivial⟩
  have cc : ∀ a : Fin (P.extra + 1), a = 0 ∨ a = 1 := fun a => or_iff_not_imp_left.2 (two_one h2)
  refine ⟨fun s1 s2 s0 => ?_, fun s0 s2 s1 => ?_⟩
  · obtain ⟨e1, e2, g, hg, H⟩ := chain_front hP hS (runs_one Every h3) ⟨f, trivial, hx⟩ h0 hr h s1 s2 s0 ma
      ⟨0, trivial⟩ (cc _) (cc _)
    exact ⟨e1, e2, g, hg, fun ρ => H ρ trivial⟩
  · obtain ⟨e1, e2, H⟩ := chain_back hP hS (runs_one Every h3) ⟨f, trivial, hx⟩ h0 hr h s0 s2 s1 ma
      ⟨0, trivial⟩ (cc _) (cc _)
    exact ⟨e1, e2, fun ρ => H ρ trivial⟩

/-- **Two colours: the middle does not pass on the push of an end of colour 1.** If the end on the origin pushes
the middle in every rotation and keeps colour 1, the middle does not push the end on `r` in every rotation,
whatever colours it takes in the different rotations. -/
theorem twoColourTwoPushes_stops (h2 : P.colours = 2) (h3 : Marks P (-1, 0) (1, 0) 1)
    (hx : (decision P Fresh.field (team P (-1, 0) (1, 0) 1) 0 ⟨f, false⟩).2 = .toward x) (h0 : x ≠ (0, 0))
    (hr : Far r) (hm : Marks P r (1, 0) 1)
    (hm2 : ∀ ρ : ZMod 6, decision P Fresh.field (team P r (1, 0) 1) 0 ⟨ρ, false⟩ = (some 1, .stay))
    (hA : ∀ ρ, Pushes P r ![1, 1, 0] 1 2 1 ρ) :
    ¬ ∀ ρ : ZMod 6, (decision P Fresh.field (shoved P r ![1, 1, 0] 1 2 1) 2 ⟨ρ, false⟩).2 = .toward r := by
  intro hB
  obtain ⟨b, hb⟩ := six_colours h2 fun ρ => (decision P Fresh.field (shoved P r ![1, 1, 0] 1 2 1) 2
    ⟨ρ, false⟩).1.getD ((shoved P r ![1, 1, 0] 1 2 1).colour 2)
  have := (twoColourTwoPushes_origin P hP hS h3 hx h0 hr hm hm2 (A := fun _ => True) (Or.inr rfl)
    (or_iff_not_imp_left.2 (two_one h2)) (hb.mono fun _ h => ⟨h, trivial⟩) (fun ρ _ => hA ρ)
    fun ρ h => ⟨hB ρ, h⟩).1
  have he : P.extra = 1 := by unfold Algo.colours at h2; omega
  have h1 := congrArg Fin.val this
  rw [Fin.val_one', Fin.val_zero, he] at h1
  exact absurd h1 (by decide)

end Results

end MobilityMatters.Survey.BlackHoleSearchAmoebots

module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourThirdActs

@[expose] public section

/-!
# Two-colour stayers and the exact goal: what is left for the third particle after a push

Hub task #7468 (continues #7463, #7458 and #7451). Model: `ParticleModel.lean`, unchanged, with its declared
restrictions (three particles, no Δ start, "exact" means that every survivor names the black hole), rotations
fixed for the run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1, Theorem 4 (p. 6); the rule that an expanded
particle contracts into its target as soon as that is free is on pp. 3-4 (PDF pages). *`P` solves* means: `P`
solves the exact goal on every admitted world. The start is `r, (0,0), (1,0)` with `Far r`: particle 0 (the end on
`r`), particle 1 (the end on the origin) on `(0,0)`, the middle particle 2 on `(1,0)`.

Names of hypotheses (as in `TwoColourThirdActs.lean`). `hP`: `OneSearches P`. `h2`: two colours. `h3`, `hx`, `h0`:
the straight start `(-1,0), (0,0), (1,0)` is opened by the middle with colour `c` and the end on `(-1,0)` enters the
free node `x ≠ (0,0)` in rotation `f`. `hc`: `c ≠ 0`. `hm`, `hm2`: the end on the origin, then the end on `r`, takes
`c`, in every rotation. `hA`: in the rotations `A` the middle pushes an end and keeps colour 0; `hne`: `A` is not
empty. `hi`: in every rotation that pushed end does not move and then has the colour `a` (`a` may be its old
colour). `C` is the configuration after that; the third particle is the other end. *Opposed* (to `A`): in three
rotations opposite to rotations of `A`.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY |
| Theorem 4 for stayers | `twoColourExact_left_stay` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| row `obligation_lb_DiLuna2026Proximity_exact_1` | - | NOT PROVED here: it needs `thm4` |
| not in the source: three particles that from some configuration on only change colours do not solve | `TwoColourThirdMoves.colours_only` | PROVED (CONDITIONAL: `P` solves; a history `Chain`; the colours stay in `Q`, where no decision changes a shape) |
| not in the source: a pushed particle enters no free node if the pusher and the third particle have equal colours; any history `Chain` | `TwoColourThirdMoves.equal_blocks` | PROVED (CONDITIONAL: `hP`; `P` solves; the shapes; three common rotations up to a half-turn) |
| item (3): the actions left for the end on `r`, by rotation: `Moves` | `twoColourThirdMoves_origin` | PROVED (CONDITIONAL: `P` solves; `hP`; `h2`; `h3`, `hx`, `h0`, `hc`; `Far r`; `hm`, `hm2`; `hA`, `hne`; `hi`) |
| item (3), ends exchanged: the actions left for the end on the origin | `twoColourThirdMoves_far` | PROVED (CONDITIONAL: as before) |
| item (2), the action "recolour" as a final action, or followed by a push of the middle: excluded for a third particle that decides alike in opposed rotations `B`; it enters a free node, at once or after both ends have recoloured | `TwoColourThirdMoves.Moves.enters` | PROVED (CONDITIONAL: `Moves`, so all hypotheses of the two theorems; `hM`: `B` is opposed; `h1`, `h2`: one decision in all rotations of `B`, in `C` and after both changes of colour) |
| item (2), the first step "recolour" itself | - | NOT EXCLUDED; the search below does not exclude it either |
| item (2), "enter a free node" | - | NOT EXCLUDED (open) |
| item (4): the end on `r` has entered `g x` after two pushes with the colours 0 and `c` | - | NOT PROVED (not attempted) |

`Moves` says, for the third particle: (`acts`) in every rotation it enters a free node, pushes the middle, or stays
and takes colour 0; (`push`) no push with one colour is opposed; (`again`) if "takes 0" is opposed, the pushed end
then changes its colour again, in place, in every rotation; (`leaves`) after that the third particle enters a free
node or pushes the middle, in every rotation in which it took 0; (`push'`) and again no push with one colour is
opposed. Not covered: a third particle that takes 0 in fewer than three opposed rotations, and a pushed end whose
colour `a` depends on its rotation. **No survey row is proved here, and Theorem 4 is not refuted here.** If no rule
solves every admitted world, the theorems are vacuous; their content is that the rules outside their conclusions fail.

## The argument

1. *The pushed end is blocked (`equal_blocks`).* When the third particle has taken 0, it has the colour of the
   middle. If the pushed end entered a free node, the survivors would be exchanged by a half-turn and their target
   would be its centre. This is `push_equal` (#7444) for histories `Chain`: `hi` allows a pushed end that aims at
   its pusher, and `Hist` does not contain that step.
2. *The pushed end acts.* The third particle sees no change and the middle waits, so the pushed end changes its
   colour (`Chain.no_stop`).
3. *The third particle leaves (`colours_only`).* If it only changed colours in both configurations, the two ends
   would change colours for ever, in the same way for two different holes.
4. The pushes are excluded by `chain_back` and `chain_front` (#7451), as in #7463.

## Search

The program of #7451 (two colours, rules that decide alike in all rotations, a lone particle stays, one activation
at a time), with all decisions above fixed, up to the entry of one new node; about 7 CPU-minutes. A limit is no
exclusion.
* "recolour": for `a = c` rules pass for all `r`, both orientations, and `x = (-2,1), (-2,0), (-1,-1)`; the two
  other `x`, and all of `a = 0` (without the second step fixed), reach the limit of 1 s.
* "recolour", the pushed end recolours, the third particle enters `y`, now also with a test of `OneSearches`: for
  both `a` and all `x`, rules pass exactly for the `y` within two hops of the pushed end; the other `y` reach the
  limit (0.15 s).
* "enter a free node `y`" at once: rules pass for the same `y`, and the others reach the limit.
So no action was found contradictory to this depth. That a passing rule solves is not claimed, and nothing in the
proofs rests on the search. Import closure: 59 files (budget 69), by `scripts/check_closure.py`.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace TwoColourThirdMoves

open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourOpens TwoColourSearching
open TwoColourFixedTarget TwoColourBentOpen TwoColourSecondOpen TwoColourBothMarked TwoColourMarkedPush
open TwoColourTwoPushes TwoColourThirdActs

/-! ## Changes of colour alone do not finish -/

section Colours
variable {P : Algo} {p : Fin 3 → Node} {R : Fin 3 → ZMod 6 → Prop} {C : Config (P.extra + 1)}

/-- The state has the shapes of `C`, colours in `Q`, and every pending decision only changes a colour, within
`Q`. -/
def Tame (C : Config (P.extra + 1)) (Q : (Fin 3 → Fin (P.extra + 1)) → Prop) (s : State (P.extra + 1)) : Prop :=
  ∃ col pend, s = ⟨⟨C.shape, col, C.alive⟩, pend⟩ ∧ Q col ∧ ∀ m d, pend m = some d →
    mvS C m d.2 = C.shape m ∧ ∀ col', Q col' → Q (Function.update col' m (d.1.getD (col' m)))

/-- **Changes of colour alone do not finish.** If, as long as the colours lie in `Q`, no decision changes a shape
and every decision keeps the colours in `Q`, the three go on for ever on the same nodes, in the same way for two
different holes. So a solver has no such configuration, in any rotations and in any order of the turns. -/
theorem colours_only (hS : ∀ w : World, w.Admitted → Solves .exact P w) (h : Chain P p R C)
    (ht : Trip (p 0) (p 1) (p 2)) (hb : ∀ m, Fresh.Box 2 (p m)) {ρ : Fin 3 → ZMod 6} (hρ : ∀ m, R m (ρ m))
    {Q : (Fin 3 → Fin (P.extra + 1)) → Prop} (h0 : Q C.colour)
    (hQ : ∀ col, Q col → ∀ m,
      mvS C m (decision P Fresh.field ⟨C.shape, col, C.alive⟩ m ⟨ρ m, false⟩).2 = C.shape m ∧
      ∀ col', Q col' → Q (Function.update col' m
        ((decision P Fresh.field ⟨C.shape, col, C.alive⟩ m ⟨ρ m, false⟩).1.getD (col' m)))) : False := by
  let o : Fin 3 → LocalOrientation := fun m => ⟨ρ m, false⟩
  have stp : ∀ s, Tame C Q s → ∀ a, ∃ s', Tame C Q s' ∧
      ∀ b, (∀ m, p m ≠ b) → stepS P (spotAt p b) o s a = s' := by
    rintro _ ⟨col, pend, rfl, hc, hp⟩ a
    cases a with
    | idle => exact ⟨_, ⟨col, pend, rfl, hc, hp⟩, fun _ _ => rfl⟩
    | look x =>
      by_cases hx : pend x = none
      · refine ⟨⟨⟨C.shape, col, C.alive⟩, Function.update pend x
          (some (decision P Fresh.field ⟨C.shape, col, C.alive⟩ x (o x)))⟩, ⟨_, _, rfl, hc, ?_⟩, fun b _ => ?_⟩
        · intro m d hd
          by_cases hm : m = x
          · subst hm
            rw [Function.update_self] at hd
            obtain rfl := Option.some.inj hd
            exact hQ col hc m
          · rw [Function.update_of_ne hm] at hd; exact hp m d hd
        · simp only [stepS]
          rw [ite_eq_left ⟨(h.inv x).1, hx⟩]
          rfl
      · refine ⟨_, ⟨col, pend, rfl, hc, hp⟩, fun b _ => ?_⟩
        simp only [stepS]
        exact ite_eq_right fun hh => hx hh.2
    | move x =>
      cases hx : pend x with
      | none =>
        refine ⟨_, ⟨col, pend, rfl, hc, hp⟩, fun b _ => ?_⟩
        simp only [stepS, hx, ite_self]
      | some d =>
        obtain ⟨h1, h2⟩ := hp x d hx
        refine ⟨⟨⟨C.shape, Function.update col x (d.1.getD (col x)), C.alive⟩, Function.update pend x none⟩,
          ⟨_, _, rfl, h2 col hc, ?_⟩, fun b hb' => ?_⟩
        · intro m d' hd
          by_cases hm : m = x
          · subst hm; rw [Function.update_self] at hd; exact nomatch hd
          · rw [Function.update_of_ne hm] at hd; exact hp m d' hd
        · have e1 : mvS ⟨C.shape, col, C.alive⟩ x d.2 = C.shape x := h1
          have al : Function.update C.alive x (decide ((C.shape x).head ≠ b)) = C.alive := by
            rw [(h.inv x).2.1]
            simp only [ne_eq, hb' x, not_false_eq_true, decide_true]
            rw [← (h.inv x).1, Function.update_eq_self]
          simp only [stepS, hx, (h.inv x).1, ↓reduceIte, actS, e1, Function.update_eq_self]
          exact congrArg (fun z => (⟨⟨C.shape, Function.update col x (d.1.getD (col x)), z⟩,
            Function.update pend x none⟩ : State (P.extra + 1))) al
  have far : ∀ (z : ℤ), 5 ≤ z → ∀ m, p m ≠ (z, z) := by
    intro z hz m he
    have := hb m
    rw [he] at this
    simp only [Fresh.Box] at this
    omega
  let e := cyc 0 1 2
  have run : ∀ n, ∃ s, Tame C Q s ∧ ∀ b, (∀ m, p m ≠ b) → go P (spotAt p b) o e ⟨C, fun _ => none⟩ n = s := by
    intro n
    induction n with
    | zero => exact ⟨_, ⟨C.colour, fun _ => none, rfl, h0, nofun⟩, fun _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨s, h1, h2⟩ := ih
      obtain ⟨s', h3, h4⟩ := stp s h1 (e n)
      exact ⟨s', h3, fun b hb' => by rw [go, h2 b hb', h4 b hb']⟩
  have name : ∀ b, Fresh.Box 10 b → (∀ m, p m ≠ b) → ∃ T, ∀ u ≥ T, ∀ s, Tame C Q s →
      go P (spotAt p b) o e ⟨C, fun _ => none⟩ u = s → candidates P Fresh.field s.cfg 0 (o 0) = {b} := by
    intro b hb' hf
    have hw := spot_adm ht (fun m => (hb m).mono (by norm_num)) hb' hf
    have hpl := plays_cyc (P := P) (w := spotAt p b) (o := o) (i := 0) (j := 1) (k := 2)
      (s := ⟨C, fun _ => none⟩) (by decide) (by decide) (by decide) (fun _ _ => rfl)
    obtain ⟨T, hT⟩ := ((h.reached hf hρ).good (hS _ hw) fun _ => rfl) _ hpl.1 hpl.2
    refine ⟨T, fun u hu s hs hg => ?_⟩
    have := (hT u hu).2 0
    change (go P (spotAt p b) o e ⟨C, fun _ => none⟩ u).cfg.alive 0 = true →
      candidates P Fresh.field (go P (spotAt p b) o e ⟨C, fun _ => none⟩ u).cfg 0 (o 0) = {b} at this
    rw [hg] at this
    refine this ?_
    obtain ⟨col, pend, rfl, -, -⟩ := hs
    exact (h.inv 0).1
  obtain ⟨T, hT⟩ := name (5, 5) (by simp [Fresh.Box]) (far 5 le_rfl)
  obtain ⟨T', hT'⟩ := name (6, 6) (by simp [Fresh.Box]) (far 6 (by norm_num))
  obtain ⟨s, h1, h2⟩ := run (max T T')
  have e1 := (hT _ (le_max_left _ _) s h1 (h2 _ (far 5 le_rfl))).symm.trans
    (hT' _ (le_max_right _ _) s h1 (h2 _ (far 6 (by norm_num))))
  exact absurd (Finset.singleton_injective e1) (by decide)

end Colours

/-! ## One push in a history `Chain` -/

section One
variable {P : Algo} {p : Fin 3 → Node} {R : Fin 3 → ZMod 6 → Prop} {C : Config (P.extra + 1)}
  {i j k : Fin 3} {y : Node}

/-- The pushed particle enters `y`, and the pusher follows; `Hist.leaves_push` for a history `Chain`, in which
the pushed particle may have aimed at its pusher before. -/
theorem leaves_one (h : Chain P p R C) (ht : Trip (p 0) (p 1) (p 2)) (hb : ∀ m, Fresh.Box 9 (p m))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (sj : C.shape j = ⟨p j, some (p i)⟩)
    (si : (C.shape i).tail = none) (sk : (C.shape k).tail = none) (hy : Enters P R C i y) (yj : y ≠ p j)
    (yk : y ≠ p k) : Leaves P i (Function.update p j (p i)) C.colour R y := by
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
  refine ⟨_, _, _, rfl, rfl, hw, fun _ => rfl, fun m hm => by rw [Function.update_of_ne hm], r2,
    (g4 i hij).1.trans d1, fun m hm => ?_, fun _ => rfl⟩
  rcases three hij hik hjk m with rfl | rfl | rfl
  · exact absurd rfl hm
  · rw [Function.update_self]; exact ⟨g1, g2, g3.trans (d2 _ hm).2.2⟩
  · rw [Function.update_of_ne hjk.symm]
    obtain ⟨q1, q2, q3⟩ := g4 m hjk.symm
    obtain ⟨q4, q5, q6⟩ := d2 m hm
    exact ⟨q1.trans q4, by rw [q2, q5, ← (h.inv m).2.1, ← sk], q3.trans q6⟩

/-- **A pusher and a third particle of equal colour, after any history `Chain`**: the pushed particle enters no
free node. The half-turn that exchanges its node with the node of the third particle exchanges the survivors, and
their target would be the midpoint. -/
theorem equal_blocks (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (h : Chain P p R C) (ht : Trip (p 0) (p 1) (p 2)) (hb : ∀ m, Fresh.Box 2 (p m))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (sj : C.shape j = ⟨p j, some (p i)⟩)
    (si : (C.shape i).tail = none) (sk : (C.shape k).tail = none) (hc : C.colour j = C.colour k)
    (hM : Many fun ρ => R j ρ ∧ R k (ρ - 3)) (hy : Enters P R C i y) : y = p j ∨ y = p k := by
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
  have E : Enters P (fun m κ => R (g.π.symm m) (κ - g.τ)) (carried g C) i (g.T y) := by
    obtain ⟨f, Rf, hf⟩ := hy
    refine ⟨f + g.τ, by simpa [πi] using Rf, ?_⟩
    have e := h.decision_moved hp g b10 b10' i f
    rw [show g.π i = i from πi] at e
    rw [e, hf]; rfl
  have ht' : Trip (g.T (p (g.π.symm 0))) (g.T (p (g.π.symm 1))) (g.T (p (g.π.symm 2))) :=
    (trip_all ht (g.π.symm.injective.ne (by decide)) (g.π.symm.injective.ne (by decide))
      (g.π.symm.injective.ne (by decide))).map g
  have L1 := leaves_one h ht (fun m => (hb m).mono (by norm_num)) hij hik hjk sj si sk hy yj yk
  have L2 := leaves_one H ht' (fun m => (b6 _).mono (by norm_num)) hik hij hjk.symm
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
      · simp only [πj]; exact hM
      · simp only [πk]; exact many_swap hM
  have hf : ∀ m, p m ≠ (9, 9) := by
    intro m he
    have := hb m
    rw [he] at this
    simp [Fresh.Box] at this
  have hw := spot_adm ht b10 (b := (9, 9)) (by simp [Fresh.Box]) hf
  exact no_midpoint (s := p) hp hw.connected hij.symm hjk hik yj (sub_eq_iff_eq_add.1 key).symm

end One

/-! ## The actions of the third particle -/

/-- Particle `k` with rotation `ρ` decides to enter a free node. -/
def Frees (P : Algo) (p : Fin 3 → Node) (C : Config (P.extra + 1)) (k : Fin 3) (ρ : ZMod 6) : Prop :=
  ∃ y, (decision P Fresh.field C k ⟨ρ, false⟩).2 = .toward y ∧ ∀ m, p m ≠ y

/-- Particle `k` with rotation `ρ` decides to stay and to take colour 0. -/
def Drops (P : Algo) (C : Config (P.extra + 1)) (k : Fin 3) (ρ : ZMod 6) : Prop :=
  decision P Fresh.field C k ⟨ρ, false⟩ = (some 0, .stay)

/-- Particle `k` has taken colour 0, and then particle `i` the colour `a'`. -/
def twice {n : ℕ} (C : Config (n + 1)) (i k : Fin 3) (a' : Fin (n + 1)) : Config (n + 1) :=
  recoloured (recoloured C k 0) i a'

/-- **What is left for the third particle.** In `C` particle `j` is expanded toward `i` (in its rotations `A`),
and `i` has decided to change nothing any more; `k` is the third particle. -/
structure Moves (P : Algo) (p : Fin 3 → Node) (A : ZMod 6 → Prop) (C : Config (P.extra + 1)) (i j k : Fin 3) :
    Prop where
  /-- In every rotation the third particle enters a free node, or pushes `j`, or takes colour 0. -/
  acts : ∀ ρ, Frees P p C k ρ ∨ (∃ b, Next P C k (p j) b ρ) ∨ Drops P C k ρ
  /-- It does not push `j` with one colour in three rotations opposite to rotations of `A`. -/
  push : ∀ b, ¬ Many fun ρ => Next P C k (p j) b ρ ∧ A (ρ - 3)
  /-- If it takes colour 0 in three such rotations, `i` changes its colour again, in place, in every rotation. -/
  again : (Many fun ρ => Drops P C k ρ ∧ A (ρ - 3)) → ∀ κ : ZMod 6,
    mvS (recoloured C k 0) i (decision P Fresh.field (recoloured C k 0) i ⟨κ, false⟩).2 = C.shape i ∧
      (decision P Fresh.field (recoloured C k 0) i ⟨κ, false⟩).1.getD (C.colour i) ≠ C.colour i
  /-- After that the third particle enters a free node or pushes `j`, in every rotation in which it took 0. -/
  leaves : (Many fun ρ => Drops P C k ρ ∧ A (ρ - 3)) → ∀ a', a' ≠ C.colour i → ∀ ρ, Drops P C k ρ →
    Frees P p (twice C i k a') k ρ ∨ ∃ b, Next P (twice C i k a') k (p j) b ρ
  /-- And again it does not push `j` with one colour in three rotations opposite to rotations of `A`. -/
  push' : ∀ a', a' ≠ C.colour i → ∀ b,
    ¬ Many fun ρ => (Drops P C k ρ ∧ Next P (twice C i k a') k (p j) b ρ) ∧ A (ρ - 3)

/-- **A third particle that makes one and the same decision in all rotations `B`** (`h1`, `h2`: also the same target
node) **enters a free node**, at once or after both have
changed their colours once: the action "recolour" alone, and "recolour" followed by a push, are impossible. -/
theorem Moves.enters {P : Algo} {p : Fin 3 → Node} {A : ZMod 6 → Prop} {C : Config (P.extra + 1)} {i j k : Fin 3}
    (h : Moves P p A C i j k) {B : ZMod 6 → Prop} (hM : Many fun ρ => B ρ ∧ A (ρ - 3)) {a' : Fin (P.extra + 1)}
    (ha : a' ≠ C.colour i) (h1 : ∃ d, ∀ ρ, B ρ → decision P Fresh.field C k ⟨ρ, false⟩ = d)
    (h2 : ∃ d, ∀ ρ, B ρ → decision P Fresh.field (twice C i k a') k ⟨ρ, false⟩ = d) :
    (∀ ρ, B ρ → Frees P p C k ρ) ∨ (∀ ρ, B ρ → Drops P C k ρ) ∧ ∀ ρ, B ρ → Frees P p (twice C i k a') k ρ := by
  obtain ⟨d, hd⟩ := h1
  obtain ⟨d', hd'⟩ := h2
  obtain ⟨ρ, -, -, -, ⟨hρ, -⟩, -⟩ := id hM
  rcases h.acts ρ with ⟨y, hy, hf⟩ | ⟨b, hb⟩ | hD
  · exact Or.inl fun κ hκ => ⟨y, by rw [hd κ hκ, ← hd ρ hρ]; exact hy, hf⟩
  · refine absurd (hM.mono fun κ hκ => ⟨?_, hκ.2⟩) (h.push b)
    unfold Next at hb ⊢
    rw [hd κ hκ.1, ← hd ρ hρ]; exact hb
  · have D : ∀ κ, B κ → Drops P C k κ := fun κ hκ => by
      unfold Drops at hD ⊢; rw [hd κ hκ, ← hd ρ hρ]; exact hD
    refine Or.inr ⟨D, ?_⟩
    rcases h.leaves (hM.mono fun κ hκ => ⟨D κ hκ.1, hκ.2⟩) a' ha ρ hD with ⟨y, hy, hf⟩ | ⟨b, hb⟩
    · exact fun κ hκ => ⟨y, by rw [hd' κ hκ, ← hd' ρ hρ]; exact hy, hf⟩
    · refine absurd (hM.mono fun κ hκ => ⟨⟨D κ hκ.1, ?_⟩, hκ.2⟩) (h.push' a' ha b)
      unfold Next at hb ⊢
      rw [hd' κ hκ.1, ← hd' ρ hρ]; exact hb

section Third
variable {P : Algo} {p : Fin 3 → Node} {R : Fin 3 → ZMod 6 → Prop} {C : Config (P.extra + 1)} {i j k : Fin 3}

/-- A contracted particle that aims at its pusher or at a node which is no neighbour does not change its shape. -/
theorem pushed_rests (h : Chain P p R C) (sj : C.shape j = ⟨p j, some (p i)⟩) (si : (C.shape i).tail = none)
    (hik : ¬ Nb (p i) (p k)) {d : Silbot.Decision} (hd : ∀ y, d = .toward y → y = p j ∨ y = p k) :
    mvS C i d = C.shape i := by
  cases d with
  | stay => unfold mvS; rw [si]
  | toward y =>
    unfold mvS
    rw [si]
    refine ite_eq_right fun hc => ?_
    rw [(h.inv i).2.1] at hc
    rcases hd y rfl with rfl | rfl
    · exact hc.2 ⟨j, (h.inv j).1, Or.inr ⟨by rw [sj], by rw [sj]⟩⟩
    · exact hik hc.1

/-- The edge from the third particle to any node is not in use. -/
theorem third_unused (hp : Function.Injective p) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (sj : C.shape j = ⟨p j, some (p i)⟩) (si : (C.shape i).tail = none) (sk : (C.shape k).tail = none)
    (y : Node) : ¬ Used C (p k) y := by
  rintro ⟨m, -, hm⟩
  rcases three hij hik hjk m with rfl | rfl | rfl
  · rw [si] at hm; rcases hm with hm | hm <;> exact nomatch hm.2
  · rw [sj] at hm
    rcases hm with hm | hm
    · exact hjk (hp hm.1)
    · exact hik (hp (Option.some.inj hm.2))
  · rw [sk] at hm; rcases hm with hm | hm <;> exact nomatch hm.2

/-- If the third particle changes its shape, it enters a free node or pushes the pusher. -/
theorem third_cases (h : Chain P p R C) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (sk : (C.shape k).tail = none)
    (nik : ¬ Nb (p i) (p k)) {ρ : ZMod 6}
    (hs : mvS C k (decision P Fresh.field C k ⟨ρ, false⟩).2 ≠ C.shape k) :
    Frees P p C k ρ ∨ ∃ b, Next P C k (p j) b ρ := by
  cases hd : (decision P Fresh.field C k ⟨ρ, false⟩).2 with
  | stay => rw [hd] at hs; exact absurd (by unfold mvS; rw [sk]) hs
  | toward y =>
    obtain ⟨d, hy⟩ := toward_next hd
    rw [(h.inv k).2.1] at hy
    by_cases hj : y = p j
    · exact Or.inr ⟨_, by rw [hd, hj], rfl⟩
    · refine Or.inl ⟨y, hd, fun m he => ?_⟩
      rcases three hij hik hjk m with rfl | rfl | rfl
      · exact nik (Nb.symm ⟨d, he.trans hy⟩)
      · exact hj he.symm
      · exact Fresh.dirVec_ne d (by rw [← he] at hy; simpa using hy.symm)

/-- If a push of the pusher by the third particle needs a pusher of another colour than 0, then a pusher of colour
0 is not pushed with one colour in three rotations opposite to its own. -/
theorem no_shove (h : Chain P p R C) (hp : Function.Injective p) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (sj : C.shape j = ⟨p j, some (p i)⟩) (si : (C.shape i).tail = none) (sk : (C.shape k).tail = none)
    (cj : C.colour j = 0) (nk : Nb (p k) (p j)) (hi : ∃ ρ, R i ρ)
    (hpush : ∀ {R' : Fin 3 → ZMod 6 → Prop} {D : Config (P.extra + 1)}, Chain P p R' D →
      D.shape k = ⟨p k, some (p j)⟩ → D.shape j = ⟨p j, some (p i)⟩ → (D.shape i).tail = none →
      (Many fun ρ => R' j ρ ∧ R' k (ρ - 3)) → (∃ ρ, R' i ρ) → D.colour j ≠ 0) (b : Fin (P.extra + 1)) :
    ¬ Many fun ρ => (R k ρ ∧ Next P C k (p j) b ρ) ∧ R j (ρ - 3) := by
  intro hM
  have H := (h.mono (R' := fun m ρ => R m ρ ∧ (m = k → Next P C k (p j) b ρ)) fun m ρ hρ => hρ.1).act
    (m := k) (S := ⟨p k, some (p j)⟩) (c := b) sk ⟨rfl, fun v hv => by
      obtain rfl := Option.some.inj hv
      exact ⟨nk, j, hjk, rfl⟩⟩ fun ρ hρ => by
      obtain ⟨e1, e2⟩ := hρ.2 rfl
      refine ⟨?_, e2⟩
      rw [e1]
      have hu := third_unused hp hij hik hjk sj si sk (p j)
      have hh : (C.shape k).head = p k := (h.inv k).2.1
      unfold mvS
      rw [sk]
      refine (ite_eq_left ⟨by rw [hh]; exact nk, by rw [hh]; exact hu⟩).trans ?_
      rw [hh]
  obtain ⟨κ, hκ⟩ := hi
  refine hpush H (Function.update_self ..) ((Function.update_of_ne hjk _ _).trans sj)
    (by simp only [Function.update_of_ne hik]; exact si)
    ((many_swap hM).mono fun ρ hρ => ⟨⟨hρ.1, fun e => absurd e hjk⟩, hρ.2.1, fun _ => hρ.2.2⟩)
    ⟨κ, hκ, fun e => absurd e hik⟩ ?_
  simp only [Function.update_of_ne hjk]
  exact cj

/-- **The third particle, any start and any history `Chain`.** Particle `j` has colour 0 and is expanded toward
`i`; `i` decides to change nothing; the third particle `k` has the other of two colours. -/
theorem third_moves (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (h : Chain P p R C) (ht : Trip (p 0) (p 1) (p 2)) (hb : ∀ m, Fresh.Box 2 (p m))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (sj : C.shape j = ⟨p j, some (p i)⟩)
    (si : (C.shape i).tail = none) (sk : (C.shape k).tail = none) (nk : Nb (p k) (p j))
    (Ri : ∀ ρ, R i ρ) (Rk : ∀ ρ, R k ρ) {A : ZMod 6 → Prop} (hA : ∀ ρ, A ρ → R j ρ) (hne : ∃ ρ, A ρ)
    (cj : C.colour j = 0) (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (ck : C.colour k ≠ 0)
    (hi : ∀ κ, mvS C i (decision P Fresh.field C i ⟨κ, false⟩).2 = C.shape i ∧
      (decision P Fresh.field C i ⟨κ, false⟩).1.getD (C.colour i) = C.colour i)
    (hpush : ∀ {R' : Fin 3 → ZMod 6 → Prop} {D : Config (P.extra + 1)}, Chain P p R' D →
      D.shape k = ⟨p k, some (p j)⟩ → D.shape j = ⟨p j, some (p i)⟩ → (D.shape i).tail = none →
      (Many fun ρ => R' j ρ ∧ R' k (ρ - 3)) → (∃ ρ, R' i ρ) → D.colour j ≠ 0) :
    Moves P p A C i j k := by
  have hp := all_inj ht
  have b10 : ∀ m, Fresh.Box 10 (p m) := fun m => (hb m).mono (by norm_num)
  have nji : Nb (p j) (p i) := ((h.inv j).2.2 (p i) (by rw [sj])).1
  have nik : ¬ Nb (p i) (p k) := by
    obtain ⟨-, H | H | H⟩ := trip_all ht hij hik hjk
    · exact H.2.2
    · exact absurd nk.symm H.2.2
    · exact absurd nji.symm H.2.2
  obtain ⟨σ, hσ⟩ := hne
  -- the rotations `x` of `i` and `z` of `k`
  let rot : ZMod 6 → ZMod 6 → Fin 3 → ZMod 6 := fun x z m => if m = i then x else if m = k then z else σ
  have ri : ∀ x z, rot x z i = x := fun x z => ite_eq_left rfl
  have rk : ∀ x z, rot x z k = z := fun x z => (ite_eq_right hik.symm).trans (ite_eq_left rfl)
  have rj : ∀ x z, rot x z j = σ := fun x z => (ite_eq_right hij.symm).trans (ite_eq_right hjk)
  have acts : ∀ ρ, Frees P p C k ρ ∨ (∃ b, Next P C k (p j) b ρ) ∨ Drops P C k ρ := by
    intro ρ
    have al : Alters P C k ρ := by
      by_contra hk
      refine h.no_stop hS ht hb (ρ := rot 0 ρ) (fun m => ?_) fun m => ?_
      · rcases three hij hik hjk m with rfl | rfl | rfl
        exacts [Ri _, by rw [rj]; exact hA _ hσ, Rk _]
      · rcases three hij hik hjk m with rfl | rfl | rfl
        · unfold Alters; rw [not_or, not_not, not_not]; exact hi _
        · exact h.waits (n := i) sj _
        · rw [rk]; exact hk
    by_cases hs : mvS C k (decision P Fresh.field C k ⟨ρ, false⟩).2 = C.shape k
    · refine Or.inr (Or.inr ?_)
      have hc := al.resolve_left (not_not.2 hs)
      unfold Drops
      refine Prod.ext ?_ ?_
      · cases hd : (decision P Fresh.field C k ⟨ρ, false⟩).1 with
        | none => rw [hd] at hc; exact absurd rfl hc
        | some b => rw [hd] at hc; exact congrArg some (two 0 _ b ck.symm hc)
      · cases hd : (decision P Fresh.field C k ⟨ρ, false⟩).2 with
        | stay => rfl
        | toward y =>
          exfalso
          rw [hd] at hs
          have hy := toward_next hd
          have hu := third_unused hp hij hik hjk sj si sk y
          rw [← (h.inv k).2.1] at hu
          have : mvS C k (.toward y) = ⟨(C.shape k).head, some y⟩ := by
            unfold mvS; rw [sk]; exact ite_eq_left ⟨hy, hu⟩
          rw [this] at hs
          have := congrArg (fun z : Silbot.Shape => z.tail) hs
          rw [sk] at this
          exact nomatch this
    · rcases third_cases h hij hik hjk sk nik hs with H | H
      exacts [Or.inl H, Or.inr (Or.inl H)]
  have push : ∀ b, ¬ Many fun ρ => Next P C k (p j) b ρ ∧ A (ρ - 3) := fun b hM =>
    no_shove h hp hij hik hjk sj si sk cj nk ⟨0, Ri 0⟩ hpush b (hM.mono fun ρ hρ => ⟨⟨Rk ρ, hρ.1⟩, hA _ hρ.2⟩)
  -- the third particle has taken colour 0
  let R1 : Fin 3 → ZMod 6 → Prop := fun m ρ => R m ρ ∧ (m = k → Drops P C k ρ)
  have H1 : Chain P p R1 (recoloured C k 0) := by
    have := (h.mono (R' := R1) fun m ρ hρ => hρ.1).act (m := k) (S := C.shape k) (c := 0) sk (h.inv k).2
      fun ρ hρ => by
        have e : decision P Fresh.field C k ⟨ρ, false⟩ = (some 0, .stay) := hρ.2 rfl
        rw [e]
        exact ⟨by unfold mvS; rw [sk], rfl⟩
    rw [Function.update_eq_self] at this
    exact this
  have R1i : ∀ κ, R1 i κ := fun κ => ⟨Ri κ, fun e => absurd e hik⟩
  have R1j : ∀ κ, A κ → R1 j κ := fun κ hκ => ⟨hA κ hκ, fun e => absurd e hjk⟩
  have c1i : (recoloured C k 0).colour i = C.colour i := Function.update_of_ne hik _ _
  have c1j : (recoloured C k 0).colour j = 0 := (Function.update_of_ne hjk _ _).trans cj
  have c1k : (recoloured C k 0).colour k = 0 := Function.update_self ..
  have again : (Many fun ρ => Drops P C k ρ ∧ A (ρ - 3)) → ∀ κ : ZMod 6,
      mvS (recoloured C k 0) i (decision P Fresh.field (recoloured C k 0) i ⟨κ, false⟩).2 = C.shape i ∧
        (decision P Fresh.field (recoloured C k 0) i ⟨κ, false⟩).1.getD (C.colour i) ≠ C.colour i := by
    intro hM κ
    have hs : mvS (recoloured C k 0) i (decision P Fresh.field (recoloured C k 0) i ⟨κ, false⟩).2 =
        (recoloured C k 0).shape i := by
      refine pushed_rests H1 sj si nik fun y hy => ?_
      exact equal_blocks hP hS H1 ht hb hij hik hjk sj si sk (c1j.trans c1k.symm)
        ((many_swap hM).mono fun ρ hρ => ⟨R1j _ hρ.1, Rk _, fun _ => hρ.2⟩) ⟨κ, R1i κ, hy⟩
    refine ⟨hs, fun hc => ?_⟩
    obtain ⟨z, -, -, -, ⟨hz, -⟩, -⟩ := id hM
    refine H1.no_stop hS ht hb (ρ := rot κ z) (fun m => ?_) fun m => ?_
    · rcases three hij hik hjk m with rfl | rfl | rfl
      exacts [R1i _, by rw [rj]; exact R1j _ hσ, ⟨Rk _, fun _ => by rw [rk]; exact hz⟩]
    · rcases three hij hik hjk m with rfl | rfl | rfl
      · unfold Alters
        rw [ri, not_or, not_not, not_not, c1i]
        exact ⟨hs, hc⟩
      · exact H1.waits (n := i) sj _
      · have e : decision P Fresh.field (recoloured C m 0) m ⟨z, false⟩ = (some 0, .stay) :=
          (h.own hp b10 m 0 z).trans hz
        unfold Alters
        rw [rk, e, not_or, not_not, not_not, c1k]
        exact ⟨by unfold mvS; rw [show ((recoloured C m 0).shape m).tail = none from sk], rfl⟩
  -- and then the pushed particle has taken the other colour
  have H2 : (Many fun ρ => Drops P C k ρ ∧ A (ρ - 3)) → ∀ a', a' ≠ C.colour i →
      Chain P p R1 (twice C i k a') := by
    intro hM a' ha
    have := H1.act (m := i) (S := C.shape i) (c := a') si (h.inv i).2 fun κ _ => by
      obtain ⟨e1, e2⟩ := again hM κ
      exact ⟨e1, by rw [c1i]; exact two _ _ _ ha e2⟩
    change Chain P p R1 ⟨Function.update C.shape i (C.shape i), _, _⟩ at this
    rw [Function.update_eq_self] at this
    exact this
  refine ⟨acts, push, again, fun hM a' ha ρ hρ => ?_, fun a' ha b hM => ?_⟩
  · have h2 := H2 hM a' ha
    refine third_cases h2 hij hik hjk sk nik fun hs => ?_
    refine colours_only hS H1 ht hb (ρ := rot 0 ρ) (Q := fun col => col j = 0) (fun m => ?_) c1j
      fun col hcol m => ?_
    · rcases three hij hik hjk m with rfl | rfl | rfl
      exacts [R1i _, by rw [rj]; exact R1j _ hσ, ⟨Rk _, fun _ => by rw [rk]; exact hρ⟩]
    · change mvS C m (decision P Fresh.field ⟨C.shape, col, C.alive⟩ m ⟨rot 0 ρ m, false⟩).2 = C.shape m ∧
        ∀ col' : Fin 3 → Fin (P.extra + 1), col' j = 0 → Function.update col' m
          ((decision P Fresh.field ⟨C.shape, col, C.alive⟩ m ⟨rot 0 ρ m, false⟩).1.getD (col' m)) j = 0
      have keep : m ≠ j → ∀ (o : Option (Fin (P.extra + 1))) (col' : Fin 3 → Fin (P.extra + 1)), col' j = 0 →
          Function.update col' m (o.getD (col' m)) j = 0 := fun hm o col' hc => by
        rw [Function.update_of_ne hm.symm]; exact hc
      rcases three hij hik hjk m with rfl | rfl | rfl
      · refine ⟨?_, fun col' hc => keep hij _ col' hc⟩
        by_cases hk : col k = 0
        · have e : col = Function.update (recoloured C k 0).colour m (col m) := by
            funext n
            rcases three hij hik hjk n with rfl | rfl | rfl
            · rw [Function.update_self]
            · rw [Function.update_of_ne hij.symm, c1j, hcol]
            · rw [Function.update_of_ne hik.symm, c1k, hk]
          have := H1.own hp b10 m (col m) (rot 0 ρ m)
          rw [← e] at this
          change decision P Fresh.field ⟨C.shape, col, C.alive⟩ m _ = _ at this
          rw [this]
          exact (again hM _).1
        · have e : col = Function.update C.colour m (col m) := by
            funext n
            rcases three hij hik hjk n with rfl | rfl | rfl
            · rw [Function.update_self]
            · rw [Function.update_of_ne hij.symm, cj, hcol]
            · rw [Function.update_of_ne hik.symm]; exact two _ 0 _ ck hk
          have := h.own hp b10 m (col m) (rot 0 ρ m)
          rw [← e] at this
          rw [this]
          exact (hi _).1
      · have e : decision P Fresh.field ⟨C.shape, col, C.alive⟩ m ⟨rot 0 ρ m, false⟩ = (none, .stay) :=
          committed (v := p i) (by change (C.shape m).tail = _; rw [sj])
        rw [e]
        refine ⟨?_, fun col' hc => by rw [Function.update_self]; exact hc⟩
        have := h.waits (m := m) (n := i) sj 0
        unfold Alters at this
        rw [committed (v := p i) (by rw [sj]), not_or, not_not, not_not] at this
        exact this.1
      · refine ⟨?_, fun col' hc => keep hjk.symm _ col' hc⟩
        rw [rk]
        by_cases hk : col i = C.colour i
        · have e : col = Function.update C.colour m (col m) := by
            funext n
            rcases three hij hik hjk n with rfl | rfl | rfl
            · rw [Function.update_of_ne hik, hk]
            · rw [Function.update_of_ne hjk, cj, hcol]
            · rw [Function.update_self]
          have := h.own hp b10 m (col m) ρ
          rw [← e] at this
          rw [this, show decision P Fresh.field C m ⟨ρ, false⟩ = (some 0, .stay) from hρ]
          unfold mvS; rw [sk]
        · have e : col = Function.update (twice C i m a').colour m (col m) := by
            funext n
            rcases three hij hik hjk n with rfl | rfl | rfl
            · rw [Function.update_of_ne hik]
              exact (two _ _ _ ha hk).trans (Function.update_self (β := fun _ => Fin (P.extra + 1)) n a' _).symm
            · rw [Function.update_of_ne hjk]
              exact hcol.trans (c1j.symm.trans
                (Function.update_of_ne (β := fun _ => Fin (P.extra + 1)) hij.symm a' _).symm)
            · rw [Function.update_self]
          have := h2.own hp b10 m (col m) ρ
          rw [← e] at this
          change decision P Fresh.field ⟨C.shape, col, C.alive⟩ m _ = _ at this
          rw [this]
          exact hs
  · have h2 := H2 (hM.mono fun ρ hρ => ⟨hρ.1.1, hρ.2⟩) a' ha
    have c2j : (twice C i k a').colour j = 0 := (Function.update_of_ne hij.symm _ _).trans c1j
    exact no_shove h2 hp hij hik hjk sj si sk c2j nk ⟨0, R1i 0⟩ hpush b
      (hM.mono fun ρ hρ => ⟨⟨⟨Rk ρ, fun _ => hρ.1.1⟩, hρ.1.2⟩, R1j _ hρ.2⟩)

end Third

/-- Two colours: whatever is not `b` is the other colour. -/
theorem other {P : Algo} (h2 : P.colours = 2) (a b d : Fin (P.extra + 1)) (ha : a ≠ b) (hd : d ≠ b) : d = a := by
  have he : P.extra = 1 := by unfold Algo.colours at h2; omega
  have := a.isLt
  have := b.isLt
  have := d.isLt
  have := Fin.val_ne_of_ne ha
  have := Fin.val_ne_of_ne hd
  exact Fin.ext (by omega)

end TwoColourThirdMoves

section Results
open TwoColourMarkedPush TwoColourBothMarked TwoColourBentOpen TwoColourSearching TwoColourSecondOpen
open TwoColourTwoPushes TwoColourThirdActs TwoColourThirdMoves
open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourOpens TwoColourFixedTarget
variable (P : Algo) (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
  {c : Fin (P.extra + 1)} {x r : Node} {f : ZMod 6}

include hP hS

/-- **Item (3), the end on `r` is the third particle.** Two colours. The middle pushed the end on the origin and
kept colour 0 (rotations `A`), and that end only changed its colour, to `a`, in every rotation. Then `Moves` names
the actions that are left for the end on `r`, by rotation. If the end on `r` takes 0
in three rotations opposed to `A`, this is not final (item (2)): the end on the origin recolours again, and then the end
on `r` leaves its shape. -/
theorem twoColourThirdMoves_origin (h2 : P.colours = 2) (h3 : Marks P (-1, 0) (1, 0) c) (hc : c ≠ 0)
    (hx : (decision P Fresh.field (team P (-1, 0) (1, 0) c) 0 ⟨f, false⟩).2 = .toward x) (h0 : x ≠ (0, 0))
    (hr : Far r) (hm : Marks P r (1, 0) c)
    (hm2 : ∀ ρ : ZMod 6, decision P Fresh.field (team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay))
    {A : ZMod 6 → Prop} (hA : ∀ ρ, A ρ → Pushes P r ![c, c, 0] 2 1 0 ρ) (hne : ∃ ρ, A ρ)
    {a : Fin (P.extra + 1)}
    (hi : ∀ ρ, mvS (shoved P r ![c, c, 0] 2 1 0) 1
        (decision P Fresh.field (shoved P r ![c, c, 0] 2 1 0) 1 ⟨ρ, false⟩).2 =
          (shoved P r ![c, c, 0] 2 1 0).shape 1 ∧
      (decision P Fresh.field (shoved P r ![c, c, 0] 2 1 0) 1 ⟨ρ, false⟩).1.getD
        ((shoved P r ![c, c, 0] 2 1 0).colour 1) = a) :
    Moves P (trio r (1, 0)) A (recoloured (shoved P r ![c, c, 0] 2 1 0) 1 a) 1 2 0 := by
  have H0 := Chain.hist (hist_shoved (runs_both hm hm2) (i := 1) (j := 2) (by decide)
    (show Nb (1, 0) (0, 0) by decide) hA)
  have H1 : Chain P (trio r (1, 0)) (But 2 A) (recoloured (shoved P r ![c, c, 0] 2 1 0) 1 a) := by
    have := H0.act (m := 1) (S := (shoved P r ![c, c, 0] 2 1 0).shape 1) (c := a) rfl (H0.inv 1).2
      fun ρ _ => hi ρ
    rw [Function.update_eq_self] at this
    exact this
  have two := other h2
  have cc : ∀ d : Fin (P.extra + 1), d = 0 ∨ d = c := fun d => or_iff_not_imp_left.2 (two c 0 d hc)
  refine third_moves hP hS H1 (far_trip hr) (far_box hr) (i := 1) (j := 2) (k := 0) (by decide) (by decide)
    (by decide) rfl rfl rfl (far_nb hr).symm (but_ne (by decide)) (but_ne (by decide))
    (fun ρ hρ _ => hρ) hne rfl two hc (fun κ => ?_) fun {R' D} HD s0 s2 s1 hM hR e => ?_
  · have own := H0.own (all_inj (far_trip hr)) (fun m => (far_box hr m).mono (by norm_num)) 1 a κ
    change decision P Fresh.field (recoloured (shoved P r ![c, c, 0] 2 1 0) 1 a) 1 _ = _ at own
    obtain ⟨e1, e2⟩ := hi κ
    rw [own]
    refine ⟨e1, ?_⟩
    have ca : (recoloured (shoved P r ![c, c, 0] 2 1 0) 1 a).colour 1 = a 
      := by simp [recoloured]
    rw [ca]
    cases hd : (decision P Fresh.field (shoved P r ![c, c, 0] 2 1 0) 1 ⟨κ, false⟩).1 with
    | none => rfl
    | some b => rw [hd] at e2; exact e2
  · exact hc ((chain_back hP hS (runs_one Every h3) ⟨f, trivial, hx⟩ h0 hr HD s0 s2 s1 hM hR (cc _)
      (cc _)).2.1.symm.trans e)

/-- **Item (3), the end on the origin is the third particle.** The same with the two ends exchanged: the middle
pushed the end on `r` and kept colour 0, and that end only changed its colour, to `a`. Two colours. -/
theorem twoColourThirdMoves_far (h2 : P.colours = 2) (h3 : Marks P (-1, 0) (1, 0) c) (hc : c ≠ 0)
    (hx : (decision P Fresh.field (team P (-1, 0) (1, 0) c) 0 ⟨f, false⟩).2 = .toward x) (h0 : x ≠ (0, 0))
    (hr : Far r) (hm : Marks P r (1, 0) c)
    (hm2 : ∀ ρ : ZMod 6, decision P Fresh.field (team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay))
    {A : ZMod 6 → Prop} (hA : ∀ ρ, A ρ → Pushes P r ![c, c, 0] 2 0 0 ρ) (hne : ∃ ρ, A ρ)
    {a : Fin (P.extra + 1)}
    (hi : ∀ ρ, mvS (shoved P r ![c, c, 0] 2 0 0) 0
        (decision P Fresh.field (shoved P r ![c, c, 0] 2 0 0) 0 ⟨ρ, false⟩).2 =
          (shoved P r ![c, c, 0] 2 0 0).shape 0 ∧
      (decision P Fresh.field (shoved P r ![c, c, 0] 2 0 0) 0 ⟨ρ, false⟩).1.getD
        ((shoved P r ![c, c, 0] 2 0 0).colour 0) = a) :
    Moves P (trio r (1, 0)) A (recoloured (shoved P r ![c, c, 0] 2 0 0) 0 a) 0 2 1 := by
  have H0 := Chain.hist (hist_shoved (runs_both hm hm2) (i := 0) (j := 2) (by decide) (far_nb hr) hA)
  have H1 : Chain P (trio r (1, 0)) (But 2 A) (recoloured (shoved P r ![c, c, 0] 2 0 0) 0 a) := by
    have := H0.act (m := 0) (S := (shoved P r ![c, c, 0] 2 0 0).shape 0) (c := a) rfl (H0.inv 0).2
      fun ρ _ => hi ρ
    rw [Function.update_eq_self] at this
    exact this
  have two := other h2
  have cc : ∀ d : Fin (P.extra + 1), d = 0 ∨ d = c := fun d => or_iff_not_imp_left.2 (two c 0 d hc)
  refine third_moves hP hS H1 (far_trip hr) (far_box hr) (i := 0) (j := 2) (k := 1) (by decide) (by decide)
    (by decide) rfl rfl rfl (show Nb (0, 0) (1, 0) by decide) (but_ne (by decide))
    (but_ne (by decide)) (fun ρ hρ _ => hρ) hne rfl two hc
    (fun κ => ?_) fun {R' D} HD s1 s2 s0 hM hR e => ?_
  · have own := H0.own (all_inj (far_trip hr)) (fun m => (far_box hr m).mono (by norm_num)) 0 a κ
    change decision P Fresh.field (recoloured (shoved P r ![c, c, 0] 2 0 0) 0 a) 0 _ = _ at own
    obtain ⟨e1, e2⟩ := hi κ
    rw [own]
    refine ⟨e1, ?_⟩
    have ca : (recoloured (shoved P r ![c, c, 0] 2 0 0) 0 a).colour 0 = a 
      := by simp [recoloured]
    rw [ca]
    cases hd : (decision P Fresh.field (shoved P r ![c, c, 0] 2 0 0) 0 ⟨κ, false⟩).1 with
    | none => rfl
    | some b => rw [hd] at e2; exact e2
  · exact hc ((chain_front hP hS (runs_one Every h3) ⟨f, trivial, hx⟩ h0 hr HD s1 s2 s0 hM hR (cc _)
      (cc _)).2.1.symm.trans e)

end Results

end MobilityMatters.Survey.BlackHoleSearchAmoebots

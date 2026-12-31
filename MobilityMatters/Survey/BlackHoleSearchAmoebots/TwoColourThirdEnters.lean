module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourThirdMoves

@[expose] public section

/-!
# Two-colour stayers and the exact goal: after a push the third particle does not go far away

Hub task #7474 (continues #7468, #7463 and #7451). Model: `ParticleModel.lean`, unchanged, with its declared
restrictions (three particles, no Δ start, "exact" means that every survivor names the black hole), rotations
fixed for the run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1, Theorem 4 (p. 6); the rule that an expanded
particle contracts into its target as soon as that is free is on pp. 3-4 (PDF pages). *`P` solves* means: `P`
solves the exact goal on every admitted world. The start is `r, (0,0), (1,0)` with `Far r`: particle 0 (the end on
`r`), particle 1 (the end on the origin), the middle particle 2 on `(1,0)`.

Names of hypotheses (as in `TwoColourThirdMoves.lean`). `hP`: `OneSearches P`. `h2`: two colours. `h3`, `hx`, `h0`:
the straight start `(-1,0), (0,0), (1,0)` is opened by the middle with colour `c` and the end on `(-1,0)` enters the
free node `x ≠ (0,0)` in rotation `f`. `hc`: `c ≠ 0`. `hm`, `hm2`: the end on the origin, then the end on `r`, takes
`c`, in every rotation. `hA`: in the rotations `A` the middle pushes an end and keeps colour 0; `hne`: `A` is not
empty. `hi`: in every rotation that pushed end does not move and then has the colour `a` (`a` may be its old
colour). `C` is the configuration after that; the third particle is the other end. *Opposed* (to `A`): in three
rotations opposite to rotations of `A`. *Far*: free, and more than two hops from the pushed end.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY |
| Theorem 4 for stayers | `twoColourExact_left_stay` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| row `obligation_lb_DiLuna2026Proximity_exact_1` | - | NOT PROVED here: it needs `thm4` |
| item (1): the end on `r` does not enter a far node, at once or after both ends have recoloured; every `r`, both colours `a`: `Near` | `twoColourThirdEnters_origin` | PROVED (CONDITIONAL: `P` solves; `hP`; `h2`; `h3`, `hx`, `h0`, `hc`; `Far r`; `hm`, `hm2`; `hA`, `hne`; `hi`) |
| item (1), ends exchanged: the end on the origin | `twoColourThirdEnters_far` | PROVED (CONDITIONAL: as before) |
| item (1) for a third particle that decides alike in opposed rotations `B`: it enters one free node within two hops of the pushed end, at once or after both ends have recoloured | `TwoColourThirdEnters.Near.enters` | PROVED (CONDITIONAL: `Near` and `Moves`, so all hypotheses of the two theorems; `hM`: `B` is opposed; `h1`, `h2`: one decision in all rotations of `B`, in `C` and after both changes of colour) |
| item (1) if the middle pushes in all six rotations: in some rotation the third particle enters no far node at once | `TwoColourThirdEnters.Near.some_near` | PROVED (CONDITIONAL: `Near` with every rotation in `A`; `h2`) |
| not in the source: three particles that can be kept on known nodes for ever do not solve | `TwoColourThirdEnters.confined` | PROVED (CONDITIONAL: `P` solves; a set of configurations closed under some fair turns) |
| not in the source: two survivors out of sight of each other, one next to the hole and the other not | `TwoColourThirdEnters.apart_false` | PROVED (CONDITIONAL: `hP`; `P` solves the world) |
| item (2): the nodes within two hops of the pushed end | - | NOT EXCLUDED; searched only, see below |
| item (3): a third particle that takes 0 in fewer than three opposed rotations; a colour `a` that depends on the rotation | - | NOT PROVED (not attempted) |
| item (4): the end on `r` has entered `g x` after two pushes with the colours 0 and `c` | - | NOT PROVED (not attempted) |

`Near` says: (`first`) not in all rotations of an opposed set `B` does the third particle enter a far node at once
(the node may depend on the rotation), if a push that it would make after both ends have changed their colours has
one colour in `B`; (`later`) if "takes 0" is opposed, then after both have changed their colours it enters no far
node, in every single rotation in which it took 0. A third particle that enters a far node in fewer than three
opposed rotations is not excluded by `first`. **No survey row is proved here, and Theorem 4 is not refuted here.**
If no rule solves every admitted world, the theorems are vacuous; their content is that the rules outside their
conclusions fail.

## The argument

Let `i` be the pushed end, `j` the pusher (it waits), `k` the third particle, and let `k` enter the far node `y`.
1. *`i` stays (`quiet`).* Now `i` sees only `j`. If it entered a free node `z`, it could die there; `j` follows, and
   the survivors, on the node of `i` and on `y`, do not see each other. By `OneSearches` a lone particle stays, so
   both name the hole with the same path, but only one of them is next to it (`apart_false`).
2. *One hole (`names`).* So if `k` dies on any free node while `i` sees only `j`, then `i` names it from one and the
   same view. That node is `y`, whatever the colours are.
3. *`k` comes back (`away`).* On `y` it cannot rest (`confined`), and by 2 it enters no other free node.
4. *At once (`first_round`).* `k` comes back with the other colour, 0, or everything repeats. Seeing that, `i` stays,
   by the half-turn that exchanges `j` and `k` (`side_keeps`), and takes its other colour. Now `k` can only push
   `j`: by 2 its only free target is `y`, and then, as after a change of colour, the three go round for ever.
5. *The push (`first_false`).* `i` enters a free node, and `j` and `k` follow. With equal colours the half-turn
   makes the target a midpoint of neighbours; with the colours 0 and `c` these are the survivors of the straight
   start, whose target `x` is next to `(-1,0)` and so not next to the survivor of colour 0.
6. *After both have recoloured (`later_round`).* Then no push is left, and the three go round for ever.

## Search

The program of #7468 (two colours, rules that decide alike in all rotations, a lone particle stays, one activation
at a time), now with conflict-directed backjumping: `ownscratch/lane6/7474/v.cpp`, about 4 CPU-minutes. All starts
`r`, both ends, both `a`, all `x`, both colours after the entry. A limit is no exclusion.
* Up to one new node: all 560 cases with a far `y` are contradictory (none at a limit), and all 640 cases with `y`
  within two hops pass. The theorems exclude
  the far `y` also for rules whose decisions depend on the rotation, as stated above.
* Up to two new nodes, `y` entered at once, limit 0.6 s: with `y` next to the pushed end 77 of 80 cases pass; with
  `y` at two hops 94 of 240 pass, all with `x = (-1,1)` or `(0,-1)`; the others reach the limit.
That a passing rule solves is not claimed, and nothing in the proofs rests on the search.
Import closure: 60 files (budget 70), by `scripts/check_closure.py`.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace TwoColourThirdEnters

open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourOpens TwoColourSearching
open TwoColourFixedTarget TwoColourBentOpen TwoColourSecondOpen TwoColourBothMarked TwoColourMarkedPush
open TwoColourTwoPushes TwoColourThirdActs TwoColourThirdMoves

/-! ## One particle after the other, in any order -/

section Series
variable {P : Algo} {w : World} {o : Fin 3 → LocalOrientation} {C : Config (P.extra + 1)}

/-- Particle `m` looks and moves at once; a destroyed particle does nothing. -/
def tn (P : Algo) (w : World) (o : Fin 3 → LocalOrientation) (C : Config (P.extra + 1)) (m : Fin 3) :
    Config (P.extra + 1) :=
  if C.alive m = true then actS C w.hole m (decision P w.area C m (o m)) else C

/-- The configurations when the particles `f 0, f 1, …` take their turns one after the other. -/
def ser (P : Algo) (w : World) (o : Fin 3 → LocalOrientation) (C : Config (P.extra + 1)) (f : ℕ → Fin 3) :
    ℕ → Config (P.extra + 1)
  | 0 => C
  | n + 1 => tn P w o (ser P w o C f n) (f n)

/-- The events of the order `f`: every turn is a look and a move. -/
def turns (f : ℕ → Fin 3) (n : ℕ) : Silbot.Event (Fin 3) :=
  if n % 2 = 0 then .look (f (n / 2)) else .move (f (n / 2))

theorem turns_even (f : ℕ → Fin 3) (n : ℕ) : turns f (2 * n) = .look (f n) := by
  unfold turns
  rw [ite_eq_left (by omega), show 2 * n / 2 = n by omega]

theorem turns_odd (f : ℕ → Fin 3) (n : ℕ) : turns f (2 * n + 1) = .move (f n) := by
  unfold turns
  rw [ite_eq_right (by omega), show (2 * n + 1) / 2 = n by omega]

theorem go_half {D : Config (P.extra + 1)} {f : ℕ → Fin 3} {s : State (P.extra + 1)} {n : ℕ}
    (h : go P w o (turns f) s (2 * n) = ⟨D, fun _ => none⟩) :
    go P w o (turns f) s (2 * n + 1) = ⟨D, if D.alive (f n) = true then
      Function.update (fun _ => none) (f n) (some (decision P w.area D (f n) (o (f n)))) else fun _ => none⟩ := by
  rw [go, h, turns_even]
  simp only [stepS, and_true]
  split_ifs <;> rfl

theorem ser_go (f : ℕ → Fin 3) (n : ℕ) :
    go P w o (turns f) ⟨C, fun _ => none⟩ (2 * n) = ⟨ser P w o C f n, fun _ => none⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, go, go_half ih, turns_odd]
    simp only [stepS, ser, tn]
    by_cases h : (ser P w o C f n).alive (f n) = true
    · simp only [h, ↓reduceIte, Function.update_self, Function.update_idem, State.mk.injEq, true_and]
      funext x; by_cases hx : x = f n <;> simp [hx]
    · simp only [h, ↓reduceIte, Bool.false_eq_true]

theorem ser_plays {f : ℕ → Fin 3} (hf : ∀ x t, ∃ u ≥ t, f u = x) :
    Plays P w o ⟨C, fun _ => none⟩ (turns f) := by
  refine ⟨fun n x hx => ?_, fun x t => ?_⟩
  · obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * m ∨ n = 2 * m + 1 := ⟨n / 2, by omega⟩
    · rw [ser_go, turns_even]; exact ⟨fun _ => rfl, nofun⟩
    · rw [go_half (ser_go f m)] at hx ⊢
      rw [turns_odd]
      refine ⟨nofun, fun he => ?_⟩
      obtain rfl := Silbot.Event.move.inj he
      simp only at hx
      simp [hx]
  · obtain ⟨u, hu, rfl⟩ := hf x t
    exact ⟨⟨2 * u, by omega, turns_even f u⟩, 2 * u + 1, by omega, turns_odd f u⟩

/-- In every fair order of turns the survivors name the hole from some time on. -/
theorem settles (hS : Solves .exact P w) (ho : CommonChirality o) (hr : Reached P w o ⟨C, fun _ => none⟩)
    {f : ℕ → Fin 3} (hf : ∀ x t, ∃ u ≥ t, f u = x) : ∃ T, ∀ n ≥ T, ∀ x, (ser P w o C f n).alive x = true →
      candidates P w.area (ser P w o C f n) x (o x) = {w.hole} := by
  have hp := ser_plays (P := P) (w := w) (o := o) (C := C) hf
  obtain ⟨T, hT⟩ := (hr.good hS ho) _ hp.1 hp.2
  refine ⟨T, fun n hn x hx => ?_⟩
  have := (hT (2 * n) (by omega)).2 x
  rw [ser_go] at this
  exact this hx

/-- The order `0, 1, 2, 0, 1, 2, …`. -/
def round3 (n : ℕ) : Fin 3 := ⟨n % 3, Nat.mod_lt _ (by decide)⟩

theorem round3_fair (x : Fin 3) (t : ℕ) : ∃ u ≥ t, round3 u = x :=
  ⟨3 * t + x, by omega, Fin.ext (by have := x.isLt; simp only [round3]; omega)⟩

end Series

/-! ## Walks between known nodes -/

section Walks
variable {P : Algo} {ρ : Fin 3 → ZMod 6} {V : Node → Prop} {C D E : Config (P.extra + 1)}

/-- Particle `m` takes its turn in `C`, far from the boundary and the hole, stands on a node of `V` after it, and
the configuration is then `D`. -/
def Step (P : Algo) (ρ : Fin 3 → ZMod 6) (V : Node → Prop) (C : Config (P.extra + 1)) (m : Fin 3)
    (D : Config (P.extra + 1)) : Prop :=
  C.alive m = true ∧ V (mvS C m (decision P Fresh.field C m ⟨ρ m, false⟩).2).head ∧
    D = ⟨Function.update C.shape m (mvS C m (decision P Fresh.field C m ⟨ρ m, false⟩).2),
      Function.update C.colour m ((decision P Fresh.field C m ⟨ρ m, false⟩).1.getD (C.colour m)), C.alive⟩

/-- Several turns, in the order of the list. -/
inductive Walk (P : Algo) (ρ : Fin 3 → ZMod 6) (V : Node → Prop) : Config (P.extra + 1) → List (Fin 3) →
    Config (P.extra + 1) → Prop
  | nil (C : Config (P.extra + 1)) : Walk P ρ V C [] C
  | cons {C D E : Config (P.extra + 1)} {m : Fin 3} {W : List (Fin 3)} : Step P ρ V C m D → Walk P ρ V D W E →
      Walk P ρ V C (m :: W) E

theorem Step.one {m : Fin 3} (h : Step P ρ V C m D) : Walk P ρ V C [m] D := .cons h (.nil _)

theorem Walk.append {W W' : List (Fin 3)} (h : Walk P ρ V C W D) (h' : Walk P ρ V D W' E) :
    Walk P ρ V C (W ++ W') E := by
  induction h with
  | nil => exact h'
  | cons h1 _ ih => exact .cons h1 (ih h')

/-- The configuration is reached from the start `p` for the hole `b`, and nothing is pending. -/
def At (P : Algo) (p : Fin 3 → Node) (ρ : Fin 3 → ZMod 6) (b : Node) (C : Config (P.extra + 1)) : Prop :=
  Reached P (spotAt p b) (fun m => ⟨ρ m, false⟩) ⟨C, fun _ => none⟩

variable {p : Fin 3 → Node} {b : Node}

theorem Step.tn {m : Fin 3} (h : Step P ρ V C m D) (hb : ¬ V b) :
    tn P (spotAt p b) (fun m => ⟨ρ m, false⟩) C m = D := by
  obtain ⟨h1, h2, h3⟩ := h
  have hh : (mvS C m (decision P Fresh.field C m ⟨ρ m, false⟩).2).head ≠ b := fun he => hb (he ▸ h2)
  unfold TwoColourThirdEnters.tn
  rw [ite_eq_left h1, h3]
  have al : Function.update C.alive m
      (decide ((mvS C m (decision P Fresh.field C m ⟨ρ m, false⟩).2).head ≠ b)) = C.alive := by
    simp only [ne_eq, hh, not_false_eq_true, decide_true]
    rw [← h1, Function.update_eq_self]
  exact congrArg (fun z => (⟨_, _, z⟩ : Config (P.extra + 1))) al

theorem Step.at {m : Fin 3} (h : Step P ρ V C m D) (hb : ¬ V b) (hr : At P p ρ b C) : At P p ρ b D := by
  have := one_act hr h.1
  rw [← h.tn (p := p) hb]
  unfold TwoColourThirdEnters.tn
  rw [ite_eq_left h.1]
  exact this

theorem Walk.at {W : List (Fin 3)} (h : Walk P ρ V C W D) (hb : ¬ V b) (hr : At P p ρ b C) : At P p ρ b D := by
  induction h with
  | nil => exact hr
  | cons h1 _ ih => exact ih (h1.at hb hr)

/-- **The three cannot be kept on known nodes.** If from every configuration in `T` some turns, one of every
particle at least, lead back to `T` and use only nodes of `V`, then no configuration of `T` is reached for two
holes outside `V`: the runs would be the same, but the names must differ. -/
theorem confined (hS : ∀ w : World, w.Admitted → Solves .exact P w) {b b' : Node} (hne : b ≠ b')
    (hb : ¬ V b) (hb' : ¬ V b') (hw : (spotAt p b).Admitted) (hw' : (spotAt p b').Admitted)
    {T : Config (P.extra + 1) → Prop} (hT : ∀ C, T C → ∃ W D, Walk P ρ V C W D ∧ (∀ m, m ∈ W) ∧ T D)
    (hC : T C) (r : At P p ρ b C) (r' : At P p ρ b' C) (ha : C.alive 0 = true) : False := by
  let σ := {q : Config (P.extra + 1) × List (Fin 3) // q.2 ≠ [] ∧ ∃ D, Walk P ρ V q.1 q.2 D ∧ T D}
  have start : ∀ C, T C → ∃ q : σ, q.1.1 = C ∧ ∀ m, m ∈ q.1.2 := by
    intro C hC
    obtain ⟨W, D, h1, h2, h3⟩ := hT C hC
    exact ⟨⟨(C, W), (fun h => by have := h2 0; rw [show W = [] from h] at this; exact absurd this List.not_mem_nil),
      D, h1, h3⟩, rfl, h2⟩
  have nxt : ∀ q : σ, ∃ q' : σ, ∃ a l, q.1.2 = a :: l ∧ Step P ρ V q.1.1 a q'.1.1 ∧
      (q'.1.2 = l ∨ l = [] ∧ ∀ m, m ∈ q'.1.2) := by
    rintro ⟨⟨C, W⟩, h1, D, h2, h3⟩
    cases h2 with
    | nil => exact absurd rfl h1
    | @cons _ E _ a l s1 s2 =>
      by_cases hl : l = []
      · subst hl
        cases s2
        obtain ⟨q, e, hq⟩ := start D h3
        exact ⟨q, a, [], rfl, by rw [e]; exact s1, Or.inr ⟨rfl, hq⟩⟩
      · exact ⟨⟨(E, l), hl, D, s2, h3⟩, a, l, rfl, s1, Or.inl rfl⟩
  choose next hd tl h1 h2 h3 using nxt
  obtain ⟨q0, e0, -⟩ := start C hC
  let seq : ℕ → σ := fun n => next^[n] q0
  have sq : ∀ n, seq (n + 1) = next (seq n) := fun n => Function.iterate_succ_apply' next n q0
  let f : ℕ → Fin 3 := fun n => hd (seq n)
  have fA : ∀ (x : Fin 3) (L : List (Fin 3)) t, (seq t).1.2 = L → x ∈ L → ∃ u ≥ t, f u = x := by
    intro x L
    induction L with
    | nil => intro t _ hx; exact nomatch hx
    | cons a l ih =>
      intro t ht hx
      have e := (h1 (seq t)).symm.trans ht
      obtain ⟨ea, el⟩ := List.cons.inj e
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨t, le_rfl, ea⟩
      · have : (seq (t + 1)).1.2 = l := by
          rw [sq]
          rcases h3 (seq t) with h | ⟨h, -⟩
          · rw [h, el]
          · rw [el] at h; subst h; exact nomatch hx
        obtain ⟨u, hu, hf⟩ := ih (t + 1) this hx
        exact ⟨u, by omega, hf⟩
  have fB : ∀ (L : List (Fin 3)) t, (seq t).1.2 = L → ∃ u ≥ t, ∀ m, m ∈ (seq u).1.2 := by
    intro L
    induction L with
    | nil => intro t ht; exact absurd ht (seq t).2.1
    | cons a l ih =>
      intro t ht
      have e := (h1 (seq t)).symm.trans ht
      obtain ⟨ea, el⟩ := List.cons.inj e
      rcases h3 (seq t) with h | ⟨-, h⟩
      · obtain ⟨u, hu, hf⟩ := ih (t + 1) (by rw [sq, h, el])
        exact ⟨u, by omega, hf⟩
      · exact ⟨t + 1, by omega, by rw [sq]; exact h⟩
  have fair : ∀ x t, ∃ u ≥ t, f u = x := by
    intro x t
    obtain ⟨u, hu, hf⟩ := fB _ t rfl
    obtain ⟨v, hv, hg⟩ := fA x _ u rfl (hf x)
    exact ⟨v, by omega, hg⟩
  have run : ∀ c, ¬ V c → ∀ n, ser P (spotAt p c) (fun m => ⟨ρ m, false⟩) C f n = (seq n).1.1 := by
    intro c hc n
    induction n with
    | zero => exact e0.symm
    | succ n ih => rw [ser, ih, sq]; exact (h2 (seq n)).tn hc
  have al : ∀ n, (seq n).1.1.alive 0 = true := by
    intro n
    induction n with
    | zero => exact (congrArg (fun D => D.alive 0) e0).trans ha
    | succ n ih => rw [sq, (h2 (seq n)).2.2]; exact ih
  obtain ⟨t, ht⟩ := settles (hS _ hw) (fun _ => rfl) r fair
  obtain ⟨t', ht'⟩ := settles (hS _ hw') (fun _ => rfl) r' fair
  have e1 := ht (max t t') (le_max_left _ _) 0
  have e2 := ht' (max t t') (le_max_right _ _) 0
  rw [run b hb] at e1
  rw [run b' hb'] at e2
  exact hne (Finset.singleton_injective ((e1 (al _)).symm.trans (e2 (al _))))

end Walks

/-! ## What a particle does not see -/

section Sight
variable {c : ℕ}

/-- The view of particle `i` depends only on its own shape and on the particles within two hops. -/
theorem look_same {A : Area} {s s' : Config c} {i : Fin 3} (hi : s'.shape i = s.shape i)
    (h : ∀ m, m ≠ i → (s'.alive m = s.alive m ∧ s'.shape m = s.shape m ∧ s'.colour m = s.colour m) ∨
      ((s.alive m = true → ¬ InN2 (s.shape i).head (s.shape m).head) ∧
        (s'.alive m = true → ¬ InN2 (s.shape i).head (s'.shape m).head))) (o : LocalOrientation) :
    look A s' i o = look A s i o := by
  have key : ∀ x, (x ≠ (s.shape i).head → InN2 (s.shape i).head x) →
      cell A s' (s.shape i).head o x = cell A s (s.shape i).head o x := by
    intro x hx
    unfold cell
    by_cases h1 : A.Has x
    swap
    · simp only [h1, not_false_eq_true, ↓reduceIte]
    by_cases h2 : x = (s.shape i).head
    · simp only [h2, ↓reduceIte]
    simp only [h2, ↓reduceIte]
    have hx := hx h2
    have e : s'.at x = s.at x := by
      unfold Config.at
      congr 1
      funext m
      by_cases hm : m = i
      · subst hm
        rw [hi]
        have : ¬ (s.shape m).head = x := fun he => h2 he.symm
        simp only [this, decide_false, Bool.and_false]
      · rcases h m hm with ⟨e1, e2, -⟩ | ⟨e1, e2⟩
        · rw [e1, e2]
        · have n1 : ¬ (s.alive m = true ∧ (s.shape m).head = x) := fun ⟨u, v⟩ => e1 u (v ▸ hx)
          have n2 : ¬ (s'.alive m = true ∧ (s'.shape m).head = x) := fun ⟨u, v⟩ => e2 u (v ▸ hx)
          have b1 : (s.alive m && decide ((s.shape m).head = x)) = false := by
            rw [← Bool.not_eq_true, Bool.and_eq_true, decide_eq_true_eq]; exact n1
          have b2 : (s'.alive m && decide ((s'.shape m).head = x)) = false := by
            rw [← Bool.not_eq_true, Bool.and_eq_true, decide_eq_true_eq]; exact n2
          rw [b1, b2]
    rw [e]
    cases hs : s.at x with
    | none => rfl
    | some m =>
      have := List.find?_some hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      have hm : m ≠ i := by rintro rfl; exact h2 this.2.symm
      rcases h m hm with ⟨-, e2, e3⟩ | ⟨e1, -⟩
      · simp only [e2, e3]
      · exact absurd (this.2 ▸ hx) (e1 this.1)
  unfold look
  rw [hi]
  simp only [View.mk.injEq, and_true]
  exact ⟨funext fun d => key _ fun hx => ⟨hx, _, Or.inl rfl⟩,
    funext fun d => funext fun e => key _ fun hx => ⟨hx, _, Or.inr ⟨_, rfl⟩⟩⟩

theorem decision_same {P : Algo} {A : Area} {s s' : Config (P.extra + 1)} {i : Fin 3}
    (hi : s'.shape i = s.shape i)
    (h : ∀ m, m ≠ i → (s'.alive m = s.alive m ∧ s'.shape m = s.shape m ∧ s'.colour m = s.colour m) ∨
      ((s.alive m = true → ¬ InN2 (s.shape i).head (s.shape m).head) ∧
        (s'.alive m = true → ¬ InN2 (s.shape i).head (s'.shape m).head))) (o : LocalOrientation) :
    decision P A s' i o = decision P A s i o := by
  unfold decision
  rw [look_same hi h, hi]

/-- Paths in local labels turn with the rotation. -/
theorem disp_succ (k : ZMod 6) (l : List (ZMod 6)) :
    Fresh.disp (k + 1) l = (-(Fresh.disp k l).2, (Fresh.disp k l).1 + (Fresh.disp k l).2) := by
  have hd : ∀ k d, dirVec (k + 1 + d) = (-(dirVec (k + d)).2, (dirVec (k + d)).1 + (dirVec (k + d)).2) := by
    decide
  induction l with
  | nil => rfl
  | cons d l ih =>
    simp only [Fresh.disp, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, hd]
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

/-- A path that leads to a neighbour in one rotation leads to a neighbour in every rotation. -/
theorem disp_unit {a d : ZMod 6} {l : List (ZMod 6)} (h : Fresh.disp a l = dirVec d) (b : ZMod 6) :
    ∃ e, Fresh.disp b l = dirVec e := by
  have hd : ∀ d, dirVec (d + 1) = (-(dirVec d).2, (dirVec d).1 + (dirVec d).2) := by decide
  have H : ∀ n : ℕ, Fresh.disp (a + n) l = dirVec (d + n) := by
    intro n
    induction n with
    | zero => simpa using h
    | succ n ih => rw [Nat.cast_succ, ← add_assoc, disp_succ, ih, ← add_assoc, hd]
  have e : a + ((b - a).val : ZMod 6) = b := by rw [ZMod.natCast_zmod_val]; abel
  exact ⟨_, by rw [← e]; exact H _⟩

end Sight

/-! ## Two survivors that do not see each other -/

section Apart
variable {P : Algo} {w : World} {o : Fin 3 → LocalOrientation} {C : Config (P.extra + 1)} {i j k : Fin 3}
  {u v : Node}

/-- **Survivors out of sight.** Two contracted survivors that do not see each other, one of them next to the hole
and the other not: impossible. A lone particle that walks would make both search; one that stays names nodes at
one and the same distance. -/
theorem apart_false (hP : OneSearches P) (hS : Solves .exact P w) (hw : w.Admitted) (ho : CommonChirality o)
    (hr : Reached P w o ⟨C, fun _ => none⟩) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (ai : C.alive i = false)
    (aj : C.alive j = true) (ak : C.alive k = true) (sj : C.shape j = ⟨u, none⟩) (sk : C.shape k = ⟨v, none⟩)
    (cu : Clear w.area u) (cv : Clear w.area v) (uv : ¬ InN2 u v) (vu : ¬ InN2 v u)
    (hu : ∃ d, w.hole = u + dirVec d) (hv : ∀ d, w.hole ≠ v + dirVec d) : False := by
  have hu0 : u ≠ w.hole := by have := off_hole hw hr j aj; rwa [show (C.shape j).head = u by rw [sj]] at this
  have hv0 : v ≠ w.hole := by have := off_hole hw hr k ak; rwa [show (C.shape k).head = v by rw [sk]] at this
  have oj : o j = ⟨(o j).rot, false⟩ := by rw [← ho j]
  have ok : o k = ⟨(o k).rot, false⟩ := by rw [← ho k]
  -- the views, as long as both stand where they are
  have lj : ∀ D : Config (P.extra + 1), D.alive i = false → D.shape j = ⟨u, none⟩ → (D.shape k).head = v →
      look w.area D j (o j) = seesNobody _ := fun D di dj dk => by
    rw [oj]
    refine look_unseen (fun m hm hne => ?_) (by rw [dj]) (by rw [dj]; exact cu) _
    rcases three hij hik hjk m with rfl | rfl | rfl
    · rw [di] at hm; exact nomatch hm
    · exact absurd rfl hne
    · rw [dj, dk]; exact uv
  have lk : ∀ D : Config (P.extra + 1), D.alive i = false → D.shape k = ⟨v, none⟩ → (D.shape j).head = u →
      look w.area D k (o k) = seesNobody _ := fun D di dk dj => by
    rw [ok]
    refine look_unseen (fun m hm hne => ?_) (by rw [dk]) (by rw [dk]; exact cv) _
    rcases three hij hik hjk m with rfl | rfl | rfl
    · rw [di] at hm; exact nomatch hm
    · rw [dk, dj]; exact vu
    · exact absurd rfl hne
  rcases walks_or P with ⟨δ, hδ⟩ | hst
  · -- both expand
    let f : ℕ → Fin 3 := fun n => if n = 0 then j else if n = 1 then k else round3 n
    have ff : ∀ x t, ∃ u ≥ t, f u = x := fun x t => by
      obtain ⟨u, hu, e⟩ := round3_fair x (t + 2)
      exact ⟨u, by omega, by simp only [f]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact e⟩
    have dj : (decision P w.area C j (o j)).2 = .toward (u + dirVec ((o j).rot + δ)) := by
      unfold decision
      rw [ite_eq_left (by rw [sj]), lj C ai sj (by rw [sk]), hδ, sj, oj]
      simp only [resolve, LocalOrientation.toGlobal, Bool.false_eq_true, ↓reduceIte, cu.one]
    have mj : mvS C j (decision P w.area C j (o j)).2 = ⟨u, some (u + dirVec ((o j).rot + δ))⟩ := by
      rw [dj]
      unfold mvS
      rw [sj]
      refine ite_eq_left ⟨⟨_, rfl⟩, ?_⟩
      rintro ⟨m, hm, h⟩
      rcases three hij hik hjk m with rfl | rfl | rfl
      · rw [ai] at hm; exact nomatch hm
      · rw [sj] at h; rcases h with h | h <;> exact nomatch h.2
      · rw [sk] at h; rcases h with h | h <;> exact nomatch h.2
    have e1 : ser P w o C f 1 = actS C w.hole j (decision P w.area C j (o j)) := by
      change tn P w o C (f 0) = _
      unfold tn
      rw [show f 0 = j from rfl, ite_eq_left aj]
    generalize hD : ser P w o C f 1 = D at e1
    have Dj : D.shape j = ⟨u, some (u + dirVec ((o j).rot + δ))⟩ := by
      rw [e1]; simp only [actS, Function.update_self, mj]
    have Dk : D.shape k = ⟨v, none⟩ := by rw [e1]; simp only [actS, Function.update_of_ne hjk.symm, sk]
    have Di : D.alive i = false := by rw [e1]; simp only [actS, Function.update_of_ne hij, ai]
    have Ak : D.alive k = true := by rw [e1]; simp only [actS, Function.update_of_ne hjk.symm, ak]
    have dk : (decision P w.area D k (o k)).2 = .toward (v + dirVec ((o k).rot + δ)) := by
      unfold decision
      rw [ite_eq_left (by rw [Dk]), lk D Di Dk (by rw [Dj]), hδ, Dk, ok]
      simp only [resolve, LocalOrientation.toGlobal, Bool.false_eq_true, ↓reduceIte, cv.one]
    have huv : u ≠ v := fun he => by
      have := hr.sound hw.distinct ho
      exact hjk (this.apart j k aj ak (by rw [sj, sk]; exact he))
    have mk : mvS D k (decision P w.area D k (o k)).2 = ⟨v, some (v + dirVec ((o k).rot + δ))⟩ := by
      rw [dk]
      unfold mvS
      rw [Dk]
      refine ite_eq_left ⟨⟨_, rfl⟩, ?_⟩
      rintro ⟨m, hm, h⟩
      rcases three hij hik hjk m with rfl | rfl | rfl
      · rw [Di] at hm; exact nomatch hm
      · rw [Dj] at h
        rcases h with h | h
        · exact huv h.1
        · exact uv ⟨huv.symm, _, Or.inl (Option.some.inj h.2).symm⟩
      · rw [Dk] at h; rcases h with h | h <;> exact nomatch h.2
    have e2 : (ser P w o C f 2).shape k = ⟨v, some (v + dirVec ((o k).rot + δ))⟩ := by
      change (tn P w o (ser P w o C f 1) (f 1)).shape k = _
      unfold tn
      rw [hD, show f 1 = k from rfl, ite_eq_left Ak]
      simp only [actS, Function.update_self, mk]
    rcases hP w o _ j k i hw ho hr hjk hij.symm hik.symm aj ak ai (by rw [sj]) (by rw [sk]) (fun _ => rfl) _
      (ser_plays (C := C) ff) with H | H
    · have := H (2 * 1)
      rw [ser_go, hD] at this
      change D.shape j = C.shape j at this
      rw [Dj, sj] at this
      exact nomatch congrArg (fun S : Silbot.Shape => S.tail) this
    · have := H (2 * 2)
      rw [ser_go] at this
      change (ser P w o C f 2).shape k = C.shape k at this
      rw [e2, sk] at this
      exact nomatch congrArg (fun S : Silbot.Shape => S.tail) this
  · -- both stay
    have inv : ∀ n, (ser P w o C round3 n).alive = C.alive ∧ (ser P w o C round3 n).shape j = ⟨u, none⟩ ∧
        (ser P w o C round3 n).shape k = ⟨v, none⟩ := by
      intro n
      induction n with
      | zero => exact ⟨rfl, sj, sk⟩
      | succ n ih =>
        rw [ser]
        generalize ser P w o C round3 n = D at ih
        generalize round3 n = m
        obtain ⟨h1, h2, h3⟩ := ih
        have di : D.alive i = false := by rw [h1]; exact ai
        unfold tn
        rcases three hij hik hjk m with rfl | rfl | rfl
        · rw [di]; exact ⟨h1, h2, h3⟩
        · have e : mvS D m (decision P w.area D m (o m)).2 = ⟨u, none⟩ := by
            unfold decision
            rw [ite_eq_left (by rw [h2]), lj D di h2 (by rw [h3]), hst]
            simp only [resolve, mvS, h2]
          rw [ite_eq_left (by rw [h1]; exact aj)]
          refine ⟨?_, by simp only [actS, Function.update_self, e], by
            simp only [actS, Function.update_of_ne hjk.symm, h3]⟩
          simp only [actS, e, ne_eq, hu0, not_false_eq_true, decide_true]
          rw [h1, ← aj, Function.update_eq_self]
        · have e : mvS D m (decision P w.area D m (o m)).2 = ⟨v, none⟩ := by
            unfold decision
            rw [ite_eq_left (by rw [h3]), lk D di h3 (by rw [h2]), hst]
            simp only [resolve, mvS, h3]
          rw [ite_eq_left (by rw [h1]; exact ak)]
          refine ⟨?_, by simp only [actS, Function.update_of_ne hjk, h2], by
            simp only [actS, Function.update_self, e]⟩
          simp only [actS, e, ne_eq, hv0, not_false_eq_true, decide_true]
          rw [h1, ← ak, Function.update_eq_self]
    obtain ⟨T, hT⟩ := settles hS ho hr round3_fair
    obtain ⟨h1, h2, h3⟩ := inv T
    have cj := hT T le_rfl j (by rw [h1]; exact aj)
    have ck := hT T le_rfl k (by rw [h1]; exact ak)
    unfold candidates at cj ck
    rw [lj _ (by rw [h1]; exact ai) h2 (by rw [h3]), h2] at cj
    rw [lk _ (by rw [h1]; exact ai) h3 (by rw [h2]), h3] at ck
    obtain ⟨l, hl, e⟩ := Finset.mem_image.1 (by rw [cj]; exact Finset.mem_singleton_self _)
    have e' : walk (o k) v l = w.hole := by
      have := Finset.mem_image_of_mem (walk (o k) v) hl
      rw [ck] at this
      exact Finset.mem_singleton.1 this
    rw [oj, Fresh.walk_eq] at e
    rw [ok, Fresh.walk_eq] at e'
    obtain ⟨d, hd⟩ := hu
    obtain ⟨d', hd'⟩ := disp_unit (add_left_cancel (e.trans hd)) (o k).rot
    exact hv d' (by rw [← e', hd'])

end Apart

/-! ## A pushed end, the pusher, and a third particle on any node -/

section Frame
variable {n : ℕ} {p : Fin 3 → Node} {i j k : Fin 3}

/-- Particle `i` is contracted on `p i` with colour `a`, particle `j` has colour 0 and is expanded from `p j`
toward `p i`, and the third particle has the shape `S` and the colour `b`. -/
def F (p : Fin 3 → Node) (i j : Fin 3) (S : Silbot.Shape) (a b : Fin (n + 1)) : Config (n + 1) :=
  ⟨fun m => if m = i then ⟨p i, none⟩ else if m = j then ⟨p j, some (p i)⟩ else S,
    fun m => if m = i then a else if m = j then 0 else b, fun _ => true⟩

/-- The nodes of the start: `i`, `j`, `k` form a path with `j` in the middle, far from the boundary. -/
structure Geo (p : Fin 3 → Node) (i j k : Fin 3) : Prop where
  trip : Trip (p 0) (p 1) (p 2)
  box : ∀ m, Fresh.Box 6 (p m)
  ij : i ≠ j
  ik : i ≠ k
  jk : j ≠ k
  ji : Nb (p j) (p i)
  kj : Nb (p k) (p j)
  nik : ¬ Nb (p i) (p k)

/-- The node `y` is free, next to the third particle, and more than two hops from the pushed end. -/
structure Away (p : Fin 3 → Node) (i k : Fin 3) (y : Node) : Prop where
  free : ∀ m, p m ≠ y
  next : Nb (p k) y
  far : ¬ InN2 (p i) y

variable {S S' : Silbot.Shape} {a a' b b' : Fin (n + 1)}

theorem F_i : (F p i j S a b).shape i = ⟨p i, none⟩ := ite_eq_left rfl
theorem F_j (g : Geo p i j k) : (F p i j S a b).shape j = ⟨p j, some (p i)⟩ :=
  (ite_eq_right g.ij.symm).trans (ite_eq_left rfl)
theorem F_k (g : Geo p i j k) : (F p i j S a b).shape k = S :=
  (ite_eq_right g.ik.symm).trans (ite_eq_right g.jk.symm)
theorem G_i : (F p i j S a b).colour i = a := ite_eq_left rfl
theorem G_j (g : Geo p i j k) : (F p i j S a b).colour j = 0 :=
  (ite_eq_right g.ij.symm).trans (ite_eq_left rfl)
theorem G_k (g : Geo p i j k) : (F p i j S a b).colour k = b :=
  (ite_eq_right g.ik.symm).trans (ite_eq_right g.jk.symm)

theorem nb_ne {u v : Node} (h : Nb u v) : v ≠ u := by
  obtain ⟨d, rfl⟩ := h
  exact fun he => Fresh.dirVec_ne d (by simpa using he)

theorem nb_sees {u v : Node} (h : Nb u v) : InN2 u v := by
  have := nb_ne h
  obtain ⟨d, hd⟩ := h
  exact ⟨this, d, Or.inl hd⟩

theorem nb_sees2 {u v t : Node} (h : Nb u v) (h' : Nb v t) (hn : t ≠ u) : InN2 u t := by
  obtain ⟨d, rfl⟩ := h
  obtain ⟨e, he⟩ := h'
  exact ⟨hn, d, Or.inr ⟨e, he⟩⟩

theorem sees_symm {u v : Node} (h : InN2 u v) : InN2 v u := by
  obtain ⟨hn, d, h | ⟨e, h⟩⟩ := h
  · exact nb_sees (Nb.symm ⟨d, h⟩)
  · exact nb_sees2 (v := u + dirVec d) (Nb.symm ⟨e, h⟩) (Nb.symm ⟨d, rfl⟩) hn.symm

/-- The particle stays in place: it does not expand, or only toward its pusher, whose edge is taken. -/
def Keeps (p : Fin 3 → Node) (j : Fin 3) (d : Silbot.Decision) : Prop := ∀ v, d = .toward v → v = p j

variable {P : Algo} {ρ : Fin 3 → ZMod 6} {V : Node → Prop}

/-- What particle `m` decides in `C`, in the rotations `ρ`. -/
abbrev dc (P : Algo) (ρ : Fin 3 → ZMod 6) (C : Config (P.extra + 1)) (m : Fin 3) : Decided (P.extra + 1) :=
  decision P Fresh.field C m ⟨ρ m, false⟩

theorem rests {C : Config (n + 1)} (si : C.shape i = ⟨p i, none⟩) (sj : C.shape j = ⟨p j, some (p i)⟩)
    (aj : C.alive j = true) {d : Silbot.Decision} (hd : Keeps p j d) : mvS C i d = ⟨p i, none⟩ := by
  cases d with
  | stay => unfold mvS; rw [si]
  | toward v =>
    obtain rfl := hd v rfl
    unfold mvS
    rw [si]
    exact ite_eq_right fun h => h.2 ⟨j, aj, Or.inr ⟨by rw [sj], by rw [sj]⟩⟩

theorem keeps_of (g : Geo p i j k) {v : Node} {d : Silbot.Decision} {a b : Fin (n + 1)}
    (hd : mvS (F p i j ⟨p k, none⟩ a b) i d = ⟨p i, none⟩) (hn : d = .toward v → Nb (p i) v) :
    d = .toward v → v = p j := by
  intro he
  by_contra hv
  subst he
  unfold mvS at hd
  rw [F_i] at hd
  have hu : ¬ Used (F p i j ⟨p k, none⟩ a b) (p i) v := by
    rintro ⟨m, -, h⟩
    rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
    · rw [F_i] at h; rcases h with h | h <;> exact nomatch h.2
    · rw [F_j g] at h
      rcases h with h | h
      · exact nb_ne g.ji h.1.symm
      · exact hv h.1.symm
    · rw [F_k g] at h; rcases h with h | h <;> exact nomatch h.2
  simp only at hd
  split_ifs at hd with h
  · exact nomatch congrArg (fun S : Silbot.Shape => S.tail) hd
  · exact h ⟨hn rfl, hu⟩

section Steps
variable {a a' b b' : Fin (P.extra + 1)}

/-- The pushed end takes its turn in place. -/
theorem step_i (g : Geo p i j k) (hV : V (p i)) (hd : Keeps p j (dc P ρ (F p i j S a b) i).2)
    (ha : (dc P ρ (F p i j S a b) i).1.getD a = a') : Step P ρ V (F p i j S a b) i (F p i j S a' b) := by
  have e := rests (C := F p i j S a b) F_i (F_j g) rfl hd
  refine ⟨rfl, by rw [e]; exact hV, ?_⟩
  rw [e, G_i, ha]
  unfold F
  congr 1 <;> funext m <;> by_cases hm : m = i <;> simp [Function.update, hm]

/-- The pusher waits. -/
theorem step_j (g : Geo p i j k) (hV : V (p j)) : Step P ρ V (F p i j S a b) j (F p i j S a b) := by
  have e : mvS (F p i j S a b) j (dc P ρ (F p i j S a b) j).2 = (F p i j S a b).shape j := by
    unfold mvS
    rw [F_j g]
    exact ite_eq_left ⟨i, rfl, by rw [F_i]⟩
  refine ⟨rfl, by rw [e, F_j g]; exact hV, ?_⟩
  have ed : decision P Fresh.field (F p i j S a b) j ⟨ρ j, false⟩ = (none, .stay) := committed (v := p i) (by rw [F_j g])
  rw [e, ed]
  simp only [Function.update_eq_self, Option.getD_none]

theorem F_up (g : Geo p i j k) : (F p i j S' a b' : Config (P.extra + 1)) =
    ⟨Function.update (F p i j S a b).shape k S', Function.update (F p i j S a b).colour k b', fun _ => true⟩ := by
  unfold F
  congr 1 <;> funext m <;> rcases three g.ij g.ik g.jk m with rfl | rfl | rfl <;>
    simp [Function.update, g.ik, g.jk, g.ij.symm, g.ik.symm, g.jk.symm]

/-- The third particle takes its turn. -/
theorem step_k (g : Geo p i j k) (he : mvS (F p i j S a b) k (dc P ρ (F p i j S a b) k).2 = S')
    (hV : V S'.head) (hb : (dc P ρ (F p i j S a b) k).1.getD b = b') :
    Step P ρ V (F p i j S a b) k (F p i j S' a b') := by
  refine ⟨rfl, by rw [he]; exact hV, ?_⟩
  rw [he, G_k g, hb]
  exact F_up g

variable {u v : Node}

/-- The third particle goes from `v` to the free node `u`: two turns. -/
theorem go_to (g : Geo p i j k) (hv : v ≠ p i ∧ v ≠ p j) (hu : u ≠ p i ∧ u ≠ p j) (Vv : V v) (Vu : V u)
    (hd : (dc P ρ (F p i j ⟨v, none⟩ a b) k).2 = .toward u) :
    Walk P ρ V (F p i j ⟨v, none⟩ a b) [k, k]
      (F p i j ⟨u, none⟩ a ((dc P ρ (F p i j ⟨v, none⟩ a b) k).1.getD b)) := by
  have hn := toward_next hd
  rw [F_k g] at hn
  have huv : u ≠ v := nb_ne hn
  refine .cons (step_k g (S' := ⟨v, some u⟩) ?_ Vv rfl) (Step.one (step_k g ?_ Vu ?_))
  · rw [hd]
    unfold mvS
    rw [F_k g]
    refine ite_eq_left ⟨hn, ?_⟩
    rintro ⟨m, -, h⟩
    rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
    · rw [F_i] at h; rcases h with h | h <;> exact nomatch h.2
    · rw [F_j g] at h
      rcases h with h | h
      · exact hv.2 h.1.symm
      · exact hv.1 (Option.some.inj h.2).symm
    · rw [F_k g] at h; rcases h with h | h <;> exact nomatch h.2
  · unfold mvS
    rw [F_k g]
    refine ite_eq_right ?_
    rintro ⟨m, -, h⟩
    rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
    · rw [F_i] at h; exact hu.1 h.symm
    · rw [F_j g] at h; exact hu.2 h.symm
    · rw [F_k g] at h; exact huv h.symm
  · have ed : dc P ρ (F p i j ⟨v, some u⟩ a ((dc P ρ (F p i j ⟨v, none⟩ a b) k).1.getD b)) k = (none, .stay) :=
      committed (v := u) (by rw [F_k g])
    rw [ed]; rfl

/-! ### The same decisions -/

/-- The pushed end does not see its own colour. -/
theorem own_i (a a' : Fin (P.extra + 1)) : dc P ρ (F p i j S a b) i = dc P ρ (F p i j S a' b) i :=
  decision_same (s := F p i j S a' b) (s' := F p i j S a b) (F_i.trans F_i.symm)
    (fun _ hm => Or.inl ⟨rfl, rfl, (ite_eq_right hm).trans (ite_eq_right hm).symm⟩) _

/-- The third particle does not see its own colour. -/
theorem own_k (g : Geo p i j k) (b b' : Fin (P.extra + 1)) :
    dc P ρ (F p i j S a b) k = dc P ρ (F p i j S a b') k := by
  refine decision_same (s := F p i j S a b') (s' := F p i j S a b) ((F_k g).trans (F_k g).symm)
    (fun m hm => Or.inl ⟨rfl, rfl, ?_⟩) _
  rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
  · rw [G_i, G_i]
  · rw [G_j g, G_j g]
  · exact absurd rfl hm

/-- The pushed end does not see a third particle that is far away. -/
theorem far_i (g : Geo p i j k) (h : ¬ InN2 (p i) S.head) (h' : ¬ InN2 (p i) S'.head)
    (a b a' b' : Fin (P.extra + 1)) : dc P ρ (F p i j S a b) i = dc P ρ (F p i j S' a' b') i := by
  refine decision_same (s := F p i j S' a' b') (s' := F p i j S a b) (F_i.trans F_i.symm) (fun m hm => ?_) _
  rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
  · exact absurd rfl hm
  · exact Or.inl ⟨rfl, by rw [F_j g, F_j g], by rw [G_j g, G_j g]⟩
  · refine Or.inr ⟨fun _ => ?_, fun _ => ?_⟩ <;> rw [F_i, F_k g] <;> assumption

/-- And a third particle that is far away does not see the pushed end. -/
theorem far_k (g : Geo p i j k) (h : ¬ InN2 S.head (p i)) (a b a' b' : Fin (P.extra + 1)) :
    dc P ρ (F p i j S a b) k = dc P ρ (F p i j S a' b') k := by
  refine decision_same (s := F p i j S a' b') (s' := F p i j S a b) ((F_k g).trans (F_k g).symm)
    (fun m hm => ?_) _
  rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
  · refine Or.inr ⟨fun _ => ?_, fun _ => ?_⟩ <;> rw [F_i, F_k g] <;> exact h
  · exact Or.inl ⟨rfl, by rw [F_j g, F_j g], by rw [G_j g, G_j g]⟩
  · exact absurd rfl hm

end Steps

/-! ## The third particle goes far away -/

section Trip
variable {a c : Fin (P.extra + 1)} {y : Node}

/-- The nodes of the start, and `y`. -/
def Known (p : Fin 3 → Node) (y v : Node) : Prop := v = y ∨ ∃ m, v = p m

theorem known_box (g : Geo p i j k) (hy : Nb (p k) y) {v : Node} (h : Known p y v) : Fresh.Box 7 v := by
  rcases h with rfl | ⟨m, rfl⟩
  · obtain ⟨d, rfl⟩ := hy; exact (g.box k).add d
  · exact (g.box m).mono (by norm_num)

theorem spot (g : Geo p i j k) {b : Node} (hb : Fresh.Box 10 b) (hf : ∀ m, p m ≠ b) : (spotAt p b).Admitted :=
  spot_adm g.trip (fun m => (g.box m).mono (by norm_num)) hb hf

/-- `confined`, for the known nodes. -/
theorem stay_known (hS : ∀ w : World, w.Admitted → Solves .exact P w) (g : Geo p i j k) (hy : Nb (p k) y)
    {T : Config (P.extra + 1) → Prop}
    (hT : ∀ C, T C → ∃ W D, Walk P ρ (Known p y) C W D ∧ (∀ m, m ∈ W) ∧ T D) {C : Config (P.extra + 1)}
    (hC : T C) (ha : C.alive 0 = true) (r : ∀ b, (∀ m, p m ≠ b) → b ≠ y → At P p ρ b C) : False := by
  have nk : ∀ z : ℤ, 8 ≤ z → ¬ Known p y (z, z) := fun z hz h => by
    have := known_box g hy h
    simp only [Fresh.Box] at this
    omega
  have fr : ∀ z : ℤ, 8 ≤ z → (∀ m, p m ≠ (z, z)) ∧ (z, z) ≠ y := fun z hz =>
    ⟨fun m h => nk z hz (Or.inr ⟨m, h.symm⟩), fun h => nk z hz (Or.inl h)⟩
  have f9 := fr 9 (by norm_num)
  have f8 := fr 8 (by norm_num)
  exact confined hS (b := (9, 9)) (b' := (8, 8)) (by decide) (nk 9 (by norm_num)) (nk 8 (by norm_num))
    (spot g (by simp [Fresh.Box]) f9.1) (spot g (by simp [Fresh.Box]) f8.1) hT hC (r _ f9.1 f9.2)
    (r _ f8.1 f8.2) ha

/-- **When the third particle dies far from its fellows, they do not move**, and the pushed end names the hole
from what it sees: only the pusher. So there is one such hole, whatever the colours were. -/
theorem names (hS : ∀ w : World, w.Admitted → Solves .exact P w) (g : Geo p i j k) (hy : ¬ InN2 (p i) y)
    {v b : Node} (hb : Fresh.Box 10 b) (hf : ∀ m, p m ≠ b) (hv : v ≠ b)
    (r : At P p ρ b (F p i j ⟨v, none⟩ a c)) (hd : (dc P ρ (F p i j ⟨v, none⟩ a c) k).2 = .toward b)
    (hU : Keeps p j (dc P ρ (F p i j ⟨y, none⟩ 0 0) i).2) :
    candidates P Fresh.field (F p i j ⟨y, none⟩ 0 0) i ⟨ρ i, false⟩ = {b} := by
  obtain ⟨D, r1, d1, d2⟩ := enter (i := k) r (fun _ => rfl) (by rw [F_k g]) (fun m => by
      rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
      · rw [F_i]; exact hf _
      · rw [F_j g]; exact hf _
      · rw [F_k g]; exact hv) (fun m => by
      rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
      · rw [F_i]; exact nofun
      · rw [F_j g]; exact fun h => hf _ (Option.some.inj h)
      · rw [F_k g]; exact nofun) hd
  obtain ⟨ai, si, -⟩ := d2 i g.ik
  obtain ⟨aj, sj, cj⟩ := d2 j g.jk
  rw [F_i] at si
  rw [F_j g] at sj
  rw [G_j g] at cj
  have see : ∀ E : Config (P.extra + 1), E.alive = D.alive → E.shape i = ⟨p i, none⟩ →
      E.shape j = ⟨p j, some (p i)⟩ → E.colour j = 0 →
      ∀ m, m ≠ i → (E.alive m = (F p i j ⟨y, none⟩ (0 : Fin (P.extra + 1)) 0).alive m ∧
        E.shape m = (F p i j ⟨y, none⟩ (0 : Fin (P.extra + 1)) 0).shape m ∧
        E.colour m = (F p i j ⟨y, none⟩ (0 : Fin (P.extra + 1)) 0).colour m) ∨
      (((F p i j ⟨y, none⟩ (0 : Fin (P.extra + 1)) 0).alive m = true →
          ¬ InN2 ((F p i j ⟨y, none⟩ (0 : Fin (P.extra + 1)) 0).shape i).head
            ((F p i j ⟨y, none⟩ (0 : Fin (P.extra + 1)) 0).shape m).head) ∧
        (E.alive m = true → ¬ InN2 ((F p i j ⟨y, none⟩ (0 : Fin (P.extra + 1)) 0).shape i).head
          (E.shape m).head)) := by
    intro E e1 e2 e3 e4 m hm
    rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
    · exact absurd rfl hm
    · exact Or.inl ⟨by rw [e1, aj]; rfl, by rw [e3, F_j g], by rw [e4, G_j g]⟩
    · refine Or.inr ⟨fun _ => by rw [F_i, F_k g]; exact hy, fun h => ?_⟩
      rw [e1, d1] at h; exact nomatch h
  have inv : ∀ n, (ser P (spotAt p b) (fun m => ⟨ρ m, false⟩) D round3 n).alive = D.alive ∧
      (ser P (spotAt p b) (fun m => ⟨ρ m, false⟩) D round3 n).shape i = ⟨p i, none⟩ ∧
      (ser P (spotAt p b) (fun m => ⟨ρ m, false⟩) D round3 n).shape j = ⟨p j, some (p i)⟩ ∧
      (ser P (spotAt p b) (fun m => ⟨ρ m, false⟩) D round3 n).colour j = 0 := by
    intro n
    induction n with
    | zero => exact ⟨rfl, si, sj, cj⟩
    | succ n ih =>
      rw [ser]
      generalize ser P (spotAt p b) (fun m => ⟨ρ m, false⟩) D round3 n = E at ih
      generalize round3 n = m
      obtain ⟨e1, e2, e3, e4⟩ := ih
      unfold tn
      rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
      · have e : mvS E m (decision P Fresh.field E m ⟨ρ m, false⟩).2 = ⟨p m, none⟩ := by
          rw [decision_same (e2.trans F_i.symm) (see E e1 e2 e3 e4)]
          exact rests e2 e3 (by rw [e1]; exact aj) hU
        rw [ite_eq_left (by rw [e1]; exact ai)]
        change (actS E b m (decision P Fresh.field E m ⟨ρ m, false⟩)).alive = _ ∧
          (actS E b m (decision P Fresh.field E m ⟨ρ m, false⟩)).shape _ = _ ∧
          (actS E b m (decision P Fresh.field E m ⟨ρ m, false⟩)).shape _ = _ ∧
          (actS E b m (decision P Fresh.field E m ⟨ρ m, false⟩)).colour _ = _
        refine ⟨?_, by simp only [actS, Function.update_self, e],
          by simp only [actS, Function.update_of_ne g.ij.symm, e3],
          by simp only [actS, Function.update_of_ne g.ij.symm, e4]⟩
        simp only [actS, e, ne_eq, hf m, not_false_eq_true, decide_true]
        rw [e1, ← ai, Function.update_eq_self]
      · have ed : decision P Fresh.field E m ⟨ρ m, false⟩ = (none, .stay) := committed (v := p i) (by rw [e3])
        have e : mvS E m .stay = ⟨p m, some (p i)⟩ := by
          unfold mvS
          rw [e3]
          exact ite_eq_left ⟨i, by rw [e1]; exact ai, by rw [e2]⟩
        rw [ite_eq_left (by rw [e1]; exact aj)]
        change (actS E b m (decision P Fresh.field E m ⟨ρ m, false⟩)).alive = _ ∧
          (actS E b m (decision P Fresh.field E m ⟨ρ m, false⟩)).shape _ = _ ∧
          (actS E b m (decision P Fresh.field E m ⟨ρ m, false⟩)).shape _ = _ ∧
          (actS E b m (decision P Fresh.field E m ⟨ρ m, false⟩)).colour _ = _
        rw [ed]
        refine ⟨?_, by simp only [actS, Function.update_of_ne g.ij, e2],
          by simp only [actS, Function.update_self, e],
          by simp only [actS, Function.update_self, Option.getD_none, e4]⟩
        simp only [actS, e, ne_eq, hf m, not_false_eq_true, decide_true]
        rw [e1, ← aj, Function.update_eq_self]
      · rw [ite_eq_right (by rw [e1, d1]; exact nofun)]
        exact ⟨e1, e2, e3, e4⟩
  obtain ⟨T, hT⟩ := settles (hS _ (spot g hb hf)) (fun _ => rfl) r1 round3_fair
  obtain ⟨e1, e2, e3, e4⟩ := inv T
  have := hT T le_rfl i (by rw [e1]; exact ai)
  change candidates P Fresh.field _ i ⟨ρ i, false⟩ = {b} at this
  unfold candidates at this ⊢
  rw [look_same (e2.trans F_i.symm) (see _ e1 e2 e3 e4), e2] at this
  rw [F_i]
  exact this

/-- **The pushed end does not move while the third particle is far away**: otherwise it could die there, and the
two survivors would not see each other. -/
theorem quiet (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w) (g : Geo p i j k)
    (hy : Away p i k y) (r : ∀ b, (∀ m, p m ≠ b) → b ≠ y → At P p ρ b (F p i j ⟨y, none⟩ a c)) :
    Keeps p j (dc P ρ (F p i j ⟨y, none⟩ 0 0) i).2 := by
  intro z hz
  by_contra hj
  rw [far_i (S := ⟨y, none⟩) (S' := ⟨y, none⟩) g hy.far hy.far 0 0 a c] at hz
  have nz := toward_next hz
  rw [F_i] at nz
  have hzy : z ≠ y := fun h => hy.far (h ▸ nb_sees nz)
  have hf : ∀ m, p m ≠ z := by
    intro m h
    rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
    · exact nb_ne nz h.symm
    · exact hj h.symm
    · exact g.nik (h ▸ nz)
  have bz : Fresh.Box 10 z := by obtain ⟨d, rfl⟩ := nz; exact ((g.box i).add d).mono (by norm_num)
  obtain ⟨D, r1, d1, d2⟩ := enter (i := i) (r z hf hzy) (fun _ => rfl) (by rw [F_i]) (fun m => by
      rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
      · rw [F_i]; exact hf _
      · rw [F_j g]; exact hf _
      · rw [F_k g]; exact hzy.symm) (fun m => by
      rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
      · rw [F_i]; exact nofun
      · rw [F_j g]; exact fun h => hf _ (Option.some.inj h)
      · rw [F_k g]; exact nofun) hz
  obtain ⟨aj, sj, -⟩ := d2 j g.ij.symm
  obtain ⟨ak, sk, -⟩ := d2 k g.ik.symm
  rw [F_j g] at sj
  rw [F_k g] at sk
  have hn : ¬ Full D (p i) := by
    rintro ⟨m, hm, h⟩
    rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
    · rw [d1] at hm; exact nomatch hm
    · rw [sj] at h; exact nb_ne g.ji h.symm
    · rw [sk] at h; exact hy.free i h.symm
  obtain ⟨E, r2, e1, e2, -, e4⟩ := follow r1 aj sj (hf i) hn
  have by' : Fresh.Box 10 y := (known_box g hy.next (Or.inl rfl)).mono (by norm_num)
  refine apart_false hP (hS _ (spot g bz hf)) (spot g bz hf) (fun _ => rfl) r2 g.ij g.ik g.jk
    ((e4 i g.ij).1.trans d1) e1 ((e4 k g.jk.symm).1.trans ak) e2 ((e4 k g.jk.symm).2.1.trans sk)
    (box_clear (g.box i) (by norm_num)) (box_clear by' le_rfl) hy.far (fun h => hy.far (sees_symm h)) nz
    fun d hd => hy.far (nb_sees2 nz (Nb.symm ⟨d, hd⟩) (hy.free i).symm)

/-- **What the three do when the third particle is far away.** The pushed end stays in place, the pushed end
names `y` as soon as it is alone with the pusher, and the third particle goes back. -/
theorem away (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w) (g : Geo p i j k)
    (hy : Away p i k y) (r : ∀ b, (∀ m, p m ≠ b) → At P p ρ b (F p i j ⟨p k, none⟩ a c))
    (hk : (dc P ρ (F p i j ⟨p k, none⟩ a c) k).2 = .toward y) :
    Keeps p j (dc P ρ (F p i j ⟨y, none⟩ 0 0) i).2 ∧
      candidates P Fresh.field (F p i j ⟨y, none⟩ 0 0) i ⟨ρ i, false⟩ = {y} ∧
      (dc P ρ (F p i j ⟨y, none⟩ 0 0) k).2 = .toward (p k) := by
  have hp := all_inj g.trip
  have by' := known_box g hy.next (Or.inl rfl)
  have r1 : ∀ b, (∀ m, p m ≠ b) → b ≠ y → At P p ρ b (F p i j ⟨y, none⟩ a _) := fun b hb hby =>
    (go_to (V := Known p y) g ⟨hp.ne g.ik.symm, hp.ne g.jk.symm⟩ ⟨(hy.free _).symm, (hy.free _).symm⟩
      (Or.inr ⟨k, rfl⟩) (Or.inl rfl) hk).at (by rintro (h | ⟨m, h⟩); exacts [hby h, hb m h.symm]) (r b hb)
  have hU := quiet hP hS g hy r1
  have hN := names hS g hy.far (by'.mono (by norm_num)) hy.free (hy.free k) (r y hy.free) hk hU
  refine ⟨hU, hN, ?_⟩
  have fk := fun a b => far_k (P := P) (ρ := ρ) (S := ⟨y, none⟩) g (fun h => hy.far (sees_symm h)) a b 0 0
  have fi := fun a b => far_i (P := P) (ρ := ρ) (S := ⟨y, none⟩) (S' := ⟨y, none⟩) g hy.far hy.far a b 0 0
  cases hd : (dc P ρ (F p i j ⟨y, none⟩ 0 0) k).2 with
  | stay =>
    refine (stay_known hS g hy.next (T := fun C => ∃ a b, C = F p i j ⟨y, none⟩ a b) ?_ ⟨_, _, rfl⟩ rfl r1).elim
    rintro _ ⟨a, b, rfl⟩
    refine ⟨[i, j, k], _, .cons (step_i g (Or.inr ⟨i, rfl⟩) (by rw [fi]; exact hU) rfl)
      (.cons (step_j g (Or.inr ⟨j, rfl⟩)) (Step.one (step_k g (S' := ⟨y, none⟩) ?_ (Or.inl rfl) rfl))),
      fun m => ?_, _, _, rfl⟩
    · rw [fk, hd]; unfold mvS; rw [F_k g]
    · rcases three g.ij g.ik g.jk m with rfl | rfl | rfl <;> simp
  | toward v =>
    have nv := toward_next hd
    rw [F_k g] at nv
    change Nb y v at nv
    by_contra hv
    have hf : ∀ m, p m ≠ v := by
      intro m h
      rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
      · exact hy.far (nb_sees (h ▸ nv.symm))
      · exact hy.far (nb_sees2 g.ji.symm (h ▸ nv.symm) (hy.free i).symm)
      · exact hv (by rw [h])
    have hvy := nb_ne nv
    have bv : Fresh.Box 10 v := by obtain ⟨d, rfl⟩ := nv; exact (by'.add d).mono (by norm_num)
    have := names hS g hy.far bv hf hvy.symm (r1 v hf hvy) (by rw [fk]; exact hd) hU
    exact hvy (Finset.singleton_injective (this.symm.trans hN))

end Trip

/-! ## Rounds that lead back -/

section Rounds
variable {a a' c : Fin (P.extra + 1)} {y : Node}

/-- The third particle goes to `y` and comes back. Meanwhile the pushed end does not act, or acts once. The
colour `ret x` with which it comes back is its old colour `x`, or does not depend on `x`. -/
theorem visit (g : Geo p i j k) (hy : Away p i k y) (hU : Keeps p j (dc P ρ (F p i j ⟨y, none⟩ 0 0) i).2)
    (hB : (dc P ρ (F p i j ⟨y, none⟩ 0 0) k).2 = .toward (p k))
    (hk : (dc P ρ (F p i j ⟨p k, none⟩ a 0) k).2 = .toward y) :
    ∃ ret : Fin (P.extra + 1) → Fin (P.extra + 1), (∀ x z, ret x ≠ x → ret z = ret x) ∧
      (∀ x, Walk P ρ (Known p y) (F p i j ⟨p k, none⟩ a x) ([k, k] ++ ([j] ++ [k, k]))
        (F p i j ⟨p k, none⟩ a (ret x))) ∧
      ∀ x, Walk P ρ (Known p y) (F p i j ⟨p k, none⟩ a x) ([k, k] ++ ([i] ++ ([j] ++ [k, k])))
        (F p i j ⟨p k, none⟩ ((dc P ρ (F p i j ⟨y, none⟩ 0 0) i).1.getD a) (ret x)) := by
  have hp := all_inj g.trip
  have fk := fun a b => far_k (P := P) (ρ := ρ) (S := ⟨y, none⟩) g (fun h => hy.far (sees_symm h)) a b 0 0
  have fi := fun a b => far_i (P := P) (ρ := ρ) (S := ⟨y, none⟩) (S' := ⟨y, none⟩) g hy.far hy.far a b 0 0
  have ky : y ≠ p i ∧ y ≠ p j := ⟨(hy.free _).symm, (hy.free _).symm⟩
  have kk : p k ≠ p i ∧ p k ≠ p j := ⟨hp.ne g.ik.symm, hp.ne g.jk.symm⟩
  have out : ∀ x, Walk P ρ (Known p y) (F p i j ⟨p k, none⟩ a x) [k, k]
      (F p i j ⟨y, none⟩ a ((dc P ρ (F p i j ⟨p k, none⟩ a 0) k).1.getD x)) := fun x => by
    have e := own_k (P := P) (ρ := ρ) (S := ⟨p k, none⟩) (a := a) g 0 x
    rw [e] at hk ⊢
    exact go_to g kk ky (Or.inr ⟨k, rfl⟩) (Or.inl rfl) hk
  have back : ∀ a x, Walk P ρ (Known p y) (F p i j ⟨y, none⟩ a x) [k, k]
      (F p i j ⟨p k, none⟩ a ((dc P ρ (F p i j ⟨y, none⟩ 0 0) k).1.getD x)) := fun a x => by
    rw [← fk a x] at hB ⊢
    exact go_to g ky kk (Or.inl rfl) (Or.inr ⟨k, rfl⟩) hB
  have sj : ∀ a x, Step P ρ (Known p y) (F p i j ⟨y, none⟩ a x) j (F p i j ⟨y, none⟩ a x) :=
    fun a x => step_j g (Or.inr ⟨j, rfl⟩)
  refine ⟨fun x => (dc P ρ (F p i j ⟨y, none⟩ 0 0) k).1.getD ((dc P ρ (F p i j ⟨p k, none⟩ a 0) k).1.getD x),
    fun x z => ?_, fun x => (out x).append ((sj _ _).one.append (back _ _)),
    fun x => (out x).append (Walk.append (Step.one ?_) ((sj _ _).one.append (back _ _)))⟩
  · cases (dc P ρ (F p i j ⟨y, none⟩ 0 0) k).1 <;> cases (dc P ρ (F p i j ⟨p k, none⟩ a 0) k).1 <;>
      simp
  · exact step_i g (Or.inr ⟨i, rfl⟩) (by rw [fi]; exact hU) (by rw [fi])

/-- The pushed end takes its turn while the third particle is on its first node. -/
theorem turn_i (g : Geo p i j k) {x : Fin (P.extra + 1)} (hd : Keeps p j (dc P ρ (F p i j S 0 x) i).2)
    (hV : V (p i)) (a : Fin (P.extra + 1)) :
    Step P ρ V (F p i j S a x) i (F p i j S ((dc P ρ (F p i j S 0 x) i).1.getD a) x) := by
  rw [own_i 0 a] at hd ⊢
  exact step_i g hV hd rfl

theorem all_in (g : Geo p i j k) {W : List (Fin 3)} (h1 : i ∈ W) (h2 : j ∈ W) (h3 : k ∈ W) : ∀ m, m ∈ W := by
  intro m
  rcases three g.ij g.ik g.jk m with rfl | rfl | rfl <;> assumption

/-- One configuration that some turns lead back to is not reached. -/
theorem no_loop (hS : ∀ w : World, w.Admitted → Solves .exact P w) (g : Geo p i j k) (hy : Nb (p k) y)
    {S : Silbot.Shape} {b : Fin (P.extra + 1)} {W : List (Fin 3)}
    (h : Walk P ρ (Known p y) (F p i j S a b) W (F p i j S a b)) (h1 : i ∈ W) (h2 : j ∈ W) (h3 : k ∈ W)
    (r : ∀ b', (∀ m, p m ≠ b') → b' ≠ y → At P p ρ b' (F p i j S a b)) : False :=
  stay_known hS g hy (T := fun C => C = F p i j S a b) (by rintro _ rfl; exact ⟨W, _, h, all_in g h1 h2 h3, rfl⟩)
    rfl rfl r

/-- **The third particle goes far away at once.** The pushed end has the colour `a`, the third particle `c ≠ 0`,
and the pushed end does not change that. Then the third particle comes back with colour 0; and if the pushed end
does not leave on seeing that, it takes its other colour, and the third particle must push. -/
theorem first_round (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w) (g : Geo p i j k)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (hc : c ≠ 0) (ha : a' ≠ a) (hy : Away p i k y)
    (r : ∀ b, (∀ m, p m ≠ b) → At P p ρ b (F p i j ⟨p k, none⟩ a c))
    (hi : Keeps p j (dc P ρ (F p i j ⟨p k, none⟩ 0 c) i).2)
    (hia : (dc P ρ (F p i j ⟨p k, none⟩ 0 c) i).1.getD a = a)
    (hk : (dc P ρ (F p i j ⟨p k, none⟩ a 0) k).2 = .toward y) :
    (∀ b, (∀ m, p m ≠ b) → b ≠ y → At P p ρ b (F p i j ⟨p k, none⟩ a 0)) ∧
      (Keeps p j (dc P ρ (F p i j ⟨p k, none⟩ 0 0) i).2 →
        (∀ b, (∀ m, p m ≠ b) → b ≠ y → At P p ρ b (F p i j ⟨p k, none⟩ a' 0)) ∧
          (dc P ρ (F p i j ⟨p k, none⟩ a' 0) k).2 = .toward (p j)) := by
  have by' := known_box g hy.next (Or.inl rfl)
  obtain ⟨hU, hN, hB⟩ := away hP hS g hy r (by rw [own_k g c 0]; exact hk)
  obtain ⟨ret, r1, r2, r3⟩ := visit g hy hU hB hk
  have nV : ∀ b, (∀ m, p m ≠ b) → b ≠ y → ¬ Known p y b := by
    rintro b hb hby (h | ⟨m, h⟩); exacts [hby h, hb m h.symm]
  have Vp : ∀ m, Known p y (p m) := fun m => Or.inr ⟨m, rfl⟩
  have ti : ∀ {x : Fin (P.extra + 1)}, Keeps p j (dc P ρ (F p i j ⟨p k, none⟩ 0 x) i).2 → ∀ a,
      Step P ρ (Known p y) (F p i j ⟨p k, none⟩ a x) i
        (F p i j ⟨p k, none⟩ ((dc P ρ (F p i j ⟨p k, none⟩ 0 x) i).1.getD a) x) :=
    fun h a => turn_i g h (Vp i) a
  have rc : ret c = 0 := by
    by_contra h
    have e := two c 0 _ hc h
    have w := (r2 c).append (Step.one (by rw [e]; exact ti hi a))
    rw [hia] at w
    exact no_loop hS g hy.next w (by simp) (by simp) (by simp) fun b hb _ => r b hb
  have r0 : ret 0 = 0 := by rw [r1 c 0 (by rw [rc]; exact hc.symm), rc]
  have q0 : ∀ b, (∀ m, p m ≠ b) → b ≠ y → At P p ρ b (F p i j ⟨p k, none⟩ a 0) := fun b hb hby => by
    have w := r2 c
    rw [rc] at w
    exact w.at (nV b hb hby) (r b hb)
  refine ⟨q0, fun h0 => ?_⟩
  have ua : (dc P ρ (F p i j ⟨y, none⟩ 0 0) i).1.getD a ≠ a := fun h => by
    have w := r3 0
    rw [r0, h] at w
    exact no_loop hS g hy.next w (by simp) (by simp) (by simp) q0
  have flips : ∀ o : Option (Fin (P.extra + 1)), o.getD a ≠ a → ∀ x, o.getD x = a' := by
    intro o ho x
    cases o with
    | none => exact absurd rfl ho
    | some z => exact two a' a z ha ho
  have ua' := flips _ ua
  have ia : (dc P ρ (F p i j ⟨p k, none⟩ 0 0) i).1.getD a ≠ a := fun h => by
    have w := (r2 0).append (Step.one (by rw [r0]; exact ti h0 a))
    rw [h] at w
    exact no_loop hS g hy.next w (by simp) (by simp) (by simp) q0
  have ia' := flips _ ia
  have q1 : ∀ b, (∀ m, p m ≠ b) → b ≠ y → At P p ρ b (F p i j ⟨p k, none⟩ a' 0) := fun b hb hby => by
    have w := ti h0 a
    rw [ia'] at w
    exact w.at (nV b hb hby) (q0 b hb hby)
  refine ⟨q1, ?_⟩
  have sj : ∀ x, Step P ρ (Known p y) (F p i j ⟨p k, none⟩ a' x) j (F p i j ⟨p k, none⟩ a' x) :=
    fun x => step_j g (Vp j)
  cases hd : (dc P ρ (F p i j ⟨p k, none⟩ a' 0) k).2 with
  | toward v =>
    have nv := toward_next hd
    rw [F_k g] at nv
    change Nb (p k) v at nv
    by_contra hv
    have hf : ∀ m, p m ≠ v := by
      intro m h
      rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
      · exact g.nik (h ▸ nv).symm
      · exact hv (by rw [h])
      · exact nb_ne nv h.symm
    have hvy : v = y := by
      by_contra hvy
      have bv := known_box (y := v) g nv (Or.inl rfl)
      have := names hS g hy.far (bv.mono (by norm_num)) hf (hf k) (q1 v hf hvy) hd hU
      exact hvy (Finset.singleton_injective (this.symm.trans hN))
    subst hvy
    obtain ⟨ret', -, -, r3'⟩ := visit g hy hU hB hd
    refine stay_known hS g hy.next (T := fun C => ∃ x, C = F p i j ⟨p k, none⟩ a' x) ?_ ⟨_, rfl⟩ rfl q1
    rintro _ ⟨x, rfl⟩
    have w := r3' x
    rw [ua'] at w
    exact ⟨_, _, w, all_in g (by simp) (by simp) (by simp), _, rfl⟩
  | stay =>
    exfalso
    have sk : ∀ x, Step P ρ (Known p y) (F p i j ⟨p k, none⟩ a' x) k
        (F p i j ⟨p k, none⟩ a' ((dc P ρ (F p i j ⟨p k, none⟩ a' 0) k).1.getD x)) := fun x => by
      rw [own_k g 0 x] at hd ⊢
      exact step_k g (S' := ⟨p k, none⟩) (by rw [hd]; unfold mvS; rw [F_k g]) (Vp k) rfl
    by_cases h1 : (dc P ρ (F p i j ⟨p k, none⟩ a' 0) k).1.getD 0 = 0
    · have w := (ti h0 a').one.append ((Step.one (by rw [ia']; exact sj 0)).append (sk 0).one)
      rw [h1] at w
      exact no_loop hS g hy.next w (by simp) (by simp) (by simp) q1
    · have h2 : ∀ x, (dc P ρ (F p i j ⟨p k, none⟩ a' 0) k).1.getD x = c := by
        intro x
        cases ho : (dc P ρ (F p i j ⟨p k, none⟩ a' 0) k).1 with
        | none => rw [ho] at h1; exact absurd rfl h1
        | some z => rw [ho] at h1; exact two c 0 z hc h1
      by_cases h3 : (dc P ρ (F p i j ⟨p k, none⟩ 0 c) i).1.getD a' = a'
      · have w := (ti hi a').one.append ((Step.one (by rw [h3]; exact sj c)).append (sk c).one)
        rw [h2] at w
        exact no_loop hS g hy.next w (by simp) (by simp) (by simp) fun b hb hby => by
          have w := sk 0
          rw [h2] at w
          exact w.at (nV b hb hby) (q1 b hb hby)
      · have e3 := two a a' _ ha.symm h3
        have w1 := sk 0
        rw [h2] at w1
        have w2 := ti hi a'
        rw [e3] at w2
        have w3 := r2 c
        rw [rc] at w3
        have w4 := ti h0 a
        rw [ia'] at w4
        exact no_loop hS g hy.next (w1.one.append (w2.one.append (w3.append w4.one))) (by simp) (by simp)
          (by simp) q1

/-- **The third particle goes far away after both have recoloured**: impossible, in every rotation. -/
theorem later_round (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w) (g : Geo p i j k)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (ha : a' ≠ a) (hy : Away p i k y)
    (r : ∀ b, (∀ m, p m ≠ b) → At P p ρ b (F p i j ⟨p k, none⟩ a' 0))
    (hi : Keeps p j (dc P ρ (F p i j ⟨p k, none⟩ 0 0) i).2)
    (hia : (dc P ρ (F p i j ⟨p k, none⟩ 0 0) i).1.getD a ≠ a)
    (hka : dc P ρ (F p i j ⟨p k, none⟩ a 0) k = (some 0, .stay))
    (hk : (dc P ρ (F p i j ⟨p k, none⟩ a' 0) k).2 = .toward y) : False := by
  obtain ⟨hU, -, hB⟩ := away hP hS g hy r hk
  obtain ⟨ret, r1, r2, r3⟩ := visit g hy hU hB hk
  have Vp : ∀ m, Known p y (p m) := fun m => Or.inr ⟨m, rfl⟩
  have ia : ∀ x, (dc P ρ (F p i j ⟨p k, none⟩ 0 0) i).1.getD x = a' := by
    intro x
    cases ho : (dc P ρ (F p i j ⟨p k, none⟩ 0 0) i).1 with
    | none => rw [ho] at hia; exact absurd rfl hia
    | some z => rw [ho] at hia; exact two a' a z ha hia
  have ti : ∀ x, Step P ρ (Known p y) (F p i j ⟨p k, none⟩ x 0) i (F p i j ⟨p k, none⟩ a' 0) := fun x => by
    have := turn_i g hi (Vp i) x
    rwa [ia] at this
  have rr : ∀ b, (∀ m, p m ≠ b) → b ≠ y → At P p ρ b (F p i j ⟨p k, none⟩ a' 0) := fun b hb _ => r b hb
  by_cases r0 : ret 0 = 0
  · have w := r2 0
    rw [r0] at w
    exact no_loop hS g hy.next (w.append (ti a').one) (by simp) (by simp) (by simp) rr
  · by_cases hu : (dc P ρ (F p i j ⟨y, none⟩ 0 0) i).1.getD a' = a'
    · have w := r3 (ret 0)
      rw [hu, r1 0 (ret 0) r0] at w
      refine no_loop hS g hy.next w (by simp) (by simp) (by simp) fun b hb hby => (r2 0).at ?_ (r b hb)
      rintro (h | ⟨m, h⟩); exacts [hby h, hb m h.symm]
    · have w := r3 0
      rw [two a a' _ ha.symm hu] at w
      have s : Step P ρ (Known p y) (F p i j ⟨p k, none⟩ a (ret 0)) k (F p i j ⟨p k, none⟩ a 0) := by
        rw [own_k g 0 (ret 0)] at hka
        exact step_k g (S' := ⟨p k, none⟩) (by rw [hka]; unfold mvS; rw [F_k g]) (Vp k) (by rw [hka]; rfl)
      exact no_loop hS g hy.next (w.append (s.one.append (ti a).one)) (by simp) (by simp) (by simp) rr

end Rounds

/-! ## The survivors, and the half-turn -/

section Many
variable {a a' c : Fin (P.extra + 1)} {A B : ZMod 6 → Prop} {κ : ZMod 6} {y z : Node}

theorem F_sound (g : Geo p i j k) (hi : S.head ≠ p i) (hj : S.head ≠ p j)
    (ht : ∀ v, S.tail = some v → Nb S.head v) : Sound (F p i j S a c) := by
  have hp := all_inj g.trip
  refine ⟨fun m n _ _ h => ?_, fun m v hv => ?_⟩
  · rcases three g.ij g.ik g.jk m with rfl | rfl | rfl <;> rcases three g.ij g.ik g.jk n with rfl | rfl | rfl <;>
      first
      | rfl
      | (exfalso; simp only [F_i, F_j g, F_k g] at h; first
          | exact g.ij (hp h) | exact g.ij (hp h).symm | exact hi h | exact hi h.symm | exact hj h | exact hj h.symm)
  · rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
    · rw [F_i] at hv; exact nomatch hv
    · rw [F_j g] at hv ⊢; obtain rfl := Option.some.inj hv; exact g.ji
    · rw [F_k g] at hv ⊢; exact ht v hv

/-- The start after the half-turn `v ↦ s - v`, when `j` and `k` exchange their names. -/
def half (s : Node) (p : Fin 3 → Node) (j k : Fin 3) : Fin 3 → Node :=
  fun m => (halfTurn s j k).T (p ((halfTurn s j k).π.symm m))

variable {s : Node}

theorem half_i (g : Geo p i j k) : half s p j k i = s - p i := by
  change s - p (Equiv.swap j k i) = _
  rw [Equiv.swap_apply_of_ne_of_ne g.ij g.ik]
theorem half_j : half s p j k j = s - p k := by
  change s - p (Equiv.swap j k j) = _
  rw [Equiv.swap_apply_left]
theorem half_k : half s p j k k = s - p j := by
  change s - p (Equiv.swap j k k) = _
  rw [Equiv.swap_apply_right]

theorem half_nb {u v : Node} : Nb (s - u) (s - v) ↔ Nb u v := (halfTurn s 0 1).nbr_ex u v

theorem half_sees {u v : Node} (h : InN2 (s - u) (s - v)) : InN2 u v := by
  obtain ⟨hn, d, h | ⟨e, h⟩⟩ := h
  · exact nb_sees ((half_nb (s := s)).1 ⟨d, h⟩)
  · refine nb_sees2 (v := u - dirVec d) ((half_nb (s := s)).1 ⟨d, by abel⟩)
      ((half_nb (s := s)).1 ⟨e, by rw [h]; abel⟩) fun h => hn (by rw [h])

theorem Geo.turned (g : Geo p i j k) (hb : ∀ m, Fresh.Box 6 (half s p j k m)) : Geo (half s p j k) i k j := by
  refine ⟨?_, hb, g.ik, g.ij, g.jk.symm, ?_, ?_, ?_⟩
  · exact (trip_all g.trip ((halfTurn s j k).π.symm.injective.ne (by decide))
      ((halfTurn s j k).π.symm.injective.ne (by decide)) ((halfTurn s j k).π.symm.injective.ne (by decide))).map
        (halfTurn s j k)
  · rw [half_k, half_i g]; exact half_nb.2 g.ji
  · rw [half_j, half_k]; exact half_nb.2 g.kj
  · rw [half_j, half_i g]; exact fun h => g.nik (half_nb.1 h)

/-- After the half-turn everybody decides the same, turned. -/
theorem half_dec (g : Geo p i j k) (hb : ∀ m, Fresh.Box 6 (half s p j k m)) {S : Silbot.Shape}
    (hi : S.head ≠ p i) (hj : S.head ≠ p j) (ht : ∀ v, S.tail = some v → Nb S.head v)
    (bS : Fresh.Box 10 S.head) (bS' : Fresh.Box 10 (s - S.head)) (m : Fin 3) (κ : ZMod 6) :
    decision P Fresh.field (F (half s p j k) i k ((halfTurn s j k).sh S) a c) (Equiv.swap j k m) ⟨κ + 3, false⟩ =
      ((decision P Fresh.field (F p i j S a c) m ⟨κ, false⟩).1,
        (halfTurn s j k).de (decision P Fresh.field (F p i j S a c) m ⟨κ, false⟩).2) := by
  have g' := g.turned hb
  have ei : Equiv.swap j k i = i := Equiv.swap_apply_of_ne_of_ne g.ij g.ik
  have ej : Equiv.swap j k j = k := Equiv.swap_apply_left j k
  have ek : Equiv.swap j k k = j := Equiv.swap_apply_right j k
  have bx : ∀ m, Fresh.Box 10 ((F p i j S a c).shape m).head ∧
      Fresh.Box 10 (s - ((F p i j S a c).shape m).head) := by
    intro m
    rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
    · rw [F_i]; exact ⟨(g.box _).mono (by norm_num), by have := hb m; rw [half_i g] at this; exact this.mono (by norm_num)⟩
    · rw [F_j g]; exact ⟨(g.box _).mono (by norm_num), by have := hb k; rw [half_k] at this; exact this.mono (by norm_num)⟩
    · rw [F_k g]; exact ⟨bS, bS'⟩
  refine carry (g := halfTurn s j k) (F_sound g hi hj ht) (F_sound g' ?_ ?_ ?_) (fun _ => rfl) (fun m _ => ?_)
    (fun m _ _ => ?_) rfl (box_clear (bx m).1 le_rfl) (box_clear (bx m).2 le_rfl) κ
  · rw [half_i g]; exact fun h => hi ((halfTurn s j k).inj h)
  · rw [half_k]; exact fun h => hj ((halfTurn s j k).inj h)
  · intro v hv
    simp only [Motion.sh, Option.map_eq_some_iff] at hv ⊢
    obtain ⟨u, hu, rfl⟩ := hv
    exact half_nb.2 (ht u hu)
  · change (F (half s p j k) i k ((halfTurn s j k).sh S) a c).shape (Equiv.swap j k m) = _
    rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
    · rw [ei, F_i, F_i, half_i g]; rfl
    · rw [ej, F_j g', F_j g, half_i g, half_k]; rfl
    · rw [ek, F_k g', F_k g]
  · change (F (half s p j k) i k ((halfTurn s j k).sh S) a c).colour (Equiv.swap j k m) = _
    rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
    · rw [ei, G_i, G_i]
    · rw [ej, G_j g', G_j g]
    · rw [ek, G_k g', G_k g]

/-- The rotations of the pusher are in `A`, those of the third particle in `B`. -/
def Rot (j k : Fin 3) (A B : ZMod 6 → Prop) : Fin 3 → ZMod 6 → Prop := fun m κ => (m = j → A κ) ∧ (m = k → B κ)

/-- **The hypotheses of `first_round`, for sets of rotations**: `A` for the pusher, `B` for the third particle,
all for the pushed end. -/
structure First (P : Algo) (p : Fin 3 → Node) (i j k : Fin 3) (a c : Fin (P.extra + 1)) (A B : ZMod 6 → Prop) :
    Prop where
  geo : Geo p i j k
  chain : Chain P p (Rot j k A B) (F p i j ⟨p k, none⟩ a c)
  rest : ∀ κ : ZMod 6, Keeps p j (decision P Fresh.field (F p i j ⟨p k, none⟩ 0 c) i ⟨κ, false⟩).2 ∧
    (decision P Fresh.field (F p i j ⟨p k, none⟩ 0 c) i ⟨κ, false⟩).1.getD a = a
  goes : ∀ κ, B κ → ∃ y, Away p i k y ∧
    (decision P Fresh.field (F p i j ⟨p k, none⟩ a 0) k ⟨κ, false⟩).2 = .toward y

theorem First.at (H : First P p i j k a c A B) (hA : A (ρ j)) (hB : B (ρ k)) :
    ∀ b, (∀ m, p m ≠ b) → At P p ρ b (F p i j ⟨p k, none⟩ a c) := fun _ hb =>
  H.chain.reached hb fun m => ⟨by rintro rfl; exact hA, by rintro rfl; exact hB⟩

theorem First.turned (H : First P p i j k a c A B) (hb : ∀ m, Fresh.Box 6 (half s p j k m)) :
    First P (half s p j k) i k j a c (fun κ => A (κ - 3)) (fun κ => B (κ - 3)) := by
  have g := H.geo
  have g' := g.turned hb
  have hp := all_inj g.trip
  have back : ∀ κ : ZMod 6, κ - 3 + 3 = κ := fun κ => sub_add_cancel κ 3
  have bk : Fresh.Box 10 (s - p k) := by have := hb j; rw [half_j] at this; exact this.mono (by norm_num)
  have D := fun (a c : Fin (P.extra + 1)) (m : Fin 3) (κ : ZMod 6) =>
    half_dec (P := P) (a := a) (c := c) g hb (S := ⟨p k, none⟩) (hp.ne g.ik.symm) (hp.ne g.jk.symm) (fun _ h => nomatch h)
      ((g.box k).mono (by norm_num)) bk m κ
  have eS : (halfTurn s j k).sh ⟨p k, none⟩ = ⟨half s p j k j, none⟩ := by rw [half_j]; rfl
  rw [eS] at D
  refine ⟨g', ?_, fun κ => ?_, fun κ hκ => ?_⟩
  · have h := H.chain.move hp (halfTurn s j k) (fun m => (g.box m).mono (by norm_num))
      (fun m => by have := hb ((halfTurn s j k).π m); rw [show half s p j k ((halfTurn s j k).π m) =
        (halfTurn s j k).T (p m) by simp [TwoColourThirdEnters.half]] at this; exact this.mono (by norm_num))
    have eF : carried (halfTurn s j k) (F p i j ⟨p k, none⟩ a c) = F (half s p j k) i k ⟨half s p j k j, none⟩ a c := by
      have ei : (halfTurn s j k).π.symm i = i := Equiv.swap_apply_of_ne_of_ne g.ij g.ik
      have ej : (halfTurn s j k).π.symm j = k := Equiv.swap_apply_left j k
      have ek : (halfTurn s j k).π.symm k = j := Equiv.swap_apply_right j k
      unfold carried
      refine (Config.mk.injEq ..).mpr ⟨funext fun m => ?_, funext fun m => ?_, rfl⟩ <;>
        rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
      · rw [ei, F_i]; exact (congrArg (fun z => (⟨z, none⟩ : Silbot.Shape)) (half_i g).symm).trans
          (F_i (S := ⟨half s p j k j, none⟩) (a := a) (b := c)).symm
      · rw [ej, F_k g]; exact (congrArg (fun z => (⟨z, none⟩ : Silbot.Shape)) half_j.symm).trans
          (F_k (S := ⟨half s p m k m, none⟩) (a := a) (b := c) g').symm
      · rw [ek, F_j g]
        refine Eq.trans ?_ (F_j (S := ⟨half s p j m j, none⟩) (a := a) (b := c) g').symm
        rw [half_i g, half_k]; rfl
      · rw [ei, G_i]; exact (ite_eq_left rfl).symm
      · rw [ej, G_k g]; exact (G_k (S := ⟨half s p m k m, none⟩) (a := a) (b := c) g').symm
      · rw [ek, G_j g]; exact (G_j (S := ⟨half s p j m j, none⟩) (a := a) (b := c) g').symm
    rw [eF] at h
    refine h.mono fun m κ hκ => ⟨fun e => ?_, fun e => ?_⟩
    · obtain rfl : m = k := by rw [← (halfTurn s j k).π.apply_symm_apply m, e]; exact Equiv.swap_apply_left j k
      exact hκ.1 rfl
    · obtain rfl : m = j := by rw [← (halfTurn s j k).π.apply_symm_apply m, e]; exact Equiv.swap_apply_right j k
      exact hκ.2 rfl
  · have e := D 0 c i (κ - 3)
    rw [back, Equiv.swap_apply_of_ne_of_ne g.ij g.ik] at e
    rw [e]
    obtain ⟨h1, h2⟩ := H.rest (κ - 3)
    refine ⟨fun v hv => ?_, h2⟩
    cases hd : (decision P Fresh.field (F p i j ⟨p k, none⟩ 0 c) i ⟨κ - 3, false⟩).2 with
    | stay => rw [hd] at hv; exact nomatch hv
    | toward u =>
      rw [hd] at hv
      rw [half_k, ← h1 u hd]
      exact (Silbot.Decision.toward.inj hv).symm
  · obtain ⟨y, hy, hd⟩ := H.goes _ hκ
    have e := D a 0 k (κ - 3)
    rw [back, Equiv.swap_apply_right] at e
    refine ⟨s - y, ⟨fun m h => hy.free ((halfTurn s j k).π.symm m) ((halfTurn s j k).inj h), ?_, ?_⟩, by rw [e, hd]; rfl⟩
    · rw [half_j]; exact half_nb.2 hy.next
    · rw [half_i g]; exact fun h => hy.far (half_sees h)

/-- A node that the pushed end can enter is free, and it is not where the third particle goes. -/
theorem out_free (g : Geo p i j k) (nz : Nb (p i) z) (hz : z ≠ p j) : ∀ m, p m ≠ z := by
  intro m h
  rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
  · exact nb_ne nz h.symm
  · exact hz h.symm
  · exact g.nik (h ▸ nz)

/-- The pushed end dies on `z`, and the pusher follows; the third particle has the shape `S`. -/
theorem dies (g : Geo p i j k) {b : Fin (P.extra + 1)} (nz : Nb (p i) z) (hz : z ≠ p j) (hS : S.head = p k)
    (ht : S.tail ≠ some z) (r : At P p ρ z (F p i j S a b))
    (hd : (dc P ρ (F p i j S a b) i).2 = .toward z) :
    ∃ E : Config (P.extra + 1), At P p ρ z E ∧ E.alive i = false ∧
      (E.alive j = true ∧ E.shape j = ⟨p i, none⟩ ∧ E.colour j = 0) ∧
      E.alive k = true ∧ E.shape k = S ∧ E.colour k = b := by
  have hf := out_free g nz hz
  obtain ⟨D, r1, d1, d2⟩ := enter (i := i) r (fun _ => rfl) (by rw [F_i]) (fun m => by
      rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
      · rw [F_i]; exact hf _
      · rw [F_j g]; exact hf _
      · rw [F_k g, hS]; exact hf _) (fun m => by
      rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
      · rw [F_i]; exact nofun
      · rw [F_j g]; exact fun h => hf _ (Option.some.inj h)
      · rw [F_k g]; exact ht) hd
  obtain ⟨aj, sj, cj⟩ := d2 j g.ij.symm
  obtain ⟨ak, sk, ck⟩ := d2 k g.ik.symm
  rw [F_j g] at sj
  rw [F_k g] at sk
  rw [G_j g] at cj
  rw [G_k g] at ck
  have hn : ¬ Full D (p i) := by
    rintro ⟨m, hm, h⟩
    rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
    · rw [d1] at hm; exact nomatch hm
    · rw [sj] at h; exact nb_ne g.ji h.symm
    · rw [sk, hS] at h; exact g.ik (all_inj g.trip h).symm
  obtain ⟨E, r2, e1, e2, e3, e4⟩ := follow r1 aj sj (hf i) hn
  exact ⟨E, r2, (e4 i g.ij).1.trans d1, ⟨e1, e2, e3.trans cj⟩, (e4 k g.jk.symm).1.trans ak,
    (e4 k g.jk.symm).2.1.trans sk, (e4 k g.jk.symm).2.2.trans ck⟩

theorem ri (ρ : Fin 3 → ZMod 6) (i : Fin 3) (κ : ZMod 6) : Function.update ρ i κ i = κ := Function.update_self ..

theorem away_ne (hy : Away p i k y) (nz : Nb (p i) z) : z ≠ y := fun h => hy.far (h ▸ nb_sees nz)

/-- If the pushed end leaves when the third particle has come back with colour 0, these are the survivors. -/
theorem leaves_side (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (hc : c ≠ 0) (ha : a' ≠ a)
    (H : First P p i j k a c A B)
    (hd : (decision P Fresh.field (F p i j ⟨p k, none⟩ 0 0) i ⟨κ, false⟩).2 = .toward z) (hz : z ≠ p j) :
    Leaves P i (Function.update p j (p i)) (fun _ => 0) (Rot j k A B) z := by
  have g := H.geo
  have nz := toward_next hd
  rw [F_i] at nz
  intro ρ' hρ
  have rj : Function.update ρ' i κ j = ρ' j := Function.update_of_ne g.ij.symm _ _
  have rk : Function.update ρ' i κ k = ρ' k := Function.update_of_ne g.ik.symm _ _
  have hB := (hρ k g.ik.symm).2 rfl
  obtain ⟨y, hy, hk⟩ := H.goes _ hB
  have q := (first_round (ρ := Function.update ρ' i κ) hP hS g two hc ha hy
    (H.at (by rw [rj]; exact (hρ j g.ij.symm).1 rfl) (by rw [rk]; exact hB))
    (by unfold dc; rw [ri]; exact (H.rest κ).1) (by unfold dc; rw [ri]; exact (H.rest κ).2)
    (by unfold dc; rw [rk]; exact hk)).1
  have hf := out_free g nz hz
  obtain ⟨E, r, e1, e2, e3⟩ := dies g nz hz rfl (by exact nofun) (q z hf (away_ne hy nz)) (by
    rw [own_i a 0]; unfold dc; rw [ri]; exact hd)
  have bz : Fresh.Box 10 z := by obtain ⟨d, rfl⟩ := nz; exact ((g.box i).add d).mono (by norm_num)
  refine ⟨_, _, _, rfl, rfl, spot g bz hf, fun _ => rfl, fun m hm => by rw [Function.update_of_ne hm], r, e1,
    fun m hm => ?_, fun _ => rfl⟩
  rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
  · exact absurd rfl hm
  · rw [Function.update_self]; exact e2
  · rw [Function.update_of_ne g.jk.symm]; exact e3

theorem half_box {s : Node} (hp : ∀ m, Fresh.Box 2 (p m)) (hs : ∃ u v, s = p u + p v) (m : Fin 3) :
    Fresh.Box 6 (half s p j k m) := by
  obtain ⟨u, v, rfl⟩ := hs
  have h1 := hp u
  have h2 := hp v
  have h3 := hp (Equiv.swap j k m)
  change Fresh.Box 6 (p u + p v - p (Equiv.swap j k m))
  simp only [Fresh.Box, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at *
  omega

/-- **The pushed end stays when the third particle has come back**: by the half-turn, otherwise the target would be
the midpoint of the two survivors, which have the same colour. -/
theorem side_keeps (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (hc : c ≠ 0) (ha : a' ≠ a)
    (H : First P p i j k a c A B) (hp2 : ∀ m, Fresh.Box 2 (p m)) (hM : Many fun κ => B κ ∧ A (κ - 3)) (κ : ZMod 6) :
    Keeps p j (decision P Fresh.field (F p i j ⟨p k, none⟩ 0 0) i ⟨κ, false⟩).2 := by
  intro z hd
  by_contra hz
  have g := H.geo
  have hp := all_inj g.trip
  have hb : ∀ m, Fresh.Box 6 (half (p i + p k) p j k m) := half_box hp2 ⟨i, k, rfl⟩
  have bk : Fresh.Box 10 (p i + p k - p k) := by rw [add_sub_cancel_right]; exact (g.box i).mono (by norm_num)
  have L1 := leaves_side hP hS two hc ha H hd hz
  have e := half_dec (P := P) (a := 0) (c := 0) g hb (S := ⟨p k, none⟩) (hp.ne g.ik.symm) (hp.ne g.jk.symm)
    (fun _ h => nomatch h) ((g.box k).mono (by norm_num)) bk i κ
  rw [Equiv.swap_apply_of_ne_of_ne g.ij g.ik, hd,
    show (halfTurn (p i + p k) j k).sh ⟨p k, none⟩ = ⟨half (p i + p k) p j k j, none⟩ by rw [half_j]; rfl] at e
  have L2 := leaves_side hP hS two hc ha (H.turned hb) (κ := κ + 3) (z := p i + p k - z) (by rw [e]; rfl)
    (by rw [half_k]; exact fun h => hz (sub_right_injective h))
  have key : p i + p k - z = z := by
    refine one_left hP hS L1 L2 (fun m hm => ⟨?_, rfl⟩) (fun m hm => ?_) fun m hm => ?_
    · rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
      · exact absurd rfl hm
      · rw [Function.update_self, Function.update_of_ne g.jk, half_j]; abel
      · rw [Function.update_self, Function.update_of_ne g.jk.symm, half_i g]; abel
    · by_cases h : m = j
      · subst h; rw [Function.update_self]; exact (g.box _).mono (by norm_num)
      · rw [Function.update_of_ne h]; exact (g.box _).mono (by norm_num)
    · rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
      · exact absurd rfl hm
      · exact (many_swap hM).mono fun x hx =>
          ⟨⟨fun _ => hx.1, fun h => absurd h g.jk⟩, fun h => absurd h g.jk, fun _ => hx.2⟩
      · exact hM.mono fun x hx =>
          ⟨⟨fun h => absurd h g.jk.symm, fun _ => hx.1⟩, fun _ => hx.2, fun h => absurd h g.jk.symm⟩
  have hw := spot g (b := (9, 9)) (by simp [Fresh.Box]) fun m h => by
    have := g.box m; rw [h] at this; simp [Fresh.Box] at this
  exact no_midpoint (s := p) hp hw.connected g.ij.symm g.jk g.ik hz (sub_eq_iff_eq_add.1 key).symm

/-! ## The third particle has pushed after it came back -/

variable {b : Fin (P.extra + 1)}

/-- After `first_round` the third particle pushes, in each of its rotations. -/
theorem pushes (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (hc : c ≠ 0) (ha : a' ≠ a)
    (H : First P p i j k a c A B)
    (hs : ∀ κ : ZMod 6, Keeps p j (decision P Fresh.field (F p i j ⟨p k, none⟩ 0 0) i ⟨κ, false⟩).2)
    (hA : A (ρ j)) (hB : B (ρ k)) : (dc P ρ (F p i j ⟨p k, none⟩ a' 0) k).2 = .toward (p j) ∧
      ∃ y, Away p i k y ∧ ((dc P ρ (F p i j ⟨p k, none⟩ a' 0) k).1.getD 0 = b →
        ∀ b', (∀ m, p m ≠ b') → b' ≠ y → At P p ρ b' (F p i j ⟨p k, some (p j)⟩ a' b)) := by
  have g := H.geo
  obtain ⟨y, hy, hk⟩ := H.goes _ hB
  obtain ⟨q1, hd⟩ := (first_round (ρ := ρ) hP hS g two hc ha hy (H.at hA hB) (H.rest _).1 (H.rest _).2 hk).2 (hs _)
  refine ⟨hd, y, hy, fun hb b' hf hby => ?_⟩
  refine Step.at (V := Known p y) (step_k g (S' := ⟨p k, some (p j)⟩) ?_ (Or.inr ⟨k, rfl⟩) hb) ?_ (q1 b' hf hby)
  · rw [hd]
    unfold mvS
    rw [F_k g]
    refine ite_eq_left ⟨g.kj, ?_⟩
    rintro ⟨m, -, h⟩
    rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
    · rw [F_i] at h; rcases h with h | h <;> exact nomatch h.2
    · rw [F_j g] at h
      rcases h with h | h
      · exact nb_ne g.kj h.1
      · exact g.ik (all_inj g.trip (Option.some.inj h.2))
    · rw [F_k g] at h; rcases h with h | h <;> exact nomatch h.2
  · rintro (h | ⟨m, h⟩); exacts [hby h, hf m h.symm]

/-- Then the pushed end enters a free node, in every rotation. -/
theorem pushed_goes (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (hc : c ≠ 0) (ha : a' ≠ a)
    (H : First P p i j k a c A B)
    (hs : ∀ κ : ZMod 6, Keeps p j (decision P Fresh.field (F p i j ⟨p k, none⟩ 0 0) i ⟨κ, false⟩).2)
    (hb : ∀ κ, B κ → (decision P Fresh.field (F p i j ⟨p k, none⟩ a' 0) k ⟨κ, false⟩).1.getD 0 = b)
    (hM : Many fun κ => B κ ∧ A (κ - 3)) (κ : ZMod 6) :
    ∃ z, (decision P Fresh.field (F p i j ⟨p k, some (p j)⟩ a' b) i ⟨κ, false⟩).2 = .toward z ∧ z ≠ p j := by
  by_contra hcon
  push Not at hcon
  have g := H.geo
  obtain ⟨x, -, -, -, ⟨xB, xA⟩, -⟩ := hM
  let ρ : Fin 3 → ZMod 6 := fun m => if m = i then κ else if m = j then x - 3 else x
  have e1 : ρ i = κ := ite_eq_left rfl
  have e2 : ρ j = x - 3 := (ite_eq_right g.ij.symm).trans (ite_eq_left rfl)
  have e3 : ρ k = x := (ite_eq_right g.ik.symm).trans (ite_eq_right g.jk.symm)
  obtain ⟨-, y, hy, q⟩ := pushes (ρ := ρ) (b := b) hP hS two hc ha H hs (by rw [e2]; exact xA) (by rw [e3]; exact xB)
  refine stay_known (ρ := ρ) hS g hy.next (T := fun C => ∃ a, C = F p i j ⟨p k, some (p j)⟩ a b) ?_ ⟨_, rfl⟩ rfl
    (q (by unfold dc; rw [e3]; exact hb x xB))
  rintro _ ⟨u, rfl⟩
  refine ⟨[i, j, k], _, .cons (step_i g (Or.inr ⟨i, rfl⟩) ?_ rfl) (.cons (step_j g (Or.inr ⟨j, rfl⟩))
    (Step.one (step_k g (S' := ⟨p k, some (p j)⟩) ?_ (Or.inr ⟨k, rfl⟩) (b' := b) ?_))),
    all_in g (by simp) (by simp) (by simp), _, rfl⟩
  · rw [own_i u a']; unfold dc; rw [e1]; exact fun v hv => hcon v hv
  · unfold mvS; rw [F_k g]; exact ite_eq_left ⟨j, rfl, by rw [F_j g]⟩
  · have ed : ∀ a, dc P ρ (F p i j ⟨p k, some (p j)⟩ a b) k = (none, .stay) := fun a =>
      committed (v := p j) (by rw [F_k g])
    rw [ed]; rfl

/-- The pushed end enters `z`, and both others follow. -/
theorem leaves_push (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (hc : c ≠ 0) (ha : a' ≠ a)
    (H : First P p i j k a c A B)
    (hs : ∀ κ : ZMod 6, Keeps p j (decision P Fresh.field (F p i j ⟨p k, none⟩ 0 0) i ⟨κ, false⟩).2)
    (hb : ∀ κ, B κ → (decision P Fresh.field (F p i j ⟨p k, none⟩ a' 0) k ⟨κ, false⟩).1.getD 0 = b)
    (hd : (decision P Fresh.field (F p i j ⟨p k, some (p j)⟩ a' b) i ⟨κ, false⟩).2 = .toward z) (hz : z ≠ p j) :
    Leaves P i (shifted p i j k) (fun m => if m = j then 0 else b) (Rot j k A B) z := by
  have g := H.geo
  have hp := all_inj g.trip
  have nz := toward_next hd
  rw [F_i] at nz
  intro ρ' hρ
  have rj : Function.update ρ' i κ j = ρ' j := Function.update_of_ne g.ij.symm _ _
  have rk : Function.update ρ' i κ k = ρ' k := Function.update_of_ne g.ik.symm _ _
  have hB := (hρ k g.ik.symm).2 rfl
  obtain ⟨-, y, hy, q⟩ := pushes (ρ := Function.update ρ' i κ) (b := b) hP hS two hc ha H hs
    (by rw [rj]; exact (hρ j g.ij.symm).1 rfl) (by rw [rk]; exact hB)
  have hf := out_free g nz hz
  obtain ⟨E, r, e1, ⟨e2, e3, e4⟩, e5, e6, e7⟩ := dies g nz hz rfl (fun h => hz (Option.some.inj h).symm)
    (q (by unfold dc; rw [rk]; exact hb _ hB) z hf (away_ne hy nz)) (by unfold dc; rw [ri]; exact hd)
  have hn : ¬ Full E (p j) := by
    rintro ⟨m, hm, h⟩
    rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
    · rw [e1] at hm; exact nomatch hm
    · rw [e3] at h; exact g.ij (hp h)
    · rw [e6] at h; exact g.jk (hp h).symm
  obtain ⟨G, r', f1, f2, f3, f4⟩ := follow r e5 e6 (hf j) hn
  have bz : Fresh.Box 10 z := by obtain ⟨d, rfl⟩ := nz; exact ((g.box i).add d).mono (by norm_num)
  refine ⟨_, _, _, rfl, rfl, spot g bz hf, fun _ => rfl, fun m hm => by rw [Function.update_of_ne hm], r',
    (f4 i g.ik).1.trans e1, fun m hm => ?_, fun _ => rfl⟩
  unfold shifted
  rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
  · exact absurd rfl hm
  · rw [Function.update_of_ne g.jk, Function.update_self]
    obtain ⟨t1, t2, t3⟩ := f4 m g.jk
    exact ⟨t1.trans e2, t2.trans e3, (t3.trans e4).trans (ite_eq_left rfl).symm⟩
  · rw [Function.update_self]
    exact ⟨f1, f2, (f3.trans e7).trans (ite_eq_right g.jk.symm).symm⟩

/-- The motion that lays `(0,0)` on `v` and the direction 0 on the direction `t`, with the names `π`. -/
def layOn (v : Node) (t : ZMod 6) (π : Equiv.Perm (Fin 3)) : Motion where
  T x := v + (x.1 * (dirVec t).1 + x.2 * (dirVec (t + 1)).1, x.1 * (dirVec t).2 + x.2 * (dirVec (t + 1)).2)
  τ := t
  π := π
  add x d := by
    have h : ∀ t d : ZMod 6, dirVec (d + t) = ((dirVec d).1 * (dirVec t).1 + (dirVec d).2 * (dirVec (t + 1)).1,
      (dirVec d).1 * (dirVec t).2 + (dirVec d).2 * (dirVec (t + 1)).2) := by decide
    rw [h t d]
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  inj := by
    have h : ∀ t : ZMod 6, (dirVec t).1 * (dirVec (t + 1)).2 - (dirVec t).2 * (dirVec (t + 1)).1 = 1 := by decide
    have ht := h t
    intro x x' he
    have e := add_left_cancel he
    generalize dirVec t = u at *
    generalize dirVec (t + 1) = u' at *
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := x'
    simp only [Prod.mk.injEq] at e ⊢
    obtain ⟨e1, e2⟩ := e
    constructor
    · linear_combination u'.2 * e1 - u'.1 * e2 - (x1 - y1) * ht
    · linear_combination u.1 * e2 - u.2 * e1 - (x2 - y2) * ht

/-- **The third particle does not go far away at once**, in three rotations opposed to those of the pusher. The
hypothesis `hb` is about one later push only: it has one colour in the rotations `B`. -/
theorem first_false (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (hc : c ≠ 0) (ha : a' ≠ a)
    (H : First P p i j k a c A B) (hp2 : ∀ m, Fresh.Box 2 (p m)) (hM : Many fun κ => B κ ∧ A (κ - 3))
    (hb : ∃ b, ∀ κ, B κ → (decision P Fresh.field (F p i j ⟨p k, none⟩ a' 0) k ⟨κ, false⟩).2 = .toward (p j) →
      (decision P Fresh.field (F p i j ⟨p k, none⟩ a' 0) k ⟨κ, false⟩).1.getD 0 = b)
    {x : Node} (hs : Runs P (-1, 0) (1, 0) Every ![0, c, 0]) (hx : Goes P (-1, 0) (1, 0) Every ![0, c, 0] 0 x)
    (x0 : x ≠ (0, 0)) : False := by
  have g := H.geo
  have hp := all_inj g.trip
  have K := side_keeps hP hS two hc ha H hp2 hM
  have mA := many_left (many_swap hM)
  have mB := many_left hM
  obtain ⟨b, hb⟩ := hb
  replace hb : ∀ κ, B κ → (decision P Fresh.field (F p i j ⟨p k, none⟩ a' 0) k ⟨κ, false⟩).1.getD 0 = b := by
    intro κ hκ
    obtain ⟨u, -, -, -, uA, -⟩ := mA
    have e3 : (fun m => if m = k then κ else u) k = κ := ite_eq_left rfl
    have := (pushes (ρ := fun m => if m = k then κ else u) (b := b) hP hS two hc ha H K
      (by rw [show (if j = k then κ else u) = u from ite_eq_right g.jk]; exact uA)
      (by rw [show (if k = k then κ else u) = κ from ite_eq_left rfl]; exact hκ)).1
    unfold dc at this
    rw [e3] at this
    exact hb κ hκ this
  obtain ⟨z, hd, hz⟩ := pushed_goes hP hS two hc ha H K hb hM 0
  have L1 := leaves_push hP hS two hc ha H K hb hd hz
  have nz := toward_next hd
  rw [F_i] at nz
  have sb : ∀ m, m ≠ i → Fresh.Box 10 (shifted p i j k m) :=
    shifted_box (fun m => (g.box m).mono (by norm_num)) g.ij g.ik g.jk
  by_cases b0 : b = 0
  · -- the half-turn that exchanges the two survivors
    subst b0
    have hB : ∀ m, Fresh.Box 6 (half (p i + p j) p j k m) := half_box hp2 ⟨i, j, rfl⟩
    have H' := H.turned hB
    have g' := H'.geo
    have bk : Fresh.Box 10 (p i + p j - p k) := by
      have := hB j; rw [half_j] at this; exact this.mono (by norm_num)
    have D := fun (S : Silbot.Shape) (hS : S.head = p k) (ht : ∀ v, S.tail = some v → Nb S.head v)
        (a c : Fin (P.extra + 1)) (m : Fin 3) (κ : ZMod 6) =>
      half_dec (P := P) (a := a) (c := c) g hB (S := S) (by rw [hS]; exact hp.ne g.ik.symm)
        (by rw [hS]; exact hp.ne g.jk.symm) ht (by rw [hS]; exact (g.box k).mono (by norm_num))
        (by rw [hS]; exact bk) m κ
    have M' : Many fun κ => B (κ - 3) ∧ A (κ - 3 - 3) := Many.turn (B := fun κ => B κ ∧ A (κ - 3)) hM
    have K' := side_keeps hP hS two hc ha H'
    have hb' : ∀ κ, B (κ - 3) → (decision P Fresh.field (F (half (p i + p j) p j k) i k
        ⟨half (p i + p j) p j k j, none⟩ a' 0) j ⟨κ, false⟩).1.getD 0 = 0 := by
      intro κ hκ
      have e := D ⟨p k, none⟩ rfl (fun _ h => nomatch h) a' 0 k (κ - 3)
      rw [Equiv.swap_apply_right, sub_add_cancel,
        show (halfTurn (p i + p j) j k).sh ⟨p k, none⟩ = ⟨half (p i + p j) p j k j, none⟩ by rw [half_j]; rfl] at e
      rw [e]; exact hb _ hκ
    have K2 : ∀ κ : ZMod 6, Keeps (half (p i + p j) p j k) k (decision P Fresh.field (F (half (p i + p j) p j k) i k
        ⟨half (p i + p j) p j k j, none⟩ 0 0) i ⟨κ, false⟩).2 := by
      intro κ v hv
      have e := D ⟨p k, none⟩ rfl (fun _ h => nomatch h) 0 0 i (κ - 3)
      rw [Equiv.swap_apply_of_ne_of_ne g.ij g.ik, sub_add_cancel,
        show (halfTurn (p i + p j) j k).sh ⟨p k, none⟩ = ⟨half (p i + p j) p j k j, none⟩ by rw [half_j]; rfl] at e
      rw [e] at hv
      cases hq : (decision P Fresh.field (F p i j ⟨p k, none⟩ 0 0) i ⟨κ - 3, false⟩).2 with
      | stay => rw [hq] at hv; exact nomatch hv
      | toward u =>
        rw [hq, K _ u hq] at hv; rw [half_k]; exact (Silbot.Decision.toward.inj hv).symm
    have e := D ⟨p k, some (p j)⟩ rfl (fun v h => by obtain rfl := Option.some.inj h; exact g.kj) a' 0 i 0
    rw [Equiv.swap_apply_of_ne_of_ne g.ij g.ik, hd,
      show (halfTurn (p i + p j) j k).sh ⟨p k, some (p j)⟩ =
        ⟨half (p i + p j) p j k j, some (half (p i + p j) p j k k)⟩ by rw [half_j, half_k]; rfl] at e
    have L2 := leaves_push hP hS two hc ha H' K2 hb' (κ := 0 + 3) (z := p i + p j - z) (by rw [e]; rfl)
      (by rw [half_k]; exact fun h => hz (sub_right_injective h))
    have key : p i + p j - z = z := by
      refine one_left hP hS L1 L2 (fun m hm => ⟨?_, by simp only [ite_self]⟩) sb fun m hm => ?_
      · unfold shifted
        rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
        · exact absurd rfl hm
        · rw [Function.update_self, Function.update_of_ne g.jk, Function.update_self, half_k]; abel
        · rw [Function.update_self, Function.update_of_ne g.jk.symm, Function.update_self, half_i g]; abel
      · rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
        · exact absurd rfl hm
        · exact (many_swap hM).mono fun x hx =>
            ⟨⟨fun _ => hx.1, fun h => absurd h g.jk⟩, fun h => absurd h g.jk, fun _ => hx.2⟩
        · exact hM.mono fun x hx =>
            ⟨⟨fun h => absurd h g.jk.symm, fun _ => hx.1⟩, fun _ => hx.2, fun h => absurd h g.jk.symm⟩
    obtain ⟨d, hd⟩ := g.ji
    have e1 := congrArg Prod.fst key
    have e2 := congrArg Prod.snd key
    rw [hd] at e1 e2
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at e1 e2
    have odd : ∀ d : ZMod 6, (dirVec d).1 % 2 = 1 ∨ (dirVec d).2 % 2 = 1 := by decide
    rcases odd d with o | o <;> omega
  · -- the survivors of the straight start
    have hbc : b = c := two c 0 b hc b0
    subst hbc
    obtain ⟨t, ht⟩ := g.ji
    obtain ⟨π, π0, π1, π2⟩ : ∃ π : Equiv.Perm (Fin 3), π 0 = i ∧ π 1 = k ∧ π 2 = j := by
      have h1 := g.ij; have h2 := g.ik; have h3 := g.jk
      clear * - h1 h2 h3; revert i j k; decide
    have T0 : (layOn (p j) t π).T (0, 0) = p j := by
      change p j + ((0 : ℤ) * _ + 0 * _, (0 : ℤ) * _ + 0 * _) = p j
      simp only [zero_mul, add_zero]; exact add_zero _
    have T1 : (layOn (p j) t π).T (1, 0) = p i := by
      rw [show ((1, 0) : Node) = (0, 0) + dirVec 0 by decide, (layOn (p j) t π).add, T0, ht]
      change _ + dirVec (0 + t) = _; rw [zero_add]
    have T2 : (layOn (p j) t π).T (-1, 0) = p j + dirVec (t + 3) := by
      rw [show ((-1, 0) : Node) = (0, 0) + dirVec 3 by decide, (layOn (p j) t π).add, T0]
      change _ + dirVec (3 + t) = _; rw [add_comm 3 t]
    have L2 := straight_leaves hs hx x0 (layOn (p j) t π) (fun m => by
      fin_cases m
      · change Fresh.Box 9 ((layOn (p j) t π).T (-1, 0))
        rw [T2]; exact ((g.box j).add _).mono (by norm_num)
      · change Fresh.Box 9 ((layOn (p j) t π).T (0, 0))
        rw [T0]; exact (g.box j).mono (by norm_num)
      · change Fresh.Box 9 ((layOn (p j) t π).T (1, 0))
        rw [T1]; exact (g.box i).mono (by norm_num))
    have pj : π.symm j = 2 := by rw [← π2, Equiv.symm_apply_apply]
    have pk : π.symm k = 1 := by rw [← π1, Equiv.symm_apply_apply]
    change Leaves P (π 0) (fun m => (layOn (p j) t π).T (trio (-1, 0) (1, 0) (π.symm m)))
      (fun m => ![0, b, 0] (π.symm m)) _ _ at L2
    rw [π0] at L2
    have key : (layOn (p j) t π).T x = z := by
      refine one_left hP hS L1 L2 (fun m hm => ?_) sb fun m hm => ?_
      · unfold shifted
        rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
        · exact absurd rfl hm
        · rw [Function.update_of_ne g.jk, Function.update_self, pj, ite_eq_left rfl]; exact ⟨T1, rfl⟩
        · rw [Function.update_self, pk, ite_eq_right g.jk.symm]; exact ⟨T0, rfl⟩
      · rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
        · exact absurd rfl hm
        · exact mA.mono fun x hx => ⟨⟨fun _ => hx, fun h => absurd h g.jk⟩, trivial⟩
        · exact mB.mono fun x hx => ⟨⟨fun h => absurd h g.jk.symm, fun _ => hx⟩, trivial⟩
    obtain ⟨e, he⟩ := Enters.next (hist_runs hs) (i := 0) (R := Every) hx
    change x = (-1, 0) + dirVec e at he
    obtain ⟨d, hd'⟩ := nz
    rw [he, (layOn (p j) t π).add, T2, hd', ht, add_assoc, add_assoc] at key
    have key := add_left_cancel key
    change dirVec (t + 3) + dirVec (e + t) = dirVec t + dirVec d at key
    refine x0 (he.trans ?_)
    clear * - key
    revert t d e
    decide

end Many

/-! ## The third particle after a push stays near -/

section Near
variable {R : Fin 3 → ZMod 6 → Prop} {C : Config (P.extra + 1)} {A : ZMod 6 → Prop}

/-- **What is left for a third particle that enters a free node.** In `C` particle `j` is expanded toward `i` (in
its rotations `A`), and `i` has decided to change nothing any more; `k` is the third particle. -/
structure Near (P : Algo) (p : Fin 3 → Node) (A : ZMod 6 → Prop) (C : Config (P.extra + 1)) (i j k : Fin 3) :
    Prop where
  /-- Not in all rotations of a set `B` opposed to `A` does it enter at once a free node more than two hops from
  the pushed end. The node may depend on the rotation. Hypothesis `b`: if the third particle, in the rotations `B`,
  would push `j` after both have changed their colours, then it does so with one colour. -/
  first : ∀ B : ZMod 6 → Prop, (Many fun ρ => B ρ ∧ A (ρ - 3)) → ∀ a', a' ≠ C.colour i →
    (∃ b, ∀ ρ, B ρ → ∀ b', Next P (twice C i k a') k (p j) b' ρ → b' = b) →
    ¬ ∀ ρ, B ρ → ∃ y, (decision P Fresh.field C k ⟨ρ, false⟩).2 = .toward y ∧ (∀ m, p m ≠ y) ∧ ¬ InN2 (p i) y
  /-- If "takes 0" is opposed to `A`, the free node that it enters after both have changed their colours is within
  two hops of the pushed end, in every rotation in which it took 0. -/
  later : (Many fun ρ => Drops P C k ρ ∧ A (ρ - 3)) → ∀ a', a' ≠ C.colour i → ∀ ρ, Drops P C k ρ →
    ∀ y, (decision P Fresh.field (twice C i k a') k ⟨ρ, false⟩).2 = .toward y → (∀ m, p m ≠ y) → InN2 (p i) y

theorem as_F (h : Chain P p R C) (g : Geo p i j k) (sj : C.shape j = ⟨p j, some (p i)⟩)
    (si : (C.shape i).tail = none) (sk : (C.shape k).tail = none) (cj : C.colour j = 0) :
    C = F p i j ⟨p k, none⟩ (C.colour i) (C.colour k) := by
  have flat : ∀ m, (C.shape m).tail = none → C.shape m = ⟨p m, none⟩ := fun m hm => by
    rw [← (h.inv m).2.1, ← hm]
  obtain ⟨sh, co, al⟩ := C
  refine (Config.mk.injEq ..).mpr ⟨funext fun m => ?_, funext fun m => ?_, funext fun m => (h.inv m).1⟩ <;>
    rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
  · exact (flat _ si).trans (F_i (S := ⟨p k, none⟩) (a := co m) (b := co k)).symm
  · exact sj.trans (F_j (S := ⟨p k, none⟩) (a := co i) (b := co k) g).symm
  · exact (flat _ sk).trans (F_k (S := ⟨p m, none⟩) (a := co i) (b := co m) g).symm
  · exact (ite_eq_left rfl).symm
  · exact cj.trans (G_j (S := ⟨p k, none⟩) (a := co i) (b := co k) g).symm
  · exact (G_k (S := ⟨p m, none⟩) (a := co i) (b := co m) g).symm

theorem twice_F (g : Geo p i j k) {S : Silbot.Shape} {a a' c : Fin (P.extra + 1)} :
    twice (F p i j S a c) i k a' = F p i j S a' 0 := by
  refine (Config.mk.injEq ..).mpr ⟨rfl, funext fun m => ?_, rfl⟩
  rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
  · exact (Function.update_self (β := fun _ => Fin (P.extra + 1)) m a' _).trans (ite_eq_left rfl).symm
  · refine (Function.update_of_ne (β := fun _ => Fin (P.extra + 1)) g.ij.symm a' _).trans ?_
    refine (Function.update_of_ne (β := fun _ => Fin (P.extra + 1)) g.jk 0 _).trans ?_
    exact (G_j (S := S) g).trans (G_j (S := S) g).symm
  · refine (Function.update_of_ne (β := fun _ => Fin (P.extra + 1)) g.ik.symm a' _).trans ?_
    exact (Function.update_self (β := fun _ => Fin (P.extra + 1)) m 0 _).trans (G_k (S := S) g).symm

/-- **A third particle that enters a free node after a push enters it near the pushed end**, any start and any
history `Chain`, with the hypotheses of `third_moves` and the first steps of the straight start. -/
theorem third_near (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (h : Chain P p R C) (g : Geo p i j k) (hp2 : ∀ m, Fresh.Box 2 (p m)) (sj : C.shape j = ⟨p j, some (p i)⟩)
    (si : (C.shape i).tail = none) (sk : (C.shape k).tail = none)
    (Ri : ∀ ρ, R i ρ) (Rk : ∀ ρ, R k ρ) (hA : ∀ ρ, A ρ → R j ρ) (cj : C.colour j = 0)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (ck : C.colour k ≠ 0)
    (hi : ∀ κ, mvS C i (decision P Fresh.field C i ⟨κ, false⟩).2 = C.shape i ∧
      (decision P Fresh.field C i ⟨κ, false⟩).1.getD (C.colour i) = C.colour i)
    (M : Moves P p A C i j k) {x : Node} (hs : Runs P (-1, 0) (1, 0) Every ![0, C.colour k, 0])
    (hx : Goes P (-1, 0) (1, 0) Every ![0, C.colour k, 0] 0 x) (x0 : x ≠ (0, 0)) : Near P p A C i j k := by
  have e := as_F h g sj si sk cj
  have hp := all_inj g.trip
  have again := M.again
  generalize C.colour i = a at e hi again
  generalize C.colour k = c at e ck hs hx
  subst e
  have oi : ∀ (a a' b : Fin (P.extra + 1)) (κ : ZMod 6), decision P Fresh.field (F p i j ⟨p k, none⟩ a b) i ⟨κ, false⟩ =
      decision P Fresh.field (F p i j ⟨p k, none⟩ a' b) i ⟨κ, false⟩ := fun a a' b κ =>
    own_i (ρ := fun _ => κ) a a'
  have ok : ∀ (a b b' : Fin (P.extra + 1)) (κ : ZMod 6), decision P Fresh.field (F p i j ⟨p k, none⟩ a b) k ⟨κ, false⟩ =
      decision P Fresh.field (F p i j ⟨p k, none⟩ a b') k ⟨κ, false⟩ := fun a b b' κ =>
    own_k (ρ := fun _ => κ) g b b'
  have ke : ∀ (b : Fin (P.extra + 1)) (κ : ZMod 6),
      mvS (F p i j ⟨p k, none⟩ a b) i (decision P Fresh.field (F p i j ⟨p k, none⟩ a b) i ⟨κ, false⟩).2 = ⟨p i, none⟩ →
      Keeps p j (decision P Fresh.field (F p i j ⟨p k, none⟩ 0 b) i ⟨κ, false⟩).2 := by
    intro b κ hd v hv
    rw [oi 0 a] at hv
    exact keeps_of g hd (fun h => by have := toward_next h; rw [F_i] at this; exact this) hv
  have aw : ∀ {S : Silbot.Shape} {a b : Fin (P.extra + 1)} {κ : ZMod 6} {y : Node}, S.head = p k →
      (decision P Fresh.field (F p i j S a b) k ⟨κ, false⟩).2 = .toward y → (∀ m, p m ≠ y) → ¬ InN2 (p i) y →
      Away p i k y := fun hS hd hf hn => ⟨hf, by have := toward_next hd; rw [F_k g, hS] at this; exact this, hn⟩
  refine ⟨fun B hM a' ha hb hcon => ?_, fun hM a' ha ρ hρ y hd hf => ?_⟩
  · rw [G_i] at ha
    rw [twice_F g] at hb
    obtain ⟨b, hb⟩ := hb
    refine first_false (a := a) (a' := a') (c := c) (A := A) (B := B) hP hS two ck ha
      ⟨g, h.mono ?_, fun κ => ⟨?_, ?_⟩, fun κ hκ => ?_⟩ hp2 hM
      ⟨b, fun κ hκ hd => hb κ hκ _ ⟨hd, by rw [G_k g]⟩⟩ hs hx x0
    · intro m κ hκ
      rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
      exacts [Ri κ, hA κ (hκ.1 rfl), Rk κ]
    · exact ke c κ ((hi κ).1.trans F_i)
    · rw [oi 0 a]; exact (hi κ).2
    · obtain ⟨y, h1, h2, h3⟩ := hcon κ hκ
      exact ⟨y, aw rfl h1 h2 h3, by rw [ok a 0 c]; exact h1⟩
  · by_contra hn
    rw [G_i] at ha
    rw [twice_F g] at hd
    obtain ⟨σ, -, -, -, ⟨-, hσ⟩, -⟩ := id hM
    have re : recoloured (F p i j ⟨p k, none⟩ a c) k 0 = F p i j ⟨p k, none⟩ a 0 :=
      (Config.mk.injEq ..).mpr ⟨rfl, congrArg Config.colour
        (F_up (S := ⟨p k, none⟩) (S' := ⟨p k, none⟩) (a := a) (b := c) (b' := 0) g).symm, rfl⟩
    rw [re] at again
    have hka : decision P Fresh.field (F p i j ⟨p k, none⟩ a 0) k ⟨ρ, false⟩ = (some 0, .stay) := (ok a 0 c ρ).trans hρ
    let r : Fin 3 → ZMod 6 := fun m => if m = i then 0 else if m = j then σ - 3 else ρ
    have r1 : r i = 0 := ite_eq_left rfl
    have r2 : r j = σ - 3 := (ite_eq_right g.ij.symm).trans (ite_eq_left rfl)
    have r3 : r k = ρ := (ite_eq_right g.ik.symm).trans (ite_eq_right g.jk.symm)
    obtain ⟨g1, g2⟩ := again hM 0
    have g3 := ke 0 0 (g1.trans F_i)
    rw [oi a 0] at g2
    refine later_round (ρ := r) (a := a) (a' := a') hP hS g two ha (aw rfl hd hf hn) (fun b hb => ?_)
      (by unfold dc; rw [r1]; exact g3) (by unfold dc; rw [r1]; exact g2) (by unfold dc; rw [r3]; exact hka)
      (by unfold dc; rw [r3]; exact hd)
    have q0 : At P p r b (F p i j ⟨p k, none⟩ a c) := h.reached hb fun m => by
      rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
      exacts [Ri _, by rw [r2]; exact hA _ hσ, Rk _]
    have s1 : Step P r (fun v => ∃ m, v = p m) (F p i j ⟨p k, none⟩ a c) k (F p i j ⟨p k, none⟩ a 0) := by
      have e : dc P r (F p i j ⟨p k, none⟩ a c) k = (some 0, .stay) := by unfold dc; rw [r3]; exact hρ
      exact step_k g (S' := ⟨p k, none⟩) (by rw [e]; unfold mvS; rw [F_k g]) ⟨k, rfl⟩ (by rw [e]; rfl)
    have s2 : Step P r (fun v => ∃ m, v = p m) (F p i j ⟨p k, none⟩ a 0) i (F p i j ⟨p k, none⟩ a' 0) := by
      have := turn_i (ρ := r) (V := fun v => ∃ m, v = p m) g (S := ⟨p k, none⟩) (x := 0)
        (by unfold dc; rw [r1]; exact g3) ⟨i, rfl⟩ a
      rwa [show (dc P r (F p i j ⟨p k, none⟩ 0 0) i).1.getD a = a' from
        two a' a _ ha (by unfold dc; rw [r1]; exact g2)] at this
    have nb : ¬ ∃ m, b = p m := fun ⟨m, hm⟩ => hb m hm.symm
    exact s2.at nb (s1.at nb q0)

/-- **A third particle that makes one decision in the rotations `B`** (`h1`, `h2`, as in `Moves.enters`) enters one
free node within two hops of the pushed end, at once or after both have changed their colours once. -/
theorem Near.enters (N : Near P p A C i j k) (M : Moves P p A C i j k) {B : ZMod 6 → Prop}
    (hM : Many fun ρ => B ρ ∧ A (ρ - 3)) {a' : Fin (P.extra + 1)} (ha : a' ≠ C.colour i)
    (h1 : ∃ d, ∀ ρ, B ρ → decision P Fresh.field C k ⟨ρ, false⟩ = d)
    (h2 : ∃ d, ∀ ρ, B ρ → decision P Fresh.field (twice C i k a') k ⟨ρ, false⟩ = d) :
    (∃ y, InN2 (p i) y ∧ (∀ m, p m ≠ y) ∧ ∀ ρ, B ρ → (decision P Fresh.field C k ⟨ρ, false⟩).2 = .toward y) ∨
      (∀ ρ, B ρ → Drops P C k ρ) ∧ ∃ y, InN2 (p i) y ∧ (∀ m, p m ≠ y) ∧
        ∀ ρ, B ρ → (decision P Fresh.field (twice C i k a') k ⟨ρ, false⟩).2 = .toward y := by
  obtain ⟨ρ, -, -, -, ⟨hρ, -⟩, -⟩ := id hM
  rcases M.enters hM ha h1 h2 with H | ⟨H, H'⟩
  · obtain ⟨y, hy, hf⟩ := H ρ hρ
    obtain ⟨d, hd⟩ := h1
    have all : ∀ κ, B κ → (decision P Fresh.field C k ⟨κ, false⟩).2 = .toward y := fun κ hκ => by
      rw [hd κ hκ, ← hd ρ hρ]; exact hy
    refine Or.inl ⟨y, ?_, hf, all⟩
    by_contra hn
    obtain ⟨d', hd'⟩ := h2
    refine N.first B hM a' ha ⟨d'.1.getD ((twice C i k a').colour k), fun κ hκ b' hb' => ?_⟩
      fun κ hκ => ⟨y, all κ hκ, hf, hn⟩
    rw [← hb'.2, hd' κ hκ]
  · obtain ⟨y, hy, hf⟩ := H' ρ hρ
    obtain ⟨d, hd⟩ := h2
    exact Or.inr ⟨H, y, N.later (hM.mono fun κ hκ => ⟨H κ hκ.1, hκ.2⟩) a' ha ρ (H ρ hρ) y hy hf, hf,
      fun κ hκ => by rw [hd κ hκ, ← hd ρ hρ]; exact hy⟩

/-- **If the middle pushes in every rotation**, no hypothesis on later decisions is needed: in some rotation the
third particle does not enter at once a free node more than two hops from the pushed end. -/
theorem Near.some_near (N : Near P p (fun _ => True) C i j k) (h2 : P.colours = 2) {a' : Fin (P.extra + 1)}
    (ha : a' ≠ C.colour i) : ∃ ρ : ZMod 6, ∀ y, (decision P Fresh.field C k ⟨ρ, false⟩).2 = .toward y →
      (∀ m, p m ≠ y) → InN2 (p i) y := by
  by_contra hcon
  push Not at hcon
  obtain ⟨b, hb⟩ := six_colours (n := P.extra) h2 fun ρ =>
    (decision P Fresh.field (twice C i k a') k ⟨ρ, false⟩).1.getD ((twice C i k a').colour k)
  refine N.first _ (hb.mono fun ρ hρ => ⟨hρ, trivial⟩) a' ha ⟨b, fun ρ hρ b' hb' => hb'.2.symm.trans hρ⟩
    fun ρ _ => ?_
  obtain ⟨y, h1, h2, h3⟩ := hcon ρ
  exact ⟨y, h1, h2, h3⟩

end Near
end Frame

end TwoColourThirdEnters

section Results
open TwoColourMarkedPush TwoColourBothMarked TwoColourBentOpen TwoColourSearching TwoColourSecondOpen
open TwoColourTwoPushes TwoColourThirdActs TwoColourThirdMoves TwoColourThirdEnters
open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourOpens TwoColourFixedTarget
variable (P : Algo) (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
  {c : Fin (P.extra + 1)} {x r : Node} {f : ZMod 6}

include hP hS

/-- **Item (1), the end on `r` is the third particle.** Two colours; the hypotheses of `twoColourThirdMoves_origin`.
After the middle has pushed the end on the origin, which then only changed its colour, to `a`, the end on `r` does
not enter a free node more than two hops from the origin: not at once in three rotations opposed to `A`, and not
after both ends have recoloured. For every start `r` and both colours `a`. -/
theorem twoColourThirdEnters_origin (h2 : P.colours = 2) (h3 : Marks P (-1, 0) (1, 0) c) (hc : c ≠ 0)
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
    Near P (trio r (1, 0)) A (recoloured (shoved P r ![c, c, 0] 2 1 0) 1 a) 1 2 0 := by
  have M := twoColourThirdMoves_origin P hP hS h2 h3 hc hx h0 hr hm hm2 hA hne hi
  have H0 := Chain.hist (hist_shoved (runs_both hm hm2) (i := 1) (j := 2) (by decide)
    (show Nb (1, 0) (0, 0) by decide) hA)
  have H1 : Chain P (trio r (1, 0)) (But 2 A) (recoloured (shoved P r ![c, c, 0] 2 1 0) 1 a) := by
    have := H0.act (m := 1) (S := (shoved P r ![c, c, 0] 2 1 0).shape 1) (c := a) rfl (H0.inv 1).2
      fun ρ _ => hi ρ
    rw [Function.update_eq_self] at this
    exact this
  have g : Geo (trio r (1, 0)) 1 2 0 := ⟨far_trip hr, fun m => (far_box hr m).mono (by norm_num), by decide,
    by decide, by decide, show Nb (1, 0) (0, 0) by decide, (far_nb hr).symm, by
      change ¬ Nb (0, 0) r; rcases hr with rfl | rfl | rfl <;> decide⟩
  refine third_near hP hS H1 g (far_box hr) rfl rfl rfl (but_ne (by decide)) (but_ne (by decide))
    (fun ρ hρ _ => hρ) rfl (other h2) hc (fun κ => ?_) M (runs_one Every h3) ⟨f, trivial, hx⟩ h0
  have own := H0.own (all_inj (far_trip hr)) (fun m => (far_box hr m).mono (by norm_num)) 1 a κ
  change decision P Fresh.field (recoloured (shoved P r ![c, c, 0] 2 1 0) 1 a) 1 _ = _ at own
  obtain ⟨e1, e2⟩ := hi κ
  rw [own]
  refine ⟨e1, ?_⟩
  have ca : (recoloured (shoved P r ![c, c, 0] 2 1 0) 1 a).colour 1 = a := by simp [recoloured]
  rw [ca]
  cases hd : (decision P Fresh.field (shoved P r ![c, c, 0] 2 1 0) 1 ⟨κ, false⟩).1 with
  | none => rfl
  | some b => rw [hd] at e2; exact e2

/-- **Item (1), the end on the origin is the third particle.** The same with the two ends exchanged: the middle
pushed the end on `r`, and the end on the origin does not enter a free node more than two hops from `r`. -/
theorem twoColourThirdEnters_far (h2 : P.colours = 2) (h3 : Marks P (-1, 0) (1, 0) c) (hc : c ≠ 0)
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
    Near P (trio r (1, 0)) A (recoloured (shoved P r ![c, c, 0] 2 0 0) 0 a) 0 2 1 := by
  have M := twoColourThirdMoves_far P hP hS h2 h3 hc hx h0 hr hm hm2 hA hne hi
  have H0 := Chain.hist (hist_shoved (runs_both hm hm2) (i := 0) (j := 2) (by decide) (far_nb hr) hA)
  have H1 : Chain P (trio r (1, 0)) (But 2 A) (recoloured (shoved P r ![c, c, 0] 2 0 0) 0 a) := by
    have := H0.act (m := 0) (S := (shoved P r ![c, c, 0] 2 0 0).shape 0) (c := a) rfl (H0.inv 0).2
      fun ρ _ => hi ρ
    rw [Function.update_eq_self] at this
    exact this
  have g : Geo (trio r (1, 0)) 0 2 1 := ⟨far_trip hr, fun m => (far_box hr m).mono (by norm_num), by decide,
    by decide, by decide, far_nb hr, show Nb (0, 0) (1, 0) by decide, by
      change ¬ Nb r (0, 0); rcases hr with rfl | rfl | rfl <;> decide⟩
  refine third_near hP hS H1 g (far_box hr) rfl rfl rfl (but_ne (by decide)) (but_ne (by decide))
    (fun ρ hρ _ => hρ) rfl (other h2) hc (fun κ => ?_) M (runs_one Every h3) ⟨f, trivial, hx⟩ h0
  have own := H0.own (all_inj (far_trip hr)) (fun m => (far_box hr m).mono (by norm_num)) 0 a κ
  change decision P Fresh.field (recoloured (shoved P r ![c, c, 0] 2 0 0) 0 a) 0 _ = _ at own
  obtain ⟨e1, e2⟩ := hi κ
  rw [own]
  refine ⟨e1, ?_⟩
  have ca : (recoloured (shoved P r ![c, c, 0] 2 0 0) 0 a).colour 0 = a := by simp [recoloured]
  rw [ca]
  cases hd : (decision P Fresh.field (shoved P r ![c, c, 0] 2 0 0) 0 ⟨κ, false⟩).1 with
  | none => rfl
  | some b => rw [hd] at e2; exact e2

end Results

end MobilityMatters.Survey.BlackHoleSearchAmoebots

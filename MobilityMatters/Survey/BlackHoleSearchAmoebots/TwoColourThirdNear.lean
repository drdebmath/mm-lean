module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourThirdEnters

@[expose] public section

/-!
# Two-colour stayers and the exact goal: in how many rotations the third particle goes far away at once

Hub task #7480 (continues #7474, #7468 and #7463). Model: `ParticleModel.lean`, unchanged, with its declared
restrictions (three particles, no Δ start, "exact" means that every survivor names the black hole), rotations
fixed for the run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1, Theorem 4 (p. 6); the rule that an expanded
particle contracts into its target as soon as that is free is on pp. 3-4 (PDF pages). *`P` solves* means: `P`
solves the exact goal on every admitted world. The start is `r, (0,0), (1,0)` with `Far r`: particle 0 (the end on
`r`), particle 1 (the end on the origin), the middle particle 2 on `(1,0)`.

Names of hypotheses (as in `TwoColourThirdEnters.lean`). `hP`: `OneSearches P`. `h2`: two colours. `h3`, `hx`, `h0`:
the straight start `(-1,0), (0,0), (1,0)` is opened by the middle with colour `c`, and the end on `(-1,0)` enters the
free node `x ≠ (0,0)` in rotation `f`. `hc`: `c ≠ 0`. `hm`, `hm2`: the end on the origin, then the end on `r`, takes
`c`, in every rotation. `hA`: in the rotations `A` the middle pushes an end and keeps colour 0. `hi`: in every
rotation that pushed end does not move and then has the colour `a`. The third particle is the other end. A rotation
`ρ` of the third particle is *opposed* if `ρ - 3` is in `A`. *Far*: free, and more than two hops from the pushed end.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY |
| Theorem 4 for stayers | `twoColourExact_left_stay` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| row `obligation_lb_DiLuna2026Proximity_exact_1` | - | NOT PROVED here: it needs `thm4` |
| item (3), part: the end on `r` enters far nodes at once in at most three opposed rotations, in at most two if `x = (-2,0)`; every `r`, both colours `a`; later pushes may have colours that depend on the rotation: `Wide` | `twoColourThirdNear_origin` | PROVED (CONDITIONAL: `P` solves; `hP`; `h2`; `h3`, `hx`, `h0`, `hc`; `Far r`; `hm`, `hm2`; `hA`; `hi`) |
| the same with the ends exchanged | `twoColourThirdNear_far` | PROVED (CONDITIONAL: as before) |
| the same for any start and history, either end | `TwoColourThirdNear.third_wide` | PROVED (CONDITIONAL: `P` solves; `hP`; two colours; `Chain`, `Geo`; the first steps of the straight start) |
| if the middle pushes in all six rotations: in three rotations at least the third particle enters no far node at once, in four if `x = (-2,0)` | `TwoColourThirdNear.Wide.near` | PROVED (CONDITIONAL: `Wide` with every rotation in `A`) |
| not in the source: two holes for the same two survivors, one rotation of each: a lone survivor names one of the two | `TwoColourThirdNear.one_good` | PROVED (CONDITIONAL: `hP`; `P` solves) |
| item (3), rest: far entries in one or two opposed rotations, and in three if `x ≠ (-2,0)` and the later colours differ | - | NOT PROVED |
| item (1): `y` at two hops, `x = (-2,1), (-2,0), (-1,-1)` | - | NOT EXCLUDED: the search finds passing rules, see below |
| items (2), (4) | - | NOT PROVED (not attempted) |

`Near.first` (#7474) excludes a far entry in all of three opposed rotations if a later push has one colour in them
(hypothesis `b`). `Wide` has no such hypothesis: (`few`) not in four opposed rotations; (`ahead`) not in three if
`x = (-2,0)`; (`zeros`) if `x` is not next to the origin and there are three, then after both ends have changed
their colours the third particle would push with colour 0 in at most one of them. **No survey row is proved here,
and Theorem 4 is not refuted here.** If no rule solves every admitted world, the theorems are vacuous; their
content is that the rules outside their conclusions fail.

## The argument

Let `i` be the pushed end, `j` the pusher, `k` the third particle. By #7474 (`first_round`, `side_keeps`, `pushes`)
`k` comes back from its far node with colour 0, `i` takes its other colour in place, and `k` pushes `j`. Then `i`
enters a free node `z`, and `j`, `k` follow (`goes_one`); `i` is taken in the rotation 0, and then `z` depends only
on the colour of that push.
1. *One rotation is enough (`one_good`).* If the same two survivors belong to two holes, one of them dies on one of
   the two; the other, alone, stays and names it. So its fixed path leads, in its rotation, to one of the two.
2. *Colour 0 (`value_zero`).* The half-turn that exchanges the survivors gives the second hole. In the rotation `κ`
   of `k` the path of the lone particle is `z - p j` or `p i - z`.
3. *Colour `c` (`value_c`).* The survivors of the straight start give the second hole. The pusher has three
   rotations and only two fit, so the path of the lone particle, in the rotation `κ`, leads from `p j` to `z` or to
   the target of the straight start.
4. *Counting (`first_wide`).* Different rotations turn the one path into different displacements of equal length.
   The four possible ones (`spots`) never have equal length when they are different (`spots_four`); for
   `x = (-2,0)` no three of them are different and equally long (`spots_three`).

## Search

The program of #7474 (two colours, rules that decide alike in all rotations, a lone particle stays, one activation
at a time), with the decisions of pairs of survivors tried first: `ownscratch/lane5/7480/w2.cpp`, about 4
CPU-minutes. The cases are `y`
at two hops, entered at once, with `x = (-2,1), (-2,0), (-1,-1)`: all starts `r`, both ends, both `a`, both colours
after the entry, 144 in all.
* Up to two new nodes: a rule passes in all 144 cases. In #7474 they had reached the limit.
* Up to three new nodes, limit 2.4 s: 138 pass, 6 reach the limit (all with `x = (-1,-1)`, `a = 1`), none is
  contradictory.
So a proof of item (1) needs a longer history (rotations that decide differently only add rules). That a passing rule solves is
not claimed, and nothing in the proofs rests on the search.
Import closure: 61 files (budget 72), by `scripts/check_closure.py`.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace TwoColourThirdNear

open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourOpens TwoColourSearching
open TwoColourFixedTarget TwoColourBentOpen TwoColourSecondOpen TwoColourBothMarked TwoColourMarkedPush
open TwoColourTwoPushes TwoColourThirdActs TwoColourThirdMoves TwoColourThirdEnters

/-! ## One path in several rotations -/

/-- The square of the length of a displacement. -/
def len (v : Node) : ℤ := v.1 * v.1 + v.1 * v.2 + v.2 * v.2

theorem disp_len (a b : ZMod 6) (l : List (ZMod 6)) : len (Fresh.disp a l) = len (Fresh.disp b l) := by
  have H : ∀ n : ℕ, len (Fresh.disp (a + n) l) = len (Fresh.disp a l) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ, ← add_assoc, disp_succ, ← ih]; simp only [len]; ring
  have e : a + ((b - a).val : ZMod 6) = b := by rw [ZMod.natCast_zmod_val]; abel
  rw [← H (b - a).val, e]

/-- The four displacements from the rear survivor to the possible holes: `t` is the direction from it to the
front survivor, `d` and `d'` are the directions in which the pushed end leaves (colour 0, colour `c`), `e` that of
the target in the straight start. -/
def spots (t d d' e : ZMod 6) : Finset Node :=
  {dirVec t + dirVec d, -dirVec d, dirVec t + dirVec d', dirVec (t + 3) + dirVec (e + t)}

theorem spots_four : ∀ t d d' e : ZMod 6, (spots t d d' e).card = 4 →
    ¬ ∀ u ∈ spots t d d' e, len u = len (-dirVec d) := by decide +kernel

theorem spots_three : ∀ t d d' : ZMod 6, ∀ u ∈ spots t d d' 3, ∀ v ∈ spots t d d' 3, ∀ w ∈ spots t d d' 3,
    u ≠ v → u ≠ w → v ≠ w → len u = len v → len u ≠ len w := by decide +kernel

theorem spots_zeros : ∀ t d d' e : ZMod 6, e = 2 ∨ e = 3 ∨ e = 4 → ∀ w ∈ spots t d d' e,
    ¬ (dirVec t + dirVec d ≠ -dirVec d ∧ w ≠ dirVec t + dirVec d ∧ w ≠ -dirVec d ∧
      len (dirVec t + dirVec d) = len w ∧ len (-dirVec d) = len w) := by decide +kernel

/-! ## Two survivors with single rotations -/

section Pair
variable {P : Algo}

/-- **Two holes for the same survivors: one of them is named by a lone particle.** As `one_left`, for one rotation
of each survivor instead of three. -/
theorem one_good (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w) {i : Fin 3}
    {u u' : Fin 3 → Node} {a a' : Fin 3 → Fin (P.extra + 1)} {S S' : Fin 3 → ZMod 6 → Prop} {y y' : Node}
    (h : Leaves P i u a S y) (h' : Leaves P i u' a' S' y') (hu : ∀ m, m ≠ i → u' m = u m ∧ a' m = a m)
    (hb : ∀ m, m ≠ i → Fresh.Box 10 (u m)) (hne : y' ≠ y) {ρ : Fin 3 → ZMod 6}
    (hρ : ∀ m, m ≠ i → S m (ρ m) ∧ S' m (ρ m)) : ∃ j, j ≠ i ∧ (P.out (seesNobody _)).Nonempty ∧
      ∀ l ∈ P.out (seesNobody _), u j + Fresh.disp (ρ j) l = y ∨ u j + Fresh.disp (ρ j) l = y'  := TwoColourMarkedPush.markedPush_one_good hP hS h h' hu hb hne hρ

end Pair

/-! ## The third particle has pushed in one rotation -/

section Push
variable {P : Algo} {p : Fin 3 → Node} {i j k : Fin 3} {a a' b c : Fin (P.extra + 1)} {A B : ZMod 6 → Prop}
  {κ : ZMod 6} {x z : Node}

/-- The colour with which the third particle, back on its node, pushes in the rotation `κ`. -/
def pushColour (P : Algo) (p : Fin 3 → Node) (i j k : Fin 3) (a' : Fin (P.extra + 1)) (κ : ZMod 6) :
    Fin (P.extra + 1) := (decision P Fresh.field (F p i j ⟨p k, none⟩ a' 0) k ⟨κ, false⟩).1.getD 0

/-- What the pushed end does then, in the rotation 0. -/
def leaving (P : Algo) (p : Fin 3 → Node) (i j k : Fin 3) (a' b : Fin (P.extra + 1)) : Silbot.Decision :=
  (decision P Fresh.field (F p i j ⟨p k, some (p j)⟩ a' b) i ⟨0, false⟩).2

theorem in_one (H : First P p i j k a c A B) (hB : B κ) : First P p i j k a c A (· = κ) :=
  ⟨H.geo, H.chain.mono fun _ _ h => ⟨h.1, fun hm => by rw [h.2 hm]; exact hB⟩, H.rest,
    fun _ h => h ▸ H.goes κ hB⟩

/-- `pushed_goes` for a push in one rotation. -/
theorem goes_one (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (hc : c ≠ 0) (ha : a' ≠ a)
    (H : First P p i j k a c A B)
    (hs : ∀ κ : ZMod 6, Keeps p j (decision P Fresh.field (F p i j ⟨p k, none⟩ 0 0) i ⟨κ, false⟩).2)
    (hB : B κ) (hA : A (κ - 3)) (hb : pushColour P p i j k a' κ = b) :
    ∃ z, leaving P p i j k a' b = .toward z ∧ z ≠ p j := by
  by_contra hcon
  push Not at hcon
  have g := H.geo
  let ρ : Fin 3 → ZMod 6 := fun m => if m = i then 0 else if m = j then κ - 3 else κ
  have e1 : ρ i = 0 := ite_eq_left rfl
  have e2 : ρ j = κ - 3 := (ite_eq_right g.ij.symm).trans (ite_eq_left rfl)
  have e3 : ρ k = κ := (ite_eq_right g.ik.symm).trans (ite_eq_right g.jk.symm)
  obtain ⟨-, y, hy, q⟩ := pushes (ρ := ρ) (b := b) hP hS two hc ha H hs (by rw [e2]; exact hA) (by rw [e3]; exact hB)
  refine stay_known (ρ := ρ) hS g hy.next (T := fun C => ∃ a, C = F p i j ⟨p k, some (p j)⟩ a b) ?_ ⟨_, rfl⟩ rfl
    (q (by unfold dc; rw [e3]; exact hb))
  rintro _ ⟨u, rfl⟩
  refine ⟨[i, j, k], _, .cons (step_i g (Or.inr ⟨i, rfl⟩) ?_ rfl) (.cons (step_j g (Or.inr ⟨j, rfl⟩))
    (Step.one (step_k g (S' := ⟨p k, some (p j)⟩) ?_ (Or.inr ⟨k, rfl⟩) (b' := b) ?_))),
    all_in g (by simp) (by simp) (by simp), _, rfl⟩
  · rw [own_i u a']; unfold dc; rw [e1]; exact fun v hv => hcon v hv
  · unfold mvS; rw [F_k g]; exact ite_eq_left ⟨j, rfl, by rw [F_j g]⟩
  · have ed : ∀ a, dc P ρ (F p i j ⟨p k, some (p j)⟩ a b) k = (none, .stay) := fun a =>
      committed (v := p j) (by rw [F_k g])
    rw [ed]; rfl

theorem shifted_j (g : Geo p i j k) : shifted p i j k j = p i := by
  unfold shifted; rw [Function.update_of_ne g.jk, Function.update_self]

theorem shifted_k : shifted p i j k k = p j := by unfold shifted; rw [Function.update_self]

/-- **A push with colour 0**: the two survivors have the same colour, the half-turn exchanges them, and so the
rear one, alone, names one of two nodes. -/
theorem value_zero (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (hc : c ≠ 0) (ha : a' ≠ a)
    (H : First P p i j k a c A B) (hp2 : ∀ m, Fresh.Box 2 (p m))
    (K : ∀ κ : ZMod 6, Keeps p j (decision P Fresh.field (F p i j ⟨p k, none⟩ 0 0) i ⟨κ, false⟩).2)
    (hB : B κ) (hA : A (κ - 3)) (hb : pushColour P p i j k a' κ = 0)
    (hd : leaving P p i j k a' 0 = .toward z) (hz : z ≠ p j) : (P.out (seesNobody _)).Nonempty ∧
      ∀ l ∈ P.out (seesNobody _), Fresh.disp κ l = z - p j ∨ Fresh.disp κ l = p i - z := by
  have g := H.geo
  have hp := all_inj g.trip
  have H1 := in_one H hB
  unfold leaving at hd
  have L1 := leaves_push hP hS two hc ha H1 K (b := 0) (fun κ' h => by rw [h]; exact hb) hd hz
  have hB6 : ∀ m, Fresh.Box 6 (half (p i + p j) p j k m) := half_box hp2 ⟨i, j, rfl⟩
  have H' := H1.turned hB6
  have bk : Fresh.Box 10 (p i + p j - p k) := by
    have := hB6 j; rw [half_j] at this; exact this.mono (by norm_num)
  have D := fun (S : Silbot.Shape) (hS : S.head = p k) (ht : ∀ v, S.tail = some v → Nb S.head v)
      (a c : Fin (P.extra + 1)) (m : Fin 3) (κ : ZMod 6) =>
    half_dec (P := P) (a := a) (c := c) g hB6 (S := S) (by rw [hS]; exact hp.ne g.ik.symm)
      (by rw [hS]; exact hp.ne g.jk.symm) ht (by rw [hS]; exact (g.box k).mono (by norm_num))
      (by rw [hS]; exact bk) m κ
  have hb' : ∀ κ', κ' - 3 = κ → (decision P Fresh.field (F (half (p i + p j) p j k) i k
      ⟨half (p i + p j) p j k j, none⟩ a' 0) j ⟨κ', false⟩).1.getD 0 = 0 := by
    intro κ' hκ
    have e := D ⟨p k, none⟩ rfl (fun _ h => nomatch h) a' 0 k (κ' - 3)
    rw [Equiv.swap_apply_right, sub_add_cancel,
      show (halfTurn (p i + p j) j k).sh ⟨p k, none⟩ = ⟨half (p i + p j) p j k j, none⟩ by rw [half_j]; rfl] at e
    rw [e, hκ]; exact hb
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
  have hne : p i + p j - z ≠ z := by
    intro key
    obtain ⟨d, hd⟩ := g.ji
    have e1 := congrArg Prod.fst key
    have e2 := congrArg Prod.snd key
    rw [hd] at e1 e2
    simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at e1 e2
    have odd : ∀ d : ZMod 6, (dirVec d).1 % 2 = 1 ∨ (dirVec d).2 % 2 = 1 := by decide
    rcases odd d with o | o <;> omega
  have bk3 : κ - 3 - 3 = κ := (by decide : ∀ κ : ZMod 6, κ - 3 - 3 = κ) κ
  obtain ⟨m, hm, ne, hl⟩ := one_good hP hS L1 L2 (fun m hm => ⟨by
      rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
      · exact absurd rfl hm
      · rw [shifted_j g, shifted_k (p := half (p i + p m) p m k) (i := i) (j := k), half_k]; abel
      · rw [shifted_k, shifted_j H'.geo, half_i g]; abel, by simp only [ite_self]⟩)
    (shifted_box (fun m => (g.box m).mono (by norm_num)) g.ij g.ik g.jk) hne
    (ρ := fun m => if m = j then κ - 3 else κ) fun m hm => by
      rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
      · exact absurd rfl hm
      · simp only [↓reduceIte]
        exact ⟨⟨fun _ => hA, fun h => absurd h g.jk⟩, fun h => absurd h g.jk, fun _ => bk3⟩
      · simp only [g.jk.symm, ↓reduceIte]
        exact ⟨⟨fun h => absurd h g.jk.symm, fun _ => rfl⟩, fun _ => hA, fun h => absurd h g.jk.symm⟩
  refine ⟨ne, fun l h => ?_⟩
  have hl := hl l h
  rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
  · exact absurd rfl hm
  · simp only [↓reduceIte, shifted_j g] at hl
    have o := Fresh.disp_opp (κ - 3) l
    rw [sub_add_cancel] at o
    rw [o]
    rcases hl with hl | hl
    · exact Or.inr (by rw [← hl]; abel)
    · refine Or.inl ?_
      rw [eq_sub_of_add_eq' hl]; abel
  · simp only [g.jk.symm, ↓reduceIte, shifted_k] at hl
    rcases hl with hl | hl
    · exact Or.inl (eq_sub_of_add_eq' hl)
    · exact Or.inr (by rw [eq_sub_of_add_eq' hl]; abel)

/-- **A push with colour `c`**: the survivors of the straight start, so again the rear one, alone, names one of two
nodes. Here `t` is the direction from the pusher to the pushed end. -/
theorem value_c (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (hc : c ≠ 0) (ha : a' ≠ a)
    (H : First P p i j k a c A B) (mA : Many A)
    (K : ∀ κ : ZMod 6, Keeps p j (decision P Fresh.field (F p i j ⟨p k, none⟩ 0 0) i ⟨κ, false⟩).2)
    (hB : B κ) (hb : pushColour P p i j k a' κ = c)
    (hd : leaving P p i j k a' c = .toward z) (hz : z ≠ p j)
    (hs : Runs P (-1, 0) (1, 0) Every ![0, c, 0]) (hx : Goes P (-1, 0) (1, 0) Every ![0, c, 0] 0 x)
    (x0 : x ≠ (0, 0)) {t e : ZMod 6} (ht : p i = p j + dirVec t) (he : x = (-1, 0) + dirVec e) :
    (P.out (seesNobody _)).Nonempty ∧ ∀ l ∈ P.out (seesNobody _),
      Fresh.disp κ l = z - p j ∨ Fresh.disp κ l = dirVec (t + 3) + dirVec (e + t) := by
  have g := H.geo
  unfold leaving at hd
  have nz := toward_next hd
  rw [F_i] at nz
  have L1 := leaves_push hP hS two hc ha (in_one H hB) K (b := c) (fun κ' h => by rw [h]; exact hb) hd hz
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
  have Tx : (layOn (p j) t π).T x = p j + (dirVec (t + 3) + dirVec (e + t)) := by
    rw [he, (layOn (p j) t π).add, T2, add_assoc]; rfl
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
    (fun m => ![0, c, 0] (π.symm m)) _ _ at L2
  rw [π0, Tx] at L2
  have hne : p j + (dirVec (t + 3) + dirVec (e + t)) ≠ z := by
    intro key
    obtain ⟨d, hd'⟩ := nz
    rw [hd', ht, add_assoc] at key
    have key := add_left_cancel key
    refine x0 (he.trans ?_)
    clear * - key
    revert t d e
    decide
  have good := fun α (hα : A α) => one_good hP hS L1 L2 (fun m hm => by
      rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
      · exact absurd rfl hm
      · rw [shifted_j g, pj, ite_eq_left rfl]; exact ⟨T1, rfl⟩
      · rw [shifted_k, pk, ite_eq_right g.jk.symm]; exact ⟨T0, rfl⟩)
    (shifted_box (fun m => (g.box m).mono (by norm_num)) g.ij g.ik g.jk) hne
    (ρ := fun m => if m = j then α else κ) fun m hm => by
      rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
      · exact absurd rfl hm
      · simp only [↓reduceIte]; exact ⟨⟨fun _ => hα, fun h => absurd h g.jk⟩, trivial⟩
      · simp only [g.jk.symm, ↓reduceIte]; exact ⟨⟨fun h => absurd h g.jk.symm, fun _ => rfl⟩, trivial⟩
  obtain ⟨α, -, -, -, hα, -⟩ := id mA
  refine ⟨(good α hα).choose_spec.2.1, fun l h => ?_⟩
  by_contra hcon
  have front : ∀ α, A α → p i + Fresh.disp α l = z ∨
      p i + Fresh.disp α l = p j + (dirVec (t + 3) + dirVec (e + t)) := by
    intro α hα
    obtain ⟨m, hm, -, hl⟩ := good α hα
    have hl := hl l h
    rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
    · exact absurd rfl hm
    · simpa only [↓reduceIte, shifted_j g] using hl
    · simp only [g.jk.symm, ↓reduceIte, shifted_k] at hl
      refine absurd ?_ hcon
      rcases hl with hl | hl
      · exact Or.inl (eq_sub_of_add_eq' hl)
      · exact Or.inr (add_left_cancel hl)
  refine pin3 (nb_ne nz).symm ?_ mA front
  rw [ht]
  intro h
  have h := add_left_cancel h
  clear * - h
  revert t e
  decide

/-- **What the lone rear survivor names, in all rotations at once.** -/
theorem values (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (hc : c ≠ 0) (ha : a' ≠ a)
    (H : First P p i j k a c A B) (hp2 : ∀ m, Fresh.Box 2 (p m)) (hM : Many fun κ => B κ ∧ A (κ - 3))
    (hs : Runs P (-1, 0) (1, 0) Every ![0, c, 0]) (hx : Goes P (-1, 0) (1, 0) Every ![0, c, 0] 0 x)
    (x0 : x ≠ (0, 0)) {e : ZMod 6} (he : x = (-1, 0) + dirVec e) :
    ∃ (l : List (ZMod 6)) (t d d' : ZMod 6), ∀ κ, B κ → A (κ - 3) → Fresh.disp κ l ≠ 0 ∧
      ((Fresh.disp κ l = dirVec t + dirVec d ∨ Fresh.disp κ l = -dirVec d) ∧ pushColour P p i j k a' κ = 0 ∨
      (Fresh.disp κ l = dirVec t + dirVec d' ∨ Fresh.disp κ l = dirVec (t + 3) + dirVec (e + t)) ∧
        pushColour P p i j k a' κ ≠ 0) := by
  have g := H.geo
  have K := side_keeps hP hS two hc ha H hp2 hM
  have mA := many_left (many_swap hM)
  obtain ⟨t, ht⟩ := g.ji
  have dir : ∀ b, ∃ d, ∀ κ, B κ → A (κ - 3) → pushColour P p i j k a' κ = b →
      leaving P p i j k a' b = .toward (p i + dirVec d) ∧ p i + dirVec d ≠ p j := by
    intro b
    by_cases h : ∃ κ, B κ ∧ A (κ - 3) ∧ pushColour P p i j k a' κ = b
    · obtain ⟨κ, h1, h2, h3⟩ := h
      obtain ⟨z, hd, hz⟩ := goes_one hP hS two hc ha H K h1 h2 h3
      have nz := toward_next hd
      rw [F_i] at nz
      obtain ⟨d, rfl⟩ := nz
      exact ⟨d, fun _ _ _ _ => ⟨hd, hz⟩⟩
    · exact ⟨0, fun κ h1 h2 h3 => absurd ⟨κ, h1, h2, h3⟩ h⟩
  obtain ⟨d, h0⟩ := dir 0
  obtain ⟨d', h1⟩ := dir c
  have all : ∀ κ, B κ → A (κ - 3) → (P.out (seesNobody _)).Nonempty ∧ ∀ l ∈ P.out (seesNobody _), Fresh.disp κ l ≠ 0 ∧
      ((Fresh.disp κ l = dirVec t + dirVec d ∨ Fresh.disp κ l = -dirVec d) ∧ pushColour P p i j k a' κ = 0 ∨
      (Fresh.disp κ l = dirVec t + dirVec d' ∨ Fresh.disp κ l = dirVec (t + 3) + dirVec (e + t)) ∧
        pushColour P p i j k a' κ ≠ 0) := by
    intro κ hB hA
    by_cases hb : pushColour P p i j k a' κ = 0
    · obtain ⟨hd, hz⟩ := h0 κ hB hA hb
      obtain ⟨ne, hl⟩ := value_zero hP hS two hc ha H hp2 K hB hA hb hd hz
      refine ⟨ne, fun l h => ⟨?_, Or.inl ⟨(hl l h).imp (fun h => h.trans ?_) (fun h => h.trans ?_), hb⟩⟩⟩
      · rcases hl l h with h | h <;> rw [h]
        · exact sub_ne_zero.2 hz
        · exact sub_ne_zero.2 (nb_ne ⟨d, rfl⟩).symm
      · rw [ht]; abel
      · abel
    · have hb' := two c 0 _ hc hb
      obtain ⟨hd, hz⟩ := h1 κ hB hA hb'
      obtain ⟨ne, hl⟩ := value_c hP hS two hc ha H mA K hB hb' hd hz hs hx x0 ht he
      refine ⟨ne, fun l h => ⟨?_, Or.inr ⟨(hl l h).imp_left (fun h => h.trans ?_), hb⟩⟩⟩
      · rcases hl l h with h | h <;> rw [h]
        · exact sub_ne_zero.2 hz
        · rw [he] at x0
          clear * - x0
          revert t e
          decide
      · rw [ht]; abel
  obtain ⟨κ, -, -, -, ⟨h1, h2⟩, -⟩ := id hM
  obtain ⟨l, hl⟩ := (all κ h1 h2).1
  exact ⟨l, t, d, d', fun κ h1 h2 => (all κ h1 h2).2 l hl⟩

theorem many_card {S : ZMod 6 → Prop} {s : Finset (ZMod 6)} (h : 3 ≤ s.card) (hs : ∀ κ ∈ s, S κ) : Many S := by
  obtain ⟨u, hu, v, hv, w, hw, h1, h2, h3⟩ := Finset.two_lt_card.1 h
  exact ⟨u, v, w, ⟨h1, h2, h3⟩, hs u hu, hs v hv, hs w hw⟩

/-- **The third particle does not go far away at once in four opposed rotations, nor in three if `x = (-2,0)`; and
if `x` is not next to the origin, then in three such rotations at most one later push has the colour 0.** No
hypothesis on the colours of later pushes. -/
theorem first_wide (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (hc : c ≠ 0) (ha : a' ≠ a) {s : Finset (ZMod 6)}
    (H : First P p i j k a c A (· ∈ s)) (hp2 : ∀ m, Fresh.Box 2 (p m)) (hA : ∀ κ ∈ s, A (κ - 3))
    (hs : Runs P (-1, 0) (1, 0) Every ![0, c, 0]) (hx : Goes P (-1, 0) (1, 0) Every ![0, c, 0] 0 x)
    (x0 : x ≠ (0, 0)) (h3 : 3 ≤ s.card) : s.card ≤ 3 ∧ x ≠ (-2, 0) ∧
      (x ≠ (-1, 1) → x ≠ (0, -1) → ∀ κ ∈ s, ∀ κ' ∈ s, κ ≠ κ' →
        ¬ (pushColour P p i j k a' κ = 0 ∧ pushColour P p i j k a' κ' = 0)) := by
  obtain ⟨e, he⟩ := Enters.next (hist_runs hs) (i := 0) (R := Every) hx
  change x = (-1, 0) + dirVec e at he
  obtain ⟨l, t, d, d', hv⟩ := values (a' := a') hP hS two hc ha H hp2
    (many_card h3 fun κ hκ => ⟨hκ, hA κ hκ⟩) hs hx x0 he
  have mem : ∀ κ ∈ s, Fresh.disp κ l ∈ spots t d d' e := by
    intro κ hκ
    simp only [spots, Finset.mem_insert, Finset.mem_singleton]
    rcases (hv κ hκ (hA κ hκ)).2 with ⟨h | h, -⟩ | ⟨h | h, -⟩ <;> simp only [h, true_or, or_true]
  have inj : ∀ κ ∈ s, ∀ κ' ∈ s, κ ≠ κ' → Fresh.disp κ l ≠ Fresh.disp κ' l := fun κ hκ κ' _ hn h =>
    (hv κ hκ (hA κ hκ)).1 (disp_ne hn h)
  refine ⟨?_, ?_, fun x1 x2 κ hκ κ' hκ' hn ⟨z, z'⟩ => ?_⟩
  · by_contra h4
    have ci : (s.image fun κ => Fresh.disp κ l).card = s.card := Finset.card_image_of_injOn fun κ hκ κ' hκ' h => by
      by_contra hn; exact inj κ hκ κ' hκ' hn h
    have sub : (s.image fun κ => Fresh.disp κ l) ⊆ spots t d d' e := Finset.image_subset_iff.2 mem
    have le : (spots t d d' e).card ≤ 4 := Finset.card_le_four
    have eq := Finset.eq_of_subset_of_card_le sub (by omega)
    refine spots_four t d d' e (by rw [← eq]; have := Finset.card_le_card sub; omega) ?_
    rw [← eq]
    have m0 : -dirVec d ∈ s.image fun κ => Fresh.disp κ l := by rw [eq]; simp [spots]
    obtain ⟨κ0, -, h0⟩ := Finset.mem_image.1 m0
    intro u hu
    obtain ⟨κ, -, rfl⟩ := Finset.mem_image.1 hu
    rw [← h0]; exact disp_len ..
  · intro hx3
    have e3 : e = 3 := by
      rw [hx3] at he; clear * - he; revert e; decide
    subst e3
    obtain ⟨u, hu, v, hv', w, hw, n1, n2, n3⟩ := Finset.two_lt_card.1 h3
    exact spots_three t d d' _ (mem u hu) _ (mem v hv') _ (mem w hw) (inj u hu v hv' n1) (inj u hu w hw n2)
      (inj v hv' w hw n3) (disp_len ..) (disp_len ..)
  · have e3 : e = 2 ∨ e = 3 ∨ e = 4 := by
      rw [he] at x0 x1 x2; clear * - x0 x1 x2; revert e; decide
    obtain ⟨κ3, h3', hn3⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := {κ, κ'}) (t := s)
      (lt_of_le_of_lt Finset.card_le_two h3)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn3
    have w1 := ((hv κ hκ (hA κ hκ)).2.resolve_right fun h => h.2 z).1
    have w2 := ((hv κ' hκ' (hA κ' hκ')).2.resolve_right fun h => h.2 z').1
    have i1 := inj κ hκ κ' hκ' hn
    have i2 := inj κ3 h3' κ hκ hn3.1
    have i3 := inj κ3 h3' κ' hκ' hn3.2
    have l1 := disp_len κ κ3 l
    have l2 := disp_len κ' κ3 l
    refine spots_zeros t d d' e e3 _ (mem κ3 h3') ?_
    rcases w1 with w1 | w1 <;> rcases w2 with w2 | w2 <;> rw [w1] at i1 i2 l1 <;> rw [w2] at i1 i3 l2
    · exact absurd rfl i1
    · exact ⟨i1, i2, i3, l1, l2⟩
    · exact ⟨i1.symm, i3, i2, l2, l1⟩
    · exact absurd rfl i1

end Push

/-! ## The third particle after a push -/

section Wide
variable {P : Algo} {p : Fin 3 → Node} {R : Fin 3 → ZMod 6 → Prop} {C : Config (P.extra + 1)} {A : ZMod 6 → Prop}
  {i j k : Fin 3} {a c : Fin (P.extra + 1)} {x : Node}

/-- In the rotation `ρ` the third particle `k` enters at once a free node more than two hops from the pushed end
`i`. The node may depend on the rotation. -/
def Flies (P : Algo) (p : Fin 3 → Node) (C : Config (P.extra + 1)) (i k : Fin 3) (ρ : ZMod 6) : Prop :=
  ∃ y, (decision P Fresh.field C k ⟨ρ, false⟩).2 = .toward y ∧ (∀ m, p m ≠ y) ∧ ¬ InN2 (p i) y

/-- **In few opposed rotations does the third particle go far away at once.** `C` is the configuration in which `j`
is expanded toward `i` (in its rotations `A`) and `i` changes nothing any more; `x` is the target in the straight
start. Nothing is assumed about the colours of later pushes. -/
structure Wide (P : Algo) (p : Fin 3 → Node) (A : ZMod 6 → Prop) (C : Config (P.extra + 1)) (i j k : Fin 3)
    (x : Node) : Prop where
  /-- In at most three rotations opposed to `A`. -/
  few : ∀ s : Finset (ZMod 6), (∀ ρ ∈ s, Flies P p C i k ρ ∧ A (ρ - 3)) → s.card ≤ 3
  /-- In at most two, if the straight start is left straight ahead. -/
  ahead : x = (-2, 0) → ∀ s : Finset (ZMod 6), (∀ ρ ∈ s, Flies P p C i k ρ ∧ A (ρ - 3)) → s.card ≤ 2
  /-- If `x` is not next to the origin and there are three, then in at most one of them would the third particle
  push with the colour 0 after both have changed their colours. -/
  zeros : x ≠ (-1, 1) → x ≠ (0, -1) → ∀ s : Finset (ZMod 6), (∀ ρ ∈ s, Flies P p C i k ρ ∧ A (ρ - 3)) →
    3 ≤ s.card → ∀ a', a' ≠ C.colour i → ∀ ρ ∈ s, ∀ ρ' ∈ s, ρ ≠ ρ' →
      ¬ (Next P (twice C i k a') k (p j) 0 ρ ∧ Next P (twice C i k a') k (p j) 0 ρ')

/-- If the pushed end makes no move and takes the colour `a`, it then changes nothing any more. -/
theorem settled (h : Chain P p R C) (hp : Function.Injective p) (hb : ∀ m, Fresh.Box 10 (p m)) {κ : ZMod 6}
    (hi : mvS C i (decision P Fresh.field C i ⟨κ, false⟩).2 = C.shape i ∧
      (decision P Fresh.field C i ⟨κ, false⟩).1.getD (C.colour i) = a) :
    mvS C i (decision P Fresh.field (recoloured C i a) i ⟨κ, false⟩).2 = C.shape i ∧
      (decision P Fresh.field (recoloured C i a) i ⟨κ, false⟩).1.getD a = a := by
  have own := h.own hp hb i a κ
  change decision P Fresh.field (recoloured C i a) i _ = _ at own
  rw [own]
  refine ⟨hi.1, ?_⟩
  cases hd : (decision P Fresh.field C i ⟨κ, false⟩).1 with
  | none => rfl
  | some b => have e2 := hi.2; rw [hd] at e2; exact e2

/-- **`Wide` holds after every push** that the pushed end answers with a change of colour at most: any start, any
history `Chain`, either end. -/
theorem third_wide (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (h : Chain P p R C) (g : Geo p i j k) (hp2 : ∀ m, Fresh.Box 2 (p m)) (sj : C.shape j = ⟨p j, some (p i)⟩)
    (si : (C.shape i).tail = none) (sk : (C.shape k).tail = none)
    (Ri : ∀ ρ, R i ρ) (Rk : ∀ ρ, R k ρ) (hA : ∀ ρ, A ρ → R j ρ) (cj : C.colour j = 0)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (hc : c ≠ 0) (ck : C.colour k = c)
    (hi : ∀ κ, mvS C i (decision P Fresh.field C i ⟨κ, false⟩).2 = C.shape i ∧
      (decision P Fresh.field C i ⟨κ, false⟩).1.getD (C.colour i) = a)
    (hs : Runs P (-1, 0) (1, 0) Every ![0, c, 0])
    (hx : Goes P (-1, 0) (1, 0) Every ![0, c, 0] 0 x) (x0 : x ≠ (0, 0)) :
    Wide P p A (recoloured C i a) i j k x := by
  have hp := all_inj g.trip
  have H1 : Chain P p R (recoloured C i a) := by
    have := h.act (m := i) (S := C.shape i) (c := a) si (h.inv i).2 fun ρ _ => hi ρ
    rw [Function.update_eq_self] at this
    exact this
  have hi' := fun κ => settled h hp (fun m => (g.box m).mono (by norm_num)) (hi κ)
  have ea : (recoloured C i a).colour i = a := Function.update_self (β := fun _ => Fin (P.extra + 1)) ..
  have e := as_F H1 g sj si sk ((Function.update_of_ne (β := fun _ => Fin (P.extra + 1)) g.ij.symm ..).trans cj)
  rw [ea, show (recoloured C i a).colour k = c from
    (Function.update_of_ne (β := fun _ => Fin (P.extra + 1)) g.ik.symm ..).trans ck] at e
  have fi : C.shape i = ⟨p i, none⟩ := by rw [← (h.inv i).2.1, ← si]
  have first : ∀ s : Finset (ZMod 6), (∀ ρ ∈ s, Flies P p (recoloured C i a) i k ρ ∧ A (ρ - 3)) →
      First P p i j k a c A (· ∈ s) := by
    intro s hs
    rw [e] at H1 hi' hs
    refine ⟨g, H1.mono ?_, fun κ => ⟨?_, ?_⟩, fun κ hκ => ?_⟩
    · intro m κ hκ
      rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
      exacts [Ri κ, hA κ (hκ.1 rfl), Rk κ]
    · intro v hv
      have o := own_i (P := P) (p := p) (i := i) (j := j) (S := ⟨p k, none⟩) (b := c) (ρ := fun _ => κ) 0 a
      unfold dc at o
      rw [o] at hv
      have h1 := (hi' κ).1
      rw [fi] at h1
      have hq : mvS (F p i j ⟨p k, none⟩ a c) i (decision P Fresh.field (F p i j ⟨p k, none⟩ a c) i ⟨κ, false⟩).2 =
          ⟨p i, none⟩ := by rw [← e] at h1 ⊢; exact h1
      exact keeps_of g hq (fun h => by have := toward_next h; rw [F_i] at this; exact this) hv
    · have := (hi' κ).2
      have o := own_i (P := P) (p := p) (i := i) (j := j) (S := ⟨p k, none⟩) (b := c) (ρ := fun _ => κ) 0 a
      unfold dc at o
      rw [o]; exact this
    · obtain ⟨y, h1, h2, h3⟩ := (hs κ hκ).1
      have o := own_k (P := P) (S := ⟨p k, none⟩) (a := a) (ρ := fun _ => κ) g 0 c
      unfold dc at o
      refine ⟨y, ⟨h2, ?_, h3⟩, by rw [o]; exact h1⟩
      have := toward_next h1; rwa [F_k g] at this
  obtain ⟨a0, ha0⟩ : ∃ a', a' ≠ a := by
    by_cases h : a = 0
    · exact ⟨c, by rw [h]; exact hc⟩
    · exact ⟨0, Ne.symm h⟩
  have W := fun (s : Finset (ZMod 6)) (hf : ∀ ρ ∈ s, Flies P p (recoloured C i a) i k ρ ∧ A (ρ - 3))
      (a' : Fin (P.extra + 1)) (ha : a' ≠ a) (h3 : 3 ≤ s.card) =>
    first_wide hP hS two hc ha (first s hf) hp2 (fun κ hκ => (hf κ hκ).2) hs hx x0 h3
  refine ⟨fun s hf => ?_, fun hx s hf => ?_, fun x1 x2 s hf h3 a' ha ρ hρ ρ' hρ' hn ⟨n1, n2⟩ => ?_⟩
  · by_contra h
    exact h (W s hf a0 ha0 (by omega)).1
  · by_contra h
    exact (W s hf a0 ha0 (by omega)).2.1 hx
  · rw [ea] at ha
    have col : ∀ ρ, Next P (twice (recoloured C i a) i k a') k (p j) 0 ρ → pushColour P p i j k a' ρ = 0 := by
      intro ρ hn
      have := hn.2
      rw [e, twice_F g, G_k g] at this
      exact this
    exact (W s hf a' ha h3).2.2 x1 x2 ρ hρ ρ' hρ' hn ⟨col ρ n1, col ρ' n2⟩

/-- **If the middle pushes in every rotation**, then in three rotations at least the third particle does not go far
away at once; in four, if `x = (-2,0)`. -/
theorem Wide.near (W : Wide P p (fun _ => True) C i j k x) : ∃ s : Finset (ZMod 6),
    3 ≤ s.card ∧ (x = (-2, 0) → 4 ≤ s.card) ∧ ∀ ρ ∈ s, ¬ Flies P p C i k ρ := by
  classical
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod 6))) (Flies P p C i k)
  have h6 : (Finset.univ : Finset (ZMod 6)).card = 6 := rfl
  have hf : ∀ ρ ∈ Finset.univ.filter (Flies P p C i k), Flies P p C i k ρ ∧ True :=
    fun ρ h => ⟨(Finset.mem_filter.1 h).2, trivial⟩
  refine ⟨Finset.univ.filter fun ρ => ¬ Flies P p C i k ρ, ?_, fun h => ?_, fun ρ h => (Finset.mem_filter.1 h).2⟩
  · have := W.few _ hf; omega
  · have := W.ahead h _ hf; omega

end Wide

end TwoColourThirdNear

section Results
open TwoColourMarkedPush TwoColourBothMarked TwoColourBentOpen TwoColourSearching TwoColourSecondOpen
open TwoColourTwoPushes TwoColourThirdActs TwoColourThirdMoves TwoColourThirdEnters TwoColourThirdNear
open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourOpens TwoColourFixedTarget
variable (P : Algo) (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
  {c : Fin (P.extra + 1)} {x r : Node} {f : ZMod 6}

include hP hS

/-- **Item (3), the end on `r` is the third particle.** The hypotheses of `twoColourThirdEnters_origin`; no
hypothesis on the colours of later pushes. -/
theorem twoColourThirdNear_origin (h2 : P.colours = 2) (h3 : Marks P (-1, 0) (1, 0) c) (hc : c ≠ 0)
    (hx : (decision P Fresh.field (team P (-1, 0) (1, 0) c) 0 ⟨f, false⟩).2 = .toward x) (h0 : x ≠ (0, 0))
    (hr : Far r) (hm : Marks P r (1, 0) c)
    (hm2 : ∀ ρ : ZMod 6, decision P Fresh.field (team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay))
    {A : ZMod 6 → Prop} (hA : ∀ ρ, A ρ → Pushes P r ![c, c, 0] 2 1 0 ρ) {a : Fin (P.extra + 1)}
    (hi : ∀ ρ, mvS (shoved P r ![c, c, 0] 2 1 0) 1
        (decision P Fresh.field (shoved P r ![c, c, 0] 2 1 0) 1 ⟨ρ, false⟩).2 =
          (shoved P r ![c, c, 0] 2 1 0).shape 1 ∧
      (decision P Fresh.field (shoved P r ![c, c, 0] 2 1 0) 1 ⟨ρ, false⟩).1.getD
        ((shoved P r ![c, c, 0] 2 1 0).colour 1) = a) :
    Wide P (trio r (1, 0)) A (recoloured (shoved P r ![c, c, 0] 2 1 0) 1 a) 1 2 0 x :=
  third_wide hP hS (Chain.hist (hist_shoved (runs_both hm hm2) (i := 1) (j := 2) (by decide)
      (show Nb (1, 0) (0, 0) by decide) hA))
    ⟨far_trip hr, fun m => (far_box hr m).mono (by norm_num), by decide, by decide, by decide,
      show Nb (1, 0) (0, 0) by decide, (far_nb hr).symm, by
        change ¬ Nb (0, 0) r; rcases hr with rfl | rfl | rfl <;> decide⟩
    (far_box hr) rfl rfl rfl (but_ne (by decide)) (but_ne (by decide)) (fun _ hρ _ => hρ) rfl (other h2) hc rfl hi
    (runs_one Every h3) ⟨f, trivial, hx⟩ h0

/-- **Item (3), the end on the origin is the third particle.** The same with the two ends exchanged. -/
theorem twoColourThirdNear_far (h2 : P.colours = 2) (h3 : Marks P (-1, 0) (1, 0) c) (hc : c ≠ 0)
    (hx : (decision P Fresh.field (team P (-1, 0) (1, 0) c) 0 ⟨f, false⟩).2 = .toward x) (h0 : x ≠ (0, 0))
    (hr : Far r) (hm : Marks P r (1, 0) c)
    (hm2 : ∀ ρ : ZMod 6, decision P Fresh.field (team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay))
    {A : ZMod 6 → Prop} (hA : ∀ ρ, A ρ → Pushes P r ![c, c, 0] 2 0 0 ρ) {a : Fin (P.extra + 1)}
    (hi : ∀ ρ, mvS (shoved P r ![c, c, 0] 2 0 0) 0
        (decision P Fresh.field (shoved P r ![c, c, 0] 2 0 0) 0 ⟨ρ, false⟩).2 =
          (shoved P r ![c, c, 0] 2 0 0).shape 0 ∧
      (decision P Fresh.field (shoved P r ![c, c, 0] 2 0 0) 0 ⟨ρ, false⟩).1.getD
        ((shoved P r ![c, c, 0] 2 0 0).colour 0) = a) :
    Wide P (trio r (1, 0)) A (recoloured (shoved P r ![c, c, 0] 2 0 0) 0 a) 0 2 1 x :=
  third_wide hP hS (Chain.hist (hist_shoved (runs_both hm hm2) (i := 0) (j := 2) (by decide) (far_nb hr) hA))
    ⟨far_trip hr, fun m => (far_box hr m).mono (by norm_num), by decide, by decide, by decide, far_nb hr,
      show Nb (0, 0) (1, 0) by decide, by
        change ¬ Nb r (0, 0); rcases hr with rfl | rfl | rfl <;> decide⟩
    (far_box hr) rfl rfl rfl (but_ne (by decide)) (but_ne (by decide)) (fun _ hρ _ => hρ) rfl (other h2) hc rfl hi
    (runs_one Every h3) ⟨f, trivial, hx⟩ h0

end Results

end MobilityMatters.Survey.BlackHoleSearchAmoebots

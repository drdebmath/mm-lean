module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourThirdLong

@[expose] public section

/-!
# Two-colour stayers and the exact goal: the third particle goes far away at once in at most two rotations

Hub task #7490 (continues #7486, #7480 and #7474). Model: `ParticleModel.lean`, unchanged, with its declared
restrictions (three particles, no Δ start, "exact" means that every survivor names the black hole), rotations
fixed for the run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1, Theorem 4 (p. 6); the rule that an expanded
particle contracts into its target as soon as that is free is on pp. 3-4 (PDF pages). *`P` solves* means: `P`
solves the exact goal on every admitted world. The start is `r, (0,0), (1,0)` with `Far r`: particle 0 (the end on
`r`), particle 1 (the end on the origin), the middle particle 2 on `(1,0)`.

Names of hypotheses (as in `TwoColourThirdLong.lean`). `hP`: `OneSearches P`. `h2`: two colours. `h3`, `hx`, `h0`:
the straight start `(-1,0), (0,0), (1,0)` is opened by the middle with colour `c`, and the end on `(-1,0)` enters the
free node `x ≠ (0,0)` in rotation `f`. `hc`: `c ≠ 0`. `hm`, `hm2`: the end on the origin, then the end on `r`, takes
`c`, in every rotation. `hA`: in the rotations `A` the middle pushes an end and keeps colour 0. `hi`: in every
rotation that pushed end does not move and then has the colour `a`. The third particle is the other end. A rotation
`ρ` of the third particle is *opposed* if `ρ - 3` is in `A`. *Far*: free, and more than two hops from the pushed end.
A *far rotation* is an opposed rotation in which the third particle enters a far node at once. *The later push*: the
third particle, back on its node with colour 0, pushes the middle, after the pushed end has changed its colour too.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY |
| Theorem 4 for stayers | `twoColourExact_left_stay` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| row `obligation_lb_DiLuna2026Proximity_exact_1` | - | NOT PROVED here: it needs `thm4` |
| item (2): **at most two far rotations**, every `r`, every `x`, both `a`; the end on `r` is the third particle: `AtMostTwo.few` | `twoColourFarOpposite_origin` | PROVED (CONDITIONAL: `P` solves; `hP`; `h2`; `h3`, `hx`, `h0`, `hc`; `Far r`; `hm`, `hm2`; `hA`; `hi`) |
| the same, the end on the origin is the third particle | `twoColourFarOpposite_far` | PROVED (CONDITIONAL: as before) |
| items (1), (3), part, every `r`, `x`, `a`: in two far rotations, opposite or not, the later pushes have different colours: `AtMostTwo.differ` | the same two theorems | PROVED (CONDITIONAL: as before) |
| item (1) for `r = (2,0)`, both `a`: no two opposite rotations are opposed; a corollary of `straight_push` (#7486) | `twoColourFarOpposite_straight` | PROVED (the ends have the same colour; no other hypothesis) |
| the same as item (2) for any start and history, either end | `TwoColourFarOpposite.third_two` | PROVED (CONDITIONAL: `P` solves; `hP`; `two` (two colours); `Chain P p R C`; `Geo p i j k`; `hp2 : ∀ m, Fresh.Box 2 (p m)`; `C.shape j = ⟨p j, some (p i)⟩`, `(C.shape i).tail = none`, `(C.shape k).tail = none`; `∀ ρ, R i ρ` and `∀ ρ, R k ρ`; `hA : ∀ ρ, A ρ → R j ρ`; `C.colour j = 0`, `C.colour k = c`, `c ≠ 0`; `hi : ∀ κ`, particle `i` does not move and has colour `a`; `Runs P (-1, 0) (1, 0) Every ![0, c, 0]` and `Goes P (-1, 0) (1, 0) Every ![0, c, 0] 0 x` with `x ≠ (0, 0)`) |
| if the middle pushes in all six rotations: in four at least the third particle enters no far node at once | `TwoColourFarOpposite.AtMostTwo.near` | PROVED (CONDITIONAL: `AtMostTwo` with every rotation in `A`) |
| not in the source: a survivor that stays cannot tell the other one its rotation | `TwoColourFarOpposite.hidden` | PROVED (CONDITIONAL: `P` solves; `hP`; `two` (two colours); `Q : Site i u y y'`; `s`, `q` distinct from each other and `i`; `L`: both `Left ... y` and `Left ... y'` in `ρ₁` and `ρ₂`; `ρ₁ s = ρ₂ s`; `l ∈ P.out (seesNobody _)` with `u q + Fresh.disp (ρ₁ q) l = y` and `u q + Fresh.disp (ρ₂ q) l = y'`; `Track` of `X` for some `M` in both rotations; `X.shape q = ⟨u q, none⟩`; `q` stays contracted along every `pace` step of every such `Track`) |
| the same from the start, when `s` does not name either hole itself | `TwoColourFarOpposite.hidden_start` | PROVED (CONDITIONAL: as for `hidden` except no `Track`, `X` or staying hypothesis, and with `u s + Fresh.disp (ρ₁ s) l ≠ y ∧ u s + Fresh.disp (ρ₁ s) l ≠ y'`) |
| not in the source: two survivors with two rotations each | `TwoColourFarOpposite.no_four` | PROVED (CONDITIONAL: `P` solves; `hP`; `two` (two colours); `Q : Site i u y y'`; `j` and `k` distinct from each other and from `i`; `L`: both `Left ... y` and `Left ... y'` for every `t : Fin 3 → Bool` (rotations `R m (t m)`); `l ∈ P.out (seesNobody _)`; and for every `m ≠ i`, `u m + Fresh.disp (R m true) l = y` and `u m + Fresh.disp (R m false) l = y'`) |
| item (1), rest: `r = (2,-1), (1,1)`, two opposite far rotations, one later push with colour 0 and one with `c` | - | NOT PROVED, not refuted; see below |
| item (3), rest: two far rotations whose later pushes have different colours; one far rotation | - | NOT PROVED |
| item (4) | - | NOT PROVED (not attempted) |

`Long` (#7486) left three far rotations of up to three kinds. Here three are excluded for every `r` and `x`, without
the exclusion of two opposite ones. **No survey row is proved here, and Theorem 4 is not refuted here.** If no rule
solves every admitted world, the theorems are vacuous; their content is that the rules outside their conclusions
fail.

## The argument

1. *A hidden rotation (`hidden`).* Two survivors belong to two holes `y`, `y'`, whatever the rotation of the survivor
   `q` is. `q` stays, and alone it names `y` in one rotation and `y'` in the other. So the other survivor `s` has to
   enter `y'` for the one and `y` for the other rotation of `q`, and it must learn which. All that `q` can change
   is its colour. Let `s` move as long as `q` waits. If a turn of `q` has the same effect in both rotations, `s`
   learns nothing. If not, then with two colours the turn of `q` has no effect in one of the two. Hence in one of the
   two rotations the run goes on forever and nobody enters a hole (`endless`), which no solver allows.
2. *Later pushes with colour `c` (`colour_once`).* The survivors are those of the straight start, so they belong to
   two holes for every rotation of the third particle. In two far rotations it names both; `hidden` applies.
3. *Later pushes with colour 0 (`zero_once`).* A half-turn exchanges the survivors, so again there are two holes, and
   each of the two survivors names one hole in one rotation and the other hole in the other. It is not known which
   one stays. By `hidden` nobody can make the first move, since the partner could not tell its rotation (`stay`
   in `no_four`). So both only recolour, in turn, forever.
4. *Counting (`third_two`).* There are two colours, so at most two far rotations. The hypothesis of #7474 that the
   pushed end waits (`side_keeps`, three rotations) follows from two rotations in the same way (`side_two`).

What is left of item (1): the later pushes have the colours 0 and `c`. The survivors then differ by a colour from the
beginning, and `hidden` does not apply.

## Search

Programs in `ownscratch/lane3/7490/` (`g.cpp`, a variant of `e.cpp` of #7486, and `h.cpp`, the same constraints with
CaDiCaL), about 22 CPU-minutes in all; a limit decides nothing, and nothing in the proofs rests on the search.
* Two opposite far rotations are contradictory by forced decisions alone in 56 of 400 cases for `r = (2,-1)` and 56 of
  400 for `(1,1)`, all with `a = 0` and under the extra assumption that the pushed end keeps its colour when it
  leaves; none of 400 for `r = (2,-1)`, `a = 1`. For `r = (2,0)` the forced decisions contradict each other
  (`straight_push`).
* Up to three visited nodes, the push colours and targets of `values` (#7480) prescribed, `r = (2,-1)`: with `a = 1` a
  rule passes in all 760 cases, which is a weak test; with `a = 0` all 760 reach a limit of 0.05 s, and the eight
  cases given to CaDiCaL reach its limit of 5 to 12 s. With `a = 1` and up to four visited nodes the three cases
  given to CaDiCaL reach a limit of 5 s. So the cases left of item (1) are undecided by the search.
Import closure: 63 files (budget 76), by `scripts/check_closure.py`.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace TwoColourFarOpposite

open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourOpens TwoColourSearching
open TwoColourFixedTarget TwoColourBentOpen TwoColourSecondOpen TwoColourBothMarked TwoColourMarkedPush
open TwoColourTwoPushes TwoColourThirdActs TwoColourThirdMoves TwoColourThirdEnters TwoColourThirdNear
open TwoColourThirdLong

/-! ## Turns that forget the hole -/

section Turns
variable {P : Algo} {ρ ρ' : Fin 3 → ZMod 6} {D D' : Config (P.extra + 1)} {m n : Fin 3}

/-- Particle `m` looks and moves at once, in the open field without a hole; a destroyed particle does nothing. -/
def pace (P : Algo) (ρ : Fin 3 → ZMod 6) (D : Config (P.extra + 1)) (m : Fin 3) : Config (P.extra + 1) :=
  if D.alive m = true then
    ⟨Function.update D.shape m (mvS D m (decision P Fresh.field D m ⟨ρ m, false⟩).2),
      Function.update D.colour m ((decision P Fresh.field D m ⟨ρ m, false⟩).1.getD (D.colour m)), D.alive⟩
  else D

/-- The turns of `f 0, f 1, …`, one after the other. -/
def paces (P : Algo) (ρ : Fin 3 → ZMod 6) (D : Config (P.extra + 1)) (f : ℕ → Fin 3) : ℕ → Config (P.extra + 1)
  | 0 => D
  | n + 1 => pace P ρ (paces P ρ D f n) (f n)

theorem pace_dead (h : D.alive m = false) : pace P ρ D m = D := by
  unfold pace; rw [h]; rfl

theorem pace_alive : (pace P ρ D m).alive = D.alive := by unfold pace; split_ifs <;> rfl

theorem pace_other (h : n ≠ m) : (pace P ρ D m).shape n = D.shape n := by
  unfold pace; split_ifs
  · exact Function.update_of_ne h _ _
  · rfl

theorem pace_shape (h : D.alive m = true) :
    (pace P ρ D m).shape m = mvS D m (decision P Fresh.field D m ⟨ρ m, false⟩).2 := by
  unfold pace; rw [ite_eq_left h]; exact Function.update_self ..

theorem pace_colour (h : D.alive m = true) :
    (pace P ρ D m).colour m = (decision P Fresh.field D m ⟨ρ m, false⟩).1.getD (D.colour m) := by
  unfold pace; rw [ite_eq_left h]; exact Function.update_self (β := fun _ => Fin (P.extra + 1)) ..

theorem pace_rot (h : ρ m = ρ' m) : pace P ρ D m = pace P ρ' D m := by unfold pace; rw [h]

/-- A particle does not see its own colour. -/
theorem decision_own (e : Fin (P.extra + 1)) (o : LocalOrientation) :
    decision P Fresh.field ⟨D.shape, Function.update D.colour m e, D.alive⟩ m o = decision P Fresh.field D m o :=
  decision_same (s := D) (s' := ⟨D.shape, Function.update D.colour m e, D.alive⟩) rfl
    (fun _ hx => Or.inl ⟨rfl, rfl, Function.update_of_ne (β := fun _ => Fin (P.extra + 1)) hx e D.colour⟩) o

/-- A contracted particle keeps its node in its turn. -/
theorem pace_head (h : (D.shape m).tail = none) : ((pace P ρ D m).shape m).head = (D.shape m).head := by
  by_cases ha : D.alive m = true
  · rw [pace_shape ha]
    unfold mvS
    rw [h]
    cases (decision P Fresh.field D m ⟨ρ m, false⟩).2 with
    | stay => rfl
    | toward v => simp only; split_ifs <;> rfl
  · rw [pace_dead (by simpa using ha)]

/-- A turn that keeps the shape changes the colour at most. -/
theorem pace_still (ha : D.alive m = true) (h : (pace P ρ D m).shape m = D.shape m) : pace P ρ D m =
    ⟨D.shape, Function.update D.colour m ((decision P Fresh.field D m ⟨ρ m, false⟩).1.getD (D.colour m)),
      D.alive⟩ := by
  rw [pace_shape ha] at h
  unfold pace
  rw [ite_eq_left ha, h, Function.update_eq_self]

theorem pace_sound (h : Sound D) : Sound (pace P ρ D m) := by
  by_cases ha : D.alive m = true
  · let S := mvS D m (decision P Fresh.field D m ⟨ρ m, false⟩).2
    have hn : S.head ≠ S.head + dirVec 0 := fun h => by
      have := congrArg Prod.fst h
      simp [dirVec] at this
    have := h.act (S.head + dirVec 0) ha (decision P Fresh.field D m ⟨ρ m, false⟩)
    have e : actS D (S.head + dirVec 0) m (decision P Fresh.field D m ⟨ρ m, false⟩) = pace P ρ D m := by
      unfold pace actS
      rw [ite_eq_left ha]
      refine congrArg (fun z => (⟨_, _, z⟩ : Config (P.extra + 1))) ?_
      rw [show decide ((mvS D m (decision P Fresh.field D m ⟨ρ m, false⟩).2).head ≠ S.head + dirVec 0) = true from
        decide_eq_true hn, ← ha, Function.update_eq_self]
    rwa [e] at this
  · rw [pace_dead (by simpa using ha)]; exact h

theorem paces_alive (f : ℕ → Fin 3) (n : ℕ) : (paces P ρ D f n).alive = D.alive := by
  induction n with
  | zero => rfl
  | succ n ih => rw [paces, pace_alive, ih]

theorem paces_congr {f g : ℕ → Fin 3} {n : ℕ} (h : ∀ q < n, f q = g q) : paces P ρ D f n = paces P ρ D g n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [paces, paces, ih fun q hq => h q (by omega), h n (by omega)]

end Turns

/-! ## Two survivors in a world, and the same two without the hole -/

section Sim
variable {P : Algo} {ρ : Fin 3 → ZMod 6} {i : Fin 3} {b : Node} {w : World} {o : Fin 3 → LocalOrientation}
  {C D : Config (P.extra + 1)} {u : Fin 3 → Node} {a : Fin 3 → Fin (P.extra + 1)}

/-- The configuration `C` is reached in the world `w` with the hole `b` after the death of `i`, and `D` has the same
two survivors. -/
structure Sim (P : Algo) (ρ : Fin 3 → ZMod 6) (i : Fin 3) (b : Node) (w : World) (o : Fin 3 → LocalOrientation)
    (C D : Config (P.extra + 1)) : Prop where
  area : w.area = Fresh.field
  hole : w.hole = b
  adm : w.Admitted
  chir : CommonChirality o
  rot : ∀ m, m ≠ i → o m = ⟨ρ m, false⟩
  reached : Reached P w o ⟨C, fun _ => none⟩
  twin : TwinC rest C D
  sound : Sound D
  dead : D.alive i = false
  live : ∀ m, m ≠ i → D.alive m = true

theorem Sim.alive (S : Sim P ρ i b w o C D) (m : Fin 3) : C.alive m = D.alive m := (S.twin m).1.symm

theorem Sim.shape (S : Sim P ρ i b w o C D) {m : Fin 3} (hm : m ≠ i) : C.shape m = D.shape m := by
  have := ((S.twin m).2 (by rw [S.alive]; exact S.live m hm)).1
  rw [rest_sh] at this
  exact this.symm

theorem Sim.colour (S : Sim P ρ i b w o C D) {m : Fin 3} (hm : m ≠ i) : C.colour m = D.colour m :=
  ((S.twin m).2 (by rw [S.alive]; exact S.live m hm)).2.symm

/-- A turn in the world is the turn without the hole, except that the particle may die. -/
theorem Sim.form (S : Sim P ρ i b w o C D) {m : Fin 3} (hm : m ≠ i) : tn P w o C m =
    ⟨Function.update C.shape m ((pace P ρ D m).shape m), Function.update C.colour m ((pace P ρ D m).colour m),
      Function.update C.alive m (decide (((pace P ρ D m).shape m).head ≠ b))⟩ := by
  have aD := S.live m hm
  have aC : C.alive m = true := by rw [S.alive]; exact aD
  have sC := S.reached.sound S.adm.distinct S.chir
  have hd := decision_twin (P := P) (A := w.area) (A' := Fresh.field) (g := rest) (fun x => by rw [S.area]; rfl)
    sC S.sound S.twin aC (ρ m)
  change decision P Fresh.field D m ⟨ρ m + 0, false⟩ = _ at hd
  rw [add_zero, rest_de] at hd
  have hd : decision P Fresh.field D m ⟨ρ m, false⟩ = decision P w.area C m (o m) := by rw [hd, S.rot m hm]
  have hv := mvS_twin S.twin aC (decision P w.area C m (o m)).2
  change mvS D m _ = _ at hv
  rw [rest_de, rest_sh] at hv
  rw [pace_shape aD, pace_colour aD, hd, hv, ← S.colour hm, ← S.hole]
  unfold tn actS
  rw [ite_eq_left aC]

theorem Sim.step (S : Sim P ρ i b w o C D) {m : Fin 3} (h : m ≠ i → ((pace P ρ D m).shape m).head ≠ b) :
    Sim P ρ i b w o (tn P w o C m) (pace P ρ D m) := by
  by_cases hm : m = i
  · subst hm
    rw [pace_dead S.dead]
    have : tn P w o C m = C := by unfold tn; rw [S.alive, S.dead]; rfl
    rw [this]; exact S
  · have aC : C.alive m = true := by rw [S.alive]; exact S.live m hm
    refine ⟨S.area, S.hole, S.adm, S.chir, S.rot, ?_, fun x => ?_, pace_sound S.sound, by rw [pace_alive]; exact S.dead,
      fun x hx => by rw [pace_alive]; exact S.live x hx⟩
    · have := one_act S.reached aC
      unfold tn
      rw [ite_eq_left aC]
      exact this
    · change (pace P ρ D m).alive x = _ ∧ (_ → (pace P ρ D m).shape x = rest.sh _ ∧ (pace P ρ D m).colour x = _)
      rw [S.form hm, rest_sh, pace_alive]
      by_cases hx : x = m
      · subst hx
        simp only [Function.update_self, h hm, ne_eq, not_false_eq_true, decide_true, S.live x hm, and_self, implies_true]
      · simp only [Function.update_of_ne hx, ← S.alive, true_and]
        intro hx'
        have hxi : x ≠ i := by rintro rfl; rw [S.alive, S.dead] at hx'; exact nomatch hx'
        refine ⟨by rw [pace_other hx, S.shape hxi], ?_⟩
        rw [S.colour hxi]
        unfold pace
        rw [ite_eq_left (S.live m hm)]
        exact Function.update_of_ne (β := fun _ => Fin (P.extra + 1)) hx _ _

theorem Sim.run (S : Sim P ρ i b w o C D) (f : ℕ → Fin 3) (n : ℕ)
    (h : ∀ q ≤ n, ∀ m, m ≠ i → ((paces P ρ D f q).shape m).head ≠ b) :
    Sim P ρ i b w o (ser P w o C f n) (paces P ρ D f n) := by
  induction n with
  | zero => exact S
  | succ n ih => exact (ih fun q hq => h q (by omega)).step fun hm => h (n + 1) le_rfl _ hm

/-- The two survivors, contracted on `u` with the colours `a`. -/
def base (u : Fin 3 → Node) {n : ℕ} (a : Fin 3 → Fin n) (i : Fin 3) : Config n :=
  ⟨fun m => ⟨u m, none⟩, a, fun m => decide (m ≠ i)⟩

/-- `Leaves` with one rotation of each survivor. -/
abbrev Left (P : Algo) (i : Fin 3) (u : Fin 3 → Node) (a : Fin 3 → Fin (P.extra + 1)) (ρ : Fin 3 → ZMod 6)
    (y : Node) : Prop := Leaves P i u a (fun m κ => κ = ρ m) y

theorem pinned {S : Fin 3 → ZMod 6 → Prop} {y : Node} {u' : Fin 3 → Node} {a' : Fin 3 → Fin (P.extra + 1)}
    (h : Leaves P i u a S y) (hu : ∀ m, m ≠ i → u' m = u m ∧ a' m = a m) (hρ : ∀ m, m ≠ i → S m (ρ m)) :
    Left P i u' a' ρ y := by
  intro ρ' h'
  obtain ⟨w, o, t, e1, e2, hw, ho, hO, hr, hi, hs, hp⟩ := h ρ' fun m hm => by rw [h' m hm]; exact hρ m hm
  exact ⟨w, o, t, e1, e2, hw, ho, hO, hr, hi, fun m hm => by rw [(hu m hm).1, (hu m hm).2]; exact hs m hm, hp⟩

theorem Left.start (h : Left P i u a ρ b) (hu : ∀ m n, m ≠ i → n ≠ i → u m = u n → m = n) :
    ∃ w o C, Sim P ρ i b w o C (base u a i) := by
  obtain ⟨w, o, t, e1, e2, hw, ho, hO, hr, hi, hs, hp⟩ := h ρ fun _ _ => rfl
  obtain ⟨C, pn⟩ := t
  obtain rfl : pn = fun _ => none := funext hp
  refine ⟨w, o, C, e1, e2, hw, ho, hO, hr, fun m => ?_, ⟨fun m n h1 h2 he => ?_, fun _ _ h => nomatch h⟩,
    by simp [base], fun m hm => by simpa [base] using hm⟩
  · change decide (m ≠ i) = C.alive m ∧ (_ → (⟨u m, none⟩ : Silbot.Shape) = rest.sh (C.shape m) ∧ a m = C.colour m)
    by_cases hm : m = i
    · subst hm; simp only at hi; rw [hi]; simp
    · obtain ⟨h1, h2, h3⟩ := hs m hm
      simp only at h1 h2 h3
      rw [h1, h2, h3, rest_sh]; simp [hm]
  · exact hu m n (by simpa [base] using h1) (by simpa [base] using h2) he

/-- If one survivor does not keep its shape, the other one does. -/
theorem Sim.const (hP : OneSearches P) (S : Sim P ρ i b w o C (base u a i)) {f : ℕ → Fin 3}
    (hf : ∀ x t, ∃ v ≥ t, f v = x) {s q : Fin 3} (hs : s ≠ i) (hq : q ≠ i) (sq : s ≠ q) {n : ℕ}
    (h : (ser P w o C f n).shape s ≠ ⟨u s, none⟩) (n : ℕ) :
    (go P w o (turns f) ⟨C, fun _ => none⟩ n).cfg.shape q = ⟨u q, none⟩ := by
  have e1 : C.shape s = ⟨u s, none⟩ := S.shape hs
  have e2 : C.shape q = ⟨u q, none⟩ := S.shape hq
  rcases hP w o ⟨C, fun _ => none⟩ s q i S.adm S.chir S.reached sq hs hq (by rw [S.alive]; exact S.live s hs)
    (by rw [S.alive]; exact S.live q hq) (by rw [S.alive]; exact S.dead) (by rw [e1]) (by rw [e2]) (fun _ => rfl)
    _ (ser_plays hf) with H | H
  · rename_i n0
    have := H (2 * n0)
    rw [ser_go] at this
    exact absurd (this.trans e1) h
  · exact (H n).trans e2

/-- If one survivor keeps its shape and the other one dies, the first one names the hole from its node. -/
theorem Sim.names (hS : ∀ w : World, w.Admitted → Solves .exact P w) (S : Sim P ρ i b w o C (base u a i))
    {f : ℕ → Fin 3} (hf : ∀ x t, ∃ v ≥ t, f v = x) {s q : Fin 3} (hs : s ≠ i) (hq : q ≠ i) (sq : s ≠ q)
    (bq : Fresh.Box 10 (u q)) (hc : ∀ n, (go P w o (turns f) ⟨C, fun _ => none⟩ n).cfg.shape q = ⟨u q, none⟩)
    {n : ℕ} (hd : (go P w o (turns f) ⟨C, fun _ => none⟩ n).cfg.alive s = false) :
    (P.out (seesNobody _)).Nonempty ∧ ∀ l ∈ P.out (seesNobody _), u q + Fresh.disp (ρ q) l = b := by
  have he := ser_plays (P := P) (w := w) (o := o) (C := C) hf
  obtain ⟨T, hT⟩ := (S.reached.good (hS _ S.adm) S.chir) _ he.1 he.2
  have aq : C.alive q = true := by rw [S.alive]; exact S.live q hq
  have hne : u q ≠ w.hole := by
    have := off_hole S.adm S.reached q aq
    rwa [show C.shape q = ⟨u q, none⟩ from S.shape hq] at this
  have lv := still_lives (s := ⟨C, fun _ => none⟩) aq hne hc
  have d1 := dead_go hd T
  have d2 := dead_go (P := P) (w := w) (o := o) (e := turns f) (s := ⟨C, fun _ => none⟩) (n := 0) (j := i)
    (by change C.alive i = false; rw [S.alive]; exact S.dead) (n + T)
  rw [Nat.zero_add] at d2
  have := lone_names (P := P) (w := w) (o := o) (j := q) (q := u q)
    (by rw [S.area]; exact box_clear bq le_rfl) (by rw [S.rot q hq])
    (S := (go P w o (turns f) ⟨C, fun _ => none⟩ (n + T)).cfg) (fun z hz => by
      rcases three sq hs hq z with rfl | rfl | rfl
      · rw [d1] at hz; exact nomatch hz
      · rfl
      · rw [d2] at hz; exact nomatch hz) (hc _) ((hT (n + T) (by omega)).2 q (lv _))
  rwa [S.rot q hq, S.hole] at this

end Sim

/-! ## Reached without entering a hole -/

section Track
variable {P : Algo} {ρ : Fin 3 → ZMod 6} {i s q : Fin 3} {y y' b : Node} {X D : Config (P.extra + 1)}
  {u : Fin 3 → Node} {a : Fin 3 → Fin (P.extra + 1)} {M M' : Config (P.extra + 1) → Prop}

/-- No survivor stands on one of the two holes. -/
def Off (i : Fin 3) (y y' : Node) {n : ℕ} (D : Config n) : Prop :=
  ∀ m, m ≠ i → (D.shape m).head ≠ y ∧ (D.shape m).head ≠ y'

/-- `X` is reached from the two survivors by turns that never enter one of the holes, and `M` held on the way. -/
def Track (P : Algo) (ρ : Fin 3 → ZMod 6) (i : Fin 3) (u : Fin 3 → Node) (a : Fin 3 → Fin (P.extra + 1))
    (y y' : Node) (M : Config (P.extra + 1) → Prop) (X : Config (P.extra + 1)) : Prop :=
  ∃ (f : ℕ → Fin 3) (n : ℕ), paces P ρ (base u a i) f n = X ∧
    (∀ q ≤ n, Off i y y' (paces P ρ (base u a i) f q)) ∧ ∃ q ≤ n, M (paces P ρ (base u a i) f q)

theorem Track.off (T : Track P ρ i u a y y' M X) : Off i y y' X := by
  obtain ⟨f, n, rfl, h, -⟩ := T; exact h n le_rfl

theorem Track.alive (T : Track P ρ i u a y y' M X) (m : Fin 3) : X.alive m = decide (m ≠ i) := by
  obtain ⟨f, n, rfl, -, -⟩ := T; rw [paces_alive]; rfl

/-- The order that led to `X`, then `m`, then all in turn. -/
theorem Track.fair (T : Track P ρ i u a y y' M X) (m : Fin 3) : ∃ (f : ℕ → Fin 3) (n : ℕ),
    (∀ x t, ∃ v ≥ t, f v = x) ∧ f n = m ∧ paces P ρ (base u a i) f n = X ∧
      (∀ q ≤ n, Off i y y' (paces P ρ (base u a i) f q)) ∧ ∃ q ≤ n, M (paces P ρ (base u a i) f q) := by
  obtain ⟨f, n, h1, h2, q0, h3, h4⟩ := T
  let g : ℕ → Fin 3 := fun q => if q < n then f q else if q = n then m else round3 q
  have e : ∀ q ≤ n, paces P ρ (base u a i) g q = paces P ρ (base u a i) f q := fun q hq =>
    paces_congr fun r hr => ite_eq_left (by omega)
  refine ⟨g, n, fun x t => ?_, ?_, by rw [e n le_rfl]; exact h1, fun q hq => by rw [e q hq]; exact h2 q hq, q0, h3,
    by rw [e q0 h3]; exact h4⟩
  · obtain ⟨v, hv, h⟩ := round3_fair x (t + n + 1)
    refine ⟨v, by omega, ?_⟩
    change (if v < n then f v else if v = n then m else round3 v) = x
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]; exact h
  · change (if n < n then f n else if n = n then m else round3 n) = m
    rw [ite_eq_right (by omega), ite_eq_left rfl]

/-- One more turn; the record `M` may be replaced by something that holds now. -/
theorem Track.push (T : Track P ρ i u a y y' M X) {m : Fin 3} (h : Off i y y' (pace P ρ X m))
    (hM : (∀ D, M D → M' D) ∨ M' (pace P ρ X m)) : Track P ρ i u a y y' M' (pace P ρ X m) := by
  obtain ⟨f, n, -, h0, h1, h2, q0, h3, h4⟩ := T.fair m
  have e : paces P ρ (base u a i) f (n + 1) = pace P ρ X m := by rw [paces, h1, h0]
  refine ⟨f, n + 1, e, fun q hq => ?_, ?_⟩
  · rcases Nat.lt_or_ge q (n + 1) with h' | h'
    · exact h2 q (by omega)
    · obtain rfl : q = n + 1 := by omega
      rw [e]; exact h
  · rcases hM with hM | hM
    · exact ⟨q0, by omega, hM _ h4⟩
    · exact ⟨n + 1, le_rfl, by rw [e]; exact hM⟩

/-- What is fixed: the survivors stand on two nodes in the open field, and there are two holes elsewhere. -/
structure Site (i : Fin 3) (u : Fin 3 → Node) (y y' : Node) : Prop where
  apart : ∀ m n, m ≠ i → n ≠ i → u m = u n → m = n
  box : ∀ m, m ≠ i → Fresh.Box 10 (u m)
  off : ∀ m, m ≠ i → u m ≠ y ∧ u m ≠ y'
  two : y ≠ y'

theorem Off.at (h : Off i y y' D) (hb : b = y ∨ b = y') {m : Fin 3} (hm : m ≠ i) : (D.shape m).head ≠ b := by
  rcases hb with rfl | rfl
  exacts [(h m hm).1, (h m hm).2]

/-- If a survivor enters a hole, the other one names it from its first node. -/
theorem enter_names (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w) (Q : Site i u y y')
    (hb : b = y ∨ b = y') (h : Left P i u a ρ b) (T : Track P ρ i u a y y' M X) (hs : s ≠ i) (hq : q ≠ i)
    (sq : s ≠ q) (hd : ((pace P ρ X s).shape s).head = b) :
    (P.out (seesNobody _)).Nonempty ∧ ∀ l ∈ P.out (seesNobody _), u q + Fresh.disp (ρ q) l = b := by
  obtain ⟨w, o, C, S⟩ := h.start Q.apart
  obtain ⟨f, n, hf, h0, h1, h2, -⟩ := T.fair s
  have S' := S.run f n fun r hr m hm => (h2 r hr).at hb hm
  rw [h1] at S'
  have e : ser P w o C f (n + 1) = tn P w o (ser P w o C f n) s := by rw [ser, h0]
  rw [S'.form hs] at e
  have e1 : (ser P w o C f (n + 1)).shape s = (pace P ρ X s).shape s := by rw [e]; exact Function.update_self ..
  have hub : u s ≠ b := by
    rcases hb with rfl | rfl
    exacts [(Q.off s hs).1, (Q.off s hs).2]
  have hc := S.const hP hf hs hq sq (n := n + 1) (by
    rw [e1]; intro h; rw [h] at hd; exact hub hd)
  refine S.names hS hf hs hq sq (Q.box q hq) hc (n := 2 * (n + 1)) ?_
  rw [ser_go, e]
  simp [hd]

/-- If one survivor has moved, the other one keeps its shape. -/
theorem moved_const (hP : OneSearches P) (Q : Site i u y y') (h : Left P i u a ρ y)
    (T : Track P ρ i u a y y' (fun D => D.shape s ≠ ⟨u s, none⟩) X) (hs : s ≠ i) (hq : q ≠ i) (sq : s ≠ q) :
    (pace P ρ X q).shape q = ⟨u q, none⟩ := by
  obtain ⟨w, o, C, S⟩ := h.start Q.apart
  obtain ⟨f, n, hf, h0, h1, h2, r, hr, h3⟩ := T.fair q
  have S1 := S.run f r fun r' hr' m hm => (h2 r' (by omega)).at (Or.inl rfl) hm
  have S' := S.run f n fun r hr m hm => (h2 r hr).at (Or.inl rfl) hm
  rw [h1] at S'
  have hc := S.const hP hf hs hq sq (n := r) (by rw [S1.shape hs]; exact h3) (2 * (n + 1))
  rw [ser_go] at hc
  change (ser P w o C f (n + 1)).shape q = _ at hc
  rw [ser, h0, S'.form hq] at hc
  exact (Function.update_self (β := fun _ => Silbot.Shape) ..).symm.trans hc

/-- If a survivor leaves its shape, the other one names one of the holes from its first node. -/
theorem leave_names (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w) (Q : Site i u y y')
    (h : Left P i u a ρ y) (h' : Left P i u a ρ y') (T : Track P ρ i u a y y' M X) (hs : s ≠ i) (hq : q ≠ i)
    (sq : s ≠ q) (hd0 : (pace P ρ X s).shape s ≠ ⟨u s, none⟩) : ∃ b, (b = y ∨ b = y') ∧
      (P.out (seesNobody _)).Nonempty ∧ ∀ l ∈ P.out (seesNobody _), u q + Fresh.disp (ρ q) l = b := by
  obtain ⟨w, o, C, S⟩ := h.start Q.apart
  obtain ⟨w', o', C', S'⟩ := h'.start Q.apart
  obtain ⟨f, n, hf, h0, h1, h2, -⟩ := T.fair s
  have key : ∀ {b w o C}, (b = y ∨ b = y') → Sim P ρ i b w o C (base u a i) →
      ∀ n, (go P w o (turns f) ⟨C, fun _ => none⟩ n).cfg.shape q = ⟨u q, none⟩ := by
    intro b w o C hb S
    have S1 := S.run f n fun r hr m hm => (h2 r hr).at hb hm
    rw [h1] at S1
    refine S.const hP hf hs hq sq (n := n + 1) ?_
    rw [ser, h0, S1.form hs]
    exact fun h => hd0 ((Function.update_self (β := fun _ => Silbot.Shape) ..).symm.trans h)
  have fin : ∀ {b w o C}, (b = y ∨ b = y') → Sim P ρ i b w o C (base u a i) → ∀ {n m}, m ≠ i →
      (go P w o (turns f) ⟨C, fun _ => none⟩ n).cfg.alive m = false → ∃ b, (b = y ∨ b = y') ∧
        (P.out (seesNobody _)).Nonempty ∧ ∀ l ∈ P.out (seesNobody _), u q + Fresh.disp (ρ q) l = b := by
    intro b w o C hb S n m hm hd
    have hc := key hb S
    rcases three sq hs hq m with rfl | rfl | rfl
    · exact ⟨b, hb, S.names hS hf hs hq sq (Q.box q hq) hc hd⟩
    · have := still_lives (P := P) (w := w) (o := o) (e := turns f) (s := ⟨C, fun _ => none⟩) (j := m)
        (by change C.alive m = true; rw [S.alive]; exact S.live m hm) (by
          rw [S.hole]
          rcases hb with rfl | rfl
          exacts [(Q.off m hm).1, (Q.off m hm).2]) hc n
      rw [hd] at this; exact nomatch this
    · exact absurd rfl hm
  obtain ⟨n, m, hm, hd | hd⟩ := pair_death (i := i) (hS _ S.adm) (hS _ S'.adm) (S'.area.trans S.area.symm)
    (by rw [S.hole, S'.hole]; exact Q.two.symm) S.adm.distinct S'.adm.distinct S.chir S'.chir
    (fun m hm => by rw [S.rot m hm, S'.rot m hm]) S.reached S'.reached
    (by change C.alive i = false; rw [S.alive]; exact S.dead)
    (by change C'.alive i = false; rw [S'.alive]; exact S'.dead)
    (fun m hm => ⟨(S'.alive m).trans (S.alive m).symm, (S'.shape hm).trans (S.shape hm).symm,
      (S'.colour hm).trans (S.colour hm).symm⟩) (fun _ => rfl) (fun _ => rfl)
    (ser_plays (P := P) (w := w) (o := o) hf) (ser_plays (P := P) (w := w') (o := o') hf)
  · exact fin (Or.inl rfl) S hm hd
  · exact fin (Or.inr rfl) S' hm hd

/-- **The survivors cannot go on forever without entering a hole.** `K` holds at `X`, and from every configuration
in `K` some turns, one of every particle at least, lead back to `K` off the two holes. -/
theorem endless (hS : ∀ w : World, w.Admitted → Solves .exact P w) (Q : Site i u y y') (h : Left P i u a ρ y)
    (h' : Left P i u a ρ y') (T : Track P ρ i u a y y' M X) {K : Config (P.extra + 1) → Prop} (hX : K X)
    (hK : ∀ D, K D → ∃ (f : ℕ → Fin 3) (N : ℕ), (∀ x, ∃ v < N, f v = x) ∧
      (∀ q ≤ N, Off i y y' (paces P ρ D f q)) ∧ K (paces P ρ D f N)) : False := by
  obtain ⟨f, hf, safe⟩ : ∃ f : ℕ → Fin 3, (∀ x t, ∃ v ≥ t, f v = x) ∧ ∀ n, Off i y y' (paces P ρ X f n) := by
    choose F N h1 h2 h3 using hK
    let nx : {D // K D} × ℕ → {D // K D} × ℕ := fun p =>
      if p.2 + 1 < N p.1.1 p.1.2 then (p.1, p.2 + 1) else (⟨_, h3 p.1.1 p.1.2⟩, 0)
    let st : ℕ → {D // K D} × ℕ := fun n => nx^[n] (⟨X, hX⟩, 0)
    have sq : ∀ n, st (n + 1) = nx (st n) := fun n => Function.iterate_succ_apply' nx n _
    have pos : ∀ D hD, 0 < N D hD := fun D hD => by
      obtain ⟨v, hv, -⟩ := h1 D hD 0
      exact lt_of_le_of_lt (Nat.zero_le v) hv
    let f : ℕ → Fin 3 := fun n => F (st n).1.1 (st n).1.2 (st n).2
    have inv : ∀ n, (st n).2 < N (st n).1.1 (st n).1.2 ∧
        paces P ρ X f n = paces P ρ (st n).1.1 (F (st n).1.1 (st n).1.2) (st n).2 := by
      intro n
      induction n with
      | zero => exact ⟨pos _ _, rfl⟩
      | succ n ih =>
        obtain ⟨i1, i2⟩ := ih
        have e : paces P ρ X f (n + 1) =
            paces P ρ (st n).1.1 (F (st n).1.1 (st n).1.2) ((st n).2 + 1) := by
          rw [paces, i2]; rfl
        rw [e, sq]
        by_cases hr : (st n).2 + 1 < N (st n).1.1 (st n).1.2
        · have : nx (st n) = ((st n).1, (st n).2 + 1) := ite_eq_left hr
          rw [this]; exact ⟨hr, rfl⟩
        · have : nx (st n) = (⟨_, h3 (st n).1.1 (st n).1.2⟩, 0) := ite_eq_right hr
          rw [this, show (st n).2 + 1 = N (st n).1.1 (st n).1.2 by omega]
          exact ⟨pos _ _, rfl⟩
    have adv : ∀ d n, (st n).2 + d < N (st n).1.1 (st n).1.2 → st (n + d) = ((st n).1, (st n).2 + d) := by
      intro d
      induction d with
      | zero => intro n _; rfl
      | succ d ih =>
        intro n hd
        rw [← add_assoc, sq, ih n (by omega)]
        exact ite_eq_left (by simpa [add_assoc] using hd)
    refine ⟨f, fun x t => ?_, fun n => by rw [(inv n).2]; exact h2 _ _ _ (inv n).1.le⟩
    have i1 := (inv t).1
    have e1 := adv (N (st t).1.1 (st t).1.2 - 1 - (st t).2) t (by omega)
    generalize hv : t + (N (st t).1.1 (st t).1.2 - 1 - (st t).2) = v at e1
    have e2 : (st (v + 1)).2 = 0 := by
      rw [sq, e1]
      have : ¬ ((st t).2 + (N (st t).1.1 (st t).1.2 - 1 - (st t).2) + 1 < N (st t).1.1 (st t).1.2) := by omega
      exact congrArg Prod.snd (ite_eq_right this)
    obtain ⟨r, hr, hx⟩ := h1 (st (v + 1)).1.1 (st (v + 1)).1.2 x
    refine ⟨v + 1 + r, by omega, ?_⟩
    change F (st (v + 1 + r)).1.1 (st (v + 1 + r)).1.2 (st (v + 1 + r)).2 = x
    rw [adv r (v + 1) (by rw [e2]; omega), e2, zero_add]
    exact hx
  obtain ⟨g, n, -, -, h1, h2, -⟩ := T.fair i
  have go' : ∀ {b w o C}, (b = y ∨ b = y') → Sim P ρ i b w o C (base u a i) → Sim P ρ i b w o (ser P w o C g n) X := by
    intro b w o C hb S
    have := S.run g n fun r hr m hm => (h2 r hr).at hb hm
    rwa [h1] at this
  obtain ⟨w, o, C, S⟩ := h.start Q.apart
  obtain ⟨w', o', C', S'⟩ := h'.start Q.apart
  replace S := go' (Or.inl rfl) S
  replace S' := go' (Or.inr rfl) S'
  generalize ser P w o C g n = C at S
  generalize ser P w' o' C' g n = C' at S'
  have fin : ∀ {b w o C}, (b = y ∨ b = y') → Sim P ρ i b w o C X → ∀ {n m}, m ≠ i →
      ¬ (go P w o (turns f) ⟨C, fun _ => none⟩ n).cfg.alive m = false := by
    intro b w o C hb S n m hm hd
    have := dead_go hd n
    rw [← two_mul, ser_go] at this
    have S1 := S.run f n fun r _ m hm => (safe r).at hb hm
    change (ser P w o C f n).alive m = false at this
    rw [S1.alive, S1.live m hm] at this
    exact nomatch this
  obtain ⟨n, m, hm, hd | hd⟩ := pair_death (i := i) (hS _ S.adm) (hS _ S'.adm) (S'.area.trans S.area.symm)
    (by rw [S.hole, S'.hole]; exact Q.two.symm) S.adm.distinct S'.adm.distinct S.chir S'.chir
    (fun m hm => by rw [S.rot m hm, S'.rot m hm]) S.reached S'.reached
    (by change C.alive i = false; rw [S.alive]; exact S.dead)
    (by change C'.alive i = false; rw [S'.alive]; exact S'.dead)
    (fun m hm => ⟨(S'.alive m).trans (S.alive m).symm, (S'.shape hm).trans (S.shape hm).symm,
      (S'.colour hm).trans (S.colour hm).symm⟩) (fun _ => rfl) (fun _ => rfl)
    (ser_plays (P := P) (w := w) (o := o) hf) (ser_plays (P := P) (w := w') (o := o') hf)
  · exact fin (Or.inl rfl) S hm hd
  · exact fin (Or.inr rfl) S' hm hd

end Track

/-! ## The rotation of the survivor that stays is hidden -/

section Hidden
variable {P : Algo} {ρ₁ ρ₂ : Fin 3 → ZMod 6} {i s q : Fin 3} {y y' : Node} {X D : Config (P.extra + 1)}
  {u : Fin 3 → Node} {a : Fin 3 → Fin (P.extra + 1)} {M : Config (P.extra + 1) → Prop} {l : List (ZMod 6)}

/-- Configurations that both choices of rotations reach alike: `s` takes a turn, or `q` takes a turn that has the same
effect in both. -/
inductive Alike (P : Algo) (ρ₁ ρ₂ : Fin 3 → ZMod 6) (s q : Fin 3) (X : Config (P.extra + 1)) :
    Config (P.extra + 1) → Prop
  | start : Alike P ρ₁ ρ₂ s q X X
  | left {D : Config (P.extra + 1)} : Alike P ρ₁ ρ₂ s q X D → Alike P ρ₁ ρ₂ s q X (pace P ρ₁ D s)
  | right {D : Config (P.extra + 1)} : Alike P ρ₁ ρ₂ s q X D → pace P ρ₁ D q = pace P ρ₂ D q →
      Alike P ρ₁ ρ₂ s q X (pace P ρ₁ D q)

/-- **With two colours a survivor that stays cannot tell the other one its rotation.** The survivor `q` keeps its
node and names `y` in one rotation and `y'` in the other; the other one, `s`, has the same rotation in both. Then
the two rules cannot both solve: `s` has to enter another hole for each rotation of `q`, but whatever `q` can show
to `s` is a change of its colour, and with two colours one of the two rotations shows nothing, or both show the
same. `X` is reached for both rotations, and from there `q` keeps its shape (`hB`). -/
theorem hidden (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (Q : Site i u y y') (hs : s ≠ i) (hq : q ≠ i)
    (sq : s ≠ q) (L : ∀ ρ, ρ = ρ₁ ∨ ρ = ρ₂ → Left P i u a ρ y ∧ Left P i u a ρ y') (e : ρ₁ s = ρ₂ s)
    (hl : l ∈ P.out (seesNobody _)) (n₁ : u q + Fresh.disp (ρ₁ q) l = y) (n₂ : u q + Fresh.disp (ρ₂ q) l = y')
    (T : ∀ ρ, ρ = ρ₁ ∨ ρ = ρ₂ → Track P ρ i u a y y' M X) (hX : X.shape q = ⟨u q, none⟩)
    (hB : ∀ ρ, ρ = ρ₁ ∨ ρ = ρ₂ → ∀ D, Track P ρ i u a y y' M D → (pace P ρ D q).shape q = ⟨u q, none⟩) :
    False := by
  have es : ∀ ρ, ρ = ρ₁ ∨ ρ = ρ₂ → ∀ D, pace P ρ D s = pace P ρ₁ D s := by
    rintro ρ (rfl | rfl) D
    exacts [rfl, pace_rot e.symm]
  -- every configuration of `Alike` is reached off the holes for both rotations
  have key : ∀ D, Alike P ρ₁ ρ₂ s q X D →
      (∀ ρ, ρ = ρ₁ ∨ ρ = ρ₂ → Track P ρ i u a y y' M D) ∧ D.shape q = ⟨u q, none⟩ := by
    intro D hD
    induction hD with
    | start => exact ⟨T, hX⟩
    | @left D _ ih =>
      obtain ⟨t, sh⟩ := ih
      have off : Off i y y' (pace P ρ₁ D s) := by
        intro m hm
        by_cases hms : m = s
        · subst hms
          refine ⟨fun h => ?_, fun h => ?_⟩
          · have h2 := (enter_names hP hS Q (Or.inl rfl) (L _ (Or.inr rfl)).1 (t _ (Or.inr rfl)) hs hq sq
              (by rw [es _ (Or.inr rfl)]; exact h)).2 l hl
            exact Q.two (h2.symm.trans n₂)
          · have h2 := (enter_names hP hS Q (Or.inr rfl) (L _ (Or.inl rfl)).2 (t _ (Or.inl rfl)) hs hq sq h).2 l hl
            exact Q.two (n₁.symm.trans h2)
        · rw [pace_other hms]; exact (t _ (Or.inl rfl)).off m hm
      refine ⟨fun ρ hρ => ?_, by rw [pace_other sq.symm]; exact sh⟩
      have := (t ρ hρ).push (M' := M) (m := s) (by rw [es ρ hρ]; exact off) (Or.inl fun _ h => h)
      rwa [es ρ hρ] at this
    | @right D _ hr ih =>
      obtain ⟨t, sh⟩ := ih
      have h1 := hB _ (Or.inl rfl) D (t _ (Or.inl rfl))
      have off : Off i y y' (pace P ρ₁ D q) := by
        intro m hm
        by_cases hmq : m = q
        · subst hmq; rw [h1]; exact Q.off m hm
        · rw [pace_other hmq]; exact (t _ (Or.inl rfl)).off m hm
      refine ⟨fun ρ hρ => ?_, h1⟩
      have eq : pace P ρ D q = pace P ρ₁ D q := by rcases hρ with rfl | rfl; exacts [rfl, hr.symm]
      have := (t ρ hρ).push (M' := M) (m := q) (by rw [eq]; exact off) (Or.inl fun _ h => h)
      rwa [eq] at this
  let J : ℕ → Config (P.extra + 1) → Config (P.extra + 1) := fun n D => (fun D => pace P ρ₁ D s)^[n] D
  have Js : ∀ n D, J (n + 1) D = pace P ρ₁ (J n D) s := fun n D => Function.iterate_succ_apply' _ n D
  have JA : ∀ {D}, Alike P ρ₁ ρ₂ s q X D → ∀ n, Alike P ρ₁ ρ₂ s q X (J n D) := by
    intro D hD n
    induction n with
    | zero => exact hD
    | succ n ih => rw [Js]; exact ih.left
  have offA : ∀ {D}, Alike P ρ₁ ρ₂ s q X D → Off i y y' D := fun hD => ((key _ hD).1 _ (Or.inl rfl)).off
  have idle : ∀ {D ρ}, Alike P ρ₁ ρ₂ s q X D → pace P ρ D i = D := fun hD => pace_dead (by
    rw [((key _ hD).1 _ (Or.inl rfl)).alive]; simp)
  by_cases H : ∀ D, Alike P ρ₁ ρ₂ s q X D → ∃ n, Alike P ρ₁ ρ₂ s q X (pace P ρ₁ (J n D) q)
  · -- the first rotation of `q` can go on forever
    refine endless hS Q (L _ (Or.inl rfl)).1 (L _ (Or.inl rfl)).2 (T _ (Or.inl rfl)) (K := Alike P ρ₁ ρ₂ s q X)
      .start fun D hD => ?_
    obtain ⟨n, hn⟩ := H D hD
    let f : ℕ → Fin 3 := fun r => if r < n then s else if r = n then q else if r = n + 1 then i else s
    have f1 : ∀ r < n, f r = s := fun r hr => ite_eq_left hr
    have f2 : f n = q := (ite_eq_right (lt_irrefl n)).trans (ite_eq_left rfl)
    have f3 : f (n + 1) = i := (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (ite_eq_left rfl))
    have f4 : f (n + 2) = s := (ite_eq_right (by omega)).trans ((ite_eq_right (by omega)).trans (ite_eq_right (by omega)))
    have p1 : ∀ r ≤ n, paces P ρ₁ D f r = J r D := by
      intro r
      induction r with
      | zero => intro _; rfl
      | succ r ih => intro hr; rw [paces, ih (by omega), f1 r (by omega), Js]
    have p2 : paces P ρ₁ D f (n + 1) = pace P ρ₁ (J n D) q := by rw [paces, p1 n le_rfl, f2]
    have p3 : paces P ρ₁ D f (n + 2) = pace P ρ₁ (J n D) q := by rw [paces, p2, f3, idle hn]
    have p4 : paces P ρ₁ D f (n + 3) = pace P ρ₁ (pace P ρ₁ (J n D) q) s := by rw [paces, p3, f4]
    refine ⟨f, n + 3, fun x => ?_, fun r hr => ?_, by rw [p4]; exact hn.left⟩
    · rcases three sq hs hq x with rfl | rfl | rfl
      exacts [⟨n + 2, by omega, f4⟩, ⟨n, by omega, f2⟩, ⟨n + 1, by omega, f3⟩]
    · rcases (by omega : r ≤ n ∨ r = n + 1 ∨ r = n + 2 ∨ r = n + 3) with h | rfl | rfl | rfl
      · rw [p1 r h]; exact offA (JA hD r)
      · rw [p2]; exact offA hn
      · rw [p3]; exact offA hn
      · rw [p4]; exact offA hn.left
  · -- otherwise the second rotation shows nothing from some configuration on
    push Not at H
    obtain ⟨Z, hZ, hno⟩ := H
    have still : ∀ n, pace P ρ₂ (J n Z) q = J n Z := by
      intro n
      have hA := JA hZ n
      obtain ⟨t, sh⟩ := key _ hA
      have al : (J n Z).alive q = true := by rw [(t _ (Or.inl rfl)).alive]; simp [hq]
      have r1 := pace_still al ((hB _ (Or.inl rfl) _ (t _ (Or.inl rfl))).trans sh.symm)
      have r2 := pace_still al ((hB _ (Or.inr rfl) _ (t _ (Or.inr rfl))).trans sh.symm)
      have back : ∀ c : Fin (P.extra + 1), c = (J n Z).colour q →
          (⟨(J n Z).shape, Function.update (J n Z).colour q c, (J n Z).alive⟩ : Config (P.extra + 1)) = J n Z := by
        rintro c rfl; rw [Function.update_eq_self]
      have c1 : (J n Z).colour q ≠ (decision P Fresh.field (J n Z) q ⟨ρ₁ q, false⟩).1.getD ((J n Z).colour q) := by
        intro h
        refine hno n ?_
        rw [r1, back _ h.symm]; exact hA
      have c2 : (decision P Fresh.field (J n Z) q ⟨ρ₂ q, false⟩).1.getD ((J n Z).colour q) ≠
          (decision P Fresh.field (J n Z) q ⟨ρ₁ q, false⟩).1.getD ((J n Z).colour q) := by
        intro h
        exact hno n (hA.right (by rw [r1, r2, h]))
      rw [r2, back _ (two _ _ _ c1 c2)]
    refine endless hS Q (L _ (Or.inr rfl)).1 (L _ (Or.inr rfl)).2 ((key _ hZ).1 _ (Or.inr rfl))
      (K := fun D => ∃ n, D = J n Z) ⟨0, rfl⟩ ?_
    rintro _ ⟨n, rfl⟩
    let f : ℕ → Fin 3 := fun r => if r = 0 then q else if r = 1 then i else s
    have p1 : paces P ρ₂ (J n Z) f 1 = J n Z := still n
    have p2 : paces P ρ₂ (J n Z) f 2 = J n Z := by
      rw [paces, p1]; exact idle (JA hZ n)
    have p3 : paces P ρ₂ (J n Z) f 3 = J (n + 1) Z := by
      rw [paces, p2, Js]; exact es _ (Or.inr rfl) _
    refine ⟨f, 3, fun x => ?_, fun r hr => ?_, n + 1, p3⟩
    · rcases three sq hs hq x with rfl | rfl | rfl
      exacts [⟨2, by omega, rfl⟩, ⟨0, by omega, rfl⟩, ⟨1, by omega, rfl⟩]
    · rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
      · exact offA (JA hZ n)
      · rw [p1]; exact offA (JA hZ n)
      · rw [p2]; exact offA (JA hZ n)
      · rw [p3]; exact offA (JA hZ _)

theorem base_track (Q : Site i u y y') (ρ : Fin 3 → ZMod 6) :
    Track P ρ i u a y y' (fun _ => True) (base u a i) :=
  ⟨fun _ => i, 0, rfl, fun q hq m hm => by obtain rfl := Nat.le_zero.1 hq; exact Q.off m hm, 0, le_rfl, trivial⟩

/-- **`hidden` from the start**, if the survivor `s` does not name one of the holes itself. -/
theorem hidden_start (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (Q : Site i u y y') (hs : s ≠ i) (hq : q ≠ i)
    (sq : s ≠ q) (L : ∀ ρ, ρ = ρ₁ ∨ ρ = ρ₂ → Left P i u a ρ y ∧ Left P i u a ρ y') (e : ρ₁ s = ρ₂ s)
    (hl : l ∈ P.out (seesNobody _)) (n₁ : u q + Fresh.disp (ρ₁ q) l = y) (n₂ : u q + Fresh.disp (ρ₂ q) l = y')
    (ns : u s + Fresh.disp (ρ₁ s) l ≠ y ∧ u s + Fresh.disp (ρ₁ s) l ≠ y') : False := by
  refine hidden (M := fun _ => True) hP hS two Q hs hq sq L e hl n₁ n₂ (fun ρ _ => base_track Q ρ) rfl
    fun ρ hρ D hD => ?_
  by_contra hd
  obtain ⟨b, hb, -, h⟩ := leave_names hP hS Q (L ρ hρ).1 (L ρ hρ).2 hD hq hs sq.symm hd
  have h := h l hl
  rw [show ρ s = ρ₁ s by rcases hρ with rfl | rfl; exacts [rfl, e.symm]] at h
  rcases hb with rfl | rfl
  exacts [ns.1 h, ns.2 h]

end Hidden

/-! ## Two rotations for each of the two survivors -/

section Four
variable {P : Algo} {i j k : Fin 3} {y y' : Node} {C : Config (P.extra + 1)}
  {u : Fin 3 → Node} {a : Fin 3 → Fin (P.extra + 1)} {R : Fin 3 → Bool → ZMod 6}

/-- First `p`, then `q`, then `i`. -/
def order (p q i : Fin 3) (r : ℕ) : Fin 3 := if r = 0 then p else if r = 1 then q else i

theorem lap {ρ : Fin 3 → ZMod 6} {C₁ C₂ : Config (P.extra + 1)} {p q : Fin 3} (pq : p ≠ q) (hp : p ≠ i) (hq : q ≠ i)
    (h1 : pace P ρ C p = C₁) (h2 : pace P ρ C₁ q = C₂) (h3 : pace P ρ C₂ i = C₂) (o : Off i y y' C)
    (o1 : Off i y y' C₁) (o2 : Off i y y' C₂) : (∀ x, ∃ v < 3, order p q i v = x) ∧
      (∀ r ≤ 3, Off i y y' (paces P ρ C (order p q i) r)) ∧ paces P ρ C (order p q i) 3 = C₂ := by
  have p1 : paces P ρ C (order p q i) 1 = C₁ := h1
  have p2 : paces P ρ C (order p q i) 2 = C₂ := by rw [paces, p1]; exact h2
  have p3 : paces P ρ C (order p q i) 3 = C₂ := by rw [paces, p2]; exact h3
  refine ⟨fun x => ?_, fun r hr => ?_, p3⟩
  · rcases three pq hp hq x with rfl | rfl | rfl
    exacts [⟨0, by omega, rfl⟩, ⟨1, by omega, rfl⟩, ⟨2, by omega, rfl⟩]
  · rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
    exacts [o, by rw [p1]; exact o1, by rw [p2]; exact o2, by rw [p3]; exact o2]

/-- `C` differs from the start in the colours at most, and all four choices of rotations reach it. -/
def Common (P : Algo) (i : Fin 3) (u : Fin 3 → Node) (a : Fin 3 → Fin (P.extra + 1)) (R : Fin 3 → Bool → ZMod 6)
    (y y' : Node) (C : Config (P.extra + 1)) : Prop :=
  (∀ m, m ≠ i → C.shape m = ⟨u m, none⟩) ∧
    ∀ t : Fin 3 → Bool, Track P (fun m => R m (t m)) i u a y y' (fun _ => True) C

/-- In both rotations the turn of `m` changes its colour. -/
def Flips (P : Algo) (R : Fin 3 → Bool → ZMod 6) (m : Fin 3) (C : Config (P.extra + 1)) : Prop :=
  ∀ t : Bool, (decision P Fresh.field C m ⟨R m t, false⟩).1.getD (C.colour m) ≠ C.colour m

/-- **Two survivors, two rotations of each, and every one of them names one hole in one rotation and the other hole
in the other one: impossible with two colours.** -/
theorem no_four (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (Q : Site i u y y') (hj : j ≠ i) (hk : k ≠ i)
    (jk : j ≠ k) (L : ∀ t : Fin 3 → Bool, Left P i u a (fun m => R m (t m)) y ∧ Left P i u a (fun m => R m (t m)) y')
    {l : List (ZMod 6)} (hl : l ∈ P.out (seesNobody _))
    (n : ∀ m, m ≠ i → u m + Fresh.disp (R m true) l = y ∧ u m + Fresh.disp (R m false) l = y') : False := by
  have al : ∀ {C}, Common P i u a R y y' C → ∀ m, m ≠ i → C.alive m = true := fun hC m hm => by
    rw [(hC.2 fun _ => true).alive]; simp [hm]
  have dead : ∀ {C ρ}, Common P i u a R y y' C → pace P ρ C i = C := fun hC => pace_dead (by
    rw [(hC.2 fun _ => true).alive]; simp)
  have off' : ∀ {C ρ m}, Common P i u a R y y' C → m ≠ i → Off i y y' (pace P ρ C m) := by
    intro C ρ m hC hm x hx
    by_cases hxm : x = m
    · subst hxm; rw [pace_head (by rw [hC.1 x hx]), hC.1 x hx]; exact Q.off x hx
    · rw [pace_other hxm, hC.1 x hx]; exact Q.off x hx
  -- nobody leaves its node from a common configuration
  have stay : ∀ {C}, Common P i u a R y y' C → ∀ m, m ≠ i → ∀ t : Fin 3 → Bool,
      (pace P (fun m => R m (t m)) C m).shape m = C.shape m := by
    intro C hC m hm t
    rw [hC.1 m hm]
    by_contra hd
    obtain ⟨q, hq, hmq⟩ : ∃ q, q ≠ i ∧ m ≠ q := by clear * - hm; revert m i; decide
    let ρ : Bool → Fin 3 → ZMod 6 := fun b x => R x (Function.update t q b x)
    have em : ∀ b, ρ b m = R m (t m) := fun b => by
      change R m (Function.update t q b m) = _; rw [Function.update_of_ne hmq]
    have eq : ∀ b, ρ b q = R q b := fun b => by
      change R q (Function.update t q b q) = _; rw [Function.update_self]
    have ep : ∀ b, pace P (ρ b) C m = pace P (fun m => R m (t m)) C m := fun b => pace_rot (em b)
    refine hidden (a := a) (ρ₁ := ρ true) (ρ₂ := ρ false) (X := pace P (fun m => R m (t m)) C m)
      (M := fun D => D.shape m ≠ ⟨u m, none⟩) hP hS two Q hm hq hmq ?_ ((em _).trans (em _).symm)
      hl (by rw [eq]; exact (n q hq).1) (by rw [eq]; exact (n q hq).2) ?_
      (by rw [pace_other hmq.symm]; exact hC.1 q hq) ?_
    · rintro _ (rfl | rfl); exacts [L _, L _]
    · have : ∀ b, Track P (ρ b) i u a y y' (fun D => D.shape m ≠ ⟨u m, none⟩) (pace P (fun m => R m (t m)) C m) :=
        fun b => by
          have := (hC.2 (Function.update t q b)).push (M' := fun D => D.shape m ≠ ⟨u m, none⟩) (m := m) (off' hC hm)
            (Or.inr (by change (pace P (ρ b) C m).shape m ≠ _; rw [ep]; exact hd))
          change Track P (ρ b) i u a y y' _ (pace P (ρ b) C m) at this
          rwa [ep] at this
      rintro _ (rfl | rfl); exacts [this _, this _]
    · rintro _ (rfl | rfl) D hD
      exacts [moved_const hP Q (L _).1 hD hm hq hmq, moved_const hP Q (L _).1 hD hm hq hmq]
  have form : ∀ {C}, Common P i u a R y y' C → ∀ m, m ≠ i → ∀ t : Fin 3 → Bool,
      pace P (fun m => R m (t m)) C m = ⟨C.shape, Function.update C.colour m
        ((decision P Fresh.field C m ⟨R m (t m), false⟩).1.getD (C.colour m)), C.alive⟩ :=
    fun hC m hm t => pace_still (al hC m hm) (stay hC m hm t)
  have offC : ∀ {C}, Common P i u a R y y' C → Off i y y' C := fun hC => (hC.2 fun _ => true).off
  -- in a common configuration one of the two changes its colour in both rotations
  have some : ∀ {C}, Common P i u a R y y' C → Flips P R j C ∨ Flips P R k C := by
    intro C hC
    by_contra hcon
    rw [not_or] at hcon
    obtain ⟨h1, h2⟩ := hcon
    unfold Flips at h1 h2
    push Not at h1 h2
    obtain ⟨tj, h1⟩ := h1
    obtain ⟨tk, h2⟩ := h2
    let t : Fin 3 → Bool := fun m => if m = j then tj else tk
    have t1 : t j = tj := ite_eq_left rfl
    have t2 : t k = tk := ite_eq_right jk.symm
    have e1 : pace P (fun m => R m (t m)) C j = C := by
      rw [form hC j hj t, t1, h1, Function.update_eq_self]
    have e2 : pace P (fun m => R m (t m)) C k = C := by
      rw [form hC k hk t, t2, h2, Function.update_eq_self]
    refine endless hS Q (L t).1 (L t).2 (hC.2 t) (K := fun D => D = C) rfl fun D hD => ?_
    subst hD
    obtain ⟨g1, g2, g3⟩ := lap jk hj hk e1 e2 (dead hC) (offC hC) (offC hC) (offC hC)
    exact ⟨_, 3, g1, g2, g3⟩
  -- it does so alike, and then the other one is the one that changes
  have flip : ∀ {C}, Common P i u a R y y' C → ∀ m, m ≠ i → Flips P R m C → ∃ C', (∀ t : Fin 3 → Bool,
      pace P (fun m => R m (t m)) C m = C') ∧ Common P i u a R y y' C' ∧ ¬ Flips P R m C' := by
    intro C hC m hm hF
    have same : ∀ t : Bool, (decision P Fresh.field C m ⟨R m t, false⟩).1.getD (C.colour m) =
        (decision P Fresh.field C m ⟨R m true, false⟩).1.getD (C.colour m) := fun t => two _ _ _ (hF true) (hF t)
    have e : ∀ t : Fin 3 → Bool, pace P (fun m => R m (t m)) C m = pace P (fun m => R m true) C m := fun t => by
      rw [form hC m hm t, same, ← form hC m hm fun _ => true]
    refine ⟨_, e, ⟨fun x hx => ?_, fun t => ?_⟩, fun hF' => hF' true ?_⟩
    · rw [form hC m hm fun _ => true]; exact hC.1 x hx
    · have := (hC.2 t).push (M' := fun _ => True) (m := m) (off' hC hm) (Or.inl fun _ h => h)
      rwa [e] at this
    · have own : decision P Fresh.field (pace P (fun m => R m true) C m) m ⟨R m true, false⟩ =
          decision P Fresh.field C m ⟨R m true, false⟩ := by
        rw [form hC m hm fun _ => true]
        exact decision_own _ _
      rw [own, pace_colour (al hC m hm)]
      have := hF true
      cases hd : (decision P Fresh.field C m ⟨R m true, false⟩).1 with
      | none => rw [hd] at this; exact absurd rfl this
      | some b => rfl
  have last : ∀ {p q : Fin 3}, p ≠ q → p ≠ i → q ≠ i → (∀ {C}, Common P i u a R y y' C → Flips P R p C ∨ Flips P R q C) →
      ∀ {C}, Common P i u a R y y' C → ¬ Flips P R p C := by
    intro p q pq hp hq alt C hC hF
    refine endless hS Q (L fun _ => true).1 (L fun _ => true).2 (hC.2 fun _ => true)
      (K := fun D => Common P i u a R y y' D ∧ Flips P R p D) ⟨hC, hF⟩ fun D hD => ?_
    obtain ⟨D1, e1, c1, f1⟩ := flip hD.1 p hp hD.2
    obtain ⟨D2, e2, c2, f2⟩ := flip c1 q hq ((alt c1).resolve_left f1)
    obtain ⟨g1, g2, g3⟩ := lap pq hp hq (e1 fun _ => true) (e2 fun _ => true) (dead c2) (offC hD.1) (offC c1) (offC c2)
    exact ⟨_, 3, g1, g2, by rw [g3]; exact ⟨c2, (alt c2).resolve_right f2⟩⟩
  have c0 : Common P i u a R y y' (base u a i) := ⟨fun _ _ => rfl, fun _ => base_track Q _⟩
  rcases some c0 with h | h
  · exact last jk hj hk some c0 h
  · exact last jk.symm hk hj (fun h => (some h).symm) c0 h

end Four

/-! ## The survivors of a push -/

section Push
variable {P : Algo} {p : Fin 3 → Node} {i j k : Fin 3} {a a' b c : Fin (P.extra + 1)} {A B : ZMod 6 → Prop}
  {κ κ' : ZMod 6} {x z : Node}

theorem sub3 (κ : ZMod 6) : κ - 3 - 3 = κ := by revert κ; decide

theorem disp_sub (κ : ZMod 6) (l : List (ZMod 6)) : Fresh.disp (κ - 3) l = -Fresh.disp κ l := by
  have := Fresh.disp_opp (κ - 3) l
  rw [sub_add_cancel] at this
  rw [this, neg_neg]

/-- **Two survivors that a half-turn exchanges, in two rotations each: impossible with two colours.** The hole `z`
belongs to them, so its image `v j + v k - z` does too. -/
theorem mirror_pair (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {v v' : Fin 3 → Node} {e e' : Fin 3 → Fin (P.extra + 1)} (L : Leaves P i v e (Rot j k A B) z)
    (L' : Leaves P i v' e' (Rot k j (fun κ => A (κ - 3)) (fun κ => B (κ - 3))) (v j + v k - z))
    (hv : ∀ m, m ≠ i → v m = v' m ∧ e m = e' m) (hb : ∀ m, m ≠ i → Fresh.Box 10 (v m)) (vjk : v j ≠ v k)
    (zj : v j ≠ z) (zk : v k ≠ z) (hz : z ≠ v j + v k - z) (hn : κ ≠ κ') (B1 : B κ) (B2 : B κ')
    (A1 : A (κ - 3)) (A2 : A (κ' - 3)) : False := by
  have Q : Site i v z (v j + v k - z) := by
    refine ⟨fun m n hm hn h => ?_, hb, fun m hm => ?_, hz⟩
    · rcases three ij ik jk m with rfl | rfl | rfl <;> rcases three ij ik jk n with rfl | rfl | rfl
      all_goals first | rfl | exact absurd rfl hm | exact absurd rfl hn | exact absurd h vjk | exact absurd h.symm vjk
    · rcases three ij ik jk m with rfl | rfl | rfl
      · exact absurd rfl hm
      · exact ⟨zj, fun h => zk (by rw [add_sub_assoc] at h; exact (sub_eq_zero.1 (left_eq_add.1 h)))⟩
      · exact ⟨zk, fun h => zj (by rw [add_comm, add_sub_assoc] at h; exact (sub_eq_zero.1 (left_eq_add.1 h)))⟩
  have LL : ∀ ρ : Fin 3 → ZMod 6, (ρ j = κ - 3 ∨ ρ j = κ' - 3) → (ρ k = κ ∨ ρ k = κ') →
      Left P i v e ρ z ∧ Left P i v e ρ (v j + v k - z) := by
    intro ρ hj hk
    have a1 : A (ρ j) := by rcases hj with h | h <;> rw [h] <;> assumption
    have b1 : B (ρ k) := by rcases hk with h | h <;> rw [h] <;> assumption
    have a2 : A (ρ k - 3) := by rcases hk with h | h <;> rw [h] <;> assumption
    have b2 : B (ρ j - 3) := by rcases hj with h | h <;> rw [h, sub3] <;> assumption
    exact ⟨pinned L (fun _ _ => ⟨rfl, rfl⟩) fun m _ => ⟨by rintro rfl; exact a1, by rintro rfl; exact b1⟩,
      pinned L' hv fun m _ => ⟨by rintro rfl; exact a2, by rintro rfl; exact b2⟩⟩
  -- the lone survivor on `v k` names one of the two holes, in each of the two rotations
  have name : ∀ x, x = κ ∨ x = κ' → (P.out (seesNobody _)).Nonempty ∧ ∀ l ∈ P.out (seesNobody _),
      v k + Fresh.disp x l = z ∨ v k + Fresh.disp x l = v j + v k - z := by
    intro x hx
    let ρ : Fin 3 → ZMod 6 := fun m => if m = j then x - 3 else x
    have e1 : ρ j = x - 3 := ite_eq_left rfl
    have e2 : ρ k = x := ite_eq_right jk.symm
    obtain ⟨h1, h2⟩ := LL ρ (by rw [e1]; exact hx.imp (fun h => by rw [h]) fun h => by rw [h]) (by rw [e2]; exact hx)
    obtain ⟨m, hm, ne, hl⟩ := one_good hP hS h1 h2 (fun _ _ => ⟨rfl, rfl⟩) hb hz.symm (ρ := ρ) fun _ _ => ⟨rfl, rfl⟩
    refine ⟨ne, fun l h => ?_⟩
    have hl := hl l h
    rcases three ij ik jk m with rfl | rfl | rfl
    · exact absurd rfl hm
    · rw [e1, disp_sub] at hl
      rcases hl with h | h
      · right; rw [← h]; abel
      · left; rw [← sub_eq_add_neg, sub_eq_iff_eq_add] at h
        rw [← sub_eq_zero]
        have := sub_eq_zero.2 h
        rw [← neg_eq_zero, ← this]; abel
    · rw [e2] at hl; exact hl
  obtain ⟨⟨l, hl⟩, n1⟩ := name κ (Or.inl rfl)
  have n1 := n1 l hl
  have n2 := (name κ' (Or.inr rfl)).2 l hl
  have nd : Fresh.disp κ l ≠ Fresh.disp κ' l := by
    intro h
    have h0 := disp_ne hn h
    rw [h0, add_zero] at n1
    rcases n1 with h | h
    exacts [(Q.off k ik.symm).1 h, (Q.off k ik.symm).2 h]
  have fin : ∀ x x', (x = κ ∨ x = κ') → (x' = κ ∨ x' = κ') → v k + Fresh.disp x l = z →
      v k + Fresh.disp x' l = v j + v k - z → False := by
    intro x x' hx hx' h1 h2
    let R : Fin 3 → Bool → ZMod 6 := fun m t => if m = j then (if t then x' - 3 else x - 3) else (if t then x else x')
    have r1 : ∀ t, R j t = if t then x' - 3 else x - 3 := fun t => ite_eq_left rfl
    have r2 : ∀ t, R k t = if t then x else x' := fun t => ite_eq_right jk.symm
    refine no_four (R := R) hP hS two Q ij.symm ik.symm jk (fun t => LL _ ?_ ?_) hl fun m hm => ?_
    · rw [r1]; cases t j
      · exact hx.imp (fun h => by simp [h]) fun h => by simp [h]
      · exact hx'.imp (fun h => by simp [h]) fun h => by simp [h]
    · rw [r2]; cases t k
      · exact hx'.imp (fun h => by simp [h]) fun h => by simp [h]
      · exact hx.imp (fun h => by simp [h]) fun h => by simp [h]
    · rcases three ij ik jk m with rfl | rfl | rfl
      · exact absurd rfl hm
      · rw [r1, r1]
        simp only [↓reduceIte, Bool.false_eq_true, disp_sub]
        exact ⟨by rw [eq_sub_of_add_eq' h2]; abel, by rw [eq_sub_of_add_eq' h1]; abel⟩
      · rw [r2, r2]; exact ⟨h1, h2⟩
  rcases n1 with n1 | n1 <;> rcases n2 with n2 | n2
  · exact nd (add_left_cancel (n1.trans n2.symm))
  · exact fin κ κ' (Or.inl rfl) (Or.inr rfl) n1 n2
  · exact fin κ' κ (Or.inr rfl) (Or.inl rfl) n2 n1
  · exact nd (add_left_cancel (n1.trans n2.symm))

theorem in_two (H : First P p i j k a c A B) (h1 : B κ) (h2 : B κ') : First P p i j k a c A (fun x => x = κ ∨ x = κ') := by
  have h : ∀ x, x = κ ∨ x = κ' → B x := by rintro x (rfl | rfl) <;> assumption
  exact ⟨H.geo, H.chain.mono fun _ _ h' => ⟨h'.1, fun hm => h _ (h'.2 hm)⟩, H.rest, fun x hx => H.goes x (h x hx)⟩

/-- Twice a node next to an odd sum: a half-turn about the middle of an edge moves every node. -/
theorem half_moves {u v z : Node} (h : Nb u v) : z ≠ u + v - z := by
  obtain ⟨d, rfl⟩ := h
  intro key
  have e1 := congrArg Prod.fst key
  have e2 := congrArg Prod.snd key
  simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub] at e1 e2
  have odd : ∀ d : ZMod 6, (dirVec d).1 % 2 = 1 ∨ (dirVec d).2 % 2 = 1 := by decide
  rcases odd d with o | o <;> omega

/-- `side_keeps` with two opposed rotations instead of three. -/
theorem side_two (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (hc : c ≠ 0) (ha : a' ≠ a)
    (H : First P p i j k a c A B) (hp2 : ∀ m, Fresh.Box 2 (p m)) (hn : κ ≠ κ') (B1 : B κ) (B2 : B κ')
    (A1 : A (κ - 3)) (A2 : A (κ' - 3)) (μ : ZMod 6) :
    Keeps p j (decision P Fresh.field (F p i j ⟨p k, none⟩ 0 0) i ⟨μ, false⟩).2 := by
  intro z hd
  by_contra hz
  have g := H.geo
  have hp := all_inj g.trip
  have hb : ∀ m, Fresh.Box 6 (half (p i + p k) p j k m) := half_box hp2 ⟨i, k, rfl⟩
  have bk : Fresh.Box 10 (p i + p k - p k) := by rw [add_sub_cancel_right]; exact (g.box i).mono (by norm_num)
  have nz := toward_next hd
  rw [F_i] at nz
  have hf := out_free g nz hz
  have L1 := leaves_side hP hS two hc ha H hd hz
  have e := half_dec (P := P) (a := 0) (c := 0) g hb (S := ⟨p k, none⟩) (hp.ne g.ik.symm) (hp.ne g.jk.symm)
    (fun _ h => nomatch h) ((g.box k).mono (by norm_num)) bk i μ
  rw [Equiv.swap_apply_of_ne_of_ne g.ij g.ik, hd,
    show (halfTurn (p i + p k) j k).sh ⟨p k, none⟩ = ⟨half (p i + p k) p j k j, none⟩ by rw [half_j]; rfl] at e
  have L2 := leaves_side hP hS two hc ha (H.turned hb) (κ := μ + 3) (z := p i + p k - z) (by rw [e]; rfl)
    (by rw [half_k]; exact fun h => hz (sub_right_injective h))
  have vj : Function.update p j (p i) j = p i := Function.update_self ..
  have vk : Function.update p j (p i) k = p k := Function.update_of_ne g.jk.symm ..
  refine mirror_pair (v := Function.update p j (p i)) hP hS two g.ij g.ik g.jk L1 (by rw [vj, vk]; exact L2)
    (fun m hm => ⟨?_, rfl⟩) (fun m hm => ?_) (by rw [vj, vk]; exact hp.ne g.ik) (by rw [vj]; exact hf i)
    (by rw [vk]; exact hf k) ?_ hn B1 B2 A1 A2
  · rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
    · exact absurd rfl hm
    · rw [Function.update_self, Function.update_of_ne g.jk, half_j]; abel
    · rw [Function.update_self, Function.update_of_ne g.jk.symm, half_i g]; abel
  · by_cases h : m = j
    · subst h; rw [Function.update_self]; exact (g.box _).mono (by norm_num)
    · rw [Function.update_of_ne h]; exact (g.box _).mono (by norm_num)
  · rw [vj, vk]
    intro key
    have hw := spot g (b := (9, 9)) (by simp [Fresh.Box]) fun m h => by
      have := g.box m; rw [h] at this; simp [Fresh.Box] at this
    exact no_midpoint (s := p) hp hw.connected g.ij.symm g.jk g.ik hz (sub_eq_iff_eq_add.1 key.symm).symm

/-- **Not two far rotations in which the later push has the colour 0.** -/
theorem zero_once (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (hc : c ≠ 0) (ha : a' ≠ a)
    (H : First P p i j k a c A B) (hp2 : ∀ m, Fresh.Box 2 (p m)) (hn : κ ≠ κ') (B1 : B κ) (B2 : B κ')
    (A1 : A (κ - 3)) (A2 : A (κ' - 3)) (b1 : pushColour P p i j k a' κ = 0) (b2 : pushColour P p i j k a' κ' = 0) :
    False := by
  have g := H.geo
  have hp := all_inj g.trip
  have K := side_two hP hS two hc ha H hp2 hn B1 B2 A1 A2
  obtain ⟨z, hd, hz⟩ := goes_one hP hS two hc ha H K B1 A1 b1
  have H1 := in_two H B1 B2
  have bb : ∀ x, x = κ ∨ x = κ' → pushColour P p i j k a' x = 0 := by rintro x (rfl | rfl) <;> assumption
  unfold leaving at hd
  have nz := toward_next hd
  rw [F_i] at nz
  have hf := out_free g nz hz
  have L1 := leaves_push hP hS two hc ha H1 K (b := 0) bb hd hz
  have hB6 : ∀ m, Fresh.Box 6 (half (p i + p j) p j k m) := half_box hp2 ⟨i, j, rfl⟩
  have H' := H1.turned hB6
  have bk : Fresh.Box 10 (p i + p j - p k) := by
    have := hB6 j; rw [half_j] at this; exact this.mono (by norm_num)
  have D := fun (S : Silbot.Shape) (hS : S.head = p k) (ht : ∀ v, S.tail = some v → Nb S.head v)
      (a c : Fin (P.extra + 1)) (m : Fin 3) (κ : ZMod 6) =>
    half_dec (P := P) (a := a) (c := c) g hB6 (S := S) (by rw [hS]; exact hp.ne g.ik.symm)
      (by rw [hS]; exact hp.ne g.jk.symm) ht (by rw [hS]; exact (g.box k).mono (by norm_num))
      (by rw [hS]; exact bk) m κ
  have es : (halfTurn (p i + p j) j k).sh ⟨p k, none⟩ = ⟨half (p i + p j) p j k j, none⟩ := by rw [half_j]; rfl
  have hb' : ∀ x, (x - 3 = κ ∨ x - 3 = κ') → (decision P Fresh.field (F (half (p i + p j) p j k) i k
      ⟨half (p i + p j) p j k j, none⟩ a' 0) j ⟨x, false⟩).1.getD 0 = 0 := by
    intro x hx
    have e := D ⟨p k, none⟩ rfl (fun _ h => nomatch h) a' 0 k (x - 3)
    rw [Equiv.swap_apply_right, sub_add_cancel, es] at e
    rw [e]; exact bb _ hx
  have K2 : ∀ x : ZMod 6, Keeps (half (p i + p j) p j k) k (decision P Fresh.field (F (half (p i + p j) p j k) i k
      ⟨half (p i + p j) p j k j, none⟩ 0 0) i ⟨x, false⟩).2 := by
    intro x v hv
    have e := D ⟨p k, none⟩ rfl (fun _ h => nomatch h) 0 0 i (x - 3)
    rw [Equiv.swap_apply_of_ne_of_ne g.ij g.ik, sub_add_cancel, es] at e
    rw [e] at hv
    cases hq : (decision P Fresh.field (F p i j ⟨p k, none⟩ 0 0) i ⟨x - 3, false⟩).2 with
    | stay => rw [hq] at hv; exact nomatch hv
    | toward u =>
      rw [hq, K _ u hq] at hv; rw [half_k]; exact (Silbot.Decision.toward.inj hv).symm
  have e := D ⟨p k, some (p j)⟩ rfl (fun v h => by obtain rfl := Option.some.inj h; exact g.kj) a' 0 i 0
  rw [Equiv.swap_apply_of_ne_of_ne g.ij g.ik, hd,
    show (halfTurn (p i + p j) j k).sh ⟨p k, some (p j)⟩ =
      ⟨half (p i + p j) p j k j, some (half (p i + p j) p j k k)⟩ by rw [half_j, half_k]; rfl] at e
  have L2 := leaves_push hP hS two hc ha H' K2 hb' (κ := 0 + 3) (z := p i + p j - z) (by rw [e]; rfl)
    (by rw [half_k]; exact fun h => hz (sub_right_injective h))
  refine mirror_pair (v := shifted p i j k) hP hS two g.ij g.ik g.jk L1 (by rw [shifted_j g, shifted_k]; exact L2)
    (fun m hm => ⟨?_, by simp only [ite_self]⟩) (shifted_box (fun m => (g.box m).mono (by norm_num)) g.ij g.ik g.jk)
    (by rw [shifted_j g, shifted_k]; exact hp.ne g.ij) (by rw [shifted_j g]; exact hf i)
    (by rw [shifted_k]; exact hf j) (by rw [shifted_j g, shifted_k, add_comm]; exact half_moves g.ji)
    hn (Or.inl rfl) (Or.inr rfl) A1 A2
  rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
  · exact absurd rfl hm
  · rw [shifted_j g, shifted_k (p := half (p i + p m) p m k) (i := i) (j := k), half_k]; abel
  · rw [shifted_k, shifted_j H'.geo, half_i g]; abel

/-- The survivors of the straight start, laid on those of a push with colour `c`. -/
theorem straight_here (g : Geo p i j k) (hs : Runs P (-1, 0) (1, 0) Every ![0, c, 0])
    (hx : Goes P (-1, 0) (1, 0) Every ![0, c, 0] 0 x) (x0 : x ≠ (0, 0)) {t e : ZMod 6}
    (ht : p i = p j + dirVec t) (he : x = (-1, 0) + dirVec e) (ρ : Fin 3 → ZMod 6) :
    Left P i (shifted p i j k) (fun m => if m = j then 0 else c) ρ (p j + (dirVec (t + 3) + dirVec (e + t))) := by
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
  refine pinned L2 (fun m hm => ?_) fun _ _ => trivial
  rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
  · exact absurd rfl hm
  · rw [shifted_j g, pj, ite_eq_left rfl]; exact ⟨T1.symm, rfl⟩
  · rw [shifted_k, pk, ite_eq_right g.jk.symm]; exact ⟨T0.symm, rfl⟩

theorem lay_apart : ∀ t d e : ZMod 6, len (dirVec t + dirVec d) = len (dirVec (t + 3) + dirVec (e + t)) →
    dirVec t - (dirVec t + dirVec d) ≠ dirVec t + dirVec d ∧
      dirVec t - (dirVec t + dirVec d) ≠ dirVec (t + 3) + dirVec (e + t) := by decide +kernel

/-- **Not two far rotations in which the later push has the colour `c`.** -/
theorem colour_once (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (hc : c ≠ 0) (ha : a' ≠ a)
    (H : First P p i j k a c A B) (hp2 : ∀ m, Fresh.Box 2 (p m)) (hn : κ ≠ κ') (B1 : B κ) (B2 : B κ')
    (A1 : A (κ - 3)) (A2 : A (κ' - 3)) (hs : Runs P (-1, 0) (1, 0) Every ![0, c, 0])
    (hx : Goes P (-1, 0) (1, 0) Every ![0, c, 0] 0 x) (x0 : x ≠ (0, 0)) (b1 : pushColour P p i j k a' κ = c)
    (b2 : pushColour P p i j k a' κ' = c) : False := by
  have g := H.geo
  have hp := all_inj g.trip
  obtain ⟨e, he⟩ := Enters.next (hist_runs hs) (i := 0) (R := Every) hx
  change x = (-1, 0) + dirVec e at he
  obtain ⟨t, ht⟩ := g.ji
  have K := side_two hP hS two hc ha H hp2 hn B1 B2 A1 A2
  obtain ⟨z, hd, hz⟩ := goes_one hP hS two hc ha H K B1 A1 b1
  unfold leaving at hd
  have nz := toward_next hd
  rw [F_i] at nz
  have hf := out_free g nz hz
  have L1 := leaves_push hP hS two hc ha (in_two H B1 B2) K (b := c) (by rintro x (rfl | rfl) <;> assumption) hd hz
  have L2 := straight_here g hs hx x0 ht he
  obtain ⟨d, hzd⟩ := nz
  change z = p i + dirVec d at hzd
  generalize hy : p j + (dirVec (t + 3) + dirVec (e + t)) = y at L2
  have vj : shifted p i j k j = p i := shifted_j g
  have vk : shifted p i j k k = p j := shifted_k
  have Q : Site i (shifted p i j k) z y := by
    refine ⟨fun m n hm hn h => ?_, shifted_box (fun m => (g.box m).mono (by norm_num)) g.ij g.ik g.jk, fun m hm => ?_, ?_⟩
    · rcases three g.ij g.ik g.jk m with rfl | rfl | rfl <;> rcases three g.ij g.ik g.jk n with rfl | rfl | rfl
      all_goals first
        | rfl | exact absurd rfl hm | exact absurd rfl hn
        | (rw [vj, vk] at h; exact absurd (hp h) g.ij) | (rw [vj, vk] at h; exact absurd (hp h).symm g.ij)
    · rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
      · exact absurd rfl hm
      · rw [vj]; refine ⟨hf i, ?_⟩
        rw [← hy, ht]; intro h
        have h := add_left_cancel h
        clear * - h; revert t e; decide
      · rw [vk]; refine ⟨hf j, ?_⟩
        rw [← hy]; intro h
        have h := left_eq_add.1 h
        rw [he] at x0
        clear * - h x0; revert t e; decide
    · rw [← hy, hzd, ht, add_assoc]; intro h
      have h := add_left_cancel h
      rw [he] at x0
      clear * - h x0; revert t d e; decide
  have LL : ∀ ρ : Fin 3 → ZMod 6, (ρ j = κ - 3 ∨ ρ j = κ' - 3) → (ρ k = κ ∨ ρ k = κ') →
      Left P i (shifted p i j k) (fun m => if m = j then 0 else c) ρ z ∧
        Left P i (shifted p i j k) (fun m => if m = j then 0 else c) ρ y := by
    intro ρ hj hk
    have a1 : A (ρ j) := by rcases hj with h | h <;> rw [h] <;> assumption
    exact ⟨pinned L1 (fun _ _ => ⟨rfl, rfl⟩) fun m _ => ⟨by rintro rfl; exact a1, by rintro rfl; exact hk⟩, L2 ρ⟩
  let ρ : ZMod 6 → ZMod 6 → Fin 3 → ZMod 6 := fun α β m => if m = j then α else β
  have rj : ∀ α β, ρ α β j = α := fun _ _ => ite_eq_left rfl
  have rk : ∀ α β, ρ α β k = β := fun _ _ => ite_eq_right g.jk.symm
  have LR : ∀ α β, (α = κ - 3 ∨ α = κ' - 3) → (β = κ ∨ β = κ') → _ := fun α β hα hβ =>
    LL (ρ α β) (by rw [rj]; exact hα) (by rw [rk]; exact hβ)
  -- in every pair of rotations one of the two survivors, alone, names one of the two holes
  have name : ∀ α β, (α = κ - 3 ∨ α = κ' - 3) → (β = κ ∨ β = κ') → (P.out (seesNobody _)).Nonempty ∧
      ∀ l ∈ P.out (seesNobody _), (p i + Fresh.disp α l = z ∨ p i + Fresh.disp α l = y) ∨
        (p j + Fresh.disp β l = z ∨ p j + Fresh.disp β l = y) := by
    intro α β hα hβ
    obtain ⟨h1, h2⟩ := LR α β hα hβ
    obtain ⟨m, hm, ne, hl⟩ := one_good hP hS h1 h2 (fun _ _ => ⟨rfl, rfl⟩) Q.box Q.two.symm (ρ := ρ α β)
      fun _ _ => ⟨rfl, rfl⟩
    refine ⟨ne, fun l h => ?_⟩
    have hl := hl l h
    rcases three g.ij g.ik g.jk m with rfl | rfl | rfl
    · exact absurd rfl hm
    · rw [rj, vj] at hl; exact Or.inl hl
    · rw [rk, vk] at hl; exact Or.inr hl
  obtain ⟨⟨l, hl⟩, -⟩ := name (κ - 3) κ (Or.inl rfl) (Or.inl rfl)
  have apart : ∀ {v : Node} {α β : ZMod 6}, α ≠ β → v ≠ z → v ≠ y → (v + Fresh.disp α l = z ∨ v + Fresh.disp α l = y) →
      (v + Fresh.disp β l = z ∨ v + Fresh.disp β l = y) → (v + Fresh.disp α l = z ∧ v + Fresh.disp β l = y) ∨
        (v + Fresh.disp β l = z ∧ v + Fresh.disp α l = y) := by
    intro v α β hab hvz hvy h1 h2
    have nd : v + Fresh.disp α l ≠ v + Fresh.disp β l := by
      intro h
      have h0 := disp_ne hab (add_left_cancel h)
      rw [h0, add_zero] at h1
      rcases h1 with h | h; exacts [hvz h, hvy h]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    exacts [absurd (h1.trans h2.symm) nd, Or.inl ⟨h1, h2⟩, Or.inr ⟨h2, h1⟩, absurd (h1.trans h2.symm) nd]
  have hn3 : κ - 3 ≠ κ' - 3 := fun h => hn (sub_left_injective h)
  have qi := Q.off j g.ij.symm
  have qj := Q.off k g.ik.symm
  rw [vj] at qi
  rw [vk] at qj
  -- the rear survivor names one of the two holes in both rotations
  have rear : ∀ β, (β = κ ∨ β = κ') → p j + Fresh.disp β l = z ∨ p j + Fresh.disp β l = y := by
    intro β hβ
    by_contra hno
    have f1 := ((name (κ - 3) β (Or.inl rfl) hβ).2 l hl).resolve_right hno
    have f2 := ((name (κ' - 3) β (Or.inr rfl) hβ).2 l hl).resolve_right hno
    have fin : ∀ α α', (α = κ - 3 ∨ α = κ' - 3) → (α' = κ - 3 ∨ α' = κ' - 3) → p i + Fresh.disp α l = z →
        p i + Fresh.disp α' l = y → False := fun α α' h h' n1 n2 =>
      hidden_start (ρ₁ := ρ α β) (ρ₂ := ρ α' β) hP hS two Q g.ik.symm g.ij.symm g.jk.symm
        (by rintro _ (rfl | rfl); exacts [LR _ _ h hβ, LR _ _ h' hβ]) ((rk _ _).trans (rk _ _).symm) hl
        (by rw [rj, vj]; exact n1) (by rw [rj, vj]; exact n2) (by rw [rk, vk]; exact not_or.1 hno)
    rcases apart hn3 qi.1 qi.2 f1 f2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    exacts [fin _ _ (Or.inl rfl) (Or.inr rfl) h1 h2, fin _ _ (Or.inr rfl) (Or.inl rfl) h1 h2]
  have fin : ∀ β β', (β = κ ∨ β = κ') → (β' = κ ∨ β' = κ') → p j + Fresh.disp β l = z → p j + Fresh.disp β' l = y →
      False := by
    intro β β' h h' n1 n2
    have h3 : β - 3 = κ - 3 ∨ β - 3 = κ' - 3 := h.imp (fun h => by rw [h]) fun h => by rw [h]
    have d1 : Fresh.disp β l = dirVec t + dirVec d := by
      refine add_left_cancel (a := p j) (n1.trans ?_); rw [hzd, ht, add_assoc]
    have d2 : Fresh.disp β' l = dirVec (t + 3) + dirVec (e + t) := add_left_cancel (a := p j) (n2.trans hy.symm)
    obtain ⟨q1, q2⟩ := lay_apart t d e (by rw [← d1, ← d2]; exact disp_len ..)
    refine hidden_start (ρ₁ := ρ (β - 3) β) (ρ₂ := ρ (β - 3) β') hP hS two Q g.ij.symm g.ik.symm g.jk
      (by rintro _ (rfl | rfl); exacts [LR _ _ h3 h, LR _ _ h3 h']) ((rj _ _).trans (rj _ _).symm) hl
      (by rw [rk, vk]; exact n1) (by rw [rk, vk]; exact n2) ?_
    rw [rj, vj, disp_sub, d1, ht, ← hy, hzd, ht, add_assoc, ← sub_eq_add_neg, add_assoc]
    exact ⟨fun h => q1 (add_left_cancel h), fun h => q2 (add_left_cancel h)⟩
  rcases apart hn qj.1 qj.2 (rear _ (Or.inl rfl)) (rear _ (Or.inr rfl)) with ⟨h1, h2⟩ | ⟨h1, h2⟩
  exacts [fin _ _ (Or.inl rfl) (Or.inr rfl) h1 h2, fin _ _ (Or.inr rfl) (Or.inl rfl) h1 h2]

/-- **In two far rotations the later pushes have different colours.** -/
theorem colours_differ (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (hc : c ≠ 0) (ha : a' ≠ a)
    (H : First P p i j k a c A B) (hp2 : ∀ m, Fresh.Box 2 (p m)) (hn : κ ≠ κ') (B1 : B κ) (B2 : B κ')
    (A1 : A (κ - 3)) (A2 : A (κ' - 3)) (hs : Runs P (-1, 0) (1, 0) Every ![0, c, 0])
    (hx : Goes P (-1, 0) (1, 0) Every ![0, c, 0] 0 x) (x0 : x ≠ (0, 0)) :
    pushColour P p i j k a' κ ≠ pushColour P p i j k a' κ' := by
  intro h
  by_cases h0 : pushColour P p i j k a' κ = 0
  · exact zero_once hP hS two hc ha H hp2 hn B1 B2 A1 A2 h0 (h ▸ h0)
  · have h1 := two c 0 _ hc h0
    exact colour_once hP hS two hc ha H hp2 hn B1 B2 A1 A2 hs hx x0 h1 (h ▸ h1)

end Push

/-! ## The third particle after a push -/

section Two
variable {P : Algo} {p : Fin 3 → Node} {R : Fin 3 → ZMod 6 → Prop} {C : Config (P.extra + 1)} {A : ZMod 6 → Prop}
  {i j k : Fin 3} {a c : Fin (P.extra + 1)} {x : Node}

/-- **At most two far rotations.** `C` is the configuration in which `j` is expanded toward `i` (in its rotations
`A`) and `i` changes nothing any more; `k` is the third particle. -/
structure AtMostTwo (P : Algo) (p : Fin 3 → Node) (A : ZMod 6 → Prop) (C : Config (P.extra + 1)) (i j k : Fin 3) :
    Prop where
  /-- In two different far rotations the third particle would push with different colours, after both ends have
  changed theirs. This contains the case of two opposite rotations. -/
  differ : ∀ ρ ρ', ρ ≠ ρ' → (Flies P p C i k ρ ∧ A (ρ - 3)) → (Flies P p C i k ρ' ∧ A (ρ' - 3)) →
    ∀ a', a' ≠ C.colour i → ∀ b, ¬ (Next P (twice C i k a') k (p j) b ρ ∧ Next P (twice C i k a') k (p j) b ρ')
  /-- So there are at most two. -/
  few : ∀ s : Finset (ZMod 6), (∀ ρ ∈ s, Flies P p C i k ρ ∧ A (ρ - 3)) → s.card ≤ 2

/-- **`AtMostTwo` holds after every push** that the pushed end answers with a change of colour at most: any start,
any history `Chain`, either end. -/
theorem third_two (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (h : Chain P p R C) (g : Geo p i j k) (hp2 : ∀ m, Fresh.Box 2 (p m)) (sj : C.shape j = ⟨p j, some (p i)⟩)
    (si : (C.shape i).tail = none) (sk : (C.shape k).tail = none)
    (Ri : ∀ ρ, R i ρ) (Rk : ∀ ρ, R k ρ) (hA : ∀ ρ, A ρ → R j ρ) (cj : C.colour j = 0)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (hc : c ≠ 0) (ck : C.colour k = c)
    (hi : ∀ κ, mvS C i (decision P Fresh.field C i ⟨κ, false⟩).2 = C.shape i ∧
      (decision P Fresh.field C i ⟨κ, false⟩).1.getD (C.colour i) = a)
    (hs : Runs P (-1, 0) (1, 0) Every ![0, c, 0])
    (hx : Goes P (-1, 0) (1, 0) Every ![0, c, 0] 0 x) (x0 : x ≠ (0, 0)) :
    AtMostTwo P p A (recoloured C i a) i j k := by
  have ea : (recoloured C i a).colour i = a := Function.update_self (β := fun _ => Fin (P.extra + 1)) ..
  have col : ∀ (s : Finset (ZMod 6)), (∀ ρ ∈ s, Flies P p (recoloured C i a) i k ρ ∧ A (ρ - 3)) → ∀ a', a' ≠ a →
      ∀ κ ∈ s, ∀ κ' ∈ s, κ ≠ κ' → pushColour P p i j k a' κ ≠ pushColour P p i j k a' κ' :=
    fun s hf a' ha κ h1 κ' h2 hn =>
      colours_differ hP hS two hc ha (flies_first h g sj si sk Ri Rk hA cj ck hi hf) hp2 hn h1 h2 (hf κ h1).2
        (hf κ' h2).2 hs hx x0
  refine ⟨fun ρ ρ' hn f1 f2 a' ha b ⟨n1, n2⟩ => ?_, fun s hf => ?_⟩
  · rw [ea] at ha
    have hf : ∀ x ∈ ({ρ, ρ'} : Finset (ZMod 6)), Flies P p (recoloured C i a) i k x ∧ A (x - 3) := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact f1
      · rw [Finset.mem_singleton.1 hx]; exact f2
    have H1 : Chain P p R (recoloured C i a) := by
      have := h.act (m := i) (S := C.shape i) (c := a) si (h.inv i).2 fun ρ _ => hi ρ
      rw [Function.update_eq_self] at this
      exact this
    have e := as_F H1 g sj si sk ((Function.update_of_ne (β := fun _ => Fin (P.extra + 1)) g.ij.symm ..).trans cj)
    have cl : ∀ ρ, Next P (twice (recoloured C i a) i k a') k (p j) b ρ → pushColour P p i j k a' ρ = b := by
      intro ρ hn
      have := hn.2
      rw [e, twice_F g, G_k g] at this
      exact this
    exact col _ hf a' ha ρ (by simp) ρ' (by simp) hn ((cl ρ n1).trans (cl ρ' n2).symm)
  · by_contra h3
    obtain ⟨a', ha⟩ : ∃ a', a' ≠ a := by
      by_cases h : a = 0
      · exact ⟨c, by rw [h]; exact hc⟩
      · exact ⟨0, Ne.symm h⟩
    obtain ⟨κ, h1, κ', h2, κ'', h4, n1, n2, n3⟩ := Finset.two_lt_card.1 (by omega : 2 < s.card)
    have q := col s hf a' ha
    exact q κ h1 κ'' h4 n2 (two _ _ _ (q κ'' h4 κ' h2 n3.symm) (q κ h1 κ' h2 n1))

/-- **If the middle pushes in every rotation**, then in four of the six rotations at least the third particle does
not go far away at once. -/
theorem AtMostTwo.near (T : AtMostTwo P p (fun _ => True) C i j k) : ∃ s : Finset (ZMod 6),
    4 ≤ s.card ∧ ∀ ρ ∈ s, ¬ Flies P p C i k ρ := by
  classical
  have hc := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ZMod 6))) (Flies P p C i k)
  have h6 : (Finset.univ : Finset (ZMod 6)).card = 6 := rfl
  refine ⟨Finset.univ.filter fun ρ => ¬ Flies P p C i k ρ, ?_, fun ρ h => (Finset.mem_filter.1 h).2⟩
  have := T.few (Finset.univ.filter (Flies P p C i k)) fun ρ h => ⟨(Finset.mem_filter.1 h).2, trivial⟩
  omega

end Two

end TwoColourFarOpposite

section Results
open TwoColourMarkedPush TwoColourBothMarked TwoColourBentOpen TwoColourSearching TwoColourSecondOpen
open TwoColourTwoPushes TwoColourThirdActs TwoColourThirdMoves TwoColourThirdEnters TwoColourThirdNear
open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourOpens TwoColourFixedTarget
open TwoColourThirdLong TwoColourFarOpposite
variable (P : Algo) (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
  {c : Fin (P.extra + 1)} {x r : Node} {f : ZMod 6}

include hP hS

/-- **Item (2), the end on `r` is the third particle: at most two far rotations**, for every `r`, every `x` and both
colours `a`. The hypotheses of `twoColourThirdLong_origin`. -/
theorem twoColourFarOpposite_origin (h2 : P.colours = 2) (h3 : Marks P (-1, 0) (1, 0) c) (hc : c ≠ 0)
    (hx : (decision P Fresh.field (team P (-1, 0) (1, 0) c) 0 ⟨f, false⟩).2 = .toward x) (h0 : x ≠ (0, 0))
    (hr : Far r) (hm : Marks P r (1, 0) c)
    (hm2 : ∀ ρ : ZMod 6, decision P Fresh.field (team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay))
    {A : ZMod 6 → Prop} (hA : ∀ ρ, A ρ → Pushes P r ![c, c, 0] 2 1 0 ρ) {a : Fin (P.extra + 1)}
    (hi : ∀ ρ, mvS (shoved P r ![c, c, 0] 2 1 0) 1
        (decision P Fresh.field (shoved P r ![c, c, 0] 2 1 0) 1 ⟨ρ, false⟩).2 =
          (shoved P r ![c, c, 0] 2 1 0).shape 1 ∧
      (decision P Fresh.field (shoved P r ![c, c, 0] 2 1 0) 1 ⟨ρ, false⟩).1.getD
        ((shoved P r ![c, c, 0] 2 1 0).colour 1) = a) :
    AtMostTwo P (trio r (1, 0)) A (recoloured (shoved P r ![c, c, 0] 2 1 0) 1 a) 1 2 0 :=
  third_two hP hS (Chain.hist (hist_shoved (runs_both hm hm2) (i := 1) (j := 2) (by decide)
      (show Nb (1, 0) (0, 0) by decide) hA))
    ⟨far_trip hr, fun m => (far_box hr m).mono (by norm_num), by decide, by decide, by decide,
      show Nb (1, 0) (0, 0) by decide, (far_nb hr).symm, by
        change ¬ Nb (0, 0) r; rcases hr with rfl | rfl | rfl <;> decide⟩
    (far_box hr) rfl rfl rfl (but_ne (by decide)) (but_ne (by decide)) (fun _ hρ _ => hρ) rfl (other h2) hc rfl hi
    (runs_one Every h3) ⟨f, trivial, hx⟩ h0

/-- **Item (2), the end on the origin is the third particle.** The same with the two ends exchanged. -/
theorem twoColourFarOpposite_far (h2 : P.colours = 2) (h3 : Marks P (-1, 0) (1, 0) c) (hc : c ≠ 0)
    (hx : (decision P Fresh.field (team P (-1, 0) (1, 0) c) 0 ⟨f, false⟩).2 = .toward x) (h0 : x ≠ (0, 0))
    (hr : Far r) (hm : Marks P r (1, 0) c)
    (hm2 : ∀ ρ : ZMod 6, decision P Fresh.field (team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay))
    {A : ZMod 6 → Prop} (hA : ∀ ρ, A ρ → Pushes P r ![c, c, 0] 2 0 0 ρ) {a : Fin (P.extra + 1)}
    (hi : ∀ ρ, mvS (shoved P r ![c, c, 0] 2 0 0) 0
        (decision P Fresh.field (shoved P r ![c, c, 0] 2 0 0) 0 ⟨ρ, false⟩).2 =
          (shoved P r ![c, c, 0] 2 0 0).shape 0 ∧
      (decision P Fresh.field (shoved P r ![c, c, 0] 2 0 0) 0 ⟨ρ, false⟩).1.getD
        ((shoved P r ![c, c, 0] 2 0 0).colour 0) = a) :
    AtMostTwo P (trio r (1, 0)) A (recoloured (shoved P r ![c, c, 0] 2 0 0) 0 a) 0 2 1 :=
  third_two hP hS (Chain.hist (hist_shoved (runs_both hm hm2) (i := 0) (j := 2) (by decide) (far_nb hr) hA))
    ⟨far_trip hr, fun m => (far_box hr m).mono (by norm_num), by decide, by decide, by decide, far_nb hr,
      show Nb (0, 0) (1, 0) by decide, by
        change ¬ Nb r (0, 0); rcases hr with rfl | rfl | rfl <;> decide⟩
    (far_box hr) rfl rfl rfl (but_ne (by decide)) (but_ne (by decide)) (fun _ hρ _ => hρ) rfl (other h2) hc rfl hi
    (runs_one Every h3) ⟨f, trivial, hx⟩ h0

omit hP hS in
/-- **Item (1) on the straight row `r = (2,0)`: no two opposite rotations are opposed**, for either pushed end `i`.
Here `ρ` is a rotation of the third particle and the middle, in `ρ - 3`, pushes `i`. This is `straight_push`; nothing
is assumed of the third particle, and no solving. -/
theorem twoColourFarOpposite_straight {i : Fin 3} (hi : i = 0 ∨ i = 1) {ρ : ZMod 6}
    (h : Pushes P (2, 0) ![c, c, 0] 2 i 0 (ρ - 3)) : ¬ Pushes P (2, 0) ![c, c, 0] 2 i 0 (ρ + 3 - 3) := by
  rw [show ρ + 3 - 3 = ρ - 3 + 3 by ring]
  exact straight_push hi h

end Results

end MobilityMatters.Survey.BlackHoleSearchAmoebots

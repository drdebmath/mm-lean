module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourFarMixed

@[expose] public section

/-!
# Two-colour stayers and the exact goal: the one far rotation that is left

Hub task #7504 (continues #7498, #7490 and #7486). Model: `ParticleModel.lean`, unchanged, with its declared
restrictions (three particles, no Δ start, "exact" means that every survivor names the black hole), rotations fixed
for the run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1, Theorem 4 (p. 6); non-atomic asynchronous scheduler,
and the rule that an expanded particle contracts into its target as soon as that is free: pp. 3-4 (PDF pages).
*`P` solves* means: `P` solves the exact goal on every admitted world. The start is `r, (0,0), (1,0)` with `Far r`:
particle 0 (the end on `r`), particle 1 (the end on the origin), the middle particle 2 on `(1,0)`.

Names of hypotheses (as in `TwoColourFarMixed.lean`). `hP`: `OneSearches P`. `h2`: two colours. `h3`, `hx`, `h0`: the
straight start `(-1,0), (0,0), (1,0)` is opened by the middle with colour `c`, and the end on `(-1,0)` enters the free
node `x ≠ (0,0)` in rotation `f`. `hc`: `c ≠ 0`. `hr`: `Far r`. `hm`, `hm2`: the end on the origin, then the end on
`r`, takes `c`, in every rotation. `hA`: in the rotations `A` the middle pushes an end and keeps colour 0. `hi`: in
every rotation that pushed end does not move and then has the colour `a`. The third particle is the other end. *Far
rotation* `κ`: `κ - 3` is in `A`, and the third particle enters at once a free node more than two hops from the pushed
end. *The later push*: the third particle, back on its node with colour 0, pushes the middle, after the pushed end has
changed its colour to `a'`.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY |
| Theorem 4 for stayers | `twoColourExact_left_stay` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| row `obligation_lb_DiLuna2026Proximity_exact_1` | - | NOT PROVED here: it needs `thm4` |
| the last far rotation, the end on `r` is the third particle: the later push has the colour `c`; the pushed end then enters one node `z`, the same in every rotation in which it enters a node other than that of the middle; one of the two survivors, the same for every output, alone names `z` (that it never moves is used in the proof and is not part of `Last`) | `twoColourFarLast_origin` (`TwoColourFarLast.Last`) | PROVED (CONDITIONAL: `P` solves; `hP`; `h2`; `h3`, `hx`, `h0`, `hc`; `hr`; `hm`, `hm2`; `hA`; `hi`) |
| the same, the end on the origin is the third particle | `twoColourFarLast_far` | PROVED (CONDITIONAL: as before) |
| the same for any start and history, either end | `TwoColourFarLast.last_far`, `last_push` | PROVED (CONDITIONAL: `P` solves; `hP`; two colours; `Chain`, `Geo`, the nodes in `Box 2`; the shapes and colours of the push; `hi`; all rotations of the ends; the first steps of the straight start) |
| not in the source: two opposite survivors that belong to two holes have different colours whenever both are contracted, so a turn in place changes nothing | `TwoColourFarLast.colours_apart`, `fixed` | PROVED (CONDITIONAL: `P` solves; `hP`; `fixed`: two colours; both holes belong to the survivors, `Site`, `Left`; reached off the holes, `Track`) |
| not in the source: then one survivor goes at its first turn, and the other one, alone, names the hole that is not shared by all rotations | `TwoColourFarLast.one_goes`, `silent_names` | PROVED (CONDITIONAL: as before; `silent_names`: the hole `y` belongs to them in all rotations, `z` in this one; `hd`: `s` goes at its first turn; `bq`, `nb`: `Fresh.Box 6 (u q)` and `Fresh.Box 2 (u s - u q)`) |
| item (1): no far rotation with later push colour `c` | - | NOT PROVED. Near the start it cannot be proved: a rule passes, see below |
| item (2): the end on `r` enters `g x` after two pushes with the colours 0 and `c` | - | NOT PROVED (not attempted) |
| item (3): no far rotation at all | - | NOT PROVED |

**No survey row is proved here, no far rotation is excluded here, and Theorem 4 is not refuted here.** If no rule
solves every admitted world, the theorems are vacuous; their content is that the rules outside their conclusions fail.

## The argument

1. *No signals (`colours_apart`, `fixed`).* The survivors of the later push, `j` with colour 0 and `k` with colour `c`,
   have opposite rotations and belong to two holes, `z` and the hole `y` of the straight start. If one of them only
   recolours, both have the same colour, since there are two colours, and `equal_opposite` (#7498) applies. So as long
   as nobody has entered `z` or `y`, nobody recolours in place.
2. *One goes, the other one waits (`one_goes`, `silent_names`).* Somebody has to move, say `s`. The other one, `q`,
   never changes. So the way of `s` does not depend on the rotation of `q`. If it led to `y` first, `q` would name `y`
   from its node in every rotation, since `y` belongs to them in all rotations. So it leads to `z`, and `q` names `z`.
3. *One node (`last_push`).* Who goes first does not depend on the pushed end, and a lone particle names one node. So
   `z` is the same for all rotations of the pushed end.

## Search: a rule passes near the start, also under non-atomic schedules

Programs in `ownscratch/lane5/7504/`, about 26 CPU-minutes in all; nothing in the proofs rests on them. In all of them
looking and moving are separate events and every order is allowed. A run fails if all die, if both survivors move, if
it changes for ever, or if it comes to rest and a survivor does not name the hole.
* `pair.cpp` (`pr2.cpp` of #7498 with non-atomic schedules): the two survivors alone, the straight start in all 36
  pairs of rotations. The rule for `x = (-2,0)` still exists. Over all five `x`, the push target and the four possible
  names, a rule passes in 15 of 96 cases; in all of them the third particle alone names `z`. The other 81 reach a limit
  of 12 s, which decides nothing.
* `full.cpp`: the start `r, (0,0), (1,0)` with the history of this file, `κ = 3`, middle in the rotation 0, pushed end
  in 0 and 3, the hole on each of the 10 nodes next to the start, and the 36 pairs of rotations of the two survivors
  of the straight start. The search was told to look for a row that goes straight on. **A rule passes** for
  `r = (2,-1)`, `a = 0`, pushed end on the origin, each of the five `x`; for `r = (2,-1)`, `a = 1`, `x = (-2,0)`; and
  for `r = (1,1)`, `a = 0`, `x = (-2,0)`, either end pushed. Limit of 9 s: `r = (2,-1)`, `a = 0`, end on `r` pushed.
  Limit of 14 s: the first case with all six rotations of the pushed end and holes up to two hops away.
* `check.py`, an independent program, replays five of these tables (one for each of these cases, except `x = (-2,0)`,
  `(-2,1)`, `(-1,-1)` with `r = (2,-1)`, `a = 0`) and finds no failure.

**What this does not show.** The runs are followed up to six hops from the origin. For 9 of the 10 holes (8 for
`a = 1`) some run leaves this window, because the row goes straight on; what happens there and at the boundary was not
tried. Other rotations of the middle and of the third particle, and the straight start before its first death, were
not tried either. So the table is no solver. It shows that no contradiction can come from these worlds inside the
window, whatever the schedule; an exclusion needs other rotations of these two, longer runs or the boundary.

The table for `r = (1,1)`, `x = (-2,0)`, `a = 0`, end on the origin pushed. `(1,0):0>3` is a particle at that place, in
the labels of the one who looks, with colour 0 and expanded in direction 3; `>?`: its target is out of range; `own>3`:
the particle itself is expanded in direction 3. In all other views it stays and keeps its colour.

* colour 1, stay: (-1,0):0 (1,0):0; (-1,1):0 (1,-1):0; (0,-1):0 (0,1):0; (1,0):0 (1,1):0; (1,-1):0 (2,-1):0;
  (0,-1):0 (1,-2):0; (-1,-1):0 (-1,0):0; (-2,1):0 (-1,1):0; (-1,2):0 (0,1):0; (-1,-1):1 (0,-1):0;
  (-2,1):1 (-1,0):0; (-1,1):0 (-1,2):1; (0,1):0 (1,1):1; (1,0):0 (2,-1):1; (1,-2):1 (1,-1):0; (2,0):0>3;
  (-2,0):0>0; (1,0):0>3 (1,1):0; (1,0):0>3; (-1,-1):0 (-1,0):0>0; (-1,0):0>0; (1,0):0>3 (1,1):0>?;
  (-1,-1):0>? (-1,0):0>0.
* go 3: (-1,0):1 (0,1):1; (0,1):0>0 (1,1):0; (1,0):0>3 (1,1):1>4; (-1,0):1 (1,0):1; (1,0):0>3 (2,0):1>3;
  (-1,0):0 (1,0):1>3; (-1,0):1 (1,0):1>3.
* colour 0, stay: (1,0):0>3 (1,1):1; (-1,-1):1 (-1,0):0>0; (0,-1):1.
* colour 1, go 1: (0,1):0>0 (1,1):1.
* go 0: (1,0):0>0 (2,0):1; (-1,-1):1>1 (-1,0):0>0; (-2,0):1>0 (-1,0):0>0; (1,0):0 (2,0):0.
* colour 0, go 0: (1,1):0>?.
* colour 0, go 3: (1,0):1.

What it names, as a displacement in its own labels, where a run comes to rest:

* (2,1): (1,0):0>3.
* (-2,-1): (-1,0):0>0.
* (2,0): nobody; (-1,0):0; (-2,0):0.
* (2,-2): (-1,1):0; (-2,2):0.
* (0,-2): (0,1):0; (0,2):0.
* (-2,0): (1,0):0; (2,0):0.
* (-2,2): (1,-1):0; (2,-2):0.
* (0,2): (0,-1):0; (0,-2):0.
* (3,-3): (1,-1):1.
* (0,-3): (0,-1):1.
* (-3,0): (-1,0):1.
* (-3,3): (-1,1):1.
* (0,3): (0,1):1.
* (4,0): (2,0):1.
* (1,1): (-1,0):1 own>3.

Import closure: 65 files (budget 78), by `scripts/check_closure.py`.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace TwoColourFarLast

open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourOpens TwoColourSearching
open TwoColourFixedTarget TwoColourBentOpen TwoColourSecondOpen TwoColourBothMarked TwoColourMarkedPush
open TwoColourTwoPushes TwoColourThirdActs TwoColourThirdMoves TwoColourThirdEnters TwoColourThirdNear
open TwoColourThirdLong TwoColourFarOpposite TwoColourFarMixed

/-! ## Two opposite survivors cannot signal -/

section Silent
variable {P : Algo} {ρ : Fin 3 → ZMod 6} {i s q : Fin 3} {u v : Fin 3 → Node} {y y' b z : Node}
  {a : Fin 3 → Fin (P.extra + 1)} {M : Config (P.extra + 1) → Prop} {X D : Config (P.extra + 1)}

theorem inN2_back {u x : Node} (h : InN2 u x) : InN2 x u := by
  obtain ⟨h0, d, h | ⟨e, h⟩⟩ := h
  · exact ⟨h0.symm, d + 3, Or.inl (by rw [h, dirVec_add_three]; abel)⟩
  · exact ⟨h0.symm, e + 3, Or.inr ⟨d + 3, by rw [h, dirVec_add_three, dirVec_add_three]; abel⟩⟩

theorem pace_colour_other {m n : Fin 3} (h : n ≠ m) : (pace P ρ D m).colour n = D.colour n := by
  unfold pace; split_ifs
  · exact Function.update_of_ne (β := fun _ => Fin (P.extra + 1)) h _ _
  · rfl

theorem opp {α β : ZMod 6} (h : β = α + 3) : α = β + 3 := by subst h; revert α; decide

/-- A configuration on the way, both survivors contracted, is itself a pair of survivors of the same hole. -/
theorem track_left (Q : Site i u y y') (hb : b = y ∨ b = y') (h : Left P i u a ρ b)
    (T : Track P ρ i u a y y' M X) (hX : ∀ m, m ≠ i → X.shape m = ⟨v m, none⟩) :
    Left P i v X.colour ρ b ∧ Sound X := by
  obtain ⟨w, o, C, S⟩ := h.start Q.apart
  obtain ⟨f, n, e, h2, -⟩ := T
  have S' := S.run f n fun r hr m hm => (h2 r hr).at hb hm
  rw [e] at S'
  refine ⟨fun ρ' h' => ?_, S'.sound⟩
  refine ⟨w, o, ⟨ser P w o C f n, fun _ => none⟩, S'.area, S'.hole, S'.adm, S'.chir,
    fun m hm => by rw [S'.rot m hm, h' m hm], S'.reached, (S'.alive i).trans S'.dead,
    fun m hm => ⟨(S'.alive m).trans (S'.live m hm), (S'.shape hm).trans (hX m hm), S'.colour hm⟩, fun _ => rfl⟩

theorem track_sound (Q : Site i u y y') (h : Left P i u a ρ y) (T : Track P ρ i u a y y' M X) : Sound X := by
  obtain ⟨w, o, C, S⟩ := h.start Q.apart
  obtain ⟨f, n, rfl, h2, -⟩ := T
  exact (S.run f n fun r hr m hm => (h2 r hr).at (Or.inl rfl) hm).sound

/-- **As long as both holes are possible, opposite contracted survivors have different colours.** Otherwise
`equal_opposite` applies. -/
theorem colours_apart (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w) (Q : Site i u y y')
    (hs : s ≠ i) (hq : q ≠ i) (sq : s ≠ q) (hρ : ρ q = ρ s + 3) (h : Left P i u a ρ y) (h' : Left P i u a ρ y')
    (T : Track P ρ i u a y y' M X) (hX : ∀ m, m ≠ i → X.shape m = ⟨v m, none⟩)
    (hb : ∀ m, m ≠ i → Fresh.Box 10 (v m)) : X.colour s ≠ X.colour q := by
  intro e
  obtain ⟨L, snd⟩ := track_left Q (Or.inl rfl) h T hX
  have L' := (track_left Q (Or.inr rfl) h' T hX).1
  have al : ∀ m, m ≠ i → X.alive m = true := fun m hm => by rw [T.alive]; simp [hm]
  have off := T.off
  have Q' : Site i v y y' := ⟨fun m n hm hn e => snd.apart m n (al m hm) (al n hn) (by rw [hX m hm, hX n hn]; exact e),
    hb, fun m hm => by have := off m hm; rwa [hX m hm] at this, Q.two⟩
  exact equal_opposite hP hS Q' hs.symm hq.symm sq e hρ L L'

/-- **With two colours a turn in place changes nothing**, as long as both holes are possible. -/
theorem fixed (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (Q : Site i u y y')
    (hs : s ≠ i) (hq : q ≠ i) (sq : s ≠ q) (hρ : ρ q = ρ s + 3) (h : Left P i u a ρ y) (h' : Left P i u a ρ y')
    (T : Track P ρ i u a y y' M X) (hX : ∀ m, m ≠ i → X.shape m = ⟨v m, none⟩)
    (hb : ∀ m, m ≠ i → Fresh.Box 10 (v m)) (keep : (pace P ρ X q).shape q = ⟨v q, none⟩) : pace P ρ X q = X := by
  have al : X.alive q = true := by rw [T.alive]; simp [hq]
  have sh : ∀ m, m ≠ i → (pace P ρ X q).shape m = ⟨v m, none⟩ := fun m hm => by
    by_cases h : m = q
    · subst h; exact keep
    · rw [pace_other h]; exact hX m hm
  have T2 := T.push (m := q) (M' := M) (fun m hm => by
    have := T.off m hm; rw [hX m hm] at this; rw [sh m hm]; exact this) (Or.inl fun _ h => h)
  have h1 := colours_apart hP hS Q hs hq sq hρ h h' T hX hb
  have h2 := colours_apart hP hS Q hs hq sq hρ h h' T2 sh hb
  rw [pace_colour_other sq] at h2
  have e := two _ _ _ h1.symm h2.symm
  rw [pace_colour al] at e
  rw [pace_still al (keep.trans (hX q hq).symm), e, Function.update_eq_self]

/-- **One of the two survivors goes at its first turn.** -/
theorem one_goes (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (Q : Site i u y y')
    (hs : s ≠ i) (hq : q ≠ i) (sq : s ≠ q) (hρ : ρ q = ρ s + 3) (h : Left P i u a ρ y) (h' : Left P i u a ρ y') :
    (pace P ρ (base u a i) s).shape s ≠ ⟨u s, none⟩ ∨ (pace P ρ (base u a i) q).shape q ≠ ⟨u q, none⟩ := by
  by_contra hcon
  push Not at hcon
  have T := base_track (P := P) (a := a) Q ρ
  have e1 := fixed hP hS two Q hq hs sq.symm (opp hρ) h h' T (v := u) (fun _ _ => rfl) Q.box hcon.1
  have e2 := fixed hP hS two Q hs hq sq hρ h h' T (v := u) (fun _ _ => rfl) Q.box hcon.2
  refine endless hS Q h h' T (K := fun D => D = base u a i) rfl fun D hD => ?_
  subst hD
  obtain ⟨l1, l2, l3⟩ := lap sq hs hq e1 e2 (pace_dead (by simp [base])) T.off T.off T.off
  exact ⟨_, 3, l1, l2, l3⟩

/-- **The survivor that waits names the first hole.** Two survivors in opposite rotations, with two different colours,
belong to the holes `z` and `y`; and `y` is a hole of theirs whatever their rotations are. If `s` goes at its first
turn, then the other one, `q`, alone, names `z` from its node. -/
theorem silent_names (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (Q : Site i u z y)
    (hs : s ≠ i) (hq : q ≠ i) (sq : s ≠ q) (hρ : ρ q = ρ s + 3) (bq : Fresh.Box 6 (u q))
    (nb : Fresh.Box 2 (u s - u q)) (Lz : Left P i u a ρ z) (Ly : ∀ ρ', Left P i u a ρ' y)
    (hd : (pace P ρ (base u a i) s).shape s ≠ ⟨u s, none⟩) :
    (P.out (seesNobody _)).Nonempty ∧ ∀ l ∈ P.out (seesNobody _), u q + Fresh.disp (ρ q) l = z := by
  let J : ℕ → Config (P.extra + 1) := fun n => (fun D => pace P ρ D s)^[n] (base u a i)
  have J0 : J 0 = base u a i := rfl
  have Js : ∀ n, J (n + 1) = pace P ρ (J n) s := fun n => Function.iterate_succ_apply' _ n _
  have Jq : ∀ n, (J n).shape q = ⟨u q, none⟩ := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Js, pace_other sq.symm]; exact ih
  have Ja : ∀ n m, (J n).alive m = decide (m ≠ i) := fun n m => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Js, pace_alive]; exact ih
  have Jal : ∀ n m, m ≠ i → (J n).alive m = true := fun n m hm => by rw [Ja]; simp [hm]
  by_cases H : ∀ n, Off i z y (J n)
  · exfalso
    let Mv : Config (P.extra + 1) → Prop := fun D => D.shape s ≠ ⟨u s, none⟩
    have T1 : ∀ n, Track P ρ i u a z y Mv (J (n + 1)) := fun n => by
      induction n with
      | zero =>
        rw [Js]
        exact (base_track (P := P) (a := a) Q ρ).push (by have := H 1; rwa [Js] at this) (Or.inr hd)
      | succ n ih => rw [Js]; exact ih.push (by have := H (n + 2); rwa [Js] at this) (Or.inl fun _ h => h)
    have keepq : ∀ {D}, Track P ρ i u a z y Mv D → (pace P ρ D q).shape q = ⟨u q, none⟩ := fun T =>
      moved_const hP Q Lz T hs hq sq
    -- who goes on sees the other one
    have sees : ∀ n x v, (J n).shape s = ⟨x, none⟩ → Fresh.Box 3 (x - u q) →
        (decision P Fresh.field (J n) s ⟨ρ s, false⟩).2 = .toward v → Fresh.Box 2 (x - u q) := by
      intro n x v hx bx hv
      cases n with
      | zero =>
        have : u s = x := congrArg (fun S : Silbot.Shape => S.head) hx
        rw [← this]; exact nb
      | succ n =>
        by_contra hb
        have far : ¬ InN2 (u q) x := fun h => hb (inN2_box h)
        have cx : Clear Fresh.field x := box_clear (n := 9) (by
          simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub] at bx bq ⊢; omega) (by norm_num)
        have cq : Clear Fresh.field (u q) := box_clear bq (by norm_num)
        have only : ∀ {A B : Fin 3}, (A = s ∧ B = q) ∨ (A = q ∧ B = s) → ∀ m, (J (n + 1)).alive m = true → m ≠ A →
            m = B := by
          intro A B hAB m hm hA
          have hmi : m ≠ i := by rintro rfl; rw [Ja] at hm; simp at hm
          rcases hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases three sq hs hq m with rfl | rfl | rfl
          all_goals first | rfl | exact absurd rfl hA | exact absurd rfl hmi
        have l1 : look Fresh.field (J (n + 1)) s ⟨ρ s, false⟩ = seesNobody _ := look_unseen (fun m hm hms => by
          obtain rfl := only (Or.inl ⟨rfl, rfl⟩) m hm hms
          rw [hx, Jq]; exact fun h => far (inN2_back h)) (by rw [hx]) (by rw [hx]; exact cx) _
        have l2 : look Fresh.field (J (n + 1)) q ⟨ρ q, false⟩ = seesNobody _ := look_unseen (fun m hm hms => by
          obtain rfl := only (Or.inr ⟨rfl, rfl⟩) m hm hms
          rw [hx, Jq]; exact far) (by rw [Jq]) (by rw [Jq]; exact cq) _
        unfold decision at hv
        rw [ite_eq_left (by rw [hx]), l1] at hv
        have kq := keepq (T1 n)
        rw [pace_shape (Jal _ q hq)] at kq
        unfold decision at kq
        rw [ite_eq_left (by rw [Jq]), l2] at kq
        cases hr : (P.rule (seesNobody _)).2 with
        | stay => rw [hr] at hv; exact nomatch hv
        | expand d =>
          rw [hr, Jq] at kq
          simp only [resolve, cq.one, ↓reduceIte] at kq
          have nu : ¬ Used (J (n + 1)) (u q) (u q + dirVec ((⟨ρ q, false⟩ : LocalOrientation).toGlobal d)) := by
            rintro ⟨m, hm, he⟩
            have ht : ((J (n + 1)).shape m).tail = none := by
              by_cases hmq : m = q
              · subst hmq; rw [Jq]
              · obtain rfl := only (Or.inr ⟨rfl, rfl⟩) m hm hmq; rw [hx]
            rw [ht] at he
            rcases he with he | he <;> exact nomatch he.2
          unfold mvS at kq
          rw [Jq] at kq
          simp only [nu, not_false_eq_true, and_true] at kq
          rw [ite_eq_left ⟨_, rfl⟩] at kq
          exact absurd (congrArg (fun S : Silbot.Shape => S.tail) kq) (by simp)
    have inv : ∀ n, Fresh.Box 3 (((J n).shape s).head - u q) ∧
        ∀ v, ((J n).shape s).tail = some v → Fresh.Box 3 (v - u q) := by
      intro n
      induction n with
      | zero => exact ⟨nb.mono (by norm_num), fun v h => nomatch h⟩
      | succ n ih =>
        obtain ⟨b1, b2⟩ := ih
        have se := sees n
        rw [Js, pace_shape (Jal n s hs)]
        generalize decision P Fresh.field (J n) s ⟨ρ s, false⟩ = dc at se
        obtain ⟨x, t, hS'⟩ : ∃ x t, (J n).shape s = ⟨x, t⟩ := ⟨_, _, rfl⟩
        rw [hS'] at b1 b2
        unfold mvS
        rw [hS']
        cases t with
        | some w =>
          simp only
          split_ifs
          · exact ⟨b1, b2⟩
          · exact ⟨b2 w rfl, fun v h => nomatch h⟩
        | none =>
          cases hdc : dc.2 with
          | stay => exact ⟨b1, fun v h => nomatch h⟩
          | toward w =>
            simp only
            split_ifs with hw
            · refine ⟨b1, fun v h => ?_⟩
              obtain rfl := Option.some.inj h
              obtain ⟨⟨d, hd⟩, -⟩ := hw
              have := (se x w hS' b1 hdc).add d
              rw [hd]
              change Fresh.Box 3 (x + dirVec d - u q)
              rw [add_sub_right_comm]; exact this
            · exact ⟨b1, fun v h => nomatch h⟩
    have calm : ∀ n x, (J (n + 1)).shape s = ⟨x, none⟩ → pace P ρ (J (n + 1)) q = J (n + 1) := by
      intro n x hx
      have bx := (inv (n + 1)).1
      rw [hx] at bx
      have vq : (if q = s then x else u q) = u q := ite_eq_right sq.symm
      refine fixed hP hS two Q hs hq sq hρ Lz (Ly ρ) (T1 n) (v := fun m => if m = s then x else u m) (fun m hm => ?_)
        (fun m hm => ?_) (by rw [vq]; exact keepq (T1 n))
      · by_cases h : m = s
        · subst h; rw [hx]; simp
        · obtain rfl : m = q := by
            rcases three sq hs hq m with rfl | rfl | rfl
            exacts [absurd rfl h, rfl, absurd rfl hm]
          rw [vq]; exact Jq _
      · by_cases h : m = s
        · subst h
          simp only [↓reduceIte]
          simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub] at bx bq ⊢; omega
        · simp only [h, ↓reduceIte]; exact Q.box m hm
    refine endless hS Q Lz (Ly ρ) (T1 0) (K := fun D => (∃ n, D = J (n + 1)) ∨ (Track P ρ i u a z y Mv D ∧
      ∃ x, D.shape s = ⟨x, some (u q)⟩ ∧ D.shape q = ⟨u q, none⟩)) (Or.inl ⟨0, rfl⟩) fun D hD => ?_
    -- both survivors want the edge between them: nobody enters anything any more
    have jam : ∀ D, Track P ρ i u a z y Mv D → ∀ x, D.shape s = ⟨x, some (u q)⟩ → D.shape q = ⟨u q, none⟩ →
        ∃ (f : ℕ → Fin 3) (N : ℕ), (∀ x, ∃ v < N, f v = x) ∧ (∀ r ≤ N, Off i z y (paces P ρ D f r)) ∧
          ((∃ n, paces P ρ D f N = J (n + 1)) ∨ (Track P ρ i u a z y Mv (paces P ρ D f N) ∧
            ∃ x, (paces P ρ D f N).shape s = ⟨x, some (u q)⟩ ∧ (paces P ρ D f N).shape q = ⟨u q, none⟩)) := by
      intro D T x h1 h2
      have al : ∀ m, m ≠ i → D.alive m = true := fun m hm => by rw [T.alive]; simp [hm]
      have e1 : pace P ρ D s = D := by
        have sh : (pace P ρ D s).shape s = D.shape s := by
          rw [pace_shape (al s hs)]
          unfold mvS
          rw [h1]
          exact ite_eq_left ⟨q, al q hq, by rw [h2]⟩
        rw [pace_still (al s hs) sh]
        unfold decision
        rw [ite_eq_right (by rw [h1]; simp)]
        simp only [Option.getD_none, Function.update_eq_self]
      have o2 : Off i z y (pace P ρ D q) := fun m hm => by
        by_cases h : m = q
        · subst h; rw [keepq T]; exact Q.off m hm
        · rw [pace_other h]; exact T.off m hm
      have T2 := T.push o2 (M' := Mv) (Or.inl fun _ h => h)
      obtain ⟨l1, l2, l3⟩ := lap sq hs hq e1 rfl (pace_dead (by rw [T2.alive]; simp)) T.off T.off o2
      exact ⟨_, 3, l1, l2, Or.inr (by rw [l3]; exact ⟨T2, x, by rw [pace_other sq]; exact h1, keepq T⟩)⟩
    rcases hD with ⟨n, rfl⟩ | ⟨T, x, h1, h2⟩
    swap
    · exact jam D T x h1 h2
    have dead : ∀ n, pace P ρ (J n) i = J n := fun n => pace_dead (by rw [Ja]; simp)
    obtain ⟨x, t, hS'⟩ : ∃ x t, (J (n + 1)).shape s = ⟨x, t⟩ := ⟨_, _, rfl⟩
    cases t with
    | none =>
      obtain ⟨l1, l2, l3⟩ := lap sq.symm hq hs (calm n x hS') (Js (n + 1)).symm (dead _) (H _) (H _) (H _)
      exact ⟨_, 3, l1, l2, Or.inl ⟨n + 1, l3⟩⟩
    | some w =>
      by_cases hf : Full (J (n + 1)) w
      · obtain ⟨m, hm, e⟩ := hf
        have snd := (track_sound Q Lz (T1 n)).next s w (by rw [hS'])
        obtain rfl : m = q := by
          rcases three sq hs hq m with rfl | rfl | rfl
          · exfalso
            obtain ⟨d, hd⟩ := snd
            rw [e] at hd
            have h0 := left_eq_add.1 hd
            clear * - h0; revert d; decide
          · rfl
          · rw [Ja] at hm; simp at hm
        rw [Jq] at e
        change u m = w at e
        subst e
        exact jam _ (T1 n) x hS' (Jq _)
      · have hc : (J (n + 2)).shape s = ⟨w, none⟩ := by
          rw [Js, pace_shape (Jal _ s hs)]
          unfold mvS
          rw [hS']
          exact ite_eq_right hf
        obtain ⟨l1, l2, l3⟩ := lap sq hs hq (Js (n + 1)).symm (calm (n + 1) w hc) (dead _) (H _) (H _) (H _)
        exact ⟨_, 3, l1, l2, Or.inl ⟨n + 1, l3⟩⟩
  · -- the first hole on the way
    push Not at H
    classical
    let n0 := Nat.find H
    have h0 : ¬ Off i z y (J n0) := Nat.find_spec H
    have hlt : ∀ r < n0, Off i z y (J r) := fun r hr => not_not.1 (Nat.find_min H hr)
    obtain ⟨n, hn⟩ : ∃ n, n0 = n + 1 := Nat.exists_eq_succ_of_ne_zero fun h => h0 (by rw [h]; exact fun m hm => Q.off m hm)
    rw [hn] at h0 hlt
    have T : ∀ ρ', ρ' s = ρ s → Track P ρ' i u a z y (fun _ => True) (J n) := by
      intro ρ' e
      have : ∀ r ≤ n, Track P ρ' i u a z y (fun _ => True) (J r) := by
        intro r
        induction r with
        | zero => exact fun _ => base_track Q ρ'
        | succ r ih =>
          intro hr
          have o := hlt (r + 1) (by omega)
          rw [Js, ← pace_rot e] at o ⊢
          exact (ih (by omega)).push o (Or.inl fun _ h => h)
      exact this n le_rfl
    obtain ⟨b, hb, he⟩ : ∃ b, (b = z ∨ b = y) ∧ ((J (n + 1)).shape s).head = b := by
      by_contra hcon
      push Not at hcon
      refine h0 fun m hm => ?_
      rcases three sq hs hq m with rfl | rfl | rfl
      · exact ⟨hcon z (Or.inl rfl), hcon y (Or.inr rfl)⟩
      · rw [Jq]; exact Q.off m hm
      · exact absurd rfl hm
    rw [Js] at he
    have names := fun ρ' (e : ρ' s = ρ s) (L : Left P i u a ρ' b) =>
      enter_names hP hS Q hb L (T ρ' e) hs hq sq (by rw [pace_rot e]; exact he)
    rcases hb with rfl | rfl
    · exact names ρ rfl Lz
    · exfalso
      obtain ⟨⟨l, hl⟩, h1⟩ := names ρ rfl (Ly ρ)
      have h2 := (names (Function.update ρ q (ρ q + 1)) (Function.update_of_ne sq _ _) (Ly _)).2 l hl
      rw [Function.update_self] at h2
      have h1 := h1 l hl
      have := disp_ne (l := l) (a := ρ q) (b := ρ q + 1) (by
        intro h; have := left_eq_add.1 h; exact absurd this (by decide)) (add_left_cancel (h1.trans h2.symm))
      rw [this, add_zero] at h1
      exact (Q.off q hq).2 h1

end Silent

/-! ## The one far rotation that is left -/

section Push
variable {P : Algo} {p : Fin 3 → Node} {i j k : Fin 3} {a a' c : Fin (P.extra + 1)} {A B : ZMod 6 → Prop}
  {κ : ZMod 6} {x : Node}

/-- **What the last far rotation `κ` of the third particle `k` looks like.** `i` is the pushed end and has the colour
`a'`; `j` is expanded toward `i` in the rotation `κ - 3`; `k`, back on its node, has pushed `j` with the colour `c`. -/
structure Last (P : Algo) (p : Fin 3 → Node) (i j k : Fin 3) (a' c : Fin (P.extra + 1)) (κ : ZMod 6) (z : Node) :
    Prop where
  /-- In the rotation 0 the pushed end then enters `z`, which is not the node of `j`. -/
  goes : leaving P p i j k a' c = .toward z ∧ z ≠ p j
  /-- In every other rotation it enters the same node, if it does not want the node of `j`. -/
  same : ∀ μ v, (decision P Fresh.field (F p i j ⟨p k, some (p j)⟩ a' c) i ⟨μ, false⟩).2 = .toward v → v ≠ p j → v = z
  /-- A lone particle has an output. -/
  output : (P.out (seesNobody _)).Nonempty
  /-- One of the two survivors, alone, names `z`: the third particle from the node of `j`, or `j` from the node of the
  pushed end. That it waits is shown in the proof (`silent_names`) and is not stated here. -/
  names : (∀ l ∈ P.out (seesNobody _), p j + Fresh.disp κ l = z) ∨
    ∀ l ∈ P.out (seesNobody _), p i + Fresh.disp (κ - 3) l = z

theorem last_push (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (hc : c ≠ 0) (ha : a' ≠ a)
    (H : First P p i j k a c A B) (hp2 : ∀ m, Fresh.Box 2 (p m)) (B1 : B κ) (A1 : A (κ - 3))
    (hs : Runs P (-1, 0) (1, 0) Every ![0, c, 0])
    (hx : Goes P (-1, 0) (1, 0) Every ![0, c, 0] 0 x) (x0 : x ≠ (0, 0)) :
    pushColour P p i j k a' κ = c ∧ ∃ z, Last P p i j k a' c κ z := by
  have b1 : pushColour P p i j k a' κ = c := two c 0 _ hc (zero_never hP hS two hc ha H hp2 B1 A1)
  refine ⟨b1, ?_⟩
  have g := H.geo
  have hp := all_inj g.trip
  obtain ⟨e, he⟩ := Enters.next (hist_runs hs) (i := 0) (R := Every) hx
  change x = (-1, 0) + dirVec e at he
  obtain ⟨t, ht⟩ := g.ji
  have K := side_single hP hS two hc ha H hp2 B1 A1
  obtain ⟨z, hd, hz⟩ := goes_one hP hS two hc ha H K B1 A1 b1
  have L2 := straight_here g hs hx x0 ht he
  generalize hy : p j + (dirVec (t + 3) + dirVec (e + t)) = y at L2
  have vj : shifted p i j k j = p i := shifted_j g
  have vk : shifted p i j k k = p j := shifted_k
  let ρ : Fin 3 → ZMod 6 := fun m => if m = j then κ - 3 else κ
  have rj : ρ j = κ - 3 := ite_eq_left rfl
  have rk : ρ k = κ := ite_eq_right g.jk.symm
  have opp1 : ρ k = ρ j + 3 := by rw [rj, rk, sub_add_cancel]
  have key : ∀ μ v, (decision P Fresh.field (F p i j ⟨p k, some (p j)⟩ a' c) i ⟨μ, false⟩).2 = .toward v → v ≠ p j →
      Site i (shifted p i j k) v y ∧ Left P i (shifted p i j k) (fun m => if m = j then 0 else c) ρ v := by
    intro μ v hd hz
    have nz := toward_next hd
    rw [F_i] at nz
    have hf := out_free g nz hz
    have L1 := leaves_push hP hS two hc ha (in_one H B1) K (b := c) (by rintro x rfl; exact b1) hd hz
    obtain ⟨d, hzd⟩ := nz
    change v = p i + dirVec d at hzd
    refine ⟨⟨fun m n hm hn h => ?_, shifted_box (fun m => (g.box m).mono (by norm_num)) g.ij g.ik g.jk, fun m hm => ?_,
      ?_⟩, pinned L1 (fun _ _ => ⟨rfl, rfl⟩) fun m _ => ⟨by rintro rfl; rw [rj]; exact A1, by rintro rfl; exact rk⟩⟩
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
  have bj : Fresh.Box 6 (p j) := g.box j
  have bi : Fresh.Box 6 (p i) := g.box i
  have near1 : Fresh.Box 2 (p i - p j) := by
    rw [ht, add_sub_cancel_left]; exact (dirVec_box t).mono (by norm_num)
  have near2 : Fresh.Box 2 (p j - p i) := by
    obtain ⟨t', ht'⟩ := (show Nb (p j) (p i) from ⟨t, ht⟩).symm
    rw [ht', add_sub_cancel_left]; exact (dirVec_box t').mono (by norm_num)
  obtain ⟨Q, Lz⟩ := key 0 z hd hz
  have fin : ∀ {q : Fin 3} {n : Node}, (∀ μ v, (decision P Fresh.field (F p i j ⟨p k, some (p j)⟩ a' c) i ⟨μ, false⟩).2 =
      .toward v → v ≠ p j → (P.out (seesNobody _)).Nonempty ∧ ∀ l ∈ P.out (seesNobody _), n + Fresh.disp (ρ q) l = v) →
      (∀ μ v, (decision P Fresh.field (F p i j ⟨p k, some (p j)⟩ a' c) i ⟨μ, false⟩).2 = .toward v → v ≠ p j → v = z) ∧
        (P.out (seesNobody _)).Nonempty ∧ ∀ l ∈ P.out (seesNobody _), n + Fresh.disp (ρ q) l = z := by
    intro q n h
    obtain ⟨ne, hl⟩ := h 0 z hd hz
    refine ⟨fun μ v hv hn => ?_, ne, hl⟩
    obtain ⟨l, h1⟩ := ne
    exact ((h μ v hv hn).2 l h1).symm.trans (hl l h1)
  rcases one_goes hP hS two Q g.ij.symm g.ik.symm g.jk opp1 Lz (L2 ρ) with m1 | m1
  · obtain ⟨h1, h2, h3⟩ := fin (q := k) (n := p j) fun μ v hv hn => by
      obtain ⟨Q', Lv⟩ := key μ v hv hn
      have := silent_names hP hS two Q' g.ij.symm g.ik.symm g.jk opp1 (by rw [vk]; exact bj)
        (by rw [vj, vk]; exact near1) Lv L2 m1
      rwa [vk] at this
    rw [rk] at h3
    exact ⟨z, ⟨hd, hz⟩, h1, h2, Or.inl h3⟩
  · obtain ⟨h1, h2, h3⟩ := fin (q := j) (n := p i) fun μ v hv hn => by
      obtain ⟨Q', Lv⟩ := key μ v hv hn
      have := silent_names hP hS two Q' g.ik.symm g.ij.symm g.jk.symm (opp opp1) (by rw [vj]; exact bi)
        (by rw [vj, vk]; exact near2) Lv L2 m1
      rwa [vj] at this
    rw [rj] at h3
    exact ⟨z, ⟨hd, hz⟩, h1, h2, Or.inr h3⟩

end Push

section One
variable {P : Algo} {p : Fin 3 → Node} {R : Fin 3 → ZMod 6 → Prop} {C : Config (P.extra + 1)} {A : ZMod 6 → Prop}
  {i j k : Fin 3} {a c : Fin (P.extra + 1)} {x : Node}

/-- `last_push` after any history `Chain`, for either end. The hypotheses are those of `third_one` (#7498). -/
theorem last_far (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (h : Chain P p R C) (g : Geo p i j k) (hp2 : ∀ m, Fresh.Box 2 (p m)) (sj : C.shape j = ⟨p j, some (p i)⟩)
    (si : (C.shape i).tail = none) (sk : (C.shape k).tail = none)
    (Ri : ∀ ρ, R i ρ) (Rk : ∀ ρ, R k ρ) (hA : ∀ ρ, A ρ → R j ρ) (cj : C.colour j = 0)
    (two : ∀ a b d : Fin (P.extra + 1), a ≠ b → d ≠ b → d = a) (hc : c ≠ 0) (ck : C.colour k = c)
    (hi : ∀ κ, mvS C i (decision P Fresh.field C i ⟨κ, false⟩).2 = C.shape i ∧
      (decision P Fresh.field C i ⟨κ, false⟩).1.getD (C.colour i) = a)
    (hs : Runs P (-1, 0) (1, 0) Every ![0, c, 0])
    (hx : Goes P (-1, 0) (1, 0) Every ![0, c, 0] 0 x) (x0 : x ≠ (0, 0)) :
    ∀ κ, (Flies P p (recoloured C i a) i k κ ∧ A (κ - 3)) → ∀ a', a' ≠ a →
      pushColour P p i j k a' κ = c ∧ ∃ z, Last P p i j k a' c κ z := fun κ hf a' ha =>
  last_push hP hS two hc ha
    (flies_first h g sj si sk Ri Rk hA cj ck hi (s := {κ}) fun x hx => by rw [Finset.mem_singleton.1 hx]; exact hf)
    hp2 (Finset.mem_singleton_self κ) hf.2 hs hx x0

end One

end TwoColourFarLast

section Results
open TwoColourMarkedPush TwoColourBothMarked TwoColourBentOpen TwoColourSearching TwoColourSecondOpen
open TwoColourTwoPushes TwoColourThirdActs TwoColourThirdMoves TwoColourThirdEnters TwoColourThirdNear
open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourOpens TwoColourFixedTarget
open TwoColourThirdLong TwoColourFarOpposite TwoColourFarMixed TwoColourFarLast
variable (P : Algo) (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
  {c : Fin (P.extra + 1)} {x r : Node} {f : ZMod 6}

include hP hS

/-- **The last far rotation, the end on `r` is the third particle.** The hypotheses of `twoColourFarMixed_origin`. -/
theorem twoColourFarLast_origin (h2 : P.colours = 2) (h3 : Marks P (-1, 0) (1, 0) c) (hc : c ≠ 0)
    (hx : (decision P Fresh.field (team P (-1, 0) (1, 0) c) 0 ⟨f, false⟩).2 = .toward x) (h0 : x ≠ (0, 0))
    (hr : Far r) (hm : Marks P r (1, 0) c)
    (hm2 : ∀ ρ : ZMod 6, decision P Fresh.field (team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay))
    {A : ZMod 6 → Prop} (hA : ∀ ρ, A ρ → Pushes P r ![c, c, 0] 2 1 0 ρ) {a : Fin (P.extra + 1)}
    (hi : ∀ ρ, mvS (shoved P r ![c, c, 0] 2 1 0) 1
        (decision P Fresh.field (shoved P r ![c, c, 0] 2 1 0) 1 ⟨ρ, false⟩).2 =
          (shoved P r ![c, c, 0] 2 1 0).shape 1 ∧
      (decision P Fresh.field (shoved P r ![c, c, 0] 2 1 0) 1 ⟨ρ, false⟩).1.getD
        ((shoved P r ![c, c, 0] 2 1 0).colour 1) = a) :
    ∀ κ, (Flies P (trio r (1, 0)) (recoloured (shoved P r ![c, c, 0] 2 1 0) 1 a) 1 0 κ ∧ A (κ - 3)) →
      ∀ a', a' ≠ a → pushColour P (trio r (1, 0)) 1 2 0 a' κ = c ∧ ∃ z, Last P (trio r (1, 0)) 1 2 0 a' c κ z :=
  last_far hP hS (Chain.hist (hist_shoved (runs_both hm hm2) (i := 1) (j := 2) (by decide)
      (show Nb (1, 0) (0, 0) by decide) hA))
    ⟨far_trip hr, fun m => (far_box hr m).mono (by norm_num), by decide, by decide, by decide,
      show Nb (1, 0) (0, 0) by decide, (far_nb hr).symm, by
        change ¬ Nb (0, 0) r; rcases hr with rfl | rfl | rfl <;> decide⟩
    (far_box hr) rfl rfl rfl (but_ne (by decide)) (but_ne (by decide)) (fun _ hρ _ => hρ) rfl (other h2) hc rfl hi
    (runs_one Every h3) ⟨f, trivial, hx⟩ h0

/-- **The last far rotation, the end on the origin is the third particle.** The same with the two ends exchanged. -/
theorem twoColourFarLast_far (h2 : P.colours = 2) (h3 : Marks P (-1, 0) (1, 0) c) (hc : c ≠ 0)
    (hx : (decision P Fresh.field (team P (-1, 0) (1, 0) c) 0 ⟨f, false⟩).2 = .toward x) (h0 : x ≠ (0, 0))
    (hr : Far r) (hm : Marks P r (1, 0) c)
    (hm2 : ∀ ρ : ZMod 6, decision P Fresh.field (team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay))
    {A : ZMod 6 → Prop} (hA : ∀ ρ, A ρ → Pushes P r ![c, c, 0] 2 0 0 ρ) {a : Fin (P.extra + 1)}
    (hi : ∀ ρ, mvS (shoved P r ![c, c, 0] 2 0 0) 0
        (decision P Fresh.field (shoved P r ![c, c, 0] 2 0 0) 0 ⟨ρ, false⟩).2 =
          (shoved P r ![c, c, 0] 2 0 0).shape 0 ∧
      (decision P Fresh.field (shoved P r ![c, c, 0] 2 0 0) 0 ⟨ρ, false⟩).1.getD
        ((shoved P r ![c, c, 0] 2 0 0).colour 0) = a) :
    ∀ κ, (Flies P (trio r (1, 0)) (recoloured (shoved P r ![c, c, 0] 2 0 0) 0 a) 0 1 κ ∧ A (κ - 3)) →
      ∀ a', a' ≠ a → pushColour P (trio r (1, 0)) 0 2 1 a' κ = c ∧ ∃ z, Last P (trio r (1, 0)) 0 2 1 a' c κ z :=
  last_far hP hS (Chain.hist (hist_shoved (runs_both hm hm2) (i := 0) (j := 2) (by decide) (far_nb hr) hA))
    ⟨far_trip hr, fun m => (far_box hr m).mono (by norm_num), by decide, by decide, by decide, far_nb hr,
      show Nb (0, 0) (1, 0) by decide, by
        change ¬ Nb r (0, 0); rcases hr with rfl | rfl | rfl <;> decide⟩
    (far_box hr) rfl rfl rfl (but_ne (by decide)) (but_ne (by decide)) (fun _ hρ _ => hρ) rfl (other h2) hc rfl hi
    (runs_one Every h3) ⟨f, trivial, hx⟩ h0

end Results

end MobilityMatters.Survey.BlackHoleSearchAmoebots

module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourSecondOpen

@[expose] public section

/-!
# Two-colour stayers and the exact goal: both ends have recoloured, the remaining moves

Hub task #7440 (continues #7435). Model: `ParticleModel.lean`, unchanged, with its declared restrictions
(three particles, no Δ start, "exact" means that every survivor names the black hole), and rotations fixed
for the run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1, Theorem 4 (p. 6); pages are PDF pages.
`OneSearches P` (`TwoColourSearching.lean`): of two survivors at most one ever moves. *`P` solves* means:
`P` solves the exact goal on every admitted world. The start is `r, (0,0), (1,0)` with `Far r` (bent, or
straight for `r = (2,0)`); particle 0 is on `r`, particle 1 on the origin, the middle particle 2 on `(1,0)`.

Names of hypotheses. `hm`: `Marks P r (1,0) c`, the end on the origin takes `c` in every rotation. `hm2`:
particle 0 on `r` then takes `c`, in every rotation, or (`A`, `hA`) in at least three. `h3`, `hx`, `h0`: on
the straight start the middle takes `c` in every rotation (`Marks P (-1,0) (1,0) c`), and then an end enters a
free node `x`.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY |
| Theorem 4 for stayers | `twoColourExact_left_stay` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| row `obligation_lb_DiLuna2026Proximity_exact_1` | - | NOT PROVED here: it needs `thm4` |
| not in the source: the same survivors have one target, however they got their colours | `TwoColourBothMarked.target` | PROVED (CONDITIONAL: `OneSearches P`; `P` solves; both colourings reached by changes of colour (`Runs`); equal nodes and colours of the survivors; three common rotations for each) |
| not in the source: survivors of equal colour are impossible | `TwoColourBothMarked.equal_any` | PROVED (CONDITIONAL: `OneSearches P`; `P` solves; `Runs`; three opposite pairs of rotations) |
| not in the source: a particle does not see its own colour | `TwoColourBothMarked.own` | PROVED |
| item (1): the end on `r`, however the straight start is opened | `twoColourBothMarked_end_quiet` | PROVED (CONDITIONAL: `Far r`; `hm2` in the rotation in question) |
| item (1): the end on the origin enters no free node | `twoColourBothMarked_origin_blocked`, `_origin_fails` | PROVED (CONDITIONAL: `OneSearches P`; `P` solves (not in `_fails`); `Far r`; `hm`; `hm2` with `A`; `h3`, `hx`, `h0`) |
| item (2): the middle enters no free node | `twoColourBothMarked_mid_blocked` | PROVED (CONDITIONAL: `OneSearches P`; `P` solves; `Far r`; `hm`; `hm2` with `A`) |
| item (2): particle 0 takes `c` in some rotations only: what it does in the others | `twoColourBothMarked_some` | PROVED (CONDITIONAL: `OneSearches P`; `P` solves; `Far r`; `hm`; `h3`, `hx`, `h0`) |
| item (2): two colours, any further changes of colour, who may enter which free node | `twoColourBothMarked_list` | PROVED (CONDITIONAL: two colours; `OneSearches P`; `P` solves; `Far r`; `h3`, `hx`, `h0` with colour 1; `Runs`, every change in all rotations) |
| items (1) to (3): the complete list of the next action | `twoColourBothMarked_next` | PROVED (CONDITIONAL: `OneSearches P`; `P` solves; `Far r`; `hm`; `hm2` in all rotations; `h3`, `hx`, `h0`) |
| item (4): if the middle acts next and takes `c`, the end on `r` enters no free node | `twoColourBothMarked_middle_next` | PROVED (CONDITIONAL: `OneSearches P`; `P` solves; `Far r`; `hm`; the middle takes `c` in every rotation) |
| the case "both ends recolour" is not empty | `TwoColourBothMarked.detour_passes` | PROVED |
| item (3): to exclude expansions toward an occupied node | - | NOT PROVED: they are the entries `.toward` of `_next` and `_some` |
| to exclude the case "the other end recolours too" of `twoColourBentOpen_second` | - | NOT PROVED: left are the actions in `_next` (`hm2` in all rotations), the next actions if `hm2` holds in three to five rotations (free nodes are excluded there), and `hm2` in at most two rotations (`_some`) |
| item (4): to exclude the case "the middle acts next" | - | NOT PROVED: left are its expansions, and what follows a change of its colour |

Except in `twoColourBothMarked_list` the number of colours is arbitrary. **No survey row is proved here, and
Theorem 4 is not refuted here.** If no rule solves every admitted world, the theorems with "`P` solves" are
vacuous; their content is that the rules outside their conclusions fail.

## The end that recoloured last

A view does not contain the particle's own colour (`Cell.self`). So particle 0 decides after its change of
colour as it did before: it takes `c` again and stays (`own`). This needs nothing about the straight start, and
it contains `twoColourSecondOpen_end_blocked` of #7435. Only the two others can act next.

## One target, for any history of colours

`Runs P r q R col`: the colouring `col` is reached by changes of colour alone, for all rotations in `R`. As in
`one_target` (#7429), if particle 0 then enters a free node, the nodes and colours of the two others fix the
target (`target`). Two nodes take at most two rotations of one path (`pin3`), so three rotations of each
survivor are enough.
1. *The end on the origin.* Its survivors are particle 0 with colour `c` and the middle with colour 0. A turn
   about the middle puts particle 0 on the origin, and the victim comes to another far place (`far_turn`). So
   the survivors are those of the straight start, but the two targets are different (`far_apart`).
2. *Equal colours.* The half-turn exchanges the survivors, so no particle enters a free node between two
   particles of equal colour (`equal_any`).
3. With two colours only survivors of different colours are left; `twoColourBothMarked_list` reads off who
   may still enter a free node, for any order and number of changes of colour.

## Search

No program was run. The colourings of the start nodes were followed by hand, and this gave the rule `detour`:
on a bent start both ends take colour 1, the end on the origin goes back to colour 0, and the middle enters a
free node between ends of different colours. Lean checks its decisions (`detour_passes`). So the lemmas on
changes of colour do not exclude the case; a proof must use the other orders of activation, a particle
that has survived its first step, or decisions that are carried out late. Whether `detour` solves is not claimed.
Import closure: 55 files (budget 62), by `scripts/check_closure.py`.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace TwoColourBothMarked

open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourOpens TwoColourSearching
open TwoColourFixedTarget TwoColourBentOpen TwoColourSecondOpen

/-! ## Colourings that are reached whatever the rotations are -/

/-- The colourings of the start `r, (0,0), q` that are reached by changes of colour alone, one particle after
the other, for all rotations in `R` (`R m ρ`: particle `m` may have the rotation `ρ`). -/
inductive Runs (P : Algo) (r q : Node) (R : Fin 3 → ZMod 6 → Prop) : (Fin 3 → Fin (P.extra + 1)) → Prop
  | start : Runs P r q R fun _ => 0
  | mark {col : Fin 3 → Fin (P.extra + 1)} {m : Fin 3} {c : Fin (P.extra + 1)} : Runs P r q R col →
      (∀ ρ, R m ρ → decision P Fresh.field (pose P r q col) m ⟨ρ, false⟩ = (some c, .stay)) →
      Runs P r q R (Function.update col m c)

/-- All rotations. -/
abbrev Every : Fin 3 → ZMod 6 → Prop := fun _ _ => True

/-- In some allowed rotation particle `m` decides to expand toward `x`. -/
def Goes (P : Algo) (r q : Node) (R : Fin 3 → ZMod 6 → Prop) (col : Fin 3 → Fin (P.extra + 1)) (m : Fin 3)
    (x : Node) : Prop :=
  ∃ f, R m f ∧ (decision P Fresh.field (pose P r q col) m ⟨f, false⟩).2 = .toward x

/-- At least three rotations. -/
def Many (S : ZMod 6 → Prop) : Prop := ∃ a b d, (a ≠ b ∧ a ≠ d ∧ b ≠ d) ∧ S a ∧ S b ∧ S d

theorem many_all : Many fun _ => True := ⟨0, 1, 2, by decide, trivial, trivial, trivial⟩

theorem Many.mono {S S' : ZMod 6 → Prop} (h : Many S) (hS : ∀ k, S k → S' k) : Many S' := by
  obtain ⟨a, b, d, h0, h1, h2, h3⟩ := h
  exact ⟨a, b, d, h0, hS _ h1, hS _ h2, hS _ h3⟩

section Basic
variable {P : Algo} {r q r' q' : Node} {R : Fin 3 → ZMod 6 → Prop} {col : Fin 3 → Fin (P.extra + 1)}

theorem pose_start : team P r q 0 = pose P r q fun _ => 0 := by
  simp only [team, pose, Config.mk.injEq, and_true, true_and]
  funext m; fin_cases m <;> rfl

theorem Runs.reached (h : Runs P r q R col) {b : Node} (hb : ∀ m, trio r q m ≠ b) (ρ : Fin 3 → ZMod 6)
    (hρ : ∀ m, R m (ρ m)) :
    Reached P (trioW r q b) (fun m => ⟨ρ m, false⟩) ⟨pose P r q col, fun _ => none⟩ := by
  induction h with
  | start => rw [← pose_start]; exact start_eq ▸ .start
  | mark _ hd ih => exact TwoColourSecondOpen.mark (hb _) ih (hd _ (hρ _))

/-- The decision in the moved start, with the colours carried along. -/
theorem pose_carry (g : Motion) (ht : Trip r (0, 0) q) (ht' : Trip r' (0, 0) q')
    (hg : ∀ i, trio r' q' (g.π i) = g.T (trio r q i)) (col : Fin 3 → Fin (P.extra + 1)) (m : Fin 3)
    (k : ZMod 6) :
    decision P Fresh.field (pose P r' q' fun i => col (g.π.symm i)) (g.π m) ⟨k + g.τ, false⟩ =
      ((decision P Fresh.field (pose P r q col) m ⟨k, false⟩).1,
        g.de (decision P Fresh.field (pose P r q col) m ⟨k, false⟩).2) := by
  refine carry (flat_sound (trip_inj ht) fun _ => rfl) (flat_sound (trip_inj ht') fun _ => rfl)
    (fun _ => rfl) (fun i _ => ?_) (fun i _ _ => ?_) rfl (box_clear (trip_box ht m) (by norm_num)) ?_ k
  · change (⟨trio r' q' (g.π i), none⟩ : Silbot.Shape) = g.sh ⟨trio r q i, none⟩
    rw [hg]; rfl
  · change col (g.π.symm (g.π i)) = col i
    rw [Equiv.symm_apply_apply]
  · change Clear _ (g.T (trio r q m))
    rw [← hg]; exact box_clear (trip_box ht' _) (by norm_num)

theorem Runs.move (h : Runs P r q R col) (g : Motion) (ht : Trip r (0, 0) q) (ht' : Trip r' (0, 0) q')
    (hg : ∀ i, trio r' q' (g.π i) = g.T (trio r q i)) :
    Runs P r' q' (fun i k => R (g.π.symm i) (k - g.τ)) fun i => col (g.π.symm i) := by
  induction h with
  | start => exact .start
  | @mark col m c _ hd ih =>
    have e : (fun i => Function.update col m c (g.π.symm i)) =
        Function.update (fun i => col (g.π.symm i)) (g.π m) c := by
      funext i
      by_cases hi : i = g.π m
      · subst hi; simp
      · rw [Function.update_of_ne hi, Function.update_of_ne]
        rintro rfl; exact hi (Equiv.apply_symm_apply _ _).symm
    rw [e]
    refine ih.mark fun ρ hρ => ?_
    have := pose_carry (P := P) g ht ht' hg col m (ρ - g.τ)
    rw [hd _ (by simpa using hρ), sub_add_cancel] at this
    exact this

theorem Goes.move {m : Fin 3} {x : Node} (h : Goes P r q R col m x) (g : Motion) (ht : Trip r (0, 0) q)
    (ht' : Trip r' (0, 0) q') (hg : ∀ i, trio r' q' (g.π i) = g.T (trio r q i)) :
    Goes P r' q' (fun i k => R (g.π.symm i) (k - g.τ)) (fun i => col (g.π.symm i)) (g.π m) (g.T x) := by
  obtain ⟨f, h1, h2⟩ := h
  refine ⟨f + g.τ, by simpa using h1, ?_⟩
  rw [pose_carry g ht ht' hg, h2]; rfl

/-- **A particle does not see its own colour**: its decision is the same after it has recoloured. -/
theorem own (ht : Trip r (0, 0) q) (col : Fin 3 → Fin (P.extra + 1)) (m : Fin 3) (a : Fin (P.extra + 1))
    (k : ZMod 6) : decision P Fresh.field (pose P r q (Function.update col m a)) m ⟨k, false⟩ =
      decision P Fresh.field (pose P r q col) m ⟨k, false⟩ := by
  have := carry (P := P) (g := rest) (A := Fresh.field) (A' := Fresh.field) (s := pose P r q col)
    (s' := pose P r q (Function.update col m a)) (i := m) (flat_sound (trip_inj ht) fun _ => rfl)
    (flat_sound (trip_inj ht) fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun i hi _ => Function.update_of_ne hi _ _) rfl (box_clear (trip_box ht m) (by norm_num))
    (box_clear (trip_box ht m) (by norm_num)) k
  rw [rest_de] at this
  change decision P Fresh.field (pose P r q (Function.update col m a)) m ⟨k + 0, false⟩ = _ at this
  rwa [add_zero] at this

theorem Goes.free {x : Node} (h : Goes P r q R col 0 x) (h0 : x ≠ (0, 0)) (h1 : x ≠ q) :
    ∀ m, trio r q m ≠ x := by
  obtain ⟨f, -, hf⟩ := h
  obtain ⟨d, hd⟩ := toward_next hf
  change x = r + dirVec d at hd
  intro m
  fin_cases m
  · intro he
    change r = x at he
    exact Fresh.dirVec_ne d (by rw [he] at hd; simpa using hd.symm)
  · exact h0.symm
  · exact h1.symm

theorem Goes.admitted {x : Node} (h : Goes P r q R col 0 x) (ht : Trip r (0, 0) q) (h0 : x ≠ (0, 0))
    (h1 : x ≠ q) : (trioW r q x).Admitted := by
  refine trip_admitted ht ?_ (h.free h0 h1)
  obtain ⟨f, -, hf⟩ := h
  obtain ⟨d, hd⟩ := toward_next hf
  rw [hd]
  exact ((trip_box ht 0).add d).mono (by norm_num)

end Basic

/-! ## Three rotations do not fit on two nodes -/

/-- One more step of rotation turns the whole path by 60 degrees. -/
theorem disp_one (l : List (ZMod 6)) :
    Fresh.disp 1 l = (-(Fresh.disp 0 l).2, (Fresh.disp 0 l).1 + (Fresh.disp 0 l).2) := by
  have hd : ∀ d, dirVec (1 + d) = (-(dirVec (0 + d)).2, (dirVec (0 + d)).1 + (dirVec (0 + d)).2) := by decide
  induction l with
  | nil => rfl
  | cons d l ih =>
    simp only [Fresh.disp, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, hd]
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring

theorem disp_ne {l : List (ZMod 6)} {a b : ZMod 6} (hab : a ≠ b) (h : Fresh.disp a l = Fresh.disp b l) :
    Fresh.disp a l = 0 := by
  have F : ∀ k : ZMod 6, Fresh.disp k l = (![Fresh.disp 0 l, Fresh.disp 1 l, Fresh.disp 1 l - Fresh.disp 0 l,
      -Fresh.disp 0 l, -Fresh.disp 1 l, -(Fresh.disp 1 l - Fresh.disp 0 l)] : Fin 6 → Node) k := by
    intro k
    fin_cases k
    · rfl
    · rfl
    · exact disp_two l
    · exact Fresh.disp_opp 0 l
    · exact Fresh.disp_opp 1 l
    · exact (Fresh.disp_opp 2 l).trans (congrArg _ (disp_two l))
  rw [F a, F b] at h
  rw [F a]
  clear F
  rw [disp_one] at h ⊢
  generalize Fresh.disp 0 l = A at *
  obtain ⟨a1, a2⟩ := A
  fin_cases a <;> fin_cases b <;> first
    | exact absurd rfl hab
    | (simp [Prod.ext_iff] at h ⊢; omega)

theorem pin3 {l : List (ZMod 6)} {u y y' : Node} (hy : u ≠ y) (hy' : u ≠ y') {S : ZMod 6 → Prop}
    (hS : Many S) (h : ∀ k, S k → u + Fresh.disp k l = y ∨ u + Fresh.disp k l = y') : False := by
  obtain ⟨a, b, d, ⟨n1, n2, n3⟩, s1, s2, s3⟩ := hS
  have key : ∀ {a b : ZMod 6} {z : Node}, a ≠ b → u ≠ z → u + Fresh.disp a l = z → u + Fresh.disp b l = z →
      False := by
    intro a b z hab hz e1 e2
    have := disp_ne hab (add_left_cancel (e1.trans e2.symm))
    rw [this, add_zero] at e1
    exact hz e1
  rcases h a s1 with e1 | e1 <;> rcases h b s2 with e2 | e2 <;> rcases h d s3 with e3 | e3
  · exact key n1 hy e1 e2
  · exact key n1 hy e1 e2
  · exact key n2 hy e1 e3
  · exact key n3 hy' e2 e3
  · exact key n3 hy e2 e3
  · exact key n2 hy' e1 e3
  · exact key n1 hy' e1 e2
  · exact key n1 hy' e1 e2

/-! ## The same survivors have one target -/

section Target
variable {P : Algo} {r r' q : Node} {R R' : Fin 3 → ZMod 6 → Prop} {col col' : Fin 3 → Fin (P.extra + 1)}

/-- **One target for one pair of survivors, however they got their colours.** Particle 0 enters a free node
after some changes of colour, on two starts that agree in the nodes and the final colours of particles 1 and 2.
If each of the two has three rotations in common in both runs, the two targets are equal. This is `one_target`
of `TwoColourBentOpen.lean` for any number of changes of colour, of any particles. -/
theorem target (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (ht : Trip r (0, 0) q) (ht' : Trip r' (0, 0) q) (h : Runs P r q R col) (h' : Runs P r' q R' col')
    (h1 : col' 1 = col 1) (h2 : col' 2 = col 2) (m1 : Many fun k => R 1 k ∧ R' 1 k)
    (m2 : Many fun k => R 2 k ∧ R' 2 k) {x x' : Node} (hx : Goes P r q R col 0 x)
    (hx' : Goes P r' q R' col' 0 x') (x0 : x ≠ (0, 0)) (xq : x ≠ q) (x0' : x' ≠ (0, 0)) (xq' : x' ≠ q) :
    x' = x := by
  by_contra hne
  have a1 := hx.admitted ht x0 xq
  have a2 := hx'.admitted ht' x0' xq'
  have f1 := hx.free x0 xq
  have f2 := hx'.free x0' xq'
  obtain ⟨f, Rf, hf⟩ := hx
  obtain ⟨f', Rf', hf'⟩ := hx'
  have key : ∀ k ρ, (R 1 k ∧ R' 1 k) → (R 2 ρ ∧ R' 2 ρ) → (P.out (seesNobody _)).Nonempty ∧
      ∀ l ∈ P.out (seesNobody _), ((0, 0) + Fresh.disp k l = x ∨ (0, 0) + Fresh.disp k l = x') ∨
        (q + Fresh.disp ρ l = x ∨ q + Fresh.disp ρ l = x') := by
    intro k ρ hk hρ
    obtain ⟨j, hj, h3, h4⟩ := starts_point hP (w := trioW r q x) (w' := trioW r' q x')
      (o := fun m => ⟨(![f, k, ρ] : Fin 3 → ZMod 6) m, false⟩)
      (o' := fun m => ⟨(![f', k, ρ] : Fin 3 → ZMod 6) m, false⟩) (i := 0) (hS _ a1) (hS _ a2) rfl hne a1 a2
      (fun _ => rfl) (fun _ => rfl) (by intro m hm; fin_cases m <;> first | rfl | exact absurd rfl hm)
      (h.reached f1 _ (by intro m; fin_cases m; exacts [Rf, hk.1, hρ.1]))
      (h'.reached f2 _ (by intro m; fin_cases m; exacts [Rf', hk.2, hρ.2]))
      (by intro m hm; fin_cases m; exacts [absurd rfl hm, ⟨rfl, h1⟩, ⟨rfl, h2⟩])
      (fun m => box_clear (trip_box ht m) (by norm_num)) (fun m => box_clear (trip_box ht' m) (by norm_num))
      ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, f1, hf⟩ ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, f2, hf'⟩
    refine ⟨h3, fun l hl => ?_⟩
    have := h4 l hl
    fin_cases j
    · exact absurd rfl hj
    · exact Or.inl this
    · exact Or.inr this
  obtain ⟨l, hl⟩ : (P.out (seesNobody _)).Nonempty := by
    obtain ⟨a, -, -, -, s, -⟩ := m1
    obtain ⟨b, -, -, -, s', -⟩ := m2
    exact (key a b s s').1
  by_cases hM : ∀ k, (R 1 k ∧ R' 1 k) → (0, 0) + Fresh.disp k l = x ∨ (0, 0) + Fresh.disp k l = x'
  · exact pin3 x0.symm x0'.symm m1 hM
  · push Not at hM
    obtain ⟨k, hk, n1, n2⟩ := hM
    exact pin3 xq.symm xq'.symm m2 fun ρ hρ => ((key k ρ hk hρ).2 l hl).resolve_left (not_or.2 ⟨n1, n2⟩)

theorem trip_swap {u v t : Node} (h : Trip u v t) : Trip u t v := by
  have s : ∀ {x y}, Nb x y ↔ Nb y x := ⟨Nb.symm, Nb.symm⟩
  obtain ⟨⟨a, b, c⟩, h⟩ := h
  refine ⟨⟨b, a, c.symm⟩, ?_⟩
  rw [s (x := t) (y := v)]
  tauto

/-- **Survivors of equal colour**: then particle 0 enters no free node. The half-turn exchanges the two. -/
theorem equal (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (ht : Trip r (0, 0) q) (h : Runs P r q R col) (hc : col 1 = col 2) (m1 : Many fun k => R 1 k ∧ R 2 (k - 3))
    (m2 : Many fun k => R 2 k ∧ R 1 (k - 3)) {x : Node} (hx : Goes P r q R col 0 x) (x0 : x ≠ (0, 0))
    (xq : x ≠ q) : False := by
  have ht' : Trip (q - r) (0, 0) q := by
    have := trip_swap (ht.map (halfTurn q 1 2))
    change Trip (q - r) (q - q) (q - 0) at this
    rwa [sub_self, sub_zero] at this
  have hg : ∀ i, trio (q - r) q ((halfTurn q 1 2).π i) = (halfTurn q 1 2).T (trio r q i) := by
    intro i
    fin_cases i
    · rfl
    · exact (sub_zero q).symm
    · exact (sub_self q).symm
  have key : q - x = x := target hP hS ht ht' h (h.move _ ht ht' hg) hc.symm hc m1 m2 hx (hx.move _ ht ht' hg)
    x0 xq (fun he => xq (sub_eq_zero.1 he).symm) (fun he => x0 (sub_eq_self.1 he))
  have hw := hx.admitted ht x0 xq
  refine no_midpoint (i := 0) (j := 1) (k := 2) hw.distinct hw.connected (by decide) (by decide) (by decide)
    (hx.free x0 xq 0).symm ?_
  change x + x = (0, 0) + q
  rw [show ((0, 0) : Node) + q = q from zero_add q]
  exact (sub_eq_iff_eq_add.1 key).symm

/-- `equal` for any particle `i`: if the two others, `j` and `k`, have the same colour, it enters no free
node. -/
theorem equal_any (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (ht : Trip r (0, 0) q) (h : Runs P r q R col) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hc : col j = col k) (m1 : Many fun ρ => R j ρ ∧ R k (ρ - 3)) (m2 : Many fun ρ => R k ρ ∧ R j (ρ - 3))
    {x : Node} (hx : Goes P r q R col i x) : x = trio r q j ∨ x = trio r q k := by
  by_contra hcon
  push Not at hcon
  obtain ⟨π, p1, p2, p3⟩ := perm_exists i j k hij hik hjk
  have T3 : ∀ {i j k : Fin 3}, i ≠ j → i ≠ k → j ≠ k → Trip (trio r q i) (trio r q j) (trio r q k) := by
    have hw := trip_admitted (b := (5, 5)) ht (by simp [Fresh.Box]) (by
      intro m he
      have := trip_box ht m
      rw [he] at this
      simp only [Fresh.Box] at this
      omega)
    exact fun {_ _ _} a b c => trip_of hw a b c
  let g : Motion := named (shift (-trio r q j)) π
  have h0 : g.T (trio r q j) = (0, 0) := add_neg_cancel _
  have ht' : Trip (g.T (trio r q i)) (0, 0) (g.T (trio r q k)) := h0 ▸ (T3 hij hik hjk).map g
  have hg : ∀ m, trio (g.T (trio r q i)) (g.T (trio r q k)) (g.π m) = g.T (trio r q m) := by
    intro m
    change trio _ _ (π m) = _
    rcases three hij hik hjk m with rfl | rfl | rfl
    · rw [p1]; rfl
    · rw [p2, h0]; rfl
    · rw [p3]; rfl
  have q1 : g.π.symm 1 = j := (Equiv.symm_apply_eq π).2 p2.symm
  have q2 : g.π.symm 2 = k := (Equiv.symm_apply_eq π).2 p3.symm
  have G := hx.move g ht ht' hg
  rw [show g.π i = 0 from p1] at G
  have z : ∀ ρ : ZMod 6, ρ - g.τ = ρ := fun ρ => sub_zero ρ
  refine equal hP hS ht' (h.move g ht ht' hg) (by rw [q1, q2]; exact hc) ?_ ?_ G
    (fun he => hcon.1 (g.inj (he.trans h0.symm))) (fun he => hcon.2 (g.inj he))
  · simp only [z, q1, q2]; exact m1
  · simp only [z, q1, q2]; exact m2

end Target

/-! ## Somebody acts -/

/-- **At every reached colouring one particle acts in all its rotations** (`stall` for any colours). -/
theorem some_acts {P : Algo} (hS : ∀ w : World, w.Admitted → Solves .exact P w) {r q : Node}
    {R : Fin 3 → ZMod 6 → Prop} (ht : Trip r (0, 0) q) {col : Fin 3 → Fin (P.extra + 1)}
    (h : Runs P r q R col) : ∃ m, ∀ ρ, R m ρ → Acts P (pose P r q col) m ρ := by
  by_contra hcon
  push Not at hcon
  choose ρ hρ hq using hcon
  have hq' : ∀ m, (decision P Fresh.field (pose P r q col) m ⟨ρ m, false⟩).2 = .stay ∧
      (decision P Fresh.field (pose P r q col) m ⟨ρ m, false⟩).1.getD (col m) = col m := by
    intro m
    have := hq m
    unfold Acts at this
    rw [not_and_or, not_not, not_not] at this
    rcases this with h | h <;> rw [h] <;> exact ⟨rfl, rfl⟩
  have main : ∀ b, Fresh.Box 8 b → (∀ m, trio r q m ≠ b) →
      candidates P Fresh.field (pose P r q col) 0 ⟨ρ 0, false⟩ = {b} := by
    intro b hb hf
    have hw := trip_admitted ht hb hf
    have hpl := plays_cyc (P := P) (w := trioW r q b) (o := fun m => ⟨ρ m, false⟩) (i := 0) (j := 1) (k := 2)
      (s := ⟨pose P r q col, fun _ => none⟩) (by decide) (by decide) (by decide) (fun _ _ => rfl)
    obtain ⟨T, hT⟩ := ((h.reached hf ρ hρ).good (hS _ hw) fun _ => rfl) _ hpl.1 hpl.2
    have inv : ∀ n, (go P (trioW r q b) (fun m => ⟨ρ m, false⟩) (cyc 0 1 2)
        ⟨pose P r q col, fun _ => none⟩ n).cfg = pose P r q col ∧ ∀ m z,
          (go P (trioW r q b) (fun m => ⟨ρ m, false⟩) (cyc 0 1 2) ⟨pose P r q col, fun _ => none⟩ n).pending m =
            some z → z.2 = .stay ∧ z.1.getD (col m) = col m := by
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
              have hs := TwoColourClash.act_stay (s := pose P r q col) (b := (trioW r q b).hole) (i := y)
                (p := trio r q y) rfl rfl (hf y) z1
              rw [i1, hs, show (pose P r q col).colour = col from rfl, h2, Function.update_eq_self]
              rfl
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

/-- What an acting particle does: it takes another colour and stays, or it decides to expand. -/
theorem acts_cases {P : Algo} {C : Config (P.extra + 1)} {m : Fin 3} {ρ : ZMod 6} (h : Acts P C m ρ) :
    (∃ a, a ≠ C.colour m ∧ decision P Fresh.field C m ⟨ρ, false⟩ = (some a, .stay)) ∨
      ∃ x, (decision P Fresh.field C m ⟨ρ, false⟩).2 = .toward x := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨c, a, hca⟩ : ∃ c a, decision P Fresh.field C m ⟨ρ, false⟩ = (c, a) := ⟨_, _, rfl⟩
  rw [hca] at h1 h2 ⊢
  cases a with
  | stay =>
    cases c with
    | none => exact absurd rfl h1
    | some c => exact Or.inl ⟨c, fun h => h2 (by rw [h]), rfl⟩
  | toward x => exact Or.inr ⟨x, rfl⟩

/-! ## The starts with a far place -/

/-- Two steps of 60 degrees about the origin, then a translation by `v`. -/
def spin2 (v : Node) (π : Equiv.Perm (Fin 3)) : Motion where
  T x := (-x.1 - x.2, x.1) + v
  τ := 2
  π := π
  add x d := by
    have : ∀ d, ((-(dirVec d).1 - (dirVec d).2, (dirVec d).1) : Node) = dirVec (d + 2) := by decide
    rw [← this]
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  inj x y h := by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_add, Prod.snd_add] at h1 h2
    ext <;> omega

/-- Four steps of 60 degrees about the origin, then a translation by `v`. -/
def spin4 (v : Node) (π : Equiv.Perm (Fin 3)) : Motion where
  T x := (x.2, -x.1 - x.2) + v
  τ := 4
  π := π
  add x d := by
    have : ∀ d, (((dirVec d).2, -(dirVec d).1 - (dirVec d).2) : Node) = dirVec (d + 4) := by decide
    rw [← this]
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  inj x y h := by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [Prod.fst_add, Prod.snd_add] at h1 h2
    ext <;> omega

/-- A turn about the middle particle exchanges the names of the two ends; the end on the origin comes to a far
place. -/
theorem far_turn {r : Node} (hr : Far r) : ∃ (g : Motion) (r' : Node), Far r' ∧ g.π = Equiv.swap 0 1 ∧
    g.T r = (0, 0) ∧ g.T (1, 0) = (1, 0) ∧
    ∀ i, trio r' (1, 0) (g.π i) = g.T (trio r (1, 0) i) := by
  rcases hr with rfl | rfl | rfl
  · exact ⟨halfTurn (2, 0) 0 1, (2, 0), Or.inl rfl, rfl, by decide, by decide, by decide⟩
  · exact ⟨spin2 (2, -1) (Equiv.swap 0 1), (2, -1), Or.inr (Or.inr rfl), rfl, by decide, by decide, by decide⟩
  · exact ⟨spin4 (1, 1) (Equiv.swap 0 1), (1, 1), Or.inr (Or.inl rfl), rfl, by decide, by decide, by decide⟩

section Straight
variable {P : Algo} {r x : Node} {R : Fin 3 → ZMod 6 → Prop} {cs col : Fin 3 → Fin (P.extra + 1)}

theorem straight_ne (hx : Goes P (-1, 0) (1, 0) Every cs 0 x) : x ≠ (1, 0) := by
  obtain ⟨f, -, hf⟩ := hx
  obtain ⟨d, hd⟩ := toward_next hf
  change x = (-1, 0) + dirVec d at hd
  rw [hd]; clear * -; revert d; decide

/-- If an end of the straight start has a free target, then the end on a far place `r` has none that leaves the
same two colours. -/
theorem far_blocked (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (hs : Runs P (-1, 0) (1, 0) Every cs) (hx : Goes P (-1, 0) (1, 0) Every cs 0 x) (x0 : x ≠ (0, 0))
    (hr : Far r) (h : Runs P r (1, 0) R col) (e1 : col 1 = cs 1) (e2 : col 2 = cs 2) (m1 : Many (R 1))
    (m2 : Many (R 2)) {y : Node} (hy : Goes P r (1, 0) R col 0 y) : y = (1, 0) := by
  by_contra y1
  have x1 := straight_ne hx
  have y0 : y ≠ (0, 0) := by
    obtain ⟨f, -, hf⟩ := hy
    obtain ⟨e, he⟩ := toward_next hf
    change y = r + dirVec e at he
    rw [he]; clear * - hr
    rcases hr with rfl | rfl | rfl <;> revert e <;> decide
  have := target hP hS (by decide) (far_trip hr) hs h e1 e2 (m1.mono fun _ h => ⟨trivial, h⟩)
    (m2.mono fun _ h => ⟨trivial, h⟩) hx hy x0 x1 y0 y1
  obtain ⟨f, -, hf⟩ := hx
  obtain ⟨d, hd⟩ := toward_next hf
  obtain ⟨f', -, hf'⟩ := hy
  obtain ⟨e, he⟩ := toward_next hf'
  change x = (-1, 0) + dirVec d at hd
  change y = r + dirVec e at he
  rw [hd, he] at this
  exact far_apart hr d e this.symm

/-- The same for the end on the origin. -/
theorem near_blocked (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (hs : Runs P (-1, 0) (1, 0) Every cs) (hx : Goes P (-1, 0) (1, 0) Every cs 0 x) (x0 : x ≠ (0, 0))
    (hr : Far r) (h : Runs P r (1, 0) R col) (e0 : col 0 = cs 1) (e2 : col 2 = cs 2) (m0 : Many (R 0))
    (m2 : Many (R 2)) {z : Node} (hz : Goes P r (1, 0) R col 1 z) : z = (1, 0) := by
  obtain ⟨g, r', hr', hπ, -, g1, hg⟩ := far_turn hr
  have M := h.move g (far_trip hr) (far_trip hr') hg
  have G := hz.move g (far_trip hr) (far_trip hr') hg
  have p0 : g.π.symm 1 = 0 := by rw [hπ]; rfl
  have p2 : g.π.symm 2 = 2 := by rw [hπ]; rfl
  rw [show g.π 1 = 0 by rw [hπ]; rfl] at G
  have sh : ∀ {S : ZMod 6 → Prop}, Many S → Many fun k => S (k - g.τ) := by
    rintro S ⟨a, b, d, ⟨n1, n2, n3⟩, s1, s2, s3⟩
    exact ⟨a + g.τ, b + g.τ, d + g.τ, ⟨fun h => n1 (add_right_cancel h), fun h => n2 (add_right_cancel h),
      fun h => n3 (add_right_cancel h)⟩, by simpa using s1, by simpa using s2, by simpa using s3⟩
  have := far_blocked hP hS hs hx x0 hr' M (by rw [p0]; exact e0) (by rw [p2]; exact e2)
    (by simp only [p0]; exact sh m0) (by simp only [p2]; exact sh m2) G
  exact g.inj (this.trans g1.symm)

/-- If the middle has the colour that the middle of the straight start had, and the end on the origin that of
its other end, then the end on `r` has one possible target, `(1,0) - x`. -/
theorem far_target (hP : OneSearches P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (hs : Runs P (-1, 0) (1, 0) Every cs) (hx : Goes P (-1, 0) (1, 0) Every cs 0 x) (x0 : x ≠ (0, 0))
    (hr : Far r) (h : Runs P r (1, 0) Every col) (e1 : col 2 = cs 1) (e2 : col 1 = cs 2) {y : Node}
    (hy : Goes P r (1, 0) Every col 0 y) (y0 : y ≠ (0, 0)) (y1 : y ≠ (1, 0)) : y = (1, 0) - x := by
  have ht' : Trip ((1, 0) - r) (0, 0) (1, 0) := by rcases hr with rfl | rfl | rfl <;> decide
  have hg : ∀ i, trio ((1, 0) - r) (1, 0) ((halfTurn (1, 0) 1 2).π i) =
      (halfTurn (1, 0) 1 2).T (trio r (1, 0) i) := by
    rcases hr with rfl | rfl | rfl <;> decide
  have key : (1, 0) - y = x := target hP hS (by decide) ht' hs (h.move _ (far_trip hr) ht' hg) e1 e2
    (many_all.mono fun _ _ => ⟨trivial, trivial⟩) (many_all.mono fun _ _ => ⟨trivial, trivial⟩) hx
    (hy.move _ (far_trip hr) ht' hg) x0 (straight_ne hx) (fun he => y1 (sub_eq_zero.1 he).symm)
    (fun he => y0 (sub_eq_self.1 he))
  rw [← key]; abel

end Straight

/-! ## The runs of the brief -/

section Named
variable {P : Algo} {r : Node} {c : Fin (P.extra + 1)}

theorem upd1 (c : Fin (P.extra + 1)) :
    Function.update (fun _ => 0 : Fin 3 → Fin (P.extra + 1)) 1 c = ![0, c, 0] := by
  funext j; fin_cases j <;> rfl

theorem upd0 (c : Fin (P.extra + 1)) :
    Function.update (![0, c, 0] : Fin 3 → Fin (P.extra + 1)) 0 c = ![c, c, 0] := by
  funext j; fin_cases j <;> rfl

theorem upd2 (c : Fin (P.extra + 1)) :
    Function.update (![0, c, 0] : Fin 3 → Fin (P.extra + 1)) 2 c = ![0, c, c] := by
  funext j; fin_cases j <;> rfl

theorem runs_one {q : Node} (R : Fin 3 → ZMod 6 → Prop) (hm : Marks P r q c) : Runs P r q R ![0, c, 0] := by
  rw [← upd1]
  refine Runs.start.mark fun ρ _ => ?_
  rw [← pose_start]; exact hm ρ

/-- Particle 0 takes `c` in the rotations of `A` only. -/
theorem runs_two {A : ZMod 6 → Prop} (hm : Marks P r (1, 0) c)
    (hm2 : ∀ ρ, A ρ → decision P Fresh.field (team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay)) :
    Runs P r (1, 0) ![A, fun _ => True, fun _ => True] ![c, c, 0] := by
  rw [← upd0]
  exact (runs_one _ hm).mark hm2

end Named

end TwoColourBothMarked

/-- **The end that has recoloured last stays**, in every rotation in which it took `c`: it does not see its own
colour, so it decides as before. No hypothesis on the straight start, on survivors or on solving; it contains
`twoColourSecondOpen_end_blocked`. Any number of colours. -/
theorem twoColourBothMarked_end_quiet (P : Algo) {c : Fin (P.extra + 1)} {r : Node}
    (hr : TwoColourBentOpen.Far r) {ρ : ZMod 6}
    (hm2 : decision P Fresh.field (TwoColourBentOpen.team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay)) :
    decision P Fresh.field (TwoColourSecondOpen.pose P r (1, 0) ![c, c, 0]) 0 ⟨ρ, false⟩ =
      (some c, .stay) := by
  open TwoColourBothMarked TwoColourBentOpen in
  rw [← upd0, own (far_trip hr)]
  exact hm2

/-- **The end on the origin enters no free node either**, if the straight start is opened by the middle (colour
`c`) and an end that enters a free node `x`. It is enough that particle 0 takes `c` in three rotations
(`A`). Any number of colours. -/
theorem twoColourBothMarked_origin_blocked (P : Algo) (hP : TwoColourSearching.OneSearches P)
    (hS : ∀ w : World, w.Admitted → Solves .exact P w) {c : Fin (P.extra + 1)} {x r : Node} {f : ZMod 6}
    (h3 : TwoColourBentOpen.Marks P (-1, 0) (1, 0) c)
    (hx : (decision P Fresh.field (TwoColourBentOpen.team P (-1, 0) (1, 0) c) 0 ⟨f, false⟩).2 = .toward x)
    (h0 : x ≠ (0, 0)) (hr : TwoColourBentOpen.Far r) (hm : TwoColourBentOpen.Marks P r (1, 0) c)
    {A : ZMod 6 → Prop} (hA : TwoColourBothMarked.Many A)
    (hm2 : ∀ ρ, A ρ →
      decision P Fresh.field (TwoColourBentOpen.team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay))
    (k : ZMod 6) (z : Node)
    (hz : (decision P Fresh.field (TwoColourSecondOpen.pose P r (1, 0) ![c, c, 0]) 1 ⟨k, false⟩).2 =
      .toward z) : z = (1, 0) := by
  open TwoColourBothMarked in
  exact near_blocked hP hS (runs_one Every h3) ⟨f, trivial, hx⟩ h0 hr (runs_two hm hm2) rfl rfl hA many_all
    ⟨k, trivial, hz⟩

/-- **The middle enters no free node, also if particle 0 takes `c` in three rotations only.** The theorem
`twoColourSecondOpen_mid_blocked` is the case of all six. Any number of colours. -/
theorem twoColourBothMarked_mid_blocked (P : Algo) (hP : TwoColourSearching.OneSearches P)
    (hS : ∀ w : World, w.Admitted → Solves .exact P w) {c : Fin (P.extra + 1)} {r : Node}
    (hr : TwoColourBentOpen.Far r) (hm : TwoColourBentOpen.Marks P r (1, 0) c)
    {A : ZMod 6 → Prop} (hA : TwoColourBothMarked.Many A)
    (hm2 : ∀ ρ, A ρ →
      decision P Fresh.field (TwoColourBentOpen.team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay))
    (k : ZMod 6) (y : Node)
    (hy : (decision P Fresh.field (TwoColourSecondOpen.pose P r (1, 0) ![c, c, 0]) 2 ⟨k, false⟩).2 =
      .toward y) : y = (0, 0) ∨ y = r := by
  open TwoColourBothMarked TwoColourBentOpen in
  have hA' : Many fun ρ => A (ρ - 3) := by
    obtain ⟨a, b, d, ⟨n1, n2, n3⟩, s1, s2, s3⟩ := hA
    exact ⟨a + 3, b + 3, d + 3, ⟨fun h => n1 (add_right_cancel h), fun h => n2 (add_right_cancel h),
      fun h => n3 (add_right_cancel h)⟩, by simpa using s1, by simpa using s2, by simpa using s3⟩
  exact equal_any hP hS (far_trip hr) (runs_two hm hm2) (i := 2) (j := 1) (k := 0) (by decide) (by decide)
    (by decide) rfl (hA'.mono fun _ h => ⟨trivial, h⟩) (hA.mono fun _ h => ⟨h, trivial⟩) ⟨k, trivial, hy⟩

/-- **After both ends have recoloured nobody enters a free node, and this is what is left.** The straight start
is opened by the middle (colour `c`) and an end that enters a free node. On the start `r, (0,0), (1,0)` both
ends take `c`, in every rotation. Then, in all six rotations, either the end on the origin takes another colour
or decides to expand toward the middle particle, or the middle particle takes another colour or decides to
expand toward one of the ends. Any number of colours. -/
theorem twoColourBothMarked_next (P : Algo) (hP : TwoColourSearching.OneSearches P)
    (hS : ∀ w : World, w.Admitted → Solves .exact P w) {c : Fin (P.extra + 1)} {x r : Node} {f : ZMod 6}
    (h3 : TwoColourBentOpen.Marks P (-1, 0) (1, 0) c)
    (hx : (decision P Fresh.field (TwoColourBentOpen.team P (-1, 0) (1, 0) c) 0 ⟨f, false⟩).2 = .toward x)
    (h0 : x ≠ (0, 0)) (hr : TwoColourBentOpen.Far r) (hm : TwoColourBentOpen.Marks P r (1, 0) c)
    (hm2 : ∀ ρ : ZMod 6,
      decision P Fresh.field (TwoColourBentOpen.team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay)) :
    (∀ ρ : ZMod 6,
      (∃ a, a ≠ c ∧ decision P Fresh.field (TwoColourSecondOpen.pose P r (1, 0) ![c, c, 0]) 1 ⟨ρ, false⟩ =
        (some a, .stay)) ∨
      (decision P Fresh.field (TwoColourSecondOpen.pose P r (1, 0) ![c, c, 0]) 1 ⟨ρ, false⟩).2 =
        .toward (1, 0)) ∨
    ∀ ρ : ZMod 6,
      (∃ a, a ≠ 0 ∧ decision P Fresh.field (TwoColourSecondOpen.pose P r (1, 0) ![c, c, 0]) 2 ⟨ρ, false⟩ =
        (some a, .stay)) ∨
      (decision P Fresh.field (TwoColourSecondOpen.pose P r (1, 0) ![c, c, 0]) 2 ⟨ρ, false⟩).2 =
        .toward (0, 0) ∨
      (decision P Fresh.field (TwoColourSecondOpen.pose P r (1, 0) ![c, c, 0]) 2 ⟨ρ, false⟩).2 = .toward r := by
  open TwoColourBothMarked TwoColourBentOpen in
  have hm2' : ∀ ρ, (fun _ => True : ZMod 6 → Prop) ρ → _ := fun ρ _ => hm2 ρ
  obtain ⟨m, h⟩ := some_acts hS (far_trip hr) (runs_two hm hm2')
  fin_cases m
  · exact absurd (twoColourBothMarked_end_quiet P hr (hm2 0)) (h 0 trivial).2
  · refine Or.inl fun ρ => ?_
    rcases acts_cases (h ρ trivial) with h | ⟨z, hz⟩
    · exact Or.inl h
    · right
      have := twoColourBothMarked_origin_blocked P hP hS h3 hx h0 hr hm many_all hm2' ρ z hz
      exact hz.trans (congrArg Silbot.Decision.toward this)
  · refine Or.inr fun ρ => ?_
    rcases acts_cases (h ρ trivial) with h | ⟨z, hz⟩
    · exact Or.inl h
    · right
      rcases twoColourBothMarked_mid_blocked P hP hS hr hm many_all hm2' ρ z hz with e | e
      · exact Or.inl (hz.trans (congrArg Silbot.Decision.toward e))
      · exact Or.inr (hz.trans (congrArg Silbot.Decision.toward e))

/-- **If particle 0 takes `c` in some rotations only**, after the end on the origin has. Particle 0 enters no
free node (`twoColourBentOpen_second`, #7429). So either in every rotation it takes a colour or decides to
expand toward the middle; or the middle particle acts next in every rotation, and then it takes a colour or
decides to expand. Any number of colours. -/
theorem twoColourBothMarked_some (P : Algo) (hP : TwoColourSearching.OneSearches P)
    (hS : ∀ w : World, w.Admitted → Solves .exact P w) {c : Fin (P.extra + 1)} {x r : Node} {f : ZMod 6}
    (h3 : TwoColourBentOpen.Marks P (-1, 0) (1, 0) c)
    (hx : (decision P Fresh.field (TwoColourBentOpen.team P (-1, 0) (1, 0) c) 0 ⟨f, false⟩).2 = .toward x)
    (h0 : x ≠ (0, 0)) (hr : TwoColourBentOpen.Far r) (hm : TwoColourBentOpen.Marks P r (1, 0) c) :
    (∀ ρ : ZMod 6,
      (∃ a, a ≠ 0 ∧
        decision P Fresh.field (TwoColourBentOpen.team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some a, .stay)) ∨
      (decision P Fresh.field (TwoColourBentOpen.team P r (1, 0) c) 0 ⟨ρ, false⟩).2 = .toward (1, 0)) ∨
    ∀ ρ : ZMod 6,
      (∃ a, a ≠ 0 ∧
        decision P Fresh.field (TwoColourBentOpen.team P r (1, 0) c) 2 ⟨ρ, false⟩ = (some a, .stay)) ∨
      ∃ y, (decision P Fresh.field (TwoColourBentOpen.team P r (1, 0) c) 2 ⟨ρ, false⟩).2 = .toward y := by
  open TwoColourBothMarked in
  obtain ⟨hb, h | h⟩ := twoColourBentOpen_second P hP hS h3 hx h0 hr hm
  · refine Or.inl fun ρ => ?_
    rcases acts_cases (h ρ) with h | ⟨z, hz⟩
    · exact Or.inl h
    · exact Or.inr (hz.trans (congrArg Silbot.Decision.toward (hb ρ z hz)))
  · exact Or.inr fun ρ => acts_cases (h ρ)

/-- **If the middle acts next and takes `c` too**, in every rotation, then the end on `r` enters no free node:
its survivors have the same colour. No hypothesis on the straight start. Any number of colours. -/
theorem twoColourBothMarked_middle_next (P : Algo) (hP : TwoColourSearching.OneSearches P)
    (hS : ∀ w : World, w.Admitted → Solves .exact P w) {c : Fin (P.extra + 1)} {r : Node}
    (hr : TwoColourBentOpen.Far r) (hm : TwoColourBentOpen.Marks P r (1, 0) c)
    (hm3 : ∀ ρ : ZMod 6,
      decision P Fresh.field (TwoColourBentOpen.team P r (1, 0) c) 2 ⟨ρ, false⟩ = (some c, .stay))
    (k : ZMod 6) (y : Node)
    (hy : (decision P Fresh.field (TwoColourSecondOpen.pose P r (1, 0) ![0, c, c]) 0 ⟨k, false⟩).2 =
      .toward y) : y = (0, 0) ∨ y = (1, 0) := by
  open TwoColourBothMarked TwoColourBentOpen in
  have h : Runs P r (1, 0) Every ![0, c, c] := by
    rw [← upd2]; exact (runs_one Every hm).mark fun ρ _ => hm3 ρ
  exact equal_any hP hS (far_trip hr) h (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide) rfl
    (many_all.mono fun _ _ => ⟨trivial, trivial⟩) (many_all.mono fun _ _ => ⟨trivial, trivial⟩)
    ⟨k, trivial, hy⟩

/-- **Two colours, after any further changes of colour.** The straight start is opened by the middle (colour 1)
and an end that enters the free node `x`. Let `col` be any colouring of the start `r, (0,0), (1,0)` that is
reached by changes of colour alone, in every rotation, in any order and number (`Runs`). Then
* the end on `r` enters a free node only if the middle has colour 1 and the end on the origin colour 0, and
  only the node `(1,0) - x`;
* the end on the origin does so only if the middle has colour 1 and the end on `r` has colour 0;
* the middle does so only if the two ends have different colours. -/
theorem twoColourBothMarked_list (P : Algo) (h2 : P.colours = 2) (hP : TwoColourSearching.OneSearches P)
    (hS : ∀ w : World, w.Admitted → Solves .exact P w) {x r : Node} {f : ZMod 6}
    (h3 : TwoColourBentOpen.Marks P (-1, 0) (1, 0) 1)
    (hx : (decision P Fresh.field (TwoColourBentOpen.team P (-1, 0) (1, 0) 1) 0 ⟨f, false⟩).2 = .toward x)
    (h0 : x ≠ (0, 0)) (hr : TwoColourBentOpen.Far r) {col : Fin 3 → Fin (P.extra + 1)}
    (h : TwoColourBothMarked.Runs P r (1, 0) TwoColourBothMarked.Every col) (k : ZMod 6) (y : Node) :
    ((decision P Fresh.field (TwoColourSecondOpen.pose P r (1, 0) col) 0 ⟨k, false⟩).2 = .toward y →
      y ≠ (0, 0) → y ≠ (1, 0) → col 1 = 0 ∧ col 2 = 1 ∧ y = (1, 0) - x) ∧
    ((decision P Fresh.field (TwoColourSecondOpen.pose P r (1, 0) col) 1 ⟨k, false⟩).2 = .toward y →
      y ≠ r → y ≠ (1, 0) → col 0 = 0 ∧ col 2 = 1) ∧
    ((decision P Fresh.field (TwoColourSecondOpen.pose P r (1, 0) col) 2 ⟨k, false⟩).2 = .toward y →
      y ≠ r → y ≠ (0, 0) → col 0 ≠ col 1) := by
  open TwoColourBothMarked TwoColourBentOpen in
  have hs := runs_one (P := P) Every h3
  have gx : Goes P (-1, 0) (1, 0) Every ![0, 1, 0] 0 x := ⟨f, trivial, hx⟩
  have ma : Many fun _ : ZMod 6 => True ∧ True := many_all.mono fun _ _ => ⟨trivial, trivial⟩
  have split : ∀ a b : Fin (P.extra + 1), a ≠ b → ¬ (a = 1 ∧ b = 0) → a = 0 ∧ b = 1 := by
    intro a b hab hn
    by_cases ha : a = 0
    · exact ⟨ha, two_one h2 fun hb => hab (ha.trans hb.symm)⟩
    · by_cases hb : b = 0
      · exact absurd ⟨two_one h2 ha, hb⟩ hn
      · exact absurd ((two_one h2 ha).trans (two_one h2 hb).symm) hab
  refine ⟨fun hy y0 y1 => ?_, fun hy y0 y1 => ?_, fun hy y0 y1 hc => ?_⟩
  · obtain ⟨e1, e2⟩ := split (col 1) (col 2)
      (fun hc => (equal_any hP hS (far_trip hr) h (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
        hc ma ma ⟨k, trivial, hy⟩).elim y0 y1)
      (fun hc => y1 (far_blocked hP hS hs gx h0 hr h hc.1 hc.2 many_all many_all ⟨k, trivial, hy⟩))
    exact ⟨e1, e2, far_target hP hS hs gx h0 hr h e2 e1 ⟨k, trivial, hy⟩ y0 y1⟩
  · exact split (col 0) (col 2)
      (fun hc => (equal_any hP hS (far_trip hr) h (i := 1) (j := 0) (k := 2) (by decide) (by decide) (by decide)
        hc ma ma ⟨k, trivial, hy⟩).elim y0 y1)
      (fun hc => y1 (near_blocked hP hS hs gx h0 hr h hc.1 hc.2 many_all many_all ⟨k, trivial, hy⟩))
  · exact (equal_any hP hS (far_trip hr) h (i := 2) (j := 0) (k := 1) (by decide) (by decide) (by decide)
      hc ma ma ⟨k, trivial, hy⟩).elim y0 y1

/-- **Failure form of `twoColourBothMarked_origin_blocked`.** -/
theorem twoColourBothMarked_origin_fails (P : Algo) (hP : TwoColourSearching.OneSearches P)
    {c : Fin (P.extra + 1)} {x r z : Node} {f k : ZMod 6}
    (h3 : TwoColourBentOpen.Marks P (-1, 0) (1, 0) c)
    (hx : (decision P Fresh.field (TwoColourBentOpen.team P (-1, 0) (1, 0) c) 0 ⟨f, false⟩).2 = .toward x)
    (h0 : x ≠ (0, 0)) (hr : TwoColourBentOpen.Far r) (hm : TwoColourBentOpen.Marks P r (1, 0) c)
    {A : ZMod 6 → Prop} (hA : TwoColourBothMarked.Many A)
    (hm2 : ∀ ρ, A ρ →
      decision P Fresh.field (TwoColourBentOpen.team P r (1, 0) c) 0 ⟨ρ, false⟩ = (some c, .stay))
    (hz : (decision P Fresh.field (TwoColourSecondOpen.pose P r (1, 0) ![c, c, 0]) 1 ⟨k, false⟩).2 =
      .toward z) (h1 : z ≠ (1, 0)) : ∃ w : World, w.Admitted ∧ ¬ Solves .exact P w := by
  by_contra hcon
  push Not at hcon
  exact h1 (twoColourBothMarked_origin_blocked P hP hcon h3 hx h0 hr hm hA hm2 k z hz)

namespace TwoColourBothMarked

open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourOpens TwoColourSearching
open TwoColourFixedTarget TwoColourBentOpen TwoColourSecondOpen

/-! ## A rule that passes all these tests on the start nodes -/

/-- On the bent start `(1,1), (0,0), (1,0)`: the end on the origin takes colour 1, then the other end does, then
the end on the origin goes back to colour 0, and then the middle enters a free node. On the straight start the
middle takes colour 1 and an end goes straight away. Everybody else stays. -/
def detourRule (v : View 2) : Option (Fin 2) × Silbot.Action :=
  if ∃ a, v.near a = .contracted 0 ∧ (v.near (a + 3) = .contracted 0 ∨ v.far a (a + 1) = .contracted 0 ∨
      v.far a (a + 5) = .contracted 1) then (some 1, .stay)
  else if ∃ a, v.near a = .contracted 0 ∧ v.far a (a + 1) = .contracted 1 then (some 0, .stay)
  else match dirs.find? fun a => decide (v.near a = .contracted 1 ∧
      (v.far a a = .contracted 0 ∨ v.near (a + 2) = .contracted 0)) with
    | some a => (none, .expand (a + 3))
    | none => (none, .stay)

/-- The algorithm with this rule and the output rule of `relay`. -/
abbrev detour : Algo := ⟨1, detourRule, relayOut⟩

theorem detour_settled : Settled detour := by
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
  · change resolve _ _ _ (detourRule _).2 = _
    unfold detourRule
    split_ifs
    · rfl
    · rfl
    · split
      · rename_i a ha
        have := List.find?_some ha
        simp only [decide_eq_true_eq] at this
        obtain ⟨h1, h2 | h2⟩ := this
        · exact (two (by decide) h1 h2).elim
        · exact (two (by decide) h1 h2).elim
      · rfl

theorem detour_marks : ∀ g : ZMod 6,
    decision detour Fresh.field (team detour (-1, 0) (1, 0) 0) 1 ⟨g, false⟩ = (some 1, .stay) ∧
    decision detour Fresh.field (team detour (1, 1) (1, 0) 0) 1 ⟨g, false⟩ = (some 1, .stay) ∧
    decision detour Fresh.field (team detour (1, 1) (1, 0) 1) 0 ⟨g, false⟩ = (some 1, .stay) ∧
    decision detour Fresh.field (pose detour (1, 1) (1, 0) ![1, 1, 0]) 1 ⟨g, false⟩ = (some 0, .stay) ∧
    (decision detour Fresh.field (team detour (-1, 0) (1, 0) 1) 0 ⟨g, false⟩).2 = .toward (-2, 0) ∧
    (decision detour Fresh.field (pose detour (1, 1) (1, 0) ![1, 0, 0]) 2 ⟨g, false⟩).2 = .toward (1, -1) := by
  decide +kernel

/-- **The case "both ends recolour" is not empty, and a further change of colour can lead out of it.**
`detour` has two colours, no survivor moves, it satisfies all hypotheses of `twoColourBothMarked_next` except
"`P` solves", and in every rotation the end on the origin then goes back to colour 0 and the middle enters the
free node `(1,-1)`, between ends of different colours. Nothing is claimed here about whether it solves. -/
theorem detour_passes : detour.colours = 2 ∧ OneSearches detour ∧ Marks detour (-1, 0) (1, 0) 1 ∧
    Marks detour (1, 1) (1, 0) 1 ∧ Runs detour (1, 1) (1, 0) Every ![1, 1, 0] ∧
    Runs detour (1, 1) (1, 0) Every ![1, 0, 0] ∧ Goes detour (1, 1) (1, 0) Every ![1, 0, 0] 2 (1, -1) := by
  have h1 : Marks detour (1, 1) (1, 0) 1 := fun g => (detour_marks g).2.1
  have h2 : Runs detour (1, 1) (1, 0) Every ![1, 1, 0] := by
    have := (runs_one Every h1).mark (m := 0) (c := 1) fun g _ => (detour_marks g).2.2.1
    rwa [upd0] at this
  refine ⟨rfl, settled_one detour_settled, fun g => (detour_marks g).1, h1, h2, ?_,
    ⟨0, trivial, (detour_marks 0).2.2.2.2.2⟩⟩
  have := h2.mark (m := 1) (c := 0) fun g _ => (detour_marks g).2.2.2.1
  have e : Function.update (![1, 1, 0] : Fin 3 → Fin (detour.extra + 1)) 1 0 = ![1, 0, 0] := by
    funext j; fin_cases j <;> rfl
  rwa [e] at this

end TwoColourBothMarked

end MobilityMatters.Survey.BlackHoleSearchAmoebots

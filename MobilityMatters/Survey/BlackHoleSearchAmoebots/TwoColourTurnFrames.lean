module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourTurnAbout

@[expose] public section

/-!
# Two colours and the exact goal: the turn of the ends, compared with a start along another axis

Hub task #7421 (continues #7415). Model: `ParticleModel.lean`, unchanged, with its declared restrictions
(three particles, no Δ start, "exact" means that every survivor names the black hole), and rotations fixed
for the run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages.
`Walks P` (`TwoColourExact.lean`): a particle that sees nobody and no boundary expands. A *push*: a particle
expands toward a node on which a living particle stands. `Shy` (`TwoColourTurnAbout.lean`): a reached state, with
the particles that have not looked yet and the nodes on which nobody has stood. `FirstMove` (`TwoColourFollow.lean`):
the first expansion of the middle particle, from the straight start along `d`; the ends are at `p` and `-p`.
`Takes P e σ q u`: the first look of an end in frame `σ`, at the straight start along `e`, gives it the colour `u`,
and it stays (`q = none`) or expands toward the middle particle (`q = some 0`).

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| Theorem 4 for walkers | `twoColourExact_left_walk` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| Theorem 4 for stayers | `twoColourExact_left_stay` (`TwoColourExact.lean`) | STATED ONLY; not treated here |
| not in the source: a configuration that looks like a start, the two others of the start colour: no step to a free node, except to their midpoint | `twoColourTurnFrames_start` | PROVED (CONDITIONAL: `Walks P`; `P` solves every admitted world; all three contracted on the nodes of an admitted start, two hops or more from the boundary). Every frame, every history, every number of colours |
| not in the source: the middle particle between two ends of equal colour `u` that have not left home: no step to a free node | `twoColourTurnFrames_home` | PROVED (CONDITIONAL: `Walks P`; `P` solves every admitted world; opposite frames of the ends, each contracted or expanded toward the middle particle; the middle particle does not see the boundary, `Clear A 0`; some run (`Shy`) reaches these ends while nobody has left the start nodes; in that run the middle particle has not looked or has the same frame) |
| not in the source: so the turn is impossible if the first look of an end, in some frame, leads to the same colour and shape | `twoColourTurnFrames_first` | PROVED (CONDITIONAL: `Walks P`; `P` solves every admitted world; nobody sees the boundary). Every number of colours |
| not in the source: item (2) of the task, what is left of case (1) of `twoColourFollow_left` | `twoColourTurnFrames_turn` | PROVED (CONDITIONAL: `Walks P`; `P` solves every admitted world; straight start; the ends have opposite frames). Every number of colours. The turn with contracted ends of the start colour is excluded |
| not in the source: the same for two colours and contracted ends | `twoColourTurnFrames_two` | PROVED (CONDITIONAL: as above; `P.colours = 2`): a rule whose end recolours in place at its first look, in one frame at least, does not make the turn |
| not in the source: the 60 degree turn is impossible for every two-colour walker | - | NOT PROVED and not refuted. Left: the ends have been recoloured, but no frame lets an end recolour in place at its first look; or the ends are expanded toward the middle particle |
| not in the source: item (3) of the task, pushes after all three have acted | - | NOT FORMALISED, except that `twoColourTurnFrames_start` holds at any time and in all frames |
| not in the source: cases (2) and (3) of `twoColourFollow_left` | - | NOT FORMALISED |

**No survey row is proved here**: `obligation_lb_DiLuna2026Proximity_exact_1` needs `thm4`. No walker that
solves every admitted world is known; if there is none, the theorems with this hypothesis are vacuous, as
Theorem 4 would have it.

## The argument

The particles are oblivious. When the ends have turned to `-dirVec e` and `dirVec e`, the middle particle sees what
it would see at a straight start along `e` with ends of the same colour. So compare the run with one from that
start, in which the middle particle has the same frame and the ends have any opposite frames. If in that run the
ends reach the colour `u` before anybody leaves home, the middle particle takes the same decision there. But there
the node is new, so the hole can be on it. The survivors are images of each other under the half-turn, so they name
the midpoint, which is not the hole. For `u` the start colour no run is needed. For the other colour one look of
both ends is enough, in any of the six frames.

This uses runs in different frames: the ends of the second run can have every pair of opposite frames, and the
middle particle sees the row in a direction that is turned by 60 or 120 degrees.

## The search (a guide, not a proof)

`fr.cpp` in ownscratch/lane3/7421, about 23 CPU-minutes. As `cegar2.cpp` of #7415: CaDiCaL chooses a two-colour table
of a walker, bounded runs in the open field give contradictions, and the decisions used are excluded. New: runs
are explored in the order of the number of decisions they use, so the clauses are short; and two survivors at rest
that have the same view must name the same relative node.
* All 108 straight starts up to a half-turn, single activations, at most 3000 states for each: a table is left, after
  3 seconds, if the turn is not demanded. With 20000 states, or with stale decisions, or with the bent start, or
  with the turn demanded: neither a table nor a contradiction in the time given (11 to 50 seconds for each case).
* The turn at once (the middle particle recolours, the ends hop next to it with the start colour, it follows onto a
  start node), ends in the frames `r` and `r + 3`, middle particle in frame `r`, one of the two sides: contradictory
  for each of the 6 frames and both start nodes. The core found has 2 clauses, of 2 decisions each, about ONE view,
  from one or two straight starts in other frames, for instance the frames (2,4,5). It is `twoColourTurnFrames_start`.
* The same with the ends recolouring first and the middle particle keeping its colour: contradictory in 5 of the 12
  cases within 6 seconds, undecided by the search in 7. `twoColourTurnFrames_first` excludes all 12.
* No set of starts was found that contradicts every turn. The hop of the ends alone was not contradictory within 4
  seconds for each of 60 cases.

Import closure: 52 files (budget 60).
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourPush
open TwoColourFollow TwoColourTurnAbout

namespace TwoColourTurnFrames

/-- **A particle does not know its own colour**, so its decision does not depend on it. -/
theorem decision_own (P : Algo) (A : Area) (S : Fin 3 → Silbot.Shape) {c c' : Fin 3 → Fin (P.extra + 1)}
    (a : Fin 3 → Bool) {i : Fin 3} (h : ∀ j, j ≠ i → c j = c' j) (o : LocalOrientation) :
    decision P A ⟨S, c, a⟩ i o = decision P A ⟨S, c', a⟩ i o := by
  have key : ∀ x, cell A (⟨S, c, a⟩ : Config (P.extra + 1)) (S i).head o x =
      cell A ⟨S, c', a⟩ (S i).head o x := by
    intro x
    unfold cell
    split_ifs with h1 h2
    any_goals exact rfl
    · have ha : (⟨S, c, a⟩ : Config (P.extra + 1)).at x = (⟨S, c', a⟩ : Config (P.extra + 1)).at x := rfl
      rw [ha]
      cases hf : (⟨S, c', a⟩ : Config (P.extra + 1)).at x with
      | none => rfl
      | some j =>
        have hj : j ≠ i := by
          rintro rfl
          have := List.find?_some hf
          simp only [Bool.and_eq_true, decide_eq_true_eq] at this
          exact h2 this.2.symm
        simp only [h j hj]
  have hl : look A (⟨S, c, a⟩ : Config (P.extra + 1)) i o = look A ⟨S, c', a⟩ i o := by
    simp only [look, key]
  simp only [decision, hl]

/-- The same for the middle particle. -/
theorem mid_own (P : Algo) (A : Area) (p : Node) (t : Option Node) (u m m' : Fin (P.extra + 1))
    (o : LocalOrientation) : decision P A (bal p t u m) 1 o = decision P A (bal p t u m') 1 o := by
  refine decision_own P A _ _ (fun j hj => ?_) o
  obtain rfl | rfl | rfl := TwoColourTurn.three j
  · rfl
  · exact absurd rfl hj
  · rfl

section Runs
variable {P : Algo} {w : World} {o : Fin 3 → LocalOrientation} {J : Fin 3 → Prop} {F : Node → Prop}

/-- Nobody has left the start nodes of the row along `d`. -/
def Out (d : ZMod 6) (y : Node) : Prop := ∀ i, line d i ≠ y

/-- What end 0 does as its first look, when the middle particle and the other end are as at the start: it takes
the colour `u` and keeps its node, and expands toward the middle particle if `t` is not `none`. -/
def Takes (P : Algo) (d ρ : ZMod 6) (t : Option Node) (u : Fin (P.extra + 1)) : Prop :=
  (decision P Fresh.field (bal (-dirVec d) none 0 0) 0 ⟨ρ, false⟩).1.getD 0 = u ∧
    (decision P Fresh.field (bal (-dirVec d) none 0 0) 0 ⟨ρ, false⟩).2 = t.elim .stay .toward

theorem kept_colour {s : State (P.extra + 1)} {a : Silbot.Event (Fin 3)} {j : Fin 3} (h : a ≠ .move j) :
    (stepS P w o s a).cfg.colour j = s.cfg.colour j := by
  cases a with
  | idle => rfl
  | look i => simp only [stepS]; split_ifs <;> rfl
  | move i =>
    have hi : j ≠ i := fun he => h (by rw [he])
    simp only [stepS]
    split_ifs
    · cases s.pending i with
      | none => rfl
      | some x => simp only [actS, Function.update_of_ne hi]
    · rfl

theorem ends_colour {A : Area} {b : Node} {st : Fin 3 → Node} (p : Node) (t : Option Node)
    (u m : Fin (P.extra + 1)) :
    (ends P ⟨A, b, st⟩ o ⟨bal p t u m, fun _ => none⟩).cfg.colour 0 =
      (decision P A (bal p t u m) 0 (o 0)).1.getD u := by
  unfold ends
  rw [kept_colour (by decide), look_at rfl rfl rfl, look_at rfl rfl rfl,
    move_at (a := decision P A (bal p t u m) 0 (o 0)) rfl rfl rfl]
  simp only [Function.update_self]
  rfl

end Runs

end TwoColourTurnFrames

open TwoColourTurnFrames

/-- **A configuration that looks like a start.** Let `P` be a walker that solves every admitted world, with any
number of colours. At any time of any run, let all three be contracted on the nodes of an admitted start, away from
the boundary, the two others `i` and `j` of the start colour. Then `k`, whatever its frame and its colour, does not
go to a free node, except to the midpoint of `i` and `j`. -/
theorem twoColourTurnFrames_start (P : Algo) (hW : Walks P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    {w : World} (hw : w.Admitted) (hc : ∀ i, Clear w.area (w.start i)) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) {c : Fin 3 → Fin (P.extra + 1)} (ci : c i = 0) (cj : c j = 0) (ρ : ZMod 6) {y : Node}
    (hd : (decision P w.area ⟨fun x => ⟨w.start x, none⟩, c, fun _ => true⟩ k ⟨ρ, false⟩).2 = .toward y)
    (hy : ∀ x, w.start x ≠ y) : y + y = w.start i + w.start j := by
  let o : Fin 3 → LocalOrientation := Function.update (fun _ => ⟨ρ, false⟩) j ⟨ρ + 3, false⟩
  have ho : CommonChirality o := fun x => by
    by_cases hx : x = j
    · rw [hx]; simp only [o, Function.update_self]
    · simp only [o, Function.update_of_ne hx]
  have sh : Shy P w o (fun _ => False) (fun z => z = y) (initial P w) := .start fun x => ⟨hc x, hy x⟩
  have ok : o k = ⟨ρ, false⟩ := Function.update_of_ne hjk.symm _ _
  have three : ∀ x, x ≠ k → x = i ∨ x = j := by
    clear * - hij hik hjk
    revert i j k; decide
  have hd' : (decision P w.area (initial P w).cfg k (o k)).2 = .toward y := by
    rw [ok, ← hd]
    refine congrArg Prod.snd (decision_own P w.area _ _ (fun x hx => ?_) _)
    rcases three x hx with rfl | rfl
    · exact ci.symm
    · exact cj.symm
  exact (twoColourTurnAbout_hop P hW hS hw ho sh hij hik hjk
    (Or.inr (by simp only [o, Function.update_self, Function.update_of_ne hij])) (fun h => h) (fun _ => rfl)
    (fun _ => rfl) rfl rfl rfl hd' rfl).resolve_left fun h => h rfl

/-- **The middle particle between two ends that have not left home.** Let `P` be a walker that solves every admitted
world, with any number of colours. In some run from the straight start along `d`, with opposite frames of the ends,
the ends are on their start nodes, both contracted or both expanded toward the middle particle, both of colour `u`,
and nobody has left the start nodes. The middle particle has not looked, or `ρ` is its rotation. Then in the frame
`ρ` the middle particle never goes to a free node when it sees this configuration, whatever happened before. -/
theorem twoColourTurnFrames_home (P : Algo) (hW : Walks P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    {d : ZMod 6} {w : World} (hst : w.start = line d) {o : Fin 3 → LocalOrientation}
    (ho : CommonChirality o) (hopp : (o 2).rot = (o 0).rot + 3) {J : Fin 3 → Prop} {t : Option Node}
    {u m : Fin (P.extra + 1)} (h : Shy P w o J (Out d) ⟨bal (-dirVec d) t u m, fun _ => none⟩)
    (ht : t = none ∨ t = some 0) {ρ : ZMod 6} (hρ : J 1 ∨ ρ = (o 1).rot) {A : Area} (hA : Clear A 0)
    {m' : Fin (P.extra + 1)} {x : Node}
    (hd : (decision P A (bal (-dirVec d) t u m') 1 ⟨ρ, false⟩).2 = .toward x) :
    x = -dirVec d ∨ x = dirVec d := by
  by_contra push
  obtain ⟨x1, x2⟩ := not_or.1 push
  have x2 : x ≠ - -dirVec d := by rwa [neg_neg]
  obtain ⟨f, hx⟩ := toward_next hd
  have hx : x = dirVec f := hx.trans (zero_add _)
  have x0 : x ≠ 0 := by rw [hx]; exact Fresh.dirVec_ne f
  have bx : Fresh.Box 1 x := by rw [hx]; exact dirVec_box f
  have off : Out d x := by
    intro i
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact Ne.symm x1
    · exact x0.symm
    · exact fun h => x2 (by rw [neg_neg]; exact h.symm)
  have hf : Fit (-dirVec d) t := ⟨neg_ne_zero.2 (Fresh.dirVec_ne d), fun y hy => by
    rcases ht with rfl | rfl
    · exact nomatch hy
    · obtain rfl := Option.some.inj hy
      exact ⟨d, by simp⟩⟩
  obtain ⟨R0, hR⟩ := out_bound P
  obtain ⟨N, -, -, hm⟩ := h.moves
  let R := R0 + N
  let o' : Fin 3 → LocalOrientation := Function.update o 1 ⟨ρ, false⟩
  have o0 : o' 0 = o 0 := Function.update_of_ne (by decide) _ _
  have o1 : o' 1 = ⟨ρ, false⟩ := Function.update_self _ _ _
  have o2 : o' 2 = o 2 := Function.update_of_ne (by decide) _ _
  have ho' : CommonChirality o' := fun i => by
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · rw [o0]; exact ho 0
    · rw [o1]
    · rw [o2]; exact ho 2
  have hopp' : (o' 2).rot = (o' 0).rot + 3 := by rw [o0, o2]; exact hopp
  have ag : ∀ i, ¬ J i → o' i = o i := by
    intro i hi
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact o0
    · rw [o1, hρ.resolve_left hi]; exact (oriented (ho 1)).symm
    · exact o2
  have hw' : (⟨wide R, x, line d⟩ : World).Admitted := wide_admitted R d (bx.mono (by norm_num)) off
  have hr := hm (wide R) x o' ag (fun y hy v hv => wide_has (by
    simp only [Fresh.Box, Prod.fst_add, Prod.snd_add] at hy hv ⊢
    simp only [R]
    push_cast
    omega)) (Or.inr ⟨fun _ => rfl, Or.inl off⟩)
  rw [hst] at hr
  have hd' : (decision P (wide R) (bal (-dirVec d) t u m) 1 (o' 1)).2 = .toward x := by
    rw [o1, mid_own P _ _ _ _ m m', ← hd]
    exact congrArg Prod.snd (decision_clear P (wide_clear (by simp [Fresh.Box, bal])) hA _)
  obtain ⟨-, k, hr⟩ := mid_dies (st := line d) hf hd' x1 x2 hr
  obtain ⟨r, T, hr, hor, hT⟩ := (reached_iff ho').1 hr
  have far : ∀ y, Fresh.Box (R0 + 2 : ℕ) (y - x) → (wide R).Has y := by
    intro y hy
    apply wide_has
    simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub] at hy bx ⊢
    simp only [R]
    push_cast at hy ⊢
    omega
  have key := twin_hole (g := halfTurn 0 0 2) (w := ⟨wide R, x, line d⟩) (w' := ⟨wide R, x, line d⟩) hW hR
    far far hw'.distinct hw'.distinct (hS _ hw') (hS _ hw') (wide_turn R) hr hr (t := T) (t' := T) (k := 1)
    (by rw [hT]; rfl) ?_ ?_
  · change x = 0 - x at key
    rw [zero_sub] at key
    exact ne_neg x0 key
  · rw [hT]
    refine ⟨fun i => ?_, fun i _ => rfl⟩
    have hb := bal_twin (p := -dirVec d) (t := t) u m i
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · exact hb
    · exact ⟨rfl, fun h => nomatch h⟩
    · exact hb
  · intro i hi
    rw [hor]
    obtain rfl | rfl | rfl := TwoColourTurn.three i
    · change o' 2 = _
      rw [oriented (ho' 2), hopp']; rfl
    · exact absurd rfl hi
    · change o' 0 = ⟨(o' 2).rot + 3, false⟩
      rw [oriented (ho' 0), hopp']
      congr 1
      generalize (o' 0).rot = z
      revert z; decide

/-- **The first look of the ends forbids the turn.** Let `P` be a walker that solves every admitted world, with any
number of colours. The middle particle, in some frame and with some history, sees the ends on `-dirVec d` and
`dirVec d`, both of colour `u`, contracted (`t = none`) or expanded toward it (`t = some 0`), and goes to a free
node. Then in no frame `σ` does the first look of an end of the straight start along `d` lead to this colour and
this shape. -/
theorem twoColourTurnFrames_first (P : Algo) (hW : Walks P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    {d ρ : ZMod 6} {t : Option Node} (ht : t = none ∨ t = some 0) {u m : Fin (P.extra + 1)} {A : Area}
    (hA : Clear A 0) {x : Node} (hd : (decision P A (bal (-dirVec d) t u m) 1 ⟨ρ, false⟩).2 = .toward x)
    (h1 : x ≠ -dirVec d) (h2 : x ≠ dirVec d) (σ : ZMod 6) : ¬ Takes P d σ t u := by
  rintro ⟨hc, hm⟩
  let o : Fin 3 → LocalOrientation := ![⟨σ, false⟩, ⟨0, false⟩, ⟨σ + 3, false⟩]
  have ho : CommonChirality o := fun i => by obtain rfl | rfl | rfl := TwoColourTurn.three i <;> rfl
  have hf : Fit (-dirVec d) (none : Option Node) := ⟨neg_ne_zero.2 (Fresh.dirVec_ne d), nofun⟩
  have h0 : initial P (ground 0 d) = ⟨bal (-dirVec d) none 0 0, fun _ => none⟩ := initial_bal P _ _ d
  have clr : ∀ i, Clear (wide 0) (line d i) := fun i => wide_clear ((line_box d i).mono (by norm_num))
  have dec : decision P (wide 0) (bal (-dirVec d) none 0 0) 0 (o 0) =
      decision P Fresh.field (bal (-dirVec d) none 0 0) 0 ⟨σ, false⟩ :=
    decision_clear P (clr 0) (fun v hv => by
      have := line_box d 0
      change Fresh.Box 1 (-dirVec d) at this
      change Fresh.field.Has (-dirVec d + v)
      simp only [Fresh.Box] at this hv
      simp only [Area.Has, Fresh.field, Prod.fst_add, Prod.snd_add]
      omega) _
  -- the state after the ends have looked and moved together
  obtain ⟨p1, t1, u1, -, e1, hr⟩ := ends_round (P := P) (wide_turn 0) ho rfl hf 0 0
  obtain rfl : p1 = -dirVec d := e1.elim id fun h => nomatch h
  have he : ends P (ground 0 d) o (initial P (ground 0 d)) = ⟨bal (-dirVec d) t1 u1 0, fun _ => none⟩ := by
    rw [h0]; exact hr (line d) (0, 5) (line_ne d _ rfl).1 (line_ne d _ rfl).2
  have e2 : (⟨-dirVec d, t1⟩ : Silbot.Shape) = mvS (bal (-dirVec d) none (0 : Fin (P.extra + 1)) 0) 0
      (decision P (wide 0) (bal (-dirVec d) none 0 0) 0 (o 0)).2 := by
    rw [← ends_zero (P := P) (o := o) (A := wide 0) (b := (0, 5)) (st := line d)]
    exact (congrArg (fun s : State (P.extra + 1) => s.cfg.shape 0) ((congrArg _ h0.symm).trans he)).symm
  have e3 : u1 = (decision P (wide 0) (bal (-dirVec d) none 0 0) 0 (o 0)).1.getD 0 := by
    rw [← ends_colour (P := P) (o := o) (A := wide 0) (b := (0, 5)) (st := line d)]
    exact (congrArg (fun s : State (P.extra + 1) => s.cfg.colour 0) ((congrArg _ h0.symm).trans he)).symm
  rw [dec] at e2 e3
  obtain rfl : u1 = u := e3.trans hc
  obtain rfl : t1 = t := by
    rw [hm] at e2
    rcases ht with rfl | rfl
    · exact congrArg (fun S : Silbot.Shape => S.tail) (e2.trans (mv_stay (p := -dirVec d) rfl))
    · refine congrArg (fun S : Silbot.Shape => S.tail) (e2.trans (mv_go (p := -dirVec d) rfl ⟨d, by simp⟩ ?_ ?_)) <;>
      · intro j _ h
        obtain rfl | rfl | rfl := TwoColourTurn.three j <;> exact nomatch h.2
  -- the middle particle has not looked
  have c0 : Home d (initial P (ground 0 d)) := by rw [h0]; exact bal_home _ _ _ _
  have c4 : Home d (ends P (ground 0 d) o (initial P (ground 0 d))) := by rw [he]; exact bal_home _ _ _ _
  obtain ⟨c1, c2, c3⟩ := ends_home c0 c4
  have safe : ∀ {s : State (P.extra + 1)}, Home d s → ∀ i, Clear (ground 0 d).area (s.cfg.shape i).head ∧
      ¬ Out d (s.cfg.shape i).head := fun h i => by rw [h i]; exact ⟨clr i, fun h => h i rfl⟩
  have s0 : Shy P (ground 0 d) o (· = 1) (Out d) (initial P (ground 0 d)) := .start (safe c0)
  obtain ⟨l1, l2, l3, l4, -⟩ := ends_legal (P := P) (w := ground 0 d) (o := o) (s := initial P (ground 0 d)) fun _ _ => rfl
  have s4 : Shy P (ground 0 d) o (· = 1) (Out d) (ends P (ground 0 d) o (initial P (ground 0 d))) :=
    (((s0.step (a := .look 0) l1 (by rintro i rfl; decide) (safe c1)).step (a := .look 2) l2
      (by rintro i rfl; decide) (safe c2)).step (a := .move 0) l3 (by simp) (safe c3)).step (a := .move 2) l4
      (by simp) (safe c4)
  rw [he] at s4
  exact (twoColourTurnFrames_home P hW hS rfl ho rfl s4 ht (Or.inl rfl) hA hd).elim h1 h2

/-- **What is left of the 60 degree turn.** Let `P` be a walker that solves every admitted world, with any number of
colours. Take a straight start along `d` whose ends have opposite frames. In some admissible run the middle
particle expands; when it does so first, the ends are at `p` and `-p`, both of colour `u` and contracted (`q = none`)
or expanded, it goes to `x`, and one of these holds:
* it is a push;
* the ends are not next to the middle particle;
* the ends are on `-dirVec e` and `dirVec e`. Then in no frame `σ` does the first look of an end, at the straight
  start along `e`, lead to the colour `u` and the tail `q`. If the ends are contracted, `u` is not the start colour,
  so both have been recoloured. -/
theorem twoColourTurnFrames_turn (P : Algo) (hW : Walks P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (d : ZMod 6) {o : Fin 3 → LocalOrientation} (ho : CommonChirality o) (hopp : (o 2).rot = (o 0).rot + 3) :
    ∃ w r t p x q u m, FirstMove P d o w r t p x ∧ states P w r t = ⟨bal p q u m, fun _ => none⟩ ∧
      (q = none ∨ q = some 0) ∧ ((x = p ∨ x = -p) ∨ (¬ ∃ e, p = dirVec e) ∨
        ∃ e, p = -dirVec e ∧ (q = none → u ≠ 0) ∧ ∀ σ, ¬ Takes P e σ q u) := by
  have adm : ∀ b, b = ((0, 5) : Node) ∨ b = (0, 6) → (⟨wide 0, b, line d⟩ : World).Admitted := by
    intro b hb
    refine wide_admitted 0 d (by rcases hb with rfl | rfl <;> norm_num [Fresh.Box]) fun i he => ?_
    have := line_box d i
    rw [he] at this
    rcases hb with rfl | rfl <;> norm_num [Fresh.Box] at this
  obtain ⟨n, p, t, u, m, x, hf, ht, hp, hgo, hcalm, hd⟩ := first_expansion hW ho hopp 0 d fun b hb => hS _ (adm b hb)
  have hst : ∀ v, states P (ground 0 d) ⟨sched P (ground 0 d) o, o⟩ v = play P o 0 d v := states_go _
  have hT := (hst (10 * n + 8)).trans hgo
  have F : FirstMove P d o (ground 0 d) ⟨sched P (ground 0 d) o, o⟩ (10 * n + 8) p x := by
    refine ⟨adm _ (Or.inl rfl), rfl, sched_plays.admissible ho, rfl, sched_at n 8 (by omega), fun i => ?_,
      fun v hv => ?_, ?_, ?_, ?_, hf.ne, ?_⟩
    · rw [hT]; exact ⟨rfl, rfl⟩
    · rw [hst]; exact (hcalm v hv).1
    · rintro y ⟨v, hv, j, rfl⟩
      rw [hst]; exact (hcalm v hv).2 j
    · rw [hT]; rfl
    · rw [hT]; rfl
    · rw [hT]; exact hd
  refine ⟨_, _, _, p, x, t, u, m, F, hT, ht, ?_⟩
  by_cases push : x = p ∨ x = -p
  · exact Or.inl push
  by_cases ring : ∃ e, p = dirVec e
  swap
  · exact Or.inr (Or.inl ring)
  obtain ⟨e', he'⟩ := ring
  obtain ⟨e, rfl⟩ : ∃ e, p = -dirVec e := ⟨e' + 3, by rw [dirVec_add_three, neg_neg]; exact he'⟩
  obtain ⟨x1, x2⟩ := not_or.1 push
  rw [neg_neg] at x2
  have c0 : Clear (wide 0) 0 := wide_clear (by simp [Fresh.Box])
  rw [oriented (ho 1)] at hd
  refine Or.inr (Or.inr ⟨e, rfl, ?_, twoColourTurnFrames_first P hW hS ht c0 hd x1 x2⟩)
  rintro rfl rfl
  -- the ends have the start colour: this is a straight start along `e`
  have sh : Shy P (ground 0 e) o (· = 1) (Out e) (initial P (ground 0 e)) := .start fun i =>
    ⟨wide_clear ((line_box e i).mono (by norm_num)), fun h => h i rfl⟩
  rw [show initial P (ground 0 e) = _ from initial_bal P _ _ e] at sh
  exact (twoColourTurnFrames_home P hW hS rfl ho hopp sh (Or.inl rfl) (Or.inl rfl) c0
    hd).elim x1 x2

/-- **The turn with two colours.** As in `twoColourTurnFrames_turn`, for two colours and with the ends contracted.
If the first expansion of the middle particle is not a push and the ends are next to it, on `-dirVec e` and
`dirVec e`, then both ends have been recoloured, and at the straight start along `e` an end that decides to stay
at its first look keeps the start colour, in every frame. So a rule whose end recolours in place there, in one
frame at least, does not make this turn. -/
theorem twoColourTurnFrames_two (P : Algo) (h2 : P.colours = 2) (hW : Walks P)
    (hS : ∀ w : World, w.Admitted → Solves .exact P w) (d : ZMod 6) {o : Fin 3 → LocalOrientation}
    (ho : CommonChirality o) (hopp : (o 2).rot = (o 0).rot + 3) :
    ∃ w r t p x q u m, FirstMove P d o w r t p x ∧ states P w r t = ⟨bal p q u m, fun _ => none⟩ ∧
      ((x = p ∨ x = -p) ∨ (¬ ∃ e, p = dirVec e) ∨ q = some 0 ∨
        ∃ e, p = -dirVec e ∧ q = none ∧ u ≠ 0 ∧ ∀ σ : ZMod 6,
          (decision P Fresh.field (bal (-dirVec e) none 0 0) 0 ⟨σ, false⟩).2 = .stay →
          (decision P Fresh.field (bal (-dirVec e) none 0 0) 0 ⟨σ, false⟩).1.getD 0 = 0) := by
  obtain ⟨w, r, t, p, x, q, u, m, F, hs, hq, h⟩ := twoColourTurnFrames_turn P hW hS d ho hopp
  refine ⟨w, r, t, p, x, q, u, m, F, hs, ?_⟩
  rcases h with h | h | ⟨e, he, hu, hT⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  rcases hq with rfl | rfl
  swap
  · exact Or.inr (Or.inr (Or.inl rfl))
  refine Or.inr (Or.inr (Or.inr ⟨e, he, rfl, hu rfl, fun σ hstay => ?_⟩))
  by_contra hc
  have two : ∀ n : ℕ, n + 1 = 2 → ∀ x y : Fin (n + 1), x ≠ 0 → y ≠ 0 → x = y := by
    intro n hn x y hx hy
    have := Fin.val_ne_of_ne hx
    have := Fin.val_ne_of_ne hy
    simp only [Fin.val_zero] at *
    ext
    omega
  exact hT σ ⟨two P.extra h2 _ _ hc (hu rfl), hstay⟩

end MobilityMatters.Survey.BlackHoleSearchAmoebots

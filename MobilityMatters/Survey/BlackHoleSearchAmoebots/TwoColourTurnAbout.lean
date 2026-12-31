module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourFollow

@[expose] public section

/-!
# Two colours and the exact goal: a particle that has not acted yet, pushes, and the turn of the ends

Hub task #7415 (continues #7412). Model: `ParticleModel.lean`, unchanged, with its declared restrictions
(three particles, no Δ start, "exact" means that every survivor names the black hole), and rotations fixed
for the run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages.
`Walks P` (`TwoColourExact.lean`): a particle that sees nobody and no boundary expands. `Near u y`: `y` is at most
two hops from `u`. A *push*: a particle expands toward a node on which a living particle stands.
`Shy P w o J F s`: the state `s` is reached in the world `w` with frames `o`, no particle of `J` has looked yet,
everybody has always been two hops or more away from the boundary, and nobody has stood on a node of `F`.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| Theorem 4 for walkers | `twoColourExact_left_walk` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| Theorem 4 for stayers | `twoColourExact_left_stay` (`TwoColourExact.lean`) | STATED ONLY; not treated here |
| not in the source: contracted survivors of equal colour, one of which has not looked or has the frame opposite to the other: the hole is the midpoint | `twoColourTurnAbout_apart` | PROVED (CONDITIONAL: `Walks P`; `P` solves every admitted world; `Shy`; the two survivors have no decision pending). Every start, every run, every number of colours |
| not in the source: `j` has not looked, `k` has died: the other survivor has lost the start colour, or the hole is the midpoint | `twoColourTurnAbout_colour` | PROVED (CONDITIONAL: as above, for the survivor that has acted) |
| not in the source: `j` has not looked, `k` has died: the state and the frame of the other survivor determine the hole, across runs and areas | `twoColourTurnAbout_same` | PROVED (CONDITIONAL: `Walks P`; `P` solves every admitted world; `Shy` in both worlds; the same start node of `j`) |
| not in the source: so with two colours there is one hole, midpoints apart, for each place of the other survivor | `twoColourTurnAbout_one` | PROVED (CONDITIONAL: as above, so the same start node of `j`; two colours; the other survivor has the same frame in both worlds and is contracted with no decision pending) |
| not in the source: a particle that has not looked has another one within two hops | `twoColourTurnAbout_sight` | PROVED (CONDITIONAL: `Walks P`; `P` solves every admitted world; `Shy`; all alive; no decision pending). Every start, every number of colours |
| not in the source: a hop to a new node needs different colours of the two others | `twoColourTurnAbout_hop` | PROVED (CONDITIONAL: as above; all contracted; the particle that hops is not in `J`; one of the two others has not looked, or their frames are opposite) |
| not in the source: item (2) of the task, pushes while the other end has not acted | `twoColourTurnAbout_push` | PROVED (CONDITIONAL: as in `_sight`; `i` and `k` contracted; `k` is not in `J`). The hypotheses do not say that `k` was pushed; they cover it |
| not in the source: item (1) of the task, before the ends leave their start nodes somebody has recoloured | `twoColourTurnAbout_turn` | PROVED (CONDITIONAL: `Walks P`; `P` solves every admitted world; straight start; the ends have opposite frames; the middle particle has the frame of end 0). Every number of colours |
| not in the source: case (1) of `twoColourFollow_left`, the 60 degree turn, is impossible | - | NOT PROVED and not refuted |
| not in the source: pushes after all three particles have acted | - | NOT FORMALISED, except `twoColourTurnAbout_apart` and `_hop` for opposite frames |
| not in the source: cases (2) and (3) of `twoColourFollow_left` (item (3) of the task) | - | NOT FORMALISED |

**No survey row is proved here**: `obligation_lb_DiLuna2026Proximity_exact_1` needs `thm4`. No walker that
solves every admitted world is known; if there is none, the theorems with this hypothesis are vacuous, as
Theorem 4 would have it.

## A particle that has not acted

Its frame has had no influence on the run, so the scheduler can still choose it, and its colour is the start
colour. `Shy.moves` carries a state to every large area, to every frame of the particles that have not looked,
and, while all are alive, to every hole on which nobody has stood. So no condition on the area is left in the
theorems. There are two uses.
* *Colours.* Suppose `k` dies, and `j` has not looked. Turn `j` opposite to `i`. If `i` has the start colour too,
  the hole is the midpoint (`twoColourExact_walker_mirror`). So `i` has been recoloured, and with two colours its
  colour is then known; so its place and its frame name the hole.
* *Sight.* Suppose both others are more than two hops from `j`. Each of them is near at most one of the three ways
  from `j` in the directions 0, 2 and 4 (`free_way`). So one way is free; turn `j` so that it walks there. It meets
  two nodes that nobody has visited, against `twoColourFollow_lone`.

For a push this says the following, as long as the end that was not pushed has not acted. The pushed end enters a
new node only when the middle particle has been recoloured, whatever happened in between (the pushed end may have
recoloured or pushed back). For two colours it enters at most one new node, midpoints apart, for each place of the
middle particle. And the middle particle and the pushed end cannot both go out of sight of the other end.

## The turn of the ends

In the run of `twoColourFollow_first` the ends leave their start nodes together. At the first such hop the
survivors would be the middle particle and the other end, in opposite frames if the middle particle has the frame
of end 0. So their colours differ (`twoColourTurnAbout_turn`). The start colours are equal, so a recolouring comes
first. If the ends never leave, the first expansion of the middle particle is a push.

## The search (a guide, not a proof)

`cegar.cpp` and `cegar2.cpp` in ownscratch/lane2/7415, about 13 CPU-minutes: CaDiCaL chooses a rule table with two
colours, a bounded exploration of the runs in the open field finds a contradiction (two holes with the same
survivors, a second death, a survivor that leaves, a loop without new nodes), and the decisions used are excluded.
Events are single activations and at most one stale decision.
* Runs from the straight start in one set of frames of the ends, both opposite pairs for the middle particle: for
  each of the 6 frames a table is left, within the bounds, in which the middle particle first follows onto a
  visited node with the ends on the ring (case (1)), and one in which the ends enter a second new node each while
  the middle particle stays. So the exclusion of case (1), if it is true, seems to need runs in several frames.
* All frames, without and with the bent start, for 3 of the 6 frames of the ends: no table and no contradiction
  within 45 seconds for each case. Without these two demands: the same after 60 seconds.

Import closure: 51 files (budget 60).
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourPush
open TwoColourFollow

namespace TwoColourTurnAbout

/-! ## Runs in which some particles have not acted yet -/

/-- `s` is reached in the world `w` such that no particle of `J` has looked, everybody has always been two hops
away from the boundary or more, and nobody has ever stood on a node of `F`. -/
inductive Shy (P : Algo) (w : World) (o : Fin 3 → LocalOrientation) (J : Fin 3 → Prop) (F : Node → Prop) :
    State (P.extra + 1) → Prop
  | start : (∀ i, Clear w.area (w.start i) ∧ ¬ F (w.start i)) → Shy P w o J F (initial P w)
  | step {s : State (P.extra + 1)} {a : Silbot.Event (Fin 3)} : Shy P w o J F s → Legal s a →
      (∀ i, J i → a ≠ .look i) →
      (∀ i, Clear w.area ((stepS P w o s a).cfg.shape i).head ∧ ¬ F ((stepS P w o s a).cfg.shape i).head) →
      Shy P w o J F (stepS P w o s a)

section Runs
variable {P : Algo} {w : World} {o : Fin 3 → LocalOrientation} {J : Fin 3 → Prop} {F : Node → Prop}
  {s : State (P.extra + 1)}

theorem Shy.clear (h : Shy P w o J F s) (i : Fin 3) :
    Clear w.area (s.cfg.shape i).head ∧ ¬ F (s.cfg.shape i).head := by
  cases h with
  | start h => exact h i
  | step _ _ _ h => exact h i

/-- A particle that has not looked is as it was at the start. -/
theorem Shy.idle (h : Shy P w o J F s) {j : Fin 3} (hj : J j) :
    s.cfg.shape j = ⟨w.start j, none⟩ ∧ s.cfg.colour j = 0 ∧ s.cfg.alive j = true ∧ s.pending j = none := by
  induction h with
  | start _ => exact ⟨rfl, rfl, rfl, rfl⟩
  | @step s a _ _ ha _ ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    cases a with
    | idle => exact ⟨h1, h2, h3, h4⟩
    | look i =>
      have hi : j ≠ i := fun he => ha j hj (by rw [he])
      simp only [stepS]
      split_ifs
      · exact ⟨h1, h2, h3, by simpa only [Function.update_of_ne hi] using h4⟩
      · exact ⟨h1, h2, h3, h4⟩
    | move i =>
      by_cases hi : j = i
      · subst hi
        simp only [stepS, h3, h4, ↓reduceIte]
        exact ⟨h1, h2, trivial, trivial⟩
      · simp only [stepS]
        split_ifs
        · cases s.pending i with
          | none => exact ⟨h1, h2, h3, h4⟩
          | some x =>
            simp only [actS, Function.update_of_ne hi]
            exact ⟨h1, h2, h3, h4⟩
        · exact ⟨h1, h2, h3, h4⟩

theorem three_box (f : Fin 3 → Node) : ∃ N : ℕ, ∀ i, Fresh.Box N (f i) := by
  obtain ⟨a, ha⟩ := in_box (f 0)
  obtain ⟨b, hb⟩ := in_box (f 1)
  obtain ⟨c, hc⟩ := in_box (f 2)
  refine ⟨a + b + c, fun i => ?_⟩
  obtain rfl | rfl | rfl := TwoColourTurn.three i
  · exact ha.mono (by push_cast; omega)
  · exact hb.mono (by push_cast; omega)
  · exact hc.mono (by push_cast; omega)

/-- **The same state in other worlds.** The area can be any other area that is large enough, the frames of the
particles that have not looked can be changed, and as long as everybody is alive the hole can be moved to a
node of `F` or far away. -/
theorem Shy.moves (h : Shy P w o J F s) : ∃ N : ℕ, (∀ i, Fresh.Box N (s.cfg.shape i).head) ∧
    (∀ i, Fresh.Box N (w.start i)) ∧ ∀ (A : Area) (b : Node) (o' : Fin 3 → LocalOrientation),
      (∀ i, ¬ J i → o' i = o i) → (∀ x, Fresh.Box N x → Clear A x) →
      (b = w.hole ∨ (∀ i, s.cfg.alive i = true) ∧ (F b ∨ ¬ Fresh.Box N b)) →
      Reached P ⟨A, b, w.start⟩ o' s := by
  induction h with
  | start _ =>
    obtain ⟨N, hN⟩ := three_box w.start
    exact ⟨N, hN, hN, fun _ _ _ _ _ _ => .start⟩
  | @step s a h hl ha hc ih =>
    obtain ⟨N, n1, n2, ih⟩ := ih
    obtain ⟨M, hM⟩ := three_box fun i => ((stepS P w o s a).cfg.shape i).head
    refine ⟨N + M, fun i => (hM i).mono (by push_cast; omega), fun i => (n2 i).mono (by push_cast; omega), ?_⟩
    intro A b o' hA hR hb
    have hr := ih A b o' hA (fun x hx => hR x (hx.mono (by push_cast; omega))) (hb.imp_right fun ⟨x, y⟩ =>
      ⟨fun i => alive_step (x i), y.imp_right fun y hy => y (hy.mono (by push_cast; omega))⟩)
    have he : stepS P ⟨A, b, w.start⟩ o' s a = stepS P w o s a := by
      cases a with
      | idle => rfl
      | look i =>
        have hi : ¬ J i := fun hj => ha i hj rfl
        have hd : decision P A s.cfg i (o' i) = decision P w.area s.cfg i (o i) := by
          rw [hA i hi]
          exact decision_clear P (hR _ ((n1 i).mono (by push_cast; omega))) (h.clear i).1 _
        simp only [stepS, hd]
      | move i =>
        rcases hb with rfl | ⟨hal, hb⟩
        · rfl
        have h0 := alive_step (hal i)
        have k2 := hal i
        have k1 : ((stepS P w o s (.move i)).cfg.shape i).head ≠ b := by
          rintro rfl
          exact hb.elim (hc i).2 fun hb => hb ((hM i).mono (by push_cast; omega))
        simp only [stepS, h0, ↓reduceIte] at k1 k2 ⊢
        cases hp : s.pending i with
        | none => rfl
        | some x =>
          rw [hp] at k1 k2
          simp only [actS, Function.update_self] at k1 k2 ⊢
          rw [k2, decide_eq_true k1]
    rw [← he]
    exact hr.step hl

/-- A run given by its events. -/
theorem Shy.of_go {e : ℕ → Silbot.Event (Fin 3)} (he : Plays P w o (initial P w) e) (n : ℕ)
    (h : ∀ v ≤ n, ∀ i, Clear w.area ((go P w o e (initial P w) v).cfg.shape i).head ∧
      ¬ F ((go P w o e (initial P w) v).cfg.shape i).head) :
    Shy P w o (fun _ => False) F (go P w o e (initial P w) n) := by
  induction n with
  | zero => exact .start (h 0 le_rfl)
  | succ n ih => exact (ih fun v hv => h v (by omega)).step (he.1 n) (fun _ h => h.elim) (h (n + 1) le_rfl)

end Runs

/-- A large proper area that is its own image under the half-turn `x ↦ σ - x`. -/
theorem room (σ : Node) (N : ℕ) : ∃ A : Area, A.Proper ∧ (∀ x, A.Has (σ - x) ↔ A.Has x) ∧
    ∀ x, Fresh.Box N x → A.Has x := by
  obtain ⟨M, hM⟩ := in_box σ
  refine ⟨OneColourFixedOpp.sy (3 * M + 20 + N) σ, sy_proper hM (by omega), OneColourFixedOpp.sy_rot _ σ,
    fun x hx => ?_⟩
  simp only [Fresh.Box] at hx hM
  simp only [Area.Has, OneColourFixedOpp.sy]
  omega

/-- Everything that is needed of the new world. -/
theorem world_ok {w : World} (hw : w.Admitted) {N H R : ℕ} {A : Area} {b : Node} (hA : A.Proper)
    (hb : Fresh.Box H b) (hs : ∀ i, Fresh.Box N (w.start i)) (hn : ∀ i, w.start i ≠ b)
    (hr : ∀ x, Fresh.Box (N + H + R + 2 : ℕ) x → A.Has x) :
    (⟨A, b, w.start⟩ : World).Admitted ∧ (∀ x, Fresh.Box R (x - b) → A.Has x) ∧
      ∀ x, Fresh.Box N x → Clear A x := by
  refine ⟨⟨hA, hr _ (hb.mono (by push_cast; omega)), fun i => hr _ ((hs i).mono (by push_cast; omega)), hn,
    hw.distinct, hw.connected, hw.not_delta⟩, fun x hx => hr _ ?_, fun x hx v hv => hr _ ?_⟩
  · simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub] at hx hb ⊢
    push_cast; omega
  · simp only [Fresh.Box, Prod.fst_add, Prod.snd_add] at hx hv ⊢
    push_cast; omega

/-- Frames in which `j` is opposite to `i`, if `j` has not looked or is so already. -/
theorem opposite {o : Fin 3 → LocalOrientation} (ho : CommonChirality o) {J : Fin 3 → Prop} {i j : Fin 3}
    (hij : i ≠ j) (hj : J j ∨ (o j).rot = (o i).rot + 3) :
    ∃ o' : Fin 3 → LocalOrientation, CommonChirality o' ∧ (∀ x, ¬ J x → o' x = o x) ∧
      (o' j).rot = (o' i).rot + 3 := by
  rcases hj with hj | hj
  · refine ⟨Function.update o j ⟨(o i).rot + 3, false⟩, fun x => ?_, fun x hx => ?_, ?_⟩
    · by_cases h : x = j
      · rw [h, Function.update_self]
      · rw [Function.update_of_ne h]; exact ho x
    · exact Function.update_of_ne (fun h : x = j => hx (by rw [h]; exact hj)) _ _
    · rw [Function.update_self, Function.update_of_ne hij]
  · exact ⟨o, ho, fun _ _ => rfl, hj⟩

end TwoColourTurnAbout

open TwoColourTurnAbout

/-! ## The survivors -/

/-- **Survivors with equal colours.** Let `P` be a walker that solves every admitted world, with any number of
colours. Particle `k` has died, `i` and `j` are contracted at `p` and `q` and have no decision pending, and `j`
has not looked yet, or its frame is opposite to that of `i`. If their colours are equal, the hole is the
midpoint. No condition on the area except that nobody has seen the boundary; every start, every run. -/
theorem twoColourTurnAbout_apart (P : Algo) (hW : Walks P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    {w : World} (hw : w.Admitted) {o : Fin 3 → LocalOrientation} (ho : CommonChirality o) {J : Fin 3 → Prop}
    {F : Node → Prop} {s : State (P.extra + 1)} (h : Shy P w o J F s) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hj : J j ∨ (o j).rot = (o i).rot + 3) (dk : s.cfg.alive k = false)
    (li : s.cfg.alive i = true) (lj : s.cfg.alive j = true) {p q : Node} (hp : s.cfg.shape i = ⟨p, none⟩)
    (hq : s.cfg.shape j = ⟨q, none⟩) (pi : s.pending i = none) (pj : s.pending j = none)
    (hc : s.cfg.colour i = s.cfg.colour j) : w.hole + w.hole = p + q := by
  obtain ⟨R, key⟩ := twoColourExact_walker_mirror P hW
  obtain ⟨N, -, n2, hm⟩ := h.moves
  obtain ⟨H, hH⟩ := in_box w.hole
  obtain ⟨o', ho', ag, op⟩ := opposite ho hij hj
  obtain ⟨A, hA, sym, big⟩ := room (p + q) (N + H + R + 2)
  obtain ⟨a1, a2, a3⟩ := world_ok hw hA hH n2 hw.start_safe big
  obtain ⟨r, t, hr, hor, ht⟩ := (reached_iff ho').1 (hm A w.hole o' ag a3 (Or.inl rfl))
  exact key _ a1 (hS _ a1) a2 i j k hij hik hjk p q sym r hr (by rw [hor]; exact op) t (by rw [ht]; exact dk)
    (by rw [ht]; exact li) (by rw [ht]; exact lj) (by rw [ht]; exact hp) (by rw [ht]; exact hq)
    (by rw [ht]; exact hc) (by rw [ht]; exact pi) (by rw [ht]; exact pj)

/-- **The other survivor has been recoloured.** Particle `j` has not looked yet, `k` has died, and `i` is
contracted at `q` with no decision pending. Then the colour of `i` is not the start colour, or the hole is the
midpoint of `i` and `j`. -/
theorem twoColourTurnAbout_colour (P : Algo) (hW : Walks P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    {w : World} (hw : w.Admitted) {o : Fin 3 → LocalOrientation} (ho : CommonChirality o) {J : Fin 3 → Prop}
    {F : Node → Prop} {s : State (P.extra + 1)} (h : Shy P w o J F s) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hj : J j) (dk : s.cfg.alive k = false) (li : s.cfg.alive i = true) {q : Node}
    (hq : s.cfg.shape i = ⟨q, none⟩) (pi : s.pending i = none) :
    s.cfg.colour i ≠ 0 ∨ w.hole + w.hole = q + w.start j := by
  obtain ⟨h1, h2, h3, h4⟩ := h.idle hj
  by_cases hc : s.cfg.colour i = 0
  · exact Or.inr (twoColourTurnAbout_apart P hW hS hw ho h hij hik hjk (Or.inl hj) dk li h3 hq h1 pi h4
      (hc.trans h2.symm))
  · exact Or.inl hc

/-- **The hole is a function of the survivor that has acted.** In two worlds, with the same start node of `j`,
particle `j` has not looked yet and `k` has died. If the state of `i` and its frame are the same in both, the
holes are the same. The runs, the areas, the two other start nodes and the frames of `j` and `k` may differ. -/
theorem twoColourTurnAbout_same (P : Algo) (hW : Walks P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    {w w' : World} (hw : w.Admitted) (hw' : w'.Admitted) {o o' : Fin 3 → LocalOrientation}
    (ho : CommonChirality o) (ho' : CommonChirality o') {J : Fin 3 → Prop} {F F' : Node → Prop}
    {s s' : State (P.extra + 1)} (h : Shy P w o J F s) (h' : Shy P w' o' J F' s') {i j k : Fin 3} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (hj : J j) (hst : w'.start j = w.start j) (hoi : o' i = o i)
    (dk : s.cfg.alive k = false) (dk' : s'.cfg.alive k = false) (li : s'.cfg.alive i = s.cfg.alive i)
    (hq : s'.cfg.shape i = s.cfg.shape i) (hc : s'.cfg.colour i = s.cfg.colour i)
    (pi : s'.pending i = s.pending i) : w'.hole = w.hole := by
  obtain ⟨R, key⟩ := twoColourExact_walker_determined P hW
  obtain ⟨N, -, n2, hm⟩ := h.moves
  obtain ⟨N', -, n2', hm'⟩ := h'.moves
  obtain ⟨H, hH⟩ := in_box w.hole
  obtain ⟨H', hH'⟩ := in_box w'.hole
  obtain ⟨A, hA, -, big⟩ := room 0 ((N + H + R + 2) + (N' + H' + R + 2))
  obtain ⟨a1, a2, a3⟩ := world_ok (R := R) hw hA hH n2 hw.start_safe fun x hx =>
    big x (hx.mono (by push_cast; omega))
  obtain ⟨b1, b2, b3⟩ := world_ok (R := R) hw' hA hH' n2' hw'.start_safe fun x hx =>
    big x (hx.mono (by push_cast; omega))
  let f : Fin 3 → LocalOrientation := Function.update o' j (o j)
  have hf : CommonChirality f := fun x => by
    by_cases hx : x = j
    · rw [hx]; simp only [f, Function.update_self]; exact ho j
    · simp only [f, Function.update_of_ne hx]; exact ho' x
  obtain ⟨r, t, hr, hor, ht⟩ := (reached_iff ho).1 (hm A w.hole o (fun _ _ => rfl) a3 (Or.inl rfl))
  obtain ⟨r', t', hr', hor', ht'⟩ := (reached_iff hf).1 (hm' A w'.hole f
    (fun x hx => Function.update_of_ne (fun h : x = j => hx (by rw [h]; exact hj)) _ _) b3 (Or.inl rfl))
  obtain ⟨x1, x2, x3, x4⟩ := h.idle hj
  obtain ⟨y1, y2, y3, y4⟩ := h'.idle hj
  have three : ∀ x, x = i ∨ x = j ∨ x = k := by
    clear * - hij hik hjk
    revert i j k
    decide
  refine key ⟨A, w.hole, w.start⟩ ⟨A, w'.hole, w'.start⟩ a1 b1 (hS _ a1) (hS _ b1) rfl a2 b2 r r' hr hr' t t' k
    (by rw [ht]; exact dk) (fun x => ?_) fun x hx => ?_
  · rw [ht, ht']
    rcases three x with rfl | rfl | rfl
    · exact li
    · exact y3.trans x3.symm
    · exact dk'.trans dk.symm
  · rw [ht, ht', hor, hor']
    rcases three x with rfl | rfl | rfl
    · exact ⟨(Function.update_of_ne hij _ _).trans hoi, hq, hc, pi⟩
    · exact ⟨Function.update_self _ _ _, by rw [y1, x1, hst], y2.trans x2.symm, y4.trans x4.symm⟩
    · exact absurd rfl hx

/-- **With two colours, one new node for each place of the other survivor.** As long as `j` has not looked, and
`i` is contracted at `q`, there is at most one node other than the midpoint of `i` and `j` on which `k` can die,
in all runs from all starts with the same node of `j` and the same frame of `i`. -/
theorem twoColourTurnAbout_one (P : Algo) (h2 : P.colours = 2) (hW : Walks P)
    (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    {w w' : World} (hw : w.Admitted) (hw' : w'.Admitted) {o o' : Fin 3 → LocalOrientation}
    (ho : CommonChirality o) (ho' : CommonChirality o') {J : Fin 3 → Prop} {F F' : Node → Prop}
    {s s' : State (P.extra + 1)} (h : Shy P w o J F s) (h' : Shy P w' o' J F' s') {i j k : Fin 3} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) (hj : J j) (hst : w'.start j = w.start j) (hoi : o' i = o i)
    (dk : s.cfg.alive k = false) (dk' : s'.cfg.alive k = false) (li : s.cfg.alive i = true)
    (li' : s'.cfg.alive i = true) {q : Node} (hq : s.cfg.shape i = ⟨q, none⟩) (hq' : s'.cfg.shape i = ⟨q, none⟩)
    (pi : s.pending i = none) (pi' : s'.pending i = none) (m : w.hole + w.hole ≠ q + w.start j)
    (m' : w'.hole + w'.hole ≠ q + w.start j) : w'.hole = w.hole := by
  have c := (twoColourTurnAbout_colour P hW hS hw ho h hij hik hjk hj dk li hq pi).resolve_right m
  have c' := (twoColourTurnAbout_colour P hW hS hw' ho' h' hij hik hjk hj dk' li' hq' pi').resolve_right
    (by rw [hst]; exact m')
  refine twoColourTurnAbout_same P hW hS hw hw' ho ho' h h' hij hik hjk hj hst hoi dk dk' (li'.trans li.symm)
    (hq'.trans hq.symm) ?_ (pi'.trans pi.symm)
  have two : ∀ n : ℕ, n + 1 = 2 → ∀ x y : Fin (n + 1), x ≠ 0 → y ≠ 0 → x = y := by
    intro n hn x y hx hy
    have := Fin.val_ne_of_ne hx
    have := Fin.val_ne_of_ne hy
    simp only [Fin.val_zero] at *
    exact Fin.ext (by omega)
  exact two _ h2 _ _ c' c

/-! ## A particle that has not acted is never left alone -/

namespace TwoColourTurnAbout

theorem dir_mul (k : ℕ) : k • dirVec 0 = ((k : ℤ), (0 : ℤ)) ∧ k • dirVec 2 = (-(k : ℤ), (k : ℤ)) ∧
    k • dirVec 4 = ((0 : ℤ), -(k : ℤ)) := by
  refine ⟨?_, ?_, ?_⟩ <;> refine Prod.ext ?_ ?_ <;> simp [dirVec]

theorem near_iff (u y : Node) : Near u y ↔ Fresh.Box 2 (y - u) ∧ -2 ≤ (y - u).1 + (y - u).2 ∧
    (y - u).1 + (y - u).2 ≤ 2 := by
  constructor
  · rintro (rfl | ⟨-, d, rfl | ⟨e, rfl⟩⟩)
    · simp [Fresh.Box]
    · rw [add_sub_cancel_left]
      revert d; unfold Fresh.Box; decide
    · rw [add_assoc, add_sub_cancel_left]
      revert d e; unfold Fresh.Box; decide
  · rintro ⟨h, h1, h2⟩
    have key : ∀ a b : Fin 5, -2 ≤ ((a : ℤ) - 2) + ((b : ℤ) - 2) → ((a : ℤ) - 2) + ((b : ℤ) - 2) ≤ 2 →
        (((a : ℤ) - 2, (b : ℤ) - 2) : Node) = 0 ∨ ∃ d, (((a : ℤ) - 2, (b : ℤ) - 2) : Node) = dirVec d ∨
          ∃ e, (((a : ℤ) - 2, (b : ℤ) - 2) : Node) = dirVec d + dirVec e := by decide +kernel
    obtain ⟨v, hv⟩ : ∃ v, y = u + v := ⟨y - u, by abel⟩
    subst hv
    rw [add_sub_cancel_left] at h h1 h2
    simp only [Fresh.Box] at h
    have hv : v = (((⟨(v.1 + 2).toNat, by omega⟩ : Fin 5) : ℤ) - 2, ((⟨(v.2 + 2).toNat, by omega⟩ : Fin 5) : ℤ) - 2) :=
      Prod.ext (by simp only; omega) (by simp only; omega)
    by_cases h0 : v = 0
    · exact Or.inl (by rw [h0, add_zero])
    · refine Or.inr ⟨fun he => h0 (by simpa using he), ?_⟩
      have := key ⟨(v.1 + 2).toNat, by omega⟩ ⟨(v.2 + 2).toNat, by omega⟩ (by simp only; omega) (by simp only; omega)
      rw [← hv] at this
      obtain ⟨d, h | ⟨e, h⟩⟩ := this.resolve_left h0
      · exact ⟨d, Or.inl (by rw [h])⟩
      · exact ⟨d, Or.inr ⟨e, by rw [h, add_assoc]⟩⟩

/-- Two particles that are more than two hops away leave a straight way on which nobody comes near them. -/
theorem free_way {p a b : Node} (ha : ¬ Near p a) (hb : ¬ Near p b) :
    ∃ e, ∀ k : ℕ, ¬ Near (p + k • dirVec e) a ∧ ¬ Near (p + k • dirVec e) b := by
  have hit : ∀ c : Node, ¬ Near p c → ∀ k l : ℕ,
      ¬ (Near (p + k • dirVec 0) c ∧ Near (p + l • dirVec 2) c) ∧
      ¬ (Near (p + k • dirVec 0) c ∧ Near (p + l • dirVec 4) c) ∧
      ¬ (Near (p + k • dirVec 2) c ∧ Near (p + l • dirVec 4) c) := by
    intro c hc k l
    obtain ⟨k0, k2, k4⟩ := dir_mul k
    obtain ⟨l0, l2, l4⟩ := dir_mul l
    simp only [near_iff, Fresh.Box, k0, k2, l2, l4, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at hc ⊢
    refine ⟨?_, ?_, ?_⟩ <;> omega
  by_contra hcon
  push Not at hcon
  have im : ∀ {x y : Prop}, (¬ x → y) → x ∨ y := fun h => or_iff_not_imp_left.2 h
  obtain ⟨k0, h0⟩ := hcon 0
  obtain ⟨k2, h2⟩ := hcon 2
  obtain ⟨k4, h4⟩ := hcon 4
  have a02 := hit a ha k0 k2
  have a04 := hit a ha k0 k4
  have a24 := hit a ha k2 k4
  have b02 := hit b hb k0 k2
  have b04 := hit b hb k0 k4
  have b24 := hit b hb k2 k4
  rcases im h0 with h0 | h0 <;> rcases im h2 with h2 | h2 <;> rcases im h4 with h4 | h4 <;>
    first
    | exact a02.1 ⟨h0, h2⟩
    | exact b02.1 ⟨h0, h2⟩
    | exact a04.2.1 ⟨h0, h4⟩
    | exact b04.2.1 ⟨h0, h4⟩
    | exact a24.2.2 ⟨h2, h4⟩
    | exact b24.2.2 ⟨h2, h4⟩

end TwoColourTurnAbout

/-- **A particle that has not acted keeps another one in sight.** Let `P` be a walker that solves every admitted
world, with any number of colours. In every run from every start, whenever all are alive, no decision is pending,
and `j` has not looked yet, another particle is within two hops of the start node of `j`. The frame of `j` is
still free, so otherwise it could walk away from both others, over two nodes that nobody has visited. -/
theorem twoColourTurnAbout_sight (P : Algo) (hW : Walks P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    {w : World} (hw : w.Admitted) {o : Fin 3 → LocalOrientation} (ho : CommonChirality o) {J : Fin 3 → Prop}
    {F : Node → Prop} {s : State (P.extra + 1)} (h : Shy P w o J F s) {j : Fin 3} (hj : J j)
    (al : ∀ i, s.cfg.alive i = true) (pe : ∀ i, s.pending i = none) :
    ∃ i, i ≠ j ∧ Near (w.start j) (s.cfg.shape i).head := by
  by_contra hcon
  push Not at hcon
  obtain ⟨δ, hδ⟩ := hW
  obtain ⟨R, lone⟩ := twoColourFollow_lone P hδ
  obtain ⟨N, n1, n2, hm⟩ := h.moves
  obtain ⟨a, b, haj, hbj, all⟩ : ∃ a b : Fin 3, a ≠ j ∧ b ≠ j ∧ ∀ i, i ≠ j → i = a ∨ i = b := by
    clear * -
    revert j; decide
  obtain ⟨e, he⟩ := free_way (hcon a haj) (hcon b hbj)
  let o' : Fin 3 → LocalOrientation := Function.update o j ⟨e - δ, false⟩
  have ho' : CommonChirality o' := fun x => by
    by_cases hx : x = j
    · rw [hx]; simp only [o', Function.update_self]
    · simp only [o', Function.update_of_ne hx]; exact ho x
  have hg : (o' j).toGlobal δ = e := by
    simp only [o', Function.update_self]
    change e - δ + δ = e
    ring
  have bx : ∀ k ≤ 2 * N + 2, Fresh.Box (3 * N + 2 : ℕ) (w.start j + k • dirVec e) := by
    intro k hk
    have h1 := mult_box e k
    have h2 := n2 j
    simp only [Fresh.Box, Prod.fst_add, Prod.snd_add] at h1 h2 ⊢
    push_cast; omega
  have out : ∀ k, 2 * N < k → ¬ Fresh.Box N (w.start j + k • dirVec e) := by
    intro k hk h1
    have h2 := n2 j
    simp only [Fresh.Box, Prod.fst_add, Prod.snd_add, mult_fst, mult_snd] at h1 h2
    rcases unit_coord e with h' | h' | h' | h' <;> rw [h'] at h1 <;> omega
  obtain ⟨A, hA, -, big⟩ := room 0 (N + (3 * N + 2) + (R + 2) + 2)
  have hs : s = ⟨s.cfg, fun _ => none⟩ := by
    rw [← funext pe]
  refine lone A w.start o' j (w.start j) (dirVec e) (2 * N + 1) (2 * N + 2) s.cfg ho' (by rw [hg]) (by omega)
    (by omega) (fun b hb => ?_) (al j) (h.idle hj).1 fun k hk => ⟨fun v hv => big _ ?_, fun i hi => ?_⟩
  · obtain ⟨k, hk1, hk2, rfl⟩ : ∃ k, 2 * N < k ∧ k ≤ 2 * N + 2 ∧ b = w.start j + k • dirVec e := by
      rcases hb with rfl | rfl
      · exact ⟨_, by omega, by omega, rfl⟩
      · exact ⟨_, by omega, le_rfl, rfl⟩
    obtain ⟨a1, a2, a3⟩ := world_ok (R := R + 2) hw hA (bx k hk2) n2
      (fun i hi => out k hk1 (hi ▸ n2 i)) big
    refine ⟨a1, hS _ a1, fun x hx => a2 x (hx.mono (by push_cast; omega)), ?_⟩
    rw [← hs]
    exact hm A _ o' (fun x hx => Function.update_of_ne (fun h : x = j => hx (by rw [h]; exact hj)) _ _) a3
      (Or.inr ⟨al, Or.inr (out k hk1)⟩)
  · have := bx k (by omega)
    simp only [Fresh.Box, Prod.fst_add, Prod.snd_add] at this hv ⊢
    push_cast at this ⊢; omega
  · rcases all i hi with rfl | rfl
    · exact (he k).1
    · exact (he k).2

/-! ## The next hop -/

/-- **A hop to a new node needs survivors of different colours.** All are contracted and alive, no decision is
pending, `k` decides to go to a node `y` on which nobody has stood, and `j` has not looked yet or has the frame
opposite to that of `i`. Then `i` and `j` differ in colour, or `y` is their midpoint. -/
theorem twoColourTurnAbout_hop (P : Algo) (hW : Walks P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    {w : World} (hw : w.Admitted) {o : Fin 3 → LocalOrientation} (ho : CommonChirality o) {J : Fin 3 → Prop}
    {F : Node → Prop} {s : State (P.extra + 1)} (h : Shy P w o J F s) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hj : J j ∨ (o j).rot = (o i).rot + 3) (hk : ¬ J k) (al : ∀ x, s.cfg.alive x = true)
    (pe : ∀ x, s.pending x = none) {p q z y : Node} (hp : s.cfg.shape i = ⟨p, none⟩)
    (hq : s.cfg.shape j = ⟨q, none⟩) (hz : s.cfg.shape k = ⟨z, none⟩)
    (hd : (decision P w.area s.cfg k (o k)).2 = .toward y) (hy : F y) :
    s.cfg.colour i ≠ s.cfg.colour j ∨ y + y = p + q := by
  by_cases hc : s.cfg.colour i = s.cfg.colour j
  swap
  · exact Or.inl hc
  right
  obtain ⟨R, key⟩ := twoColourExact_walker_mirror P hW
  obtain ⟨N, n1, n2, hm⟩ := h.moves
  obtain ⟨H, hH⟩ := in_box y
  obtain ⟨o', ho', ag, op⟩ := opposite ho hij hj
  obtain ⟨A, hA, sym, big⟩ := room (p + q) (N + H + R + 2)
  have hst : ∀ x, w.start x ≠ y := by
    clear * - h hy
    intro x
    induction h with
    | start h => exact fun he => (h x).2 (he ▸ hy)
    | step _ _ _ _ ih => exact ih
  have hhd : ∀ x, (s.cfg.shape x).head ≠ y := fun x he => (h.clear x).2 (he ▸ hy)
  obtain ⟨a1, a2, a3⟩ := world_ok hw hA hH n2 hst big
  have hr := hm A y o' ag a3 (Or.inr ⟨al, Or.inl hy⟩)
  have so : Sound s.cfg := Reached.sound (w := ⟨A, y, w.start⟩) hw.distinct ho' hr
  have hs : s = ⟨s.cfg, fun _ => none⟩ := by rw [← funext pe]
  have hd' : (decision P A s.cfg k (o' k)).2 = .toward y := by
    rw [ag k hk, decision_clear P (a3 _ (n1 k)) (h.clear k).1]; exact hd
  rw [hs] at hr
  obtain ⟨D, r4, -, a4, e4⟩ := goes hr (al k) hz (fun he => hhd k (by rw [hz]; exact he)) hd' fun x hx =>
    ⟨fun he => hx (so.apart x k (al x) (al k) (by rw [he, hz])), hhd x⟩
  obtain ⟨r, t, hr, hor, ht⟩ := (reached_iff ho').1 r4
  obtain ⟨s1, c1, l1⟩ := e4 i hik
  obtain ⟨s2, c2, l2⟩ := e4 j hjk
  exact key _ a1 (hS _ a1) a2 i j k hij hik hjk p q sym r hr (by rw [hor]; exact op) t
    (by rw [ht]; simpa using a4) (by rw [ht]; exact l1.trans (al i)) (by rw [ht]; exact l2.trans (al j))
    (by rw [ht]; exact s1.trans hp) (by rw [ht]; exact s2.trans hq) (by rw [ht]; exact c1.trans (hc.trans c2.symm))
    (by rw [ht]) (by rw [ht])

/-- **Pushes while one particle has not acted**, at any time of a run and from every start. Particle `j` (the end
that was not pushed) has not looked yet; all are alive and contracted, no decision is pending; `k` (the pushed end)
decides to go to a node `y` on which nobody has stood. Then the third particle `i` no longer has the start colour,
unless `y` is the midpoint of `i` and `j`, and `i` or `k` is still within two hops of `j`. -/
theorem twoColourTurnAbout_push (P : Algo) (hW : Walks P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    {w : World} (hw : w.Admitted) {o : Fin 3 → LocalOrientation} (ho : CommonChirality o) {J : Fin 3 → Prop}
    {F : Node → Prop} {s : State (P.extra + 1)} (h : Shy P w o J F s) {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hj : J j) (hk : ¬ J k) (al : ∀ x, s.cfg.alive x = true) (pe : ∀ x, s.pending x = none)
    {q z y : Node} (hq : s.cfg.shape i = ⟨q, none⟩) (hz : s.cfg.shape k = ⟨z, none⟩)
    (hd : (decision P w.area s.cfg k (o k)).2 = .toward y) (hy : F y) :
    (s.cfg.colour i ≠ 0 ∨ y + y = q + w.start j) ∧ (Near (w.start j) q ∨ Near (w.start j) z) := by
  obtain ⟨h1, h2, -, -⟩ := h.idle hj
  refine ⟨?_, ?_⟩
  · have := twoColourTurnAbout_hop P hW hS hw ho h hij hik hjk (Or.inl hj) hk al pe hq h1 hz hd hy
    rwa [h2] at this
  · obtain ⟨x, hx, hn⟩ := twoColourTurnAbout_sight P hW hS hw ho h hj al pe
    have three : x = i ∨ x = k := by
      clear * - hij hik hjk hx
      revert i j k x
      decide
    rcases three with rfl | rfl
    · rw [hq] at hn; exact Or.inl hn
    · rw [hz] at hn; exact Or.inr hn

/-! ## The ends turn about the middle particle: the first hop -/

namespace TwoColourTurnAbout

/-- Everybody stands on its start node, perhaps expanded. -/
def Home {c : ℕ} (d : ZMod 6) (s : State c) : Prop := ∀ j, (s.cfg.shape j).head = line d j

section Rounds
variable {P : Algo} {w : World} {o : Fin 3 → LocalOrientation} {d : ZMod 6}

theorem Home.keep {s : State (P.extra + 1)} (h : Home d s) {a : Silbot.Event (Fin 3)} (ha : ∀ j, a ≠ .move j) :
    Home d (stepS P w o s a) := fun j => by rw [kept (ha j)]; exact h j

theorem bal_home {c : ℕ} (d : ZMod 6) (t : Option Node) (u m : Fin c) :
    Home d (⟨bal (-dirVec d) t u m, fun _ => none⟩ : State c) := by
  intro j
  obtain rfl | rfl | rfl := TwoColourTurn.three j
  · rfl
  · rfl
  · exact neg_neg _

/-- Between two states in which the ends are at home, they have been at home. -/
theorem ends_home {s : State (P.extra + 1)} (h : Home d s) (h' : Home d (ends P w o s)) :
    Home d (stepS P w o s (.look 0)) ∧ Home d (stepS P w o (stepS P w o s (.look 0)) (.look 2)) ∧
      Home d (stepS P w o (stepS P w o (stepS P w o s (.look 0)) (.look 2)) (.move 0)) := by
  have c1 : Home d (stepS P w o s (.look 0)) := h.keep (by simp)
  have c2 : Home d (stepS P w o (stepS P w o s (.look 0)) (.look 2)) := c1.keep (by simp)
  refine ⟨c1, c2, fun j => ?_⟩
  obtain rfl | rfl | rfl := TwoColourTurn.three j
  · have := h' 0
    unfold ends at this
    rwa [kept (by decide)] at this
  · rw [kept (by decide)]; exact c2 1
  · rw [kept (by decide)]; exact c2 2

/-- A contracted particle that decides to go to `x` expands toward `x` or stays as it is. -/
theorem go_tail {c : ℕ} {C : Config c} {i : Fin 3} {p x : Node} (hi : C.shape i = ⟨p, none⟩) :
    (mvS C i (.toward x)).tail = some x ∨ (mvS C i (.toward x)).tail = none := by
  unfold mvS
  rw [hi]
  dsimp only
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- What end 0 does in a round. -/
theorem ends_zero {A : Area} {b : Node} {st : Fin 3 → Node} (p : Node) (t : Option Node)
    (u m : Fin (P.extra + 1)) :
    (ends P ⟨A, b, st⟩ o ⟨bal p t u m, fun _ => none⟩).cfg.shape 0 =
      mvS (bal p t u m) 0 (decision P A (bal p t u m) 0 (o 0)).2 := by
  unfold ends
  rw [kept (by decide), look_at rfl rfl rfl, look_at rfl rfl rfl, move_at (a := decision P A (bal p t u m) 0 (o 0))
    rfl rfl rfl]
  simp only [Function.update_self]

end Rounds

end TwoColourTurnAbout

namespace TwoColourTurnAbout

section NoHop
variable {P : Algo} {o : Fin 3 → LocalOrientation} {d : ZMod 6}

/-- The state of the run of `sched` at time `v`. -/
abbrev play (P : Algo) (o : Fin 3 → LocalOrientation) (R : ℕ) (d : ZMod 6) (v : ℕ) : State (P.extra + 1) :=
  go P (ground R d) o (sched P (ground R d) o) (initial P (ground R d)) v

theorem line_ne (d : ZMod 6) : ∀ b, b = ((0, 5) : Node) → -dirVec d ≠ b ∧ - -dirVec d ≠ b := by
  rintro b rfl
  revert d; decide

/-- If the ends never decide to leave their start nodes for a node other than the origin, they stay there until
the middle particle expands. -/
theorem no_hop (ho : CommonChirality o) (hopp : (o 2).rot = (o 0).rot + 3) {R n : ℕ}
    (calm : ∀ v ≤ 10 * n + 8, Calm (play P o R d v))
    (no : ∀ v ≤ 10 * n + 8, ∀ u m y, play P o R d v = ⟨bal (-dirVec d) none u m, fun _ => none⟩ →
      (∀ v' ≤ v, Home d (play P o R d v')) →
      (decision P (wide R) (bal (-dirVec d) none u m) 0 (o 0)).2 = .toward y → y = 0) :
    ∃ t u m, play P o R d (10 * n + 8) = ⟨bal (-dirVec d) t u m, fun _ => none⟩ ∧
      ∀ v ≤ 10 * n + 8, Home d (play P o R d v) := by
  have half_way : ∀ k ≤ n, (∃ t u m, (t = none ∨ t = some 0) ∧
      sig P (ground R d) o k = ⟨bal (-dirVec d) t u m, fun _ => none⟩ ∧ ∀ v ≤ 10 * k, Home d (play P o R d v)) →
      ∃ t u m, (t = none ∨ t = some 0) ∧
        settle P (ground R d) o (sig P (ground R d) o k) = ⟨bal (-dirVec d) t u m, fun _ => none⟩ ∧
        ∀ v ≤ 10 * k + 8, Home d (play P o R d v) := by
    rintro k hk ⟨t, u, m, ht, hs, hh⟩
    have g0 := go_sig (P := P) (w := ground R d) (o := o) k
    have g4 := go_four g0
    have hf : Fit (-dirVec d) t := ⟨neg_ne_zero.2 (Fresh.dirVec_ne d), fun x hx => by
      rcases ht with rfl | rfl
      · exact nomatch hx
      · obtain rfl := Option.some.inj hx
        exact ⟨d, by simp⟩⟩
    obtain ⟨p1, t1, u1, f1, h1, hr⟩ := ends_round (P := P) (wide_turn R) ho hopp hf u m
    obtain rfl : p1 = -dirVec d := by
      refine h1.elim id fun h => ?_
      rcases ht with rfl | rfl
      · exact nomatch h
      · exact absurd (Option.some.inj h).symm f1.ne
    have he : ends P (ground R d) o (sig P (ground R d) o k) = ⟨bal (-dirVec d) t1 u1 m, fun _ => none⟩ := by
      rw [hs]; exact hr (line d) (0, 5) (line_ne d _ rfl).1 (line_ne d _ rfl).2
    have ht1 : t1 = none ∨ t1 = some 0 := by
      have z := ends_zero (P := P) (o := o) (A := wide R) (b := (0, 5)) (st := line d) (-dirVec d) t u m
      have z' : (⟨-dirVec d, t1⟩ : Silbot.Shape) = mvS (bal (-dirVec d) t u m) 0
          (decision P (wide R) (bal (-dirVec d) t u m) 0 (o 0)).2 := by
        refine Eq.trans ?_ z
        exact (congrArg (fun s : State (P.extra + 1) => s.cfg.shape 0)
          (hr (line d) (0, 5) (line_ne d _ rfl).1 (line_ne d _ rfl).2)).symm
      rcases ht with rfl | rfl
      · cases hd : (decision P (wide R) (bal (-dirVec d) none u m) 0 (o 0)).2 with
        | stay =>
          rw [hd, mv_stay (p := -dirVec d) rfl] at z'
          exact Or.inl (congrArg (fun S : Silbot.Shape => S.tail) z')
        | toward y =>
          obtain rfl := no (10 * k) (by omega) u m y (g0.trans hs) hh hd
          rw [hd] at z'
          have z2 : t1 = _ := congrArg (fun S : Silbot.Shape => S.tail) z'
          exact (go_tail (C := bal (-dirVec d) none u m) (i := 0) (p := -dirVec d) (x := 0) rfl).symm.imp z2.trans
            z2.trans
      · rw [mv_block (p := -dirVec d) (x := 0) (j := 1) rfl rfl rfl] at z'
        exact Or.inr (congrArg (fun S : Silbot.Shape => S.tail) z')
    have hb : half (ends P (ground R d) o (sig P (ground R d) o k)) = false := by
      rw [he]
      change decide (t1.getD 0 ≠ 0) = false
      rcases ht1 with rfl | rfl <;> simp
    have c4 : Home d (ends P (ground R d) o (sig P (ground R d) o k)) := by rw [he]; exact bal_home _ _ _ _
    have c0 : Home d (sig P (ground R d) o k) := by rw [hs]; exact bal_home _ _ _ _
    refine ⟨t1, u1, m, ht1, ?_, fun v hv => ?_⟩
    · unfold settle
      rw [hb]
      exact he
    · have e : ∀ l < 10, sched P (ground R d) o (10 * k + l) = _ := fun l hl => sched_at k l hl
      have e0 : sched P (ground R d) o (10 * k) = _ := e 0 (by omega)
      obtain ⟨x1, x2, x3⟩ := ends_home c0 c4
      rw [hb] at e
      obtain hv | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl : v ≤ 10 * k ∨ v = 10 * k + 1 ∨ v = 10 * k + 2 ∨
        v = 10 * k + 3 ∨ v = 10 * k + 4 ∨ v = 10 * k + 5 ∨ v = 10 * k + 6 ∨ v = 10 * k + 7 ∨ v = 10 * k + 8 := by omega
      · exact hh v hv
      · rw [play, go, g0, e0]; exact x1
      · rw [play, go, go, g0, e0, e 1 (by omega)]; exact x2
      · rw [play, go, go, go, g0, e0, e 1 (by omega), e 2 (by omega)]; exact x3
      · rw [play, g4]; exact c4
      · rw [play, go, g4, e 4 (by omega)]; exact c4
      · rw [play, go, go, g4, e 4 (by omega), e 5 (by omega)]; exact c4
      · rw [play, go, go, go, g4, e 4 (by omega), e 5 (by omega), e 6 (by omega)]; exact c4
      · rw [play, go, go, go, go, g4, e 4 (by omega), e 5 (by omega), e 6 (by omega), e 7 (by omega)]; exact c4
  have inv : ∀ k ≤ n, ∃ t u m, (t = none ∨ t = some 0) ∧
      sig P (ground R d) o k = ⟨bal (-dirVec d) t u m, fun _ => none⟩ ∧ ∀ v ≤ 10 * k, Home d (play P o R d v) := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : initial P (ground R d) = ⟨bal (-dirVec d) none 0 0, fun _ => none⟩ := initial_bal P _ _ d
      refine ⟨none, 0, 0, Or.inl rfl, h0, fun v hv => ?_⟩
      obtain rfl : v = 0 := by omega
      change Home d (initial P (ground R d))
      rw [h0]; exact bal_home _ _ _ _
    | succ k ih =>
      intro hk
      obtain ⟨t, u, m, ht, hs, hh⟩ := half_way k (by omega) (ih (by omega))
      have g8 := go_eight (go_sig (P := P) (w := ground R d) (o := o) k)
      have g10 := go_sig (P := P) (w := ground R d) (o := o) (k + 1)
      have hc := (calm (10 * (k + 1)) (by omega)).1
      rw [play, g10] at hc
      have hm0 := turn_at (P := P) (o := o) (A := wide R) (b := (0, 5)) (st := line d)
        (D := bal (-dirVec d) t u m) (i := 1) rfl
        (rfl : decision P (wide R) (bal (-dirVec d) t u m) 1 (o 1) = _)
        (rfl : mvS (bal (-dirVec d) t u m) 1 (decision P (wide R) (bal (-dirVec d) t u m) 1 (o 1)).2 = _)
      have hm := (show sig P (ground R d) o (k + 1) =
        mid P (ground R d) o ⟨bal (-dirVec d) t u m, fun _ => none⟩ by rw [sig, hs]).trans hm0
      have hT := hc
      rw [hm] at hT
      simp only [Function.update_self] at hT
      rw [hT] at hm
      have hm' : sig P (ground R d) o (k + 1) = ⟨bal (-dirVec d) t u
          ((decision P (wide R) (bal (-dirVec d) t u m) 1 (o 1)).1.getD m), fun _ => none⟩ := by
        rw [hm]
        simp only [State.mk.injEq, bal, Config.mk.injEq, and_true]
        refine ⟨?_, ?_, ?_⟩ <;> funext j <;> obtain rfl | rfl | rfl := TwoColourTurn.three j <;> rfl
      refine ⟨t, u, _, ht, hm', fun v hv => ?_⟩
      obtain hv | rfl | rfl : v ≤ 10 * k + 8 ∨ v = 10 * k + 8 + 1 ∨ v = 10 * (k + 1) := by omega
      · exact hh v hv
      · rw [play, go, show sched P (ground R d) o (10 * k + 8) = _ from sched_at k 8 (by omega)]
        exact (hh _ le_rfl).keep (by simp [slot])
      · rw [play, g10, hm']; exact bal_home _ _ _ _
  obtain ⟨t, u, m, -, hs, hh⟩ := half_way n le_rfl (inv n le_rfl)
  exact ⟨t, u, m, (go_eight (go_sig n)).trans hs, hh⟩

theorem hop_new : ∀ d e : ZMod 6, -dirVec d + dirVec e ≠ 0 → (∀ j, line d j ≠ -dirVec d + dirVec e) ∧
    -dirVec d + dirVec e + (-dirVec d + dirVec e) ≠ 0 + - -dirVec d := by
  unfold line; decide

end NoHop

end TwoColourTurnAbout

/-- **The first hop of the ends comes after a recolouring.** Let `P` be a walker that solves every admitted world,
with any number of colours. Take a straight start along `d` whose ends have opposite frames, the middle particle
having the frame of end 0. In some admissible run the middle particle expands, and when it does so first, one of
these holds:
* the ends are still on their start nodes, and it is a push;
* at an earlier time `v` everybody was contracted on its start node and nobody had left it, end 0 decided to go to
  a new node `y`, and the ends and the middle particle had different colours.
So in the 60 degree turn of the ends about the middle particle, somebody recolours before any end moves. -/
theorem twoColourTurnAbout_turn (P : Algo) (hW : Walks P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (d : ZMod 6) {o : Fin 3 → LocalOrientation} (ho : CommonChirality o) (hopp : (o 2).rot = (o 0).rot + 3)
    (h01 : (o 1).rot = (o 0).rot) :
    ∃ w r t p x, FirstMove P d o w r t p x ∧ ((p = -dirVec d ∧ (x = p ∨ x = -p)) ∨
      ∃ v ≤ t, ∃ u m y, states P w r v = ⟨bal (-dirVec d) none u m, fun _ => none⟩ ∧
        (∀ v' ≤ v, Home d (states P w r v')) ∧
        (decision P w.area (bal (-dirVec d) none u m) 0 (o 0)).2 = .toward y ∧ y ≠ 0 ∧ u ≠ m) := by
  obtain ⟨R, hR⟩ := out_bound P
  have adm : ∀ b, b = ((0, 5) : Node) ∨ b = (0, 6) → (⟨wide R, b, line d⟩ : World).Admitted := by
    intro b hb
    refine wide_admitted R d (by rcases hb with rfl | rfl <;> norm_num [Fresh.Box]) fun i he => ?_
    have := line_box d i
    rw [he] at this
    rcases hb with rfl | rfl <;> norm_num [Fresh.Box] at this
  obtain ⟨n, p, t, u, m, x, hf, ht, hp, hgo, hcalm, hd⟩ := first_expansion hW ho hopp R d fun b hb => hS _ (adm b hb)
  have hst : ∀ v, states P (ground R d) ⟨sched P (ground R d) o, o⟩ v = play P o R d v := states_go _
  have hT := (hst (10 * n + 8)).trans hgo
  have F : FirstMove P d o (ground R d) ⟨sched P (ground R d) o, o⟩ (10 * n + 8) p x := by
    refine ⟨adm _ (Or.inl rfl), rfl, sched_plays.admissible ho, rfl, sched_at n 8 (by omega), fun i => ?_,
      fun v hv => ?_, ?_, ?_, ?_, hf.ne, ?_⟩
    · rw [hT]; exact ⟨rfl, rfl⟩
    · rw [hst]; exact (hcalm v hv).1
    · rintro y ⟨v, hv, j, rfl⟩
      rw [hst]; exact (hcalm v hv).2 j
    · rw [hT]; rfl
    · rw [hT]; rfl
    · rw [hT]; exact hd
  refine ⟨_, _, _, p, x, F, ?_⟩
  by_cases hop : ∃ v ≤ 10 * n + 8, ∃ u m y, play P o R d v = ⟨bal (-dirVec d) none u m, fun _ => none⟩ ∧
      (∀ v' ≤ v, Home d (play P o R d v')) ∧
      (decision P (wide R) (bal (-dirVec d) none u m) 0 (o 0)).2 = .toward y ∧ y ≠ 0
  · right
    obtain ⟨v, hv, u, m, y, h1, h2, h3, h4⟩ := hop
    refine ⟨v, hv, u, m, y, (hst v).trans h1, fun v' hv' => by rw [hst]; exact h2 v' hv', h3, h4, ?_⟩
    obtain ⟨e, he⟩ := toward_next h3
    have he : y = -dirVec d + dirVec e := he
    subst he
    obtain ⟨n1, n2⟩ := hop_new d e h4
    have sh := Shy.of_go (F := fun z => z = -dirVec d + dirVec e) (sched_plays (P := P) (w := ground R d) (o := o)) v
      fun v' hv' i => by
        have hi : ((go P (ground R d) o (sched P (ground R d) o) (initial P (ground R d)) v').cfg.shape i).head =
          line d i := h2 v' hv' i
        rw [hi]
        exact ⟨wide_clear ((line_box d i).mono (by norm_num)), n1 i⟩
    have h1' : go P (ground R d) o (sched P (ground R d) o) (initial P (ground R d)) v = _ := h1
    rw [h1'] at sh
    have := twoColourTurnAbout_hop P hW hS (adm _ (Or.inl rfl)) ho sh (i := 1) (j := 2) (k := 0) (by decide)
      (by decide) (by decide) (Or.inr (by rw [hopp, h01])) (fun h => h) (fun x => rfl) (fun x => rfl) (p := 0)
      (q := - -dirVec d) (z := -dirVec d) rfl rfl rfl h3 rfl
    exact fun hc => (this.resolve_right n2) hc.symm
  · left
    obtain ⟨t', u', m', hs, hh⟩ := no_hop (P := P) ho hopp hcalm fun v hv u m y a1 a2 a3 => by
      by_contra h0
      exact hop ⟨v, hv, u, m, y, a1, a2, a3, h0⟩
    obtain rfl : p = -dirVec d :=
      congrArg (fun s : State (P.extra + 1) => (s.cfg.shape 0).head) (hgo.symm.trans hs)
    refine ⟨rfl, ?_⟩
    by_contra push
    obtain ⟨x1, x2⟩ := not_or.1 push
    obtain ⟨f, hx⟩ := F.next
    have x0 : x ≠ 0 := by rw [hx]; exact Fresh.dirVec_ne f
    have bx : Fresh.Box 1 x := by rw [hx]; exact dirVec_box f
    have off : ∀ i, line d i ≠ x := by
      intro i
      obtain rfl | rfl | rfl := TwoColourTurn.three i
      · exact Ne.symm x1
      · exact x0.symm
      · exact fun h => x2 (by rw [neg_neg]; exact h.symm)
    have hw := wide_admitted R d (bx.mono (by norm_num)) off
    have hr := go_reached (P := P) (w := ground R d) (o := o) sched_plays x (10 * n + 8)
      (fun i => by rw [hgo]; rfl) fun v hv j => by rw [show _ = line d j from hh v hv j]; exact off j
    rw [hgo] at hr
    obtain ⟨-, k, hr⟩ := mid_dies (st := line d) hf hd x1 x2 hr
    obtain ⟨r, T, hr, hor, hT⟩ := (reached_iff ho).1 hr
    have far : ∀ y, Fresh.Box (R + 2 : ℕ) (y - x) → (wide R).Has y := by
      intro y hy
      apply wide_has
      simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub] at hy bx ⊢
      push_cast at hy
      omega
    have key := twin_hole (g := halfTurn 0 0 2) (w := ⟨wide R, x, line d⟩) (w' := ⟨wide R, x, line d⟩) hW hR
      far far hw.distinct hw.distinct (hS _ hw) (hS _ hw) (wide_turn R) hr hr (t := T) (t' := T) (k := 1)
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
      · change o 2 = _
        rw [oriented (ho 2), hopp]; rfl
      · exact absurd rfl hi
      · change o 0 = ⟨(o 2).rot + 3, false⟩
        rw [oriented (ho 0), hopp]
        congr 1
        generalize (o 0).rot = z
        revert z; decide

end MobilityMatters.Survey.BlackHoleSearchAmoebots

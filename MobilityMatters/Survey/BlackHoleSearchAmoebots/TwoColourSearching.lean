module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourOpens
public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourPush

@[expose] public section

/-!
# Two-colour stayers and the exact goal: one survivor that goes on searching, and the first move of the middle

Hub task #7411 (continues #7403). Model: `ParticleModel.lean`, unchanged, with its declared restrictions
(three particles, no Δ start, "exact" means that every survivor names the black hole), and rotations fixed
for the run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages. A *stayer* is a rule
in which a particle that sees nobody and no boundary does not expand.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY |
| Theorem 4 for stayers | `twoColourExact_left_stay` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| row `obligation_lb_DiLuna2026Proximity_exact_1` | - | NOT PROVED here: it needs `thm4` |
| not in the source: one pair of survivors, two holes: a second particle dies | `TwoColourSearching.second_death` | PROVED. Hypotheses: those of `TwoColourOpens.second_search`, and a schedule that is legal in both worlds |
| not in the source: then a survivor points at one of the two holes by its position and rotation alone | `TwoColourSearching.one_points` | PROVED (CONDITIONAL: `OneSearches P`; the hypotheses of `second_search`; both worlds admitted; no boundary within two hops of the three particles) |
| not in the source: a class of stayers and walkers that fails | `twoColourSearching_one_fails` | PROVED (CONDITIONAL: `OneSearches P`; for some rotation `g` the middle of the straight start takes a colour `c`; then the end goes to two different free nodes in the rotations `f` and `f'`) |
| not in the source: this class is larger than that of `twoColourOpens_compass_fails` | `TwoColourSearching.settled_one`, `twoColourSearching_probe` | PROVED: `Settled` implies `OneSearches`; the two-colour stayer `probe` satisfies all the hypotheses and is not `Settled` |
| not in the source: what the middle of a stayer can enter first | `twoColourSearching_first` | PROVED (CONDITIONAL: stayer; `¬ ClashReached P`; `P` solves every admitted world; the ends of the straight start have opposite frames) |
| not in the source: the same for walkers and stayers together | `twoColourSearching_first_all` | PROVED (CONDITIONAL: `¬ ClashReached P`; `P` solves every admitted world; opposite frames) |
| `OneSearches`, but the target of the first end does not depend on its compass | - | NOT PROVED, and not stated here |
| two survivors that both move; stayers with a reached clash | - | NOT PROVED, and not stated here |

All theorems hold for any number of colours. **No survey row is proved here, and Theorem 4 is not refuted
here.** No rule that solves every admitted world is known; if there is none, as Theorem 4 says for two
colours, the last two theorems are vacuous for two colours.

## At most one survivor searches (`twoColourSearching_one_fails`)

`OneSearches P`: from every reached state with two living particles, contracted and without a pending
decision, in every continuation one of the two never moves. It may recolour, and which one it is may
depend on the schedule. As in `TwoColourOpens.lean` the compass of the first victim decides between the
holes `x` and `x'`, and the survivors, the middle particle and the other end, are the same.
1. If nobody else died in either world, the two runs would be the same for ever, and the survivors would
   name one node for two holes. So a second particle dies in one of the worlds (`second_death`).
2. It is the one that moves. The other one is alone, on its old node. It sees nobody, so it names a node
   that depends on its rotation only (`lone_names`). This node is `x` or `x'` (`one_points`).
3. The other end has not acted, so its rotation is free. If it is the one left for all six rotations, then
   six rotations give at most two nodes; this is impossible (`six_two`).
4. So for some rotation of the other end the middle particle is the one left. It takes the colour `c` in
   the rotations `g` and `g + 3` alike (`mid_opp`), and it names opposite nodes. So `x + x' = 0`. But both
   are neighbours of the end `(-1,0)`, so both would be the origin, where the middle particle stands.

`probe` shows that `OneSearches` is a larger class than `Settled` (`probe_one`, `probe_not_settled`). The
configuration of `probe_not_settled` is made by hand: it is not shown to be reached in a run. `probe` is
not claimed to solve any world.

## The first move of the middle particle (`twoColourSearching_first`)

The schedule is that of `twoColourPush_first`: both ends act together, then the middle particle. The
configuration stays its own image under the half-turn about the middle (`ends_round`). For a walker the
middle particle notices when the ends are gone. For a stayer the ends stop by themselves: an end more than
two hops away sees neither the middle particle nor the other end, and stays (`near_step`). So nobody ever
comes to a node more than three hops away, two such holes cannot be told apart, and the middle particle
moves at some time (`stay_mid_expands`). If nobody has stood on its target `x`, the hole can be there.
Then the ends are left, images of each other, and `sym_false` applies if no clash is reached.
That theorem does not cover ends that are already expanded toward `x`, toward the mirror image of `x` or
toward the middle, so these cases are in the conclusion. So the middle particle can first enter only a
node on which an end stands or has stood, or toward which an end is expanded, unless an end has pushed
toward the middle before.

No table search was made for this file.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace TwoColourSearching

open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourOpens TwoColourPush

/-! ## A survivor that never moves -/

section Pair
variable {P : Algo} {w w' : World} {o o' : Fin 3 → LocalOrientation} {i j : Fin 3}
  {e : ℕ → Silbot.Event (Fin 3)}

/-- A particle that keeps its shape, off the hole, lives on. -/
theorem still_lives {s : State (P.extra + 1)} {q : Node} (ha : s.cfg.alive j = true) (hq : q ≠ w.hole)
    (h : ∀ n, (go P w o e s n).cfg.shape j = ⟨q, none⟩) (n : ℕ) : (go P w o e s n).cfg.alive j = true := by
  induction n with
  | zero => exact ha
  | succ n ih =>
    have h1 := h (n + 1)
    rw [go] at h1 ⊢
    generalize go P w o e s n = z at h1 ih ⊢
    cases he : e n with
    | idle => exact ih
    | look x => simp only [stepS]; split_ifs <;> exact ih
    | move x =>
      rw [he] at h1
      by_cases hx : z.cfg.alive x = true
      swap
      · simp only [stepS, hx]; exact ih
      cases hp : z.pending x with
      | none => simp only [stepS, hx, ↓reduceIte, hp]; exact ih
      | some a =>
        simp only [stepS, hx, ↓reduceIte, hp, actS] at h1 ⊢
        by_cases hjx : j = x
        · subst hjx
          simp only [Function.update_self] at h1 ⊢
          rw [h1]; simpa using hq
        · simp only [Function.update_of_ne hjx]; exact ih

/-- The dead stay dead. -/
theorem dead_go {s : State (P.extra + 1)} {n : ℕ} (h : (go P w o e s n).cfg.alive j = false) (k : ℕ) :
    (go P w o e s (n + k)).cfg.alive j = false := by
  induction k with
  | zero => exact h
  | succ k ih =>
    by_contra hx
    have := alive_step (Bool.not_eq_false _ ▸ hx : (stepS P w o _ _).cfg.alive j = true)
    exact nomatch ih.symm.trans this

/-- A living particle is not on the hole. -/
theorem off_hole (hw : w.Admitted) {s : State (P.extra + 1)} (h : Reached P w o s) (m : Fin 3)
    (hm : s.cfg.alive m = true) : (s.cfg.shape m).head ≠ w.hole := by
  induction h with
  | start => exact hw.start_safe m
  | @step s a _ _ ih =>
    have h0 := ih (alive_step hm)
    cases a with
    | idle => exact h0
    | look x => simp only [stepS]; split_ifs <;> exact h0
    | move x =>
      by_cases hx : s.cfg.alive x = true
      swap
      · simp only [stepS, hx]; exact h0
      cases hp : s.pending x with
      | none => simp only [stepS, hx, ↓reduceIte, hp]; exact h0
      | some a =>
        simp only [stepS, hx, ↓reduceIte, hp, actS] at hm ⊢
        by_cases hmx : m = x
        · subst hmx
          simp only [Function.update_self] at hm ⊢
          simpa using hm
        · simp only [Function.update_of_ne hmx]; exact h0

/-- What a lone contracted survivor names, far from the boundary: a node given by its position and its
rotation. The rule for lone particles does not matter. -/
theorem lone_names {q : Node} (hq : Clear w.area q) (ho : o j = ⟨(o j).rot, false⟩)
    {S : Config (P.extra + 1)} (only : ∀ m, S.alive m = true → m = j) (hs : S.shape j = ⟨q, none⟩)
    (hn : candidates P w.area S j (o j) = {w.hole}) :
    (P.out (seesNobody _)).Nonempty ∧ ∀ l ∈ P.out (seesNobody _), q + Fresh.disp (o j).rot l = w.hole := by
  have hv : look w.area S j (o j) = seesNobody _ := by
    rw [ho]
    exact look_unseen (fun m hm hne => absurd (only m hm) hne) (by rw [hs]) (by rw [hs]; exact hq) _
  unfold candidates at hn
  rw [hv, hs] at hn
  refine ⟨?_, fun l hl' => ?_⟩
  · by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.image_empty] at hn
    exact absurd hn.symm (Finset.singleton_ne_empty _)
  · have := Finset.mem_image_of_mem (walk (o j) q) hl'
    rw [hn, Finset.mem_singleton, ho, Fresh.walk_eq] at this
    exact this

/-- **At most one of two survivors ever moves.** From every reached state with exactly two living
particles, both contracted, and no pending decision, in every fair legal continuation one of the two keeps
its node and never expands. Which one it is may depend on everything, also on the schedule. The survivors
may recolour, and the other one may go anywhere. -/
def OneSearches (P : Algo) : Prop := ∀ (w : World) (o : Fin 3 → LocalOrientation) (s : State (P.extra + 1))
  (i j k : Fin 3), w.Admitted → CommonChirality o → Reached P w o s → i ≠ j → i ≠ k → j ≠ k →
  s.cfg.alive i = true → s.cfg.alive j = true → s.cfg.alive k = false → (s.cfg.shape i).tail = none →
  (s.cfg.shape j).tail = none → (∀ m, s.pending m = none) → ∀ e, Plays P w o s e →
  (∀ n, (go P w o e s n).cfg.shape i = s.cfg.shape i) ∨ ∀ n, (go P w o e s n).cfg.shape j = s.cfg.shape j

/-- The hypothesis `Settled` of `twoColourOpens_compass_fails` is stronger. -/
theorem settled_one (hP : Settled P) : OneSearches P := by
  intro w o s i j k hw _ hr hij hik hjk hi hj hk ti tj hp e _
  refine Or.inl fun n => ((hP.still (w := w) (o := o) hk (fun m hm => ?_) hp e n).2 i hik).2.1
  rcases three hij hik hjk m with rfl | rfl | rfl
  · exact ⟨hi, ti, off_hole hw hr _ hi⟩
  · exact ⟨hj, tj, off_hole hw hr _ hj⟩
  · exact absurd rfl hm

/-- **Two holes for one pair of survivors: a second one dies.** The hypotheses are those of
`second_search`. In one of the two worlds a second particle dies, under every schedule `e` that is legal
in both. -/
theorem second_death (hS : Solves .exact P w) (hS' : Solves .exact P w') (ha : w'.area = w.area)
    (hb : w'.hole ≠ w.hole) (hw : Function.Injective w.start) (hw' : Function.Injective w'.start)
    (ho : CommonChirality o) (ho' : CommonChirality o') (hO : ∀ m, m ≠ i → o' m = o m)
    {s s' : State (P.extra + 1)} (hr : Reached P w o s) (hr' : Reached P w' o' s') (hc : s'.cfg = s.cfg)
    (h : Entry P w o i s) (h' : Entry P w' o' i s')
    (he : Plays P w o (fall P w o i s) e) (he' : Plays P w' o' (fall P w' o' i s') e) :
    ∃ n m, m ≠ i ∧ ((go P w o e (fall P w o i s) n).cfg.alive m = false ∨
      (go P w' o' e (fall P w' o' i s') n).cfg.alive m = false) := by
  by_contra hcon
  have L : ∀ n m, m ≠ i → (go P w o e (fall P w o i s) n).cfg.alive m = true ∧
      (go P w' o' e (fall P w' o' i s') n).cfg.alive m = true := by
    intro n m hm
    refine ⟨?_, ?_⟩ <;> by_contra hx
    · exact hcon ⟨n, m, hm, Or.inl (by simpa using hx)⟩
    · exact hcon ⟨n, m, hm, Or.inr (by simpa using hx)⟩
  clear hcon
  obtain ⟨r1, a1, b1, c1⟩ := h.fall hr
  obtain ⟨r2, a2, b2, c2⟩ := h'.fall hr'
  generalize fall P w o i s = t at he L r1 a1 b1 c1
  generalize fall P w' o' i s' = t' at he' L r2 a2 b2 c2
  have dead : ∀ n, (go P w o e t n).cfg.alive i = false := fun n => by
    have := dead_go (P := P) (w := w) (o := o) (e := e) (n := 0) a1 n
    rwa [Nat.zero_add] at this
  have dead' : ∀ n, (go P w' o' e t' n).cfg.alive i = false := fun n => by
    have := dead_go (P := P) (w := w') (o := o') (e := e) (n := 0) a2 n
    rwa [Nat.zero_add] at this
  have s1 : ∀ n, Sound (go P w o e t n).cfg := by
    intro n
    induction n with
    | zero => exact r1.sound hw ho
    | succ n ih => exact ih.step _
  have s2 : ∀ n, Sound (go P w' o' e t' n).cfg := by
    intro n
    induction n with
    | zero => exact r2.sound hw' ho'
    | succ n ih => exact ih.step _
  have tw : ∀ n, Twin rest (go P w o e t n) (go P w' o' e t' n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun m => ?_, fun m _ => ?_⟩
      · change t'.cfg.alive m = _ ∧ (_ → t'.cfg.shape m = _ ∧ t'.cfg.colour m = _)
        change t'.cfg.alive m = t.cfg.alive m ∧ (t.cfg.alive m = true → t'.cfg.shape m =
          rest.sh (t.cfg.shape m) ∧ t'.cfg.colour m = t.cfg.colour m)
        by_cases hm : m = i
        · subst hm; rw [a1, a2]; exact ⟨rfl, nofun⟩
        · obtain ⟨p1, p2, p3⟩ := b1 m hm
          obtain ⟨q1, q2, q3⟩ := b2 m hm
          rw [p1, p2, p3, q1, q2, q3, hc, rest_sh]
          exact ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩
      · change t'.pending m = (t.pending m).map _
        rw [c1, c2]; rfl
    | succ n ih =>
      have key := step_twin (P := P) (g := rest) (w := w) (w' := w') (o := o) (o' := o')
        (fun x => by rw [ha]; rfl) (s1 n) (s2 n) ih ho (fun m hm => by
          have hne : m ≠ i := by rintro rfl; rw [dead] at hm; exact nomatch hm
          change o' m = ⟨(o m).rot + 0, false⟩
          rw [hO m hne, add_zero, ← ho m]) (e n)
      rw [rest_evt] at key
      refine key fun m => ?_
      change (go P w' o' e t' (n + 1)).cfg.alive m = (go P w o e t (n + 1)).cfg.alive m
      by_cases hm : m = i
      · subst hm; rw [dead, dead']
      · rw [(L (n + 1) m hm).1, (L (n + 1) m hm).2]
  obtain ⟨T, hT⟩ := (r1.good hS ho) e he.1 he.2
  obtain ⟨T', hT'⟩ := (r2.good hS' ho') e he'.1 he'.2
  obtain ⟨m, hmi⟩ : ∃ m, m ≠ i := by clear * -; revert i; decide
  obtain ⟨l1, l2⟩ := L (T + T') m hmi
  have k1 := (hT (T + T') (by omega)).2 m l1
  have k2 := (hT' (T + T') (by omega)).2 m l2
  have hk : o m = ⟨(o m).rot, false⟩ := by rw [← ho m]
  have := candidates_twin (P := P) (g := rest) (A := w.area) (A' := w'.area) (fun x => by rw [ha]; rfl)
    (s1 (T + T')) (s2 (T + T')) (tw (T + T')).1 l1 (o m).rot
  rw [← hk, k1, Finset.image_singleton] at this
  change candidates P w'.area _ m ⟨(o m).rot + 0, false⟩ = {w.hole} at this
  rw [add_zero, ← hk, ← hO m hmi, k2] at this
  exact hb (Finset.singleton_injective this)

/-- A state after a death, however it was reached: the survivor that never moved names the hole. -/
theorem searching_left_lone (hP : OneSearches P) {w : World} {o : Fin 3 → LocalOrientation} {i : Fin 3}
    {e : ℕ → Silbot.Event (Fin 3)} (hS : Solves .exact P w) (hw : w.Admitted)
    (ho : CommonChirality o) {t : State (P.extra + 1)} (hr : Reached P w o t) {u : Fin 3 → Node}
    (hq : ∀ m, m ≠ i → Clear w.area (u m)) (hi : t.cfg.alive i = false)
    (hu : ∀ m, m ≠ i → t.cfg.alive m = true ∧ t.cfg.shape m = ⟨u m, none⟩) (hp : ∀ m, t.pending m = none)
    (he : Plays P w o t e) {n : ℕ} {m : Fin 3} (hm : m ≠ i) (hd : (go P w o e t n).cfg.alive m = false) :
    ∃ j, j ≠ i ∧ (P.out (seesNobody _)).Nonempty ∧
      ∀ l ∈ P.out (seesNobody _), u j + Fresh.disp (o j).rot l = w.hole := by
  obtain ⟨T, hT⟩ := (hr.good hS ho) e he.1 he.2
  have core : ∀ x y, x ≠ y → x ≠ i → y ≠ i → (∀ n, (go P w o e t n).cfg.shape x = t.cfg.shape x) →
      ∃ j, j ≠ i ∧ (P.out (seesNobody _)).Nonempty ∧
        ∀ l ∈ P.out (seesNobody _), u j + Fresh.disp (o j).rot l = w.hole := by
    intro x y hxy hx hy hst
    have st : ∀ n, (go P w o e t n).cfg.shape x = ⟨u x, none⟩ := fun n => by rw [hst, (hu x hx).2]
    have hf : u x ≠ w.hole := by
      have := off_hole hw hr x (hu x hx).1
      rwa [(hu x hx).2] at this
    have lv := still_lives (hu x hx).1 hf st
    have hmy : m = y := by
      rcases three hxy hx hy m with rfl | rfl | rfl
      · rw [lv] at hd; exact nomatch hd
      · rfl
      · exact absurd rfl hm
    subst hmy
    have d1 := dead_go hd T
    have d2 := dead_go (P := P) (w := w) (o := o) (e := e) (n := 0) hi (n + T)
    rw [Nat.zero_add] at d2
    refine ⟨x, hx, lone_names (hq x hx) (by rw [← ho x]) (S := (go P w o e t (n + T)).cfg) (fun z hz => ?_)
      (st _) ((hT (n + T) (by omega)).2 x (lv _))⟩
    rcases three hxy hx hy z with rfl | rfl | rfl
    · rfl
    · rw [d1] at hz; exact nomatch hz
    · rw [d2] at hz; exact nomatch hz
  obtain ⟨x, y, hxy, hx, hy⟩ : ∃ x y, x ≠ y ∧ x ≠ i ∧ y ≠ i := by clear * -; revert i; decide
  rcases hP w o t x y i hw ho hr hxy hx hy (hu x hx).1 (hu y hy).1 hi (by rw [(hu x hx).2])
    (by rw [(hu y hy).2]) hp e he with H | H
  · exact core x y hxy hx hy H
  · exact core y x hxy.symm hy hx H


/-- After a second death, the survivor that never moved names the hole from its position and rotation. -/
theorem left_names (hP : OneSearches P) (hS : Solves .exact P w) (hw : w.Admitted) (ho : CommonChirality o)
    {s : State (P.extra + 1)} (hr : Reached P w o s) (hq : ∀ m, Clear w.area (s.cfg.shape m).head)
    (h : Entry P w o i s) (he : Plays P w o (fall P w o i s) e) {n : ℕ} {m : Fin 3} (hm : m ≠ i)
    (hd : (go P w o e (fall P w o i s) n).cfg.alive m = false) :
    ∃ j, j ≠ i ∧ (P.out (seesNobody _)).Nonempty ∧
      ∀ l ∈ P.out (seesNobody _), (s.cfg.shape j).head + Fresh.disp (o j).rot l = w.hole  := by
  obtain ⟨r1, a1, b1, c1⟩ := h.fall hr
  refine searching_left_lone hP hS hw ho r1 (fun m _ => hq m) a1 ?_ c1 he hm hd
  intro m hm
  refine ⟨(b1 m hm).1, by rw [(b1 m hm).2.1, ← h.flat m]⟩

/-- **Two holes, one searcher.** If the compass of the first victim decides between two holes, and at most
one of two survivors ever moves, then one of the two survivors points at one of these two holes, by its
position and its rotation alone. -/
theorem one_points (hP : OneSearches P) (hS : Solves .exact P w) (hS' : Solves .exact P w')
    (ha : w'.area = w.area) (hb : w'.hole ≠ w.hole) (hw : w.Admitted) (hw' : w'.Admitted)
    (ho : CommonChirality o) (ho' : CommonChirality o') (hO : ∀ m, m ≠ i → o' m = o m)
    {s s' : State (P.extra + 1)} (hr : Reached P w o s) (hr' : Reached P w' o' s') (hc : s'.cfg = s.cfg)
    (hq : ∀ m, Clear w.area (s.cfg.shape m).head) (h : Entry P w o i s) (h' : Entry P w' o' i s') :
    ∃ j, j ≠ i ∧ (P.out (seesNobody _)).Nonempty ∧ ∀ l ∈ P.out (seesNobody _),
      (s.cfg.shape j).head + Fresh.disp (o j).rot l = w.hole ∨
        (s.cfg.shape j).head + Fresh.disp (o j).rot l = w'.hole := by
  obtain ⟨x, y, hxy, hx, hy⟩ : ∃ x y, x ≠ y ∧ x ≠ i ∧ y ≠ i := by clear * -; revert i; decide
  have he : Plays P w o (fall P w o i s) (cyc x y i) :=
    plays_cyc hxy hx hy fun m _ => (h.fall hr).2.2.2 m
  have he' : Plays P w' o' (fall P w' o' i s') (cyc x y i) :=
    plays_cyc hxy hx hy fun m _ => (h'.fall hr').2.2.2 m
  obtain ⟨n, m, hm, hd | hd⟩ := second_death hS hS' ha hb hw.distinct hw'.distinct ho ho' hO hr hr' hc h h' he he'
  · obtain ⟨j, hj, h1, h2⟩ := left_names hP hS hw ho hr hq h he hm hd
    exact ⟨j, hj, h1, fun l hl => Or.inl (h2 l hl)⟩
  · obtain ⟨j, hj, h1, h2⟩ := left_names hP hS' hw' ho' hr' (by rw [hc, ha]; exact hq) h' he' hm hd
    refine ⟨j, hj, h1, fun l hl => Or.inr ?_⟩
    rw [← hO j hj, ← hc]; exact h2 l hl

end Pair

/-! ## Six rotations, two holes -/

theorem disp_two (l : List (ZMod 6)) : Fresh.disp 2 l = Fresh.disp 1 l - Fresh.disp 0 l := by
  have hd : ∀ d, dirVec (2 + d) = dirVec (1 + d) - dirVec (0 + d) := by decide
  induction l with
  | nil => simp [Fresh.disp]
  | cons d l ih =>
    simp only [Fresh.disp, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, hd]; abel

theorem six_two {y y' a b : Node} (hy : y ≠ 0) (hy' : y' ≠ 0) (h0 : a = y ∨ a = y') (h3 : -a = y ∨ -a = y')
    (h1 : b = y ∨ b = y') (h4 : -b = y ∨ -b = y') (h2 : b - a = y ∨ b - a = y') : False := by
  obtain ⟨y1, y2⟩ := y
  obtain ⟨z1, z2⟩ := y'
  obtain ⟨a1, a2⟩ := a
  obtain ⟨b1, b2⟩ := b
  simp only [Prod.mk.injEq, Prod.neg_mk, Prod.mk_sub_mk, ne_eq, Prod.mk_eq_zero] at *
  omega

/-- The middle of the straight start sees the same in opposite rotations. -/
theorem mid_opp {P : Algo} {g : ZMod 6} {c : Option (Fin (P.extra + 1))}
    (h : midDoes P g 0 0 = (c, .stay)) : midDoes P (g + 3) 0 0 = (c, .stay) := by
  have hF : ∀ x, Fresh.field.Has (0 - x) ↔ Fresh.field.Has x := by
    intro x
    simp only [Area.Has, Fresh.field, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero]
    omega
  have tw : TwinC (halfTurn 0 0 2) (TwoColourClash.row P 0 0) (TwoColourClash.row P 0 0) := by
    intro m
    refine ⟨rfl, fun _ => ?_⟩
    fin_cases m <;> exact ⟨by simp [TwoColourClash.row, halfTurn, Motion.sh, rowStart, Equiv.swap_apply_def], rfl⟩
  have := decision_twin (P := P) (g := halfTurn 0 0 2) hF (row_sound 0 0) (row_sound 0 0) tw (i := 1) rfl g
  change midDoes P (g + 3) 0 0 = ((midDoes P g 0 0).1, _ ) at this
  rw [this]
  change _ = _
  have h2 : decision P Fresh.field (TwoColourClash.row P 0 0) 1 ⟨g, false⟩ = (c, .stay) := h
  rw [h, h2]; rfl

end TwoColourSearching

/-- **A class that fails: openings that use the compass, with at most one survivor that searches.** On the
straight start the middle particle first changes its colour (for some rotation `g`). Then an end, whose
neighbour has colour `c` and whose other end has colour 0, goes to the free node `x` in rotation `f` and
to another free node `x'` in rotation `f'`. If at most one of two survivors ever moves, the algorithm
fails. Any number of colours; no hypothesis on lone particles or on clashes. -/
theorem twoColourSearching_one_fails (P : Algo) (hP : TwoColourSearching.OneSearches P) (f f' g : ZMod 6)
    (c : Fin (P.extra + 1)) {x x' : Node} (hx : Fresh.Free x) (hx' : Fresh.Free x') (hne : x' ≠ x)
    (hm : TwoColourClash.midDoes P g 0 0 = (some c, .stay))
    (h : (TwoColourClash.endDoes P f 0 c).2 = .toward x)
    (h' : (TwoColourClash.endDoes P f' 0 c).2 = .toward x') : ∃ w : World, w.Admitted ∧ ¬ Solves .exact P w := by
  open TwoColourSearching TwoColourOpens TwoColourClash TwoColourExact in
  by_contra hcon
  push Not at hcon
  let o : ZMod 6 → ZMod 6 → ZMod 6 → Fin 3 → LocalOrientation :=
    fun a γ ρ => ![⟨a, false⟩, ⟨γ, false⟩, ⟨ρ, false⟩]
  have ho : ∀ a γ ρ, CommonChirality (o a γ ρ) := by
    intro a γ ρ m; fin_cases m <;> rfl
  have a1 := line_admitted hx
  have a2 := line_admitted hx'
  have mid : ∀ γ, γ = g ∨ γ = g + 3 → midDoes P γ 0 0 = (some c, .stay) := by
    rintro γ (rfl | rfl)
    · exact hm
    · exact mid_opp hm
  have key : ∀ γ ρ, (γ = g ∨ γ = g + 3) → (P.out (seesNobody _)).Nonempty ∧ ∀ l ∈ P.out (seesNobody _),
      (Fresh.disp γ l = x ∨ Fresh.disp γ l = x') ∨
        ((1, 0) + Fresh.disp ρ l = x ∨ (1, 0) + Fresh.disp ρ l = x') := by
    intro γ ρ hγ
    obtain ⟨j, hj, h1, h2⟩ := one_points hP (w := Fresh.line x) (w' := Fresh.line x') (o := o f γ ρ)
      (o' := o f' γ ρ) (i := 0) (hcon _ a1) (hcon _ a2) rfl hne a1 a2 (ho _ _ _) (ho _ _ _) (by
        intro m hm
        fin_cases m
        · exact absurd rfl hm
        · rfl
        · rfl) (reach_row hx (o f γ ρ) (mid γ hγ)) (reach_row hx' (o f' γ ρ) (mid γ hγ)) rfl field_clear
      (entry_row hx h) (entry_row hx' h')
    refine ⟨h1, fun l hl => ?_⟩
    have := h2 l hl
    fin_cases j
    · exact absurd rfl hj
    · left
      change (0 : Node) + Fresh.disp γ l = x ∨ (0 : Node) + Fresh.disp γ l = x' at this
      rwa [zero_add] at this
    · exact Or.inr this
  obtain ⟨l, hl⟩ := (key g 0 (Or.inl rfl)).1
  have k := fun γ ρ hγ => (key γ ρ hγ).2 l hl
  have x0 : x ≠ 0 := hx.2.2.1
  have x0' : x' ≠ 0 := hx'.2.2.1
  by_cases hM : ∀ γ, (γ = g ∨ γ = g + 3) → Fresh.disp γ l = x ∨ Fresh.disp γ l = x'
  · -- the middle never moves: the two holes are opposite, but both are next to the end
    have b1 := hM g (Or.inl rfl)
    have b2 := hM (g + 3) (Or.inr rfl)
    rw [Fresh.disp_opp] at b2
    have hs : x + x' = 0 := by
      rcases b1 with b1 | b1 <;> rcases b2 with b2 | b2
      · exact absurd (b1.symm.trans (by rw [← b2, neg_neg])) (TwoColourPush.ne_neg x0)
      · rw [← b1, ← b2]; abel
      · rw [← b1, ← b2]; abel
      · exact absurd (b1.symm.trans (by rw [← b2, neg_neg])) (TwoColourPush.ne_neg x0')
    obtain ⟨a, ha⟩ := TwoColourWalkers.toward_next h
    obtain ⟨b, hb⟩ := TwoColourWalkers.toward_next h'
    have fin : ∀ a b : ZMod 6, ((-1, 0) : Node) + dirVec a + ((-1, 0) + dirVec b) = 0 →
        ((-1, 0) : Node) + dirVec a = 0 := by decide
    change x = (-1, 0) + dirVec a at ha
    change x' = (-1, 0) + dirVec b at hb
    exact x0 (ha.trans (fin a b (by rw [← ha, ← hb]; exact hs)))
  · -- the other end never moves: its six rotations give more than two nodes
    push Not at hM
    obtain ⟨γ, hγ, n1, n2⟩ := hM
    have q : ∀ ρ, Fresh.disp ρ l = x - (1, 0) ∨ Fresh.disp ρ l = x' - (1, 0) := by
      intro ρ
      rcases (k γ ρ hγ).resolve_left (not_or.2 ⟨n1, n2⟩) with h | h
      · exact Or.inl (by rw [← h]; abel)
      · exact Or.inr (by rw [← h]; abel)
    have q3 := q (0 + 3)
    have q4 := q (1 + 3)
    have q2 := q 2
    rw [Fresh.disp_opp] at q3 q4
    rw [disp_two] at q2
    exact six_two (sub_ne_zero.2 hx.2.2.2) (sub_ne_zero.2 hx'.2.2.2) (q 0) q3 (q 1) q4 q2

namespace TwoColourSearching

open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourOpens TwoColourPush

/-! ## A rule of this class whose survivors go on searching -/

/-- A particle between two others of colour 0 takes colour 1. A particle whose neighbour in its own
direction 0 or 1 has colour 1 expands, in direction 1 or 3. Everybody else stays. -/
def probeRule (v : View 2) : Option (Fin 2) × Silbot.Action :=
  if ∃ a, v.near a = .contracted 0 ∧ v.near (a + 3) = .contracted 0 then (some 1, .stay)
  else if v.near 0 = .contracted 1 then (none, .expand 1)
  else if v.near 1 = .contracted 1 then (none, .expand 3)
  else (none, .stay)

/-- The algorithm with this rule, and the output rule of `relay`. Nothing is claimed about what it solves. -/
abbrev probe : Algo := ⟨1, probeRule, relayOut⟩

theorem probe_does (A : Area) (s : Config 2) (i : Fin 3) (ρ : ZMod 6) :
    ((decision probe A s i ⟨ρ, false⟩).1 = none ∨ ((decision probe A s i ⟨ρ, false⟩).1 = some 1 ∧
      ∃ m n, m ≠ n ∧ m ≠ i ∧ n ≠ i ∧ s.colour m = 0 ∧ s.colour n = 0 ∧
        (s.shape m).head + (s.shape n).head = (s.shape i).head + (s.shape i).head)) ∧
    ((decision probe A s i ⟨ρ, false⟩).2 = .stay ∨ ∃ m, m ≠ i ∧ s.colour m = 1) := by
  have see : ∀ {a : ZMod 6}, (look A s i ⟨ρ, false⟩).near a = .contracted 1 → ∃ m, m ≠ i ∧ s.colour m = 1 := by
    intro a h
    obtain ⟨m, -, h2, h3, h4⟩ := cell_live h
    exact ⟨m, by rintro rfl; exact h3 h2.symm, h4⟩
  unfold decision
  split_ifs
  swap
  · exact ⟨Or.inl rfl, Or.inl rfl⟩
  change ((probeRule _).1 = none ∨ ((probeRule _).1 = some 1 ∧ _)) ∧ (resolve _ _ _ (probeRule _).2 = _ ∨ _)
  unfold probeRule
  split_ifs with h1 h2 h3
  · refine ⟨Or.inr ⟨rfl, ?_⟩, Or.inl rfl⟩
    obtain ⟨a, ha, hb⟩ := h1
    obtain ⟨m, -, m2, m3, m4⟩ := cell_live ha
    obtain ⟨n, -, n2, n3, n4⟩ := cell_live hb
    simp only [LocalOrientation.toGlobal, Bool.false_eq_true, ↓reduceIte] at m2 m3 n2 n3
    rw [← add_assoc, dirVec_add_three] at n2 n3
    have hv := Fresh.dirVec_ne (ρ + a)
    refine ⟨m, n, ?_, by rintro rfl; exact m3 m2.symm, by rintro rfl; exact n3 n2.symm, m4, n4, ?_⟩
    · rintro rfl
      exact ne_neg hv (add_left_cancel (m2.symm.trans n2))
    · rw [m2, n2]; abel
  · exact ⟨Or.inl rfl, Or.inr (see h2)⟩
  · exact ⟨Or.inl rfl, Or.inr (see h3)⟩
  · exact ⟨Or.inl rfl, Or.inl rfl⟩

/-- Particle `m` has colour 1 and stands on its start node; the others have colour 0 for ever. -/
structure Marked (w : World) (m : Fin 3) (s : State 2) : Prop where
  live : s.cfg.alive m = true
  col : s.cfg.colour m = 1
  pos : s.cfg.shape m = ⟨w.start m, none⟩
  pen : ∀ a, s.pending m = some a → a.2 = .stay ∧ (a.1 = none ∨ a.1 = some 1)
  others : ∀ j, j ≠ m → s.cfg.colour j = 0 ∧ ∀ a, s.pending j = some a → a.1 = none

theorem Marked.step {w : World} (hw : w.Admitted) {o : Fin 3 → LocalOrientation} (ho : CommonChirality o)
    {m : Fin 3} {s : State 2} (h : Marked w m s) (e : Silbot.Event (Fin 3)) :
    Marked w m (stepS probe w o s e) := by
  cases e with
  | idle => exact h
  | look x =>
    simp only [stepS]
    split_ifs with hx
    swap
    · exact h
    have hd := probe_does w.area s.cfg x (o x).rot
    rw [← oriented (ho x)] at hd
    refine ⟨h.live, h.col, h.pos, fun a ha => ?_, fun j hj => ⟨(h.others j hj).1, fun a ha => ?_⟩⟩
    · by_cases hmx : m = x
      · subst hmx
        simp only [Function.update_self, Option.some.injEq] at ha
        rw [← ha]
        refine ⟨hd.2.resolve_right ?_, hd.1.imp id fun h => h.1⟩
        rintro ⟨n, n1, n2⟩
        rw [(h.others n n1).1] at n2
        exact absurd n2 (by decide)
      · simp only [Function.update_of_ne hmx] at ha; exact h.pen a ha
    · by_cases hjx : j = x
      · subst hjx
        simp only [Function.update_self, Option.some.injEq] at ha
        rw [← ha]
        refine hd.1.resolve_right ?_
        rintro ⟨-, n, n', n1, n2, n3, n4, n5, -⟩
        have : m = n ∨ m = n' := by
          clear * - n1 n2 n3 hj
          revert m n n' j; decide
        rcases this with rfl | rfl
        · rw [h.col] at n4; exact absurd n4 (by decide)
        · rw [h.col] at n5; exact absurd n5 (by decide)
      · simp only [Function.update_of_ne hjx] at ha; exact (h.others j hj).2 a ha
  | move x =>
    simp only [stepS]
    split_ifs with hx
    swap
    · exact h
    cases hp : s.pending x with
    | none => exact h
    | some a =>
      by_cases hmx : m = x
      · subst hmx
        obtain ⟨p1, p2⟩ := h.pen a hp
        have hs : mvS s.cfg m a.2 = ⟨w.start m, none⟩ := by rw [p1]; exact mv_stay h.pos
        refine ⟨?_, ?_, ?_, ?_, fun j hj => ?_⟩
        · simp only [actS, Function.update_self, hs]; simpa using hw.start_safe m
        · simp only [actS, Function.update_self, h.col]
          rcases p2 with p2 | p2 <;> rw [p2] <;> rfl
        · simp only [actS, Function.update_self, hs]
        · simp only [Function.update_self]; exact nofun
        · simp only [actS, Function.update_of_ne hj]; exact h.others j hj
      · refine ⟨?_, ?_, ?_, ?_, fun j hj => ?_⟩
        · simp only [actS, Function.update_of_ne hmx]; exact h.live
        · simp only [actS, Function.update_of_ne hmx]; exact h.col
        · simp only [actS, Function.update_of_ne hmx]; exact h.pos
        · simp only [Function.update_of_ne hmx]; exact h.pen
        · by_cases hjx : j = x
          · subst hjx
            simp only [actS, Function.update_self]
            rw [(h.others j hj).2 a hp, (h.others j hj).1]
            exact ⟨rfl, nofun⟩
          · simp only [actS, Function.update_of_ne hjx]; exact h.others j hj

/-- Before the first change of colour nothing has happened; afterwards one particle is marked. -/
theorem probe_reached {w : World} (hw : w.Admitted) {o : Fin 3 → LocalOrientation} (ho : CommonChirality o)
    {s : State (probe.extra + 1)} (h : Reached probe w o s) :
    (s.cfg = (initial probe w).cfg ∧ ∀ j a, s.pending j = some a →
      a = decision probe w.area (initial probe w).cfg j (o j)) ∨ ∃ m, Marked w m s := by
  have hd : ∀ x, _ := fun x => probe_does w.area (initial probe w).cfg x (o x).rot
  simp only [← oriented (ho _)] at hd
  have quiet : ∀ x, (decision probe w.area (initial probe w).cfg x (o x)).2 = .stay := fun x =>
    (hd x).2.resolve_right fun ⟨m, _, hm⟩ => absurd (show (0 : Fin 2) = 1 from hm) (by decide)
  induction h with
  | start => exact Or.inl ⟨rfl, nofun⟩
  | @step s e _ _ ih =>
    rcases ih with ⟨h1, h2⟩ | ⟨m, hm⟩
    swap
    · exact Or.inr ⟨m, hm.step hw ho e⟩
    cases e with
    | idle => exact Or.inl ⟨h1, h2⟩
    | look x =>
      left
      simp only [stepS]
      split_ifs
      swap
      · exact ⟨h1, h2⟩
      refine ⟨h1, fun j a ha => ?_⟩
      by_cases hjx : j = x
      · subst hjx
        simp only [Function.update_self, Option.some.injEq] at ha
        rw [← ha, h1]
      · simp only [Function.update_of_ne hjx] at ha; exact h2 j a ha
    | move x =>
      simp only [stepS]
      split_ifs with hx
      swap
      · exact Or.inl ⟨h1, h2⟩
      cases hp : s.pending x with
      | none => exact Or.inl ⟨h1, h2⟩
      | some a =>
        have ha := h2 x a hp
        have a2 : a.2 = .stay := by rw [ha]; exact quiet x
        have hsh : ∀ m, s.cfg.shape m = ⟨w.start m, none⟩ := fun m => by rw [h1]; rfl
        have hcol : ∀ m, s.cfg.colour m = 0 := fun m => by rw [h1]; rfl
        have hact : actS s.cfg w.hole x a = ⟨s.cfg.shape, Function.update s.cfg.colour x (a.1.getD 0),
            s.cfg.alive⟩ := by
          have := TwoColourClash.act_stay (b := w.hole) hx (hsh x) (hw.start_safe x) a.1
          rw [← a2, hcol] at this
          exact this
        simp only [hact]
        rcases (hd x).1 with hn | ⟨hn, m, n, k1, k2, k3, -, -, k4⟩
        · left
          rw [← ha] at hn
          refine ⟨?_, fun j b hb => ?_⟩
          · rw [hn, Option.getD_none, ← hcol x, Function.update_eq_self]; exact h1
          · by_cases hjx : j = x
            · subst hjx; simp only [Function.update_self] at hb; exact nomatch hb
            · simp only [Function.update_of_ne hjx] at hb; exact h2 j b hb
        · right
          rw [← ha] at hn
          refine ⟨x, hx, ?_, hsh x, ?_, fun j hj => ⟨?_, fun b hb => ?_⟩⟩
          · simp only [Function.update_self, hn]; rfl
          · simp only [Function.update_self]; exact nofun
          · simp only [Function.update_of_ne hj]; exact hcol j
          · simp only [Function.update_of_ne hj] at hb
            rw [h2 j b hb]
            refine (hd j).1.resolve_right ?_
            rintro ⟨-, m', n', q1, q2, q3, -, -, q4⟩
            change w.start m + w.start n = w.start x + w.start x at k4
            change w.start m' + w.start n' = w.start j + w.start j at q4
            refine hj (hw.distinct ?_)
            obtain ⟨z, zx, zj, e1, e2⟩ : ∃ z, z ≠ x ∧ z ≠ j ∧ ((m = j ∧ n = z) ∨ (m = z ∧ n = j)) ∧
                ((m' = x ∧ n' = z) ∨ (m' = z ∧ n' = x)) := by
              clear * - k1 k2 k3 q1 q2 q3 hj
              revert x j m n m' n'; decide
            have f1 : w.start j + w.start z = w.start x + w.start x := by
              rcases e1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact k4
              · rw [add_comm]; exact k4
            have f2 : w.start x + w.start z = w.start j + w.start j := by
              rcases e2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact q4
              · rw [add_comm]; exact q4
            have g1 := congrArg Prod.fst f1
            have g2 := congrArg Prod.snd f1
            have g3 := congrArg Prod.fst f2
            have g4 := congrArg Prod.snd f2
            simp only [Prod.fst_add, Prod.snd_add] at g1 g2 g3 g4
            exact Prod.ext (by omega) (by omega)

/-- With `probe` the survivor of colour 1 never moves. -/
theorem probe_one : OneSearches probe := by
  intro w o s i j k hw ho hr hij hik hjk hi hj hk _ _ _ e _
  rcases probe_reached hw ho hr with ⟨h1, -⟩ | ⟨m, hm⟩
  · rw [h1] at hk; exact nomatch hk
  have go_m : ∀ n, Marked w m (go probe w o e s n) := by
    intro n
    induction n with
    | zero => exact hm
    | succ n ih => exact ih.step hw ho _
  have hst : ∀ n, (go probe w o e s n).cfg.shape m = s.cfg.shape m := fun n => by rw [(go_m n).pos, hm.pos]
  rcases three hij hik hjk m with rfl | rfl | rfl
  · exact Or.inl hst
  · exact Or.inr hst
  · have := hm.live
    rw [hk] at this; exact nomatch this

theorem probe_stays : (probe.rule (seesNobody _)).2 = .stay := by
  have h1 : ¬ ∃ a, (seesNobody 2).near a = .contracted 0 ∧ (seesNobody 2).near (a + 3) = .contracted 0 := by
    decide
  have h2 : ¬ (seesNobody 2).near 0 = .contracted 1 := by decide
  have h3 : ¬ (seesNobody 2).near 1 = .contracted 1 := by decide
  change (probeRule (seesNobody 2)).2 = _
  unfold probeRule
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]

/-- `probe` is not settled: next to a survivor of colour 1 the other one expands. -/
theorem probe_not_settled : ¬ Settled probe := by
  intro h
  have := h Fresh.field ⟨![⟨(0, 0), none⟩, ⟨(1, 0), none⟩, ⟨(0, 5), none⟩], ![0, 1, 0], ![true, true, false]⟩
    ⟨0, false⟩ 0 1 2 (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl
  revert this
  decide +kernel

theorem probe_fails : ∃ w : World, w.Admitted ∧ ¬ Solves .exact probe w := by
  have h1 : midDoes probe 0 0 0 = (some 1, .stay) := by decide +kernel
  have h2 : (endDoes probe 0 0 1).2 = .toward (-1, 1) := by decide +kernel
  have h3 : (endDoes probe 5 0 1).2 = .toward (-2, 1) := by decide +kernel
  exact twoColourSearching_one_fails probe probe_one 0 5 0 1 (by decide) (by decide) (by decide) h1 h2 h3

end TwoColourSearching

/-- **The class is larger than that of `twoColourOpens_compass_fails`**: `probe` has two colours, a
particle that sees nobody stays, at most one of two survivors moves, but two survivors are not settled;
and `twoColourSearching_one_fails` applies to it. -/
theorem twoColourSearching_probe : TwoColourSearching.probe.colours = 2 ∧
    (TwoColourSearching.probe.rule (TwoColourExact.seesNobody _)).2 = .stay ∧
    TwoColourSearching.OneSearches TwoColourSearching.probe ∧
    ¬ TwoColourOpens.Settled TwoColourSearching.probe ∧
    ∃ w : World, w.Admitted ∧ ¬ Solves .exact TwoColourSearching.probe w :=
  ⟨rfl, TwoColourSearching.probe_stays, TwoColourSearching.probe_one, TwoColourSearching.probe_not_settled,
    TwoColourSearching.probe_fails⟩

namespace TwoColourSearching

open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourOpens TwoColourPush

/-! ## Stayers: the ends stay near the middle until it moves -/

section Ends
variable {P : Algo} {A : Area} {o : Fin 3 → LocalOrientation} {p : Node} {t : Option Node}

/-- The end is within three hops of the middle, and within two if it is expanded. -/
def Near (p : Node) (t : Option Node) : Prop := Fresh.Box 3 p ∧ (t ≠ none → Fresh.Box 2 p)

/-- Only its own move changes the shape of a particle. -/
theorem shape_kept {w : World} {s : State (P.extra + 1)} {a : Silbot.Event (Fin 3)} {j : Fin 3}
    (h : a ≠ .move j) : (stepS P w o s a).cfg.shape j = s.cfg.shape j := by
  cases a with
  | idle => rfl
  | look i => simp only [stepS]; split_ifs <;> rfl
  | move i =>
    have hi : j ≠ i := fun he => h (by rw [he])
    simp only [stepS]
    split_ifs
    · cases s.pending i with
      | none => rfl
      | some x => exact Function.update_of_ne hi _ _
    · rfl

theorem shape_inj {a b : Node} {s t : Option Node} (h : (⟨a, s⟩ : Silbot.Shape) = ⟨b, t⟩) : a = b ∧ s = t :=
  ⟨congrArg (fun S : Silbot.Shape => S.head) h, congrArg (fun S : Silbot.Shape => S.tail) h⟩

/-- Where the end `0` is after both ends have acted together. -/
theorem end_shape (u m : Fin (P.extra + 1)) (st : Fin 3 → Node) (b : Node) :
    (stepS P ⟨A, b, st⟩ o (stepS P ⟨A, b, st⟩ o (stepS P ⟨A, b, st⟩ o (stepS P ⟨A, b, st⟩ o
        ⟨bal p t u m, fun _ => none⟩ (.look 0)) (.look 2)) (.move 0)) (.move 2)).cfg.shape 0 =
      mvS (bal p t u m) 0 (decision P A (bal p t u m) 0 (o 0)).2 := by
  have h20 : (Silbot.Event.move (2 : Fin 3)) ≠ .move 0 := fun h => absurd (Silbot.Event.move.inj h) (by decide)
  rw [shape_kept h20, look_at (i := 0) rfl rfl rfl, look_at (i := 2) rfl rfl rfl,
    move_at (i := 0) (a := decision P A (bal p t u m) 0 (o 0)) rfl rfl rfl]
  simp only [Function.update_self]

/-- **An end of a stayer that has lost sight of the others stays**, so the ends stay near. -/
theorem near_step (hP : (P.rule (seesNobody _)).2 = .stay) (ho : CommonChirality o) (hc : Clear A p)
    (hf : Fit p t) (hn : Near p t) {u m : Fin (P.extra + 1)} {p' : Node} {t' : Option Node}
    (h : mvS (bal p t u m) 0 (decision P A (bal p t u m) 0 (o 0)).2 = ⟨p', t'⟩) : Near p' t' := by
  cases t with
  | some x =>
    have b2 := hn.2 nofun
    obtain ⟨d, hx⟩ := hf.next x rfl
    change (if Full (bal p (some x) u m) x then (⟨p, some x⟩ : Silbot.Shape) else ⟨x, none⟩) = _ at h
    split_ifs at h
    · obtain ⟨rfl, rfl⟩ := shape_inj h
      exact hn
    · obtain ⟨rfl, rfl⟩ := shape_inj h
      exact ⟨by rw [hx]; exact b2.add d, fun h => absurd rfl h⟩
  | none =>
    cases hd : (decision P A (bal p none u m) 0 (o 0)).2 with
    | stay =>
      rw [hd, mv_stay (p := p) rfl] at h
      obtain ⟨rfl, rfl⟩ := shape_inj h
      exact hn
    | toward x =>
      have b2 : Fresh.Box 2 p := by
        by_contra hb
        have hl : look A (bal p none u m) 0 (o 0) = seesNobody _ := by
          rw [oriented (ho 0)]
          refine look_unseen (fun j _ hj hN => hb ?_) rfl hc _
          have := inN2_box hN
          obtain rfl | rfl | rfl := TwoColourTurn.three j
          · exact absurd rfl hj
          · change Fresh.Box 2 (0 - p) at this
            simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub, Prod.fst_zero, Prod.snd_zero] at this ⊢
            omega
          · change Fresh.Box 2 (-p - p) at this
            simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub, Prod.fst_neg, Prod.snd_neg] at this ⊢
            omega
        unfold decision at hd
        rw [ite_eq_left (show ((bal p none u m).shape 0).tail = none from rfl), hl] at hd
        simp only [hP, resolve] at hd
        exact nomatch hd
      have hp : (mvS (bal p none u m) 0 (.toward x)).head = p := by
        unfold mvS
        change (if _ then (⟨p, some x⟩ : Silbot.Shape) else ⟨p, none⟩).head = p
        split_ifs <;> rfl
      rw [hd] at h
      rw [h] at hp
      obtain rfl : p' = p := hp
      exact ⟨hn.1, fun _ => b2⟩

end Ends

variable {P : Algo} {o : Fin 3 → LocalOrientation}

/-- **The middle particle of a stayer expands at some time**, if the algorithm wins for two places of the
hole that are more than three hops away. The same statement for walkers is `mid_expands`. -/
theorem stay_mid_expands (hP : (P.rule (seesNobody _)).2 = .stay) (ho : CommonChirality o)
    (hopp : (o 2).rot = (o 0).rot + 3) (R : ℕ) (d : ZMod 6)
    (hS : ∀ b, b = (0, 5) ∨ b = (0, 6) → Solves .exact P ⟨wide R, b, line d⟩) :
    ∃ n p t u m x, Fit p t ∧ Before P o ⟨wide R, (0, 5), line d⟩ n (bal p t u m) ∧
      (decision P (wide R) (bal p t u m) 1 (o 1)).2 = .toward x := by
  by_contra hcon
  have stuck : ∀ n p t u m, Fit p t → Before P o ⟨wide R, (0, 5), line d⟩ n (bal p t u m) →
      (decision P (wide R) (bal p t u m) 1 (o 1)).2 = .stay := by
    intro n p t u m hf hB
    cases h : (decision P (wide R) (bal p t u m) 1 (o 1)).2 with
    | stay => rfl
    | toward x => exact absurd ⟨n, p, t, u, m, x, hf, hB, h⟩ hcon
  have inv : ∀ n, ∃ p t u m, Fit p t ∧ Near p t ∧ (∀ b, b = (0, 5) ∨ b = (0, 6) →
      go P ⟨wide R, b, line d⟩ o beat (initial P ⟨wide R, b, line d⟩) (6 * n) =
        ⟨bal p t u m, fun _ => none⟩) ∧ ∀ v ≤ 6 * n, (go P ⟨wide R, (0, 5), line d⟩ o beat
        (initial P ⟨wide R, (0, 5), line d⟩) v).cfg.shape 1 = ⟨0, none⟩ := by
    intro n
    induction n with
    | zero =>
      refine ⟨-dirVec d, none, 0, 0, ⟨neg_ne_zero.2 (Fresh.dirVec_ne d), nofun⟩,
        ⟨(line_box d 0).mono (by norm_num), fun h => absurd rfl h⟩, fun b _ => initial_bal P _ b d,
        fun v hv => ?_⟩
      obtain rfl : v = 0 := by omega
      rfl
    | succ n ih =>
      obtain ⟨p, t, u, m, hf, hp, hgo, hmid⟩ := ih
      obtain ⟨e0, e1, e2, e3, e4, e5⟩ := beat_at n
      obtain ⟨p', t', u', hf', hp', hr⟩ := ends_round (P := P) (wide_turn R) ho hopp hf u m
      have b3 : Fresh.Box 3 p' := by
        rcases hp' with rfl | h
        · exact hp.1
        · obtain ⟨a, rfl⟩ := hf.next p' h
          exact (hp.2 (by rw [h]; exact nofun)).add a
      have off : ∀ b, b = ((0, 5) : Node) ∨ b = (0, 6) → p' ≠ b ∧ -p' ≠ b := by
        intro b hb
        simp only [Fresh.Box] at b3
        constructor <;> rintro he <;> rcases hb with rfl | rfl <;>
          · have := congrArg Prod.snd he
            simp only [Prod.snd_neg] at this
            omega
      have near' : Near p' t' := by
        have hc : Clear (wide R) p := by
          intro v hv
          have := hp.1
          apply wide_has
          simp only [Fresh.Box, Prod.fst_add, Prod.snd_add] at this hv ⊢
          omega
        refine near_step hP ho hc hf hp (u := u) (m := m) ?_
        rw [← end_shape (A := wide R) (o := o) u m (line d) (0, 5),
          hr (line d) (0, 5) (off _ (Or.inl rfl)).1 (off _ (Or.inl rfl)).2]
        rfl
      have s4 : ∀ b, b = (0, 5) ∨ b = (0, 6) →
          go P ⟨wide R, b, line d⟩ o beat (initial P ⟨wide R, b, line d⟩) (6 * n + 4) =
            ⟨bal p' t' u' m, fun _ => none⟩ := by
        intro b hb
        rw [← hr (line d) b (off b hb).1 (off b hb).2, ← hgo b hb]
        simp only [go, e0, e1, e2, e3]
      have m4 : ∀ v ≤ 6 * n + 4, (go P ⟨wide R, (0, 5), line d⟩ o beat
          (initial P ⟨wide R, (0, 5), line d⟩) v).cfg.shape 1 = ⟨0, none⟩ := by
        intro v hv
        obtain hv | rfl | rfl | rfl | rfl : v ≤ 6 * n ∨ v = 6 * n + 1 ∨ v = 6 * n + 2 ∨ v = 6 * n + 3 ∨
          v = 6 * n + 4 := by omega
        · exact hmid v hv
        all_goals
          simp only [go, e0, e1, e2, e3]
          repeat rw [mid_kept (by simp)]
          exact hmid _ le_rfl
      have hst := stuck n p' t' u' m hf' ⟨s4 _ (Or.inl rfl), m4⟩
      obtain ⟨k, hk⟩ : ∃ k, decision P (wide R) (bal p' t' u' m) 1 (o 1) = (k, .stay) := ⟨_, Prod.ext rfl hst⟩
      have s6 : ∀ b, b = (0, 5) ∨ b = (0, 6) →
          go P ⟨wide R, b, line d⟩ o beat (initial P ⟨wide R, b, line d⟩) (6 * (n + 1)) =
            ⟨bal p' t' u' (k.getD m), fun _ => none⟩ := by
        intro b hb
        rw [← mid_round hk (line d) (b := b) (by rcases hb with rfl | rfl <;> decide), ← s4 b hb]
        change go P _ o beat _ (6 * n + 4 + 1 + 1) = _
        rw [go, go, e4, e5]
      refine ⟨p', t', u', k.getD m, hf', near', s6, fun v hv => ?_⟩
      obtain hv | rfl | rfl : v ≤ 6 * n + 4 ∨ v = 6 * n + 4 + 1 ∨ v = 6 * (n + 1) := by omega
      · exact m4 v hv
      · rw [go, e4, mid_kept (by simp)]; exact m4 _ le_rfl
      · rw [s6 _ (Or.inl rfl)]; rfl
  have win : ∀ b, b = (0, 5) ∨ b = (0, 6) → ∃ T, ∀ v ≥ T, Named P ⟨wide R, b, line d⟩ o
      (go P ⟨wide R, b, line d⟩ o beat (initial P ⟨wide R, b, line d⟩) v) := fun b hb =>
    ((Reached.start (P := P) (w := ⟨wide R, b, line d⟩) (o := o)).good (hS b hb) ho).cyc (by decide)
      (by decide) (by decide) fun _ _ => rfl
  obtain ⟨T, hT⟩ := win _ (Or.inl rfl)
  obtain ⟨T', hT'⟩ := win _ (Or.inr rfl)
  obtain ⟨p, t, u, m, -, -, hgo, -⟩ := inv (T + T')
  have n1 := hT (6 * (T + T')) (by omega)
  have n2 := hT' (6 * (T + T')) (by omega)
  rw [hgo _ (Or.inl rfl)] at n1
  rw [hgo _ (Or.inr rfl)] at n2
  have := (n1.2 0 rfl).symm.trans (n2.2 0 rfl)
  exact absurd (show ((0, 5) : Node) = (0, 6) from Finset.singleton_injective this) (by decide)

end TwoColourSearching

open TwoColourPush in
/-- **What the middle particle of a stayer can enter first.** Let `P` be a stayer that solves every
admitted world and has no clash that a run reaches; any number of colours. On a straight start along `d`
whose ends have opposite frames, let both ends always act together, and then the middle particle. Then at
some time, everybody being alive and the middle particle not having moved before, it looks and decides to
expand toward a node `x`, and
* an end stands on `x` (a push), or an end is expanded toward `x`, or an end is expanded toward the
  middle particle (it has pushed); or
* an end has stood on `x` before. -/
theorem twoColourSearching_first (P : Algo) (hP : (P.rule (TwoColourExact.seesNobody _)).2 = .stay)
    (hC : ¬ TwoColourClash.ClashReached P) (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (d : ZMod 6) {o : Fin 3 → LocalOrientation} (ho : CommonChirality o)
    (hopp : (o 2).rot = (o 0).rot + 3) :
    ∃ w : World, w.Admitted ∧ w.start = ![-dirVec d, 0, dirVec d] ∧ ∃ r, Admissible P w r ∧ r.orient = o ∧
      ∃ t x, r.ev t = .look 1 ∧
        (∀ i, (states P w r t).cfg.alive i = true ∧ (states P w r t).pending i = none) ∧
        (∀ v ≤ t, (states P w r v).cfg.shape 1 = ⟨0, none⟩) ∧
        (decision P w.area (states P w r t).cfg 1 (o 1)).2 = .toward x ∧
        ((∃ j, j ≠ 1 ∧ (((states P w r t).cfg.shape j).head = x ∨
            ((states P w r t).cfg.shape j).tail = some x ∨ ((states P w r t).cfg.shape j).tail = some 0)) ∨
          ∃ v < t, ∃ j, j ≠ 1 ∧ ((states P w r v).cfg.shape j).head = x) := by
  open TwoColourSearching TwoColourClash TwoColourStayers TwoColourWalkers TwoColourExact in
  have adm : ∀ b, b = ((0, 5) : Node) ∨ b = (0, 6) → (⟨wide 0, b, line d⟩ : World).Admitted := by
    intro b hb
    refine wide_admitted 0 d (by rcases hb with rfl | rfl <;> norm_num [Fresh.Box]) fun i he => ?_
    have := line_box d i
    rw [he] at this
    rcases hb with rfl | rfl <;> norm_num [Fresh.Box] at this
  obtain ⟨n, p, t, u, m, x, hf, ⟨hgo, hmid⟩, hd⟩ := stay_mid_expands hP ho hopp 0 d fun b hb => hS _ (adm b hb)
  let w : World := ⟨wide 0, (0, 5), line d⟩
  have hst : ∀ v, states P w ⟨beat, o⟩ v = go P w o beat (initial P w) v := states_go beat
  refine ⟨w, adm _ (Or.inl rfl), rfl, ⟨beat, o⟩, (beat_plays w).admissible ho, rfl, 6 * n + 4, x,
    (beat_at n).2.2.2.2.1, fun i => ?_, fun v hv => ?_, ?_, ?_⟩
  · rw [hst, hgo]; exact ⟨rfl, rfl⟩
  · rw [hst]; exact hmid v hv
  · rw [hst, hgo]; exact hd
  simp only [hst]
  by_contra hno
  push Not at hno
  obtain ⟨no1, no2⟩ := hno
  have x0 : x ≠ 0 := by
    obtain ⟨e, he⟩ := toward_next hd
    change x = 0 + dirVec e at he
    rw [he, zero_add]; exact Fresh.dirVec_ne e
  -- nobody has stood on `x`, so the hole can be there
  have unseen : ∀ v ≤ 6 * n + 4, ∀ j, ((go P w o beat (initial P w) v).cfg.shape j).head ≠ x := by
    intro v hv j
    by_cases hj : j = 1
    · subst hj; rw [hmid v hv]; exact x0.symm
    · rcases Nat.lt_or_ge v (6 * n + 4) with h | h
      · exact no2 v h j hj
      · obtain rfl : v = 6 * n + 4 := by omega
        exact (no1 j hj).1
  have same := go_same x (6 * n + 4) (fun i => by rw [hgo]; rfl) unseen
  rw [hgo] at same
  have r0 : Reached P ⟨wide 0, x, line d⟩ o ⟨bal p t u m, fun _ => none⟩ := by
    rw [← same]
    exact Reached.start.plays (beat_plays _) _
  have q1 := no1 0 (by decide)
  have q2 := no1 2 (by decide)
  rw [hgo] at q1 q2
  obtain ⟨-, k, r4⟩ := mid_dies hf hd (Ne.symm q1.1) (Ne.symm q2.1) r0
  have bx : Fresh.Box 1 x := by
    obtain ⟨e, he⟩ := toward_next hd
    change x = 0 + dirVec e at he
    rw [he, zero_add]; exact dirVec_box e
  have hx : (⟨wide 0, x, line d⟩ : World).Admitted :=
    wide_admitted 0 d (bx.mono (by norm_num)) fun i => unseen 0 (by omega) i
  have room : ∀ y, Fresh.Box 6 (y - x) → (wide 0).Has y := by
    intro y hy
    apply wide_has
    simp only [Fresh.Box, Prod.fst_sub, Prod.snd_sub] at hy bx ⊢
    omega
  have dbl : ∀ {y : Node}, y ≠ 0 → y + y ≠ 0 := fun hy h => ne_neg hy (eq_neg_of_add_eq_zero_left h)
  refine sym_false (w := ⟨wide 0, x, line d⟩) (i := 0) (j := 2) (k := 1) (σ := 0) hP hC hx ho room
    (wide_turn 0) (by decide) (by decide) (by decide) hopp (dbl x0) r4
    ⟨r4.good (hS _ hx) ho, r4.sound hx.distinct ho, p, t, u,
      ⟨rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl, rfl⟩, dbl hf.ne, q1.1, ?_, fun y hy => ?_⟩
  · change (⟨-p, t.map (- ·)⟩ : Silbot.Shape) = ⟨0 - p, t.map (0 - ·)⟩
    simp only [zero_sub]
  · rw [zero_sub]; exact q2.1
  · subst hy
    obtain ⟨e, he⟩ := hf.next y rfl
    have y0 : y ≠ 0 := fun h => q1.2.2 (congrArg some h)
    refine ⟨⟨e, he⟩, fun h => q1.2.1 (congrArg some h), fun h =>
      q2.2.1 (congrArg some ((zero_sub y).symm.trans h)), dbl y0, ?_⟩
    rw [zero_sub, he]; exact (step_ne p e).1

/-- **The same for every rule without a reached clash**, walker (`twoColourPush_first`) or stayer. -/
theorem twoColourSearching_first_all (P : Algo) (hC : ¬ TwoColourClash.ClashReached P)
    (hS : ∀ w : World, w.Admitted → Solves .exact P w)
    (d : ZMod 6) {o : Fin 3 → LocalOrientation} (ho : CommonChirality o)
    (hopp : (o 2).rot = (o 0).rot + 3) :
    ∃ w : World, w.Admitted ∧ w.start = ![-dirVec d, 0, dirVec d] ∧ ∃ r, Admissible P w r ∧ r.orient = o ∧
      ∃ t x, r.ev t = .look 1 ∧
        (∀ i, (states P w r t).cfg.alive i = true ∧ (states P w r t).pending i = none) ∧
        (∀ v ≤ t, (states P w r v).cfg.shape 1 = ⟨0, none⟩) ∧
        (decision P w.area (states P w r t).cfg 1 (o 1)).2 = .toward x ∧
        ((∃ j, j ≠ 1 ∧ (((states P w r t).cfg.shape j).head = x ∨
            ((states P w r t).cfg.shape j).tail = some x ∨ ((states P w r t).cfg.shape j).tail = some 0)) ∨
          ∃ v < t, ∃ j, j ≠ 1 ∧ ((states P w r v).cfg.shape j).head = x) := by
  rcases TwoColourExact.walks_or P with hW | hP
  · obtain ⟨w, h1, h2, r, h3, h4, t, x, h5, h6, h7, h8, h9⟩ := twoColourPush_first P hW hS d ho hopp
    exact ⟨w, h1, h2, r, h3, h4, t, x, h5, h6, h7, h8,
      h9.imp (fun ⟨j, a, b⟩ => ⟨j, a, Or.inl b⟩) id⟩
  · exact twoColourSearching_first P hP hC hS d ho hopp

end MobilityMatters.Survey.BlackHoleSearchAmoebots

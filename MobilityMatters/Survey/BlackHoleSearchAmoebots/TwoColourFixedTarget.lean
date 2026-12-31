module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.TwoColourSearching

@[expose] public section

/-!
# Two-colour stayers and the exact goal: a first target that does not depend on the compass

Hub task #7414 (continues #7411). Model: `ParticleModel.lean`, unchanged, with its declared restrictions
(three particles, no Δ start, "exact" means that every survivor names the black hole), and rotations fixed
for the run. Source: [DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages. A *stayer* is a rule
in which a particle that sees nobody and no boundary does not expand. `OneSearches P`
(`TwoColourSearching.lean`): of two survivors at most one ever moves.

| Source | Lean name | Status |
|---|---|---|
| Theorem 4 (p. 6): 3 particles, 2 colours, exact goal | `thm4` (`Lower.lean`) | STATED ONLY |
| Theorem 4 for stayers | `twoColourExact_left_stay` (`TwoColourExact.lean`) | STATED ONLY; neither proved nor refuted here |
| row `obligation_lb_DiLuna2026Proximity_exact_1` | - | NOT PROVED here: it needs `thm4` |
| not in the source: two starts, the same survivors, two holes: a second particle dies | `TwoColourFixedTarget.pair_death`, `entry_death` | PROVED. Hypotheses: `P` solves both worlds; same area, different holes, distinct start nodes; common chirality; the rotations agree except at the first victim; after its death (`entry_death`: before it) the two others have the same nodes and colours and no decision is pending; the schedule is legal in both worlds. No hypothesis on how the survivors move |
| not in the source: then a survivor points at one of the two holes by its position and rotation alone | `TwoColourFixedTarget.starts_point` | PROVED (CONDITIONAL: `OneSearches P`; the hypotheses of `entry_death` except the schedule, which is chosen in the proof; both worlds admitted; no boundary within two hops of the three particles) |
| not in the source: a class that fails, two starts | `twoColourFixedTarget_two_fails` | PROVED (CONDITIONAL: `OneSearches P`; `Opening P γ c k x` and `Opening P γ c k' x'`; `x' ≠ x`; `x + x' ≠ 0`) |
| not in the source: a class that fails, three starts, whatever the targets | `twoColourFixedTarget_one_fails` | PROVED (CONDITIONAL: `OneSearches P`; `Opening P γ c k (x k)` for `k = 2, 3, 4`) |
| not in the source: a two-colour stayer with compass-free targets in this class | `TwoColourFixedTarget.away_fails` | PROVED |
| `OneSearches` rules whose middle does not open the straight and the bent starts with the same colour | - | NOT PROVED, and not stated here |
| two survivors that both move | - | NOT PROVED, and not stated here (`entry_death` holds for them too) |

`Opening P γ c k x` names these hypotheses: the start is `spot k`, that is `dirVec k, (0,0), (1,0)`, straight
for `k = 3` and bent for `k = 2, 4`; in the rotations `γ` and `γ + 3` the middle particle takes the colour
`c` and stays; then for some rotation the first end decides to enter the node `x`; and `x` is neither
`(0,0)` nor `(1,0)`. All theorems hold for any number of colours. **No survey row is proved here, and
Theorem 4 is not refuted here.**

## Why three starts give two holes

If the target of the first end does not depend on its compass, one start gives one hole, and the first
death is no contradiction (`opener` in `TwoColourOpens.lean`). But the first victim takes its place with it
too. On the three starts `spot 2`, `spot 3`, `spot 4` the survivors are the same: the middle particle at the
origin with colour `c`, and the other end at `(1,0)` with colour 0.
1. The first end stands on `(-1,1)`, `(-1,0)` or `(0,-1)`. The only nodes next to both `(-1,1)` and
   `(0,-1)` are the origin and `(-1,0)`, and `(-1,0)` is not next to itself. So the three targets are not
   all equal. More exactly, two of them are different and not opposite (`three_targets`).
2. As in `TwoColourSearching.lean` a second particle dies in one of these two worlds, and the one that is
   left names `x` or `x'` by its rotation alone.
3. The other end has six rotations, too many for two nodes (`six_two`). So the middle particle points, in
   the rotations `γ` and `γ + 3`, at opposite nodes. Then `x + x' = 0`, which is excluded.

Unlike `twoColourSearching_one_fails` this does not ask that a target changes with the compass, but it asks
for the same opening on the bent starts. `away` satisfies all the hypotheses.

## Search (made before the proof)

`ownscratch/lane1/t7414` (`search.cpp`, `search2.cpp`, `search3.cpp`): `cadical`, failed runs added as
clauses; about 9 CPU minutes. Hexagon with 5 nodes on each side (interior nodes exist), two colours, stayers;
a look and its move are one event (no stale decisions), and a blocked expansion stays. The adversary searches
all schedules of this kind. Mode A: the rule and the output do not depend on the compass in any view. Mode B:
they do not in views with both others in sight. Starts in the centre, holes at most two hops from it.
* Mode A, survivors that never expand, and the opening of `twoColourFixedTarget_one_fails` on the straight
  and the bent starts: UNSAT after 7 s, so no table is left. No certificate was checked.
* The same with straight starts only, or in mode B: undecided after 25 s.
* The same opening in mode A, survivors that may move: undecided after 50 s.
* Mode A without a prescribed opening: undecided after 25 to 50 s, also with settled survivors and also with
  3 nodes on each side of the hexagon.
* Mode A, straight start, one or two holes: a table was left, but some runs were cut at 20000 states, so it
  is not verified. With four holes: undecided.
So no table that solves all holes was found, and outside the class proved here nothing was refuted.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace TwoColourFixedTarget

open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourOpens TwoColourSearching

/-! ## The same survivors after two different starts -/

section Pair
variable {P : Algo} {w w' : World} {o o' : Fin 3 → LocalOrientation} {i : Fin 3}
  {e : ℕ → Silbot.Event (Fin 3)}

/-- **The same two survivors, two holes: a second one dies.** The two runs may have different starts and
different first victims' positions; after the first death the two survivors have the same nodes, colours and
rotations. Then under every schedule that is legal in both worlds a second particle dies in one of them. No
condition on how the survivors move. -/
theorem pair_death (hS : Solves .exact P w) (hS' : Solves .exact P w') (ha : w'.area = w.area)
    (hb : w'.hole ≠ w.hole) (hw : Function.Injective w.start) (hw' : Function.Injective w'.start)
    (ho : CommonChirality o) (ho' : CommonChirality o') (hO : ∀ m, m ≠ i → o' m = o m)
    {t t' : State (P.extra + 1)} (r1 : Reached P w o t) (r2 : Reached P w' o' t')
    (a1 : t.cfg.alive i = false) (a2 : t'.cfg.alive i = false)
    (b : ∀ m, m ≠ i → t'.cfg.alive m = t.cfg.alive m ∧ t'.cfg.shape m = t.cfg.shape m ∧
      t'.cfg.colour m = t.cfg.colour m)
    (c1 : ∀ m, t.pending m = none) (c2 : ∀ m, t'.pending m = none)
    (he : Plays P w o t e) (he' : Plays P w' o' t' e) :
    ∃ n m, m ≠ i ∧ ((go P w o e t n).cfg.alive m = false ∨ (go P w' o' e t' n).cfg.alive m = false) := by
  by_contra hcon
  have L : ∀ n m, m ≠ i → (go P w o e t n).cfg.alive m = true ∧ (go P w' o' e t' n).cfg.alive m = true := by
    intro n m hm
    refine ⟨?_, ?_⟩ <;> by_contra hx
    · exact hcon ⟨n, m, hm, Or.inl (by simpa using hx)⟩
    · exact hcon ⟨n, m, hm, Or.inr (by simpa using hx)⟩
  clear hcon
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
      · change t'.cfg.alive m = t.cfg.alive m ∧ (t.cfg.alive m = true → t'.cfg.shape m =
          rest.sh (t.cfg.shape m) ∧ t'.cfg.colour m = t.cfg.colour m)
        by_cases hm : m = i
        · subst hm; rw [a1, a2]; exact ⟨rfl, nofun⟩
        · obtain ⟨p1, p2, p3⟩ := b m hm
          rw [p1, p2, p3, rest_sh]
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

/-- `pair_death` when particle `i` is about to enter the hole of its world in both runs. The configurations
agree on the two others only. -/
theorem entry_death (hS : Solves .exact P w) (hS' : Solves .exact P w') (ha : w'.area = w.area)
    (hb : w'.hole ≠ w.hole) (hw : Function.Injective w.start) (hw' : Function.Injective w'.start)
    (ho : CommonChirality o) (ho' : CommonChirality o') (hO : ∀ m, m ≠ i → o' m = o m)
    {s s' : State (P.extra + 1)} (hr : Reached P w o s) (hr' : Reached P w' o' s')
    (hc : ∀ m, m ≠ i → s'.cfg.shape m = s.cfg.shape m ∧ s'.cfg.colour m = s.cfg.colour m)
    (h : Entry P w o i s) (h' : Entry P w' o' i s')
    (he : Plays P w o (fall P w o i s) e) (he' : Plays P w' o' (fall P w' o' i s') e) :
    ∃ n m, m ≠ i ∧ ((go P w o e (fall P w o i s) n).cfg.alive m = false ∨
      (go P w' o' e (fall P w' o' i s') n).cfg.alive m = false) := by
  obtain ⟨r1, a1, b1, c1⟩ := h.fall hr
  obtain ⟨r2, a2, b2, c2⟩ := h'.fall hr'
  refine pair_death hS hS' ha hb hw hw' ho ho' hO r1 r2 a1 a2 (fun m hm => ?_) c1 c2 he he'
  obtain ⟨p1, p2, p3⟩ := b1 m hm
  obtain ⟨q1, q2, q3⟩ := b2 m hm
  rw [p1, p2, p3, q1, q2, q3]
  exact ⟨rfl, hc m hm⟩

/-- **Two starts, one searcher.** If two starts leave the same two survivors for two different holes, and at
most one of two survivors ever moves, then a survivor points at one of the two holes, by its position and
its rotation alone. -/
theorem starts_point (hP : OneSearches P) (hS : Solves .exact P w) (hS' : Solves .exact P w')
    (ha : w'.area = w.area) (hb : w'.hole ≠ w.hole) (hw : w.Admitted) (hw' : w'.Admitted)
    (ho : CommonChirality o) (ho' : CommonChirality o') (hO : ∀ m, m ≠ i → o' m = o m)
    {s s' : State (P.extra + 1)} (hr : Reached P w o s) (hr' : Reached P w' o' s')
    (hc : ∀ m, m ≠ i → s'.cfg.shape m = s.cfg.shape m ∧ s'.cfg.colour m = s.cfg.colour m)
    (hq : ∀ m, Clear w.area (s.cfg.shape m).head) (hq' : ∀ m, Clear w'.area (s'.cfg.shape m).head)
    (h : Entry P w o i s) (h' : Entry P w' o' i s') :
    ∃ j, j ≠ i ∧ (P.out (seesNobody _)).Nonempty ∧ ∀ l ∈ P.out (seesNobody _),
      (s.cfg.shape j).head + Fresh.disp (o j).rot l = w.hole ∨
        (s.cfg.shape j).head + Fresh.disp (o j).rot l = w'.hole := by
  obtain ⟨x, y, hxy, hx, hy⟩ : ∃ x y, x ≠ y ∧ x ≠ i ∧ y ≠ i := by clear * -; revert i; decide
  have he : Plays P w o (fall P w o i s) (cyc x y i) :=
    plays_cyc hxy hx hy fun m _ => (h.fall hr).2.2.2 m
  have he' : Plays P w' o' (fall P w' o' i s') (cyc x y i) :=
    plays_cyc hxy hx hy fun m _ => (h'.fall hr').2.2.2 m
  obtain ⟨n, m, hm, hd | hd⟩ := entry_death hS hS' ha hb hw.distinct hw'.distinct ho ho' hO hr hr' hc h h' he he'
  · obtain ⟨j, hj, h1, h2⟩ := left_names hP hS hw ho hr hq h he hm hd
    exact ⟨j, hj, h1, fun l hl => Or.inl (h2 l hl)⟩
  · obtain ⟨j, hj, h1, h2⟩ := left_names hP hS' hw' ho' hr' hq' h' he' hm hd
    refine ⟨j, hj, h1, fun l hl => Or.inr ?_⟩
    rw [← hO j hj, ← (hc j hj).1]; exact h2 l hl

end Pair

/-! ## The three starts with the same middle particle and the same right end -/

/-- The start nodes: the first end at `dirVec k`, the middle at the origin, the other end at `(1,0)`. For
`k = 3` the start is straight, for `k = 2` and `k = 4` it is bent. -/
def spot (k : ZMod 6) : Fin 3 → Node := ![dirVec k, (0, 0), (1, 0)]

/-- `k = 2, 3, 4`: the start is connected and not a Δ. -/
def Side (k : ZMod 6) : Prop := k = 2 ∨ k = 3 ∨ k = 4

instance (k : ZMod 6) : Decidable (Side k) := by unfold Side; infer_instance

/-- The start `spot k` in the centre of the rhombus with 25 nodes on each side, the hole at `b`. -/
def spotW (k : ZMod 6) (b : Node) : World := ⟨Fresh.field, b, spot k⟩

/-- The three particles on `spot k`, contracted; the ends have colour 0, the middle has colour `c`. -/
def crew (P : Algo) (k : ZMod 6) (c : Fin (P.extra + 1)) : Config (P.extra + 1) :=
  ⟨fun m => ⟨spot k m, none⟩, ![0, c, 0], fun _ => true⟩

/-- The decision of the middle particle at the start, with rotation `g`. No boundary is in range. -/
def midAt (P : Algo) (k g : ZMod 6) : Decided (P.extra + 1) := decision P Fresh.field (crew P k 0) 1 ⟨g, false⟩

/-- The decision of the first end, with rotation `f`, when the middle has colour `c`. -/
def endAt (P : Algo) (k f : ZMod 6) (c : Fin (P.extra + 1)) : Decided (P.extra + 1) :=
  decision P Fresh.field (crew P k c) 0 ⟨f, false⟩

/-- For `k = 3` these are the decisions of `TwoColourClash.lean`. -/
theorem straight (P : Algo) (f : ZMod 6) (c : Fin (P.extra + 1)) :
    midAt P 3 f = midDoes P f 0 0 ∧ endAt P 3 f c = endDoes P f 0 c := by
  have h : ∀ c, crew P 3 c = TwoColourClash.row P 0 c := by
    intro c
    simp only [crew, TwoColourClash.row, Config.mk.injEq, and_true]
    funext m; fin_cases m <;> rfl
  exact ⟨by rw [midAt, h, midDoes], by rw [endAt, h, endDoes]⟩

theorem spot_clear : ∀ k m, Clear Fresh.field (spot k m) := by
  intro k m v hv
  have hb : ∀ k m, Fresh.Box 1 (spot k m) := by
    intro k m
    fin_cases m
    · exact dirVec_box k
    · change Fresh.Box 1 (0, 0); simp [Fresh.Box]
    · change Fresh.Box 1 (1, 0); simp [Fresh.Box]
  have := hb k m
  simp only [Fresh.Box] at hv this
  simp only [Area.Has, Fresh.field, Prod.fst_add, Prod.snd_add]
  omega

theorem spot_admitted {k e : ZMod 6} {b : Node} (hk : Side k) (hb : b = dirVec k + dirVec e) (h0 : b ≠ (0, 0))
    (h1 : b ≠ (1, 0)) : (spotW k b).Admitted := by
  have hn : dirVec k ≠ b := by
    rw [hb]; intro h
    exact Fresh.dirVec_ne e (add_left_cancel (h.symm.trans (add_zero _).symm))
  refine ⟨field_proper, ?_, fun i => ?_, fun i => ?_, ?_, star_connected ⟨k, ?_⟩ ⟨0, ?_⟩, fun h => ?_⟩
  · have := (spot_clear k 0).one e
    change Fresh.field.Has b
    rw [hb]; exact this
  · have := spot_clear k i 0 (by simp [Fresh.Box])
    rwa [add_zero] at this
  · fin_cases i
    · exact hn
    · exact h0.symm
    · exact h1.symm
  · change Function.Injective (spot k)
    exact (by decide : ∀ k, Side k → Function.Injective (spot k)) k hk
  · change dirVec k = (0, 0) + dirVec k
    exact (zero_add _).symm
  · rfl
  · obtain ⟨d, hd⟩ := h 0 2 (by decide)
    change ((1, 0) : Node) = dirVec k + dirVec d at hd
    clear * - hk hd
    revert k d; decide

section Runs
variable {P : Algo} {b : Node} {k : ZMod 6}

/-- Only the middle particle acts, once. -/
theorem reach_crew (hb : ∀ m, spot k m ≠ b) (o : Fin 3 → LocalOrientation) {c : Fin (P.extra + 1)}
    (hd : decision P Fresh.field (crew P k 0) 1 (o 1) = (some c, .stay)) :
    Reached P (spotW k b) o ⟨crew P k c, fun _ => none⟩ := by
  have e0 : initial P (spotW k b) = ⟨crew P k 0, fun _ => none⟩ := by
    simp only [initial, crew, State.mk.injEq, Config.mk.injEq, and_true]
    refine ⟨rfl, ?_⟩
    funext m
    fin_cases m <;> rfl
  have r0 : Reached P (spotW k b) o ⟨crew P k 0, fun _ => none⟩ := e0 ▸ .start
  have r1 := r0.step (a := .look 1) (fun x _ => ⟨fun _ => rfl, nofun⟩)
  have e1 : stepS P (spotW k b) o ⟨crew P k 0, fun _ => none⟩ (.look 1) =
      ⟨crew P k 0, Function.update (fun _ => none) 1 (some (some c, .stay))⟩ := by
    simp only [stepS]
    rw [ite_eq_left ⟨rfl, trivial⟩]
    exact congrArg (fun z => (⟨crew P k 0, Function.update (fun _ => none) 1 (some z)⟩ : State (P.extra + 1))) hd
  rw [e1] at r1
  have r2 := r1.step (a := .move 1) (by
    intro x _
    refine ⟨nofun, fun he => ?_⟩
    obtain rfl := Silbot.Event.move.inj he
    simp)
  have al : (crew P k 0).alive 1 = true := rfl
  have e2 : stepS P (spotW k b) o ⟨crew P k 0, Function.update (fun _ => none) 1 (some (some c, .stay))⟩
      (.move 1) = ⟨crew P k c, fun _ => none⟩ := by
    simp only [stepS, al, ↓reduceIte, Function.update_self, Function.update_idem]
    rw [TwoColourClash.act_stay (b := (spotW k b).hole) (p := (0, 0)) al rfl (hb 1)]
    simp only [crew, State.mk.injEq, Config.mk.injEq, true_and, and_true, Option.getD_some]
    constructor <;> funext m <;> fin_cases m <;> simp [Function.update]
  rw [e2] at r2
  exact r2

theorem entry_crew (hb : ∀ m, spot k m ≠ b) {o : Fin 3 → LocalOrientation} {c : Fin (P.extra + 1)}
    (hd : (decision P Fresh.field (crew P k c) 0 (o 0)).2 = .toward b) :
    Entry P (spotW k b) o 0 ⟨crew P k c, fun _ => none⟩ :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, hb, hd⟩

end Runs

/-- **Opening `k` for the hole `x`**: in the rotations `γ` and `γ + 3` the middle of `spot k` takes colour
`c` and stays, and then the first end enters the free node `x` for some rotation. -/
structure Opening (P : Algo) (γ : ZMod 6) (c : Fin (P.extra + 1)) (k : ZMod 6) (x : Node) : Prop where
  side : Side k
  mid : ∀ g, (g = γ ∨ g = γ + 3) → midAt P k g = (some c, .stay)
  goes : ∃ f, (endAt P k f c).2 = .toward x
  off : x ≠ (0, 0) ∧ x ≠ (1, 0)

theorem Opening.next {P : Algo} {γ : ZMod 6} {c : Fin (P.extra + 1)} {k : ZMod 6} {x : Node}
    (h : Opening P γ c k x) : ∃ e, x = dirVec k + dirVec e := by
  obtain ⟨f, hf⟩ := h.goes
  exact toward_next hf

theorem Opening.admitted {P : Algo} {γ : ZMod 6} {c : Fin (P.extra + 1)} {k : ZMod 6} {x : Node}
    (h : Opening P γ c k x) : (spotW k x).Admitted := by
  obtain ⟨e, he⟩ := h.next
  exact spot_admitted h.side he h.off.1 h.off.2

/-- Two different nodes that are not opposite. -/
def Apart (x y : Node) : Prop := y ≠ x ∧ x + y ≠ 0

instance (x y : Node) : Decidable (Apart x y) := by unfold Apart; infer_instance

/-- Of three targets, one next to each of the three places of the first end, two are different and not
opposite. -/
theorem three_targets : ∀ a b c : ZMod 6, dirVec 2 + dirVec a ≠ 0 → dirVec 3 + dirVec b ≠ 0 →
    dirVec 4 + dirVec c ≠ 0 →
    Apart (dirVec 2 + dirVec a) (dirVec 3 + dirVec b) ∨ Apart (dirVec 2 + dirVec a) (dirVec 4 + dirVec c) ∨
      Apart (dirVec 3 + dirVec b) (dirVec 4 + dirVec c) := by
  decide +kernel

end TwoColourFixedTarget

/-- **Two starts with the same survivors.** On `spot k` and on `spot k'` the middle particle takes the
colour `c`, and then the first end enters `x` or `x'`. The survivors are the same. If `x` and `x'` are
different and not opposite, and at most one of two survivors ever moves, the algorithm fails. The targets
may or may not depend on the compass. Any number of colours. -/
theorem twoColourFixedTarget_two_fails (P : Algo) (hP : TwoColourSearching.OneSearches P) {γ k k' : ZMod 6}
    {c : Fin (P.extra + 1)} {x x' : Node} (h : TwoColourFixedTarget.Opening P γ c k x)
    (h' : TwoColourFixedTarget.Opening P γ c k' x') (hne : x' ≠ x) (hs : x + x' ≠ 0) :
    ∃ w : World, w.Admitted ∧ ¬ Solves .exact P w := by
  open TwoColourFixedTarget TwoColourSearching TwoColourOpens TwoColourClash TwoColourExact in
  by_contra hcon
  push Not at hcon
  let o : ZMod 6 → ZMod 6 → ZMod 6 → Fin 3 → LocalOrientation :=
    fun a g ρ => ![⟨a, false⟩, ⟨g, false⟩, ⟨ρ, false⟩]
  have ho : ∀ a g ρ, CommonChirality (o a g ρ) := by
    intro a g ρ m; fin_cases m <;> rfl
  have a1 := h.admitted
  have a2 := h'.admitted
  obtain ⟨f, hf⟩ := h.goes
  obtain ⟨f', hf'⟩ := h'.goes
  have key : ∀ g ρ, (g = γ ∨ g = γ + 3) → (P.out (seesNobody _)).Nonempty ∧ ∀ l ∈ P.out (seesNobody _),
      (Fresh.disp g l = x ∨ Fresh.disp g l = x') ∨
        ((1, 0) + Fresh.disp ρ l = x ∨ (1, 0) + Fresh.disp ρ l = x') := by
    intro g ρ hg
    obtain ⟨j, hj, h1, h2⟩ := starts_point hP (w := spotW k x) (w' := spotW k' x') (o := o f g ρ)
      (o' := o f' g ρ) (i := 0) (hcon _ a1) (hcon _ a2) rfl hne a1 a2 (ho _ _ _) (ho _ _ _) (by
        intro m hm
        fin_cases m
        · exact absurd rfl hm
        · rfl
        · rfl) (reach_crew a1.start_safe (o f g ρ) (h.mid g hg)) (reach_crew a2.start_safe (o f' g ρ) (h'.mid g hg))
      (by
        intro m hm
        fin_cases m
        · exact absurd rfl hm
        · exact ⟨rfl, rfl⟩
        · exact ⟨rfl, rfl⟩) (spot_clear k) (spot_clear k') (entry_crew a1.start_safe hf)
      (entry_crew a2.start_safe hf')
    refine ⟨h1, fun l hl => ?_⟩
    have := h2 l hl
    fin_cases j
    · exact absurd rfl hj
    · left
      change (0 : Node) + Fresh.disp g l = x ∨ (0 : Node) + Fresh.disp g l = x' at this
      rwa [zero_add] at this
    · exact Or.inr this
  obtain ⟨l, hl⟩ := (key γ 0 (Or.inl rfl)).1
  -- the other end has six rotations, so the middle particle is the one that points
  have hM : ∀ g, (g = γ ∨ g = γ + 3) → Fresh.disp g l = x ∨ Fresh.disp g l = x' := by
    intro g hg
    by_contra hn
    have q : ∀ ρ, Fresh.disp ρ l = x - (1, 0) ∨ Fresh.disp ρ l = x' - (1, 0) := by
      intro ρ
      rcases ((key g ρ hg).2 l hl).resolve_left hn with h | h
      · exact Or.inl (by rw [← h]; abel)
      · exact Or.inr (by rw [← h]; abel)
    have q3 := q (0 + 3)
    have q4 := q (1 + 3)
    have q2 := q 2
    rw [Fresh.disp_opp] at q3 q4
    rw [disp_two] at q2
    exact six_two (sub_ne_zero.2 h.off.2) (sub_ne_zero.2 h'.off.2) (q 0) q3 (q 1) q4 q2
  have b1 := hM γ (Or.inl rfl)
  have b2 := hM (γ + 3) (Or.inr rfl)
  rw [Fresh.disp_opp] at b2
  rcases b1 with b1 | b1 <;> rcases b2 with b2 | b2
  · exact absurd (b1.symm.trans (by rw [← b2, neg_neg])) (TwoColourPush.ne_neg h.off.1)
  · exact hs (by rw [← b1, ← b2]; abel)
  · exact hs (by rw [← b1, ← b2]; abel)
  · exact absurd (b1.symm.trans (by rw [← b2, neg_neg])) (TwoColourPush.ne_neg h'.off.1)

/-- **Openings by a colour on the straight and on the bent starts fail, if at most one survivor searches.**
In the rotations `γ` and `γ + 3` the middle particle takes the colour `c` on the straight start and on the
two bent starts that share the middle and the other end with it. Then the first end enters a free node:
`x 3` from the straight start, `x 2` and `x 4` from the bent ones. Nothing is asked about the targets: they
may be the same for every compass. Any number of colours; no hypothesis on lone particles or clashes. -/
theorem twoColourFixedTarget_one_fails (P : Algo) (hP : TwoColourSearching.OneSearches P) (γ : ZMod 6)
    (c : Fin (P.extra + 1)) (x : ZMod 6 → Node)
    (h : ∀ k, TwoColourFixedTarget.Side k → TwoColourFixedTarget.Opening P γ c k (x k)) :
    ∃ w : World, w.Admitted ∧ ¬ Solves .exact P w := by
  have h2 := h 2 (by decide)
  have h3 := h 3 (by decide)
  have h4 := h 4 (by decide)
  obtain ⟨a, ha⟩ := h2.next
  obtain ⟨b, hb⟩ := h3.next
  obtain ⟨d, hd⟩ := h4.next
  have key := TwoColourFixedTarget.three_targets a b d (ha ▸ h2.off.1) (hb ▸ h3.off.1) (hd ▸ h4.off.1)
  rw [← ha, ← hb, ← hd] at key
  rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩ | ⟨k1, k2⟩
  · exact twoColourFixedTarget_two_fails P hP h2 h3 k1 k2
  · exact twoColourFixedTarget_two_fails P hP h2 h4 k1 k2
  · exact twoColourFixedTarget_two_fails P hP h3 h4 k1 k2

namespace TwoColourFixedTarget

open TwoColourExact TwoColourWalkers TwoColourStayers TwoColourClash TwoColourOpens TwoColourSearching

/-! ## A stayer of this class whose targets do not depend on the compass -/

/-- A particle with two neighbours of colour 0 takes colour 1. A particle with a neighbour of colour 1 that
also sees colour 0 two hops away goes straight away from that neighbour. Everybody else stays. -/
def awayRule (v : View 2) : Option (Fin 2) × Silbot.Action :=
  if ∃ a b, a ≠ b ∧ v.near a = .contracted 0 ∧ v.near b = .contracted 0 then (some 1, .stay)
  else match dirs.find? fun a => decide (v.near a = .contracted 1) with
    | some a => if ∃ d e, v.far d e = .contracted 0 then (none, .expand (a + 3)) else (none, .stay)
    | none => (none, .stay)

/-- The algorithm with this rule and the output rule of `relay`. -/
abbrev away : Algo := ⟨1, awayRule, relayOut⟩

theorem away_settled : Settled away := by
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
  · change resolve _ _ _ (awayRule _).2 = _
    unfold awayRule
    split_ifs with h1 h2
    · rfl
    · split
      · rename_i a ha
        have := List.find?_some ha
        simp only [decide_eq_true_eq] at this
        obtain ⟨d, e, h2⟩ := h2
        exact (two (by decide) this h2).elim
      · rfl
    · split <;> rfl

theorem away_stays : (away.rule (seesNobody _)).2 = .stay := by
  have h1 : ¬ ∃ a b, a ≠ b ∧ (seesNobody 2).near a = .contracted 0 ∧ (seesNobody 2).near b = .contracted 0 := by
    decide
  have h2 : (dirs.find? fun a => decide ((seesNobody 2).near a = .contracted 1)) = none := by decide
  change (awayRule (seesNobody 2)).2 = _
  unfold awayRule
  rw [ite_eq_right h1, h2]

theorem away_mid : ∀ k, Side k → ∀ g, midAt away k g = (some 1, .stay) := by decide +kernel

/-- In every rotation the end goes straight away from the middle. -/
theorem away_end : ∀ k, Side k → ∀ f, (endAt away k f 1).2 = .toward (dirVec k + dirVec k) := by decide +kernel

/-- **The class contains stayers with compass-free targets.** `away` has two colours, is a stayer, at most
one of its survivors moves (in fact none does), its first target is the same for every compass on each of the
three starts, and it fails by `twoColourFixedTarget_one_fails`. -/
theorem away_fails : away.colours = 2 ∧ (away.rule (seesNobody _)).2 = .stay ∧ OneSearches away ∧
    (∀ k, Side k → ∀ f, (endAt away k f 1).2 = .toward (dirVec k + dirVec k)) ∧
    ∃ w : World, w.Admitted ∧ ¬ Solves .exact away w :=
  ⟨rfl, away_stays, settled_one away_settled, away_end,
    twoColourFixedTarget_one_fails away (settled_one away_settled) 0 1 (fun k => dirVec k + dirVec k)
      fun k hk => ⟨hk, fun g _ => away_mid k hk g, ⟨0, away_end k hk 0⟩, by revert k; decide⟩⟩

end TwoColourFixedTarget

end MobilityMatters.Survey.BlackHoleSearchAmoebots


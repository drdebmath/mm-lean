module
public import MobilityMatters.Survey.BlackHoleSearchAmoebots.OneColourPhased
@[expose] public section
/-!
# One colour and the proximity goal: at most one enabled particle, and the isolated particle moves

Hub task #7492 (continues #7465, `OneColourPhased.lean`). Model: `model_proximity` of `ParticleModel.lean`, unchanged, with
its declared restrictions (three particles, no Δ start), rotations fixed for the run. Source: [DiLuna2026Proximity],
arXiv 2611.12170v1; pages are PDF pages. The source gives the particles a common chirality only (p. 3) and a fair
asynchronous scheduler (p. 4), so the adversary chooses the three rotations and the order of the looks and moves.

`OneEnabled rule` (`OneColourSchedules.lean`): in every region, for all rotations and in every configuration on three
different nodes with at most one expanded particle, at most one particle is about to move. The rules may use the compass, and
nothing else is asked of them at the boundary. `Sh` (`OneColourPhased.lean`) lists the shapes from which the group can move
on: `A` and `C`, a pair and an isolated particle `2` two hops from it; the straight line `L`; the bent line `B` with particle
`1` in the middle. New here:

* `Only rule σ j`: in shape `σ`, away from the boundary, no particle but `j` moves, for all rotations. Every rule with
  `OneEnabled` has such a `j` for each shape (`only_ex`), and in `L` it is the middle (`only_line`). So a rule has a mover
  choice `(a, c, b)` for the shapes `A`, `C`, `B`: 27 choices.
* `Rises rule K a b C Φ`: for the rotations `K` the function `Φ` of the configuration grows by at least `1` with every move in
  the plane between calm configurations, and it differs by at most `C` from the linear function `lin a b` of the node of
  particle `0`; `a` and `b` are not both `0`. A configuration is `Calm` if all pairs are within two hops and it is not a Δ
  or another configuration in which the three views are equal up to rotations (`Tri`).

| Source | Lean name | Status |
|---|---|---|
| Corollary 2, second half (p. 6): 3 particles, 1 colour, proximity goal; row `obligation_lb_DiLuna2026Proximity_proximity_1` | `cor2_three_one` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| not in the source: **a rule whose motion rises for some rotations is no solver** (uses the boundary, Definition 2, p. 4) | `oneColourAlone_rising_fails` | PROVED: some admitted instance is not solved for the proximity goal, for every output rule. Hypotheses: `OneEnabled rule`; `Rises rule K a b C Φ` for some `K`, `a`, `b`, `C`, `Φ` |
| not in the source, (1) of the task in full, (2) in part: **19 of the 27 mover choices are no solvers**; 7 of them have an isolated mover | `oneColourAlone_fails` | PROVED: some admitted instance is not solved for the proximity goal, for every output rule. Hypotheses: `OneEnabled rule`; `Only rule .A a`; `Only rule .C c`; `Only rule .B b`; `(a, c, b)` is not in `left8`. The instance is not named: the proof uses that the rule solves all of them |
| not in the source: a solver of the class has one of the 8 mover choices `left8` | `oneColourAlone_left` | PROVED. Hypotheses: `OneEnabled rule`; `hsol`, the rule solves every admitted instance. No instance if Corollary 2 holds |
| not in the source, (2) of the task: the 8 choices `left8` | - | NOT FORMALISED; open, see the search |
| not in the source: "at most one enabled particle" only in the configurations that are reached | - | NOT FORMALISED; another task (#7493) |

**No survey row is proved here.** Theorems about solvers have no instance if Corollary 2 holds: `oneColourAlone_left` and the
lemmas with `hsol`, `Walk` or `Mvs`, which are used inside proofs by contradiction. `oneColourAlone_rising_fails` and
`oneColourAlone_fails` do not have this hypothesis. No example is given of a rule with `OneEnabled` in which the isolated
particle does move, or of a rule with `Rises`; a rule that never moves satisfies the hypotheses of `oneColourAlone_fails`.

## The mover choices

`(a, c, b)` are the movers in `A`, `C`, `B`; an isolated particle moves if `a = 2` or `c = 2`.

* `a ≠ 2` and `c ≠ 2`: 12 choices, refuted in `OneColourPhased.lean` (`no_movers`).
* `021`, `201`, `221`: refuted here; the search finds no table for them even in the plane.
* `022`, `122`, `200`, `210`: refuted here. They have tables that move the group on in the plane for all rotations, and each
  of these tables rises for equal rotations, so the boundary is needed.
* `020`, `120`, `121`, `202`, `211`, `212`, `220`, `222`: left (`left8`).

## The proof that a rising motion is no solution

On the rhombus `sy N 0`, with a large `N` and without a black hole, a solver visits every node (`visits`). Away from the
boundary a group that is not calm stays where it is (`frozen`), and a calm group only goes up. So the group goes down only next
to the boundary; there it may also be `Lone`, one particle more than three hops from both others; then no particle moves, by `sees_both` (`OneColourBoundary.lean`). Take the nodes near the
level `0` of `lin a b`. When one of them, away from the boundary, is entered for the first time, the group is together
(`first_conn`). Between two such entries that are far enough apart the group is together near the boundary and near the level
`0` (`block`). For such a configuration there are only finitely many choices, in a number that does not depend on `N` (`cds`),
and none comes back before a first entry (`no_first`). For large `N` there are more nodes to enter than that (`no_rise`).

## The proof for the mover choices

`mv2` extends the list `opt` of the moves between the four shapes by those of the isolated particle. A rule with a given mover
choice is a table: shape and rotation of the mover give one of at most four moves. `ck` goes through a tree of cases (`Ct`).
A branch follows the motion from a start until an entry is needed that is open. A leaf is one of these:

* `l`: the same state comes back at the same place, which `Walk.no_return` excludes;
* `g`: the isolated particle enters a new node without a neighbouring fellow, which `Legal` excludes (`no_new`);
* `r`: a potential of the 24 pairs of shape and rotation shows that the table rises for equal rotations (`rises_of`).

`ck_sound`: a tree that is accepted refutes every solver with this mover choice. The 7 trees are checked by `decide +kernel`.

## What the search says (a guide, not proved in Lean)

`ownscratch/lane6/t7492`, the plane tables of all choices with an isolated mover, one for each class up to a shift of all
rotations.

* Tables that move the group on in the plane: `020` 2, `022` 1, `120` 12, `121` 292, `122` 8, `200` 1, `202` 2, `210` 8, `211`
  292, `212` 12, `220` 11, `222` 11, and none for `021`, `201`, `221`. So 12 choices survive in the plane.
* Tables that do not rise for equal rotations (not up to a shift): `020` 2, `202` 2, `220` 2, `222` 2, `120` 16, `212` 16,
  `121` 432, `211` 432. One of them for `020` and `120`, as the 24 entries of `Ct` (6 for `A`, 6 for `C`, 3 for `L` and 3 not
  used, 6 for `B`; `7` is open): `777777 000000 020777 000000`; for `202`: `000000 777777 131777 000000`.
* Small areas with the boundary do not decide more: with 9, 10 and 12 nodes a table with a boundary part exists; with 15, 19
  and 37 nodes there was no answer in 8 seconds each.
* A pair cannot walk along a side while the third particle is far away: by `sees_both` (`OneColourBoundary.lean`) a moving particle sees both fellows within two hops, so `OneEnabled` excludes this.

## What is left

The 8 choices in `left8`. Import closure: 61 files (the task allows 72).
-/


namespace MobilityMatters.Survey.BlackHoleSearchAmoebots
open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter
namespace OneColourAlone
open Fresh OneColourFixedOpp OneColourProximity OneColourSide OneColourSchedules OneColourPhased
open OneColourFixed (Hex)

variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {K : Fin 3 → ZMod 6}

/-! ## The configurations in a region, one after the other, without the looks -/

section Steps
variable {H : Node → Prop} [DecidablePred H]

/-- The decision of particle `i` in the region `H`, if all particles are contracted, at `u`. -/
def rd (rule : View 1 → Option (Fin 1) × Silbot.Action) (K : Fin 3 → ZMod 6) (H : Node → Prop) [DecidablePred H]
    (u : Fin 3 → Node) (i : Fin 3) : Silbot.Decision := rdec rule K H (emb (con u)) i (con u i)

/-- One move: a particle expands to a free node and contracts there. -/
def Go (rule : View 1 → Option (Fin 1) × Silbot.Action) (K : Fin 3 → ZMod 6) (H : Node → Prop) [DecidablePred H]
    (u u' : Fin 3 → Node) : Prop :=
  ∃ i w, rd rule K H u i = .toward w ∧ (∀ j, u j ≠ w) ∧ u' = Function.update u i w

/-- Three different nodes of the region. -/
def Safe (H : Node → Prop) (u : Fin 3 → Node) : Prop := Function.Injective u ∧ ∀ i, H (u i)

theorem rd_spec {u : Fin 3 → Node} {i : Fin 3} {w : Node} (h : rd rule K H u i = .toward w) :
    H w ∧ ∃ d, w = u i + dirVec d := by
  unfold rd rdec at h
  rw [ite_eq_left (show (con u i).tail = none from rfl)] at h
  cases ha : (rule (rview H (emb (con u)) i ⟨K i, false⟩)).2 with
  | stay => rw [ha] at h; cases h
  | expand d =>
    rw [ha] at h; simp only [aim, clip] at h
    split_ifs at h with hH
    cases h; exact ⟨hH, _, rfl⟩

omit [DecidablePred H] in
theorem con_fit {u : Fin 3 → Node} (h : Safe H u) : Fit H (con u) :=
  ⟨h.1, h.2, con_val u, fun _ _ h => (Option.some_ne_none _ h.symm).elim, fun _ _ h => absurd rfl h⟩

theorem rd_one (ho : OneEnabled rule) {u : Fin 3 → Node} (h : Safe H u) {i j : Fin 3}
    (hi : rd rule K H u i ≠ .stay) (hj : rd rule K H u j ≠ .stay) : i = j :=
  (con_fit h).one (K := K) ho (Or.inr hi) (Or.inr hj)

theorem Go.unique (ho : OneEnabled rule) {u v v' : Fin 3 → Node} (h : Safe H u) (h1 : Go rule K H u v)
    (h2 : Go rule K H u v') : v = v' := by
  obtain ⟨i, w, a1, -, a3⟩ := h1
  obtain ⟨j, w', b1, -, b3⟩ := h2
  obtain rfl := rd_one (K := K) ho h (i := i) (j := j) (by rw [a1]; simp) (by rw [b1]; simp)
  rw [a1] at b1; cases b1
  rw [a3, b3]

theorem Go.safe {u v : Fin 3 → Node} (h : Safe H u) (hg : Go rule K H u v) : Safe H v := by
  obtain ⟨i, w, a1, a2, rfl⟩ := hg
  refine ⟨upd_inj h.1 i a2, fun j => ?_⟩
  by_cases hj : j = i
  · subst hj; rw [Function.update_self]; exact (rd_spec a1).1
  · rw [Function.update_of_ne hj]; exact h.2 j

open Classical in
/-- The next configuration; the same one if nobody moves. -/
noncomputable def nxt (rule : View 1 → Option (Fin 1) × Silbot.Action) (K : Fin 3 → ZMod 6) (H : Node → Prop)
    [DecidablePred H] (u : Fin 3 → Node) : Fin 3 → Node :=
  if h : ∃ v, Go rule K H u v then Classical.choose h else u

theorem nxt_go (ho : OneEnabled rule) {u v : Fin 3 → Node} (h : Safe H u) (hg : Go rule K H u v) :
    nxt rule K H u = v := by
  have hx : ∃ v, Go rule K H u v := ⟨v, hg⟩
  unfold nxt
  rw [dite_eq_left hx]
  exact Go.unique ho h (Classical.choose_spec hx) hg

theorem nxt_cases (u : Fin 3 → Node) : Go rule K H u (nxt rule K H u) ∨
    ((¬ ∃ v, Go rule K H u v) ∧ nxt rule K H u = u) := by
  by_cases hx : ∃ v, Go rule K H u v
  · left; unfold nxt; rw [dite_eq_left hx]; exact Classical.choose_spec hx
  · right; exact ⟨hx, by unfold nxt; rw [dite_eq_right hx]⟩

theorem nxt_safe {u : Fin 3 → Node} (h : Safe H u) : Safe H (nxt rule K H u) := by
  rcases nxt_cases (rule := rule) (K := K) (H := H) u with g | ⟨-, g⟩
  · exact g.safe h
  · rw [g]; exact h

/-- The configurations from `s` on. -/
noncomputable def sq' (rule : View 1 → Option (Fin 1) × Silbot.Action) (K : Fin 3 → ZMod 6) (H : Node → Prop)
    [DecidablePred H] (s : Fin 3 → Node) : ℕ → Fin 3 → Node
  | 0 => s
  | n + 1 => nxt rule K H (sq' rule K H s n)

theorem sq_safe {s : Fin 3 → Node} (h : Safe H s) : ∀ n, Safe H (sq' rule K H s n)
  | 0 => h
  | n + 1 => nxt_safe (sq_safe h n)

omit [DecidablePred H] in
theorem xp_fitH {u : Fin 3 → Node} (h : Safe H u) {i : Fin 3} {d : ZMod 6} (hw : H (u i + dirVec d)) :
    Fit H (Xp u i d) := by
  have f := xp_fit h.1 i d
  refine ⟨f.inj, fun j => by rw [xp_head]; exact h.2 j, f.val, fun j w hj => ?_, f.ex⟩
  by_cases hji : j = i
  · subst hji; rw [xp_tail] at hj; cases hj; exact hw
  · rw [xp_other u d hji] at hj; cases hj

/-- The configuration `c` of the motion with looks belongs to `u`. -/
def Of (rule : View 1 → Option (Fin 1) × Silbot.Action) (K : Fin 3 → ZMod 6) (H : Node → Prop) [DecidablePred H]
    (c : Cf) (u : Fin 3 → Node) : Prop :=
  c = con u ∨ ∃ i d, rd rule K H u i = .toward (u i + dirVec d) ∧ c = Xp u i d

theorem Of.head {c : Cf} {u : Fin 3 → Node} (h : Of rule K H c u) (j : Fin 3) : (c j).head = u j := by
  rcases h with rfl | ⟨i, d, -, rfl⟩
  · rfl
  · exact xp_head u i d j

theorem Of.turn (ho : OneEnabled rule) {c : Cf} {u : Fin 3 → Node} (hs : Safe H u) (h : Of rule K H c u) (i : Fin 3) :
    Of rule K H (ract rule K H c i) u ∨ Of rule K H (ract rule K H c i) (nxt rule K H u) := by
  rcases h with rfl | ⟨m, d, h1, rfl⟩
  · left
    cases hd : rd rule K H u i with
    | stay =>
      left
      refine idle_turn ?_
      rintro (h' | h')
      · exact h' rfl
      · exact h' hd
    | toward w =>
      obtain ⟨-, d, rfl⟩ := rd_spec hd
      right
      refine ⟨i, d, hd, ?_⟩
      have e : ¬ Edg (emb (con u)) (con u i).head (u i + dirVec d) := by
        rintro ⟨j, h | h⟩ <;> exact Option.some_ne_none _ (congrArg (fun S => S.tail) (Option.some.inj h)).symm
      unfold ract mv
      unfold rd at hd
      rw [hd]
      show Function.update (con u) i (if _ then _ else _) = _
      rw [ite_eq_left ⟨⟨d, rfl⟩, e⟩]; rfl
  · by_cases hi : i = m
    · subst hi
      by_cases hf : ∃ j, u j = u i + dirVec d
      · left; right
        refine ⟨i, d, h1, ?_⟩
        obtain ⟨j, hj⟩ := hf
        have hocc : Occ (emb (Xp u i d)) (u i + dirVec d) := ⟨j, by
          show some (Xp u i d j).head = _
          rw [xp_head, hj]⟩
        unfold ract mv
        rw [xp_tail]; dsimp only
        rw [ite_eq_left hocc]
        exact Function.update_eq_self i _
      · right; left
        have hf : ∀ j, u j ≠ u i + dirVec d := fun j e => hf ⟨j, e⟩
        rw [nxt_go ho hs ⟨i, _, h1, hf, rfl⟩]
        have hocc : ¬ Occ (emb (Xp u i d)) (u i + dirVec d) := by
          rintro ⟨j, hj⟩
          have : (Xp u i d j).head = u i + dirVec d := Option.some.inj hj
          rw [xp_head] at this; exact hf j this
        unfold ract mv
        rw [xp_tail]; dsimp only
        rw [ite_eq_right hocc]
        funext j
        by_cases hj : j = i
        · subst hj; simp [con]
        · rw [Function.update_of_ne hj, xp_other u d hj]; simp [con, Function.update_of_ne hj]
    · left; right
      refine ⟨m, d, h1, idle_turn fun hj => hi ?_⟩
      exact (xp_fitH hs (rd_spec h1).1).one ho hj (Or.inl (by rw [xp_tail]; simp))

/-- Every configuration of the motion with looks belongs to one of the sequence. -/
theorem seq_cover (ho : OneEnabled rule) {s : Fin 3 → Node} (hs : Safe H s) (t : ℕ) :
    ∃ n, Of rule K H (rflow rule K H (con s) t) (sq' rule K H s n) := by
  induction t with
  | zero => exact ⟨0, Or.inl rfl⟩
  | succ t ih =>
    obtain ⟨n, h⟩ := ih
    rcases h.turn ho (sq_safe hs n) (tn t) with h | h
    · exact ⟨n, h⟩
    · exact ⟨n + 1, h⟩

end Steps

/-! ## In the rhombus -/

section Rhomb
variable {N : ℤ} {out : View 1 → Finset (List (ZMod 6))}

theorem has_box {x : Node} : (sy N 0).Has x ↔ Box N x := by
  refine ⟨fun h => ?_, has_sy⟩
  simp only [Area.Has, sy, Prod.fst_zero, Prod.snd_zero] at h
  simp only [Box]; omega

/-- **A solver enters all nodes but those near one node.** Otherwise the black hole could be at one of two nodes that are
far from each other, and the group comes to rest within two hops of both. -/
theorem visits (ho : OneEnabled rule) (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w)
    {s : Fin 3 → Node} (hst : Start s) (hN : 20 ≤ N) (hs : ∀ i, Box N (s i)) {b b' : Node} (hb : Box N b)
    (hb' : Box N b') (hf : ¬ Box 4 (b - b')) : ∃ n i, sq' rule K (sy N 0).Has s n i = b ∨
      sq' rule K (sy N 0).Has s n i = b' := by
  by_contra hno
  have hsafe : Safe (sy N 0).Has s := ⟨hst.distinct, fun i => has_box.2 (hs i)⟩
  have rest : ∀ x, Box N x → (∀ n i, sq' rule K (sy N 0).Has s n i ≠ x) → ∃ t, ∀ u ≥ t,
      Box 2 (x - (rflow rule K (sy N 0).Has (con s) u 0).head) := by
    intro x hx hne
    have hne' : ∀ t i, (rflow rule K (sy N 0).Has (con s) t i).head ≠ x := fun t i => by
      obtain ⟨n, h⟩ := seq_cover (K := K) ho hsafe t
      rw [h.head]; exact hne n i
    obtain ⟨t, h1, h2⟩ := solved_run (K := K) (hsol ⟨sy N 0, x, s⟩ (admitted hst hN hs hx fun i => hne 0 i)) rr rr_fair
    have hr : ∀ T, sq rule (sy N 0) K x rr (emb (con s)) T = emb (rflow rule K (sy N 0).Has (con s) T) := fun T =>
      run_region (N := N) (T := T) (fun _ _ => Iff.rfl) (fun u _ i => by
        obtain ⟨n, h⟩ := seq_cover (K := K) ho hsafe u
        rw [h.head]; exact has_box.1 ((sq_safe hsafe n).2 i)) (fun u _ i => hne' _ i) T le_rfl
    refine ⟨t, fun u hu => ?_⟩
    have h3 := h2 0 (rflow rule K (sy N 0).Has (con s) u 0) (by
      have := h1 u hu
      change sq rule (sy N 0) K x rr (emb (con s)) u = sq rule (sy N 0) K x rr (emb (con s)) t at this
      change sq rule (sy N 0) K x rr (emb (con s)) t 0 = _
      rw [← this, hr]; rfl)
    obtain ⟨-, d, h | ⟨e, h⟩⟩ := h3
    · have := box_dir d
      change x = _ at h
      rw [h, add_sub_cancel_left]; exact this.mono (by norm_num)
    · change x = _ at h
      rw [h, add_assoc, add_sub_cancel_left]; exact (box_dir d).add e
  obtain ⟨t, h1⟩ := rest b hb fun n i e => hno ⟨n, i, Or.inl e⟩
  obtain ⟨t', h2⟩ := rest b' hb' fun n i e => hno ⟨n, i, Or.inr e⟩
  have a1 := h1 (max t t') (le_max_left _ _)
  have a2 := h2 (max t t') (le_max_right _ _)
  refine hf ?_
  simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega

/-- Away from the boundary a particle decides as in the plane. -/
theorem rd_in {u : Fin 3 → Node} {i : Fin 3} (h : Box (N - 2) (u i)) : rd rule K (sy N 0).Has u i =
    match dc rule K u i with
    | none => .stay
    | some d => .toward (u i + dirVec d) := by
  have deep : Deep (sy N 0).Has (u i) := fun d => by
    have h1 := box_dir d
    refine ⟨has_box.2 ?_, fun e => has_box.2 ?_⟩
    · simp only [Box, Prod.fst_add, Prod.snd_add] at *; omega
    · have h2 := box_dir e
      simp only [Box, Prod.fst_add, Prod.snd_add] at *; omega
  refine Eq.trans ?_ (rdec_dc K u i)
  unfold rd
  rw [rdec_deep (S := con u i) rfl deep, rdec_deep (H := Un) (S := con u i) rfl fun _ => ⟨trivial, fun _ => trivial⟩]

/-- What a particle at `v` reads if it sees no other particle. -/
def lv (H : Node → Prop) [DecidablePred H] (v : Node) (k : ZMod 6) : View 1 :=
  ⟨fun d => if H (v + dirVec (k + d)) then .empty else .boundary,
    fun d e => if H (v + (dirVec (k + d) + dirVec (k + e))) then
      (if dirVec (k + d) + dirVec (k + e) = 0 then .self else .empty) else .boundary, none⟩

theorem view_lone {H : Node → Prop} [DecidablePred H] {u : Fin 3 → Node} {i : Fin 3}
    (h : ∀ j, j ≠ i → ¬ Hex 2 (u j - u i)) (k : ZMod 6) :
    rview H (emb (con u)) i ⟨k, false⟩ = lv H (u i) k := by
  have hc : ∀ y, Hex 2 y → rcell H (emb (con u)) (u i) ⟨k, false⟩ (u i + y) =
      if H (u i + y) then (if y = 0 then .self else .empty) else .boundary := by
    intro y hy
    unfold rcell pcell
    by_cases hH : H (u i + y)
    · rw [ite_eq_right (not_not.2 hH), ite_eq_left hH]
      by_cases h0 : y = 0
      · rw [ite_eq_left (by rw [h0, add_zero]), ite_eq_left h0]
      · rw [ite_eq_right (fun e => h0 (add_eq_left.1 e)), ite_eq_right h0]
        have : (full (emb (con u))).at (u i + y) = none := by
          refine at_none fun j S hS e => ?_
          have hS : con u j = S := Option.some.inj hS
          subst hS
          have e : u j = u i + y := e
          by_cases hj : j = i
          · subst hj; exact h0 (left_eq_add.1 e)
          · exact h j hj (by rw [e, add_sub_cancel_left]; exact hy)
        rw [this]
    · rw [ite_eq_left hH, ite_eq_right hH]
  have nz : ∀ d : ZMod 6, dirVec d ≠ 0 := by decide
  have g : ∀ d : ZMod 6, (⟨k, false⟩ : LocalOrientation).toGlobal d = k + d := fun _ => rfl
  have e : ((full (emb (con u))).shape i).head = u i := rfl
  have t : ((full (emb (con u))).shape i).tail = none := rfl
  unfold rview lv
  simp only [e, t, g, add_assoc, Option.bind_none, View.mk.injEq, and_true]
  refine ⟨funext fun d => ?_, funext fun d => funext fun e => hc _ (hex_plus (hex_dir _) (hex_dir _))⟩
  rw [hc _ (by have := hex_dir (k + d); simp only [Hex] at *; omega), ite_eq_right (nz _)]

theorem lv_opp {H : Node → Prop} [DecidablePred H] (hH : ∀ x, H (-x) ↔ H x) (v : Node) (k : ZMod 6) :
    lv H (-v) (3 + k) = lv H v k := by
  have e : ∀ d, dirVec (3 + k + d) = -dirVec (k + d) := fun d => by
    rw [← dirVec_add_three]; congr 1; ring
  unfold lv
  simp only [e, ← neg_add, hH, neg_eq_zero]

theorem rd_lone {H : Node → Prop} [DecidablePred H] {u : Fin 3 → Node} {i : Fin 3}
    (h : ∀ j, j ≠ i → ¬ Hex 2 (u j - u i)) :
    rd rule K H u i = clip H (aim (u i) (K i) (rule (lv H (u i) (K i))).2) := by
  unfold rd rdec
  rw [ite_eq_left (show (con u i).tail = none from rfl), view_lone h]; rfl

/-- **A particle that sees nobody stays**, also at the boundary: with a second one at the opposite node and the opposite
rotation both would be enabled. -/
theorem lone_stays (ho : OneEnabled rule) (hN : 20 ≤ N) {u : Fin 3 → Node} (hs : Safe (sy N 0).Has u) {i : Fin 3}
    (h : ∀ j, j ≠ i → ¬ Hex 2 (u j - u i)) : rd rule K (sy N 0).Has u i = .stay := by
  by_cases hd : Box (N - 2) (u i)
  · rw [rd_in hd]
    have : dc rule K u i = none := want_pair ho _ (Gat_ne hs.1 i).1 (h _ (fin_ne i).2.1)
    rw [this]
  have hsym : ∀ x, (sy N 0).Has (-x) ↔ (sy N 0).Has x := fun x => by
    rw [has_box, has_box]; simp only [Box, Prod.fst_neg, Prod.snd_neg]; omega
  by_contra hr
  rw [rd_lone h] at hr
  generalize hv : u i = v at *
  have hvN : Box N v := hv ▸ has_box.1 (hs.2 i)
  let u' : Fin 3 → Node := ![v, -v, 0]
  let K' : Fin 3 → ZMod 6 := ![K i, 3 + K i, 0]
  have far : ∀ x y : Fin 3, x ≠ y → ¬ Hex 2 (u' x - u' y) := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;>
      first
        | exact absurd rfl hxy
        | (simp only [u', Hex, Box, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Prod.fst_sub, Prod.snd_sub,
            Prod.fst_neg, Prod.snd_neg, Prod.fst_zero, Prod.snd_zero] at *; omega)
  have hs' : Safe (sy N 0).Has u' := by
    refine ⟨fun x y e => ?_, fun x => ?_⟩
    · by_contra hxy
      refine far x y hxy ?_
      rw [e, sub_self]; decide
    · fin_cases x
      · exact has_box.2 hvN
      · exact (hsym v).2 (has_box.2 hvN)
      · exact has_box.2 (by simp only [Box, u', Fin.reduceFinMk, Matrix.cons_val, Prod.fst_zero, Prod.snd_zero]; omega)
  have r0 : rd rule K' (sy N 0).Has u' 0 ≠ .stay := by
    rw [rd_lone fun j hj => far j 0 hj]; exact hr
  have r1 : rd rule K' (sy N 0).Has u' 1 ≠ .stay := by
    rw [rd_lone fun j hj => far j 1 hj]
    show clip _ (aim (-v) (3 + K i) (rule (lv _ (-v) (3 + K i))).2) ≠ _
    rw [lv_opp hsym]
    cases ha : (rule (lv (sy N 0).Has v (K i))).2 with
    | stay => rw [ha] at hr; exact absurd rfl hr
    | expand d =>
      rw [ha] at hr
      have e : (-v + dirVec (3 + K i + d) : Node) = -(v + dirVec (K i + d)) := by
        rw [neg_add, ← dirVec_add_three]; congr 2; ring
      simp only [aim, clip, LocalOrientation.toGlobal] at hr ⊢
      simp only [Bool.false_eq_true, ite_false] at hr ⊢
      rw [e]
      by_cases hH : (sy N 0).Has (v + dirVec (K i + d))
      · rw [ite_eq_left ((hsym _).2 hH)]; simp
      · rw [ite_eq_right hH] at hr; exact absurd rfl hr
  exact absurd (rd_one ho hs' r0 r1) (by decide)

/-- All particles have distance `r` from the boundary. -/
def In (N r : ℤ) (u : Fin 3 → Node) : Prop := ∀ i, Box (N - r) (u i)

theorem Go.plane (ho : OneEnabled rule) {r : ℤ} (hr : 2 ≤ r) {u v : Fin 3 → Node} (hu : Function.Injective u)
    (hi : In N r u) (h : Go rule K (sy N 0).Has u v) : ∃ i d, dc rule K u i = some d ∧
      (∀ j, u j ≠ u i + dirVec d) ∧ v = Function.update u i (u i + dirVec d) ∧ ∀ j, Hex 2 (u j - u i) := by
  obtain ⟨i, w, h1, h2, h3⟩ := h
  rw [rd_in ((hi i).mono (by omega))] at h1
  cases hd : dc rule K u i with
  | none => rw [hd] at h1; cases h1
  | some d =>
    rw [hd] at h1; cases h1
    exact ⟨i, d, hd, h2, h3, dc_sees ho hu (by rw [hd]; simp)⟩

end Rhomb

/-! ## The potential -/

/-- A linear function on the nodes. -/
def lin (a b : ℤ) (x : Node) : ℤ := a * x.1 + b * x.2

theorem lin_near (a b : ℤ) {r : ℤ} {x y : Node} (h : Box r (x - y)) : lin a b x ≤ lin a b y + (|a| + |b|) * r := by
  simp only [Box, Prod.fst_sub, Prod.snd_sub] at h
  have key : ∀ c z : ℤ, -r ≤ z → z ≤ r → c * z ≤ |c| * r := fun c z h1 h2 => by
    calc c * z ≤ |c * z| := le_abs_self _
      _ = |c| * |z| := abs_mul c z
      _ ≤ |c| * r := mul_le_mul_of_nonneg_left (abs_le.2 ⟨h1, h2⟩) (abs_nonneg c)
  have h1 := key a (x.1 - y.1) h.1.1 h.1.2
  have h2 := key b (x.2 - y.2) h.2.1 h.2.2
  unfold lin
  linarith [mul_sub a x.1 y.1, mul_sub b x.2 y.2, add_mul |a| |b| r]

/-- All pairs see each other, and the views are not all equal up to rotations. -/
def Calm (u : Fin 3 → Node) : Prop := ¬ OneColourSchedules.Apart u ∧ ¬ Tri u

/-- **The motion in the plane rises**: a function `Φ` of the configuration, which differs from a linear function of the node of
particle `0` by at most `C`, grows with every move between calm configurations, for the rotations `K`. -/
structure Rises (rule : View 1 → Option (Fin 1) × Silbot.Action) (K : Fin 3 → ZMod 6) (a b C : ℤ)
    (Φ : (Fin 3 → Node) → ℤ) : Prop where
  ne : a ≠ 0 ∨ b ≠ 0
  near : ∀ u, Calm u → Φ u ≤ lin a b (u 0) + C ∧ lin a b (u 0) ≤ Φ u + C
  up : ∀ u i d, Function.Injective u → Calm u → dc rule K u i = some d → (∀ j, u j ≠ u i + dirVec d) →
    Calm (Function.update u i (u i + dirVec d)) → Φ u + 1 ≤ Φ (Function.update u i (u i + dirVec d))

section Block
variable {N : ℤ} {s : Fin 3 → Node}

local notation "U" => sq' rule K (Area.Has (sy N 0)) s

/-- Node `p` is entered for the first time at time `n`. -/
def First (rule : View 1 → Option (Fin 1) × Silbot.Action) (K : Fin 3 → ZMod 6) (N : ℤ) (s : Fin 3 → Node) (n : ℕ)
    (p : Node) : Prop :=
  (∃ i, sq' rule K (sy N 0).Has s n i = p) ∧ ∀ m < n, ∀ i, sq' rule K (sy N 0).Has s m i ≠ p

theorem stuck {n : ℕ} (h : U (n + 1) = U n) : ∀ k, U (n + k) = U n
  | 0 => rfl
  | k + 1 => by
    rw [← add_assoc]
    show nxt _ _ _ (U (n + k)) = _
    rw [stuck h k]; exact h

/-- Before a first entry the group moves. -/
theorem moves {n m : ℕ} {p : Node} (h : First rule K N s m p) (hn : n < m) :
    Go rule K (sy N 0).Has (U n) (U (n + 1)) := by
  rcases nxt_cases (rule := rule) (K := K) (H := (sy N 0).Has) (U n) with g | ⟨-, g⟩
  · exact g
  · obtain ⟨⟨i, hi⟩, h2⟩ := h
    have := stuck (show U (n + 1) = U n from g) (m - n)
    rw [show n + (m - n) = m by omega] at this
    exact absurd (by rw [← this]; exact hi) (h2 n hn i)

/-- After a configuration has come back, no node is entered for the first time. -/
theorem no_first {m n t : ℕ} {p : Node} (hmn : m < n) (h : U n = U m) (hf : First rule K N s t p) (ht : n ≤ t) :
    False := by
  have key : ∀ k, U (n + k) = U (m + k) := by
    intro k
    induction k with
    | zero => exact h
    | succ k ih => exact congrArg (nxt _ _ _) ih
  obtain ⟨⟨i, hi⟩, h2⟩ := hf
  have := key (t - n)
  rw [show n + (t - n) = t by omega] at this
  exact h2 (m + (t - n)) (by omega) i (by rw [← this]; exact hi)

/-- Some particle is within three hops of both others. -/
def Conn (u : Fin 3 → Node) : Prop := ∃ m, ∀ j, Hex 3 (u j - u m)

/-- Particle `l` is more than three hops from the others. -/
def Lone (u : Fin 3 → Node) (l : Fin 3) : Prop := ∀ j, j ≠ l → ¬ Hex 3 (u j - u l)

theorem conn_or (u : Fin 3 → Node) : Conn u ∨ ∃ l, Lone u l := by
  have sym : ∀ i j, Hex 3 (u i - u j) → Hex 3 (u j - u i) := fun i j h => by
    simp only [Hex, Prod.fst_sub, Prod.snd_sub] at *; omega
  have self : ∀ i, Hex 3 (u i - u i) := fun i => by rw [sub_self]; decide
  have mk : ∀ i j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l → Hex 3 (u j - u i) → Hex 3 (u l - u i) → Conn u :=
    fun i j l h h1 h2 => ⟨i, fun x => by
      rcases (by decide : ∀ i j l : Fin 3, (i ≠ j ∧ i ≠ l ∧ j ≠ l) → ∀ x, x = i ∨ x = j ∨ x = l) i j l h x with
        rfl | rfl | rfl
      · exact self _
      · exact h1
      · exact h2⟩
  have lo : ∀ i j l : Fin 3, i ≠ j ∧ i ≠ l ∧ j ≠ l → ¬ Hex 3 (u j - u i) → ¬ Hex 3 (u l - u i) → ∃ l, Lone u l :=
    fun i j l h h1 h2 => ⟨i, fun x hx => by
      rcases (by decide : ∀ i j l : Fin 3, (i ≠ j ∧ i ≠ l ∧ j ≠ l) → ∀ x, x = i ∨ x = j ∨ x = l) i j l h x with
        rfl | rfl | rfl
      · exact absurd rfl hx
      · exact h1
      · exact h2⟩
  by_cases h01 : Hex 3 (u 1 - u 0) <;> by_cases h02 : Hex 3 (u 2 - u 0) <;> by_cases h12 : Hex 3 (u 2 - u 1)
  · exact Or.inl (mk 0 1 2 (by decide) h01 h02)
  · exact Or.inl (mk 0 1 2 (by decide) h01 h02)
  · exact Or.inl (mk 1 0 2 (by decide) (sym _ _ h01) h12)
  · exact Or.inr (lo 2 0 1 (by decide) (fun h => h02 (sym _ _ h)) fun h => h12 (sym _ _ h))
  · exact Or.inl (mk 2 0 1 (by decide) (sym _ _ h02) (sym _ _ h12))
  · exact Or.inr (lo 1 0 2 (by decide) (fun h => h01 (sym _ _ h)) h12)
  · exact Or.inr (lo 0 1 2 (by decide) h01 h02)
  · exact Or.inr (lo 0 1 2 (by decide) h01 h02)

theorem Conn.box {u : Fin 3 → Node} (h : Conn u) (i j : Fin 3) : Box 6 (u i - u j) := by
  obtain ⟨m, hm⟩ := h
  have h1 := hm i
  have h2 := hm j
  simp only [Hex, Box, Prod.fst_sub, Prod.snd_sub] at *; omega

/-- **Away from the boundary a group that is not calm stays where it is.** -/
theorem frozen (ho : OneEnabled rule) (hs : Safe (sy N 0).Has s) {n : ℕ} (hi : In N 7 (U n)) (hc : ¬ Calm (U n)) :
    ∀ k l, ∃ l', Hex 3 (U (n + k) l - U n l') := by
  have hz : ∀ l, Hex 3 (U n l - U n l) := fun l => by rw [sub_self]; decide
  unfold Calm at hc
  rw [not_and_or, not_not, not_not] at hc
  rcases hc with ⟨i, j, hij, hf⟩ | ht
  · have main : ∀ k, U (n + k) i = U n i ∧ U (n + k) j = U n j ∧ ∀ l, l ≠ i → l ≠ j →
        U (n + k) l = U n l ∨ Hex 3 (U (n + k) l - U n i) := by
      intro k
      induction k with
      | zero => exact ⟨rfl, rfl, fun _ _ _ => Or.inl rfl⟩
      | succ k ih =>
        rcases nxt_cases (rule := rule) (K := K) (H := (sy N 0).Has) (U (n + k)) with g | ⟨-, g⟩
        · obtain ⟨i1, i2, i3⟩ := ih
          have hin : In N 4 (U (n + k)) := fun l => by
            have h1 := hi l
            have h2 := hi i
            by_cases li : l = i
            · rw [li, i1]; exact h2.mono (by omega)
            by_cases lj : l = j
            · rw [lj, i2]; exact (hi j).mono (by omega)
            rcases i3 l li lj with e | e
            · rw [e]; exact h1.mono (by omega)
            · simp only [Hex, Box, Prod.fst_sub, Prod.snd_sub] at *; omega
          obtain ⟨m, d, -, -, e, sees⟩ := g.plane ho (by norm_num) (sq_safe hs (n + k)).1 hin
          have mi : m ≠ i := by rintro rfl; have := sees j; rw [i1, i2] at this; exact hf this
          have mj : m ≠ j := by
            rintro rfl; have := sees i; rw [i1, i2] at this
            exact hf (by simp only [Hex, Prod.fst_sub, Prod.snd_sub] at *; omega)
          have e : U (n + (k + 1)) = Function.update (U (n + k)) m (U (n + k) m + dirVec d) := e
          rw [e]
          refine ⟨by rw [Function.update_of_ne mi.symm, i1], by rw [Function.update_of_ne mj.symm, i2], fun l li lj => ?_⟩
          obtain rfl : l = m := (by decide : ∀ i j m l : Fin 3, i ≠ j → m ≠ i → m ≠ j → l ≠ i → l ≠ j → l = m)
            i j m l hij mi mj li lj
          right
          rw [Function.update_self]
          have h1 := hex_dir d
          have h2 := sees i
          rw [i1] at h2
          simp only [Hex, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at *; omega
        · have g : U (n + (k + 1)) = U (n + k) := g
          rw [g]; exact ih
    intro k l
    obtain ⟨i1, i2, i3⟩ := main k
    by_cases li : l = i
    · exact ⟨i, by rw [li, i1]; exact hz i⟩
    by_cases lj : l = j
    · exact ⟨j, by rw [lj, i2]; exact hz j⟩
    rcases i3 l li lj with e | e
    · exact ⟨l, by rw [e]; exact hz l⟩
    · exact ⟨i, e⟩
  · have h0 : U (n + 1) = U n := by
      rcases nxt_cases (rule := rule) (K := K) (H := (sy N 0).Has) (U n) with g | ⟨-, g⟩
      · obtain ⟨m, d, h, -⟩ := g.plane ho (by norm_num) (sq_safe hs n).1 hi
        rw [tri_none ho (sq_safe hs n).1 ht] at h; cases h
      · exact g
    exact fun k l => ⟨l, by rw [stuck h0 k]; exact hz l⟩

/-- When a node away from the boundary is entered for the first time, the group is together. -/
theorem first_conn (ho : OneEnabled rule) (hs : Safe (sy N 0).Has s) {n : ℕ} {p : Node}
    (h : First rule K N s (n + 1) p) (hp : Box (N - 9) p) : Conn (U (n + 1)) := by
  obtain ⟨i, w, h1, h2, h3⟩ := moves h (Nat.lt_succ_self n)
  obtain ⟨⟨j, hj⟩, h5⟩ := h
  have hw : w = p := by
    rw [h3] at hj
    by_cases hji : j = i
    · subst hji; rwa [Function.update_self] at hj
    · rw [Function.update_of_ne hji] at hj; exact absurd hj (h5 n (Nat.lt_succ_self n) j)
  subst hw
  obtain ⟨-, d, hd⟩ := rd_spec h1
  have hb := box_dir d
  have h6 : Box (N - 2) (U n i) := by
    rw [hd] at hp
    simp only [Box, Prod.fst_add, Prod.snd_add] at *; omega
  rw [rd_in h6] at h1
  have hne : dc rule K (U n) i ≠ none := fun e => by rw [e] at h1; cases h1
  have sees := dc_sees ho (sq_safe hs n).1 hne
  refine ⟨i, fun l => ?_⟩
  rw [h3, Function.update_self]
  by_cases hl : l = i
  · subst hl; rw [Function.update_self, sub_self]; decide
  · rw [Function.update_of_ne hl]
    have h7 := sees l
    have h8 := hex_dir d
    rw [hd]
    simp only [Hex, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at *; omega

/-- **Between two first entries near the level `0` the group is together near the boundary, near the level `0`.** -/
theorem block (ho : OneEnabled rule) (hN : 20 ≤ N) (hs : Safe (sy N 0).Has s) {a b C : ℤ} {Φ : (Fin 3 → Node) → ℤ}
    (hR : Rises rule K a b C Φ) (hC : 0 ≤ C) {A : ℤ} (hA : A = |a| + |b|) {T k : ℕ} {p p' p'' : Node} {T'' : ℕ}
    (h0 : First rule K N s (T + 1) p) (h1 : First rule K N s (T + 1 + k) p') (h2 : First rule K N s T'' p'')
    (hT : T + 1 + k < T'') (bp : Box (N - 20) p) (bp' : Box (N - 20) p')
    (l0 : lin a b p = 0) (l1 : lin a b p' = 0) (hf : ¬ Box 20 (p' - p''))
    (hk : 2 * (C + 6 * A) + 1 < k) : ∃ t, T + 1 ≤ t ∧ t ≤ T + 1 + k ∧ Conn (U t) ∧ ¬ In N 8 (U t) ∧
      -(4 * C + 40 * A + 1) ≤ lin a b (U t 0) ∧ lin a b (U t 0) ≤ 4 * C + 40 * A + 1 := by
  by_contra hB
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have ln : ∀ {r : ℤ} {x y : Node}, Box r (x - y) → lin a b x ≤ lin a b y + A * r := fun h => hA ▸ lin_near a b h
  have safe := sq_safe (rule := rule) (K := K) hs
  -- a group that is together and not calm away from the boundary does not reach both later nodes
  have calm : ∀ t, t ≤ T + 1 + k → Conn (U t) → In N 7 (U t) → Calm (U t) := by
    intro t ht hc hi
    by_contra hn
    have fz := frozen (K := K) ho hs hi hn
    obtain ⟨⟨i, e1⟩, -⟩ := h1
    obtain ⟨⟨j, e2⟩, -⟩ := h2
    obtain ⟨i', g1⟩ := fz (T + 1 + k - t) i
    obtain ⟨j', g2⟩ := fz (T'' - t) j
    rw [show t + (T + 1 + k - t) = T + 1 + k by omega, e1] at g1
    rw [show t + (T'' - t) = T'' by omega, e2] at g2
    have g3 := hc.box i' j'
    refine hf ?_
    simp only [Hex, Box, Prod.fst_sub, Prod.snd_sub] at *; omega
  let P : ℕ → Prop := fun m =>
    (In N 8 (U (T + 1 + m)) ∧ Conn (U (T + 1 + m)) ∧ Calm (U (T + 1 + m)) ∧
      min ((m : ℤ) - (C + 6 * A)) (C + 6 * A + 1) ≤ Φ (U (T + 1 + m))) ∨
    (¬ In N 8 (U (T + 1 + m)) ∧ Conn (U (T + 1 + m)) ∧ 4 * C + 40 * A + 1 < lin a b (U (T + 1 + m) 0)) ∨
    ∃ l, Lone (U (T + 1 + m)) l ∧ 4 * C + 32 * A + 1 < lin a b (U (T + 1 + m) l)
  -- a group that is together
  have tog : ∀ m, m ≤ k → Conn (U (T + 1 + m)) → -(4 * C + 40 * A + 1) ≤ lin a b (U (T + 1 + m) 0) →
      (In N 8 (U (T + 1 + m)) → Calm (U (T + 1 + m)) →
        min ((m : ℤ) - (C + 6 * A)) (C + 6 * A + 1) ≤ Φ (U (T + 1 + m))) → P m := by
    intro m hm hc h3 h4
    by_cases hi : In N 8 (U (T + 1 + m))
    · have := calm _ (by omega) hc fun i => (hi i).mono (by omega)
      exact Or.inl ⟨hi, hc, this, h4 hi this⟩
    · refine Or.inr (Or.inl ⟨hi, hc, ?_⟩)
      by_contra hn
      exact hB ⟨T + 1 + m, by omega, by omega, hc, hi, h3, by omega⟩
  have inner : ∀ {t : ℕ} {q : Node}, Conn (U t) → (∃ i, U t i = q) → Box (N - 20) q →
      In N 8 (U t) ∧ lin a b q ≤ lin a b (U t 0) + A * 6 ∧ lin a b (U t 0) ≤ lin a b q + A * 6 := by
    rintro t q hc ⟨i, rfl⟩ hq
    refine ⟨fun j => ?_, ln (hc.box i 0), ln (hc.box 0 i)⟩
    have := hc.box j i
    simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega
  have main : ∀ m, m ≤ k → P m := by
    intro m
    induction m with
    | zero =>
      intro _
      have hc := first_conn ho hs h0 (bp.mono (by omega))
      obtain ⟨g1, g2, g3⟩ := inner hc h0.1 bp
      refine tog 0 (by omega) hc ?_ fun _ hq => ?_
      · show _ ≤ lin a b (U (T + 1) 0); omega
      · have := (hR.near _ hq).2
        change lin a b (U (T + 1) 0) ≤ Φ (U (T + 1)) + C at this
        show _ ≤ Φ (U (T + 1))
        push_cast; omega
    | succ m ih =>
      intro hm
      have hgo := moves h1 (n := T + 1 + m) (by omega)
      have hv := safe (T + 1 + m)
      have hv' := safe (T + 1 + (m + 1))
      have Pm := ih (by omega)
      rw [show T + 1 + m + 1 = T + 1 + (m + 1) by omega] at hgo
      -- the group is together again after it was high
      have high : Conn (U (T + 1 + (m + 1))) → 4 * C + 20 * A + 1 < lin a b (U (T + 1 + (m + 1)) 0) → P (m + 1) := by
        intro hc hh
        refine tog (m + 1) hm hc (by omega) fun _ hq => ?_
        have := (hR.near _ hq).2
        omega
      rcases Pm with ⟨g1, g2, g3, g4⟩ | ⟨g1, g2, g3⟩ | ⟨l, g1, g2⟩
      · obtain ⟨i, d, e1, e2, e3, e4⟩ := hgo.plane ho (by norm_num) hv.1 g1
        have hd := hex_dir d
        have hb := box_dir d
        have hc : Conn (U (T + 1 + (m + 1))) := by
          refine ⟨i, fun j => ?_⟩
          have h5 := e4 j
          rw [e3, Function.update_self]
          by_cases hj : j = i
          · subst hj; rw [Function.update_self, sub_self]; decide
          · rw [Function.update_of_ne hj]
            simp only [Hex, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at *; omega
        have hin : In N 7 (U (T + 1 + (m + 1))) := fun j => by
          have h5 := g1 j
          rw [e3]
          by_cases hj : j = i
          · subst hj; rw [Function.update_self]
            simp only [Box, Prod.fst_add, Prod.snd_add] at *; omega
          · rw [Function.update_of_ne hj]; exact h5.mono (by omega)
        have hq := calm _ (by omega) hc hin
        have hup := hR.up _ i d hv.1 g3 e1 e2 (by rw [← e3]; exact hq)
        rw [← e3] at hup
        have hn := (hR.near _ hq).1
        refine tog (m + 1) hm hc (by omega) fun _ _ => ?_
        push_cast; omega
      · obtain ⟨i, w, e1, e2, e3⟩ := hgo
        obtain ⟨-, d, rfl⟩ := rd_spec e1
        have hb := box_dir d
        have near : ∀ j, Box 1 (U (T + 1 + (m + 1)) j - U (T + 1 + m) j) := fun j => by
          rw [e3]
          by_cases hj : j = i
          · subst hj; rw [Function.update_self, add_sub_cancel_left]; exact hb
          · rw [Function.update_of_ne hj, sub_self]; simp [Box]
        rcases conn_or (U (T + 1 + (m + 1))) with hc | ⟨l, hl⟩
        · refine high hc ?_
          have h5 := near 0
          have := ln (r := 1) (x := U (T + 1 + m) 0) (y := U (T + 1 + (m + 1)) 0)
            (by simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega)
          omega
        · refine Or.inr (Or.inr ⟨l, hl, ?_⟩)
          have h5 := near l
          have h6 := g2.box 0 l
          have := ln (r := 7) (x := U (T + 1 + m) 0) (y := U (T + 1 + (m + 1)) l)
            (by simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega)
          omega
      · obtain ⟨i, w, e1, e2, e3⟩ := hgo
        have hil : i ≠ l := by
          rintro rfl
          rw [lone_stays ho hN hv fun j hj h => g1 j hj (by simp only [Hex] at *; omega)] at e1
          cases e1
        have hl : U (T + 1 + (m + 1)) l = U (T + 1 + m) l := by rw [e3, Function.update_of_ne hil.symm]
        rcases conn_or (U (T + 1 + (m + 1))) with hc | ⟨l', hl'⟩
        · refine high hc ?_
          have := ln (hc.box l 0)
          rw [hl] at this
          omega
        · obtain rfl : l' = l := by
            by_contra hne
            -- the third particle
            obtain ⟨j, hji, hj⟩ : ∃ j, j ≠ i ∧ Hex 2 (U (T + 1 + m) j - U (T + 1 + m) i) := by
              by_contra hno
              rw [lone_stays ho hN hv fun j hj h => hno ⟨j, hj, h⟩] at e1
              cases e1
            have hjl : j ≠ l := by
              rintro rfl
              refine g1 i hil ?_
              simp only [Hex, Prod.fst_sub, Prod.snd_sub] at *; omega
            obtain ⟨-, d, rfl⟩ := rd_spec e1
            have hd := hex_dir d
            have c1 : U (T + 1 + (m + 1)) i = U (T + 1 + m) i + dirVec d := by rw [e3, Function.update_self]
            have c2 : U (T + 1 + (m + 1)) j = U (T + 1 + m) j := by rw [e3, Function.update_of_ne hji]
            rcases (by decide : ∀ i j l l' : Fin 3, i ≠ l → j ≠ i → j ≠ l → l' ≠ l → l' = i ∨ l' = j) i j l l' hil hji
              hjl hne with rfl | rfl
            · refine hl' j hji ?_
              rw [c1, c2]
              simp only [Hex, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at *; omega
            · refine hl' i hji.symm ?_
              rw [c1, c2]
              simp only [Hex, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at *; omega
          exact Or.inr (Or.inr ⟨l', hl', by rw [hl]; exact g2⟩)
  have hc := first_conn ho hs (n := T + k) (by rw [show T + k + 1 = T + 1 + k by omega]; exact h1) (bp'.mono (by omega))
  rw [show T + k + 1 = T + 1 + k by omega] at hc
  obtain ⟨g1, g2, g3⟩ := inner hc h1.1 bp'
  rcases main k le_rfl with ⟨-, -, q1, q2⟩ | ⟨q1, -⟩ | ⟨l, q1, -⟩
  · have := (hR.near _ q1).1
    omega
  · exact q1 g1
  · obtain ⟨m, hm⟩ := hc
    by_cases hml : m = l
    · subst hml
      obtain ⟨j, hj⟩ : ∃ j, j ≠ m := (by decide : ∀ m : Fin 3, ∃ j, j ≠ m) m
      exact q1 j hj (hm j)
    · refine q1 m hml ?_
      have := hm l
      simp only [Hex, Prod.fst_sub, Prod.snd_sub] at *; omega

end Block

/-! ## Counting -/

section Count
variable {N : ℤ} {s : Fin 3 → Node}

/-- A configuration near the boundary and near the level `0`, up to finitely many choices that do not depend on `N`: the
side, the distance from it, the level, and the places of the two other particles. -/
def cd (N a b : ℤ) (u : Fin 3 → Node) : ℤ × ℤ × ℤ × Node × Node :=
  if N - 14 < (u 0).1 then (0, (u 0).1 - N, lin a b (u 0), u 1 - u 0, u 2 - u 0)
  else if (u 0).1 < -(N - 14) then (1, (u 0).1 + N, lin a b (u 0), u 1 - u 0, u 2 - u 0)
  else if N - 14 < (u 0).2 then (2, (u 0).2 - N, lin a b (u 0), u 1 - u 0, u 2 - u 0)
  else (3, (u 0).2 + N, lin a b (u 0), u 1 - u 0, u 2 - u 0)

/-- The finite set of these choices. -/
def cds (c : ℤ) : Finset (ℤ × ℤ × ℤ × Node × Node) :=
  Finset.Icc 0 3 ×ˢ Finset.Icc (-14) 14 ×ˢ Finset.Icc (-c) c ×ˢ (Finset.Icc (-6) 6 ×ˢ Finset.Icc (-6) 6) ×ˢ
    (Finset.Icc (-6) 6 ×ˢ Finset.Icc (-6) 6)

theorem rim {u : Fin 3 → Node} (hc : Conn u) (hi : ¬ In N 8 u) : ¬ Box (N - 14) (u 0) := by
  intro h
  refine hi fun i => ?_
  have := hc.box i 0
  simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega

theorem cd_mem {a b c : ℤ} {u : Fin 3 → Node} (hu : ∀ i, Box N (u i)) (hc : Conn u) (hi : ¬ In N 8 u)
    (h1 : -c ≤ lin a b (u 0)) (h2 : lin a b (u 0) ≤ c) : cd N a b u ∈ cds c := by
  have h3 := rim hc hi
  have h4 := hc.box 1 0
  have h5 := hc.box 2 0
  have h6 := hu 0
  simp only [Box] at h3 h4 h5 h6
  unfold cd cds
  split_ifs <;> simp only [Finset.mem_product, Finset.mem_Icc] <;> omega

theorem cd_inj {a b c : ℤ} (hab : a ≠ 0 ∨ b ≠ 0) (hN : c + 14 < N) {u v : Fin 3 → Node}
    (hu : ¬ Box (N - 14) (u 0)) (h1 : -c ≤ lin a b (u 0)) (h2 : lin a b (u 0) ≤ c)
    (h : cd N a b u = cd N a b v) : u = v := by
  have small : ∀ e z : ℤ, e ≠ 0 → -c ≤ e * z → e * z ≤ c → -c ≤ z ∧ z ≤ c := fun e z he g1 g2 => by
    have g3 : |e * z| ≤ c := abs_le.2 ⟨g1, g2⟩
    rw [abs_mul] at g3
    have g4 : 1 ≤ |e| := Int.one_le_abs he
    have g5 : |z| ≤ |e| * |z| := le_mul_of_one_le_left (abs_nonneg z) g4
    exact abs_le.1 (g5.trans g3)
  have fin : ∀ x y : Node, x = y → u 0 = x → v 0 = y → u 1 - u 0 = v 1 - v 0 → u 2 - u 0 = v 2 - v 0 → u = v := by
    intro x y e e1 e2 e3 e4
    rw [e1, e2, e] at e3 e4
    funext i
    fin_cases i
    · exact e1.trans (e.trans e2.symm)
    · exact sub_left_injective e3
    · exact sub_left_injective e4
  -- one coordinate and the level determine the node, near a side
  have onex : (u 0).1 = (v 0).1 → lin a b (u 0) = lin a b (v 0) → (N - 14 < (u 0).1 ∨ (u 0).1 < -(N - 14)) → u 0 = v 0 := by
    intro e1 e2 e3
    refine Prod.ext e1 ?_
    unfold lin at e2 h1 h2
    rw [e1] at e2
    by_cases hb : b = 0
    · subst hb
      have ha : a ≠ 0 := hab.resolve_right (not_not.2 rfl)
      have := small a (u 0).1 ha (by linarith) (by linarith)
      omega
    · exact mul_left_cancel₀ hb (add_left_cancel e2)
  have oney : (u 0).2 = (v 0).2 → lin a b (u 0) = lin a b (v 0) → (N - 14 < (u 0).2 ∨ (u 0).2 < -(N - 14)) → u 0 = v 0 := by
    intro e1 e2 e3
    refine Prod.ext ?_ e1
    unfold lin at e2 h1 h2
    rw [e1] at e2
    by_cases ha : a = 0
    · subst ha
      have hb : b ≠ 0 := hab.resolve_left (not_not.2 rfl)
      have := small b (u 0).2 hb (by linarith) (by linarith)
      omega
    · exact mul_left_cancel₀ ha (add_right_cancel e2)
  simp only [Box] at hu
  unfold cd at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> obtain ⟨g0, g1, g2, g3, g4⟩ := h <;>
    first
      | (exact absurd g0 (by decide))
      | (exact fin _ _ (onex (by omega) g2 (by omega)) rfl rfl g3 g4)
      | (exact fin _ _ (oney (by omega) g2 (by omega)) rfl rfl g3 g4)

theorem first_ex {p : Node} (h : ∃ n i, sq' rule K (sy N 0).Has s n i = p) : ∃ n, First rule K N s n p := by
  classical
  refine ⟨Nat.find h, Nat.find_spec h, fun m hm i e => Nat.find_min h hm ⟨i, e⟩⟩

theorem First.same {n m : ℕ} {p : Node} (h : First rule K N s n p) (h' : First rule K N s m p) : n = m := by
  obtain ⟨⟨i, hi⟩, h2⟩ := h
  obtain ⟨⟨j, hj⟩, h4⟩ := h'
  rcases lt_trichotomy n m with g | g | g
  · exact absurd hi (h4 n g i)
  · exact g
  · exact absurd hj (h2 m g j)

/-- **A solver has no rising motion.** The group goes down only next to the boundary, near the level `0` in finitely many
configurations, whatever the size of the area. So it goes up only so often, and in a large area it misses nodes. -/
theorem no_rise (ho : OneEnabled rule) {out : View 1 → Finset (List (ZMod 6))}
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) {a b C : ℤ} {Φ : (Fin 3 → Node) → ℤ}
    (hR : Rises rule K a b C Φ) : False := by
  classical
  have hC : 0 ≤ C := by have := hR.near (sh .L) (by unfold Calm; decide); omega
  obtain ⟨A, hA⟩ : ∃ A, A = |a| + |b| := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by
    rcases hR.ne with h | h
    · have := Int.one_le_abs h; have := abs_nonneg b; omega
    · have := Int.one_le_abs h; have := abs_nonneg a; omega
  obtain ⟨c, hc⟩ : ∃ c, c = 4 * C + 40 * A + 1 := ⟨_, rfl⟩
  obtain ⟨k0, hk0⟩ : ∃ k0 : ℕ, 2 * (C + 6 * A) + 1 < k0 := ⟨(2 * (C + 6 * A) + 2).toNat, by omega⟩
  let Q := (cds c).card
  let n := (Q + 1) * (k0 + 1) + 1
  let M := n + 1
  let N : ℤ := 30 * (M * A) + c + 40
  have hMA : 0 ≤ (M : ℤ) * A := by positivity
  have hN : 20 ≤ N := by simp only [N]; omega
  let p : ℕ → Node := fun j => (30 * (((j : ℤ) + 1) * b), -(30 * (((j : ℤ) + 1) * a)))
  have hp0 : ∀ j, lin a b (p j) = 0 := fun j => by simp only [lin, p]; ring
  have hpb : ∀ j < M, Box (N - 20) (p j) := by
    intro j hj
    have key : ∀ e : ℤ, |e| ≤ A → -(M * A) ≤ ((j : ℤ) + 1) * e ∧ ((j : ℤ) + 1) * e ≤ M * A := fun e he => by
      refine abs_le.1 ?_
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (j : ℤ) + 1)]
      exact mul_le_mul (by omega) he (abs_nonneg e) (by positivity)
    have h1 := key a (by have := abs_nonneg b; omega)
    have h2 := key b (by have := abs_nonneg a; omega)
    simp only [Box, p, N]; omega
  -- a multiple of a number that is not zero is large
  have big : ∀ z e : ℤ, z ≠ 0 → e ≠ 0 → 1 ≤ z * e ∨ z * e ≤ -1 := fun z e hz he => by
    have := mul_ne_zero hz he; omega
  have hpp : ∀ i j, i ≠ j → ¬ Box 20 (p i - p j) := by
    intro i j hij hb
    have hz : (i : ℤ) - j ≠ 0 := by omega
    simp only [Box, p, Prod.fst_sub, Prod.snd_sub] at hb
    have e1 : ∀ e : ℤ, ((i : ℤ) + 1) * e - ((j : ℤ) + 1) * e = ((i : ℤ) - j) * e := fun e => by ring
    have e2 := e1 a
    have e3 := e1 b
    rcases hR.ne with h | h
    · rcases big _ _ hz h with g | g <;> omega
    · rcases big _ _ hz h with g | g <;> omega
  have hps : ∀ j i, sh .L i ≠ p j := by
    intro j i e
    have hz : (j : ℤ) + 1 ≠ 0 := by omega
    have h1 : ∀ i, Box 2 (sh .L i) := by unfold Box; decide
    have h2 := h1 i
    rw [e] at h2
    simp only [Box, p] at h2
    rcases hR.ne with h | h
    · rcases big _ _ hz h with g | g <;> omega
    · rcases big _ _ hz h with g | g <;> omega
  have hs2 : ∀ i, Box N (sh .L i) := fun i =>
    ((by unfold Box; decide : ∀ i, Box 2 (sh .L i)) i).mono (by omega)
  have hsafe : Safe (sy N 0).Has (sh .L) := ⟨sh_inj .L, fun i => has_box.2 (hs2 i)⟩
  have safe := sq_safe (rule := rule) (K := K) hsafe
  have boxed : ∀ t i, Box N (sq' rule K (sy N 0).Has (sh .L) t i) := fun t i => has_box.1 ((safe t).2 i)
  -- all but one of the nodes are entered
  let V := (Finset.range M).filter fun j => ∃ t i, sq' rule K (sy N 0).Has (sh .L) t i = p j
  have hV : n ≤ V.card := by
    by_cases h : ∃ j ∈ Finset.range M, j ∉ V
    · obtain ⟨j, h1, h2⟩ := h
      have hsub : (Finset.range M).erase j ⊆ V := by
        intro i hi
        obtain ⟨g1, g2⟩ := Finset.mem_erase.1 hi
        refine Finset.mem_filter.2 ⟨g2, ?_⟩
        obtain ⟨t, l, g | g⟩ := visits (K := K) ho hsol start_L hN hs2 (b := p i) (b' := p j)
          ((hpb i (Finset.mem_range.1 g2)).mono (by omega)) ((hpb j (Finset.mem_range.1 h1)).mono (by omega))
          fun h => hpp i j g1 (h.mono (by omega))
        · exact ⟨t, l, g⟩
        · exact absurd (Finset.mem_filter.2 ⟨h1, t, l, g⟩) h2
      have := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem h1, Finset.card_range] at this
      omega
    · have hsub : Finset.range M ⊆ V := fun i hi => by
        by_contra hn; exact h ⟨i, hi, hn⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_range] at this
      omega
  have hF : ∀ j : ℕ, ∃ t, j ∈ V → First rule K N (sh .L) t (p j) := by
    intro j
    by_cases hj : j ∈ V
    · obtain ⟨t, ht⟩ := first_ex (Finset.mem_filter.1 hj).2
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hj⟩
  choose F hF using hF
  have pos : ∀ {t : ℕ} {j : ℕ}, First rule K N (sh .L) t (p j) → ∃ t', t = t' + 1 := by
    intro t j h
    cases t with
    | zero => obtain ⟨⟨i, hi⟩, -⟩ := h; exact absurd hi (hps j i)
    | succ t => exact ⟨t, rfl⟩
  have Finj : ∀ i ∈ V, ∀ j ∈ V, F i = F j → i = j := by
    intro i hi j hj e
    by_contra hij
    have h1 := hF i hi
    have h2 := hF j hj
    rw [← e] at h2
    obtain ⟨t, ht⟩ := pos h1
    rw [ht] at h1 h2
    have hc := first_conn ho hsafe h1 ((hpb i (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)).mono (by omega))
    obtain ⟨⟨x, hx⟩, -⟩ := h1
    obtain ⟨⟨y, hy⟩, -⟩ := h2
    have := hc.box x y
    rw [hx, hy] at this
    exact hpp i j hij (this.mono (by norm_num))
  let S := V.image F
  have hS : S.card = V.card := Finset.card_image_of_injOn fun i hi j hj e => Finj i hi j hj e
  let e := S.orderEmbOfFin rfl
  -- the times of the first entries in their order
  let τ : ℕ → ℕ := fun i => if h : i < S.card then e ⟨i, h⟩ else 0
  have τlt : ∀ i j, i < j → j < n → τ i < τ j := by
    intro i j hij hj
    have h1 : j < S.card := by omega
    have h2 : i < S.card := by omega
    simp only [τ, h1, h2, dite_true]
    exact e.strictMono hij
  have τadd : ∀ d i, i + d < n → τ i + d ≤ τ (i + d) := by
    intro d
    induction d with
    | zero => intro i _; exact le_rfl
    | succ d ih =>
      intro i hi
      have h1 := ih i (by omega)
      have h2 := τlt (i + d) (i + (d + 1)) (by omega) hi
      omega
  have τF : ∀ i < n, ∃ j < M, First rule K N (sh .L) (τ i) (p j) := by
    intro i hi
    have h1 : i < S.card := by omega
    have h2 : τ i ∈ S := by simp only [τ, h1, dite_true]; exact Finset.orderEmbOfFin_mem S rfl _
    obtain ⟨j, h3, h4⟩ := Finset.mem_image.1 h2
    exact ⟨j, Finset.mem_range.1 (Finset.mem_filter.1 h3).1, by rw [← h4]; exact hF j h3⟩
  have hind : ∀ q < Q + 1, q * (k0 + 1) + (k0 + 1) < n := by
    intro q hq
    have : (q + 1) * (k0 + 1) ≤ (Q + 1) * (k0 + 1) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this
    simp only [n]; omega
  have blocks : ∀ q, ∃ t, q < Q + 1 → τ (q * (k0 + 1)) ≤ t ∧ t ≤ τ (q * (k0 + 1) + k0) ∧
      Conn (sq' rule K (sy N 0).Has (sh .L) t) ∧ ¬ In N 8 (sq' rule K (sy N 0).Has (sh .L) t) ∧
      -c ≤ lin a b (sq' rule K (sy N 0).Has (sh .L) t 0) ∧ lin a b (sq' rule K (sy N 0).Has (sh .L) t 0) ≤ c := by
    intro q
    by_cases hq : q < Q + 1
    · have h1 := hind q hq
      obtain ⟨j0, a0, b0⟩ := τF (q * (k0 + 1)) (by omega)
      obtain ⟨j1, a1, b1⟩ := τF (q * (k0 + 1) + k0) (by omega)
      obtain ⟨j2, a2, b2⟩ := τF (q * (k0 + 1) + (k0 + 1)) h1
      have h3 := τadd k0 (q * (k0 + 1)) (by omega)
      have h4 := τlt (q * (k0 + 1) + k0) (q * (k0 + 1) + (k0 + 1)) (by omega) h1
      obtain ⟨T, hT⟩ := pos b0
      obtain ⟨k, hk⟩ : ∃ k, τ (q * (k0 + 1) + k0) = T + 1 + k := ⟨τ (q * (k0 + 1) + k0) - (T + 1), by omega⟩
      rw [hT] at b0
      rw [hk] at b1
      have hne : j1 ≠ j2 := by
        rintro rfl
        have := b1.same b2
        omega
      obtain ⟨t, g1, g2, g3, g4, g5, g6⟩ := block ho hN hsafe hR hC hA b0 b1 b2 (by omega) (hpb _ a0) (hpb _ a1)
        (hp0 _) (hp0 _) (hpp _ _ hne) (by omega)
      exact ⟨t, fun _ => ⟨by omega, by omega, g3, g4, by omega, by omega⟩⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose t ht using blocks
  obtain ⟨x, hx, y, hy, hxy, hcd⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (s := Finset.range (Q + 1)) (t := cds c)
    (by rw [Finset.card_range]; exact Nat.lt_succ_self _)
    (f := fun q => cd N a b (sq' rule K (sy N 0).Has (sh .L) (t q))) fun q hq => by
      obtain ⟨-, -, g3, g4, g5, g6⟩ := ht q (Finset.mem_range.1 hq)
      exact cd_mem (boxed _) g3 g4 g5 g6
  have fin : ∀ x y, x < y → y < Q + 1 → cd N a b (sq' rule K (sy N 0).Has (sh .L) (t x)) =
      cd N a b (sq' rule K (sy N 0).Has (sh .L) (t y)) → False := by
    intro x y hxy hy h
    obtain ⟨-, f2, f3, f4, f5, f6⟩ := ht x (by omega)
    obtain ⟨g1, g2, g3, g4, -, -⟩ := ht y hy
    have h1 := hind y hy
    have h2 : (x + 1) * (k0 + 1) ≤ y * (k0 + 1) := Nat.mul_le_mul_right _ hxy
    rw [Nat.succ_mul] at h2
    have h3 := τlt (x * (k0 + 1) + k0) (y * (k0 + 1)) (by omega) (by omega)
    have h4 := τlt (y * (k0 + 1) + k0) (y * (k0 + 1) + (k0 + 1)) (by omega) h1
    obtain ⟨j, -, hj⟩ := τF (y * (k0 + 1) + (k0 + 1)) h1
    exact no_first (by omega) (cd_inj hR.ne (by simp only [N]; omega) (rim f3 f4) f5 f6 h).symm hj (by omega)
  rcases lt_or_gt_of_ne hxy with h | h
  · exact fin x y h (Finset.mem_range.1 hy) hcd
  · exact fin y x h (Finset.mem_range.1 hx) hcd.symm

end Count

/-! ## The moves of the four shapes, with an isolated particle that moves -/

/-- The moves of `opt`, and those of the isolated particle `2` of the shapes `A` and `C`: next to a fellow (`0`), or from
one free node to the next one (`1`). -/
def mv2 : Sh → Fin 3 → ℕ → Option Mo
  | .A, 2, 0 => some ⟨2, .B, 4, 2, 1, 0, -2, 0⟩
  | .A, 2, 1 => some ⟨4, .C, 5, 1, 0, 2, 0, -1⟩
  | .C, 2, 0 => some ⟨4, .B, 0, 0, 1, 2, 0, -1⟩
  | .C, 2, 1 => some ⟨2, .A, 1, 1, 0, 2, -1, 1⟩
  | s, j, v => opt s j v

section Engine
variable (M : Sh → Fin 3)

/-- The state after `n` moves, if the table has all entries. -/
def go (tab : ℕ → ℕ) : ℕ → St → Option St
  | 0, S => some S
  | n + 1, S => match mv2 S.s (M S.s) (lk tab S.s (pk (M S.s) S.k0 S.k1 S.k2)) with
    | none => none
    | some m => nx m S (go tab n)

/-- The node of particle `j` of the shape. -/
def ps (S : St) (j : Fin 3) : Node :=
  (S.x + (ro S.r (sh S.s j).1 (sh S.s j).2).1, S.y + (ro S.r (sh S.s j).1 (sh S.s j).2).2)

/-- The node that the isolated particle enters with move `1`. -/
def tg (S : St) : Node :=
  match S.s with
  | .A => (S.x + (ro S.r 0 (-1)).1, S.y + (ro S.r 0 (-1)).2)
  | _ => (S.x + (ro S.r (-1) 1).1, S.y + (ro S.r (-1) 1).2)

/-- Nobody is at `t` during `n` moves. -/
def fresh (tab : ℕ → ℕ) (t : Node) : ℕ → St → Bool
  | 0, S => !decide (ps S 0 = t) && !decide (ps S 1 = t) && !decide (ps S 2 = t)
  | n + 1, S => (!decide (ps S 0 = t) && !decide (ps S 1 = t) && !decide (ps S 2 = t)) &&
    match mv2 S.s (M S.s) (lk tab S.s (pk (M S.s) S.k0 S.k1 S.k2)) with
    | none => false
    | some m => nx m S (fresh tab t n)

/-- The place of a shape and its rotation in the list of a potential. -/
def ix : Sh → ℕ → ℕ
  | .A, r => r
  | .C, r => 6 + r
  | .L, r => 12 + r
  | .B, r => 18 + r

/-- The potential grows with the move `m`. -/
def grow (a b : ℤ) (φ : List ℕ) (σ : Sh) (r : ℕ) (m : Mo) : Bool :=
  decide ((φ.getD (ix σ r) 0 : ℤ) + 1 ≤ φ.getD (ix m.s ((r + m.dr) % 6)) 0 +
    lin a b (ro ((r + m.e) % 6) 1 0))

/-- The same for the move of the table, or for all moves if the entry is open. -/
def grows (tab : ℕ → ℕ) (a b : ℤ) (φ : List ℕ) (σ : Sh) (r : ℕ) : Bool :=
  match mv2 σ (M σ) (lk tab σ r) with
  | some m => grow a b φ σ r m
  | none => [0, 1, 2, 3].all fun v => match mv2 σ (M σ) v with
    | none => true
    | some m => grow a b φ σ r m

/-- **A case tree**: `b q n t0 t1 t2 t3`: from start `q` the entry that is needed after `n` moves is open; the tables with its
possible values are refuted by `t0`, …; `l q m n`: from start `q` the states after `m` and `n` moves are the same; `g q n`: from
start `q`, after `n` moves, the isolated particle enters a new node without a neighbour; `r a b φ`: for equal rotations the
motion rises, with the linear function `lin a b` and the potential `φ`. -/
inductive Ct
  | z
  | b (q n : ℕ) (t0 t1 t2 t3 : Ct)
  | l (q m n : ℕ)
  | g (q n : ℕ)
  | r (a b : ℤ) (φ : List ℕ)

/-- The check of a case tree. -/
def ck : Ct → (ℕ → ℕ) → Bool
  | .z, _ => false
  | .b q n t0 t1 t2 t3, tab => stq q fun S0 => match go M tab n S0 with
    | none => false
    | some S =>
      (((mv2 S.s (M S.s) 0).isNone || ck t0 (st1 tab (en S.s (pk (M S.s) S.k0 S.k1 S.k2)) 0)) &&
      ((mv2 S.s (M S.s) 1).isNone || ck t1 (st1 tab (en S.s (pk (M S.s) S.k0 S.k1 S.k2)) 1))) &&
      (((mv2 S.s (M S.s) 2).isNone || ck t2 (st1 tab (en S.s (pk (M S.s) S.k0 S.k1 S.k2)) 2)) &&
      ((mv2 S.s (M S.s) 3).isNone || ck t3 (st1 tab (en S.s (pk (M S.s) S.k0 S.k1 S.k2)) 3)))
  | .l q m n, tab => stq q fun S0 => match go M tab m S0 with
    | none => false
    | some S => match go M tab (n - m) S with
      | none => false
      | some S' => Nat.blt m n && same S S'
  | .g q n, tab => stq q fun S0 => match go M tab n S0 with
    | none => false
    | some S => ((decide (S.s = .A) || decide (S.s = .C)) && decide (M S.s = 2)) &&
      (Nat.beq (lk tab S.s (pk (M S.s) S.k0 S.k1 S.k2)) 1 && fresh M tab (tg S) n S0)
  | .r a b φ, tab => (!decide (a = 0) || !decide (b = 0)) &&
    [Sh.A, Sh.C, Sh.L, Sh.B].all fun σ => [0, 1, 2, 3, 4, 5].all fun r => grows M tab a b φ σ r

end Engine

theorem mv2_line (v : ℕ) : mv2 .L 1 v = opt .L 1 v := rfl

theorem mv2_lt {σ : Sh} {j : Fin 3} {v : ℕ} {m : Mo} (h : mv2 σ j v = some m) : v < 4 := by
  by_contra hv
  obtain ⟨u, rfl⟩ : ∃ u, v = u + 4 := ⟨v - 4, by omega⟩
  cases σ <;> fin_cases j <;> cases h

theorem mv2_next {σ : Sh} {j : Fin 3} {v : ℕ} {m : Mo} (h : mv2 σ j v = some m) : m.i ∈ perms ∧
    ∀ l, ((m.dx, m.dy) : Node) + R (m.dr : ZMod 6) (sh m.s l) = upd (sh σ) j (m.e : ZMod 6) (m.i l) := by
  have hv := mv2_lt h
  interval_cases v <;> cases σ <;> fin_cases j <;>
    first
      | (cases h; done)
      | (obtain rfl := Option.some.inj h; decide)

theorem mv2_inj : ∀ (j : Fin 3), ∀ v < 4, ∀ v' < 4, ∀ σ ∈ [Sh.A, Sh.C, Sh.L, Sh.B], (mv2 σ j v).isSome = true →
    (mv2 σ j v).map (fun m => (m.e : ZMod 6)) = (mv2 σ j v').map (fun m => (m.e : ZMod 6)) → v = v' := by decide

theorem mv2_eq {σ : Sh} {j : Fin 3} {v v' : ℕ} {m m' : Mo} (h : mv2 σ j v = some m) (h' : mv2 σ j v' = some m')
    (e : (m.e : ZMod 6) = m'.e) : v = v' ∧ m = m' := by
  have := mv2_inj j v (mv2_lt h) v' (mv2_lt h') σ (sh_all σ) (by rw [h]; rfl) (by rw [h, h']; simp [e])
  subst this
  exact ⟨rfl, Option.some.inj (h.symm.trans h')⟩

/-- **All moves of the four shapes**, as `opt_all`, also for an isolated mover. -/
theorem mv2_all : ∀ σ ∈ [Sh.A, Sh.C, Sh.L, Sh.B], ∀ j : Fin 3, (σ = .L → j = 1) → ∀ e : ZMod 6,
    (∃ l, sh σ l = sh σ j + dirVec e) ∨ OneColourSchedules.Apart (upd (sh σ) j e) ∨ Tri (upd (sh σ) j e) ∨
      (σ = .B ∧ j ≠ 1 ∧ e = 1) ∨ ∃ v ∈ [0, 1, 2, 3], (mv2 σ j v).any (fun m => decide ((m.e : ZMod 6) = e)) = true := by
  decide +kernel

/-- What the proof uses of the rule. -/
structure Mvs (rule : View 1 → Option (Fin 1) × Silbot.Action) (M : Sh → Fin 3) : Prop where
  one : OneEnabled rule
  uniq : ∀ σ j ρ, rel rule σ j ρ ≠ none → j = M σ
  line : M .L = 1
  ends : ∀ j ρ, j ≠ 1 → rel rule .B j ρ ≠ some 1
  walks : ∀ s, Start s → ∀ K : Fin 3 → ZMod 6, ∃ w, w 0 = s ∧ Walk rule K w
  flat : ∀ a b C Φ, ¬ Rises rule (fun _ => 0) a b C Φ

section Sound
variable {M : Sh → Fin 3} {K : Fin 3 → ZMod 6} {w : ℕ → Fin 3 → Node}

theorem tri_perm {p : Fin 3 → Fin 3} (hp : p ∈ perms) {s : Fin 3 → Node} (h : Tri s) : Tri fun i => s (p i) := by
  intro i
  dsimp only
  rcases perm_next p hp i with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b]
  · exact h (p i)
  · obtain ⟨σ, h1, h2⟩ := h (p i + 2)
    have e : ∀ x : Fin 3, x + 2 + 1 = x ∧ x + 2 + 2 = x + 1 := by decide
    rw [(e _).1, (e _).2] at h1 h2
    refine ⟨-σ, ?_, ?_⟩
    · rw [← h2, R_mul, neg_add_cancel, R_zero]
    · rw [← h1, R_mul, neg_add_cancel, R_zero]

/-- One move between calm configurations is a move of the list. -/
theorem cor_move (hM : Mvs rule M) {S : St} {u : Fin 3 → Node} (h : Cor K 0 S u) {i : Fin 3}
    {d : ZMod 6} (g1 : dc rule K u i = some d) (g2 : ∀ j, u j ≠ u i + dirVec d)
    (hc : Calm (Function.update u i (u i + dirVec d))) :
    ∃ v m, mv2 S.s (M S.s) v = some m ∧
      rel rule S.s (M S.s) ((pk (M S.s) S.k0 S.k1 S.k2 : ℕ) : ZMod 6) = some (m.e : ZMod 6) ∧
      Cor K 0 (nx m S id) (Function.update u i (u i + dirVec d)) ∧ d = (S.r : ZMod 6) + m.e ∧
      ∃ p ∈ perms, i = p (M S.s) ∧ ∀ j, u (p j) = pl (S.x, S.y) (S.r : ZMod 6) (sh S.s) j := by
  obtain ⟨h1, h2, p, hp, h3⟩ := h
  obtain ⟨j, rfl⟩ := perm_onto p hp i
  have hdc := dc_pl (rule := rule) (K := K) hp (fun j => (h3 j).1) (j := j)
    (ρ := ((pk j S.k0 S.k1 S.k2 : ℕ) : ZMod 6)) (by rw [(h3 j).2, sub_zero])
  rw [g1] at hdc
  obtain ⟨e, he, hde⟩ := Option.map_eq_some_iff.1 hdc.symm
  obtain rfl := hM.uniq S.s j _ (by rw [he]; simp)
  generalize hj : M S.s = j at *
  have tgt : u (p j) + dirVec d = ((S.x, S.y) : Node) + R (S.r : ZMod 6) (sh S.s j + dirVec e) := by
    rw [(h3 j).1, ← hde, R_add, R_dir]; unfold pl; rw [add_assoc]
  have hnew : ∀ l, Function.update u (p j) (u (p j) + dirVec d) (p l) =
      pl (S.x, S.y) (S.r : ZMod 6) (upd (sh S.s) j e) l := by
    intro l
    by_cases hl : l = j
    · subst hl
      rw [Function.update_self, tgt]; unfold pl upd; rw [Function.update_self]
    · rw [Function.update_of_ne fun e => hl (perm_inj p hp _ _ e), (h3 l).1]
      unfold pl upd; rw [Function.update_of_ne hl]
  rcases mv2_all S.s (sh_all _) j (fun hs => by rw [← hj, hs]; exact hM.line) e with ⟨l, t⟩ | t | t | ⟨t1, t2, t3⟩ | ⟨v, -, t⟩
  · refine absurd ?_ (g2 (p l))
    rw [tgt, (h3 l).1, ← t]; rfl
  · obtain ⟨a, b, hab, hf⟩ := apart_pl t (S.x, S.y) (S.r : ZMod 6)
    exact absurd ⟨p a, p b, fun e => hab (perm_inj p hp _ _ e), by rw [hnew, hnew]; exact hf⟩ hc.1
  · refine absurd ?_ hc.2
    have ht : Tri fun l => Function.update u (p j) (u (p j) + dirVec d) (p l) := by
      rw [show (fun l => Function.update u (p j) (u (p j) + dirVec d) (p l)) = _ from funext hnew]
      exact tri_pl t _ _
    obtain ⟨q, hq, hpq⟩ := perm_inv p hp
    have := tri_perm hq ht
    simpa only [hpq] using this
  · rw [t1, t3] at he
    exact absurd he (hM.ends j _ t2)
  · cases ho : mv2 S.s j v with
    | none => rw [ho] at t; cases t
    | some m =>
      rw [ho] at t
      have t : (m.e : ZMod 6) = e := of_decide_eq_true t
      subst t
      refine ⟨v, m, ho, he, ?_, hde.symm, p, hp, rfl, fun l => (h3 l).1⟩
      obtain ⟨hi, hg⟩ := mv2_next ho
      have lt : ∀ a : ℕ, a % 6 < 6 := fun a => Nat.mod_lt _ (by decide)
      have hpk : ∀ l, pk l (nx m S id).k0 (nx m S id).k1 (nx m S id).k2 = (pk (m.i l) S.k0 S.k1 S.k2 + m.dr) % 6 := by
        intro l
        unfold nx
        simp only [fz_eq, id]
        fin_cases l <;> rfl
      have hr : (nx m S id).r = (S.r + m.dr) % 6 := by unfold nx; simp only [fz_eq, id]
      have hs : (nx m S id).s = m.s := by unfold nx; simp only [fz_eq, id]
      have hxy : (((nx m S id).x, (nx m S id).y) : Node) = (S.x, S.y) + R (S.r : ZMod 6) (m.dx, m.dy) := by
        rw [← ro_eq h1]; unfold nx; simp only [fz_eq, id]; rfl
      refine ⟨by rw [hr]; exact lt _, fun l => by rw [hpk]; exact lt _, _, perm_comp p hp m.i hi, fun l => ⟨?_, ?_⟩⟩
      · rw [hnew, hxy, hr, hs, ZMod.natCast_mod, Nat.cast_add]
        unfold pl
        rw [← hg l, R_add, R_mul, add_assoc]
      · rw [(h3 (m.i l)).2, hpk, hr, ZMod.natCast_mod, ZMod.natCast_mod, Nat.cast_add, Nat.cast_add]; ring

/-- The entries of the table that are set are those of the rule. -/
def Fits (rule : View 1 → Option (Fin 1) × Silbot.Action) (M : Sh → Fin 3) (tab : ℕ → ℕ) : Prop :=
  ∀ σ k, k < 6 → ∀ m, mv2 σ (M σ) (lk tab σ k) = some m → rel rule σ (M σ) (k : ZMod 6) = some (m.e : ZMod 6)

/-- One step of a walk is a move of the list. -/
theorem walk_move (hM : Mvs rule M) (hw : Walk rule K w) {S : St} {n : ℕ} (h : Cor K 0 S (w n)) :
    ∃ v m, mv2 S.s (M S.s) v = some m ∧
      rel rule S.s (M S.s) ((pk (M S.s) S.k0 S.k1 S.k2 : ℕ) : ZMod 6) = some (m.e : ZMod 6) ∧
      Cor K 0 (nx m S id) (w (n + 1)) ∧ ∃ p ∈ perms, ∃ x, x = w n (p (M S.s)) + dirVec ((S.r : ZMod 6) + m.e) ∧
      (∀ j, w n (p j) = pl (S.x, S.y) (S.r : ZMod 6) (sh S.s) j) ∧
      ((∃ m ≤ n, ∃ j, w m j = x) ∨ Legal (w n) (p (M S.s)) x) := by
  obtain ⟨i, d, g1, g2, g3, g4⟩ := hw.step n
  have hc : Calm (Function.update (w n) i (w n i + dirVec d)) := by
    rw [← g3]
    refine ⟨hw.near hM.one (n + 1), fun t => ?_⟩
    obtain ⟨i', d', b1, -⟩ := hw.step (n + 1)
    rw [tri_none hM.one (hw.inj (n + 1)) t] at b1
    cases b1
  obtain ⟨v, m, a1, a2, a3, a4, p, hp, rfl, a5⟩ := cor_move hM h g1 g2 hc
  rw [← g3] at a3
  subst a4
  exact ⟨v, m, a1, a2, a3, p, hp, _, rfl, a5, g4⟩

/-- A move that the table gives is the move of the rule. -/
theorem fits_eq {tab : ℕ → ℕ} (ht : Fits rule M tab) {σ : Sh} {k v : ℕ} (hk : k < 6) {m m' : Mo}
    (h1 : mv2 σ (M σ) v = some m) (h2 : rel rule σ (M σ) (k : ZMod 6) = some (m.e : ZMod 6))
    (h3 : mv2 σ (M σ) (lk tab σ k) = some m') : v = lk tab σ k ∧ m = m' := by
  have := ht σ k hk m' h3
  rw [h2] at this
  exact mv2_eq h1 h3 (Option.some.inj this)

theorem go_ok (hM : Mvs rule M) (hw : Walk rule K w) {tab : ℕ → ℕ} (ht : Fits rule M tab) :
    ∀ (N : ℕ) {S S' : St} {n : ℕ}, Cor K 0 S (w n) → go M tab N S = some S' → Cor K 0 S' (w (n + N))
  | 0, S, S', n, h, e => by cases e; exact h
  | N + 1, S, S', n, h, e => by
    obtain ⟨v, m, a1, a2, a3, -⟩ := walk_move hM hw h
    unfold go at e
    cases hm : mv2 S.s (M S.s) (lk tab S.s (pk (M S.s) S.k0 S.k1 S.k2)) with
    | none => rw [hm] at e; cases e
    | some m' =>
      rw [hm] at e
      dsimp only at e
      rw [nx_eq] at e
      obtain rfl := (fits_eq ht (h.2.1 (M S.s)) a1 a2 hm).2
      have := go_ok hM hw ht N a3 e
      rwa [add_assoc, add_comm 1 N] at this

theorem ps_ok {S : St} {u : Fin 3 → Node} (h : Cor K 0 S u) {t : Node}
    (hf : (!decide (ps S 0 = t) && !decide (ps S 1 = t) && !decide (ps S 2 = t)) = true) (j : Fin 3) : u j ≠ t := by
  obtain ⟨h1, -, p, hp, h3⟩ := h
  obtain ⟨l, rfl⟩ := perm_onto p hp j
  have e : ∀ l, u (p l) = ps S l := fun l => by
    rw [(h3 l).1]; unfold pl ps; rw [ro_eq h1]; rfl
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hf
  rw [e]
  fin_cases l
  · exact hf.1.1
  · exact hf.1.2
  · exact hf.2

theorem fresh_ok (hM : Mvs rule M) (hw : Walk rule K w) {tab : ℕ → ℕ} (ht : Fits rule M tab) {t : Node} :
    ∀ (N : ℕ) {S : St} {n : ℕ}, Cor K 0 S (w n) → fresh M tab t N S = true → ∀ m ≤ N, ∀ j, w (n + m) j ≠ t
  | 0, S, n, h, e, m, hm, j => by
    obtain rfl := Nat.le_zero.1 hm
    exact ps_ok h e j
  | N + 1, S, n, h, e, m, hm, j => by
    unfold fresh at e
    rw [Bool.and_eq_true] at e
    obtain ⟨e1, e2⟩ := e
    rcases m with _ | m
    · exact ps_ok h e1 j
    obtain ⟨v, m1, a1, a2, a3, -⟩ := walk_move hM hw h
    cases hm1 : mv2 S.s (M S.s) (lk tab S.s (pk (M S.s) S.k0 S.k1 S.k2)) with
    | none => rw [hm1] at e2; cases e2
    | some m' =>
      rw [hm1] at e2
      dsimp only at e2
      rw [nx_eq] at e2
      obtain rfl := (fits_eq ht (h.2.1 (M S.s)) a1 a2 hm1).2
      have := fresh_ok hM hw ht N a3 e2 m (Nat.le_of_succ_le_succ hm) j
      rwa [add_assoc, add_comm 1 m] at this

/-- Setting an entry to the value of the rule. -/
theorem Fits.set (hL : M .L = 1) {tab : ℕ → ℕ} (ht : Fits rule M tab) {σ : Sh} {k v : ℕ} (hk : k < 6) {m : Mo}
    (hv : mv2 σ (M σ) v = some m) (hr : rel rule σ (M σ) (k : ZMod 6) = some (m.e : ZMod 6)) :
    Fits rule M (st1 tab (en σ k) (if σ = .L ∧ 3 ≤ k then flip4 v else v)) := by
  generalize hu : (if σ = .L ∧ 3 ≤ k then flip4 v else v) = u
  have same1 : ∀ j, st1 tab j u j = u := fun j => by unfold st1; rw [Nat.beq_refl]
  have h0 : lk (st1 tab (en σ k) u) σ k = v := by
    rw [lk_en _ _ hk, same1, ← hu]
    split_ifs
    · exact flip_flip v
    · rfl
  intro σ' k' hk' m' hm'
  by_cases he : en σ k = en σ' k'
  · obtain ⟨rfl, rfl | ⟨rfl, rfl⟩⟩ := en_eq hk hk' he
    · rw [h0] at hm'
      rw [hr, Option.some.inj (hv.symm.trans hm')]
    · rw [lk_flip _ hk, h0, hL, mv2_line] at hm'
      rw [hL, mv2_line] at hv
      rw [hL] at hr ⊢
      obtain ⟨m2, e1, e2⟩ := opt_flip hv
      rw [Option.some.inj (hm'.symm.trans e1), e2, ZMod.natCast_mod, Nat.cast_add,
        show ((3 : ℕ) : ZMod 6) = 3 from rfl, rel_line, hr]
      rfl
  · have : lk (st1 tab (en σ k) u) σ' k' = lk tab σ' k' := by
      have hn : st1 tab (en σ k) u (en σ' k') = tab (en σ' k') := by
        unfold st1
        rw [show Nat.beq (en σ' k') (en σ k) = false from by
          cases hb : Nat.beq (en σ' k') (en σ k) with
          | false => rfl
          | true => exact absurd (Nat.eq_of_beq_eq_true hb).symm he]
      rw [lk_en _ _ hk', lk_en _ _ hk', hn]
    rw [this] at hm'
    exact ht σ' k' hk' m' hm'

/-- Every start of the check is the start of a walk. -/
theorem start_ex (hM : Mvs rule M) (q : ℕ) : ∃ S0, (∀ k : St → Bool, stq q k = k S0) ∧
    ∃ (K : Fin 3 → ZMod 6) (w : ℕ → Fin 3 → Node), Walk rule K w ∧ Cor K 0 S0 (w 0) := by
  have lt : ∀ a : ℕ, a % 6 < 6 := fun a => Nat.mod_lt _ (by decide)
  have go : ∀ σ, Start (sh σ) → ∃ (K : Fin 3 → ZMod 6) (w : ℕ → Fin 3 → Node), Walk rule K w ∧
      Cor K 0 ⟨σ, 0, q / 36 % 6, q / 6 % 6, q % 6, 0, 0⟩ (w 0) := by
    intro σ hσ
    obtain ⟨w, h0, hw⟩ := hM.walks _ hσ fun j => ((0 : ℕ) : ZMod 6) - ((pk j (q / 36 % 6) (q / 6 % 6) (q % 6) : ℕ) : ZMod 6) - 0
    refine ⟨_, w, hw, Nat.zero_lt_succ 5, fun j => by fin_cases j <;> exact lt _, ![0, 1, 2], by decide, fun j => ?_⟩
    have e : (![0, 1, 2] : Fin 3 → Fin 3) j = j := by fin_cases j <;> rfl
    rw [e, h0]
    refine ⟨?_, rfl⟩
    unfold pl
    rw [Nat.cast_zero, R_zero]
    exact (zero_add _).symm
  cases hb : Nat.blt q 216 with
  | true => exact ⟨_, fun k => by unfold stq; simp only [fz_eq, hb], go .L start_L⟩
  | false => exact ⟨_, fun k => by unfold stq; simp only [fz_eq, hb], go .B start_B⟩

/-- The isolated particle would enter a new node without a neighbour. -/
theorem no_new (hM : Mvs rule M) (hw : Walk rule K w) {tab : ℕ → ℕ} (ht : Fits rule M tab) {S : St} {n : ℕ}
    (h : Cor K 0 S (w n)) (hs : S.s = .A ∨ S.s = .C) (h2 : M S.s = 2)
    (h1 : lk tab S.s (pk (M S.s) S.k0 S.k1 S.k2) = 1) (hf : ∀ m ≤ n, ∀ j, w m j ≠ tg S) : False := by
  obtain ⟨v, m, a1, a2, -, p, hp, x, hx, a5, a6⟩ := walk_move hM hw h
  have hv : v = 1 := by
    have hm : ∃ m', mv2 S.s (M S.s) (lk tab S.s (pk (M S.s) S.k0 S.k1 S.k2)) = some m' := by
      rw [h1, h2]; rcases hs with hs | hs <;> rw [hs] <;> exact ⟨_, rfl⟩
    obtain ⟨m', hm⟩ := hm
    rw [(fits_eq ht (h.2.1 (M S.s)) a1 a2 hm).1, h1]
  subst hv
  rw [h2] at a1 a6 hx
  have hxe : x = ((S.x, S.y) : Node) + R (S.r : ZMod 6) (sh S.s 2 + dirVec (m.e : ZMod 6)) := by
    rw [hx, a5]; unfold pl; rw [R_add, R_dir, add_assoc]
  have t : x = tg S ∧ ∀ j, j ≠ 2 → ∀ e, sh S.s 2 + dirVec (m.e : ZMod 6) ≠ sh S.s j + dirVec e := by
    rw [hxe]
    unfold tg
    rcases hs with hs | hs <;> rw [hs] at a1 ⊢ <;> obtain rfl := Option.some.inj a1 <;>
      refine ⟨?_, by decide⟩ <;> dsimp only <;> rw [ro_eq h.1]
    · rw [show sh .A 2 + dirVec ((4 : ℕ) : ZMod 6) = (0, -1) by decide]; rfl
    · rw [show sh .C 2 + dirVec ((2 : ℕ) : ZMod 6) = (-1, 1) by decide]; rfl
  rcases a6 with ⟨m1, hm1, j, hj⟩ | ⟨-, l, hl, e, he⟩
  · exact hf m1 hm1 j (hj.trans t.1)
  · obtain ⟨j, rfl⟩ := perm_onto p hp l
    refine t.2 j (fun e => hl (by rw [e])) (-(S.r : ZMod 6) + e) ?_
    rw [hxe, a5] at he
    unfold pl at he
    rw [add_assoc] at he
    have := congrArg (R (-(S.r : ZMod 6))) (add_left_cancel he)
    rwa [R_mul, neg_add_cancel, R_zero, R_add, R_mul, neg_add_cancel, R_zero, R_dir] at this

/-! ## A rising table gives a rising motion -/

/-- Particle `0` at the origin, the two others at places with coordinates from `-2` to `2`. -/
def tri3 (a b c d : Fin 5) : Fin 3 → Node := ![(0, 0), ((a : ℤ) - 2, (b : ℤ) - 2), ((c : ℤ) - 2, (d : ℤ) - 2)]

/-- A calm configuration is one of the four shapes. -/
theorem shape_dec : ∀ a b c d : Fin 5, tri3 a b c d 0 ≠ tri3 a b c d 1 → tri3 a b c d 0 ≠ tri3 a b c d 2 →
    tri3 a b c d 1 ≠ tri3 a b c d 2 → ¬ OneColourSchedules.Apart (tri3 a b c d) → ¬ Tri (tri3 a b c d) →
    ∃ σ ∈ [Sh.A, Sh.C, Sh.L, Sh.B], ∃ r : Fin 6, ∃ p ∈ perms, ∀ j,
      tri3 a b c d (p j) = tri3 a b c d (p 2) + R ((r : ℕ) : ZMod 6) (sh σ j) := by
  decide +kernel

theorem shape_ex {u : Fin 3 → Node} (hu : Function.Injective u) (hc : Calm u) : ∃ S, Cor (fun _ => 0) 0 S u := by
  have hx : ∀ i j, i ≠ j → Hex 2 (u j - u i) := fun i j hij => by
    by_contra h
    exact hc.1 ⟨i, j, hij, h⟩
  have five : ∀ z : ℤ, -2 ≤ z → z ≤ 2 → ∃ a : Fin 5, z = (a : ℤ) - 2 := fun z h1 h2 =>
    ⟨⟨(z + 2).toNat, by omega⟩, by simp only; omega⟩
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, -⟩ := hx 0 1 (by decide)
  obtain ⟨⟨h5, h6⟩, ⟨h7, h8⟩, -⟩ := hx 0 2 (by decide)
  obtain ⟨a, ha⟩ := five _ h1 h2
  obtain ⟨b, hb⟩ := five _ h3 h4
  obtain ⟨c, hc'⟩ := five _ h5 h6
  obtain ⟨d, hd⟩ := five _ h7 h8
  have e : ∀ j, tri3 a b c d j = u j - u 0 := by
    intro j
    fin_cases j
    · exact (sub_self _).symm
    · exact (Prod.ext ha hb : u 1 - u 0 = ((a : ℤ) - 2, (b : ℤ) - 2)).symm
    · exact (Prod.ext hc' hd : u 2 - u 0 = ((c : ℤ) - 2, (d : ℤ) - 2)).symm
  have es : ∀ i j, tri3 a b c d j - tri3 a b c d i = u j - u i := fun i j => by rw [e, e]; abel
  have ne : ∀ i j, i ≠ j → tri3 a b c d i ≠ tri3 a b c d j := fun i j hij h => by
    rw [e, e] at h
    exact hij (hu (sub_left_injective h))
  obtain ⟨σ, -, r, p, hp, h⟩ := shape_dec a b c d (ne 0 1 (by decide)) (ne 0 2 (by decide)) (ne 1 2 (by decide))
    (fun ⟨i, j, hij, hf⟩ => hc.1 ⟨i, j, hij, by rwa [es] at hf⟩)
    (fun ht => hc.2 fun i => by have := ht i; simp only [es] at this; exact this)
  refine ⟨⟨σ, r, r, r, r, (u (p 2)).1, (u (p 2)).2⟩, r.2, fun j => by fin_cases j <;> exact r.2, p, hp, fun j => ⟨?_, ?_⟩⟩
  · have := h j
    rw [e, e] at this
    unfold pl
    show u (p j) = u (p 2) + _
    rw [← sub_add_cancel (u (p j)) (u 0), this]
    abel
  · have : pk j (r : ℕ) (r : ℕ) (r : ℕ) = r := by fin_cases j <;> rfl
    show (0 : ZMod 6) = _
    rw [this]; simp

theorem getD_le (φ : List ℕ) : ∃ B, ∀ i, φ.getD i 0 ≤ B := by
  induction φ with
  | nil => exact ⟨0, fun i => by simp⟩
  | cons x l ih =>
    obtain ⟨B, hB⟩ := ih
    refine ⟨max x B, fun i => ?_⟩
    cases i with
    | zero => simp
    | succ i => simpa using Or.inr (hB i)

theorem lin_add (a b : ℤ) (x y : Node) : lin a b (x + y) = lin a b x + lin a b y := by
  unfold lin; simp only [Prod.fst_add, Prod.snd_add]; ring

/-- The motion for equal rotations rises if the check of the potential succeeds. -/
theorem rises_of (hM : Mvs rule M) {tab : ℕ → ℕ} (ht : Fits rule M tab) {a b : ℤ} {φ : List ℕ} (hab : a ≠ 0 ∨ b ≠ 0)
    (hg : ∀ σ, ∀ r < 6, grows M tab a b φ σ r = true) : ∃ C Φ, Rises rule (fun _ => 0) (3 * a) (3 * b) C Φ := by
  obtain ⟨B, hB⟩ := getD_le φ
  let g : (Fin 3 → Node) → Set ℕ := fun u => {n | ∃ S, Cor (fun _ => 0) 0 S u ∧ n = φ.getD (ix S.s S.r) 0}
  have hbd : ∀ u, BddAbove (g u) := fun u => ⟨B, by rintro _ ⟨S, -, rfl⟩; exact hB _⟩
  have hsup : ∀ u, sSup (g u) ≤ B := fun u => by
    rcases (g u).eq_empty_or_nonempty with h | h
    · rw [h]; simp
    · exact csSup_le h (by rintro _ ⟨S, -, rfl⟩; exact hB _)
  refine ⟨(|a| + |b|) * 2 + (|a| + |b|) * 2 + B, fun u => lin a b (u 0) + lin a b (u 1) + lin a b (u 2) + (sSup (g u) : ℕ),
    ⟨by omega, fun u hc => ?_, fun u i d hu hc h1 h2 h3 => ?_⟩⟩
  · have hx : ∀ i j, i ≠ j → Box 2 (u j - u i) := fun i j hij => by
      by_contra h
      exact hc.1 ⟨i, j, hij, fun hx => h ⟨hx.1, hx.2.1⟩⟩
    have s1 := lin_near a b (hx 0 1 (by decide))
    have s2 := lin_near a b (hx 0 2 (by decide))
    have s3 := lin_near a b (hx 1 0 (by decide))
    have s4 := lin_near a b (hx 2 0 (by decide))
    have s6 : lin (3 * a) (3 * b) (u 0) = 3 * lin a b (u 0) := by unfold lin; ring
    have s7 : ((sSup (g u) : ℕ) : ℤ) ≤ B := by exact_mod_cast hsup u
    have s8 : (0 : ℤ) ≤ (sSup (g u) : ℕ) := Int.natCast_nonneg _
    rw [s6]
    constructor <;> linarith
  · obtain ⟨S0, hS0⟩ := shape_ex hu hc
    obtain ⟨S, hS, hv⟩ := Nat.sSup_mem (s := g u) ⟨_, S0, hS0, rfl⟩ (hbd u)
    obtain ⟨v, m, a1, a2, a3, a4, -⟩ := cor_move hM hS h1 h2 h3
    have hk : pk (M S.s) S.k0 S.k1 S.k2 = S.r := by
      obtain ⟨p, -, hp⟩ := hS.2.2
      have h := (hp (M S.s)).2
      rw [sub_zero] at h
      have h := (ZMod.natCast_eq_natCast_iff' _ _ 6).1 (sub_eq_zero.1 h.symm)
      rw [Nat.mod_eq_of_lt hS.1, Nat.mod_eq_of_lt (hS.2.1 _)] at h
      exact h.symm
    have hgr : grow a b φ S.s S.r m = true := by
      have h := hg S.s S.r hS.1
      unfold grows at h
      cases hm : mv2 S.s (M S.s) (lk tab S.s S.r) with
      | some m' =>
        rw [hm] at h
        rw [hk] at a2
        rw [(fits_eq ht hS.1 a1 a2 hm).2]; exact h
      | none =>
        rw [hm] at h
        have hv4 := mv2_lt a1
        have h := List.all_eq_true.1 h v (by interval_cases v <;> simp)
        rw [a1] at h; exact h
    have hnew : φ.getD (ix m.s ((S.r + m.dr) % 6)) 0 ≤ sSup (g (Function.update u i (u i + dirVec d))) := by
      refine le_csSup (hbd _) ⟨_, a3, ?_⟩
      unfold nx; simp only [fz_eq, id]
    have hgr := of_decide_eq_true hgr
    have hd : lin a b (dirVec d) = lin a b (ro ((S.r + m.e) % 6) 1 0) := by
      rw [ro_eq (Nat.mod_lt _ (by decide)), ZMod.natCast_mod, Nat.cast_add, ← a4,
        show ((1, 0) : Node) = dirVec 0 by decide, R_dir, add_zero]
    have hsum : lin a b (Function.update u i (u i + dirVec d) 0) + lin a b (Function.update u i (u i + dirVec d) 1) +
        lin a b (Function.update u i (u i + dirVec d) 2) = lin a b (u 0) + lin a b (u 1) + lin a b (u 2) +
          lin a b (dirVec d) := by
      fin_cases i <;> simp [Function.update, lin_add] <;> ring
    have hnew : ((φ.getD (ix m.s ((S.r + m.dr) % 6)) 0 : ℕ) : ℤ) ≤
        (sSup (g (Function.update u i (u i + dirVec d))) : ℕ) := by exact_mod_cast hnew
    rw [hsum, hd, hv]
    linarith

/-- **The check is sound**: no solver with these movers has a table that is refuted. -/
theorem ck_sound (hM : Mvs rule M) : ∀ (t : Ct) (tab : ℕ → ℕ), Fits rule M tab → ck M t tab = true → False
  | .z, _, _, h => by cases h
  | .r a b φ, tab, ht, h => by
    unfold ck at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
    obtain ⟨C, Φ, hR⟩ := rises_of hM ht h.1 fun σ r hr =>
      List.all_eq_true.1 (List.all_eq_true.1 h.2 σ (sh_all σ)) r (by interval_cases r <;> simp)
    exact hM.flat _ _ _ _ hR
  | .g q n, tab, ht, h => by
    obtain ⟨S0, e, K, w, hw, h0⟩ := start_ex hM q
    unfold ck at h
    rw [e] at h
    cases h1 : go M tab n S0 with
    | none => rw [h1] at h; cases h
    | some S =>
      rw [h1] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      have c1 := go_ok hM hw ht n h0 h1
      rw [zero_add] at c1
      refine no_new hM hw ht c1 h.1.1 h.1.2 (Nat.eq_of_beq_eq_true h.2.1) fun m hm j => ?_
      have := fresh_ok hM hw ht n h0 h.2.2 m hm j
      rwa [zero_add] at this
  | .l q m n, tab, ht, h => by
    obtain ⟨S0, e, K, w, hw, h0⟩ := start_ex hM q
    unfold ck at h
    rw [e] at h
    cases h1 : go M tab m S0 with
    | none => rw [h1] at h; cases h
    | some S =>
      rw [h1] at h
      dsimp only at h
      cases h2 : go M tab (n - m) S with
      | none => rw [h2] at h; cases h
      | some S' =>
        rw [h2] at h
        simp only [Bool.and_eq_true] at h
        obtain rfl := same_eq h.2
        have hmn : m < n := Nat.le_of_ble_eq_true h.1
        have c1 := go_ok hM hw ht m h0 h1
        have c2 := go_ok hM hw ht (n - m) c1 h2
        rw [zero_add] at c1
        rw [show 0 + m + (n - m) = n by omega] at c2
        obtain ⟨-, -, p, hp, a1⟩ := c1
        obtain ⟨-, -, p', hp', a2⟩ := c2
        obtain ⟨g, hg, hgi⟩ := perm_inv p' hp'
        refine hw.no_return hM.one hmn (perm_comp p hp g hg) (fun i => ?_) fun i => ?_
        · rw [(a1 (g i)).1, ← (a2 (g i)).1, hgi]
        · rw [(a1 (g i)).2, ← (a2 (g i)).2, hgi]
  | .b q n t0 t1 t2 t3, tab, ht, h => by
    obtain ⟨S0, e, K, w, hw, h0⟩ := start_ex hM q
    unfold ck at h
    rw [e] at h
    cases h1 : go M tab n S0 with
    | none => rw [h1] at h; cases h
    | some S =>
      rw [h1] at h
      simp only [Bool.and_eq_true, Bool.or_eq_true, Option.isNone_iff_eq_none] at h
      obtain ⟨⟨g0, g1⟩, g2, g3⟩ := h
      have c1 := go_ok hM hw ht n h0 h1
      obtain ⟨v, m, a1, a2, -⟩ := walk_move hM hw c1
      have hset := ht.set hM.line (c1.2.1 (M S.s)) a1 a2
      have hu : ∃ m', mv2 S.s (M S.s) (if S.s = .L ∧ 3 ≤ pk (M S.s) S.k0 S.k1 S.k2 then flip4 v else v) = some m' := by
        split_ifs with hc
        · rw [hc.1, hM.line, mv2_line] at a1 ⊢
          obtain ⟨m', h, -⟩ := opt_flip a1
          exact ⟨m', h⟩
        · exact ⟨m, a1⟩
      generalize (if S.s = .L ∧ 3 ≤ pk (M S.s) S.k0 S.k1 S.k2 then flip4 v else v) = u at hset hu
      obtain ⟨m', hu⟩ := hu
      have := mv2_lt hu
      interval_cases u
      · exact g0.elim (fun g => by rw [g] at hu; cases hu) (ck_sound hM t0 _ hset)
      · exact g1.elim (fun g => by rw [g] at hu; cases hu) (ck_sound hM t1 _ hset)
      · exact g2.elim (fun g => by rw [g] at hu; cases hu) (ck_sound hM t2 _ hset)
      · exact g3.elim (fun g => by rw [g] at hu; cases hu) (ck_sound hM t3 _ hset)

end Sound

namespace Trees
open Ct

/-- The case tree for the movers 021 of the shapes `A`, `C`, `B`. -/
def t021 : Ct :=
  (b 216 0 (b 234 0 (l 216 0 2) (b 234 1 (l 234 0 2) z z z) (b 414 1 (l 415 0 6) (g 414 1) z z) z) (b 216 1 (l 216 0
  2) z z z) (b 288 1 (l 292 0 6) (g 288 1) z z) z)

/-- The case tree for the movers 022 of the shapes `A`, `C`, `B`. -/
def t022 : Ct :=
  (b 216 0 (b 217 0 (b 218 0 (b 219 0 (b 220 0 (b 221 0 (b 0 0 (b 18 1 (b 19 1 (b 20 1 (b 0 1 (b 22 1 (b 23 1 (b 6 0
  (r (0) (5) [0, 0, 18, 0, 0, 8, 0, 0, 13, 8, 11, 13, 3, 15, 12, 12, 15, 0, 6, 6, 14, 4, 7, 14]) (r (0) (5) [0, 16,
  18, 0, 0, 8, 0, 0, 13, 14, 0, 13, 2, 15, 12, 18, 15, 6, 6, 12, 14, 10, 6, 14]) (b 12 0 (l 6 0 9) (r (5) (0) [0, 0,
  16, 0, 0, 0, 0, 14, 0, 13, 0, 0, 12, 12, 2, 6, 18, 15, 1, 10, 22, 14, 6, 6]) (r (5) (0) [0, 0, 0, 0, 0, 0, 0, 8,
  11, 13, 0, 0, 12, 12, 2, 0, 3, 15, 1, 4, 7, 14, 6, 6]) (r (5) (0) [0, 0, 0, 0, 0, 16, 0, 14, 0, 13, 0, 0, 12, 18,
  2, 6, 2, 15, 1, 10, 6, 14, 6, 12])) (r (0) (5) [0, 0, 18, 0, 16, 8, 0, 0, 13, 14, 0, 13, 18, 15, 12, 12, 15, 6, 6,
  6, 14, 10, 22, 14])) (g 23 1) z z) (g 22 1) z z) (g 0 1) z z) (g 20 1) z z) (g 19 1) z z) (g 18 1) z z) (b 19 1 (l
  146 0 9) z z z) (b 0 1 (b 1 1 (b 2 1 (b 3 1 (b 4 1 (b 5 1 (b 6 0 (b 12 0 (r (-5) (5) [0, 0, 0, 0, 0, 0, 28, 0, 0,
  0, 19, 36, 1, 28, 40, 22, 12, 0, 34, 11, 6, 0, 10, 32]) (r (-5) (5) [0, 0, 46, 0, 0, 0, 28, 0, 0, 0, 34, 0, 16, 7,
  40, 22, 43, 0, 34, 11, 37, 0, 25, 11]) (l 0 0 9) (r (-5) (5) [0, 0, 0, 0, 0, 36, 28, 0, 0, 0, 34, 0, 16, 43, 40,
  22, 12, 0, 34, 11, 6, 0, 25, 47])) (r (0) (-5) [0, 16, 8, 0, 0, 18, 14, 0, 13, 0, 0, 13, 12, 15, 6, 18, 15, 12,
  10, 22, 14, 6, 6, 14]) (r (0) (-5) [0, 0, 8, 0, 0, 18, 8, 11, 13, 0, 0, 13, 12, 15, 0, 3, 15, 12, 4, 7, 14, 6, 6,
  14]) (r (0) (-5) [0, 0, 8, 0, 16, 18, 14, 0, 13, 0, 0, 13, 18, 15, 6, 2, 15, 12, 10, 6, 14, 6, 12, 14])) (g 5 1) z
  z) (g 4 1) z z) (g 3 1) z z) (g 2 1) z z) (g 1 1) z z) (g 0 1) z z) (b 4 1 (l 59 0 9) z z z)) z z z) z z z) z z z)
  z z z) z z z) z z z)

/-- The case tree for the movers 122 of the shapes `A`, `C`, `B`. -/
def t122 : Ct :=
  (b 216 0 (b 217 0 (b 218 0 (b 219 0 (b 220 0 (b 221 0 (b 0 0 (b 18 1 (b 19 1 (b 20 1 (b 0 1 (b 22 1 (b 23 1 (b 6 0
  (b 12 0 (r (0) (5) [0, 0, 0, 0, 0, 0, 1, 6, 6, 14, 12, 14, 6, 16, 13, 18, 8, 6, 7, 12, 7, 10, 8, 15]) (b 12 1 (r
  (0) (5) [0, 0, 19, 0, 0, 0, 1, 6, 6, 14, 13, 15, 6, 17, 13, 18, 8, 6, 7, 12, 7, 10, 9, 16]) (l 12 0 2) z z) (r (0)
  (5) [0, 0, 0, 0, 0, 0, 1, 6, 14, 14, 12, 0, 6, 2, 13, 18, 16, 6, 7, 12, 15, 10, 8, 1]) (b 12 1 (r (0) (5) [0, 0,
  0, 0, 0, 9, 1, 6, 15, 14, 13, 0, 6, 2, 13, 18, 17, 6, 7, 12, 16, 10, 9, 1]) (l 30 0 2) z z)) (b 6 1 (b 12 0 (r (0)
  (5) [0, 17, 0, 0, 0, 0, 1, 6, 6, 14, 13, 14, 6, 16, 13, 18, 8, 6, 7, 12, 7, 10, 9, 15]) (b 12 1 (r (0) (5) [0, 18,
  19, 0, 0, 0, 1, 6, 6, 14, 14, 15, 6, 17, 13, 18, 8, 6, 7, 12, 7, 10, 10, 16]) (l 12 0 2) z z) (r (0) (5) [0, 17,
  0, 0, 0, 0, 1, 6, 14, 14, 13, 0, 6, 2, 13, 18, 16, 6, 7, 12, 15, 10, 9, 1]) (b 12 1 (r (0) (5) [0, 18, 0, 0, 0, 9,
  1, 6, 15, 14, 14, 0, 6, 2, 13, 18, 17, 6, 7, 12, 16, 10, 10, 1]) (l 30 0 2) z z)) (l 6 0 2) z z) (b 12 0 (l 6 0 9)
  (b 12 1 (l 6 0 10) (l 12 0 2) z z) (r (5) (0) [0, 0, 0, 0, 0, 0, 6, 14, 12, 14, 1, 6, 13, 18, 8, 6, 6, 16, 7, 10,
  8, 15, 7, 12]) (b 12 1 (r (5) (0) [0, 0, 0, 0, 0, 17, 6, 14, 13, 14, 1, 6, 13, 18, 8, 6, 6, 16, 7, 10, 9, 15, 7,
  12]) (l 30 0 2) z z)) (b 6 1 (b 12 0 (l 6 0 10) (b 12 1 (l 6 0 11) (l 12 0 2) z z) (r (5) (0) [0, 0, 0, 0, 14, 0,
  6, 15, 12, 14, 1, 6, 13, 18, 8, 7, 4, 16, 7, 11, 8, 15, 7, 12]) (b 12 1 (r (5) (0) [0, 0, 0, 0, 14, 17, 6, 15, 13,
  14, 1, 6, 13, 18, 8, 7, 5, 16, 7, 11, 9, 15, 7, 12]) (l 30 0 2) z z)) (l 24 0 2) z z)) (g 23 1) z z) (g 22 1) z z)
  (g 0 1) z z) (g 20 1) z z) (g 19 1) z z) (g 18 1) z z) (b 0 1 (b 18 2 (b 19 2 (b 20 2 (b 0 2 (b 22 2 (b 23 2 (b 6
  0 (b 12 0 (r (0) (5) [14, 0, 0, 0, 0, 0, 1, 6, 6, 15, 12, 14, 4, 16, 13, 18, 8, 7, 7, 12, 7, 11, 8, 15]) (b 12 1
  (r (0) (5) [14, 0, 19, 0, 0, 0, 1, 6, 6, 15, 13, 15, 5, 17, 13, 18, 8, 7, 7, 12, 7, 11, 9, 16]) (l 12 0 2) z z) (r
  (0) (5) [14, 0, 0, 0, 0, 0, 1, 6, 14, 15, 12, 0, 4, 2, 13, 18, 16, 7, 7, 12, 15, 11, 8, 1]) (b 12 1 (r (0) (5)
  [14, 0, 0, 0, 0, 9, 1, 6, 15, 15, 13, 0, 5, 2, 13, 18, 17, 7, 7, 12, 16, 11, 9, 1]) (l 30 0 2) z z)) (b 6 1 (b 12
  0 (r (0) (5) [14, 17, 0, 0, 0, 0, 1, 6, 6, 15, 13, 14, 5, 16, 13, 18, 8, 7, 7, 12, 7, 11, 9, 15]) (b 12 1 (r (0)
  (5) [14, 18, 19, 0, 0, 0, 1, 6, 6, 15, 14, 15, 6, 17, 13, 18, 8, 7, 7, 12, 7, 11, 10, 16]) (l 12 0 2) z z) (r (0)
  (5) [14, 17, 0, 0, 0, 0, 1, 6, 14, 15, 13, 0, 5, 2, 13, 18, 16, 7, 7, 12, 15, 11, 9, 1]) (b 12 1 (r (0) (5) [14,
  18, 0, 0, 0, 9, 1, 6, 15, 15, 14, 0, 6, 2, 13, 18, 17, 7, 7, 12, 16, 11, 10, 1]) (l 30 0 2) z z)) (l 6 0 2) z z)
  (b 12 0 (l 6 0 10) (b 12 1 (l 6 0 11) (l 12 0 2) z z) (r (5) (0) [19, 0, 0, 0, 0, 0, 6, 14, 13, 15, 1, 6, 13, 18,
  8, 6, 6, 17, 7, 10, 9, 16, 7, 12]) (b 12 1 (r (5) (0) [19, 0, 0, 0, 0, 18, 6, 14, 14, 15, 1, 6, 13, 18, 8, 6, 6,
  17, 7, 10, 10, 16, 7, 12]) (l 30 0 2) z z)) (b 6 1 (b 12 0 (l 6 0 11) (b 12 1 (l 6 0 12) (l 12 0 2) z z) (r (5)
  (0) [19, 0, 0, 0, 14, 0, 6, 15, 13, 15, 1, 6, 13, 18, 8, 7, 5, 17, 7, 11, 9, 16, 7, 12]) (b 12 1 (r (5) (0) [19,
  0, 0, 0, 14, 18, 6, 15, 14, 15, 1, 6, 13, 18, 8, 7, 6, 17, 7, 11, 10, 16, 7, 12]) (l 30 0 2) z z)) (l 24 0 2) z
  z)) (g 23 2) z z) (g 22 2) z z) (g 0 2) z z) (g 20 2) z z) (g 19 2) z z) (g 18 2) z z) (l 0 0 2) z z) (b 0 1 (b 1
  1 (b 2 1 (b 3 1 (b 4 1 (b 5 1 (b 6 0 (b 12 0 (r (-5) (5) [0, 0, 0, 0, 0, 0, 34, 6, 11, 6, 25, 42, 11, 34, 46, 28,
  23, 6, 40, 17, 17, 2, 16, 38]) (b 12 1 (r (-5) (5) [0, 0, 52, 0, 0, 0, 34, 6, 11, 6, 26, 43, 11, 35, 46, 28, 23,
  6, 40, 17, 17, 2, 17, 39]) (l 12 0 2) z z) (l 0 0 9) (b 12 1 (l 0 0 10) (l 30 0 2) z z)) (b 6 1 (b 12 0 (r (-5)
  (5) [0, 30, 0, 0, 0, 0, 34, 6, 11, 6, 26, 42, 11, 34, 46, 28, 23, 6, 40, 17, 17, 2, 17, 38]) (b 12 1 (r (-5) (5)
  [0, 31, 52, 0, 0, 0, 34, 6, 11, 6, 27, 43, 11, 35, 46, 28, 23, 6, 40, 17, 17, 2, 18, 39]) (l 12 0 2) z z) (l 0 0
  10) (b 12 1 (l 0 0 11) (l 30 0 2) z z)) (l 6 0 2) z z) (b 12 0 (r (0) (-5) [0, 0, 0, 0, 0, 0, 14, 12, 0, 1, 6, 14,
  18, 16, 6, 6, 2, 13, 10, 8, 1, 7, 12, 15]) (b 12 1 (r (0) (-5) [0, 0, 9, 0, 0, 0, 14, 13, 0, 1, 6, 15, 18, 17, 6,
  6, 2, 13, 10, 9, 1, 7, 12, 16]) (l 12 0 2) z z) (r (5) (0) [0, 0, 0, 0, 0, 0, 14, 14, 12, 0, 1, 6, 13, 18, 16, 6,
  6, 2, 15, 10, 8, 1, 7, 12]) (b 12 1 (r (5) (0) [0, 0, 0, 0, 0, 17, 14, 14, 13, 0, 1, 6, 13, 18, 16, 6, 6, 2, 15,
  10, 9, 1, 7, 12]) (l 30 0 2) z z)) (b 6 1 (b 12 0 (r (0) (-5) [0, 0, 0, 0, 17, 0, 14, 13, 0, 1, 6, 14, 18, 16, 6,
  6, 2, 13, 10, 9, 1, 7, 12, 15]) (b 12 1 (r (0) (-5) [0, 0, 9, 0, 18, 0, 14, 14, 0, 1, 6, 15, 18, 17, 6, 6, 2, 13,
  10, 10, 1, 7, 12, 16]) (l 12 0 2) z z) (r (5) (0) [0, 0, 0, 0, 14, 0, 14, 15, 12, 0, 1, 6, 13, 18, 16, 7, 4, 2,
  15, 11, 8, 1, 7, 12]) (b 12 1 (r (5) (0) [0, 0, 0, 0, 14, 17, 14, 15, 13, 0, 1, 6, 13, 18, 16, 7, 5, 2, 15, 11, 9,
  1, 7, 12]) (l 30 0 2) z z)) (l 24 0 2) z z)) (g 5 1) z z) (g 4 1) z z) (g 3 1) z z) (g 2 1) z z) (g 1 1) z z) (g 0
  1) z z) (b 0 1 (b 0 2 (b 1 2 (b 2 2 (b 3 2 (b 4 2 (b 5 2 (b 6 0 (b 12 0 (r (-5) (5) [0, 0, 0, 39, 0, 0, 35, 6, 11,
  6, 26, 43, 11, 35, 47, 28, 23, 6, 41, 17, 17, 2, 17, 39]) (b 12 1 (r (-5) (5) [0, 0, 53, 39, 0, 0, 35, 6, 11, 6,
  27, 44, 11, 36, 47, 28, 23, 6, 41, 17, 17, 2, 18, 40]) (l 12 0 2) z z) (l 0 0 10) (b 12 1 (l 0 0 11) (l 30 0 2) z
  z)) (b 6 1 (b 12 0 (r (-5) (5) [0, 31, 0, 39, 0, 0, 35, 6, 11, 6, 27, 43, 11, 35, 47, 28, 23, 6, 41, 17, 17, 2,
  18, 39]) (b 12 1 (r (-5) (5) [0, 32, 53, 39, 0, 0, 35, 6, 11, 6, 28, 44, 11, 36, 47, 28, 23, 6, 41, 17, 17, 2, 19,
  40]) (l 12 0 2) z z) (l 0 0 11) (b 12 1 (l 0 0 12) (l 30 0 2) z z)) (l 6 0 2) z z) (b 12 0 (r (0) (-5) [0, 0, 0,
  14, 0, 0, 15, 12, 0, 1, 6, 14, 18, 16, 7, 4, 2, 13, 11, 8, 1, 7, 12, 15]) (b 12 1 (r (0) (-5) [0, 0, 9, 14, 0, 0,
  15, 13, 0, 1, 6, 15, 18, 17, 7, 5, 2, 13, 11, 9, 1, 7, 12, 16]) (l 12 0 2) z z) (r (5) (0) [0, 0, 0, 9, 0, 0, 15,
  14, 13, 0, 1, 6, 13, 18, 17, 6, 6, 2, 16, 10, 9, 1, 7, 12]) (b 12 1 (r (5) (0) [0, 0, 0, 9, 0, 18, 15, 14, 14, 0,
  1, 6, 13, 18, 17, 6, 6, 2, 16, 10, 10, 1, 7, 12]) (l 30 0 2) z z)) (b 6 1 (b 12 0 (r (0) (-5) [0, 0, 0, 14, 17, 0,
  15, 13, 0, 1, 6, 14, 18, 16, 7, 5, 2, 13, 11, 9, 1, 7, 12, 15]) (b 12 1 (r (0) (-5) [0, 0, 9, 14, 18, 0, 15, 14,
  0, 1, 6, 15, 18, 17, 7, 6, 2, 13, 11, 10, 1, 7, 12, 16]) (l 12 0 2) z z) (r (5) (0) [0, 0, 0, 9, 14, 0, 15, 15,
  13, 0, 1, 6, 13, 18, 17, 7, 5, 2, 16, 11, 9, 1, 7, 12]) (b 12 1 (r (5) (0) [0, 0, 0, 9, 14, 18, 15, 15, 14, 0, 1,
  6, 13, 18, 17, 7, 6, 2, 16, 11, 10, 1, 7, 12]) (l 30 0 2) z z)) (l 24 0 2) z z)) (g 5 2) z z) (g 4 2) z z) (g 3 2)
  z z) (g 2 2) z z) (g 1 2) z z) (g 0 2) z z) (l 18 0 2) z z)) z z z) z z z) z z z) z z z) z z z) z z z)

/-- The case tree for the movers 200 of the shapes `A`, `C`, `B`. -/
def t200 : Ct :=
  (b 216 0 (b 252 0 (b 288 0 (b 324 0 (b 360 0 (b 396 0 (b 0 0 (b 2 1 (l 199 0 9) z z z) (b 0 1 (b 1 1 (b 2 1 (b 3 1
  (b 4 1 (b 5 1 (b 6 0 (r (-5) (5) [34, 0, 31, 0, 0, 21, 0, 0, 31, 0, 13, 21, 43, 22, 25, 28, 16, 0, 37, 11, 19, 32,
  25, 0]) (r (-5) (5) [21, 18, 18, 0, 0, 8, 0, 0, 18, 0, 0, 8, 30, 22, 12, 15, 3, 10, 24, 11, 6, 19, 12, 14]) (r
  (-5) (5) [34, 0, 31, 0, 0, 21, 0, 33, 31, 0, 0, 21, 43, 22, 12, 28, 16, 25, 37, 11, 6, 32, 25, 29]) (b 12 0 (r (0)
  (5) [14, 0, 0, 0, 13, 0, 0, 0, 0, 0, 0, 16, 12, 12, 15, 18, 6, 2, 6, 6, 14, 22, 10, 1]) (l 0 0 9) (r (0) (5) [14,
  0, 0, 0, 13, 0, 0, 0, 16, 0, 0, 0, 18, 12, 15, 2, 6, 2, 12, 6, 14, 6, 10, 1]) (r (0) (5) [8, 0, 0, 0, 13, 11, 0,
  0, 0, 0, 0, 0, 12, 12, 15, 3, 0, 2, 6, 6, 14, 7, 4, 1]))) (g 5 1) z z) (g 4 1) z z) (g 3 1) z z) (g 2 1) z z) (g 1
  1) z z) (g 0 1) z z) (b 23 1 (l 76 0 9) z z z) (b 18 1 (b 19 1 (b 20 1 (b 0 1 (b 22 1 (b 23 1 (b 6 0 (r (5) (0)
  [0, 0, 16, 14, 0, 16, 0, 0, 11, 0, 18, 21, 18, 6, 15, 18, 12, 12, 17, 10, 19, 17, 6, 6]) (b 12 0 (r (0) (-5) [0,
  13, 0, 14, 0, 0, 0, 0, 0, 0, 0, 16, 2, 6, 2, 18, 12, 15, 6, 10, 1, 12, 6, 14]) (r (0) (-5) [0, 13, 11, 8, 0, 0, 0,
  0, 0, 0, 0, 0, 3, 0, 2, 12, 12, 15, 7, 4, 1, 6, 6, 14]) (r (0) (-5) [0, 13, 0, 14, 0, 0, 0, 0, 16, 0, 0, 0, 18, 6,
  2, 12, 12, 15, 22, 10, 1, 6, 6, 14]) (l 6 0 9)) (r (5) (0) [0, 0, 16, 14, 0, 16, 0, 8, 11, 0, 0, 21, 18, 6, 0, 18,
  12, 15, 17, 10, 1, 17, 6, 9]) (r (5) (0) [0, 0, 13, 11, 8, 13, 0, 0, 8, 0, 0, 18, 15, 3, 0, 15, 12, 12, 14, 7, 4,
  14, 6, 6])) (g 23 1) z z) (g 22 1) z z) (g 0 1) z z) (g 20 1) z z) (g 19 1) z z) (g 18 1) z z)) z z z) z z z) z z
  z) z z z) z z z) z z z)

/-- The case tree for the movers 201 of the shapes `A`, `C`, `B`. -/
def t201 : Ct :=
  (b 216 0 (b 234 0 (l 216 0 2) (b 235 1 (l 415 0 6) (g 235 1) z z) (b 234 1 (l 234 0 2) z z z) z) (b 220 1 (l 292 0
  6) (g 220 1) z z) (b 216 1 (l 216 0 2) z z z) z)

/-- The case tree for the movers 210 of the shapes `A`, `C`, `B`. -/
def t210 : Ct :=
  (b 216 0 (b 252 0 (b 288 0 (b 324 0 (b 360 0 (b 396 0 (b 0 0 (b 0 1 (b 0 2 (b 1 2 (b 2 2 (b 3 2 (b 4 2 (b 5 2 (b 6
  0 (b 6 1 (b 12 0 (b 12 1 (r (-5) (5) [28, 25, 24, 6, 0, 0, 0, 0, 0, 32, 19, 13, 36, 28, 12, 0, 10, 17, 30, 17, 6,
  0, 19, 21]) (l 30 0 2) z z) (r (-5) (5) [27, 25, 23, 6, 0, 0, 0, 0, 0, 31, 19, 0, 35, 28, 12, 0, 9, 17, 29, 17, 6,
  0, 18, 21]) (b 12 1 (r (0) (5) [15, 15, 6, 1, 0, 14, 0, 0, 18, 14, 9, 0, 18, 13, 2, 6, 7, 17, 12, 7, 1, 10, 11,
  16]) (l 12 0 2) z z) (r (0) (5) [15, 15, 6, 1, 0, 13, 0, 0, 0, 14, 9, 0, 18, 13, 2, 5, 7, 17, 12, 7, 1, 9, 11,
  16])) (l 24 0 2) z z) (b 12 0 (b 12 1 (r (-5) (5) [27, 24, 23, 6, 0, 0, 0, 0, 0, 31, 0, 12, 35, 28, 12, 0, 11, 16,
  29, 17, 6, 0, 18, 20]) (l 30 0 2) z z) (r (-5) (5) [26, 24, 22, 6, 0, 0, 0, 0, 0, 30, 0, 0, 34, 28, 12, 0, 11, 16,
  28, 17, 6, 0, 17, 20]) (b 12 1 (r (0) (5) [15, 14, 6, 1, 0, 13, 0, 0, 17, 14, 0, 0, 18, 13, 2, 5, 7, 16, 12, 7, 1,
  9, 11, 15]) (l 12 0 2) z z) (r (0) (5) [15, 14, 6, 1, 0, 12, 0, 0, 0, 14, 0, 0, 18, 13, 2, 4, 7, 16, 12, 7, 1, 8,
  11, 15])) (b 6 1 (b 12 0 (b 12 1 (l 0 0 12) (l 30 0 2) z z) (l 0 0 11) (b 12 1 (r (0) (5) [15, 6, 6, 1, 15, 14, 0,
  19, 18, 14, 0, 0, 18, 13, 17, 6, 7, 8, 12, 7, 16, 10, 11, 7]) (l 12 0 2) z z) (r (0) (5) [15, 6, 6, 1, 15, 13, 0,
  19, 0, 14, 0, 0, 18, 13, 17, 5, 7, 8, 12, 7, 16, 9, 11, 7])) (l 6 0 2) z z) (b 12 0 (b 12 1 (l 0 0 11) (l 30 0 2)
  z z) (l 0 0 10) (b 12 1 (r (0) (5) [15, 6, 6, 1, 14, 13, 0, 0, 17, 14, 0, 0, 18, 13, 16, 5, 7, 8, 12, 7, 15, 9,
  11, 7]) (l 12 0 2) z z) (r (0) (5) [15, 6, 6, 1, 14, 12, 0, 0, 0, 14, 0, 0, 18, 13, 16, 4, 7, 8, 12, 7, 15, 8, 11,
  7]))) (g 5 2) z z) (g 4 2) z z) (g 3 2) z z) (g 2 2) z z) (g 1 2) z z) (g 0 2) z z) (l 18 0 2) z z) (b 0 1 (b 1 1
  (b 2 1 (b 3 1 (b 4 1 (b 5 1 (b 6 0 (b 6 1 (b 12 0 (b 12 1 (r (-5) (5) [27, 25, 24, 6, 0, 0, 0, 0, 0, 0, 19, 13,
  36, 28, 12, 6, 9, 17, 30, 17, 6, 0, 18, 21]) (l 30 0 2) z z) (r (-5) (5) [26, 25, 23, 6, 0, 0, 0, 0, 0, 0, 19, 0,
  35, 28, 12, 6, 8, 17, 29, 17, 6, 0, 17, 21]) (b 12 1 (r (0) (5) [14, 15, 6, 1, 0, 14, 0, 0, 18, 0, 9, 0, 18, 13,
  2, 6, 6, 17, 12, 7, 1, 10, 10, 16]) (l 12 0 2) z z) (r (0) (5) [14, 15, 6, 1, 0, 13, 0, 0, 0, 0, 9, 0, 18, 13, 2,
  6, 6, 17, 12, 7, 1, 9, 10, 16])) (l 24 0 2) z z) (b 12 0 (b 12 1 (r (-5) (5) [26, 24, 23, 6, 0, 0, 0, 0, 0, 0, 0,
  12, 35, 28, 12, 6, 11, 16, 29, 17, 6, 0, 17, 20]) (l 30 0 2) z z) (r (-5) (5) [25, 24, 22, 6, 0, 0, 0, 0, 0, 0, 0,
  0, 34, 28, 12, 6, 11, 16, 28, 17, 6, 0, 16, 20]) (b 12 1 (r (0) (5) [14, 14, 6, 1, 0, 13, 0, 0, 17, 0, 0, 0, 18,
  13, 2, 6, 6, 16, 12, 7, 1, 9, 10, 15]) (l 12 0 2) z z) (r (0) (5) [14, 14, 6, 1, 0, 12, 0, 0, 0, 0, 0, 0, 18, 13,
  2, 6, 6, 16, 12, 7, 1, 8, 10, 15])) (b 6 1 (b 12 0 (b 12 1 (l 0 0 11) (l 30 0 2) z z) (l 0 0 10) (b 12 1 (r (0)
  (5) [14, 6, 6, 1, 15, 14, 0, 19, 18, 0, 0, 0, 18, 13, 17, 6, 6, 8, 12, 7, 16, 10, 10, 7]) (l 12 0 2) z z) (r (0)
  (5) [14, 6, 6, 1, 15, 13, 0, 19, 0, 0, 0, 0, 18, 13, 17, 6, 6, 8, 12, 7, 16, 9, 10, 7])) (l 6 0 2) z z) (b 12 0 (b
  12 1 (l 0 0 10) (l 30 0 2) z z) (l 0 0 9) (b 12 1 (r (0) (5) [14, 6, 6, 1, 14, 13, 0, 0, 17, 0, 0, 0, 18, 13, 16,
  6, 6, 8, 12, 7, 15, 9, 10, 7]) (l 12 0 2) z z) (r (0) (5) [14, 6, 6, 1, 14, 12, 0, 0, 0, 0, 0, 0, 18, 13, 16, 6,
  6, 8, 12, 7, 15, 8, 10, 7]))) (g 5 1) z z) (g 4 1) z z) (g 3 1) z z) (g 2 1) z z) (g 1 1) z z) (g 0 1) z z) (b 0 1
  (b 18 2 (b 19 2 (b 20 2 (b 0 2 (b 22 2 (b 23 2 (b 6 0 (b 6 1 (b 12 0 (b 12 1 (r (0) (-5) [1, 15, 14, 15, 6, 6, 14,
  0, 0, 0, 19, 18, 6, 7, 8, 18, 13, 17, 10, 11, 7, 12, 7, 16]) (l 30 0 2) z z) (r (0) (-5) [1, 15, 13, 15, 6, 6, 14,
  0, 0, 0, 19, 0, 5, 7, 8, 18, 13, 17, 9, 11, 7, 12, 7, 16]) (b 12 1 (l 6 0 12) (l 12 0 2) z z) (l 6 0 11)) (l 24 0
  2) z z) (b 12 0 (b 12 1 (r (0) (-5) [1, 14, 13, 15, 6, 6, 14, 0, 0, 0, 0, 17, 5, 7, 8, 18, 13, 16, 9, 11, 7, 12,
  7, 15]) (l 30 0 2) z z) (r (0) (-5) [1, 14, 12, 15, 6, 6, 14, 0, 0, 0, 0, 0, 4, 7, 8, 18, 13, 16, 8, 11, 7, 12, 7,
  15]) (b 12 1 (l 6 0 11) (l 12 0 2) z z) (l 6 0 10)) (b 6 1 (b 12 0 (b 12 1 (r (5) (0) [6, 1, 15, 14, 15, 6, 18,
  14, 0, 0, 0, 19, 17, 6, 7, 8, 18, 13, 16, 10, 11, 7, 12, 7]) (l 30 0 2) z z) (r (5) (0) [6, 1, 14, 13, 15, 6, 17,
  14, 0, 0, 0, 0, 16, 5, 7, 8, 18, 13, 15, 9, 11, 7, 12, 7]) (b 12 1 (r (5) (0) [6, 1, 0, 14, 15, 15, 18, 14, 9, 0,
  0, 0, 2, 6, 7, 17, 18, 13, 1, 10, 11, 16, 12, 7]) (l 12 0 2) z z) (r (5) (0) [6, 1, 0, 13, 15, 14, 17, 14, 0, 0,
  0, 0, 2, 5, 7, 16, 18, 13, 1, 9, 11, 15, 12, 7])) (l 6 0 2) z z) (b 12 0 (b 12 1 (r (5) (0) [6, 1, 15, 14, 14, 6,
  18, 0, 0, 0, 0, 19, 17, 6, 6, 8, 18, 13, 16, 10, 10, 7, 12, 7]) (l 30 0 2) z z) (r (5) (0) [6, 1, 14, 13, 14, 6,
  17, 0, 0, 0, 0, 0, 16, 6, 6, 8, 18, 13, 15, 9, 10, 7, 12, 7]) (b 12 1 (r (5) (0) [6, 1, 0, 14, 14, 15, 18, 0, 9,
  0, 0, 0, 2, 6, 6, 17, 18, 13, 1, 10, 10, 16, 12, 7]) (l 12 0 2) z z) (r (5) (0) [6, 1, 0, 13, 14, 14, 17, 0, 0, 0,
  0, 0, 2, 6, 6, 16, 18, 13, 1, 9, 10, 15, 12, 7]))) (g 23 2) z z) (g 22 2) z z) (g 0 2) z z) (g 20 2) z z) (g 19 2)
  z z) (g 18 2) z z) (l 0 0 2) z z) (b 18 1 (b 19 1 (b 20 1 (b 0 1 (b 22 1 (b 23 1 (b 6 0 (b 6 1 (b 12 0 (b 12 1 (r
  (0) (-5) [1, 15, 14, 14, 6, 6, 0, 0, 0, 0, 19, 18, 6, 6, 8, 18, 13, 17, 10, 10, 7, 12, 7, 16]) (l 30 0 2) z z) (r
  (0) (-5) [1, 15, 13, 14, 6, 6, 0, 0, 0, 0, 19, 0, 6, 6, 8, 18, 13, 17, 9, 10, 7, 12, 7, 16]) (b 12 1 (l 6 0 11) (l
  12 0 2) z z) (l 6 0 10)) (l 24 0 2) z z) (b 12 0 (b 12 1 (r (0) (-5) [1, 14, 13, 14, 6, 6, 0, 0, 0, 0, 0, 17, 6,
  6, 8, 18, 13, 16, 9, 10, 7, 12, 7, 15]) (l 30 0 2) z z) (r (0) (-5) [1, 14, 12, 14, 6, 6, 0, 0, 0, 0, 0, 0, 6, 6,
  8, 18, 13, 16, 8, 10, 7, 12, 7, 15]) (b 12 1 (l 6 0 10) (l 12 0 2) z z) (l 6 0 9)) (b 6 1 (b 12 0 (b 12 1 (r (5)
  (0) [6, 1, 15, 13, 15, 6, 0, 14, 0, 0, 0, 19, 17, 5, 7, 8, 18, 13, 16, 9, 11, 7, 12, 7]) (l 30 0 2) z z) (r (5)
  (0) [6, 1, 14, 12, 15, 6, 0, 14, 0, 0, 0, 0, 16, 4, 7, 8, 18, 13, 15, 8, 11, 7, 12, 7]) (b 12 1 (r (5) (0) [6, 1,
  0, 13, 15, 15, 0, 14, 9, 0, 0, 0, 2, 5, 7, 17, 18, 13, 1, 9, 11, 16, 12, 7]) (l 12 0 2) z z) (r (5) (0) [6, 1, 0,
  12, 15, 14, 0, 14, 0, 0, 0, 0, 2, 4, 7, 16, 18, 13, 1, 8, 11, 15, 12, 7])) (l 6 0 2) z z) (b 12 0 (b 12 1 (r (5)
  (0) [6, 1, 15, 13, 14, 6, 0, 0, 0, 0, 0, 19, 17, 6, 6, 8, 18, 13, 16, 9, 10, 7, 12, 7]) (l 30 0 2) z z) (r (5) (0)
  [6, 1, 14, 12, 14, 6, 0, 0, 0, 0, 0, 0, 16, 6, 6, 8, 18, 13, 15, 8, 10, 7, 12, 7]) (b 12 1 (r (5) (0) [6, 1, 0,
  13, 14, 15, 0, 0, 9, 0, 0, 0, 2, 6, 6, 17, 18, 13, 1, 9, 10, 16, 12, 7]) (l 12 0 2) z z) (r (5) (0) [6, 1, 0, 12,
  14, 14, 0, 0, 0, 0, 0, 0, 2, 6, 6, 16, 18, 13, 1, 8, 10, 15, 12, 7]))) (g 23 1) z z) (g 22 1) z z) (g 0 1) z z) (g
  20 1) z z) (g 19 1) z z) (g 18 1) z z)) z z z) z z z) z z z) z z z) z z z) z z z)

/-- The case tree for the movers 221 of the shapes `A`, `C`, `B`. -/
def t221 : Ct :=
  (b 216 0 (b 234 0 (l 216 0 2) (b 235 1 (l 415 0 6) (g 235 1) z z) (b 414 1 (l 415 0 6) (g 414 1) z z) z) (b 220 1
  (l 292 0 6) (g 220 1) z z) (b 288 1 (l 292 0 6) (g 288 1) z z) z)

end Trees

theorem ok021 : ck (mo 0 2 1) Trees.t021 (fun _ => 7) = true := by decide +kernel
theorem ok022 : ck (mo 0 2 2) Trees.t022 (fun _ => 7) = true := by decide +kernel
theorem ok122 : ck (mo 1 2 2) Trees.t122 (fun _ => 7) = true := by decide +kernel
theorem ok200 : ck (mo 2 0 0) Trees.t200 (fun _ => 7) = true := by decide +kernel
theorem ok201 : ck (mo 2 0 1) Trees.t201 (fun _ => 7) = true := by decide +kernel
theorem ok210 : ck (mo 2 1 0) Trees.t210 (fun _ => 7) = true := by decide +kernel
theorem ok221 : ck (mo 2 2 1) Trees.t221 (fun _ => 7) = true := by decide +kernel

/-! ## The movers of a solver -/

/-- In shape `σ` only particle `j` moves, for all rotations. -/
def Only (rule : View 1 → Option (Fin 1) × Silbot.Action) (σ : Sh) (j : Fin 3) : Prop :=
  ∀ i ρ, rel rule σ i ρ ≠ none → i = j

/-- **With at most one enabled particle every shape has one mover**, and on the straight line it is the middle. -/
theorem only_ex (ho : OneEnabled rule) (σ : Sh) : ∃ j, Only rule σ j := by
  by_cases hx : ∃ j ρ, rel rule σ j ρ ≠ none
  · obtain ⟨j, ρ, h⟩ := hx
    exact ⟨j, fun i ρ' h' => dc_one ho (sh_inj σ) h' h⟩
  · exact ⟨1, fun i ρ h => absurd ⟨i, ρ, h⟩ hx⟩

theorem only_line (ho : OneEnabled rule) : Only rule .L 1 := by
  have key : ∀ ρ, rel rule .L 2 (ρ - 3) = (rel rule .L 0 ρ).map (3 + ·) := fun ρ => by
    rw [show rel rule .L 0 ρ = want rule (-ρ) (1, 0) (2, 0) by unfold rel dc; congr 1,
      show rel rule .L 2 (ρ - 3) = want rule (-(ρ - 3)) (-2, 0) (-1, 0) by unfold rel dc; congr 1, ← want_turn,
      show R 3 ((1, 0) : Node) = (-1, 0) by decide, show R 3 ((2, 0) : Node) = (-2, 0) by decide, want_sym]
    congr 1; ring
  have h0 : ∀ ρ, rel rule .L 0 ρ = none := fun ρ => by
    by_contra h
    refine absurd (dc_one ho (sh_inj .L) (i := 0) (j := 2) h (K' := fun _ => -(ρ - 3)) ?_) (by decide)
    have := key ρ
    unfold rel at this h
    rw [this]; simpa using h
  intro j ρ hj
  fin_cases j
  · exact absurd (h0 ρ) hj
  · rfl
  · have := key (ρ + 3)
    rw [add_sub_cancel_right, h0] at this; exact absurd this hj

/-- An end of the bent start does not enter a new node without a neighbour. -/
theorem ends_of (ho : OneEnabled rule) (hW : ∀ s, Start s → ∀ K : Fin 3 → ZMod 6, ∃ w, w 0 = s ∧ Walk rule K w)
    (j : Fin 3) (ρ : ZMod 6) (hj : j ≠ 1) : rel rule .B j ρ ≠ some 1 := by
  intro he
  obtain ⟨w, h0, hw⟩ := hW (sh .B) start_B fun _ => -ρ
  obtain ⟨i, d, g1, -, -, g4⟩ := hw.step 0
  rw [h0] at g1 g4
  have he' : dc rule (fun _ => -ρ) (sh .B) j = some 1 := he
  obtain rfl := dc_one ho (sh_inj .B) (i := i) (j := j) (K := fun _ => -ρ) (K' := fun _ => -ρ) (by rw [g1]; simp)
    (by rw [he']; simp)
  obtain rfl : d = 1 := by rw [he'] at g1; exact (Option.some.inj g1).symm
  have t1 : ∀ i : Fin 3, i ≠ 1 → ∀ j, sh .B j ≠ sh .B i + dirVec 1 := by decide
  have t2 : ∀ i : Fin 3, i ≠ 1 → ∀ j, j ≠ i → ∀ e, sh .B i + dirVec 1 ≠ sh .B j + dirVec e := by decide
  rcases g4 with ⟨m, hm, l, hl⟩ | ⟨-, l, hl, e, h⟩
  · obtain rfl : m = 0 := Nat.le_zero.1 hm
    rw [h0] at hl; exact t1 i hj l hl
  · exact t2 i hj l hl e h

theorem no_table {M : Sh → Fin 3} (hM : Mvs rule M) (t : Ct) (h : ck M t (fun _ => 7) = true) : False := by
  refine ck_sound hM t _ (fun σ k hk m hm => ?_) h
  have : lk (fun _ => 7) σ k = 7 := by
    cases σ <;> interval_cases k <;> rfl
  rw [this] at hm
  exact absurd (mv2_lt hm) (by decide)

/-- The mover choices of the shapes `A`, `C`, `B` that are not refuted. -/
def left8 : List (Fin 3 × Fin 3 × Fin 3) :=
  [(0, 2, 0), (1, 2, 0), (1, 2, 1), (2, 0, 2), (2, 1, 1), (2, 1, 2), (2, 2, 0), (2, 2, 2)]

/-- **The movers of a solver are among eight choices.** -/
theorem left_of (ho : OneEnabled rule) {out : View 1 → Finset (List (ZMod 6))}
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) {a c b : Fin 3} (hA : Only rule .A a)
    (hC : Only rule .C c) (hB : Only rule .B b) : (a, c, b) ∈ left8 := by
  have hW : ∀ s, Start s → ∀ K : Fin 3 → ZMod 6, ∃ w, w 0 = s ∧ Walk rule K w := fun s hs K => walk_of ho hsol hs K
  have uniq : ∀ σ j ρ, rel rule σ j ρ ≠ none → j = mo a c b σ := by
    intro σ
    cases σ
    · exact hA
    · exact hC
    · exact only_line ho
    · exact hB
  by_cases h2 : a ≠ 2 ∧ c ≠ 2
  · exact (no_movers (M := mo a c b) ⟨ho, uniq, fun σ => by
      cases σ
      · exact decide_eq_true h2.1
      · exact decide_eq_true h2.2
      · rfl
      · rfl, fun j ρ hj => ends_of ho hW j ρ hj, hW⟩).elim
  · have hM : Mvs rule (mo a c b) := ⟨ho, uniq, rfl, fun j ρ hj => ends_of ho hW j ρ hj, hW, fun _ _ _ _ => no_rise ho hsol⟩
    have cases27 : ∀ a c b : Fin 3, ¬ (a ≠ 2 ∧ c ≠ 2) → (a, c, b) ∈ left8 ∨
        (a, c, b) ∈ [(0, 2, 1), (0, 2, 2), (1, 2, 2), (2, 0, 0), (2, 0, 1), (2, 1, 0), (2, 2, 1)] := by decide
    rcases cases27 a c b h2 with h | h
    · exact h
    · exfalso
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
      rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact no_table hM _ ok021
      · exact no_table hM _ ok022
      · exact no_table hM _ ok122
      · exact no_table hM _ ok200
      · exact no_table hM _ ok201
      · exact no_table hM _ ok210
      · exact no_table hM _ ok221

end OneColourAlone

open OneColourPhased OneColourAlone OneColourSchedules OneColourProximity OneColourSide Fresh in
/-- **A rule whose motion rises is no solver.** The rule has at most one enabled particle and may use the compass. For some
rotations `K` let a function of the configuration, which differs from a linear function of the node of particle `0` by at
most `C`, grow with every move in the plane between calm configurations (`Rises`). Then for every output rule there is an
admitted instance that it does not solve for the proximity goal: the particles go down only next to the boundary, so on a
large area they cannot visit all nodes. -/
theorem oneColourAlone_rising_fails (rule : View 1 → Option (Fin 1) × Silbot.Action) (ho : OneEnabled rule)
    {K : Fin 3 → ZMod 6} {a b C : ℤ} {Φ : (Fin 3 → Node) → ℤ} (hR : Rises rule K a b C Φ)
    (out : View 1 → Finset (List (ZMod 6))) : ∃ w : World, w.Admitted ∧ ¬ Solves .proximity (alg rule out) w := by
  by_contra h
  push Not at h
  exact no_rise ho h hR

open OneColourPhased OneColourAlone OneColourSchedules OneColourProximity OneColourSide Fresh in
/-- **[DiLuna2026Proximity] Corollary 2, second half, for 19 of the 27 choices of the movers.** Let the rule have at most one
enabled particle; it may use the compass, the isolated particle may move, and nothing is assumed about the boundary. Let `a`,
`c` and `b` be the particles that move in the shapes `A`, `C` (a pair and an isolated particle `2`) and `B` (bent, with
particle `1` in the middle). If `(a, c, b)` is not in the list `left8`, then for every output rule there is an admitted
instance that the rule does not solve for the proximity goal. -/
theorem oneColourAlone_fails (rule : View 1 → Option (Fin 1) × Silbot.Action) (ho : OneEnabled rule) {a c b : Fin 3}
    (hA : Only rule .A a) (hC : Only rule .C c) (hB : Only rule .B b) (hl : (a, c, b) ∉ left8)
    (out : View 1 → Finset (List (ZMod 6))) : ∃ w : World, w.Admitted ∧ ¬ Solves .proximity (alg rule out) w := by
  by_contra h
  push Not at h
  exact hl (left_of ho h hA hC hB)

open OneColourPhased OneColourAlone OneColourSchedules OneColourProximity OneColourSide Fresh in
/-- **What is left for the rules with at most one enabled particle**: a solver of every admitted instance has movers `a`, `c`,
`b` in the list `left8`, so in shape `A` or in shape `C` its isolated particle moves. (If Corollary 2 holds, no rule
satisfies `hsol`.) -/
theorem oneColourAlone_left (rule : View 1 → Option (Fin 1) × Silbot.Action) (ho : OneEnabled rule)
    (out : View 1 → Finset (List (ZMod 6))) (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) :
    ∃ a c b, Only rule .A a ∧ Only rule .C c ∧ Only rule .B b ∧ (a, c, b) ∈ left8 := by
  obtain ⟨a, hA⟩ := only_ex ho .A
  obtain ⟨c, hC⟩ := only_ex ho .C
  obtain ⟨b, hB⟩ := only_ex ho .B
  exact ⟨a, c, b, hA, hC, hB, left_of ho hsol hA hC hB⟩

end MobilityMatters.Survey.BlackHoleSearchAmoebots

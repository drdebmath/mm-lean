module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.ProximityRepaired
public import MobilityMatters.Formalization.Bound.BlackHoleSearchAmoebots.Proximity

@[expose] public section

/-!
# A two-colour rule of our own for three particles: proximity black hole search on every admitted area

Hub task #7379 (continues #7376). Model: `model_proximity` of `ParticleModel.lean`, unchanged, with its
declared restrictions. Source: [DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages.

**The rule in this file is ours and not the source's.** It is not the algorithm OPBHS of the paper
(Tables II-VI), and not the table of `ProximityRepaired.lean`. The table was found by a computer search;
the proof below does not depend on how it was found.

| Source | Lean name | Status |
|---|---|---|
| Theorem 5 (p. 21) for OPBHS as printed | `theorem5_printed_false` in `ProximityOpbhs.lean` | NEGATION PROVED there |
| some rule with at most two colours solves every admitted instance: the row `obligation_DiLuna2026Proximity_proximity_0_at_model` without its time bound | `finite_proximity_0` | PROVED. No hypothesis. The row itself, with `O(N)` rounds, is `ProximityLinear.row_proximity_0`. The witness is our rule, not OPBHS. The model admits no Δ start (its restriction R2) |
| the rule (ours) | `proximityAll`, `proximityAll_colours` | DEFINED; two colours |
| the rule solves every admitted instance (ours) | `proximityAll_solves` | PROVED. Hypothesis: `w.Admitted` |
| the hole-free walk of the rule reaches the hole (ours) | `all_hits` | PROVED. Hypothesis: `w.Admitted` |
| a table solves an instance if its walk reaches the hole (ours) | `solves_of_hitsT` | PROVED for every table `T`. Hypotheses: `w.Admitted`; `HitsT`, the walk of `T` from the start enters the hole, with one particle enabled at a time |
| pass along a row (ours) | `pass` | PROVED for every length. Hypotheses: `Shape A`; `Ready A ph a`, the gait is inside the area and its rear is not at the start of its row unless the row ends there; the hole is in the area and not under the gait; it is ahead on the two rows of the gait, or the arrival at the end of the row is good (`ArrW`) |
| turn at the end of a row (ours) | `turn` | PROVED. Hypotheses: `Shape A`, `Fit A j`, and the same statement for the row that follows (`Nxt`) |
| induction over the rows (ours) | `sweep`, `sweep_back` | PROVED for every number of rows. Hypotheses: `Shape A`, `Fit A j`; for `sweep` the hole is on the side of the next turn |
| the time bound `18N` (p. 22) | `uniform_eighteen` in `ProximityLinear.lean` | PROVED there for our rule. No bound is claimed in this file |

## The idea

The rule is *sequential*: in each configuration that occurs exactly one particle is enabled, so the
schedule does not matter, and a stale decision is a decision to stay. The three particles walk as a gait
on two neighbouring rows: two of them, of colour `m`, on the main row, the third, of colour `1 - m`, on
the row to the left. At the end of the row the gait turns, to the left if `m = 0` and to the right if
`m = 1`, takes the next row in the opposite direction and changes `m`; at the last row it turns back and
keeps `m`. So the rows are swept in one direction and then in the other. Where the last row has a single
node, the turn visits it.

## The proof

* **Direction.** The table commutes with the rotation by 60 degrees, so one direction is enough.
* **Windows.** A particle sees nodes within distance 2, so a turn, a start or a step of the gait depends
  only on the six bounds of the area near one node. The bounds are cut off at a box around that node
  (`clampW`), and finitely many windows are left. This covers areas of every size.
* **Five finite checks**, by the kernel (`decide +kernel`; no compiled code): `turnL_ok`, `turnR_ok` (the
  two turns), `startS_ok`, `startB_ok` (the starts on a line and bent), `gait_ok` (one step of the gait).
  A start in a triangle (Δ) is not admitted; this is the restriction R2 of our
  model. The source excludes Δ only when no particle sees the boundary (Theorem 2, p. 5).
* **Induction** over the rows still to come, `sweep` for the side of the next turn and `sweep_back` for
  the other side.

## Computer check, independent of Lean

A separate program followed the walk of this table on all 181 proper areas with extents at most 7 (23196
starts) and all 148 of extent 8 (33681 starts), with three to six sides, for both choices in symmetric
views: every node was visited. The theorems do not use this check.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace ProximityAllAreas

open ProximityRepaired

/-! ## The rule of a table, and the reduction for every table -/

/-- The rule that follows the table `T` (as `rule` of `ProximityRepaired.lean` follows `table`). -/
def ruleT (T : Tree) (v : View 2) : Option (Fin 2) × Silbot.Action :=
  if Two v then
    ((dirs.findSome? fun k => (T.find (vcode v k)).map (act k)).getD (none, .stay))
  else (none, .stay)

/-- The algorithm with table `T`, two colours, and the output rule of `ProximityRepaired.lean`. -/
abbrev algoT (T : Tree) : Algo := ⟨1, ruleT T, outRule⟩

/-- All results of an activation of `u` with fellows `a`, `b`, over the six frames. -/
def resT (T : Tree) (H : Node → Bool) (u a b : Pawn) : List Pawn :=
  [0, 1, 2, 3, 4, 5].filterMap fun k =>
    (T.find (codeN (fun z => dig H a b (u.1 + z)) k)).map (app u k)

section Reduction

variable {T : Tree}

theorem rule_nullT {A : Area} {s : Config 2} {i k : Fin 3}
    (h : ∀ j, s.alive j = true → (s.shape j).tail = none → j = i ∨ j = k) (r : ZMod 6) :
    ruleT T (look A s i ⟨r, false⟩) = (none, .stay) := by
  unfold ruleT
  refine ite_eq_right ?_
  rintro ⟨m, n, hne, hm, hn⟩
  rw [ringC_look] at hm hn
  have key : ∀ x, isC (cell A s (s.shape i).head ⟨r, false⟩ x) = true → x = (s.shape k).head := by
    intro x hx
    obtain ⟨hu, l, ha, ht, hl⟩ := cell_isC hx
    rcases h l ha ht with h' | h'
    · exact absurd (by rw [← hl, h']) hu
    · rw [← hl, h']
  exact hne (goff_inj r m n (add_left_cancel ((key _ hm).trans (key _ hn).symm)))

theorem decision_nullT {A : Area} {s : Config 2} {i k : Fin 3}
    (h : ∀ j, s.alive j = true → (s.shape j).tail = none → j = i ∨ j = k) (r : ZMod 6) :
    decision (algoT T) A s i ⟨r, false⟩ = (none, .stay) := by
  have hr := rule_nullT (T := T) (A := A) h r
  unfold decision
  split
  · show ((ruleT T (look A s i ⟨r, false⟩)).1,
      resolve A (s.shape i) ⟨r, false⟩ (ruleT T (look A s i ⟨r, false⟩)).2) = _
    rw [hr]; rfl
  · rfl

theorem decision_restT {A : Area} {f : Fin 3 → Pawn} {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (nij : N2 (f i).1 (f j).1) (nik : N2 (f i).1 (f k).1) (njk : N2 (f j).1 (f k).1)
    (hj : A.Has (f j).1) (hk : A.Has (f k).1) (r : ZMod 6) :
    (resT T (hasB A) (f i) (f j) (f k) = [] ∧
      decision (algoT T) A (cfgOf f) i ⟨r, false⟩ = (none, .stay)) ∨
    ∃ p ∈ resT T (hasB A) (f i) (f j) (f k),
      Does A (f i) p (decision (algoT T) A (cfgOf f) i ⟨r, false⟩) := by
  have hd : decision (algoT T) A (cfgOf f) i ⟨r, false⟩ =
      ((ruleT T (look A (cfgOf f) i ⟨r, false⟩)).1,
        resolve A ⟨(f i).1, none⟩ ⟨r, false⟩ (ruleT T (look A (cfgOf f) i ⟨r, false⟩)).2) := by
    unfold decision; exact ite_eq_left rfl
  rw [hd]
  unfold ruleT
  rw [ite_eq_left (two_look hij hik hjk nij nik njk hj hk r)]
  simp only [vcode_look hij hik hjk nij nik njk]
  cases hs : dirs.findSome? fun q => (T.find (codeN (fun z => dig (hasB A) (f j) (f k)
      ((f i).1 + z)) (r + q).val)).map (act q) with
  | none =>
    refine Or.inl ⟨?_, rfl⟩
    rw [List.findSome?_eq_none_iff] at hs
    unfold resT
    rw [List.filterMap_eq_nil_iff]
    intro n hn
    have hq : ∃ q ∈ dirs, (r + q).val = n := by
      have : ∀ r : ZMod 6, ∀ n ∈ [0, 1, 2, 3, 4, 5], ∃ q ∈ dirs, (r + q).val = n := by decide
      exact this r n hn
    obtain ⟨q, hq, rfl⟩ := hq
    have := hs q hq
    rw [Option.map_eq_none_iff] at this ⊢
    exact this
  | some b =>
    obtain ⟨q, -, hq⟩ := List.exists_of_findSome?_eq_some hs
    rw [Option.map_eq_some_iff] at hq
    obtain ⟨a, ha, rfl⟩ := hq
    refine Or.inr ⟨app (f i) (r + q).val a, ?_, ?_⟩
    · unfold resT
      rw [List.mem_filterMap]
      refine ⟨(r + q).val, ?_, by rw [ha]; rfl⟩
      have : ∀ n : ZMod 6, n.val ∈ [0, 1, 2, 3, 4, 5] := by decide
      exact this _
    · show Does A (f i) (app (f i) (r + q).val a)
        ((act q a).1, resolve A ⟨(f i).1, none⟩ ⟨r, false⟩ (act q a).2)
      unfold app act
      by_cases h18 : 18 ≤ a
      · rw [ite_eq_left h18, ite_eq_left h18]
        exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
      · rw [ite_eq_right h18, ite_eq_right h18]
        have hu : unit (((r + q).val + a / 3) % 6) = dirVec (r + (q + ldir (a / 3))) := by
          rw [← add_assoc]
          exact (app_dir (r + q) ⟨a / 3, by omega⟩).symm
        rw [hu]
        refine ⟨?_, Or.inr ⟨⟨_, rfl⟩, rfl⟩⟩
        by_cases h0 : a % 3 = 0
        · simp [h0]
        · simp [h0]

/-- The particle `u` with fellows `a`, `b` changes nothing, in every frame. -/
def IdleT (T : Tree) (H : Node → Bool) (u a b : Pawn) : Prop := ∀ p ∈ resT T H u a b, p = u

/-- **One safe step**: `q` and `r` are idle, `p` acts in every frame, and each of its results is a new
colour or a move to a free node of the area, next to one fellow and within distance 2 of both. -/
def GoodT (T : Tree) (H : Node → Bool) (p q r : Pawn) : Prop :=
  (N2 p.1 q.1 ∧ N2 p.1 r.1 ∧ N2 q.1 r.1) ∧ IdleT T H q p r ∧ IdleT T H r p q ∧ resT T H p q r ≠ [] ∧
    ∀ x ∈ resT T H p q r, x ≠ p ∧ (x.1 = p.1 ∨
      (H x.1 = true ∧ N2 x.1 q.1 ∧ N2 x.1 r.1 ∧ (N1 q.1 x.1 ∨ N1 r.1 x.1)))

instance (H : Node → Bool) (u a b : Pawn) : Decidable (IdleT T H u a b) := by
  unfold IdleT; infer_instance
instance (H : Node → Bool) (p q r : Pawn) : Decidable (GoodT T H p q r) := by
  unfold GoodT; infer_instance

/-- **The walk enters `h`**, whatever the frames: after finitely many safe steps the moving particle is
on `h`. -/
inductive HitsT (T : Tree) (A : Area) (h : Node) : (Fin 3 → Pawn) → Prop
  | step (f : Fin 3 → Pawn) (m i j : Fin 3) (hmi : m ≠ i) (hmj : m ≠ j) (hij : i ≠ j)
      (good : GoodT T (hasB A) (f m) (f i) (f j))
      (next : ∀ p ∈ resT T (hasB A) (f m) (f i) (f j), p.1 ≠ h → HitsT T A h (Function.update f m p)) :
      HitsT T A h f

/-- Every particle but `m` stays as it is in `C`. -/
def BystandT (T : Tree) (A : Area) (h : Node) (C : Config 2) (m : Fin 3) : Prop :=
  ∀ i ≠ m, C.alive i = true ∧ (C.shape i).tail = none ∧ (C.shape i).head ≠ h ∧
    ∀ r : ZMod 6, Null (C.colour i) (decision (algoT T) A C i ⟨r, false⟩)

theorem _root_.MobilityMatters.Survey.BlackHoleSearchAmoebots.ProximityRepaired.Phase.keepT {w : World} {o : Fin 3 → LocalOrientation} (ho : CommonChirality o) {C : Config 2}
    {m : Fin 3} {Q : Option (Decided 2) → Prop} (hb : BystandT T w.area w.hole C m) {s : State 2}
    (hs : Phase C m Q s) (e : Silbot.Event (Fin 3)) (h1 : e ≠ .look m) (h2 : e ≠ .move m) :
    Phase C m Q (State.step (algoT T) w o s e) := by
  obtain ⟨cfg, pend⟩ := s
  obtain ⟨hc, hQ, hr⟩ := hs
  change cfg = C at hc
  subst hc
  change Q (pend m) at hQ
  change ∀ i ≠ m, ∀ d, pend i = some d → Null (cfg.colour i) d at hr
  have upd : ∀ i ≠ m, ∀ a : Option (Decided 2), (∀ d, a = some d → Null (cfg.colour i) d) →
      Phase cfg m Q ⟨cfg, Function.update pend i a⟩ := by
    intro i hi a ha
    refine ⟨rfl, ?_, ?_⟩
    · show Q (Function.update pend i a m)
      rw [Function.update_of_ne hi.symm]; exact hQ
    · intro l hl d hd
      change Function.update pend i a l = some d at hd
      by_cases hli : l = i
      · subst hli; rw [Function.update_self] at hd; exact ha d hd
      · rw [Function.update_of_ne hli] at hd; exact hr l hl d hd
  cases e with
  | idle => exact ⟨rfl, hQ, hr⟩
  | look i =>
    have hi : i ≠ m := fun h => h1 (by rw [h])
    by_cases h : cfg.alive i = true ∧ pend i = none
    · rw [step_look (s := ⟨cfg, pend⟩) (algoT T) w o h.1 h.2]
      refine upd i hi _ fun d hd => ?_
      rw [← Option.some.inj hd, oriented (ho i)]
      exact (hb i hi).2.2.2 _
    · rw [step_look_idle (s := ⟨cfg, pend⟩) (algoT T) w o h]; exact ⟨rfl, hQ, hr⟩
  | move i =>
    have hi : i ≠ m := fun h => h2 (by rw [h])
    cases hp : pend i with
    | none =>
      rw [step_move_idle (s := ⟨cfg, pend⟩) (algoT T) w o (Or.inr hp)]; exact ⟨rfl, hQ, hr⟩
    | some d =>
      obtain ⟨ha, ht, hh, -⟩ := hb i hi
      rw [step_move (s := ⟨cfg, pend⟩) (algoT T) w o ha hp, act_null ha ht hh (hr i hi d hp)]
      exact upd i hi none fun d hd => nomatch hd

/-- Fairness brings the awaited event, and what every other event keeps still holds then. -/
theorem awaitT {w : World} {r : Silbot.Run (Fin 3)} {e : Silbot.Event (Fin 3)} {I : State 2 → Prop}
    (hI : ∀ t, I (states (algoT T) w r t) → r.ev t ≠ e → I (states (algoT T) w r (t + 1))) :
    ∀ n t, I (states (algoT T) w r t) → r.ev (t + n) = e →
      ∃ v ≥ t, r.ev v = e ∧ I (states (algoT T) w r v) := by
  intro n
  induction n with
  | zero => exact fun t h he => ⟨t, le_rfl, he, h⟩
  | succ n ih =>
    intro t h he
    by_cases h' : r.ev t = e
    · exact ⟨t, le_rfl, h', h⟩
    · obtain ⟨v, hv, h2⟩ := ih (t + 1) (hI t h h') (by rw [← he]; congr 1; omega)
      exact ⟨v, by omega, h2⟩

/-- **After the destruction each survivor `i` meets the goal.** -/
theorem goal_metT {w : World} {s : Config 2} {i k : Fin 3} (hi : s.alive i = true)
    (hk : s.alive k = true) (hkt : (s.shape k).tail = none)
    (only : ∀ l, s.alive l = true → l = i ∨ l = k) (hn : N2 (s.shape i).head (s.shape k).head)
    (hA : w.area.Has (s.shape k).head) (hh : N2 (s.shape i).head w.hole)
    (adj : lattice.Adj (s.shape i).head w.hole ∨ lattice.Adj (s.shape k).head w.hole) (r : ZMod 6) :
    GoalAt (algoT T) w s i ⟨r, false⟩ .proximity := by
  have walk1 : ∀ u : Node, ∀ a, walk ⟨r, false⟩ u [a] = u + dirVec (r + a) := fun _ _ => rfl
  have walk2 : ∀ u : Node, ∀ a b, walk ⟨r, false⟩ u [a, b] = u + dirVec (r + a) + dirVec (r + b) :=
    fun _ _ _ => rfl
  have back : ∀ a : ZMod 6, r + (-r + a) = a := fun a => add_neg_cancel_left r a
  have far_eq : ∀ d e, (look w.area s i ⟨r, false⟩).far d e = cell w.area s (s.shape i).head ⟨r, false⟩
      ((s.shape i).head + dirVec (r + d) + dirVec (r + e)) := fun _ _ => rfl
  show w.hole ∈ (outRule (look w.area s i ⟨r, false⟩)).image (walk ⟨r, false⟩ (s.shape i).head) ∧
    ∀ x ∈ (outRule (look w.area s i ⟨r, false⟩)).image (walk ⟨r, false⟩ (s.shape i).head),
      InN2 (s.shape i).head x ∧ ∃ j, s.alive j = true ∧ lattice.Adj (s.shape j).head x
  constructor
  · rw [Finset.mem_image]
    rcases adj with ⟨a, ha⟩ | ⟨g, hg⟩
    · refine ⟨[-r + a], ?_, by rw [walk1, back, ha]⟩
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    · obtain ⟨a, b, hab, h0⟩ := hh.dirs
      obtain ⟨d, e, hde, -⟩ := hn.dirs
      refine ⟨[-r + a, -r + b], ?_, by rw [walk2, back, back, hab, add_assoc]⟩
      refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨(-r + a, -r + b), ?_, rfl⟩)
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, sum_ne _ _ _ h0, -r + d, -r + e, -r + g, ?_, ?_⟩
      · rw [far_eq, back, back, add_assoc, ← hde, cell_contracted (k := k) hA hn.1 ?_ hkt]
        · rfl
        · refine at_eq hk rfl fun l hl hx => (only l hl).resolve_left fun h => ?_
          rw [h] at hx
          exact hn.1 hx.symm
      · have he : dirVec a + dirVec b = dirVec d + dirVec e + dirVec g := by
          have := hab.symm.trans hg
          rw [hde, add_assoc] at this
          exact add_left_cancel this
        have := congrArg (lin (-r)) he
        simpa only [lin_add, lin_dir] using this
  · intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    rcases Finset.mem_union.1 hl with hl | hl
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hl
      rw [walk1]
      refine ⟨⟨?_, r + a, Or.inl rfl⟩, i, hi, r + a, rfl⟩
      have : ∀ d : ZMod 6, dirVec d ≠ 0 := by decide
      simpa using this (r + a)
    · obtain ⟨⟨a, b⟩, hp, rfl⟩ := Finset.mem_image.1 hl
      obtain ⟨-, h0, d, e, g, hc, he⟩ := Finset.mem_filter.1 hp
      change dirVec a + dirVec b ≠ 0 at h0
      change dirVec a + dirVec b = _ at he
      rw [walk2]
      refine ⟨⟨?_, r + a, Or.inr ⟨r + b, rfl⟩⟩, ?_⟩
      · rw [add_assoc]; simpa using sum_ne r a b h0
      · rw [far_eq] at hc
        obtain ⟨-, l, ha, -, hx⟩ := cell_isC hc
        refine ⟨l, ha, r + g, ?_⟩
        have := congrArg (lin r) he
        simp only [lin_add, lin_dir] at this
        rw [hx, add_assoc, this]; abel

/-- **The main lemma**: if the walk enters the black hole, every admissible run is solved. -/
theorem solved_of_hitsT {w : World} {r : Silbot.Run (Fin 3)} (hr : Admissible (algoT T) w r)
    {f : Fin 3 → Pawn} (H : HitsT T w.area w.hole f) :
    (∀ i, w.area.Has (f i).1 ∧ (f i).1 ≠ w.hole) →
    ∀ t, (states (algoT T) w r t).cfg = cfgOf f →
      (∀ i d, (states (algoT T) w r t).pending i = some d → Null (f i).2 d) →
      ∃ t', SolvedFrom .proximity (algoT T) w r t' := by
  obtain ⟨ho, hph, hf⟩ := hr
  induction H with
  | step f m i j hmi hmj hij hG _ ih =>
  intro safe t ht hpt
  obtain ⟨⟨nmi, nmj, nij⟩, idi, idj, hne, hres⟩ := hG
  have hcases := three m i j hmi hmj hij
  have only : ∀ l, l ≠ m → l = i ∨ l = j := fun l hl => (hcases l).resolve_left hl
  have nullOf : ∀ (u : Pawn) (d : Decided 2), Does w.area u u d → Null u.2 d := by
    rintro u d ⟨h1, ⟨-, h2⟩ | ⟨h2, -⟩⟩
    · exact ⟨h2, h1⟩
    · exact absurd h2 (SimpleGraph.irrefl lattice)
  have nulli : ∀ q : ZMod 6, Null (f i).2 (decision (algoT T) w.area (cfgOf f) i ⟨q, false⟩) := by
    intro q
    rcases decision_restT (A := w.area) hmi.symm hij hmj nmi.symm nij nmj (safe m).1 (safe j).1 q with
      ⟨-, h⟩ | ⟨p, hp, h⟩
    · rw [h]; exact ⟨rfl, rfl⟩
    · rw [idi p hp] at h; exact nullOf _ _ h
  have nullj : ∀ q : ZMod 6, Null (f j).2 (decision (algoT T) w.area (cfgOf f) j ⟨q, false⟩) := by
    intro q
    rcases decision_restT (A := w.area) hmj.symm hij.symm hmi nmj.symm nij.symm nmi (safe m).1
      (safe i).1 q with ⟨-, h⟩ | ⟨p, hp, h⟩
    · rw [h]; exact ⟨rfl, rfl⟩
    · rw [idj p hp] at h; exact nullOf _ _ h
  -- the two others stay while nobody is expanded
  have by1 : BystandT T w.area w.hole (cfgOf f) m := by
    intro l hl
    refine ⟨rfl, rfl, (safe l).2, ?_⟩
    rcases only l hl with h | h
    · rw [h]; exact nulli
    · rw [h]; exact nullj
  -- 1. wait until the mover looks
  obtain ⟨⟨u, hu, hlook⟩, -⟩ := hf m t
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨t1, -, hl1, P1⟩ := awaitT (w := w) (r := r) (e := .look m)
    (I := Phase (cfgOf f) m fun o => ∀ d, o = some d → Null (f m).2 d)
    (fun t P he => by
      by_cases he' : r.ev t = .move m
      · show Phase _ _ _ (State.step (algoT T) w r.orient (states (algoT T) w r t) (r.ev t))
        rw [he']
        generalize states (algoT T) w r t = s at P
        obtain ⟨cfg, pend⟩ := s
        obtain ⟨hc, hQ, hrr⟩ := P
        change cfg = cfgOf f at hc
        subst hc
        cases hp : pend m with
        | none =>
          rw [step_move_idle (s := ⟨cfgOf f, pend⟩) (algoT T) w _ (Or.inr hp)]
          exact ⟨rfl, hQ, hrr⟩
        | some d =>
          rw [step_move (s := ⟨cfgOf f, pend⟩) (algoT T) w _ rfl hp,
            act_null (s := cfgOf f) rfl rfl (safe m).2 (hQ d hp)]
          refine ⟨rfl, ?_, fun l hl d hd => hrr l hl d ?_⟩
          · intro d hd
            change Function.update pend m none m = some d at hd
            rw [Function.update_self] at hd; exact nomatch hd
          · change Function.update pend m none l = some d at hd
            rwa [Function.update_of_ne hl] at hd
      · exact P.keepT ho by1 _ he he')
    n t ⟨ht, hpt m, fun l _ => hpt l⟩ hlook
  -- its decision
  obtain ⟨p, hp, hdoes⟩ : ∃ p ∈ resT T (hasB w.area) (f m) (f i) (f j),
      Does w.area (f m) p (decision (algoT T) w.area (cfgOf f) m (r.orient m)) := by
    rw [oriented (ho m)]
    rcases decision_restT (A := w.area) hmi hmj hij nmi nmj nij (safe i).1 (safe j).1
      (r.orient m).rot with ⟨h, -⟩ | h
    · exact absurd h hne
    · exact h
  obtain ⟨-, hpos⟩ := hres p hp
  generalize hdec : decision (algoT T) w.area (cfgOf f) m (r.orient m) = dec at hdoes
  have P2 : Phase (cfgOf f) m (fun o => o = some dec) (states (algoT T) w r (t1 + 1)) := by
    have hnone : (states (algoT T) w r t1).pending m = none :=
      (hph t1 m (by rw [P1.cfg]; rfl)).1 hl1
    show Phase _ _ _ (State.step (algoT T) w r.orient (states (algoT T) w r t1) (r.ev t1))
    rw [hl1, step_look (algoT T) w _ (by rw [P1.cfg]; rfl) hnone]
    refine ⟨P1.cfg, ?_, fun l hl d hd => P1.rest l hl d ?_⟩
    · show Function.update _ m _ m = _
      rw [Function.update_self, P1.cfg, hdec]
    · change Function.update (states (algoT T) w r t1).pending m _ l = some d at hd
      rwa [Function.update_of_ne hl] at hd
  -- 2. wait until it moves
  obtain ⟨-, ⟨u, hu, hmove⟩⟩ := hf m (t1 + 1)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hu
  obtain ⟨t2, -, hl2, P3⟩ := awaitT (w := w) (r := r) (e := .move m)
    (I := Phase (cfgOf f) m fun o => o = some dec)
    (fun t P he => by
      by_cases he' : r.ev t = .look m
      · show Phase _ _ _ (State.step (algoT T) w r.orient (states (algoT T) w r t) (r.ev t))
        rw [he', step_look_idle (algoT T) w _ fun h => nomatch P.mover.symm.trans h.2]
        exact P
      · exact P.keepT ho by1 _ he' he)
    n (t1 + 1) P2 hmove
  have pend_after : ∀ l d, Function.update (states (algoT T) w r t2).pending m none l = some d →
      l ≠ m ∧ Null (f l).2 d := by
    intro l d hd
    by_cases hl : l = m
    · rw [hl, Function.update_self] at hd; exact nomatch hd
    · rw [Function.update_of_ne hl] at hd; exact ⟨hl, P3.rest l hl d hd⟩
  have hstep : ∀ C, (∀ ha, (cfgOf f).act w.hole m ha dec = C) →
      states (algoT T) w r (t2 + 1) =
        ⟨C, Function.update (states (algoT T) w r t2).pending m none⟩ := by
    intro C hC
    show State.step (algoT T) w r.orient (states (algoT T) w r t2) (r.ev t2) = _
    have hcfg := P3.cfg
    have hmov := P3.mover
    rw [hl2]
    generalize states (algoT T) w r t2 = s at hcfg hmov
    obtain ⟨cfg, pend⟩ := s
    change cfg = cfgOf f at hcfg
    subst hcfg
    rw [step_move (s := ⟨cfgOf f, pend⟩) (algoT T) w _ rfl hmov]
    exact congrArg (fun c => State.mk c (Function.update pend m none)) (hC rfl)
  -- the next configuration of the walk is reached
  have goOn : p.1 ≠ w.hole → w.area.Has p.1 → ∀ t3,
      (states (algoT T) w r t3).cfg = cfgOf (Function.update f m p) →
      (∀ l d, (states (algoT T) w r t3).pending l = some d → l ≠ m ∧ Null (f l).2 d) →
      ∃ t', SolvedFrom .proximity (algoT T) w r t' := by
    intro hpo hpA t3 hc hq
    refine ih p hp hpo ?_ t3 hc ?_
    · intro l
      by_cases hl : l = m
      · rw [hl, Function.update_self]; exact ⟨hpA, hpo⟩
      · rw [Function.update_of_ne hl]; exact safe l
    · intro l d hd
      obtain ⟨hl, hn⟩ := hq l d hd
      rw [Function.update_of_ne hl]; exact hn
  obtain ⟨hcol, ⟨hsame, hstay⟩ | ⟨hadj, hto⟩⟩ := hdoes
  · -- a new colour only
    have hh : p.1 ≠ w.hole := by rw [hsame]; exact (safe m).2
    have hs := hstep _ fun ha => act_colour ha hsame hstay hcol hh
    exact goOn hh (by rw [hsame]; exact (safe m).1) (t2 + 1) (by rw [hs])
      (by rw [hs]; exact pend_after)
  · -- an expansion
    have hne' : p.1 ≠ (f m).1 := hadj.ne'
    obtain ⟨hA, npi, npj, hnext⟩ := hpos.resolve_left hne'
    have hpA : w.area.Has p.1 := by simpa [hasB] using hA
    rw [ite_eq_left hpA] at hto
    have hs := hstep _ fun ha => act_expand' ha hadj hto hcol (safe m).2
    have hfree : ∀ l ≠ m, (f l).1 ≠ p.1 := by
      intro l hl
      rcases only l hl with h | h
      · rw [h]; exact npi.1
      · rw [h]; exact npj.1
    have exp_tail : ((expd f m p).shape m).tail = some p.1 := by simp [expd]
    have exp_other : ∀ l ≠ m, (expd f m p).shape l = ⟨(f l).1, none⟩ := by
      intro l hl; simp [expd, Function.update_of_ne hl]
    have exp_col : ∀ l ≠ m, (expd f m p).colour l = (f l).2 := by
      intro l hl; simp [expd, Function.update_of_ne hl]
    -- the fellow of a bystander
    have fellow : ∀ l ≠ m, ∃ k, ∀ a, a ≠ m → a = l ∨ a = k := by
      intro l hl
      rcases only l hl with h | h
      · exact ⟨j, fun a ha => by rw [h]; exact only a ha⟩
      · exact ⟨i, fun a ha => by rw [h]; exact (only a ha).symm⟩
    have by2 : BystandT T w.area w.hole (expd f m p) m := by
      intro l hl
      refine ⟨rfl, by rw [exp_other l hl], by rw [exp_other l hl]; exact (safe l).2, fun q => ?_⟩
      obtain ⟨k, hk⟩ := fellow l hl
      rw [decision_nullT (k := k) (fun a _ hat => hk a fun h => by
        rw [h, exp_tail] at hat; exact nomatch hat)]
      exact ⟨rfl, rfl⟩
    have P4 : Phase (expd f m p) m (fun o => o = none) (states (algoT T) w r (t2 + 1)) := by
      rw [hs]
      refine ⟨rfl, Function.update_self .., fun l hl d hd => ?_⟩
      rw [exp_col l hl]; exact (pend_after l d hd).2
    -- 3. wait until it looks again
    obtain ⟨⟨u, hu, hlook⟩, -⟩ := hf m (t2 + 1)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hu
    obtain ⟨t3, -, hl3, P5⟩ := awaitT (w := w) (r := r) (e := .look m)
      (I := Phase (expd f m p) m fun o => o = none)
      (fun t P he => by
        by_cases he' : r.ev t = .move m
        · show Phase _ _ _ (State.step (algoT T) w r.orient (states (algoT T) w r t) (r.ev t))
          rw [he', step_move_idle (algoT T) w _ (Or.inr P.mover)]
          exact P
        · exact P.keepT ho by2 _ he he')
      n (t2 + 1) P4 hlook
    have P6 : Phase (expd f m p) m (fun o => o = some (none, .stay))
        (states (algoT T) w r (t3 + 1)) := by
      show Phase _ _ _ (State.step (algoT T) w r.orient (states (algoT T) w r t3) (r.ev t3))
      rw [hl3, step_look (algoT T) w _ (by rw [P5.cfg]; rfl) P5.mover]
      refine ⟨P5.cfg, ?_, fun l hl d hd => P5.rest l hl d ?_⟩
      · show Function.update _ m _ m = _
        rw [Function.update_self, P5.cfg]
        unfold decision
        rw [ite_eq_right (by rw [exp_tail]; exact fun h => nomatch h)]
      · change Function.update (states (algoT T) w r t3).pending m _ l = some d at hd
        rwa [Function.update_of_ne hl] at hd
    -- 4. wait until it contracts
    obtain ⟨-, ⟨u, hu, hmove⟩⟩ := hf m (t3 + 1)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hu
    obtain ⟨t4, -, hl4, P7⟩ := awaitT (w := w) (r := r) (e := .move m)
      (I := Phase (expd f m p) m fun o => o = some (none, .stay))
      (fun t P he => by
        by_cases he' : r.ev t = .look m
        · show Phase _ _ _ (State.step (algoT T) w r.orient (states (algoT T) w r t) (r.ev t))
          rw [he', step_look_idle (algoT T) w _ fun h => nomatch P.mover.symm.trans h.2]
          exact P
        · exact P.keepT ho by2 _ he' he)
      n (t3 + 1) P6 hmove
    have hs4 : states (algoT T) w r (t4 + 1) =
        ⟨if p.1 = w.hole then dead f m p else cfgOf (Function.update f m p),
          Function.update (states (algoT T) w r t4).pending m none⟩ := by
      show State.step (algoT T) w r.orient (states (algoT T) w r t4) (r.ev t4) = _
      have hcfg := P7.cfg
      have hmov := P7.mover
      rw [hl4]
      generalize states (algoT T) w r t4 = s at hcfg hmov
      obtain ⟨cfg, pend⟩ := s
      change cfg = expd f m p at hcfg
      subst hcfg
      rw [step_move (s := ⟨expd f m p, pend⟩) (algoT T) w _ rfl hmov, act_contract rfl hfree hne'.symm]
    have pend4 : ∀ l d, Function.update (states (algoT T) w r t4).pending m none l = some d →
        l ≠ m ∧ Null (f l).2 d := by
      intro l d hd
      by_cases hl : l = m
      · rw [hl, Function.update_self] at hd; exact nomatch hd
      · rw [Function.update_of_ne hl] at hd
        have := P7.rest l hl d hd
        rw [exp_col l hl] at this
        exact ⟨hl, this⟩
    by_cases hh : p.1 = w.hole
    · -- the mover is destroyed
      rw [ite_eq_left hh] at hs4
      have dead_m : (dead f m p).alive m = false := by simp [dead]
      have dead_alive : ∀ l ≠ m, (dead f m p).alive l = true := by
        intro l hl; simp [dead, Function.update_of_ne hl]
      have dead_shape : ∀ l ≠ m, (dead f m p).shape l = ⟨(f l).1, none⟩ := by
        intro l hl; simp [dead, Function.update_of_ne hl]
      have dead_ne : ∀ l, (dead f m p).alive l = true → l ≠ m := by
        intro l h h'; rw [h', dead_m] at h; exact nomatch h
      have by3 : BystandT T w.area w.hole (dead f m p) m := by
        intro l hl
        refine ⟨dead_alive l hl, by rw [dead_shape l hl], by rw [dead_shape l hl]; exact (safe l).2,
          fun q => ?_⟩
        obtain ⟨k, hk⟩ := fellow l hl
        rw [decision_nullT (k := k) (fun a haa _ => hk a (dead_ne a haa))]
        exact ⟨rfl, rfl⟩
      have P8 : ∀ n, Phase (dead f m p) m (fun _ => True) (states (algoT T) w r (t4 + 1 + n)) := by
        intro n
        induction n with
        | zero =>
          rw [Nat.add_zero, hs4]
          refine ⟨rfl, trivial, fun l hl d hd => ?_⟩
          have : (dead f m p).colour l = (f l).2 := by simp [dead, Function.update_of_ne hl]
          rw [this]; exact (pend4 l d hd).2
        | succ n ihn =>
          show Phase _ _ _ (State.step (algoT T) w r.orient (states (algoT T) w r (t4 + 1 + n))
            (r.ev (t4 + 1 + n)))
          have hd : (states (algoT T) w r (t4 + 1 + n)).cfg.alive m = false := by
            rw [ihn.cfg]; exact dead_m
          by_cases h1 : r.ev (t4 + 1 + n) = .look m
          · rw [h1, step_look_idle (algoT T) w _ fun h => by rw [hd] at h; exact nomatch h.1]
            exact ihn
          · by_cases h2 : r.ev (t4 + 1 + n) = .move m
            · rw [h2, step_move_idle (algoT T) w _ (Or.inl hd)]; exact ihn
            · exact ihn.keepT ho by3 _ h1 h2
      have h0 : (states (algoT T) w r (t4 + 1)).cfg = dead f m p := (P8 0).cfg
      have ai := dead_alive i hmi.symm
      have aj := dead_alive j hmj.symm
      have si := dead_shape i hmi.symm
      have sj := dead_shape j hmj.symm
      have gi : ∀ q, GoalAt (algoT T) w (dead f m p) i ⟨q, false⟩ .proximity := by
        refine goal_metT (k := j) ai aj (by rw [sj]) (fun a ha => only a (dead_ne a ha)) ?_ ?_ ?_ ?_
        · rw [si, sj]; exact nij
        · rw [sj]; exact (safe j).1
        · rw [si, ← hh]; exact npi.symm
        · rw [si, sj, ← hh]; exact hnext.imp N1.adj N1.adj
      have gj : ∀ q, GoalAt (algoT T) w (dead f m p) j ⟨q, false⟩ .proximity := by
        refine goal_metT (k := i) aj ai (by rw [si]) (fun a ha => (only a (dead_ne a ha)).symm)
          ?_ ?_ ?_ ?_
        · rw [si, sj]; exact nij.symm
        · rw [si]; exact (safe i).1
        · rw [sj, ← hh]; exact npj.symm
        · rw [si, sj, ← hh]; exact hnext.symm.imp N1.adj N1.adj
      refine ⟨t4 + 1, ⟨i, by rw [h0]; exact ai⟩, fun u hu => ?_, fun l hl => ?_⟩
      · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hu
        rw [(P8 n).cfg, h0]
      · rw [h0] at hl ⊢
        rw [oriented (ho l)]
        rcases only l (dead_ne l hl) with h | h
        · rw [h]; exact gi _
        · rw [h]; exact gj _
    · rw [ite_eq_right hh] at hs4
      exact goOn hh hpA (t4 + 1) (by rw [hs4]) (by rw [hs4]; exact pend4)

/-- **Reduction** (ours): the rule of table `T` solves an admitted world if its walk from the start, all particles of
colour B, enters the black hole. No schedule and no pending decision is left in the hypothesis. -/
theorem solves_of_hitsT {w : World} (hw : w.Admitted)
    (H : HitsT T w.area w.hole fun i => (w.start i, 0)) : Solves .proximity (algoT T) w := by
  intro r hr
  exact solved_of_hitsT hr H (fun i => ⟨hw.start_mem i, hw.start_safe i⟩) 0 rfl
    fun i d hd => by simp [states, initial] at hd

end Reduction

/-! ## The table -/

/-- **The table of this file** (ours, not the source's), 506 entries, found by a computer search. Keys and
values are written as for `ProximityRepaired.table`. -/
def fullTable : Tree :=
  (.node (.node (.node (.node (.node (.node (.node (.node (.node .nil 18 8 .nil) 27 7 (.node .nil
  131 16 .nil)) 194 17 (.node (.node .nil 1026 5 .nil) 4194306 5 (.node .nil 4980736 2 .nil)))
  6815744 1 (.node (.node (.node .nil 19136530 8 .nil) 19136538 8 (.node .nil 19136539 7 .nil))
  19136643 15 (.node (.node .nil 19136656 11 .nil) 19136706 17 (.node .nil 19136728 10 .nil))))
  19137538 5 (.node (.node (.node (.node .nil 19137560 1 .nil) 19137664 14 (.node .nil 19138064 2
  .nil)) 19138240 13 (.node (.node .nil 19144707 11 .nil) 19144720 8 (.node .nil 19144728 11
  .nil))) 19144896 4 (.node (.node (.node .nil 19145728 17 .nil) 19148802 10 (.node .nil 19148928
  5 .nil)) 19150336 16 (.node (.node .nil 19202050 5 .nil) 19202072 8 (.node .nil 19202176 2
  .nil))))) 19203584 7 (.node (.node (.node (.node (.node .nil 19210240 2 .nil) 19234819 4 (.node
  .nil 19234832 13 .nil)) 19235840 8 (.node (.node .nil 19247104 1 .nil) 287571992 2 (.node .nil
  287572096 19 .nil))) 421789712 19 (.node (.node (.node .nil 421789824 10 .nil) 1227096082 8
  (.node .nil 1227096091 7 .nil)) 1227096194 11 (.node (.node .nil 1227096195 16 .nil) 1227096208
  2 (.node .nil 1227096258 11 .nil)))) 1227096259 17 (.node (.node (.node (.node .nil 1227096272
  11 .nil) 1227096280 10 (.node .nil 1227097090 14 .nil)) 1227097112 1 (.node (.node .nil
  1227097216 14 .nil) 1227097616 2 (.node .nil 1227097792 14 .nil))) 1227104259 11 (.node (.node
  (.node .nil 1227104272 8 .nil) 1227104280 11 (.node .nil 1227104448 4 .nil)) 1227105280 17
  (.node (.node .nil 1227108354 10 .nil) 1227108480 5 (.node .nil 1227109888 16 .nil))))))
  1227161602 5 (.node (.node (.node (.node (.node (.node .nil 1227161624 8 .nil) 1227161728 11
  (.node .nil 1227163136 7 .nil)) 1227169792 2 (.node (.node .nil 1227194371 4 .nil) 1227194384 13
  (.node .nil 1227195392 8 .nil))) 1227206656 1 (.node (.node (.node .nil 1229717504 0 .nil)
  1231552512 1 (.node .nil 3643015168 7 .nil)) 9816769611 16 (.node (.node .nil 9816776779 11
  .nil) 9816777800 17 (.node .nil 9816780874 9 .nil)))) 9816835144 2 (.node (.node (.node (.node
  .nil 9816842312 2 .nil) 9816866891 13 (.node .nil 9816867912 19 .nil)) 9816868424 13 (.node
  (.node .nil 9816879176 1 .nil) 9817031754 14 (.node .nil 9817031755 16 .nil))) 9817038923 11
  (.node (.node (.node .nil 9817039944 17 .nil) 9817043018 9 (.node .nil 9817097288 0 .nil))
  9817104456 2 (.node (.node .nil 9817130568 13 .nil) 9817141320 1 (.node .nil 17199005824 11
  .nil))))) 18406965440 5 (.node (.node (.node (.node (.node .nil 18406966272 19 .nil) 20420231168
  8 (.node .nil 26996899968 19 .nil)) 26996900864 13 (.node (.node .nil 27936423936 7 .nil)
  78387347458 5 (.node .nil 78388133888 2 .nil))) 78389968896 1 (.node (.node (.node .nil
  78402289682 8 .nil) 78402289690 7 (.node .nil 78402289691 7 .nil)) 78402289795 16 (.node (.node
  .nil 78402289808 11 .nil) 78402289858 17 (.node .nil 78402289880 10 .nil)))) 78402290690 14
  (.node (.node (.node (.node .nil 78402290712 1 .nil) 78402290816 14 (.node .nil 78402291202 17
  .nil)) 78402291203 14 (.node (.node .nil 78402291328 14 .nil) 78402291392 13 (.node .nil
  78402297859 11 .nil))) 78402297872 8 (.node (.node (.node .nil 78402297880 11 .nil) 78402298048
  3 (.node .nil 78402298880 17 .nil)) 78402301954 10 (.node (.node .nil 78402302080 5 .nil)
  78402303488 16 .nil)))))) 78402355202 5 (.node (.node (.node (.node (.node (.node (.node .nil
  78402355224 8 .nil) 78402355328 11 (.node .nil 78402356736 7 .nil)) 78402363392 2 (.node (.node
  .nil 78402387971 4 .nil) 78402387984 13 (.node .nil 78402388992 8 .nil))) 78402400256 1 (.node
  (.node (.node .nil 78536246347 16 .nil) 78536253515 11 (.node .nil 78536254536 17 .nil))
  78536257610 9 (.node (.node .nil 78536259144 17 .nil) 78536311880 0 (.node .nil 78536319048 2
  .nil)))) 78536343627 13 (.node (.node (.node (.node .nil 78536344648 19 .nil) 78536345160 13
  (.node .nil 78536355912 1 .nil)) 78536508490 14 (.node (.node .nil 78536508491 16 .nil)
  78536515659 11 (.node .nil 78536516680 17 .nil))) 78536519754 9 (.node (.node (.node .nil
  78536521288 17 .nil) 78536574024 2 (.node .nil 78536581192 2 .nil)) 78536607304 13 (.node (.node
  .nil 78536618056 1 .nil) 78539128832 0 (.node .nil 78540963840 1 .nil))))) 78670725144 18 (.node
  (.node (.node (.node (.node .nil 78670726144 19 .nil) 147255723080 14 (.node .nil 147255985224
  14 .nil)) 233155330048 10 (.node (.node .nil 628280001088 1 .nil) 628292072010 15 (.node .nil
  628292125258 13 .nil))) 628292133448 2 (.node (.node (.node .nil 628292158027 14 .nil)
  628292166216 18 (.node .nil 628292321883 17 .nil)) 628292330051 5 (.node (.node .nil
  628292330064 17 .nil) 628292334146 16 (.node .nil 628292387394 5 .nil)))) 628292387408 12 (.node
  (.node (.node (.node .nil 628292395584 2 .nil) 628292420162 18 (.node .nil 628292420163 4 .nil))
  628294156880 19 (.node (.node .nil 628294156888 2 .nil) 628294943296 1 (.node .nil 628296254032
  1 .nil))) 628296778304 1 (.node (.node (.node .nil 628310934080 5 .nil) 628327711296 4 (.node
  .nil 1099530765312 14 .nil)) 1100738724864 14 (.node (.node .nil 1109328397384 14 .nil)
  1109328404552 19 (.node .nil 1109328494664 18 .nil)))))) 1109328659528 14 (.node (.node (.node
  (.node (.node (.node .nil 1109328666696 19 .nil) 1109328756808 18 (.node .nil 1177913918976 18
  .nil)) 1177913925632 19 (.node (.node .nil 1178047874632 18 .nil) 1178048136776 18 (.node .nil
  1305689194496 11 .nil))) 1306897154048 11 (.node (.node (.node .nil 1315486826568 11 .nil)
  1315487088712 11 (.node .nil 1727669732352 19 .nil)) 1727669739520 16 (.node (.node .nil
  1727803752520 14 .nil) 1727803785288 18 (.node .nil 1727804014664 14 .nil)))) 1727804047432 18
  (.node (.node (.node (.node .nil 1786725531648 10 .nil) 1787933491200 10 (.node .nil
  1796523163720 10 .nil)) 1796523425864 10 (.node (.node .nil 1865242640456 13 .nil) 1865242902600
  13 (.node .nil 5016540938258 8 .nil))) 5016540938266 8 (.node (.node (.node .nil 5016540938267 7
  .nil) 5016540938371 15 (.node .nil 5016540938384 11 .nil)) 5016540938434 17 (.node (.node .nil
  5016540938456 10 .nil) 5016540939266 5 (.node .nil 5016540939288 1 .nil))))) 5016540939392 14
  (.node (.node (.node (.node (.node .nil 5016540939792 2 .nil) 5016540939968 13 (.node .nil
  5016540946448 8 .nil)) 5016540946456 11 (.node (.node .nil 5016540946624 4 .nil) 5016540950656
  17 (.node .nil 5016541003904 2 .nil))) 5016809373720 18 (.node (.node (.node .nil 5016809373824
  19 .nil) 5016943591440 19 (.node .nil 5016943591552 10 .nil)) 5017748897810 8 (.node (.node .nil
  5017748897819 7 .nil) 5017748897922 11 (.node .nil 5017748897923 16 .nil)))) 5017748897936 2
  (.node (.node (.node (.node .nil 5017748897986 15 .nil) 5017748898000 10 (.node .nil
  5017748898008 10 .nil)) 5017748898818 14 (.node (.node .nil 5017748898840 1 .nil) 5017748898944
  14 (.node .nil 5017748899344 2 .nil))) 5017748905987 11 (.node (.node (.node .nil 5017748906000
  8 .nil) 5017748906008 11 (.node .nil 5017748906176 4 .nil)) 5017748907008 17 (.node (.node .nil
  5017748910082 10 .nil) 5017748910096 2 .nil))))))) 5017748910208 4 (.node (.node (.node (.node
  (.node (.node (.node (.node .nil 5017748910272 17 .nil) 5017748911104 17 (.node .nil
  5017748911616 16 .nil)) 5017748963330 5 (.node (.node .nil 5017748963352 8 .nil) 5017748963456 2
  (.node .nil 5017748963520 14 .nil))) 5017748964864 6 (.node (.node (.node .nil 5017748971520 2
  .nil) 5017748996099 4 (.node .nil 5017748996112 13 .nil)) 5017748997120 8 (.node (.node .nil
  5017749008384 1 .nil) 5017751519232 0 (.node .nil 5017753354240 1 .nil)))) 5020164816896 7
  (.node (.node (.node (.node .nil 5026189672450 5 .nil) 5026190458880 2 (.node .nil 5026192293888
  1 .nil)) 5026204614674 8 (.node (.node .nil 5026204614682 7 .nil) 5026204614683 7 (.node .nil
  5026204614787 16 .nil))) 5026204614800 11 (.node (.node (.node .nil 5026204614850 17 .nil)
  5026204614872 10 (.node .nil 5026204615682 14 .nil)) 5026204615704 1 (.node (.node .nil
  5026204615808 14 .nil) 5026204616194 17 (.node .nil 5026204616195 14 .nil))))) 5026204616208 18
  (.node (.node (.node (.node (.node .nil 5026204616384 13 .nil) 5026204622851 11 (.node .nil
  5026204622864 17 .nil)) 5026204622872 11 (.node (.node .nil 5026204622976 17 .nil) 5026204623040
  4 (.node .nil 5026204623872 8 .nil))) 5026204626946 10 (.node (.node (.node .nil 5026204627072
  17 .nil) 5026204627136 5 (.node .nil 5026204627968 17 .nil)) 5026204628480 16 (.node (.node .nil
  5026204680194 5 .nil) 5026204680216 8 (.node .nil 5026204680320 11 .nil)))) 5026204681728 7
  (.node (.node (.node (.node .nil 5026204688384 2 .nil) 5026204712963 4 (.node .nil 5026204712976
  13 .nil)) 5026204713984 8 (.node (.node .nil 5026204725248 2 .nil) 5026326512192 1 (.node .nil
  5026338571338 18 .nil))) 5026338571339 16 (.node (.node (.node .nil 5026338578507 11 .nil)
  5026338579528 17 (.node .nil 5026338582602 10 .nil)) 5026338583624 15 (.node (.node .nil
  5026338636872 0 .nil) 5026338637384 13 (.node .nil 5026338644040 2 .nil)))))) 5026338668619 14
  (.node (.node (.node (.node (.node (.node .nil 5026338670152 1 .nil) 5026338832987 17 (.node
  .nil 5026338833482 15 .nil)) 5026338840651 11 (.node (.node .nil 5026338841155 5 .nil)
  5026338841168 17 (.node .nil 5026338841672 17 .nil))) 5026338844746 10 (.node (.node (.node .nil
  5026338845250 17 .nil) 5026338845768 15 (.node .nil 5026338898498 5 .nil)) 5026338898512 12
  (.node (.node .nil 5026338899016 2 .nil) 5026338899528 13 (.node .nil 5026338906184 2 .nil))))
  5026338906688 2 (.node (.node (.node (.node .nil 5026338931266 18 .nil) 5026338931267 4 (.node
  .nil 5026338932296 1 .nil)) 5026338943552 2 (.node (.node .nil 5026340667984 19 .nil)
  5026340667992 2 (.node .nil 5026341454400 1 .nil))) 5026342765136 1 (.node (.node (.node .nil
  5026343289408 1 .nil) 5026357445184 5 (.node .nil 5026374222400 4 .nil)) 5026473050136 2 (.node
  (.node .nil 5026473051136 19 .nil) 5034928767168 18 (.node .nil 5034928775168 19 .nil)))))
  5036942032896 6 (.node (.node (.node (.node (.node .nil 5044458225664 7 .nil) 8805909803080 18
  (.node .nil 8805910065224 18 .nil)) 8874629279816 18 (.node (.node .nil 8874629541960 18 .nil)
  9424385352256 17 (.node .nil 14372187406408 10 .nil))) 14372187668552 10 (.node (.node (.node
  .nil 14921809264640 13 .nil) 14921943220296 13 (.node .nil 14921943482440 13 .nil))
  40209488024066 5 (.node (.node .nil 40209488810496 2 .nil) 40209490645504 1 (.node .nil
  40209490907648 1 .nil)))) 40209523675648 2 (.node (.node (.node (.node .nil 40210561765890 5
  .nil) 40210562552320 2 (.node .nil 40210563863043 4 .nil)) 40210564387328 1 (.node (.node .nil
  40210564649472 1 .nil) 40210698080835 4 (.node .nil 40210698605120 1 .nil))) 40210710729290 18
  (.node (.node (.node .nil 40210712760856 7 .nil) 40210713547264 2 (.node .nil 40210714857987 16
  .nil)) 40210715382272 1 (.node (.node .nil 40210715644416 1 .nil) 40210729538112 5 .nil))))))
  40210746315328 4 (.node (.node (.node (.node (.node (.node (.node .nil 70447146475520 17 .nil)
  70447280431176 17 (.node .nil 70447280693320 17 .nil)) 70997036245576 17 (.node (.node .nil
  70997036302920 19 .nil) 70997036335688 13 (.node .nil 70997036499523 18 .nil))) 70997036507712
  17 (.node (.node (.node .nil 70997036565056 19 .nil) 75386493087744 11 (.node .nil
  75386493140992 19 .nil)) 75394948804608 18 (.node (.node .nil 75394948857856 19 .nil)
  75395082749512 18 (.node .nil 75395082756168 17 .nil)))) 75395082813512 19 (.node (.node (.node
  (.node .nil 75395083011656 18 .nil) 75395083018312 17 (.node .nil 75395083022912 18 .nil))
  75395083075656 19 (.node (.node .nil 83641286000640 14 .nil) 83641419956296 14 (.node .nil
  83641420218440 14 .nil))) 84191175770696 14 (.node (.node (.node .nil 84191176032832 14 .nil)
  105631652786248 16 (.node .nil 110570865172480 19 .nil)) 110570865229824 1 (.node (.node .nil
  110579320889344 19 .nil) 110579320946688 1 (.node .nil 110579454902344 0 .nil)))))
  110579455098954 16 (.node (.node (.node (.node (.node .nil 110579455099458 16 .nil)
  110579455099459 18 (.node .nil 110579455197256 1 .nil)) 114427611578368 13 (.node (.node .nil
  114427745534024 13 .nil) 114427745796168 13 (.node .nil 114977501348424 13 .nil)))
  114977501610560 13 (.node (.node (.node .nil 119375547859528 16 .nil) 119375548121664 16 (.node
  .nil 321135797600274 8 .nil)) 321135797600282 7 (.node (.node .nil 321135797600283 7 .nil)
  321135797600387 16 (.node .nil 321135797600400 11 .nil)))) 321135797600450 17 (.node (.node
  (.node (.node .nil 321135797600472 10 .nil) 321135797601282 14 (.node .nil 321135797601283 14
  .nil)) 321135797601304 1 (.node (.node .nil 321135797601794 17 .nil) 321135797601795 14 (.node
  .nil 321135934439424 0 .nil))) 321135936274432 1 (.node (.node (.node .nil 321136066035736 18
  .nil) 321136066036736 19 (.node .nil 321290550640640 10 .nil)) 321677097697298 8 (.node (.node
  .nil 321677097697307 7 .nil) 321677097697410 11 .nil))))) 321677097697411 16 (.node (.node
  (.node (.node (.node (.node .nil 321677097697424 2 .nil) 321677097697474 15 (.node .nil
  321677097697488 10 .nil)) 321677097697496 10 (.node (.node .nil 321677097698306 5 .nil)
  321677097698307 14 (.node .nil 321677097698328 1 .nil))) 321677097698432 14 (.node (.node (.node
  .nil 321677097698832 2 .nil) 321677097705488 8 (.node .nil 321677097705496 11 .nil))
  321677097705664 4 (.node (.node .nil 321677097709760 17 .nil) 321677097762944 2 (.node .nil
  321677097763008 14 .nil)))) 321677100318720 0 (.node (.node (.node (.node .nil 321677102153728 1
  .nil) 321679513616384 7 (.node .nil 321684500386304 2 .nil)) 321685675311680 1 (.node (.node
  .nil 321685687632475 17 .nil) 321685687640656 17 (.node .nil 321685687640664 1 .nil)))
  321685687644738 16 (.node (.node (.node .nil 321685687644739 4 .nil) 321685687697986 5 (.node
  .nil 321685687698000 12 .nil)) 321685687706176 2 (.node (.node .nil 321685687730754 18 .nil)
  321685687738944 0 (.node .nil 321685689467472 19 .nil))))) 321685689467480 19 (.node (.node
  (.node (.node (.node .nil 321685689471512 7 .nil) 321685690253888 2 (.node .nil 321685690257920
  2 .nil)) 321685691564611 16 (.node (.node .nil 321685691564624 1 .nil) 321685691568643 16 (.node
  .nil 321685692088896 1 .nil))) 321685692092928 1 (.node (.node (.node .nil 321685706244672 5
  .nil) 321685723021888 4 (.node .nil 321694277566656 18 .nil)) 321694277574656 19 (.node (.node
  .nil 669131361747528 14 .nil) 673529408258120 14 (.node .nil 673529408520264 14 .nil))))
  919820013142592 13 (.node (.node (.node (.node .nil 955004385230920 16 .nil) 955004385231424 16
  (.node .nil 2322796850192969 18 .nil)) 2335990989718089 17 (.node (.node .nil 2357981222281801
  16 .nil) 2357981222285897 16 (.node .nil 2357981222339145 13 .nil))) 2366777315295817 13 (.node
  (.node (.node .nil 2573485503418882 5 .nil) 2573485503418883 17 (.node .nil 2573485503419008 19
  .nil)) 2573485519966784 5 (.node (.node .nil 2573485522063936 0 .nil) 2573485536744000 4
  .nil))))))))

/-! ## A fast copy of the rule on natural numbers, for the finite checks -/

/-- A window: six bounds, on `x`, `y` and `x + y`. -/
structure Win where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  f : ℕ

/-- The node is in the window. -/
def Win.has (w : Win) (x y : ℕ) : Bool :=
  Nat.ble w.a x && (Nat.ble x w.b && (Nat.ble w.c y && (Nat.ble y w.d &&
    (Nat.ble w.e (x + y) && Nat.ble (x + y) w.f))))

/-- A pawn in natural coordinates; the colour is read modulo 2. -/
structure PN where
  x : ℕ
  y : ℕ
  c : ℕ

/-- Same node. -/
def eqP (x y : ℕ) (q : PN) : Bool := Nat.beq x q.x && Nat.beq y q.y

/-- The digit at `(x, y)`. -/
def digF (w : Win) (q r : PN) (x y : ℕ) : ℕ :=
  bif w.has x y then (bif eqP x y q then 2 + q.c % 2 else bif eqP x y r then 2 + r.c % 2 else 0) else 1

/-- The key read from direction 0 on. -/
def codeF (w : Win) (p q r : PN) : ℕ :=
  horn (digF w q r (p.x + 1) p.y) (digF w q r p.x (p.y + 1)) (digF w q r (p.x - 1) (p.y + 1))
    (digF w q r (p.x - 1) p.y) (digF w q r p.x (p.y - 1)) (digF w q r (p.x + 1) (p.y - 1))
    (digF w q r (p.x + 2) p.y) (digF w q r (p.x + 1) (p.y + 1)) (digF w q r p.x (p.y + 2))
    (digF w q r (p.x - 1) (p.y + 2)) (digF w q r (p.x - 2) (p.y + 2)) (digF w q r (p.x - 2) (p.y + 1))
    (digF w q r (p.x - 2) p.y) (digF w q r (p.x - 1) (p.y - 1)) (digF w q r p.x (p.y - 2))
    (digF w q r (p.x + 1) (p.y - 2)) (digF w q r (p.x + 2) (p.y - 2)) (digF w q r (p.x + 2) (p.y - 1))

/-- The key read from direction `k` on. -/
def rotC (v k : ℕ) : ℕ :=
  (v % 262144 / 8 ^ k + v % 262144 % 8 ^ k * 8 ^ (6 - k)) +
    262144 * (v / 262144 / 64 ^ k + v / 262144 % 64 ^ k * 64 ^ (6 - k))

/-- `Tree.find` with Boolean tests. -/
def findF : Tree → ℕ → Option ℕ
  | .nil, _ => none
  | .node l k a r, n => bif Nat.beq n k then some a else bif Nat.ble k n then findF r n else findF l n

/-- The entries found from the six directions. -/
def valsF (T : Tree) (v : ℕ) : List (ℕ × ℕ) :=
  [0, 1, 2, 3, 4, 5].filterMap fun k => (findF T (rotC v k)).map fun a => (k, a)

/-- The neighbour in direction `d`. -/
def movF (p : PN) (c : ℕ) : ℕ → PN
  | 0 => ⟨p.x + 1, p.y, c⟩
  | 1 => ⟨p.x, p.y + 1, c⟩
  | 2 => ⟨p.x - 1, p.y + 1, c⟩
  | 3 => ⟨p.x - 1, p.y, c⟩
  | 4 => ⟨p.x, p.y - 1, c⟩
  | _ => ⟨p.x + 1, p.y - 1, c⟩

/-- `app` in natural coordinates. -/
def appF (p : PN) (ka : ℕ × ℕ) : PN :=
  bif Nat.ble 18 ka.2 then ⟨p.x, p.y, bif Nat.beq ka.2 18 then 0 else 1⟩
  else movF p (bif Nat.beq (ka.2 % 3) 0 then p.c else bif Nat.beq (ka.2 % 3) 1 then 0 else 1)
    ((ka.1 + ka.2 / 3) % 6)

/-- The entry changes nothing for `p`. -/
def nullF (p : PN) (ka : ℕ × ℕ) : Bool :=
  Nat.ble 18 ka.2 && Nat.beq (bif Nat.beq ka.2 18 then 0 else 1) (p.c % 2)

/-- Different nodes at distance at most `n`. -/
def nearF (n : ℕ) (p q : PN) : Bool :=
  !(eqP p.x p.y q) && (Nat.ble p.x (q.x + n) && (Nat.ble q.x (p.x + n) && (Nat.ble p.y (q.y + n) &&
    (Nat.ble q.y (p.y + n) && (Nat.ble (p.x + p.y) (q.x + q.y + n) &&
      Nat.ble (q.x + q.y) (p.x + p.y + n))))))

/-- The node has distance at least 2 from the edge of the box in which the window can be trusted. -/
def innF (B : Win) (p : PN) : Bool :=
  Nat.ble (B.a + 2) p.x && (Nat.ble (p.x + 2) B.b && (Nat.ble (B.c + 2) p.y && (Nat.ble (p.y + 2) B.d &&
    (Nat.ble (B.e + 2) (p.x + p.y) && Nat.ble (p.x + p.y + 2) B.f))))

/-- The new pawns of the mover `p`. -/
def succF (T : Tree) (w : Win) (p q r : PN) : List PN := (valsF T (codeF w p q r)).map (appF p)

/-- `GoodT` in natural coordinates. -/
def goodF (T : Tree) (B w : Win) (p q r : PN) : Bool :=
  (innF B p && (innF B q && innF B r)) && ((nearF 2 p q && (nearF 2 p r && nearF 2 q r)) &&
  ((valsF T (codeF w q p r)).all (nullF q) && ((valsF T (codeF w r p q)).all (nullF r) &&
  (!(succF T w p q r).isEmpty && (succF T w p q r).all fun x =>
    (eqP x.x x.y p && !(Nat.beq (x.c % 2) (p.c % 2))) ||
    (!(eqP x.x x.y p) && (w.has x.x x.y && (nearF 2 x q && (nearF 2 x r &&
      (nearF 1 q x || nearF 1 r x)))))))))

/-- **The walk from `p, q, r`**, whatever the frames, reaches in at most `n` steps configurations that
satisfy `E`; `S` lists the nodes visited so far. -/
def runF (T : Tree) (B w : Win) (E : PN → PN → PN → List PN → Bool) :
    ℕ → PN → PN → PN → List PN → Bool
  | 0, p, q, r, S => E p q r S
  | n + 1, p, q, r, S => E p q r S ||
      (bif goodF T B w p q r then (succF T w p q r).all fun x => runF T B w E n x q r (x :: S)
      else bif goodF T B w q r p then (succF T w q r p).all fun x => runF T B w E n x r p (x :: S)
      else goodF T B w r p q && (succF T w r p q).all fun x => runF T B w E n x p q (x :: S))

/-- `F` holds for some order. -/
def anyF (F : PN → PN → PN → Bool) (p q r : PN) : Bool :=
  F p q r || (F p r q || (F q r p || (F q p r || (F r p q || F r q p))))

/-- `a, t, f` are rear, third and front of the gait in direction `r`; the rear is not at the beginning of
its row, or the next step of the gait would leave the area. -/
def gaitF (B w : Win) (r : ℕ) (a t f : PN) : Bool :=
  (Nat.beq (a.c % 2) (f.c % 2) && !(Nat.beq (a.c % 2) (t.c % 2))) &&
  ((innF B a && (innF B t && innF B f)) &&
  ((eqP f.x f.y (movF a 0 r) && ((eqP t.x t.y (movF a 0 ((r + 1) % 6)) &&
      (w.has (movF a 0 ((r + 3) % 6)).x (movF a 0 ((r + 3) % 6)).y ||
        !(w.has (movF t 0 r).x (movF t 0 r).y))) ||
    (eqP t.x t.y (movF (movF a 0 r) 0 ((r + 1) % 6)) &&
      (w.has (movF a 0 ((r + 3) % 6)).x (movF a 0 ((r + 3) % 6)).y ||
        !(w.has (movF f 0 r).x (movF f 0 r).y))))) ||
   (eqP f.x f.y (movF (movF a 0 r) 0 r) && (eqP t.x t.y (movF (movF a 0 r) 0 ((r + 1) % 6)) &&
      w.has (movF a 0 ((r + 3) % 6)).x (movF a 0 ((r + 3) % 6)).y))))

/-- The node `(x, y)` has been visited, or is to the right of the first row end, or is not in the area. -/
def seenF (B w : Win) (S : List PN) (x y : ℕ) : Bool :=
  Nat.ble 9 x || (innF ⟨B.a - 2, B.b + 2, B.c - 2, B.d + 2, B.e - 2, B.f + 2⟩ ⟨x, y, 0⟩ &&
    (!(w.has x y) || S.any (eqP x y)))

/-- The end of a turn: a gait in direction 3 with main row `Y` and colour `m`; the nodes behind it in
the rows of `C` have been visited, and so has the tip row `Z` (`Z = 0`: none). -/
def turnE (B w : Win) (Y m : ℕ) (C : List ℕ) (Z : ℕ) (p q r : PN) (S : List PN) : Bool :=
  anyF (fun a t f => Nat.beq a.y Y && (Nat.beq (a.c % 2) m && (gaitF B w 3 a t f &&
    (Nat.ble 3 f.x && (Nat.ble 3 t.x &&
    ((!(C.any (Nat.beq Y)) || [0, 1, 2, 3, 4, 5].all fun i => seenF B w S (f.x + i) Y) &&
    ((!(C.any (Nat.beq (Y - 1))) || [0, 1, 2, 3, 4, 5].all fun i => seenF B w S (t.x + i) (Y - 1)) &&
    (Nat.beq Z 0 || S.any fun s => Nat.beq s.y Z)))))))) p q r

/-- The row `y` has at most one node. -/
def tipF (w : Win) (y : ℕ) : Bool := Nat.ble (min w.b (w.f - y)) (max w.a (w.e - y))

/-- The turn at the end `(8, 8)` of the main row, colour `m`, with the end `turnE B w Y m' C Z`. -/
def goF (T : Tree) (B w : Win) (m Y m' : ℕ) (C : List ℕ) (Z : ℕ) : Bool :=
  bif w.has 8 9 then runF T B w (turnE B w Y m' C Z) 10 ⟨7, 8, m⟩ ⟨8, 9, 1 - m⟩ ⟨8, 8, m⟩
    [⟨7, 8, 0⟩, ⟨8, 9, 0⟩, ⟨8, 8, 0⟩]
  else runF T B w (turnE B w Y m' C Z) 10 ⟨7, 8, m⟩ ⟨7, 9, 1 - m⟩ ⟨8, 8, m⟩
    [⟨7, 8, 0⟩, ⟨7, 9, 0⟩, ⟨8, 8, 0⟩]

/-- The turn at the end `(8, 8)` of the main row, colour `m`: the six cases. -/
def turnF (T : Tree) (B w : Win) (m : ℕ) : Bool :=
  bif Nat.beq m 0 then
    (bif Nat.beq w.d 9 then
      (bif tipF w 9 then goF T B w m 8 0 [8] 9 else goF T B w m 9 0 [8, 9] 0)
    else bif Nat.beq w.d 10 && tipF w 10 then goF T B w m 9 0 [8, 9] 10 else goF T B w m 10 1 [9] 0)
  else bif Nat.beq w.c 8 then goF T B w m 9 1 [8, 9] 0 else goF T B w m 8 0 [8] 0

/-- The end of the approach from a start: a gait in some direction. -/
def startE (B w : Win) (p q r : PN) (_ : List PN) : Bool :=
  anyF (fun a t f => [0, 1, 2, 3, 4, 5].any fun d => gaitF B w d a t f) p q r

/-- The start with centre `(8, 8)` and the others in directions 0 and `s`. -/
def startF (T : Tree) (B w : Win) (s : ℕ) : Bool :=
  runF T B w (startE B w) 6 ⟨8, 8, 0⟩ ⟨9, 8, 0⟩ (movF ⟨8, 8, 0⟩ 0 s) []

/-- The pawns of the gait in direction 0 with rear `(8, 8)`: phases 0, 1, 2. -/
def pawnF (m : ℕ) : ℕ → PN × PN × PN
  | 0 => (⟨8, 9, 1 - m⟩, ⟨8, 8, m⟩, ⟨9, 8, m⟩)
  | 1 => (⟨9, 8, m⟩, ⟨8, 8, m⟩, ⟨9, 9, 1 - m⟩)
  | _ => (⟨8, 8, m⟩, ⟨9, 9, 1 - m⟩, ⟨10, 8, m⟩)

/-- One step of the gait; the mover comes first in `pawnF`. -/
def stepF (T : Tree) (B w : Win) (m ph : ℕ) : Bool :=
  let g := pawnF m ph
  goodF T B w g.1 g.2.1 g.2.2 && (succF T w g.1 g.2.1 g.2.2).all fun x =>
    eqP x.x x.y (movF g.1 0 0) && Nat.beq (x.c % 2) (g.1.c % 2)

/-! ### The windows of proper areas -/

/-- A side between the larger of `l1, l2` and the smaller of `h1, h2` does not have length 1 or less than
0, if both ends are exact (`x1 … y2` say which values are exact). -/
def sideF (on : Bool) (l1 : ℕ) (x1 : Bool) (l2 : ℕ) (x2 : Bool) (h1 : ℕ) (y1 : Bool) (h2 : ℕ) (y2 : Bool) :
    Bool :=
  !on || !(((x1 || Nat.blt l1 l2) && (x2 || Nat.blt l2 l1)) && ((y1 || Nat.blt h2 h1) &&
    (y2 || Nat.blt h1 h2))) || (Nat.ble (max l1 l2) (min h1 h2) &&
      !(Nat.beq (min h1 h2) (max l1 l2 + 1)))

/-- A condition that every window of a proper area satisfies; `B` is the box of the clamped bounds. -/
def propF (B w : Win) : Bool :=
  let xa := Nat.blt B.a w.a
  let xb := Nat.blt w.b B.b
  let xc := Nat.blt B.c w.c
  let xd := Nat.blt w.d B.d
  let xe := Nat.blt B.e w.e
  let xf := Nat.blt w.f B.f
  !(xa && (xb && Nat.blt w.b (w.a + 2))) && (!(xc && (xd && Nat.blt w.d (w.c + 2))) &&
  (!(xe && (xf && Nat.blt w.f (w.e + 2))) &&
  (!(xf && (xa && Nat.blt w.f (w.d + w.a))) && (!(xf && (xc && Nat.blt w.f (w.b + w.c))) &&
  (!(xe && (xd && Nat.blt (w.a + w.d) w.e)) && (!(xe && (xb && Nat.blt (w.c + w.b) w.e)) &&
  (!(xa && (xc && Nat.blt w.e (w.a + w.c))) && (!(xb && (xd && Nat.blt (w.b + w.d) w.f)) &&
  (sideF xa w.c xc (w.e - w.a) xe w.d xd (w.f - w.a) xf &&
  (sideF xb w.c xc (w.e - w.b) xe w.d xd (w.f - w.b) xf &&
  (sideF xc w.a xa (w.e - w.c) xe w.b xb (w.f - w.c) xf &&
  (sideF xd w.a xa (w.e - w.d) xe w.b xb (w.f - w.d) xf &&
  (sideF xe w.a xa (w.e - w.d) xd w.b xb (w.e - w.c) xc &&
  sideF xf w.a xa (w.f - w.d) xd w.b xb (w.f - w.c) xc)))))))))))))

/-- `P` holds for all windows around `(8, 8)` in the box that satisfy `propF`. -/
def allW (B : Win) (P : Win → Bool) : Bool :=
  (List.range (9 - B.a)).all fun a => (List.range (B.b - 7)).all fun b =>
  (List.range (9 - B.c)).all fun c => (List.range (B.d - 7)).all fun d =>
  (List.range (17 - B.e)).all fun e => (List.range (B.f - 15)).all fun f =>
    !(propF B ⟨B.a + a, 8 + b, B.c + c, 8 + d, B.e + e, 16 + f⟩) ||
      P ⟨B.a + a, 8 + b, B.c + c, 8 + d, B.e + e, 16 + f⟩

/-- The boxes. -/
def boxL : Win := ⟨2, 12, 3, 12, 12, 19⟩
/-- For a turn to the right. -/
def boxR : Win := ⟨3, 10, 5, 11, 12, 19⟩
/-- For a straight start. -/
def boxS : Win := ⟨4, 12, 4, 12, 12, 20⟩
/-- For a bent start. -/
def boxB : Win := ⟨4, 12, 5, 12, 13, 20⟩
/-- For the gait. -/
def boxG : Win := ⟨6, 12, 6, 11, 14, 20⟩

/-- The main row ends at `(8, 8)` and holds two particles, the next row one. -/
def endF (w : Win) : Bool :=
  (Nat.beq w.b 8 || Nat.beq w.f 16) && (w.has 7 8 && (w.has 8 8 && w.has 7 9 || w.has 8 9))

/-- The gait in phase `ph` with rear `(8, 8)`, its next node and the node behind the rear are in the
window. -/
def fitF (w : Win) (m ph : ℕ) : Bool :=
  (w.has 7 8 && w.has (movF (pawnF m ph).1 0 0).x (movF (pawnF m ph).1 0 0).y) &&
  (w.has (pawnF m ph).1.x (pawnF m ph).1.y && (w.has (pawnF m ph).2.1.x (pawnF m ph).2.1.y &&
    w.has (pawnF m ph).2.2.x (pawnF m ph).2.2.y))

/-! ### The five finite checks -/

theorem turnL_ok : allW boxL (fun w => !(endF w) || turnF fullTable boxL w 0) = true := by
  decide +kernel

theorem turnR_ok : allW boxR (fun w => !(endF w) || turnF fullTable boxR w 1) = true := by
  decide +kernel

theorem startS_ok : allW boxS (fun w => !(w.has 8 8 && (w.has 9 8 && w.has 7 8)) ||
    startF fullTable boxS w 3) = true := by decide +kernel

theorem startB_ok : allW boxB (fun w => !(w.has 8 8 && (w.has 9 8 && w.has 7 9)) ||
    startF fullTable boxB w 2) = true := by decide +kernel

theorem gait_ok : ([0, 1].all fun m => [0, 1, 2].all fun ph => allW boxG fun w =>
    !(fitF w m ph) || stepF fullTable boxG w m ph) = true := by decide +kernel

/-! ## The fast copy is correct -/

/-- The node with the natural coordinates `(x, y)`, when `(8, 8)` is `o`. -/
def dec (o : Node) (x y : ℕ) : Node := (o.1 + (x : ℤ) - 8, o.2 + (y : ℤ) - 8)

/-- The pawn of a `PN`. -/
def decP (o : Node) (p : PN) : Pawn := (dec o p.x p.y, ⟨p.c % 2, Nat.mod_lt _ (by decide)⟩)

/-- Inside the box `B` the window `w` shows `H` around `o`. -/
def Agree (B w : Win) (H : Node → Bool) (o : Node) : Prop :=
  ∀ x y : ℕ, B.a ≤ x → x ≤ B.b → B.c ≤ y → y ≤ B.d → B.e ≤ x + y → x + y ≤ B.f →
    w.has x y = H (dec o x y)

theorem dec_inj {o : Node} {x y x' y' : ℕ} : dec o x y = dec o x' y' ↔ x = x' ∧ y = y' := by
  simp only [dec, Prod.mk.injEq]; omega

theorem eqP_iff {x y : ℕ} {q : PN} : eqP x y q = true ↔ x = q.x ∧ y = q.y := by
  simp [eqP]

theorem innF_iff {B : Win} {p : PN} : innF B p = true ↔ B.a + 2 ≤ p.x ∧ p.x + 2 ≤ B.b ∧
    B.c + 2 ≤ p.y ∧ p.y + 2 ≤ B.d ∧ B.e + 2 ≤ p.x + p.y ∧ p.x + p.y + 2 ≤ B.f := by
  simp [innF]

theorem nearF_iff {n : ℕ} {p q : PN} : nearF n p q = true ↔ ¬ (p.x = q.x ∧ p.y = q.y) ∧
    p.x ≤ q.x + n ∧ q.x ≤ p.x + n ∧ p.y ≤ q.y + n ∧ q.y ≤ p.y + n ∧ p.x + p.y ≤ q.x + q.y + n ∧
    q.x + q.y ≤ p.x + p.y + n := by
  simp only [nearF, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, ← Bool.not_eq_true, eqP_iff]

theorem nearF_two {o : Node} {p q : PN} (h : nearF 2 p q = true) : N2 (decP o p).1 (decP o q).1 := by
  rw [nearF_iff] at h
  obtain ⟨h0, h⟩ := h
  refine ⟨fun h' => h0 ?_, ?_⟩
  · have := dec_inj.1 h'; exact ⟨this.1.symm, this.2.symm⟩
  · simp only [decP, dec]; omega

theorem nearF_one {o : Node} {p q : PN} (h : nearF 1 p q = true) : N1 (decP o p).1 (decP o q).1 := by
  rw [nearF_iff] at h
  obtain ⟨h0, h⟩ := h
  refine ⟨fun h' => h0 ?_, ?_⟩
  · have := dec_inj.1 h'; exact ⟨this.1.symm, this.2.symm⟩
  · simp only [decP, dec]; omega

theorem digF_eq {B w : Win} {H : Node → Bool} {o : Node} (hA : Agree B w H o) (q r : PN) {x y : ℕ}
    (h1 : B.a ≤ x) (h2 : x ≤ B.b) (h3 : B.c ≤ y) (h4 : y ≤ B.d) (h5 : B.e ≤ x + y)
    (h6 : x + y ≤ B.f) : digF w q r x y = dig H (decP o q) (decP o r) (dec o x y) := by
  have e : ∀ q : PN, (dec o x y = (decP o q).1) ↔ eqP x y q = true := fun q => by
    rw [eqP_iff]; exact dec_inj
  unfold digF dig
  rw [hA x y h1 h2 h3 h4 h5 h6]
  simp only [e]
  cases H (dec o x y) <;> cases eqP x y q <;> cases eqP x y r <;> simp [decP]

theorem horn_congr {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 b0 b1 b2 b3 b4 b5
    b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 : ℕ} (h0 : a0 = b0) (h1 : a1 = b1) (h2 : a2 = b2)
    (h3 : a3 = b3) (h4 : a4 = b4) (h5 : a5 = b5) (h6 : a6 = b6) (h7 : a7 = b7) (h8 : a8 = b8)
    (h9 : a9 = b9) (h10 : a10 = b10) (h11 : a11 = b11) (h12 : a12 = b12) (h13 : a13 = b13)
    (h14 : a14 = b14) (h15 : a15 = b15) (h16 : a16 = b16) (h17 : a17 = b17) :
    horn a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 =
      horn b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 := by
  subst h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17; rfl

theorem codeF_eq {B w : Win} {H : Node → Bool} {o : Node} (hA : Agree B w H o) {p : PN} (q r : PN)
    (hp : innF B p = true) : codeF w p q r =
      codeN (fun z => dig H (decP o q) (decP o r) ((decP o p).1 + z)) 0 := by
  rw [innF_iff] at hp
  have k : ∀ (x y : ℕ) (z : Node), (z.1 = (x : ℤ) - p.x ∧ z.2 = (y : ℤ) - p.y) →
      (B.a ≤ x ∧ x ≤ B.b ∧ B.c ≤ y ∧ y ≤ B.d ∧ B.e ≤ x + y ∧ x + y ≤ B.f) →
      digF w q r x y = dig H (decP o q) (decP o r) ((decP o p).1 + z) := by
    rintro x y ⟨z1, z2⟩ ⟨hz, hz'⟩ ⟨h1, h2, h3, h4, h5, h6⟩
    rw [digF_eq hA q r h1 h2 h3 h4 h5 h6]
    congr 1
    dsimp only at hz hz'
    refine Prod.ext ?_ ?_ <;> simp only [decP, dec, Prod.fst_add, Prod.snd_add] <;> omega
  show horn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = horn _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  apply horn_congr <;> refine k _ _ _ ⟨?_, ?_⟩ ?_ <;> (try dsimp only) <;> omega

theorem find_eq (T : Tree) (n : ℕ) : findF T n = T.find n := by
  induction T with
  | nil => rfl
  | node l k a r ihl ihr =>
    unfold findF Tree.find
    by_cases h : n = k
    · simp [h]
    · by_cases h' : n < k
      · have h1 : Nat.beq n k = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h
        have h2 : Nat.ble k n = false := by simpa [← Bool.not_eq_true] using h'
        simp [h, h', ihl, h1, h2]
      · have h1 : Nat.beq n k = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h
        have h2 : Nat.ble k n = true := by simpa using h'
        simp [h, h', ihr, h1, h2]

theorem dig_lt (H : Node → Bool) (a b : Pawn) (x : Node) : dig H a b x < 8 := by
  have := a.2.isLt; have := b.2.isLt
  unfold dig; split_ifs <;> omega

theorem rot_arith (k L M L' M' : ℕ) (hk : k ≤ 6) (hL : L < 8 ^ k) (hM : M < 8 ^ (6 - k))
    (hL' : L' < 64 ^ k) :
    rotC ((L + 8 ^ k * M) + 262144 * (L' + 64 ^ k * M')) k =
      (M + L * 8 ^ (6 - k)) + 262144 * (M' + L' * 64 ^ (6 - k)) := by
  have hlt : L + 8 ^ k * M < 262144 := by
    have e : 8 ^ k * 8 ^ (6 - k) = 262144 := by rw [← pow_add, Nat.add_sub_cancel' hk]; norm_num
    calc L + 8 ^ k * M < 8 ^ k + 8 ^ k * M := by omega
      _ = 8 ^ k * (M + 1) := by ring
      _ ≤ 8 ^ k * 8 ^ (6 - k) := Nat.mul_le_mul_left _ hM
      _ = 262144 := e
  have p1 : 0 < 8 ^ k := by positivity
  have p2 : 0 < 64 ^ k := by positivity
  have e1 : ((L + 8 ^ k * M) + 262144 * (L' + 64 ^ k * M')) % 262144 = L + 8 ^ k * M := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  have e2 : ((L + 8 ^ k * M) + 262144 * (L' + 64 ^ k * M')) / 262144 = L' + 64 ^ k * M' := by
    rw [Nat.add_mul_div_left _ _ (by norm_num), Nat.div_eq_of_lt hlt, Nat.zero_add]
  have e3 : (L + 8 ^ k * M) / 8 ^ k = M := by
    rw [Nat.add_mul_div_left _ _ p1, Nat.div_eq_of_lt hL, Nat.zero_add]
  have e4 : (L + 8 ^ k * M) % 8 ^ k = L := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hL]
  have e5 : (L' + 64 ^ k * M') / 64 ^ k = M' := by
    rw [Nat.add_mul_div_left _ _ p2, Nat.div_eq_of_lt hL', Nat.zero_add]
  have e6 : (L' + 64 ^ k * M') % 64 ^ k = L' := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hL']
  unfold rotC
  rw [e1, e2, e3, e4, e5, e6]

theorem lt8 {a y n : ℕ} (h : a < 8) (hy : y < n) : a + 8 * y < 8 * n := by omega

theorem rot_aux (k v v' L M L' M' : ℕ) (hk : k ≤ 6)
    (hv : v = (L + 8 ^ k * M) + 262144 * (L' + 64 ^ k * M'))
    (hv' : v' = (M + L * 8 ^ (6 - k)) + 262144 * (M' + L' * 64 ^ (6 - k)))
    (hL : L < 8 ^ k) (hM : M < 8 ^ (6 - k)) (hL' : L' < 64 ^ k) : rotC v k = v' := by
  rw [hv, rot_arith k L M L' M' hk hL hM hL', hv']

theorem rot_horn1 {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 : ℕ}
    (h1 : a1 < 8) (h2 : a2 < 8) (h3 : a3 < 8) (h4 : a4 < 8) (h5 : a5 < 8) (h6 : a6 < 8)
    (h7 : a7 < 8) (h8 : a8 < 8) :
    rotC (horn a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18) 1 = horn a2 a3 a4
    a5 a6 a1 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a7 a8 := by
  refine rot_aux 1 _ _ (a1) (a2 + 8 * (a3 + 8 * (a4 + 8 * (a5 + 8 * a6)))) (a7 + 8 * a8) (a9 + 8
  * (a10 + 8 * (a11 + 8 * (a12 + 8 * (a13 + 8 * (a14 + 8 * (a15 + 8 * (a16 + 8 * (a17 + 8 *
  a18))))))))) (by omega) ?_ ?_ ?_ ?_ ?_
  · unfold horn; ring
  · unfold horn; ring
  · exact lt_of_lt_of_eq h1 (by norm_num)
  · exact lt_of_lt_of_eq (lt8 h2 (lt8 h3 (lt8 h4 (lt8 h5 h6)))) (by norm_num)
  · exact lt_of_lt_of_eq (lt8 h7 h8) (by norm_num)

theorem rot_horn2 {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 : ℕ}
    (h1 : a1 < 8) (h2 : a2 < 8) (h3 : a3 < 8) (h4 : a4 < 8) (h5 : a5 < 8) (h6 : a6 < 8)
    (h7 : a7 < 8) (h8 : a8 < 8) (h9 : a9 < 8) (h10 : a10 < 8) :
    rotC (horn a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18) 2 = horn a3 a4 a5
    a6 a1 a2 a11 a12 a13 a14 a15 a16 a17 a18 a7 a8 a9 a10 := by
  refine rot_aux 2 _ _ (a1 + 8 * a2) (a3 + 8 * (a4 + 8 * (a5 + 8 * a6))) (a7 + 8 * (a8 + 8 * (a9
  + 8 * a10))) (a11 + 8 * (a12 + 8 * (a13 + 8 * (a14 + 8 * (a15 + 8 * (a16 + 8 * (a17 + 8 *
  a18))))))) (by omega) ?_ ?_ ?_ ?_ ?_
  · unfold horn; ring
  · unfold horn; ring
  · exact lt_of_lt_of_eq (lt8 h1 h2) (by norm_num)
  · exact lt_of_lt_of_eq (lt8 h3 (lt8 h4 (lt8 h5 h6))) (by norm_num)
  · exact lt_of_lt_of_eq (lt8 h7 (lt8 h8 (lt8 h9 h10))) (by norm_num)

theorem rot_horn3 {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 : ℕ}
    (h1 : a1 < 8) (h2 : a2 < 8) (h3 : a3 < 8) (h4 : a4 < 8) (h5 : a5 < 8) (h6 : a6 < 8)
    (h7 : a7 < 8) (h8 : a8 < 8) (h9 : a9 < 8) (h10 : a10 < 8) (h11 : a11 < 8) (h12 : a12 < 8) :
    rotC (horn a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18) 3 = horn a4 a5 a6
    a1 a2 a3 a13 a14 a15 a16 a17 a18 a7 a8 a9 a10 a11 a12 := by
  refine rot_aux 3 _ _ (a1 + 8 * (a2 + 8 * a3)) (a4 + 8 * (a5 + 8 * a6)) (a7 + 8 * (a8 + 8 * (a9
  + 8 * (a10 + 8 * (a11 + 8 * a12))))) (a13 + 8 * (a14 + 8 * (a15 + 8 * (a16 + 8 * (a17 + 8 *
  a18))))) (by omega) ?_ ?_ ?_ ?_ ?_
  · unfold horn; ring
  · unfold horn; ring
  · exact lt_of_lt_of_eq (lt8 h1 (lt8 h2 h3)) (by norm_num)
  · exact lt_of_lt_of_eq (lt8 h4 (lt8 h5 h6)) (by norm_num)
  · exact lt_of_lt_of_eq (lt8 h7 (lt8 h8 (lt8 h9 (lt8 h10 (lt8 h11 h12))))) (by norm_num)

theorem rot_horn4 {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 : ℕ}
    (h1 : a1 < 8) (h2 : a2 < 8) (h3 : a3 < 8) (h4 : a4 < 8) (h5 : a5 < 8) (h6 : a6 < 8)
    (h7 : a7 < 8) (h8 : a8 < 8) (h9 : a9 < 8) (h10 : a10 < 8) (h11 : a11 < 8) (h12 : a12 < 8)
    (h13 : a13 < 8) (h14 : a14 < 8) :
    rotC (horn a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18) 4 = horn a5 a6 a1
    a2 a3 a4 a15 a16 a17 a18 a7 a8 a9 a10 a11 a12 a13 a14 := by
  refine rot_aux 4 _ _ (a1 + 8 * (a2 + 8 * (a3 + 8 * a4))) (a5 + 8 * a6) (a7 + 8 * (a8 + 8 * (a9
  + 8 * (a10 + 8 * (a11 + 8 * (a12 + 8 * (a13 + 8 * a14))))))) (a15 + 8 * (a16 + 8 * (a17 + 8 *
  a18))) (by omega) ?_ ?_ ?_ ?_ ?_
  · unfold horn; ring
  · unfold horn; ring
  · exact lt_of_lt_of_eq (lt8 h1 (lt8 h2 (lt8 h3 h4))) (by norm_num)
  · exact lt_of_lt_of_eq (lt8 h5 h6) (by norm_num)
  · exact lt_of_lt_of_eq (lt8 h7 (lt8 h8 (lt8 h9 (lt8 h10 (lt8 h11 (lt8 h12 (lt8 h13 h14))))))) (by norm_num)

theorem rot_horn5 {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 : ℕ}
    (h1 : a1 < 8) (h2 : a2 < 8) (h3 : a3 < 8) (h4 : a4 < 8) (h5 : a5 < 8) (h6 : a6 < 8)
    (h7 : a7 < 8) (h8 : a8 < 8) (h9 : a9 < 8) (h10 : a10 < 8) (h11 : a11 < 8) (h12 : a12 < 8)
    (h13 : a13 < 8) (h14 : a14 < 8) (h15 : a15 < 8) (h16 : a16 < 8) :
    rotC (horn a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18) 5 = horn a6 a1 a2
    a3 a4 a5 a17 a18 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 := by
  refine rot_aux 5 _ _ (a1 + 8 * (a2 + 8 * (a3 + 8 * (a4 + 8 * a5)))) (a6) (a7 + 8 * (a8 + 8 *
  (a9 + 8 * (a10 + 8 * (a11 + 8 * (a12 + 8 * (a13 + 8 * (a14 + 8 * (a15 + 8 * a16))))))))) (a17
  + 8 * a18) (by omega) ?_ ?_ ?_ ?_ ?_
  · unfold horn; ring
  · unfold horn; ring
  · exact lt_of_lt_of_eq (lt8 h1 (lt8 h2 (lt8 h3 (lt8 h4 h5)))) (by norm_num)
  · exact lt_of_lt_of_eq h6 (by norm_num)
  · exact lt_of_lt_of_eq (lt8 h7 (lt8 h8 (lt8 h9 (lt8 h10 (lt8 h11 (lt8 h12 (lt8 h13 (lt8 h14 (lt8 h15 h16))))))))) (by norm_num)

theorem rotC_eq {g : Node → ℕ} (hg : ∀ z, g z < 8) :
    ∀ k ∈ [0, 1, 2, 3, 4, 5], rotC (codeN g 0) k = codeN g k := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · generalize codeN g 0 = v
    unfold rotC
    simp only [pow_zero, Nat.div_one, Nat.mod_one, Nat.zero_mul, Nat.add_zero]
    omega
  · exact rot_horn1 (hg _) (hg _) (hg _) (hg _) (hg _) (hg _) (hg _) (hg _)
  · exact rot_horn2 (hg _) (hg _) (hg _) (hg _) (hg _) (hg _) (hg _) (hg _) (hg _) (hg _)
  · exact rot_horn3 (hg _) (hg _) (hg _) (hg _) (hg _) (hg _) (hg _) (hg _) (hg _) (hg _) (hg _)
      (hg _)
  · exact rot_horn4 (hg _) (hg _) (hg _) (hg _) (hg _) (hg _) (hg _) (hg _) (hg _) (hg _) (hg _)
      (hg _) (hg _) (hg _)
  · exact rot_horn5 (hg _) (hg _) (hg _) (hg _) (hg _) (hg _) (hg _) (hg _) (hg _) (hg _) (hg _)
      (hg _) (hg _) (hg _) (hg _) (hg _)

theorem app_eq {o : Node} {p : PN} (h1 : 1 ≤ p.x) (h2 : 1 ≤ p.y) (k a : ℕ) :
    app (decP o p) k a = decP o (appF p (k, a)) := by
  unfold app appF
  by_cases h : 18 ≤ a
  · have hb : Nat.ble 18 a = true := by simpa using h
    rw [ite_eq_left h]
    simp only [hb, Bool.cond_true]
    by_cases h18 : a = 18
    · subst h18; rfl
    · have : Nat.beq a 18 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact h18
      rw [ite_eq_right h18]; simp only [this, Bool.cond_false]; rfl
  · have hb : Nat.ble 18 a = false := by simpa [← Bool.not_eq_true] using h
    rw [ite_eq_right h]
    simp only [hb, Bool.cond_false]
    have hc : (if a % 3 = 0 then (decP o p).2 else if a % 3 = 1 then 0 else 1) =
        (⟨(bif Nat.beq (a % 3) 0 then p.c else bif Nat.beq (a % 3) 1 then 0 else 1) % 2,
          Nat.mod_lt _ (by decide)⟩ : Fin 2) := by
      have : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
      rcases this with h | h | h <;> rw [h] <;> rfl
    rw [hc]
    generalize (bif Nat.beq (a % 3) 0 then p.c else bif Nat.beq (a % 3) 1 then 0 else 1) = c
    have hm : (k + a / 3) % 6 < 6 := Nat.mod_lt _ (by decide)
    generalize (k + a / 3) % 6 = m at hm
    refine Prod.ext ?_ ?_
    · interval_cases m <;> refine Prod.ext ?_ ?_ <;>
        simp only [decP, dec, movF, unit, Prod.fst_add, Prod.snd_add] <;> omega
    · interval_cases m <;> rfl

theorem resT_eq {T : Tree} {B w : Win} {H : Node → Bool} {o : Node} (hA : Agree B w H o) {p : PN}
    (q r : PN) (hp : innF B p = true) :
    resT T H (decP o p) (decP o q) (decP o r) = (succF T w p q r).map (decP o) := by
  have hp' := innF_iff.1 hp
  unfold resT succF valsF
  rw [codeF_eq hA q r hp, List.map_map, List.map_filterMap]
  refine List.filterMap_congr fun k hk => ?_
  rw [rotC_eq (fun z => dig_lt _ _ _ _) k hk, find_eq]
  cases T.find (codeN (fun z => dig H (decP o q) (decP o r) ((decP o p).1 + z)) k) with
  | none => rfl
  | some a => exact congrArg some (app_eq (by omega) (by omega) k a)

theorem idle_of {T : Tree} {B w : Win} {H : Node → Bool} {o : Node} (hA : Agree B w H o) {p : PN}
    {q r : PN} (hp : innF B p = true) (h : (valsF T (codeF w p q r)).all (nullF p) = true) :
    IdleT T H (decP o p) (decP o q) (decP o r) := by
  intro x hx
  rw [resT_eq hA q r hp, List.mem_map] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  obtain ⟨⟨k, a⟩, hka, rfl⟩ := List.mem_map.1 hy
  have := List.all_eq_true.1 h _ hka
  simp only [nullF, Bool.and_eq_true] at this
  unfold appF
  simp only [this.1, Bool.cond_true]
  refine Prod.ext rfl (Fin.ext ?_)
  have h2 := Nat.eq_of_beq_eq_true this.2
  show (bif Nat.beq a 18 then 0 else 1) % 2 = p.c % 2
  rw [← h2]; cases Nat.beq a 18 <;> rfl

theorem goodF_sound {T : Tree} {B w : Win} {H : Node → Bool} {o : Node} (hA : Agree B w H o)
    {p q r : PN} (h : goodF T B w p q r = true) :
    GoodT T H (decP o p) (decP o q) (decP o r) ∧
      resT T H (decP o p) (decP o q) (decP o r) = (succF T w p q r).map (decP o) := by
  simp only [goodF, Bool.and_eq_true] at h
  obtain ⟨⟨ip, iq, ir⟩, ⟨n1, n2, n3⟩, hq, hr, hne, hall⟩ := h
  have hres := resT_eq (T := T) hA q r ip
  refine ⟨⟨⟨nearF_two n1, nearF_two n2, nearF_two n3⟩, idle_of hA iq hq, idle_of hA ir hr, ?_, ?_⟩, hres⟩
  · rw [hres]; intro h0
    rw [List.map_eq_nil_iff] at h0
    rw [h0] at hne; exact nomatch hne
  · rw [hres]; intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have hy' := List.all_eq_true.1 hall y hy
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, eqP_iff] at hy'
    rcases hy' with ⟨⟨e1, e2⟩, hc⟩ | ⟨hs, hw, m1, m2, m3⟩
    · refine ⟨fun h' => ?_, Or.inl (dec_inj.2 ⟨e1, e2⟩)⟩
      have := congrArg (fun p : Pawn => p.2.val) h'
      change y.c % 2 = p.c % 2 at this
      rw [this] at hc
      simp at hc
    · have hbox0 := True.intro
      · have hbox := innF_iff.1 ip
        have hy2 : ∃ k a, y = appF p (k, a) := by
          obtain ⟨⟨k, a⟩, -, rfl⟩ := List.mem_map.1 hy; exact ⟨k, a, rfl⟩
        have near : p.x ≤ y.x + 1 ∧ y.x ≤ p.x + 1 ∧ p.y ≤ y.y + 1 ∧ y.y ≤ p.y + 1 ∧
            p.x + p.y ≤ y.x + y.y + 1 ∧ y.x + y.y ≤ p.x + p.y + 1 := by
          obtain ⟨k, a, rfl⟩ := hy2
          unfold appF
          cases Nat.ble 18 (k, a).2
          · have hm : ((k, a).1 + (k, a).2 / 3) % 6 < 6 := Nat.mod_lt _ (by decide)
            generalize ((k, a).1 + (k, a).2 / 3) % 6 = m at hm
            interval_cases m <;> simp only [Bool.cond_false, movF] <;> omega
          · simp
        refine ⟨fun h' => hs (dec_inj.1 (congrArg Prod.fst h')), Or.inr ⟨?_, nearF_two m1, nearF_two m2,
          m3.imp nearF_one nearF_one⟩⟩
        rw [hA y.x y.y (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] at hw
        exact hw

/-! ## Walks of unordered configurations -/

section Walks

variable {T : Tree} {A : Area} {h : Node}

/-- The walk from the three pawns, in any order, enters `h`. -/
def Walk (T : Tree) (A : Area) (h : Node) (p q r : Pawn) : Prop := ∀ f, Real f p q r → HitsT T A h f

theorem Walk.rot {p q r : Pawn} (hW : Walk T A h q r p) : Walk T A h p q r := fun f hf => hW f hf.rot
theorem Walk.swap {p q r : Pawn} (hW : Walk T A h p r q) : Walk T A h p q r := fun f hf => hW f hf.swap

theorem Walk.step {p q r : Pawn} (hG : GoodT T (hasB A) p q r)
    (next : ∀ x ∈ resT T (hasB A) p q r, x.1 ≠ h → Walk T A h x q r) : Walk T A h p q r := by
  rintro f ⟨m, i, j, h1, h2, h3, rfl, rfl, rfl⟩
  refine .step f m i j h1 h2 h3 hG fun x hx hh => next x hx hh _ ⟨m, i, j, h1, h2, h3, ?_, ?_, ?_⟩
  · exact Function.update_self ..
  · exact Function.update_of_ne h1.symm ..
  · exact Function.update_of_ne h2.symm ..

/-- **The checked walk**: if every configuration in which the checker stops leads into `h`, so does the
first one. -/
theorem runF_sound {B w : Win} {o : Node} (hA : Agree B w (hasB A) o)
    {E : PN → PN → PN → List PN → Bool} (hE : ∀ p q r S, E p q r S = true →
      (∀ s ∈ p :: q :: r :: S, A.Has (dec o s.x s.y) ∧ dec o s.x s.y ≠ h) →
      Walk T A h (decP o p) (decP o q) (decP o r)) :
    ∀ n p q r S, runF T B w E n p q r S = true →
      (∀ s ∈ p :: q :: r :: S, A.Has (dec o s.x s.y) ∧ dec o s.x s.y ≠ h) →
      Walk T A h (decP o p) (decP o q) (decP o r) := by
  intro n
  induction n with
  | zero => exact hE
  | succ n ih =>
    have key : ∀ p q r S, goodF T B w p q r = true →
        ((succF T w p q r).all fun x => runF T B w E n x q r (x :: S)) = true →
        (∀ s ∈ p :: q :: r :: S, A.Has (dec o s.x s.y) ∧ dec o s.x s.y ≠ h) →
        Walk T A h (decP o p) (decP o q) (decP o r) := by
      intro p q r S hg hs hS
      obtain ⟨hG, hres⟩ := goodF_sound hA hg
      refine .step hG fun x hx hh => ?_
      have hx0 := hx
      rw [hres] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have hy1 : A.Has (dec o y.x y.y) := by
        rcases (hG.2.2.2.2 _ hx0).2 with h1 | h1
        · have := (hS p (by simp)).1
          change dec o y.x y.y = dec o p.x p.y at h1
          rwa [h1]
        · exact of_decide_eq_true h1.1
      refine ih y q r (y :: S) (List.all_eq_true.1 hs y hy) ?_
      intro s hs'
      simp only [List.mem_cons] at hs' hS
      rcases hs' with rfl | rfl | rfl | rfl | h'
      · exact ⟨hy1, hh⟩
      · exact hS _ (by simp)
      · exact hS _ (by simp)
      · exact ⟨hy1, hh⟩
      · exact hS _ (by simp [h'])
    intro p q r S hr hS
    simp only [runF, Bool.or_eq_true] at hr
    rcases hr with hr | hr
    · exact hE p q r S hr hS
    · simp only [List.mem_cons] at hS
      cases h1 : goodF T B w p q r with
      | true => rw [h1] at hr; exact key p q r S h1 hr (by simpa only [List.mem_cons] using hS)
      | false =>
        rw [h1] at hr
        cases h2 : goodF T B w q r p with
        | true =>
          rw [h2] at hr
          refine (key q r p S h2 hr fun s hs => hS s ?_).rot
          simp only [List.mem_cons] at hs; tauto
        | false =>
          rw [h2] at hr
          simp only [Bool.cond_false, Bool.and_eq_true] at hr
          refine (key r p q S hr.1 hr.2 fun s hs => hS s ?_).rot.rot
          simp only [List.mem_cons] at hs; tauto

/-! ## Rotation by 60 degrees -/

/-- The rotation. -/
def rho (z : Node) : Node := (-z.2, z.1 + z.2)

/-- The rotated pawn. -/
def rhoP (p : Pawn) : Pawn := (rho p.1, p.2)

/-- The rotated area. -/
def rotA (A : Area) : Area := ⟨-A.y1, -A.y0, A.s0, A.s1, A.x0, A.x1⟩

theorem rho_inj {y z : Node} (h : rho y = rho z) : y = z := by
  simp only [rho, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

theorem rhoP_inj {p q : Pawn} (h : rhoP p = rhoP q) : p = q :=
  have h2 : (rhoP p).2 = (rhoP q).2 := congrArg Prod.snd h
  Prod.ext (rho_inj (congrArg Prod.fst h)) h2

theorem rho_add (y z : Node) : rho (y + z) = rho y + rho z := by
  refine Prod.ext ?_ ?_ <;> simp only [rho, Prod.fst_add, Prod.snd_add] <;> ring

theorem rotA_has {A : Area} {z : Node} : (rotA A).Has (rho z) ↔ A.Has z := by
  simp only [Area.Has, rotA, rho]; omega

theorem rotA_hasB {A : Area} {z : Node} : hasB (rotA A) (rho z) = hasB A z := by
  simp only [hasB, rotA_has]

theorem codeN_rho (g : Node → ℕ) : ∀ k ∈ [0, 1, 2, 3, 4, 5],
    codeN g ((k + 1) % 6) = codeN (fun z => g (rho z)) k := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem unit_rho (n : ℕ) : unit ((n + 1) % 6) = rho (unit (n % 6)) := by
  have h : (n + 1) % 6 = (n % 6 + 1) % 6 := by omega
  rw [h]
  have hm : n % 6 < 6 := Nat.mod_lt _ (by decide)
  generalize n % 6 = m at hm
  interval_cases m <;> rfl

theorem app_rho (u : Pawn) (k a : ℕ) : app (rhoP u) ((k + 1) % 6) a = rhoP (app u k a) := by
  unfold app
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  all_goals
    refine Prod.ext ?_ (by simp [rhoP])
    show rho u.1 + unit (((k + 1) % 6 + a / 3) % 6) = rho (u.1 + unit ((k + a / 3) % 6))
    rw [rho_add, ← unit_rho]
    congr 2; omega

theorem dig_rho {A : Area} (a b u : Pawn) (z : Node) :
    dig (hasB (rotA A)) (rhoP a) (rhoP b) ((rhoP u).1 + rho z) = dig (hasB A) a b (u.1 + z) := by
  have e : (rhoP u).1 + rho z = rho (u.1 + z) := (rho_add _ _).symm
  have i : ∀ y z : Node, rho y = rho z ↔ y = z := fun y z => ⟨rho_inj, congrArg rho⟩
  rw [e]
  unfold dig
  rw [rotA_hasB]
  simp only [rhoP, i]

theorem find_rho {A : Area} (u a b : Pawn) (k : ℕ) (hk : k ∈ [0, 1, 2, 3, 4, 5]) :
    (T.find (codeN (fun z => dig (hasB (rotA A)) (rhoP a) (rhoP b) ((rhoP u).1 + z)) ((k + 1) % 6))).map
      (app (rhoP u) ((k + 1) % 6)) =
    ((T.find (codeN (fun z => dig (hasB A) a b (u.1 + z)) k)).map (app u k)).map rhoP := by
  rw [codeN_rho _ k hk]
  simp only [dig_rho, Option.map_map]
  congr 1
  funext n
  exact app_rho u k n

theorem res_rho {A : Area} {u a b p : Pawn} (hp : p ∈ resT T (hasB A) u a b) :
    rhoP p ∈ resT T (hasB (rotA A)) (rhoP u) (rhoP a) (rhoP b) := by
  unfold resT at hp ⊢
  rw [List.mem_filterMap] at hp ⊢
  obtain ⟨k, hk, h⟩ := hp
  refine ⟨(k + 1) % 6, ?_, by rw [find_rho u a b k hk, h]; rfl⟩
  have : (k + 1) % 6 < 6 := Nat.mod_lt _ (by decide)
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

theorem res_rho' {A : Area} {u a b p : Pawn}
    (hp : p ∈ resT T (hasB (rotA A)) (rhoP u) (rhoP a) (rhoP b)) :
    ∃ x ∈ resT T (hasB A) u a b, p = rhoP x := by
  unfold resT at hp ⊢
  rw [List.mem_filterMap] at hp
  obtain ⟨k, hk, h⟩ := hp
  have hk' : (k + 5) % 6 ∈ [0, 1, 2, 3, 4, 5] := by
    have : (k + 5) % 6 < 6 := Nat.mod_lt _ (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have he : k = ((k + 5) % 6 + 1) % 6 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega
  rw [he, find_rho u a b _ hk', Option.map_eq_some_iff] at h
  obtain ⟨x, hx, rfl⟩ := h
  exact ⟨x, List.mem_filterMap.2 ⟨_, hk', hx⟩, rfl⟩

theorem N2_rho {y z : Node} : N2 (rho y) (rho z) ↔ N2 y z := by
  have i : rho z = rho y ↔ z = y := ⟨rho_inj, congrArg rho⟩
  simp only [N2, ne_eq, i]
  simp only [rho]
  constructor <;> rintro ⟨h0, h⟩ <;> exact ⟨h0, by omega⟩

theorem N1_rho {y z : Node} : N1 (rho y) (rho z) ↔ N1 y z := by
  have i : rho z = rho y ↔ z = y := ⟨rho_inj, congrArg rho⟩
  simp only [N1, ne_eq, i]
  simp only [rho]
  constructor <;> rintro ⟨h0, h⟩ <;> exact ⟨h0, by omega⟩

theorem good_rho {A : Area} {p q r : Pawn}
    (h : GoodT T (hasB (rotA A)) (rhoP p) (rhoP q) (rhoP r)) : GoodT T (hasB A) p q r := by
  obtain ⟨⟨n1, n2, n3⟩, i1, i2, hne, hres⟩ := h
  refine ⟨⟨N2_rho.1 n1, N2_rho.1 n2, N2_rho.1 n3⟩, fun x hx => rhoP_inj (i1 _ (res_rho hx)),
    fun x hx => rhoP_inj (i2 _ (res_rho hx)), ?_, fun x hx => ?_⟩
  · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨y, hy, -⟩ := res_rho' hx
    exact List.ne_nil_of_mem hy
  · obtain ⟨h1, h2⟩ := hres _ (res_rho hx)
    refine ⟨fun h' => h1 (by rw [h']), h2.imp (fun h' => rho_inj h') ?_⟩
    rintro ⟨h3, h4, h5, h6⟩
    exact ⟨by rw [← rotA_hasB]; exact h3, N2_rho.1 h4, N2_rho.1 h5, h6.imp N1_rho.1 N1_rho.1⟩

theorem hits_rho {A : Area} {h : Node} {g : Fin 3 → Pawn} (hg : HitsT T (rotA A) (rho h) g) :
    ∀ f : Fin 3 → Pawn, (g = fun i => rhoP (f i)) → HitsT T A h f := by
  induction hg with
  | step g m i j hmi hmj hij good _ ih =>
    rintro f rfl
    refine .step f m i j hmi hmj hij (good_rho good) fun p hp hh => ?_
    refine ih (rhoP p) (res_rho hp) (fun h' => hh (rho_inj h')) _ ?_
    funext l
    by_cases hl : l = m
    · subst hl; simp
    · simp [Function.update_of_ne hl]

theorem Walk.of_rho {A : Area} {h : Node} {p q r : Pawn}
    (hW : Walk T (rotA A) (rho h) (rhoP p) (rhoP q) (rhoP r)) : Walk T A h p q r := by
  rintro f ⟨m, i, j, h1, h2, h3, rfl, rfl, rfl⟩
  exact hits_rho (hW (fun i => rhoP (f i)) ⟨m, i, j, h1, h2, h3, rfl, rfl, rfl⟩) f rfl

end Walks

/-! ## Proper areas and their windows -/

/-- The two ends of a side: it is not empty and does not have exactly two nodes. -/
def SideLen (lo hi : ℤ) : Prop := lo ≤ hi ∧ hi ≠ lo + 1

/-- What the proof uses of `Area.Proper`: the area is at least 3 rows wide in each direction, and each of
the six bounding lines meets it in one node or in at least three. -/
structure Shape (A : Area) : Prop where
  wx : A.x0 + 2 ≤ A.x1
  wy : A.y0 + 2 ≤ A.y1
  ws : A.s0 + 2 ≤ A.s1
  hx0 : SideLen (max A.y0 (A.s0 - A.x0)) (min A.y1 (A.s1 - A.x0))
  hx1 : SideLen (max A.y0 (A.s0 - A.x1)) (min A.y1 (A.s1 - A.x1))
  hy0 : SideLen (max A.x0 (A.s0 - A.y0)) (min A.x1 (A.s1 - A.y0))
  hy1 : SideLen (max A.x0 (A.s0 - A.y1)) (min A.x1 (A.s1 - A.y1))
  hs0 : SideLen (max A.x0 (A.s0 - A.y1)) (min A.x1 (A.s0 - A.y0))
  hs1 : SideLen (max A.x0 (A.s1 - A.y1)) (min A.x1 (A.s1 - A.y0))

theorem Shape.rot {A : Area} (h : Shape A) : Shape (rotA A) := by
  obtain ⟨a, b, c, ⟨d1, d2⟩, ⟨e1, e2⟩, ⟨f1, f2⟩, ⟨g1, g2⟩, ⟨i1, i2⟩, ⟨j1, j2⟩⟩ := h
  constructor <;> simp only [rotA, SideLen] <;> omega

theorem sideLen_of {S : Finset Node} {lo hi : ℤ} (g : ℤ → Node) (hg : Function.Injective g)
    (hS : S = (Finset.Icc lo hi).image g) (h : SideOK S) : SideLen lo hi := by
  rw [SideOK, hS, Finset.card_image_of_injective _ hg, Int.card_Icc] at h
  unfold SideLen; omega

theorem shape_of_proper {A : Area} (h : A.Proper) : Shape A := by
  obtain ⟨⟨w1, w2, w3⟩, ⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := h
  have inj1 : ∀ x : ℤ, Function.Injective fun y : ℤ => ((x, y) : Node) := fun x y z h =>
    congrArg Prod.snd h
  have inj2 : ∀ y : ℤ, Function.Injective fun x : ℤ => ((x, y) : Node) := fun x y z h =>
    congrArg Prod.fst h
  have inj3 : ∀ s : ℤ, Function.Injective fun x : ℤ => ((x, s - x) : Node) := fun x y z h =>
    congrArg Prod.fst h
  have k1 := sideLen_of (lo := max A.y0 (A.s0 - A.x0)) (hi := min A.y1 (A.s1 - A.x0)) _ (inj1 A.x0)
    (by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Area.mem_nodes, Area.Has, Finset.mem_image, Finset.mem_Icc,
        Prod.mk.injEq]
      constructor
      · rintro ⟨h, rfl⟩; exact ⟨y, by omega, rfl, rfl⟩
      · rintro ⟨z, h, rfl, rfl⟩; exact ⟨by omega, rfl⟩) h1
  have k2 := sideLen_of (lo := max A.y0 (A.s0 - A.x1)) (hi := min A.y1 (A.s1 - A.x1)) _ (inj1 A.x1)
    (by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Area.mem_nodes, Area.Has, Finset.mem_image, Finset.mem_Icc,
        Prod.mk.injEq]
      constructor
      · rintro ⟨h, rfl⟩; exact ⟨y, by omega, rfl, rfl⟩
      · rintro ⟨z, h, rfl, rfl⟩; exact ⟨by omega, rfl⟩) h2
  have k3 := sideLen_of (lo := max A.x0 (A.s0 - A.y0)) (hi := min A.x1 (A.s1 - A.y0)) _ (inj2 A.y0)
    (by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Area.mem_nodes, Area.Has, Finset.mem_image, Finset.mem_Icc,
        Prod.mk.injEq]
      constructor
      · rintro ⟨h, rfl⟩; exact ⟨x, by omega, rfl, rfl⟩
      · rintro ⟨z, h, rfl, rfl⟩; exact ⟨by omega, rfl⟩) h3
  have k4 := sideLen_of (lo := max A.x0 (A.s0 - A.y1)) (hi := min A.x1 (A.s1 - A.y1)) _ (inj2 A.y1)
    (by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Area.mem_nodes, Area.Has, Finset.mem_image, Finset.mem_Icc,
        Prod.mk.injEq]
      constructor
      · rintro ⟨h, rfl⟩; exact ⟨x, by omega, rfl, rfl⟩
      · rintro ⟨z, h, rfl, rfl⟩; exact ⟨by omega, rfl⟩) h4
  have k5 := sideLen_of (lo := max A.x0 (A.s0 - A.y1)) (hi := min A.x1 (A.s0 - A.y0)) _ (inj3 A.s0)
    (by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Area.mem_nodes, Area.Has, Finset.mem_image, Finset.mem_Icc,
        Prod.mk.injEq]
      constructor
      · rintro ⟨h, h'⟩; exact ⟨x, by omega, rfl, by omega⟩
      · rintro ⟨z, h, rfl, rfl⟩; exact ⟨by omega, by omega⟩) h5
  have k6 := sideLen_of (lo := max A.x0 (A.s1 - A.y1)) (hi := min A.x1 (A.s1 - A.y0)) _ (inj3 A.s1)
    (by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Area.mem_nodes, Area.Has, Finset.mem_image, Finset.mem_Icc,
        Prod.mk.injEq]
      constructor
      · rintro ⟨h, h'⟩; exact ⟨x, by omega, rfl, by omega⟩
      · rintro ⟨z, h, rfl, rfl⟩; exact ⟨by omega, by omega⟩) h6
  have k := And.intro k1 (And.intro k2 (And.intro k3 (And.intro k4 (And.intro k5 k6))))
  simp only [SideLen] at k
  exact ⟨by omega, by omega, by omega, k1, k2, k3, k4, k5, k6⟩

/-- The window of `A` around `o`, with the bounds clamped to the box `B`. -/
def clampW (B : Win) (A : Area) (o : Node) : Win :=
  ⟨(max (A.x0 - o.1 + 8) B.a).toNat, (min (A.x1 - o.1 + 8) B.b).toNat,
   (max (A.y0 - o.2 + 8) B.c).toNat, (min (A.y1 - o.2 + 8) B.d).toNat,
   (max (A.s0 - o.1 - o.2 + 16) B.e).toNat, (min (A.s1 - o.1 - o.2 + 16) B.f).toNat⟩

theorem has_iff {w : Win} {x y : ℕ} : w.has x y = true ↔ w.a ≤ x ∧ x ≤ w.b ∧ w.c ≤ y ∧ y ≤ w.d ∧
    w.e ≤ x + y ∧ x + y ≤ w.f := by
  simp [Win.has]

theorem hasB_iff {A : Area} {z : Node} : hasB A z = true ↔ A.Has z := by simp [hasB]

theorem lo_iff {v : ℤ} {K x : ℕ} (h : K ≤ x) : (max v K).toNat ≤ x ↔ v ≤ x := by omega
theorem hi_iff {v : ℤ} {K x : ℕ} (h : x ≤ K) (hv : 0 ≤ v) : x ≤ (min v K).toNat ↔ (x : ℤ) ≤ v := by omega

theorem agree_clamp {B : Win} {A : Area} {o : Node} (ho : A.Has o) : Agree B (clampW B A o) (hasB A) o := by
  intro x y h1 h2 h3 h4 h5 h6
  obtain ⟨⟨o1, o2⟩, ⟨o3, o4⟩, o5, o6⟩ := ho
  rw [Bool.eq_iff_iff, has_iff, hasB_iff]
  simp only [clampW]
  rw [lo_iff h1, hi_iff h2 (by omega), lo_iff h3, hi_iff h4 (by omega), lo_iff h5, hi_iff h6 (by omega)]
  simp only [Area.Has, dec]
  push_cast
  constructor
  · rintro ⟨p1, p2, p3, p4, p5, p6⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨p1, p2⟩, ⟨p3, p4⟩, p5, p6⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem blt_lt {a b : ℕ} (h : Nat.blt a b = true) : a < b := by simpa using h

theorem sideF_ok {on x1 x2 y1 y2 : Bool} {l1 l2 h1 h2 : ℕ}
    (H : on = true → ∃ L1 L2 H1 H2 : ℤ, (L1 ≤ l1 ∧ (x1 = true → L1 = l1)) ∧ (L2 ≤ l2 ∧ (x2 = true → L2 = l2)) ∧
      ((h1 : ℤ) ≤ H1 ∧ (y1 = true → H1 = h1)) ∧ ((h2 : ℤ) ≤ H2 ∧ (y2 = true → H2 = h2)) ∧
      SideLen (max L1 L2) (min H1 H2)) : sideF on l1 x1 l2 x2 h1 y1 h2 y2 = true := by
  cases on with
  | false => rfl
  | true =>
    obtain ⟨L1, L2, H1, H2, ⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, ⟨d1, d2⟩, e1, e2⟩ := H rfl
    unfold sideF
    simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
      Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq]
    by_cases hl : ((x1 = true ∨ l1 < l2) ∧ (x2 = true ∨ l2 < l1)) ∧ (y1 = true ∨ h2 < h1) ∧
        (y2 = true ∨ h1 < h2)
    · right
      obtain ⟨⟨p1, p2⟩, p3, p4⟩ := hl
      have q1 : max L1 L2 = ((max l1 l2 : ℕ) : ℤ) := by
        rcases p1 with p1 | p1 <;> rcases p2 with p2 | p2
        · have := a2 p1; have := b2 p2; omega
        · have := a2 p1; omega
        · have := b2 p2; omega
        · omega
      have q2 : min H1 H2 = ((min h1 h2 : ℕ) : ℤ) := by
        rcases p3 with p1 | p1 <;> rcases p4 with p2 | p2
        · have := c2 p1; have := d2 p2; omega
        · have := c2 p1; omega
        · have := d2 p2; omega
        · omega
      rw [q1, q2] at e1 e2
      exact ⟨by omega, by omega⟩
    · left; exact hl

theorem sideLen_shift {a b c d a' b' c' d' : ℤ} (t : ℤ) (h : SideLen (max a b) (min c d))
    (ha : a' = a + t) (hb : b' = b + t) (hc : c' = c + t) (hd : d' = d + t) :
    SideLen (max a' b') (min c' d') := by
  subst ha hb hc hd
  rw [max_add_add_right, min_add_add_right]
  exact ⟨by have := h.1; omega, by have := h.2; omega⟩

/-- A box in which the coordinate computations make sense. -/
def BoxOK (B : Win) : Prop := B.a ≤ 8 ∧ 8 ≤ B.b ∧ B.c ≤ 8 ∧ 8 ≤ B.d ∧ B.e ≤ 16 ∧ 16 ≤ B.f ∧
  B.b ≤ B.e ∧ B.d ≤ B.e

theorem propF_clamp {B : Win} (hB : BoxOK B) {A : Area} (hS : Shape A) {o : Node} (ho : A.Has o) :
    propF B (clampW B A o) = true := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hB
  obtain ⟨⟨o1, o2⟩, ⟨o3, o4⟩, o5, o6⟩ := ho
  obtain ⟨wx, wy, ws, k1, k2, k3, k4, k5, k6⟩ := hS
  have fa : B.a ≤ (clampW B A o).a ∧ (clampW B A o).a ≤ 8 ∧ A.x0 - o.1 + 8 ≤ (clampW B A o).a ∧
      (B.a < (clampW B A o).a → A.x0 - o.1 + 8 = (clampW B A o).a) := by
    simp only [clampW]; omega
  have fb : (clampW B A o).b ≤ B.b ∧ 8 ≤ (clampW B A o).b ∧ ((clampW B A o).b : ℤ) ≤ A.x1 - o.1 + 8 ∧
      ((clampW B A o).b < B.b → A.x1 - o.1 + 8 = (clampW B A o).b) := by
    simp only [clampW]; omega
  have fc : B.c ≤ (clampW B A o).c ∧ (clampW B A o).c ≤ 8 ∧ A.y0 - o.2 + 8 ≤ (clampW B A o).c ∧
      (B.c < (clampW B A o).c → A.y0 - o.2 + 8 = (clampW B A o).c) := by
    simp only [clampW]; omega
  have fd : (clampW B A o).d ≤ B.d ∧ 8 ≤ (clampW B A o).d ∧ ((clampW B A o).d : ℤ) ≤ A.y1 - o.2 + 8 ∧
      ((clampW B A o).d < B.d → A.y1 - o.2 + 8 = (clampW B A o).d) := by
    simp only [clampW]; omega
  have fe : B.e ≤ (clampW B A o).e ∧ (clampW B A o).e ≤ 16 ∧
      A.s0 - o.1 - o.2 + 16 ≤ (clampW B A o).e ∧
      (B.e < (clampW B A o).e → A.s0 - o.1 - o.2 + 16 = (clampW B A o).e) := by
    simp only [clampW]; omega
  have ff : (clampW B A o).f ≤ B.f ∧ 16 ≤ (clampW B A o).f ∧
      ((clampW B A o).f : ℤ) ≤ A.s1 - o.1 - o.2 + 16 ∧
      ((clampW B A o).f < B.f → A.s1 - o.1 - o.2 + 16 = (clampW B A o).f) := by
    simp only [clampW]; omega
  generalize clampW B A o = w at fa fb fc fd fe ff
  obtain ⟨a1, a2, a3, a4⟩ := fa
  obtain ⟨c1, c2, c3, c4⟩ := fb
  obtain ⟨d1, d2, d3, d4⟩ := fc
  obtain ⟨e1, e2, e3, e4⟩ := fd
  obtain ⟨g1, g2, g3, g4⟩ := fe
  obtain ⟨i1, i2, i3, i4⟩ := ff
  have L1 : A.x0 ≤ A.s1 - A.y1 := (le_max_left _ _).trans (k4.1.trans (min_le_right _ _))
  have L2 : A.y0 ≤ A.s1 - A.x1 := (le_max_left _ _).trans (k2.1.trans (min_le_right _ _))
  have L3 : A.s0 - A.x0 ≤ A.y1 := (le_max_right _ _).trans (k1.1.trans (min_le_left _ _))
  have L4 : A.s0 - A.y0 ≤ A.x1 := (le_max_right _ _).trans (k3.1.trans (min_le_left _ _))
  have L5 : A.x0 ≤ A.s0 - A.y0 := (le_max_left _ _).trans (k5.1.trans (min_le_right _ _))
  have L6 : A.s1 - A.y1 ≤ A.x1 := (le_max_right _ _).trans (k6.1.trans (min_le_left _ _))
  unfold propF
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.blt_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨h1, h2, h3⟩; have := a4 h1; have := c4 h2; omega
  · rintro ⟨h1, h2, h3⟩; have := d4 h1; have := e4 h2; omega
  · rintro ⟨h1, h2, h3⟩; have := g4 h1; have := i4 h2; omega
  · rintro ⟨h1, h2, h3⟩; have := i4 h1; have := a4 h2; omega
  · rintro ⟨h1, h2, h3⟩; have := i4 h1; have := d4 h2; omega
  · rintro ⟨h1, h2, h3⟩; have := g4 h1; have := e4 h2; omega
  · rintro ⟨h1, h2, h3⟩; have := g4 h1; have := c4 h2; omega
  · rintro ⟨h1, h2, h3⟩; have := a4 h1; have := d4 h2; omega
  · rintro ⟨h1, h2, h3⟩; have := c4 h1; have := e4 h2; omega
  · refine sideF_ok fun h => ?_
    have h := a4 (blt_lt h)
    refine ⟨A.y0 - o.2 + 8, A.s0 - A.x0 - o.2 + 8, A.y1 - o.2 + 8, A.s1 - A.x0 - o.2 + 8,
      ⟨by omega, fun h' => d4 (blt_lt h')⟩, ⟨by omega, fun h' => ?_⟩,
      ⟨by omega, fun h' => e4 (blt_lt h')⟩, ⟨by omega, fun h' => ?_⟩, ?_⟩
    · have := g4 (blt_lt h'); omega
    · have := i4 (blt_lt h'); omega
    · exact sideLen_shift (8 - o.2) k1 (by ring) (by ring) (by ring) (by ring)
  · refine sideF_ok fun h => ?_
    have h := c4 (blt_lt h)
    refine ⟨A.y0 - o.2 + 8, A.s0 - A.x1 - o.2 + 8, A.y1 - o.2 + 8, A.s1 - A.x1 - o.2 + 8,
      ⟨by omega, fun h' => d4 (blt_lt h')⟩, ⟨by omega, fun h' => ?_⟩,
      ⟨by omega, fun h' => e4 (blt_lt h')⟩, ⟨by omega, fun h' => ?_⟩, ?_⟩
    · have := g4 (blt_lt h'); omega
    · have := i4 (blt_lt h'); omega
    · exact sideLen_shift (8 - o.2) k2 (by ring) (by ring) (by ring) (by ring)
  · refine sideF_ok fun h => ?_
    have h := d4 (blt_lt h)
    refine ⟨A.x0 - o.1 + 8, A.s0 - A.y0 - o.1 + 8, A.x1 - o.1 + 8, A.s1 - A.y0 - o.1 + 8,
      ⟨by omega, fun h' => a4 (blt_lt h')⟩, ⟨by omega, fun h' => ?_⟩,
      ⟨by omega, fun h' => c4 (blt_lt h')⟩, ⟨by omega, fun h' => ?_⟩, ?_⟩
    · have := g4 (blt_lt h'); omega
    · have := i4 (blt_lt h'); omega
    · exact sideLen_shift (8 - o.1) k3 (by ring) (by ring) (by ring) (by ring)
  · refine sideF_ok fun h => ?_
    have h := e4 (blt_lt h)
    refine ⟨A.x0 - o.1 + 8, A.s0 - A.y1 - o.1 + 8, A.x1 - o.1 + 8, A.s1 - A.y1 - o.1 + 8,
      ⟨by omega, fun h' => a4 (blt_lt h')⟩, ⟨by omega, fun h' => ?_⟩,
      ⟨by omega, fun h' => c4 (blt_lt h')⟩, ⟨by omega, fun h' => ?_⟩, ?_⟩
    · have := g4 (blt_lt h'); omega
    · have := i4 (blt_lt h'); omega
    · exact sideLen_shift (8 - o.1) k4 (by ring) (by ring) (by ring) (by ring)
  · refine sideF_ok fun h => ?_
    have h := g4 (blt_lt h)
    refine ⟨A.x0 - o.1 + 8, A.s0 - A.y1 - o.1 + 8, A.x1 - o.1 + 8, A.s0 - A.y0 - o.1 + 8,
      ⟨by omega, fun h' => a4 (blt_lt h')⟩, ⟨by omega, fun h' => ?_⟩,
      ⟨by omega, fun h' => c4 (blt_lt h')⟩, ⟨by omega, fun h' => ?_⟩, ?_⟩
    · have := e4 (blt_lt h'); omega
    · have := d4 (blt_lt h'); omega
    · exact sideLen_shift (8 - o.1) k5 (by ring) (by ring) (by ring) (by ring)
  · refine sideF_ok fun h => ?_
    have h := i4 (blt_lt h)
    refine ⟨A.x0 - o.1 + 8, A.s1 - A.y1 - o.1 + 8, A.x1 - o.1 + 8, A.s1 - A.y0 - o.1 + 8,
      ⟨by omega, fun h' => a4 (blt_lt h')⟩, ⟨by omega, fun h' => ?_⟩,
      ⟨by omega, fun h' => c4 (blt_lt h')⟩, ⟨by omega, fun h' => ?_⟩, ?_⟩
    · have := e4 (blt_lt h'); omega
    · have := d4 (blt_lt h'); omega
    · exact sideLen_shift (8 - o.1) k6 (by ring) (by ring) (by ring) (by ring)

theorem range_all {n : ℕ} {P : ℕ → Bool} (h : (List.range n).all P = true) {k : ℕ} (hk : k < n) :
    P k = true := List.all_eq_true.1 h k (List.mem_range.2 hk)

/-- **From the finite check to every proper area.** -/
theorem check_at {B : Win} {P : Win → Bool} (h : allW B P = true) (hB : BoxOK B) {A : Area}
    (hS : Shape A) {o : Node} (ho : A.Has o) : P (clampW B A o) = true := by
  have hp := propF_clamp hB hS ho
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hB
  obtain ⟨⟨o1, o2⟩, ⟨o3, o4⟩, o5, o6⟩ := ho
  have fa : B.a ≤ (clampW B A o).a ∧ (clampW B A o).a ≤ 8 := by simp only [clampW]; omega
  have fb : (clampW B A o).b ≤ B.b ∧ 8 ≤ (clampW B A o).b := by simp only [clampW]; omega
  have fc : B.c ≤ (clampW B A o).c ∧ (clampW B A o).c ≤ 8 := by simp only [clampW]; omega
  have fd : (clampW B A o).d ≤ B.d ∧ 8 ≤ (clampW B A o).d := by simp only [clampW]; omega
  have fe : B.e ≤ (clampW B A o).e ∧ (clampW B A o).e ≤ 16 := by simp only [clampW]; omega
  have ff : (clampW B A o).f ≤ B.f ∧ 16 ≤ (clampW B A o).f := by simp only [clampW]; omega
  generalize clampW B A o = w at hp fa fb fc fd fe ff
  obtain ⟨a, b, c, d, e, f⟩ := w
  dsimp only at fa fb fc fd fe ff
  have q := range_all (range_all (range_all (range_all (range_all (range_all h
    (k := a - B.a) (by omega)) (k := b - 8) (by omega)) (k := c - B.c) (by omega))
    (k := d - 8) (by omega)) (k := e - B.e) (by omega)) (k := f - 16) (by omega)
  have ea : B.a + (a - B.a) = a := by omega
  have eb : 8 + (b - 8) = b := by omega
  have ec : B.c + (c - B.c) = c := by omega
  have ed : 8 + (d - 8) = d := by omega
  have ee : B.e + (e - B.e) = e := by omega
  have ef : 16 + (f - 16) = f := by omega
  rw [ea, eb, ec, ed, ee, ef, hp] at q
  simpa using q

/-! ## The gait along a row -/

section Rows

/-- The node of the third particle; `a` is the node of the rear, the gait walks in direction 0. -/
def tpos (ph : ℕ) (a : Node) : Node := (if ph = 0 then a.1 else a.1 + 1, a.2 + 1)
/-- The node of the front. -/
def fpos (ph : ℕ) (a : Node) : Node := (if ph = 2 then a.1 + 2 else a.1 + 1, a.2)
/-- The node that is entered next. -/
def mpos (ph : ℕ) (a : Node) : Node :=
  if ph = 0 then (a.1 + 1, a.2 + 1) else if ph = 1 then (a.1 + 2, a.2) else (a.1 + 1, a.2)

/-- The walk from the gait in phase `ph` with rear `a` and colour `m` enters `h`. -/
def GW (A : Area) (h : Node) (m : Fin 2) (ph : ℕ) (a : Node) : Prop :=
  Walk fullTable A h (a, m) (tpos ph a, 1 - m) (fpos ph a, m)

/-- The gait is in the area. -/
def OnG (A : Area) (ph : ℕ) (a : Node) : Prop := A.Has a ∧ A.Has (tpos ph a) ∧ A.Has (fpos ph a)
/-- No particle of the gait is on `h`. -/
def OffG (h : Node) (ph : ℕ) (a : Node) : Prop := a ≠ h ∧ tpos ph a ≠ h ∧ fpos ph a ≠ h

theorem node_ne {y z : Node} : y ≠ z ↔ y.1 ≠ z.1 ∨ y.2 ≠ z.2 := by
  rw [ne_eq, Prod.ext_iff]; tauto

theorem decP_eq {o z : Node} {x y c : ℕ} {m : Fin 2} (h1 : z.1 = o.1 + x - 8) (h2 : z.2 = o.2 + y - 8)
    (hc : c % 2 = m.val) : decP o ⟨x, y, c⟩ = (z, m) :=
  Prod.ext (Prod.ext h1.symm h2.symm) (Fin.ext hc)

theorem dec_eq {o z : Node} {x y : ℕ} (h1 : z.1 = o.1 + x - 8) (h2 : z.2 = o.2 + y - 8) :
    dec o x y = z := Prod.ext h1.symm h2.symm

theorem flip_val : ∀ m : Fin 2, (1 - m.val) % 2 = (1 - m).val := by decide
theorem self_val : ∀ m : Fin 2, m.val % 2 = m.val := by decide

theorem step_of {T : Tree} {B w : Win} {A : Area} {h o : Node} (hA : Agree B w (hasB A) o) {p q r t : PN}
    (hg : goodF T B w p q r = true)
    (hall : ((succF T w p q r).all fun x => eqP x.x x.y t && Nat.beq (x.c % 2) (p.c % 2)) = true)
    (next : dec o t.x t.y ≠ h → Walk T A h (dec o t.x t.y, (decP o p).2) (decP o q) (decP o r)) :
    Walk T A h (decP o p) (decP o q) (decP o r) := by
  obtain ⟨hG, hres⟩ := goodF_sound hA hg
  refine .step hG fun x hx hh => ?_
  rw [hres] at hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  have := List.all_eq_true.1 hall y hy
  simp only [Bool.and_eq_true, eqP_iff, Nat.beq_eq] at this
  obtain ⟨⟨e1, e2⟩, e3⟩ := this
  have e : decP o y = (dec o t.x t.y, (decP o p).2) := by
    refine Prod.ext ?_ (Fin.ext e3)
    show dec o y.x y.y = _
    rw [e1, e2]
  rw [e] at hh ⊢
  exact next hh

theorem has_of {B w : Win} {A : Area} {o z : Node} (hA : Agree B w (hasB A) o) (hz : A.Has z) {x y : ℕ}
    (h1 : z.1 = o.1 + x - 8) (h2 : z.2 = o.2 + y - 8)
    (hb : B.a ≤ x ∧ x ≤ B.b ∧ B.c ≤ y ∧ y ≤ B.d ∧ B.e ≤ x + y ∧ x + y ≤ B.f) : w.has x y = true := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hb
  rw [hA x y b1 b2 b3 b4 b5 b6, dec_eq h1 h2, hasB_iff]; exact hz

theorem gait_step {A : Area} {h : Node} (hS : Shape A) {m : Fin 2} {ph : ℕ} (hph : ph ≤ 2) {a : Node}
    (hG : OnG A ph a) (hb : A.Has (a.1 - 1, a.2)) (ht : A.Has (mpos ph a))
    (next : mpos ph a ≠ h → GW A h m (if ph = 2 then 0 else ph + 1) (if ph = 2 then (a.1 + 1, a.2) else a)) :
    GW A h m ph a := by
  have hA : Agree boxG (clampW boxG A a) (hasB A) a := agree_clamp hG.1
  have hc := check_at (List.all_eq_true.1 (List.all_eq_true.1 gait_ok m.val
    (by have := m.isLt; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)) ph
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega))
    (by unfold BoxOK boxG; decide) hS hG.1
  generalize clampW boxG A a = w at hA hc
  obtain ⟨g1, g2, g3⟩ := hG
  have h78 : w.has 7 8 = true := has_of hA hb (by push_cast; ring) (by push_cast; ring) (by decide)
  have h88 : w.has 8 8 = true := has_of hA g1 (by push_cast; ring) (by push_cast; ring) (by decide)
  have w1 := flip_val m
  have w2 := self_val m
  have d88 : decP a ⟨8, 8, m.val⟩ = (a, m) := decP_eq (by push_cast; ring) (by push_cast; ring) w2
  have hp : ph = 0 ∨ ph = 1 ∨ ph = 2 := by omega
  rcases hp with rfl | rfl | rfl
  · have q1 : w.has 9 9 = true := has_of hA ht (by simp [mpos]; ring) (by simp [mpos]; ring) (by decide)
    have q2 : w.has 8 9 = true := has_of hA g2 (by simp [tpos]) (by simp [tpos]; ring) (by decide)
    have q3 : w.has 9 8 = true := has_of hA g3 (by simp [fpos]; ring) (by simp [fpos]) (by decide)
    have hf : fitF w m.val 0 = true := by simp only [fitF, pawnF, movF, h78, h88, q1, q2, q3]; rfl
    rw [hf] at hc
    have hc' : stepF fullTable boxG w m.val 0 = true := by simpa using hc
    simp only [stepF, Bool.and_eq_true] at hc'
    have W := step_of (h := h) (t := movF (pawnF m.val 0).1 0 0) hA hc'.1 (by simpa using hc'.2) (by
      intro hne
      have e : dec a (movF (pawnF m.val 0).1 0 0).x (movF (pawnF m.val 0).1 0 0).y = mpos 0 a :=
        dec_eq (by simp [mpos, pawnF, movF]; ring) (by simp [mpos, pawnF, movF]; ring)
      have e1 : (decP a (pawnF m.val 0).1).2 = 1 - m := Fin.ext w1
      have e2 : decP a (pawnF m.val 0).2.1 = (a, m) := d88
      have e3 : decP a (pawnF m.val 0).2.2 = (fpos 1 a, m) :=
        decP_eq (by simp [fpos]; ring) (by simp [fpos]) w2
      rw [e, e1, e2, e3]
      rw [e] at hne
      exact (next hne).rot.rot.swap)
    have e1 : decP a (pawnF m.val 0).1 = (tpos 0 a, 1 - m) :=
      decP_eq (by simp [tpos]) (by simp [tpos]; ring) w1
    have e2 : decP a (pawnF m.val 0).2.1 = (a, m) := d88
    have e3 : decP a (pawnF m.val 0).2.2 = (fpos 0 a, m) :=
      decP_eq (by simp [fpos]; ring) (by simp [fpos]) w2
    rw [e1, e2, e3] at W
    exact W.rot.rot.swap
  · have q1 : w.has 10 8 = true := has_of hA ht (by simp [mpos]; ring) (by simp [mpos]) (by decide)
    have q2 : w.has 9 9 = true := has_of hA g2 (by simp [tpos]; ring) (by simp [tpos]; ring) (by decide)
    have q3 : w.has 9 8 = true := has_of hA g3 (by simp [fpos]; ring) (by simp [fpos]) (by decide)
    have hf : fitF w m.val 1 = true := by simp only [fitF, pawnF, movF, h78, h88, q1, q2, q3]; rfl
    rw [hf] at hc
    have hc' : stepF fullTable boxG w m.val 1 = true := by simpa using hc
    simp only [stepF, Bool.and_eq_true] at hc'
    have W := step_of (h := h) (t := movF (pawnF m.val 1).1 0 0) hA hc'.1 (by simpa using hc'.2) (by
      intro hne
      have e : dec a (movF (pawnF m.val 1).1 0 0).x (movF (pawnF m.val 1).1 0 0).y = mpos 1 a :=
        dec_eq (by simp [mpos, pawnF, movF]; ring) (by simp [mpos, pawnF, movF])
      have e1 : (decP a (pawnF m.val 1).1).2 = m := Fin.ext w2
      have e2 : decP a (pawnF m.val 1).2.1 = (a, m) := d88
      have e3 : decP a (pawnF m.val 1).2.2 = (tpos 2 a, 1 - m) :=
        decP_eq (by simp [tpos]; ring) (by simp [tpos]; ring) w1
      rw [e, e1, e2, e3]
      rw [e] at hne
      exact (next hne).rot)
    have e1 : decP a (pawnF m.val 1).1 = (fpos 1 a, m) :=
      decP_eq (by simp [fpos]; ring) (by simp [fpos]) w2
    have e2 : decP a (pawnF m.val 1).2.1 = (a, m) := d88
    have e3 : decP a (pawnF m.val 1).2.2 = (tpos 1 a, 1 - m) :=
      decP_eq (by simp [tpos]; ring) (by simp [tpos]; ring) w1
    rw [e1, e2, e3] at W
    exact W.rot.rot
  · have q1 : w.has 9 8 = true := has_of hA ht (by simp [mpos]; ring) (by simp [mpos]) (by decide)
    have q2 : w.has 9 9 = true := has_of hA g2 (by simp [tpos]; ring) (by simp [tpos]; ring) (by decide)
    have q3 : w.has 10 8 = true := has_of hA g3 (by simp [fpos]; ring) (by simp [fpos]) (by decide)
    have hf : fitF w m.val 2 = true := by simp only [fitF, pawnF, movF, h78, h88, q1, q2, q3]; rfl
    rw [hf] at hc
    have hc' : stepF fullTable boxG w m.val 2 = true := by simpa using hc
    simp only [stepF, Bool.and_eq_true] at hc'
    have e2 : decP a (pawnF m.val 2).2.1 = (tpos 2 a, 1 - m) :=
      decP_eq (by simp [tpos]; ring) (by simp [tpos]; ring) w1
    have e3 : decP a (pawnF m.val 2).2.2 = (fpos 2 a, m) :=
      decP_eq (by simp [fpos]; ring) (by simp [fpos]) w2
    have W := step_of (h := h) (t := movF (pawnF m.val 2).1 0 0) hA hc'.1 (by simpa using hc'.2) (by
      intro hne
      have e : dec a (movF (pawnF m.val 2).1 0 0).x (movF (pawnF m.val 2).1 0 0).y = mpos 2 a :=
        dec_eq (by simp [mpos, pawnF, movF]; ring) (by simp [mpos, pawnF, movF])
      have e1 : (decP a (pawnF m.val 2).1).2 = m := Fin.ext w2
      rw [e, e1, e2, e3]
      rw [e] at hne
      have t1 : tpos 0 (a.1 + 1, a.2) = tpos 2 a := rfl
      have t2 : fpos 0 (a.1 + 1, a.2) = fpos 2 a := Prod.ext (by simp [fpos]; ring) rfl
      have := next hne
      unfold GW at this
      simp only [↓reduceIte] at this
      rw [t1, t2] at this
      exact this)
    have e1 : decP a (pawnF m.val 2).1 = (a, m) := d88
    rw [e1, e2, e3] at W
    exact W

/-- The right end of row `j`. -/
def rowEnd (A : Area) (j : ℤ) : ℤ := min A.x1 (A.s1 - j)

/-- The phase in which the gait stops at the end of row `j`. -/
def arrPh (A : Area) (j : ℤ) : ℕ := if A.Has (rowEnd A j, j + 1) then 1 else 0

/-- From the end of row `j`, with colour `m`, the walk enters `h`. -/
def ArrW (A : Area) (h : Node) (j : ℤ) (m : Fin 2) : Prop :=
  OffG h (arrPh A j) (rowEnd A j - 1, j) → GW A h m (arrPh A j) (rowEnd A j - 1, j)

/-- The gait is in the area, and its rear is not at the beginning of the row, or the row ends here. -/
def Ready (A : Area) (ph : ℕ) (a : Node) : Prop :=
  ph ≤ 2 ∧ OnG A ph a ∧ (A.Has (a.1 - 1, a.2) ∨ ¬ A.Has (mpos ph a))

/-- `h` is in the rest of the main row or of the row of the third particle. -/
def Ahead (h : Node) (ph : ℕ) (a : Node) : Prop :=
  (h.2 = a.2 ∧ (fpos ph a).1 < h.1) ∨ (h.2 = a.2 + 1 ∧ (tpos ph a).1 < h.1)

/-- **One pass**: the gait walks to the end of its rows, and enters every node before it. -/
theorem pass {A : Area} {h : Node} (hS : Shape A) (hh : A.Has h) {m : Fin 2} : ∀ (n ph : ℕ) (a : Node),
    Ready A ph a → OffG h ph a → (3 * (rowEnd A a.2 - a.1) - ph).toNat ≤ n →
    (Ahead h ph a ∨ ArrW A h a.2 m) → GW A h m ph a := by
  intro n
  induction n with
  | zero =>
    rintro ph a ⟨hph, ⟨g1, g2, g3⟩, -⟩ - hn -
    exfalso
    have hp : ph = 0 ∨ ph = 1 ∨ ph = 2 := by omega
    rcases hp with rfl | rfl | rfl <;> simp [Area.Has, fpos, rowEnd] at g1 g3 hn <;> omega
  | succ n ih =>
    rintro ph a ⟨hph, hG, hb⟩ hO hn hor
    by_cases ht : A.Has (mpos ph a)
    · have hb' := hb.resolve_right (not_not.2 ht)
      refine gait_step hS hph hG hb' ht fun hne => ?_
      obtain ⟨g1, g2, g3⟩ := hG
      obtain ⟨o1, o2, o3⟩ := hO
      have hp : ph = 0 ∨ ph = 1 ∨ ph = 2 := by omega
      rcases hp with rfl | rfl | rfl
      · refine ih 1 a ⟨by omega, ⟨g1, ht, g3⟩, Or.inl hb'⟩ ⟨o1, hne, o3⟩ (by omega) (hor.imp ?_ id)
        rintro (h1 | ⟨h1, h2⟩)
        · exact Or.inl h1
        · right
          simp [node_ne, mpos, tpos] at hne h2 ⊢; omega
      · refine ih 2 a ⟨by omega, ⟨g1, g2, ht⟩, Or.inl hb'⟩ ⟨o1, o2, hne⟩ (by omega) (hor.imp ?_ id)
        rintro (⟨h1, h2⟩ | h1)
        · left
          simp [node_ne, mpos, fpos] at hne h2 ⊢; omega
        · exact Or.inr h1
      · have t2 : fpos 0 (a.1 + 1, a.2) = fpos 2 a := Prod.ext (by simp [fpos]; ring) rfl
        refine ih 0 (a.1 + 1, a.2) ⟨by omega, ⟨ht, g2, by rw [t2]; exact g3⟩, Or.inl ?_⟩
          ⟨hne, o2, by rw [t2]; exact o3⟩ (by simp only; push_cast at hn ⊢; omega) (hor.imp ?_ id)
        · show A.Has (a.1 + 1 - 1, a.2)
          rw [add_sub_cancel_right]; exact g1
        · unfold Ahead
          rw [t2]; exact id
    · obtain ⟨g1, g2, g3⟩ := hG
      have hp : ph = 0 ∨ ph = 1 ∨ ph = 2 := by omega
      have key : (a = (rowEnd A a.2 - 1, a.2) ∧ arrPh A a.2 = ph) ∧ ¬ Ahead h ph a := by
        rcases hp with rfl | rfl | rfl
        · simp [Area.Has, tpos, fpos, mpos] at g1 g2 g3 ht hh
          have hr : rowEnd A a.2 = a.1 + 1 := by unfold rowEnd; omega
          refine ⟨⟨Prod.ext (by simp only; omega) rfl, ?_⟩, ?_⟩
          · unfold arrPh; rw [hr]
            refine ite_eq_right ?_
            simp only [Area.Has]; omega
          · simp [Ahead, fpos, tpos]; constructor <;> intro <;> omega
        · simp [Area.Has, tpos, fpos, mpos] at g1 g2 g3 ht hh
          have hr : rowEnd A a.2 = a.1 + 1 := by unfold rowEnd; omega
          refine ⟨⟨Prod.ext (by simp only; omega) rfl, ?_⟩, ?_⟩
          · unfold arrPh; rw [hr]
            refine ite_eq_left ?_
            simp only [Area.Has]; omega
          · simp [Ahead, fpos, tpos]; constructor <;> intro <;> omega
        · exfalso
          simp [Area.Has, tpos, fpos, mpos] at g1 g2 g3 ht; omega
      obtain ⟨⟨e1, e2⟩, e3⟩ := key
      have hW := hor.resolve_left e3
      unfold ArrW at hW
      rw [e2, ← e1] at hW
      exact hW hO

/-- Row `j` has two nodes at its right end, and the next row has one there. -/
def Fit (A : Area) (j : ℤ) : Prop := A.Has (rowEnd A j - 1, j) ∧ A.Has (rowEnd A j, j) ∧
  (A.Has (rowEnd A j, j + 1) ∨ A.Has (rowEnd A j - 1, j + 1))

theorem Ready.fit {A : Area} {ph : ℕ} {a : Node} (h : Ready A ph a) : Fit A a.2 := by
  obtain ⟨hph, ⟨g1, g2, g3⟩, -⟩ := h
  have hp : ph = 0 ∨ ph = 1 ∨ ph = 2 := by omega
  rcases hp with rfl | rfl | rfl <;> simp [Area.Has, tpos, fpos, Fit, rowEnd] at g1 g2 g3 ⊢ <;> omega

/-! ## Gaits in the other directions -/

theorem iter_has {A : Area} {z : Node} (k : ℕ) : (rotA^[k] A).Has (rho^[k] z) ↔ A.Has z := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', rotA_has, ih]

theorem iter_shape {A : Area} (h : Shape A) (k : ℕ) : Shape (rotA^[k] A) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.rot

theorem iter_ne {y z : Node} (h : y ≠ z) (k : ℕ) : rho^[k] y ≠ rho^[k] z := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact fun h' => ih (rho_inj h')

theorem walk_iter {T : Tree} {A : Area} {h : Node} (k : ℕ) {x y z : Node} {a b c : Fin 2}
    (hW : Walk T (rotA^[k] A) (rho^[k] h) (rho^[k] x, a) (rho^[k] y, b) (rho^[k] z, c)) :
    Walk T A h (x, a) (y, b) (z, c) := by
  induction k with
  | zero => exact hW
  | succ k ih =>
    refine ih ?_
    simp only [Function.iterate_succ_apply'] at hW
    exact Walk.of_rho hW

theorem iter_add (k : ℕ) (y z : Node) : rho^[k] (y + z) = rho^[k] y + rho^[k] z := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply', ih, rho_add]

theorem iter_unit : ∀ r : Fin 6, rho^[(6 - r.val) % 6] (unit r.val) = (1, 0) ∧
    rho^[(6 - r.val) % 6] (unit ((r.val + 1) % 6)) = (0, 1) ∧
    rho^[(6 - r.val) % 6] (unit ((r.val + 3) % 6)) = (-1, 0) := by decide

theorem dec_mov (o : Node) (p : PN) (d : ℕ) (hd : d < 6) (h1 : 1 ≤ p.x) (h2 : 1 ≤ p.y) :
    dec o (movF p 0 d).x (movF p 0 d).y = dec o p.x p.y + unit d := by
  interval_cases d <;> refine Prod.ext ?_ ?_ <;>
    simp only [dec, movF, unit, Prod.fst_add, Prod.snd_add] <;> omega

/-- **A checked gait in direction `r`** is a gait in direction 0 of the area rotated by `(6 - r) % 6`. -/
theorem gait_end {B w : Win} {A : Area} {h o : Node} (hA : Agree B w (hasB A) o) (hB : 2 ≤ B.a ∧ 2 ≤ B.c)
    {r : ℕ} (hr : r < 6) {a t f : PN} (hg : gaitF B w r a t f = true)
    (hin : A.Has (dec o a.x a.y) ∧ A.Has (dec o t.x t.y) ∧ A.Has (dec o f.x f.y))
    (cont : ∀ ph x, x = rho^[(6 - r) % 6] (dec o a.x a.y) → tpos ph x = rho^[(6 - r) % 6] (dec o t.x t.y) →
      fpos ph x = rho^[(6 - r) % 6] (dec o f.x f.y) → Ready (rotA^[(6 - r) % 6] A) ph x →
      GW (rotA^[(6 - r) % 6] A) (rho^[(6 - r) % 6] h) (decP o a).2 ph x) :
    Walk fullTable A h (decP o a) (decP o t) (decP o f) := by
  obtain ⟨hB1, hB2⟩ := hB
  simp only [gaitF, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ← Bool.not_eq_true,
    Nat.beq_eq, innF_iff, eqP_iff] at hg
  obtain ⟨⟨c1, c2⟩, ⟨i1, i2, i3⟩, hcase⟩ := hg
  have cf : (decP o f).2 = (decP o a).2 := Fin.ext c1.symm
  have ct : (decP o t).2 = 1 - (decP o a).2 := by
    have : ∀ x y : Fin 2, x ≠ y → y = 1 - x := by decide
    exact this _ _ fun h' => c2 (congrArg Fin.val h')
  have box : ∀ (p : PN) (d : ℕ), (B.a + 2 ≤ p.x ∧ p.x + 2 ≤ B.b ∧ B.c + 2 ≤ p.y ∧ p.y + 2 ≤ B.d ∧
      B.e + 2 ≤ p.x + p.y ∧ p.x + p.y + 2 ≤ B.f) →
      (w.has (movF p 0 d).x (movF p 0 d).y = true ↔ A.Has (dec o (movF p 0 d).x (movF p 0 d).y)) := by
    intro p d hp
    have : B.a ≤ (movF p 0 d).x ∧ (movF p 0 d).x ≤ B.b ∧ B.c ≤ (movF p 0 d).y ∧ (movF p 0 d).y ≤ B.d ∧
        B.e ≤ (movF p 0 d).x + (movF p 0 d).y ∧ (movF p 0 d).x + (movF p 0 d).y ≤ B.f := by
      unfold movF; split <;> dsimp only <;> omega
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := this
    rw [hA _ _ b1 b2 b3 b4 b5 b6, hasB_iff]
  rw [box a _ i1, box t _ i2, box f _ i3] at hcase
  have fin : ∀ ph, tpos ph (rho^[(6 - r) % 6] (dec o a.x a.y)) = rho^[(6 - r) % 6] (dec o t.x t.y) →
      fpos ph (rho^[(6 - r) % 6] (dec o a.x a.y)) = rho^[(6 - r) % 6] (dec o f.x f.y) →
      Ready (rotA^[(6 - r) % 6] A) ph (rho^[(6 - r) % 6] (dec o a.x a.y)) →
      Walk fullTable A h (decP o a) (decP o t) (decP o f) := by
    intro ph h1 h2 h3
    have := cont ph _ rfl h1 h2 h3
    unfold GW at this
    rw [h1, h2] at this
    have := walk_iter _ this
    have e1 : decP o t = (dec o t.x t.y, 1 - (decP o a).2) := Prod.ext rfl ct
    have e2 : decP o f = (dec o f.x f.y, (decP o a).2) := Prod.ext rfl cf
    rw [e1, e2]; exact this
  obtain ⟨u0, u1, u3⟩ := iter_unit ⟨r, hr⟩
  dsimp only at u0 u1 u3
  have mv0 : ∀ p : PN, 1 ≤ p.x → 1 ≤ p.y → rho^[(6 - r) % 6] (dec o (movF p 0 r).x (movF p 0 r).y) =
      rho^[(6 - r) % 6] (dec o p.x p.y) + (1, 0) := fun p h1 h2 => by
    rw [dec_mov o p r hr h1 h2, iter_add, u0]
  have mv1 : ∀ p : PN, 1 ≤ p.x → 1 ≤ p.y →
      rho^[(6 - r) % 6] (dec o (movF p 0 ((r + 1) % 6)).x (movF p 0 ((r + 1) % 6)).y) =
      rho^[(6 - r) % 6] (dec o p.x p.y) + (0, 1) := fun p h1 h2 => by
    rw [dec_mov o p _ (Nat.mod_lt _ (by decide)) h1 h2, iter_add, u1]
  have mv3 : ∀ p : PN, 1 ≤ p.x → 1 ≤ p.y →
      rho^[(6 - r) % 6] (dec o (movF p 0 ((r + 3) % 6)).x (movF p 0 ((r + 3) % 6)).y) =
      rho^[(6 - r) % 6] (dec o p.x p.y) + (-1, 0) := fun p h1 h2 => by
    rw [dec_mov o p _ (Nat.mod_lt _ (by decide)) h1 h2, iter_add, u3]
  have pos : 1 ≤ (movF a 0 r).x ∧ 1 ≤ (movF a 0 r).y := by
    unfold movF; split <;> dsimp only <;> omega
  rw [← iter_has ((6 - r) % 6), ← iter_has (A := A) (z := dec o (movF t 0 r).x _) ((6 - r) % 6),
    ← iter_has (A := A) (z := dec o (movF f 0 r).x _) ((6 - r) % 6), mv3 a (by omega) (by omega),
    mv0 t (by omega) (by omega), mv0 f (by omega) (by omega)] at hcase
  have n1 := (iter_has ((6 - r) % 6)).2 hin.1
  have n2 := (iter_has ((6 - r) % 6)).2 hin.2.1
  have n3 := (iter_has ((6 - r) % 6)).2 hin.2.2
  have bk : ∀ x : Node, x + (-1, 0) = (x.1 - 1, x.2) := fun x =>
    Prod.ext (by simp only [Prod.fst_add]; ring) (by simp only [Prod.snd_add]; ring)
  rw [bk] at hcase
  rcases hcase with ⟨⟨f1, f2⟩, ⟨⟨t1, t2⟩, hb⟩ | ⟨⟨t1, t2⟩, hb⟩⟩ | ⟨⟨f1, f2⟩, ⟨t1, t2⟩, hb⟩
  · have ht : tpos 0 (rho^[(6 - r) % 6] (dec o a.x a.y)) = rho^[(6 - r) % 6] (dec o t.x t.y) := by
      rw [t1, t2, mv1 a (by omega) (by omega)]
      exact Prod.ext (by simp [tpos]) (by simp [tpos])
    have hf : fpos 0 (rho^[(6 - r) % 6] (dec o a.x a.y)) = rho^[(6 - r) % 6] (dec o f.x f.y) := by
      rw [f1, f2, mv0 a (by omega) (by omega)]
      exact Prod.ext (by simp [fpos]) (by simp [fpos])
    have hm : mpos 0 (rho^[(6 - r) % 6] (dec o a.x a.y)) = rho^[(6 - r) % 6] (dec o t.x t.y) + (1, 0) := by
      rw [← ht]; exact Prod.ext (by simp [tpos, mpos]) (by simp [tpos, mpos])
    exact fin 0 ht hf ⟨by omega, ⟨n1, by rw [ht]; exact n2, by rw [hf]; exact n3⟩, by rw [hm]; exact hb⟩
  · have ht : tpos 1 (rho^[(6 - r) % 6] (dec o a.x a.y)) = rho^[(6 - r) % 6] (dec o t.x t.y) := by
      rw [t1, t2, mv1 _ pos.1 pos.2, mv0 a (by omega) (by omega)]
      exact Prod.ext (by simp [tpos]) (by simp [tpos])
    have hf : fpos 1 (rho^[(6 - r) % 6] (dec o a.x a.y)) = rho^[(6 - r) % 6] (dec o f.x f.y) := by
      rw [f1, f2, mv0 a (by omega) (by omega)]
      exact Prod.ext (by simp [fpos]) (by simp [fpos])
    have hm : mpos 1 (rho^[(6 - r) % 6] (dec o a.x a.y)) = rho^[(6 - r) % 6] (dec o f.x f.y) + (1, 0) := by
      rw [← hf]; exact Prod.ext (by simp [fpos, mpos]; ring) (by simp [fpos, mpos])
    exact fin 1 ht hf ⟨by omega, ⟨n1, by rw [ht]; exact n2, by rw [hf]; exact n3⟩, by rw [hm]; exact hb⟩
  · have ht : tpos 2 (rho^[(6 - r) % 6] (dec o a.x a.y)) = rho^[(6 - r) % 6] (dec o t.x t.y) := by
      rw [t1, t2, mv1 _ pos.1 pos.2, mv0 a (by omega) (by omega)]
      exact Prod.ext (by simp [tpos]) (by simp [tpos])
    have hf : fpos 2 (rho^[(6 - r) % 6] (dec o a.x a.y)) = rho^[(6 - r) % 6] (dec o f.x f.y) := by
      rw [f1, f2, mv0 _ pos.1 pos.2, mv0 a (by omega) (by omega)]
      exact Prod.ext (by simp [fpos]; ring) (by simp [fpos])
    exact fin 2 ht hf ⟨by omega, ⟨n1, by rw [ht]; exact n2, by rw [hf]; exact n3⟩, Or.inl hb⟩

theorem any_of {F : PN → PN → PN → Bool} {p q r : PN} (h : anyF F p q r = true) {T : Tree} {A : Area}
    {g o : Node} (H : ∀ a t f, (∀ s, s = a ∨ s = t ∨ s = f → s = p ∨ s = q ∨ s = r) → F a t f = true →
      Walk T A g (decP o a) (decP o t) (decP o f)) : Walk T A g (decP o p) (decP o q) (decP o r) := by
  simp only [anyF, Bool.or_eq_true] at h
  rcases h with h | h | h | h | h | h
  · exact H p q r (fun s => by tauto) h
  · exact (H p r q (fun s => by tauto) h).swap
  · exact (H q r p (fun s => by tauto) h).rot
  · exact (H q p r (fun s => by tauto) h).rot.rot.swap
  · exact (H r p q (fun s => by tauto) h).rot.rot
  · exact (H r q p (fun s => by tauto) h).rot.swap

/-! ## The turns -/

/-- The area turned by 180 degrees. -/
def neg (A : Area) : Area := rotA^[3] A
/-- The node turned by 180 degrees. -/
def negN (z : Node) : Node := rho^[3] z

theorem negN_eq (z : Node) : negN z = (-z.1, -z.2) := by
  refine Prod.ext ?_ ?_ <;> simp only [negN, Function.iterate_succ, Function.iterate_zero, Function.comp,
    id, rho] <;> ring

theorem neg_eq (A : Area) : neg A = ⟨-A.x1, -A.x0, -A.y1, -A.y0, -A.s1, -A.s0⟩ := rfl

/-- What a turn leads to: the main row `j` with colour `m`, the hole in row `y`; the next main row is `Y`,
with colour `m'`, and the hole is not in the rows which the turn and the next pass have covered. -/
def Nxt (A : Area) (j : ℤ) (m : Fin 2) (y Y : ℤ) (m' : Fin 2) : Prop :=
  (m = 0 ∧ m' = 0 ∧ A.y1 = j + 1 ∧ j ≤ Y ∧ Y ≤ j + 1 ∧ y ≠ j ∧ y ≠ j + 1) ∨
  (m = 0 ∧ m' = 0 ∧ A.y1 = j + 2 ∧ Y = j + 1 ∧ y ≠ j ∧ y ≠ j + 1 ∧ y ≠ j + 2) ∨
  (m = 0 ∧ m' = 1 ∧ j + 2 ≤ A.y1 ∧ Y = j + 2 ∧ y ≠ j + 1) ∨
  (m = 1 ∧ m' = 1 ∧ j = A.y0 ∧ Y = j + 1 ∧ y ≠ j ∧ y ≠ j + 1) ∨
  (m = 1 ∧ m' = 0 ∧ A.y0 < j ∧ Y = j ∧ y ≠ j)

/-- A node in one of the rows of `C` to the right of `x0` has been visited, if the check says so. -/
theorem seen_ne {B w : Win} {A : Area} {h o : Node} (hA : Agree B w (hasB A) o) (hh : A.Has h)
    {S : List PN} (hS : ∀ s ∈ S, dec o s.x s.y ≠ h) {x0 y : ℕ} (h3 : 3 ≤ x0) (hy : h.2 = o.2 + y - 8)
    (hx : o.1 + (x0 : ℤ) - 8 ≤ h.1) (hx' : h.1 ≤ o.1)
    (hc : ([0, 1, 2, 3, 4, 5].all fun i => seenF B w S (x0 + i) y) = true) : False := by
  obtain ⟨i, hi⟩ : ∃ i : ℕ, h.1 = o.1 + ((x0 + i : ℕ) : ℤ) - 8 :=
    ⟨(h.1 - (o.1 + (x0 : ℤ) - 8)).toNat, by push_cast; omega⟩
  have hs := List.all_eq_true.1 hc i (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; push_cast at hi; omega)
  have hd : dec o (x0 + i) y = h := dec_eq hi hy
  simp only [seenF, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, innF_iff, Bool.not_eq_true',
    ← Bool.not_eq_true, List.any_eq_true, eqP_iff] at hs
  rcases hs with hs | ⟨hb, hs | ⟨s, hs, e1, e2⟩⟩
  · push_cast at hi; omega
  · apply hs
    rw [hA _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hd, hasB_iff]
    exact hh
  · apply hS s hs
    rw [← e1, ← e2]; exact hd

/-- **A checked turn**: from a gait at the end of row `j` the walk enters `h`, if the gaits with which the
turn can end do so. -/
theorem turn_run {B w : Win} {A : Area} {h o : Node} (hA : Agree B w (hasB A) o) (hB : 2 ≤ B.a ∧ 2 ≤ B.c)
    (hh : A.Has h) (hr : o.2 ≤ h.2 → h.1 ≤ o.1) {Y : ℕ} {m' : Fin 2} {C : List ℕ} {Z : ℕ}
    (hC : ∀ c ∈ C, 8 ≤ c) {p q r : PN} {S : List PN}
    (hS : ∀ s ∈ p :: q :: r :: S, A.Has (dec o s.x s.y) ∧ dec o s.x s.y ≠ h)
    (run : runF fullTable B w (turnE B w Y m'.val C Z) 10 p q r S = true)
    (cont : ∀ ph x, Ready (neg A) ph x → OffG (negN h) ph x → x.2 = -(o.2 + Y - 8) →
      (∀ y ∈ C, (y = Y ∨ y = Y - 1) → h.2 = o.2 + y - 8 → Ahead (negN h) ph x) →
      (Z ≠ 0 → ∃ s : Node, A.Has s ∧ s ≠ h ∧ s.2 = o.2 + Z - 8) → GW (neg A) (negN h) m' ph x) :
    Walk fullTable A h (decP o p) (decP o q) (decP o r) := by
  refine runF_sound hA (fun p q r S hE hS => ?_) 10 p q r S run hS
  refine any_of hE fun a t f hmem hF => ?_
  simp only [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at hF
  obtain ⟨hY, hm, hg, x1, x2, hc1, hc2, hz⟩ := hF
  rw [Bool.or_eq_true] at hc1 hc2 hz
  have hin : ∀ s, s = a ∨ s = t ∨ s = f → A.Has (dec o s.x s.y) ∧ dec o s.x s.y ≠ h := fun s hs =>
    hS s (by simp only [List.mem_cons]; have := hmem s hs; tauto)
  have ia := hin a (Or.inl rfl)
  have it := hin t (Or.inr (Or.inl rfl))
  have iF := hin f (Or.inr (Or.inr rfl))
  have hS' : ∀ s ∈ S, A.Has (dec o s.x s.y) ∧ dec o s.x s.y ≠ h := fun s hs =>
    hS s (by simp only [List.mem_cons]; tauto)
  refine gait_end hA hB (by norm_num) hg ⟨ia.1, it.1, iF.1⟩ fun ph x e1 e2 e3 hR => ?_
  have hcol : (decP o a).2 = m' := Fin.ext hm
  rw [hcol]
  change x = negN _ at e1
  change tpos ph x = negN _ at e2
  change fpos ph x = negN _ at e3
  have off : OffG (negN h) ph x :=
    ⟨by rw [e1]; exact iter_ne ia.2 3, by rw [e2]; exact iter_ne it.2 3, by rw [e3]; exact iter_ne iF.2 3⟩
  have xy : x.2 = -(o.2 + Y - 8) := by rw [e1, negN_eq, ← hY]; rfl
  have fy : (f.y : ℤ) = Y := by
    have h1 : (fpos ph x).2 = x.2 := rfl
    rw [e3, negN_eq, xy] at h1
    simp only [dec] at h1; omega
  have ty : (t.y : ℤ) + 1 = Y := by
    have h1 : (tpos ph x).2 = x.2 + 1 := rfl
    rw [e2, negN_eq, xy] at h1
    simp only [dec] at h1; omega
  refine cont ph x hR off xy (fun y hy hyY hhy => ?_) fun hZ => ?_
  · have h8 := hC y hy
    have hx := hr (by omega)
    unfold Ahead
    rw [e3, e2, negN_eq, negN_eq, negN_eq]
    simp only [dec]
    rcases hyY with rfl | rfl
    · left
      refine ⟨by rw [xy, hhy], ?_⟩
      by_contra hcon
      refine seen_ne hA hh (fun s hs => (hS' s hs).2) x1 hhy (by omega) hx (hc1.resolve_left ?_)
      intro h'
      have : C.any (Nat.beq y) = true := List.any_eq_true.2 ⟨y, hy, by simp⟩
      rw [this] at h'; exact nomatch h'
    · right
      refine ⟨by rw [xy, hhy]; omega, ?_⟩
      by_contra hcon
      refine seen_ne hA hh (fun s hs => (hS' s hs).2) x2 hhy (by omega) hx (hc2.resolve_left ?_)
      intro h'
      have : C.any (Nat.beq (Y - 1)) = true := List.any_eq_true.2 ⟨_, hy, by simp⟩
      rw [this] at h'; exact nomatch h'
  · rcases hz with hz | hz
    · exact absurd (Nat.eq_of_beq_eq_true hz) hZ
    · obtain ⟨s, hs, hsz⟩ := List.any_eq_true.1 hz
      have hsz := Nat.eq_of_beq_eq_true hsz
      exact ⟨_, (hS' s hs).1, (hS' s hs).2, by simp only [dec]; rw [hsz]⟩

/-- The two cases of the start of a turn. -/
theorem turn_go {B w : Win} {A : Area} {h : Node} {j : ℤ} {m : Fin 2} (hfit : Fit A j)
    (hoff : OffG h (arrPh A j) (rowEnd A j - 1, j)) (hA : Agree B w (hasB A) (rowEnd A j, j))
    (hB : 2 ≤ B.a ∧ 2 ≤ B.c) (hB' : 8 ≤ B.b ∧ B.a ≤ 8 ∧ B.c ≤ 9 ∧ 9 ≤ B.d ∧ B.e ≤ 17 ∧ 17 ≤ B.f)
    (hh : A.Has h) {Y : ℕ} {m' : Fin 2} {C : List ℕ} {Z : ℕ} (hC : ∀ c ∈ C, 8 ≤ c)
    {n n' : ℕ} (hn : m.val = n) (hn' : m'.val = n') (run : goF fullTable B w n Y n' C Z = true)
    (cont : ∀ ph x, Ready (neg A) ph x → OffG (negN h) ph x → x.2 = -(j + Y - 8) →
      (∀ y ∈ C, (y = Y ∨ y = Y - 1) → h.2 = j + y - 8 → Ahead (negN h) ph x) →
      (Z ≠ 0 → ∃ s : Node, A.Has s ∧ s ≠ h ∧ s.2 = j + Z - 8) → GW (neg A) (negN h) m' ph x) :
    GW A h m (arrPh A j) (rowEnd A j - 1, j) := by
  subst hn hn'
  unfold goF at run
  obtain ⟨f1, f2, f3⟩ := hfit
  have hr : ((rowEnd A j, j) : Node).2 ≤ h.2 → h.1 ≤ ((rowEnd A j, j) : Node).1 := by
    intro h'
    simp only [Area.Has, rowEnd] at hh h' ⊢; omega
  have w1 := flip_val m
  have w2 := self_val m
  have h89 : w.has 8 9 = hasB A (rowEnd A j, j + 1) := by
    rw [hA 8 9 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    congr 1
    exact dec_eq (by push_cast; ring) (by push_cast; ring)
  have d1 : ∀ c, dec (rowEnd A j, j) (PN.mk 7 8 c).x (PN.mk 7 8 c).y = (rowEnd A j - 1, j) := fun c =>
    dec_eq (by push_cast; ring) (by push_cast; ring)
  have d2 : ∀ c, dec (rowEnd A j, j) (PN.mk 8 8 c).x (PN.mk 8 8 c).y = (rowEnd A j, j) := fun c =>
    dec_eq (by push_cast; ring) (by push_cast; ring)
  have d3 : ∀ c, dec (rowEnd A j, j) (PN.mk 8 9 c).x (PN.mk 8 9 c).y = (rowEnd A j, j + 1) := fun c =>
    dec_eq (by push_cast; ring) (by push_cast; ring)
  have d4 : ∀ c, dec (rowEnd A j, j) (PN.mk 7 9 c).x (PN.mk 7 9 c).y = (rowEnd A j - 1, j + 1) := fun c =>
    dec_eq (by push_cast; ring) (by push_cast; ring)
  obtain ⟨o1, o2, o3⟩ := hoff
  by_cases hq : A.Has (rowEnd A j, j + 1)
  · have ha : arrPh A j = 1 := ite_eq_left hq
    rw [ha] at o2 o3 ⊢
    have t1 : tpos 1 (rowEnd A j - 1, j) = (rowEnd A j, j + 1) := Prod.ext (by simp [tpos]) rfl
    have t2 : fpos 1 (rowEnd A j - 1, j) = (rowEnd A j, j) := Prod.ext (by simp [fpos]) rfl
    rw [t1] at o2; rw [t2] at o3
    rw [h89, hasB_iff.2 hq, Bool.cond_true] at run
    have := turn_run hA hB hh hr hC (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [d1]; exact ⟨f1, o1⟩
      · rw [d3]; exact ⟨hq, o2⟩
      · rw [d2]; exact ⟨f2, o3⟩
      · rw [d1]; exact ⟨f1, o1⟩
      · rw [d3]; exact ⟨hq, o2⟩
      · rw [d2]; exact ⟨f2, o3⟩) run cont
    unfold GW
    rw [t1, t2]
    rw [show decP (rowEnd A j, j) ⟨7, 8, m.val⟩ = ((rowEnd A j - 1, j), m) from Prod.ext (d1 _) (Fin.ext w2),
      show decP (rowEnd A j, j) ⟨8, 9, 1 - m.val⟩ = ((rowEnd A j, j + 1), 1 - m) from
        Prod.ext (d3 _) (Fin.ext w1),
      show decP (rowEnd A j, j) ⟨8, 8, m.val⟩ = ((rowEnd A j, j), m) from Prod.ext (d2 _) (Fin.ext w2)] at this
    exact this
  · have ha : arrPh A j = 0 := ite_eq_right hq
    have f3 := f3.resolve_left hq
    rw [ha] at o2 o3 ⊢
    have t1 : tpos 0 (rowEnd A j - 1, j) = (rowEnd A j - 1, j + 1) := rfl
    have t2 : fpos 0 (rowEnd A j - 1, j) = (rowEnd A j, j) := Prod.ext (by simp [fpos]) rfl
    rw [t1] at o2; rw [t2] at o3
    have hq' : hasB A (rowEnd A j, j + 1) = false := by
      rw [← Bool.not_eq_true, hasB_iff]; exact hq
    rw [h89, hq', Bool.cond_false] at run
    have := turn_run hA hB hh hr hC (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [d1]; exact ⟨f1, o1⟩
      · rw [d4]; exact ⟨f3, o2⟩
      · rw [d2]; exact ⟨f2, o3⟩
      · rw [d1]; exact ⟨f1, o1⟩
      · rw [d4]; exact ⟨f3, o2⟩
      · rw [d2]; exact ⟨f2, o3⟩) run cont
    unfold GW
    rw [t1, t2]
    rw [show decP (rowEnd A j, j) ⟨7, 8, m.val⟩ = ((rowEnd A j - 1, j), m) from Prod.ext (d1 _) (Fin.ext w2),
      show decP (rowEnd A j, j) ⟨7, 9, 1 - m.val⟩ = ((rowEnd A j - 1, j + 1), 1 - m) from
        Prod.ext (d4 _) (Fin.ext w1),
      show decP (rowEnd A j, j) ⟨8, 8, m.val⟩ = ((rowEnd A j, j), m) from Prod.ext (d2 _) (Fin.ext w2)] at this
    exact this

theorem endF_of {A : Area} {j : ℤ} (hfit : Fit A j) {B : Win} (hA : Agree B (clampW B A (rowEnd A j, j)) (hasB A) (rowEnd A j, j))
    (hB : BoxOK B) (hB' : 9 ≤ B.b ∧ B.a ≤ 7 ∧ 9 ≤ B.d ∧ B.e ≤ 15 ∧ 17 ≤ B.f) :
    endF (clampW B A (rowEnd A j, j)) = true := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := hB
  obtain ⟨f1, f2, f3⟩ := hfit
  have g1 : (clampW B A (rowEnd A j, j)).has 7 8 = true :=
    has_of hA f1 (by push_cast; ring) (by push_cast; ring) (by omega)
  have g2 : (clampW B A (rowEnd A j, j)).has 8 8 = true :=
    has_of hA f2 (by push_cast; ring) (by push_cast; ring) (by omega)
  have g3 : (clampW B A (rowEnd A j, j)).has 7 9 = true ∨ (clampW B A (rowEnd A j, j)).has 8 9 = true := by
    rcases f3 with h | h
    · exact Or.inr (has_of hA h (by push_cast; ring) (by push_cast; ring) (by omega))
    · exact Or.inl (has_of hA h (by push_cast; ring) (by push_cast; ring) (by omega))
  have g4 : (clampW B A (rowEnd A j, j)).b = 8 ∨ (clampW B A (rowEnd A j, j)).f = 16 := by
    simp only [clampW, rowEnd]; omega
  unfold endF
  rw [g1, g2]
  rcases g3 with h | h <;> rcases g4 with h' | h' <;> rw [h, h'] <;> simp

/-- If the window says that the row `j + i` has one node, it has one node. -/
theorem tip_one {A : Area} {j : ℤ} {i : ℕ} (hi : i = 1 ∨ i = 2) {a b e f : ℕ} (hx : A.Has (rowEnd A j - 1, j))
    (hb : b = (min (A.x1 - rowEnd A j + 8) 12).toNat) (ha : a = (max (A.x0 - rowEnd A j + 8) 2).toNat)
    (he : e = (max (A.s0 - rowEnd A j - j + 16) 12).toNat)
    (hf : f = (min (A.s1 - rowEnd A j - j + 16) 19).toNat)
    (q : min b (f - (8 + i)) ≤ max a (e - (8 + i))) {s h : Node} (hs : A.Has s) (hh : A.Has h)
    (sy : s.2 = j + i) (hy : h.2 = j + i) (ht : A.x0 ≤ A.s1 - A.y1 ∧ A.s0 - A.y1 ≤ A.x1 ∧ A.y1 = j + i) :
    s.1 = h.1 := by
  have r1 : rowEnd A j ≤ A.x1 := min_le_left _ _
  have r2 : rowEnd A j ≤ A.s1 - j := min_le_right _ _
  have r3 : rowEnd A j = A.x1 ∨ rowEnd A j = A.s1 - j := min_choice _ _
  generalize rowEnd A j = r at *
  obtain ⟨⟨p1, p2⟩, -, p3, p4⟩ := hs
  obtain ⟨⟨u1, u2⟩, -, u3, u4⟩ := hh
  obtain ⟨⟨v1, v2⟩, -, v3, v4⟩ := hx
  dsimp only at v1 v2 v3 v4
  rcases hi with rfl | rfl <;> push_cast at * <;> omega

/-- The cases of a left turn. For an arbitrary table, so that the kernel never evaluates the walk here. -/
theorem turnF_left (T : Tree) (B w : Win) : turnF T B w 0 =
    bif Nat.beq w.d 9 then
      (bif tipF w 9 then goF T B w 0 8 0 [8] 9 else goF T B w 0 9 0 [8, 9] 0)
    else bif Nat.beq w.d 10 && tipF w 10 then goF T B w 0 9 0 [8, 9] 10
      else goF T B w 0 10 1 [9] 0 := by
  unfold turnF
  exact Bool.cond_true

/-- The cases of a right turn. -/
theorem turnF_right (T : Tree) (B w : Win) : turnF T B w 1 =
    bif Nat.beq w.c 8 then goF T B w 1 9 1 [8, 9] 0 else goF T B w 1 8 0 [8] 0 := by
  unfold turnF
  exact Bool.cond_false

theorem turn {A : Area} {h : Node} (hS : Shape A) (hh : A.Has h) {j : ℤ} {m : Fin 2} (hfit : Fit A j)
    (next : ∀ Y m', Nxt A j m h.2 Y m' → Fit (neg A) (-Y) → ArrW (neg A) (negN h) (-Y) m') :
    ArrW A h j m := by
  intro hoff
  have hS' : Shape (neg A) := iter_shape hS 3
  have hh' : (neg A).Has (negN h) := (iter_has 3).2 hh
  have h2 : (negN h).2 = -h.2 := by rw [negN_eq]
  -- the pass after the turn
  have go : ∀ (Y : ℕ) (m' : Fin 2) (ph : ℕ) (x : Node), Ready (neg A) ph x → OffG (negN h) ph x →
      x.2 = -(j + Y - 8) → (Ahead (negN h) ph x ∨ Nxt A j m h.2 (j + Y - 8) m') →
      GW (neg A) (negN h) m' ph x := by
    intro Y m' ph x hR hO hx hor
    refine pass hS' hh' _ ph x hR hO le_rfl (hor.imp id fun hN => ?_)
    have hF := hR.fit
    rw [hx] at hF ⊢
    exact next _ _ hN hF
  have hm : m = 0 ∨ m = 1 := (by decide : ∀ m : Fin 2, m = 0 ∨ m = 1) m
  have hf2 := hfit.2.1
  have hy : A.y0 ≤ h.2 ∧ h.2 ≤ A.y1 := hh.2.1
  rcases hm with rfl | rfl
  · have hA : Agree boxL (clampW boxL A (rowEnd A j, j)) (hasB A) (rowEnd A j, j) := agree_clamp hf2
    have hc := check_at turnL_ok (by unfold BoxOK boxL; decide) hS hf2
    have hd : (clampW boxL A (rowEnd A j, j)).d = (min (A.y1 - j + 8) 12).toNat := rfl
    have hbd : (clampW boxL A (rowEnd A j, j)).b = (min (A.x1 - rowEnd A j + 8) 12).toNat ∧
        (clampW boxL A (rowEnd A j, j)).a = (max (A.x0 - rowEnd A j + 8) 2).toNat ∧
        (clampW boxL A (rowEnd A j, j)).e = (max (A.s0 - rowEnd A j - j + 16) 12).toNat ∧
        (clampW boxL A (rowEnd A j, j)).f = (min (A.s1 - rowEnd A j - j + 16) 19).toNat := ⟨rfl, rfl, rfl, rfl⟩
    rw [endF_of hfit hA (by unfold BoxOK boxL; decide) (by unfold boxL; decide)] at hc
    generalize clampW boxL A (rowEnd A j, j) = w at hA hc hd hbd
    obtain ⟨hb, ha, he, hf⟩ := hbd
    rw [Bool.not_true, Bool.false_or, turnF_left] at hc
    have hy1 : j + 1 ≤ A.y1 := by rcases hfit.2.2 with h | h <;> exact h.2.1.2
    have fx := hfit.1
    have tl : A.x0 ≤ A.s1 - A.y1 := (le_max_left _ _).trans (hS.hy1.1.trans (min_le_right _ _))
    have tr : A.s0 - A.y1 ≤ A.x1 := (le_max_right _ _).trans (hS.hy1.1.trans (min_le_left _ _))
    cases q1 : Nat.beq w.d 9 with
    | true =>
      have q1' := Nat.eq_of_beq_eq_true q1
      have ey : A.y1 = j + 1 := by omega
      rw [q1, Bool.cond_true] at hc
      cases q2 : tipF w 9 with
      | true =>
        rw [q2, Bool.cond_true] at hc
        refine turn_go (m := 0) (m' := 0) (n := 0) (n' := 0) hfit hoff hA (by unfold boxL; decide) (by unfold boxL; decide) hh
          (by decide) rfl rfl hc fun ph x hR hO hx hahead htip => go 8 0 ph x hR hO hx ?_
        by_cases c1 : h.2 = j
        · exact Or.inl (hahead 8 (by simp) (Or.inl rfl) (by push_cast; omega))
        · right; left
          refine ⟨rfl, rfl, ey, by push_cast; omega, by push_cast; omega, c1, fun c2 => ?_⟩
          obtain ⟨s, s1, s2, s3⟩ := htip (by decide)
          simp only [tipF, Nat.ble_eq] at q2
          have sy : s.2 = j + 1 := by push_cast at s3; omega
          exact s2 (Prod.ext (tip_one (i := 1) (Or.inl rfl) fx hb ha he hf q2 s1 hh sy c2 ⟨tl, tr, ey⟩)
            (sy.trans c2.symm))
      | false =>
        rw [q2, Bool.cond_false] at hc
        refine turn_go (m := 0) (m' := 0) (n := 0) (n' := 0) hfit hoff hA (by unfold boxL; decide) (by unfold boxL; decide) hh
          (by decide) rfl rfl hc fun ph x hR hO hx hahead _ => go 9 0 ph x hR hO hx ?_
        by_cases c1 : h.2 = j
        · exact Or.inl (hahead 8 (by simp) (Or.inr rfl) (by push_cast; omega))
        · by_cases c2 : h.2 = j + 1
          · exact Or.inl (hahead 9 (by simp) (Or.inl rfl) (by push_cast; omega))
          · right; left
            exact ⟨rfl, rfl, ey, by push_cast; omega, by push_cast; omega, c1, c2⟩
    | false =>
      have q1' : w.d ≠ 9 := fun h' => by rw [h'] at q1; exact nomatch q1
      have ey : j + 2 ≤ A.y1 := by omega
      rw [q1, Bool.cond_false] at hc
      cases q2 : (Nat.beq w.d 10 && tipF w 10) with
      | true =>
        rw [q2, Bool.cond_true] at hc
        rw [Bool.and_eq_true] at q2
        obtain ⟨q2, q3⟩ := q2
        have q2' := Nat.eq_of_beq_eq_true q2
        have ey : A.y1 = j + 2 := by omega
        refine turn_go (m := 0) (m' := 0) (n := 0) (n' := 0) hfit hoff hA (by unfold boxL; decide) (by unfold boxL; decide) hh
          (by decide) rfl rfl hc fun ph x hR hO hx hahead htip => go 9 0 ph x hR hO hx ?_
        by_cases c1 : h.2 = j
        · exact Or.inl (hahead 8 (by simp) (Or.inr rfl) (by push_cast; omega))
        · by_cases c2 : h.2 = j + 1
          · exact Or.inl (hahead 9 (by simp) (Or.inl rfl) (by push_cast; omega))
          · right; right; left
            refine ⟨rfl, rfl, ey, by push_cast; omega, c1, c2, fun c3 => ?_⟩
            obtain ⟨s, s1, s2, s3⟩ := htip (by decide)
            simp only [tipF, Nat.ble_eq] at q3
            have sy : s.2 = j + 2 := by push_cast at s3; omega
            exact s2 (Prod.ext (tip_one (i := 2) (Or.inr rfl) fx hb ha he hf q3 s1 hh sy c3 ⟨tl, tr, ey⟩)
              (sy.trans c3.symm))
      | false =>
        rw [q2, Bool.cond_false] at hc
        refine turn_go (m := 0) (m' := 1) (n := 0) (n' := 1) hfit hoff hA (by unfold boxL; decide) (by unfold boxL; decide) hh
          (by decide) rfl rfl hc fun ph x hR hO hx hahead _ => go 10 1 ph x hR hO hx ?_
        by_cases c1 : h.2 = j + 1
        · exact Or.inl (hahead 9 (by simp) (Or.inr rfl) (by push_cast; omega))
        · right; right; right; left
          exact ⟨rfl, rfl, ey, by push_cast; omega, c1⟩
  · have hA : Agree boxR (clampW boxR A (rowEnd A j, j)) (hasB A) (rowEnd A j, j) := agree_clamp hf2
    have hc := check_at turnR_ok (by unfold BoxOK boxR; decide) hS hf2
    have hd : (clampW boxR A (rowEnd A j, j)).c = (max (A.y0 - j + 8) 5).toNat := rfl
    rw [endF_of hfit hA (by unfold BoxOK boxR; decide) (by unfold boxR; decide)] at hc
    generalize clampW boxR A (rowEnd A j, j) = w at hA hc hd
    rw [Bool.not_true, Bool.false_or, turnF_right] at hc
    have hj : A.y0 ≤ j := hf2.2.1.1
    cases q1 : Nat.beq w.c 8 with
    | true =>
      have q1' := Nat.eq_of_beq_eq_true q1
      have ey : j = A.y0 := by omega
      rw [q1, Bool.cond_true] at hc
      refine turn_go (m := 1) (m' := 1) (n := 1) (n' := 1) hfit hoff hA (by unfold boxR; decide) (by unfold boxR; decide) hh
        (by decide) rfl rfl hc fun ph x hR hO hx hahead _ => go 9 1 ph x hR hO hx ?_
      by_cases c1 : h.2 = j
      · exact Or.inl (hahead 8 (by simp) (Or.inr rfl) (by push_cast; omega))
      · by_cases c2 : h.2 = j + 1
        · exact Or.inl (hahead 9 (by simp) (Or.inl rfl) (by push_cast; omega))
        · right; right; right; right; left
          exact ⟨rfl, rfl, ey, by push_cast; omega, c1, c2⟩
    | false =>
      have q1' : w.c ≠ 8 := fun h' => by rw [h'] at q1; exact nomatch q1
      have ey : A.y0 < j := by omega
      rw [q1, Bool.cond_false] at hc
      refine turn_go (m := 1) (m' := 0) (n := 1) (n' := 0) hfit hoff hA (by unfold boxR; decide) (by unfold boxR; decide) hh
        (by decide) rfl rfl hc fun ph x hR hO hx hahead _ => go 8 0 ph x hR hO hx ?_
      by_cases c1 : h.2 = j
      · exact Or.inl (hahead 8 (by simp) (Or.inl rfl) (by push_cast; omega))
      · right; right; right; right; right
        exact ⟨rfl, rfl, ey, by push_cast; omega, c1⟩

/-! ## The induction over the rows -/

/-- The number of rows that the gait has not yet reached on the side of its next turn. -/
def rem (A : Area) (j : ℤ) (m : Fin 2) : ℤ := if m = 0 then A.y1 - j - 1 else j - A.y0

/-- The hole is on the side of the next turn. -/
def Side (j : ℤ) (m : Fin 2) (y : ℤ) : Prop := if m = 0 then j + 1 ≤ y else y ≤ j

/-- The hole lies on the side of the next turn: each turn covers one more row. -/
theorem sweep : ∀ (n : ℕ) {A : Area} {h : Node} {j : ℤ} {m : Fin 2}, Shape A → A.Has h → Fit A j →
    Side j m h.2 → rem A j m ≤ n → ArrW A h j m := by
  intro n
  induction n with
  | zero =>
    intro A h j m hS hh hfit hs hr
    refine turn hS hh hfit fun Y m' hN hF => ?_
    exfalso
    have hy : A.y0 ≤ h.2 ∧ h.2 ≤ A.y1 := hh.2.1
    rcases hN with ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ <;>
      simp [Side, rem] at hs hr <;> omega
  | succ n ih =>
    intro A h j m hS hh hfit hs hr
    refine turn hS hh hfit fun Y m' hN hF => ?_
    have hy : A.y0 ≤ h.2 ∧ h.2 ≤ A.y1 := hh.2.1
    have h2 : (negN h).2 = -h.2 := by rw [negN_eq]
    refine ih (iter_shape hS 3) ((iter_has 3).2 hh) hF ?_ ?_
    · rw [h2]
      rcases hN with ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ <;>
        simp [Side, rem] at hs hr ⊢ <;> omega
    · rw [neg_eq]
      rcases hN with ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ <;>
        simp [Side, rem] at hs hr ⊢ <;> omega

/-- The hole lies on the other side: the gait goes on to the last row and comes back. -/
theorem sweep_back : ∀ (n : ℕ) {A : Area} {h : Node} {j : ℤ} {m : Fin 2}, Shape A → A.Has h → Fit A j →
    rem A j m ≤ n → ArrW A h j m := by
  intro n
  induction n with
  | zero =>
    intro A h j m hS hh hfit hr
    by_cases hs : Side j m h.2
    · exact sweep 0 hS hh hfit hs hr
    refine turn hS hh hfit fun Y m' hN hF => ?_
    have hy : A.y0 ≤ h.2 ∧ h.2 ≤ A.y1 := hh.2.1
    have h2 : (negN h).2 = -h.2 := by rw [negN_eq]
    refine sweep (rem (neg A) (-Y) m').toNat (iter_shape hS 3) ((iter_has 3).2 hh) hF ?_ (Int.self_le_toNat _)
    rw [h2]
    rcases hN with ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ <;>
      simp [Side, rem] at hs hr ⊢ <;> omega
  | succ n ih =>
    intro A h j m hS hh hfit hr
    by_cases hs : Side j m h.2
    · exact sweep (n + 1) hS hh hfit hs hr
    refine turn hS hh hfit fun Y m' hN hF => ?_
    have hy : A.y0 ≤ h.2 ∧ h.2 ≤ A.y1 := hh.2.1
    have h2 : (negN h).2 = -h.2 := by rw [negN_eq]
    by_cases hs' : Side (-Y) m' (negN h).2
    · exact sweep (rem (neg A) (-Y) m').toNat (iter_shape hS 3) ((iter_has 3).2 hh) hF hs' (Int.self_le_toNat _)
    · refine ih (iter_shape hS 3) ((iter_has 3).2 hh) hF ?_
      rw [h2] at hs'
      rw [neg_eq]
      rcases hN with ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ | ⟨rfl, rfl, h1⟩ <;>
        simp [Side, rem] at hs hs' hr ⊢ <;> omega

/-- **From every gait the walk enters every node.** -/
theorem gait_hits {A : Area} {h : Node} (hS : Shape A) (hh : A.Has h) {m : Fin 2} {ph : ℕ} {a : Node}
    (hR : Ready A ph a) (hO : OffG h ph a) : GW A h m ph a :=
  pass hS hh _ ph a hR hO le_rfl (Or.inr (sweep_back (rem A a.2 m).toNat hS hh hR.fit (Int.self_le_toNat _)))

/-! ## The starts -/

theorem start_run {B w : Win} {A : Area} {h o : Node} (hA : Agree B w (hasB A) o) (hB : 2 ≤ B.a ∧ 2 ≤ B.c)
    (hS : Shape A) (hh : A.Has h) {p q r : PN}
    (hs : ∀ s ∈ [p, q, r], A.Has (dec o s.x s.y) ∧ dec o s.x s.y ≠ h)
    (run : runF fullTable B w (startE B w) 6 p q r [] = true) :
    Walk fullTable A h (decP o p) (decP o q) (decP o r) := by
  refine runF_sound hA (fun p q r S hE hS' => ?_) 6 p q r [] run hs
  refine any_of hE fun a t f hmem hF => ?_
  obtain ⟨d, hd, hg⟩ := List.any_eq_true.1 hF
  have hd6 : d < 6 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hd; omega
  have hin : ∀ s, s = a ∨ s = t ∨ s = f → A.Has (dec o s.x s.y) ∧ dec o s.x s.y ≠ h := fun s hs =>
    hS' s (by simp only [List.mem_cons]; have := hmem s hs; tauto)
  have ia := hin a (Or.inl rfl)
  have it := hin t (Or.inr (Or.inl rfl))
  have iF := hin f (Or.inr (Or.inr rfl))
  refine gait_end hA hB hd6 hg ⟨ia.1, it.1, iF.1⟩ fun ph x e1 e2 e3 hR => ?_
  exact gait_hits (iter_shape hS _) ((iter_has _).2 hh) hR
    ⟨by rw [e1]; exact iter_ne ia.2 _, by rw [e2]; exact iter_ne it.2 _, by rw [e3]; exact iter_ne iF.2 _⟩

/-- A start in direction 0: the centre `v`, its neighbour `v + (1, 0)`, and the third particle at 120 or at
180 degrees. -/
theorem start_zero {A : Area} {h v z : Node} (hS : Shape A) (hh : A.Has h)
    (hz : z = (v.1 - 1, v.2 + 1) ∨ z = (v.1 - 1, v.2)) (h1 : A.Has v ∧ v ≠ h)
    (h2 : A.Has (v.1 + 1, v.2) ∧ ((v.1 + 1, v.2) : Node) ≠ h) (h3 : A.Has z ∧ z ≠ h) :
    Walk fullTable A h (v, 0) ((v.1 + 1, v.2), 0) (z, 0) := by
  have d1 : dec v 8 8 = v := dec_eq (by push_cast; ring) (by push_cast; ring)
  have d2 : dec v 9 8 = (v.1 + 1, v.2) := dec_eq (by push_cast; ring) (by push_cast; ring)
  rcases hz with rfl | rfl
  · have hA : Agree boxB (clampW boxB A v) (hasB A) v := agree_clamp h1.1
    have hc := check_at startB_ok (by unfold BoxOK boxB; decide) hS h1.1
    generalize clampW boxB A v = w at hA hc
    have d3 : dec v 7 9 = (v.1 - 1, v.2 + 1) := dec_eq (by push_cast; ring) (by push_cast; ring)
    rw [has_of hA h1.1 (x := 8) (y := 8) (by push_cast; ring) (by push_cast; ring) (by decide),
      has_of hA h2.1 (x := 9) (y := 8) (by push_cast; ring) (by push_cast; ring) (by decide),
      has_of hA h3.1 (x := 7) (y := 9) (by push_cast; ring) (by push_cast; ring) (by decide)] at hc
    have hc : startF fullTable boxB w 2 = true := by simpa using hc
    have := start_run hA (by unfold boxB; decide) hS hh (p := ⟨8, 8, 0⟩) (q := ⟨9, 8, 0⟩) (r := ⟨7, 9, 0⟩) (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · rw [d1]; exact h1
      · rw [d2]; exact h2
      · rw [d3]; exact h3) hc
    rwa [show decP v ⟨8, 8, 0⟩ = (v, 0) from Prod.ext d1 rfl,
      show decP v ⟨9, 8, 0⟩ = ((v.1 + 1, v.2), 0) from Prod.ext d2 rfl,
      show decP v ⟨7, 9, 0⟩ = ((v.1 - 1, v.2 + 1), 0) from Prod.ext d3 rfl] at this
  · have hA : Agree boxS (clampW boxS A v) (hasB A) v := agree_clamp h1.1
    have hc := check_at startS_ok (by unfold BoxOK boxS; decide) hS h1.1
    generalize clampW boxS A v = w at hA hc
    have d3 : dec v 7 8 = (v.1 - 1, v.2) := dec_eq (by push_cast; ring) (by push_cast; ring)
    rw [has_of hA h1.1 (x := 8) (y := 8) (by push_cast; ring) (by push_cast; ring) (by decide),
      has_of hA h2.1 (x := 9) (y := 8) (by push_cast; ring) (by push_cast; ring) (by decide),
      has_of hA h3.1 (x := 7) (y := 8) (by push_cast; ring) (by push_cast; ring) (by decide)] at hc
    have hc : startF fullTable boxS w 3 = true := by simpa using hc
    have := start_run hA (by unfold boxS; decide) hS hh (p := ⟨8, 8, 0⟩) (q := ⟨9, 8, 0⟩) (r := ⟨7, 8, 0⟩) (by
      intro s hs
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl
      · rw [d1]; exact h1
      · rw [d2]; exact h2
      · rw [d3]; exact h3) hc
    rwa [show decP v ⟨8, 8, 0⟩ = (v, 0) from Prod.ext d1 rfl,
      show decP v ⟨9, 8, 0⟩ = ((v.1 + 1, v.2), 0) from Prod.ext d2 rfl,
      show decP v ⟨7, 8, 0⟩ = ((v.1 - 1, v.2), 0) from Prod.ext d3 rfl] at this

/-- The rotation that brings direction `d` to direction 0, on the two arms of a start. -/
theorem arms : ∀ d e : ZMod 6, d ≠ e → lattice.Adj (dirVec d) (dirVec e) ∨
    (∃ k : Fin 6, rho^[k.val] (dirVec d) = (1, 0) ∧
      (rho^[k.val] (dirVec e) = (-1, 1) ∨ rho^[k.val] (dirVec e) = (-1, 0))) ∨
    ∃ k : Fin 6, rho^[k.val] (dirVec e) = (1, 0) ∧
      (rho^[k.val] (dirVec d) = (-1, 1) ∨ rho^[k.val] (dirVec d) = (-1, 0)) := by
  have key : ∀ d e : ZMod 6, d ≠ e → (∃ g : ZMod 6, dirVec e = dirVec d + dirVec g) ∨
      (∃ k : Fin 6, rho^[k.val] (dirVec d) = (1, 0) ∧
        (rho^[k.val] (dirVec e) = (-1, 1) ∨ rho^[k.val] (dirVec e) = (-1, 0))) ∨
      ∃ k : Fin 6, rho^[k.val] (dirVec e) = (1, 0) ∧
        (rho^[k.val] (dirVec d) = (-1, 1) ∨ rho^[k.val] (dirVec d) = (-1, 0)) := by decide +kernel
  exact fun d e h => (key d e h).imp (fun ⟨g, hg⟩ => ⟨g, hg⟩) id

theorem start_turned {A : Area} {h v : Node} (hS : Shape A) (hh : A.Has h) {x y : Node} (k : ℕ)
    (hx : rho^[k] x = (1, 0)) (hy : rho^[k] y = (-1, 1) ∨ rho^[k] y = (-1, 0)) (h1 : A.Has v ∧ v ≠ h)
    (h2 : A.Has (v + x) ∧ v + x ≠ h) (h3 : A.Has (v + y) ∧ v + y ≠ h) :
    Walk fullTable A h (v, 0) (v + x, 0) (v + y, 0) := by
  refine walk_iter k ?_
  have e1 : rho^[k] (v + x) = ((rho^[k] v).1 + 1, (rho^[k] v).2) := by
    rw [iter_add, hx]; exact Prod.ext rfl (add_zero _)
  have e2 : rho^[k] (v + y) = ((rho^[k] v).1 - 1, (rho^[k] v).2 + 1) ∨
      rho^[k] (v + y) = ((rho^[k] v).1 - 1, (rho^[k] v).2) := by
    rw [iter_add]
    rcases hy with hy | hy <;> rw [hy]
    · exact Or.inl (Prod.ext rfl rfl)
    · exact Or.inr (Prod.ext rfl (add_zero _))
  have g2 := (iter_has k).2 h2.1
  have n2 := iter_ne h2.2 k
  rw [e1] at g2 n2 ⊢
  exact start_zero (iter_shape hS k) ((iter_has k).2 hh) e2 ⟨(iter_has k).2 h1.1, iter_ne h1.2 k⟩ ⟨g2, n2⟩
    ⟨(iter_has k).2 h3.1, iter_ne h3.2 k⟩

/-! ## The row -/

/-- **The algorithm of this file** (ours, not the source's). -/
abbrev proximityAll : Algo := algoT fullTable

/-- It has two colours. -/
theorem proximityAll_colours : proximityAll.colours = 2 := rfl

/-- **The walk enters the black hole** in every admitted world. -/
theorem all_hits {w : World} (hw : w.Admitted) :
    HitsT fullTable w.area w.hole fun i => (w.start i, 0) := by
  have hS := shape_of_proper hw.proper
  obtain ⟨m, i, j, hmi, hmj, hij, a1, a2⟩ := centre hw.distinct hw.connected
  obtain ⟨d, hd⟩ := id a1
  obtain ⟨e, he⟩ := id a2
  have hde : d ≠ e := by
    intro h
    rw [h] at hd
    exact hij (hw.distinct (hd.trans he.symm))
  have s1 : w.area.Has (w.start m) ∧ w.start m ≠ w.hole := ⟨hw.start_mem m, hw.start_safe m⟩
  have s2 : w.area.Has (w.start m + dirVec d) ∧ w.start m + dirVec d ≠ w.hole := by
    rw [← hd]; exact ⟨hw.start_mem i, hw.start_safe i⟩
  have s3 : w.area.Has (w.start m + dirVec e) ∧ w.start m + dirVec e ≠ w.hole := by
    rw [← he]; exact ⟨hw.start_mem j, hw.start_safe j⟩
  have fin : Walk fullTable w.area w.hole (w.start m, 0) (w.start i, 0) (w.start j, 0) →
      HitsT fullTable w.area w.hole fun i => (w.start i, 0) := fun W =>
    W _ ⟨m, i, j, hmi, hmj, hij, rfl, rfl, rfl⟩
  rcases arms d e hde with h | ⟨k, hx, hy⟩ | ⟨k, hx, hy⟩
  · exfalso
    obtain ⟨g, hg⟩ := h
    have a3 : lattice.Adj (w.start i) (w.start j) := ⟨g, by rw [hd, he, hg, add_assoc]⟩
    refine hw.not_delta fun a b hab => ?_
    have cover := three m i j hmi hmj hij
    rcases cover a with ea | ea | ea <;> rcases cover b with eb | eb | eb <;> rw [ea, eb]
    · exact absurd (ea.trans eb.symm) hab
    · exact a1
    · exact a2
    · exact a1.symm
    · exact absurd (ea.trans eb.symm) hab
    · exact a3
    · exact a2.symm
    · exact a3.symm
    · exact absurd (ea.trans eb.symm) hab
  · refine fin ?_
    rw [hd, he]
    exact start_turned hS hw.hole_mem k.val hx hy s1 s2 s3
  · refine fin ?_
    rw [hd, he]
    exact (start_turned hS hw.hole_mem k.val hx hy s1 s3 s2).swap

/-- **The rule solves proximity black hole search in every admitted world**: every proper convex area with
three to six sides, every black hole, every admitted start, every frame and every admissible schedule. -/
theorem proximityAll_solves {w : World} (hw : w.Admitted) : Solves .proximity proximityAll w :=
  solves_of_hitsT hw (all_hits hw)

end Rows

/-- **The row** `obligation_DiLuna2026Proximity_proximity_0` **without its time bound**, at the model of the
variant: some algorithm with at most two colours solves proximity black hole search in every admitted
instance. The witness is the rule of this file, not the algorithm OPBHS of the source. The row with its bound
is `ProximityLinear.row_proximity_0`. -/
theorem finite_proximity_0 : Claim model_proximity Bound.finite (Bound.atMost fun _ => 2) Bound.finite Bound.finite :=
  ⟨proximityAll, trivial, fun _ => le_rfl, trivial, trivial, ⟨near, near_admitted⟩,
    fun _ hw => proximityAll_solves hw⟩

end ProximityAllAreas

end MobilityMatters.Survey.BlackHoleSearchAmoebots

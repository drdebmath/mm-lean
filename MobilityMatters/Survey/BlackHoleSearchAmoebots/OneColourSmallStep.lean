module
public import MobilityMatters.Survey.BlackHoleSearchAmoebots.OneColourSweep
@[expose] public section
/-!
# One colour and the proximity goal: a sweep with a small step, for all rotations

Hub task #7448 (continues #7437). Model: `model_proximity` of `ParticleModel.lean`, unchanged, with its
declared restrictions (three particles, no Δ start), rotations fixed for the run. Source:
[DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages. The source gives the particles a common
chirality only (p. 3), so the adversary chooses the three rotations.

All motions are in the round robin without a black hole. `LoneStays`, `Strip`, `Sweep` are as in
`OneColourReturn.lean`, `Least` as in `OneColourSweep.lean`. `snake` is the rule of this file, a table with 49
entries. Its particles do not use their compass: the table is read in all six rotations.

| Source | Lean name | Status |
|---|---|---|
| Corollary 2, second half (p. 6): 3 particles, 1 colour, proximity goal; row `obligation_lb_DiLuna2026Proximity_proximity_1` | `cor2_three_one` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| not in the source: the motion of `snake` is the same for all choices of the three rotations | `oneColourSmallStep_rotations` | PROVED, for every region and every configuration. For this rule only |
| not in the source: **for every width `W ≥ 4` and all rotations, `snake` sweeps with the least step `(-1, 0)` and enters every node ahead** | `oneColourSmallStep_step_one` | PROVED. Hypothesis: `4 ≤ W`. The strip between the sides 2 and 5; the one start `startW W` |
| not in the source: **the same rule sweeps the strip of every width `W ≥ 2`, for all rotations, and enters every node ahead**; the step is `1` or `3` | `oneColourSmallStep_sweeps` | PROVED. Hypothesis: `2 ≤ W`. The strip between the sides 2 and 5; one start for each width |
| not in the source: the same for the other two directions of a strip, or for every start | - | NOT FORMALISED |
| not in the source: the return for a step above `OneColourSweep.bound`; the third outcome at an end | - | NOT FORMALISED; open |

**No survey row is proved here, and `snake` is not claimed to be a solver.** The theorems of this file are about
one rule and have no hypothesis "the rule solves every admitted instance". The theorems about solvers in
`OneColourSweep.lean` and `OneColourReturn.lean` have no instance if Corollary 2 holds.

## What this says about Corollary 2

* The question was whether rotations that are not all equal exclude a sweep that misses nothing. They do not:
  `oneColourSmallStep_sweeps` holds for all rotations, so also for `0, 1, 2`, and for every width.
* So the step of a sweep need not grow with the width (`zigzag` of `OneColourSweep.lean` is one rule for which it
  does), and `oneColourSweep_misses` excludes nothing for steps `1` and `3`.
* A proof of Corollary 2 cannot come from the motion in one strip in the round robin alone. It must use the ends,
  other starts, other schedules, or a death.

## What the search says (a guide, not proved in Lean)

About 20 CPU-minutes, backtracking over the table while the motion runs, `ownscratch/lane5/t7448`. Only rules that
do not use the compass, act only if both fellows are seen contracted, and go to a free node next to one fellow and
within distance 2 of both.
* Round robin (`eq.cpp`): such rules sweep and enter every node ahead for the widths 2 and 3 and for all of 4 to 9
  with one table. One table does so from all 684 starts of the widths 2 to 5.
* Round robin, parallelograms without a black hole (`area.cpp`): one table enters every node from every start for the
  four sizes with 3 or 4 nodes along each side; another one for 4 by 4 nodes, another one for 5 by 5. One
  table for all sizes from 3 to 5 nodes was not found in 50 seconds, which decides nothing.
* All schedules (`seq.cpp`, `plane.py`): if exactly one particle is enabled in each configuration, the schedule does
  not matter. Such rules sweep the widths 2 and 3. None was found for the widths 4, 5, 6 (40 seconds each). In the
  plane there are 7 shapes of the group up to rotation, and only two cycles of shapes that move the group on; they
  share a shape. So one rule of this kind has at most one such gait in the plane.

## The proof

* `tells_free`, `pick_free`: a particle turned by `k` finds the same entries, turned by `-k`. `pick` takes a direction
  only if it is the only one, so the order of the search does not matter.
* `chk`: a trace is a list of the shapes that the particles take at their turns. Each turn is checked from the
  written configuration (`decide +kernel`), so the cost is linear. `chk_sound`: then the motion is the trace.
* `W ≥ 4`: four pieces, each checked in a window of the strip that shows the group the same boundary: one
  row up (15 turns), the turn at the upper side (60), one row down (12), the turn at the lower side (39).
  `phase` moves the window. The period has `27 W + 15` turns. `rows`: each row is visited near the start.
* `W = 2` and `W = 3`: one trace each, with 204 and 339 turns, and the steps `(3, 0)` and `(-3, 0)`.

## What is left

The ends of a long parallelogram for a rule like `snake`; a schedule that is not the round robin, since two particles
that see the same view up to a rotation can be enabled together; and the points (3) and (4) of the task (large steps,
third outcome), which were not attempted. Import closure: 54 files (the task allows 62).
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots
open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter
namespace OneColourSmallStep
open Fresh OneColourFixedOpp OneColourProximity OneColourSide OneColourStarts OneColourNear OneColourMotions
  OneColourReturn OneColourSweep

/-! ## The rule -/

/-- An entry of the table: the fellows, as paths of two steps; the directions in which the next node is a
boundary node; the directions in which the node two steps away is one; the direction of the expansion. -/
structure Entry where
  p : ZMod 6 × ZMod 6
  q : ZMod 6 × ZMod 6
  near : List (ZMod 6)
  far : List (ZMod 6)
  d : ZMod 6

/-- **The table**, found by the search. -/
def table : List Entry := [
  ⟨(2, 4), (0, 2), [0, 5], [0, 5], 4⟩, ⟨(2, 3), (0, 2), [], [1, 2], 2⟩, ⟨(2, 4), (1, 5), [4, 5], [4, 5], 1⟩,
  ⟨(2, 3), (3, 5), [], [3, 4], 2⟩, ⟨(3, 3), (2, 3), [4, 5], [4, 5], 3⟩, ⟨(2, 4), (1, 3), [4, 5], [4, 5], 1⟩,
  ⟨(2, 3), (1, 3), [], [3, 4], 1⟩, ⟨(2, 4), (1, 5), [], [0, 1], 4⟩, ⟨(3, 3), (1, 3), [], [], 3⟩,
  ⟨(2, 4), (0, 2), [], [3, 4], 0⟩, ⟨(3, 3), (3, 4), [0, 1], [0, 1], 3⟩, ⟨(2, 4), (1, 3), [], [], 1⟩,
  ⟨(2, 4), (0, 2), [], [4, 5], 2⟩, ⟨(2, 3), (2, 4), [], [0, 1], 4⟩, ⟨(3, 3), (2, 4), [], [], 4⟩,
  ⟨(2, 4), (0, 2), [], [], 2⟩, ⟨(2, 3), (1, 3), [], [], 1⟩, ⟨(3, 3), (2, 4), [], [4, 5], 4⟩,
  ⟨(2, 3), (2, 4), [], [1, 2], 2⟩, ⟨(2, 3), (1, 3), [], [0, 5], 3⟩, ⟨(2, 4), (1, 5), [], [4, 5], 4⟩,
  ⟨(2, 4), (1, 3), [], [0, 5], 1⟩, ⟨(2, 3), (3, 5), [0, 1], [0, 1], 2⟩, ⟨(3, 3), (2, 3), [], [1, 2], 2⟩,
  ⟨(2, 3), (1, 3), [0, 1], [0, 1], 3⟩, ⟨(2, 4), (1, 3), [], [1, 2], 4⟩, ⟨(2, 3), (3, 5), [], [], 2⟩,
  ⟨(3, 3), (2, 3), [], [], 2⟩, ⟨(2, 3), (2, 4), [0, 5], [0, 5], 2⟩, ⟨(2, 4), (0, 2), [], [0, 5], 2⟩,
  ⟨(2, 3), (1, 3), [], [4, 5], 1⟩, ⟨(3, 3), (1, 3), [], [0, 1], 3⟩, ⟨(2, 3), (2, 4), [], [0, 5], 4⟩,
  ⟨(2, 4), (1, 3), [], [4, 5], 1⟩, ⟨(2, 3), (1, 3), [], [0, 1], 3⟩, ⟨(2, 3), (3, 5), [], [0, 5], 2⟩,
  ⟨(3, 3), (2, 3), [], [0, 1], 2⟩, ⟨(2, 4), (1, 3), [], [0, 2, 3, 5], 4⟩,
  ⟨(2, 4), (1, 3), [], [1, 2, 4, 5], 1⟩, ⟨(2, 3), (2, 4), [], [0, 1, 3, 4], 4⟩,
  ⟨(2, 3), (3, 5), [], [0, 1, 3, 4], 2⟩, ⟨(3, 3), (3, 5), [1, 2], [1, 2], 3⟩,
  ⟨(2, 3), (1, 3), [], [1, 2, 4, 5], 3⟩, ⟨(2, 4), (0, 2), [], [1, 2, 4, 5], 0⟩,
  ⟨(3, 3), (3, 5), [], [1, 2, 4, 5], 3⟩, ⟨(2, 3), (2, 4), [], [1, 2, 4, 5], 4⟩,
  ⟨(3, 3), (2, 4), [0, 5], [0, 5], 2⟩, ⟨(2, 4), (0, 2), [], [0, 2, 3, 5], 0⟩,
  ⟨(3, 3), (3, 4), [0, 5], [0, 5], 4⟩]

/-- The entry `e`, turned by `r`, fits the view. -/
def fits (v : View 1) (r : ZMod 6) (e : Entry) : Bool :=
  isC (v.far (r + e.p.1) (r + e.p.2)) && isC (v.far (r + e.q.1) (r + e.q.2)) &&
    dirs.all fun d => (isB (v.near (r + d)) == e.near.contains d) && (isB (v.far (r + d) (r + d)) == e.far.contains d)

/-- Some entry, turned by some rotation, says: expand in direction `a`. -/
def tells (v : View 1) (a : ZMod 6) : Bool := table.any fun e => fits v (a - e.d) e

/-- The direction, if there is exactly one. -/
def pick (v : View 1) : Option (ZMod 6) :=
  dirs.find? fun a => tells v a && dirs.all fun b => !tells v b || decide (b = a)

/-- **The rule** (ours): one colour, never changed. The table is read in all six rotations, so the rule does not use
the compass of the particle. A particle acts only if it sees both fellows contracted. -/
def snake (v : View 1) : Option (Fin 1) × Silbot.Action :=
  (none, match pick v with
    | none => .stay
    | some a => .expand a)

theorem all_dirs : ∀ a : ZMod 6, a ∈ dirs := by decide

theorem pick_some {v : View 1} {a : ZMod 6} :
    pick v = some a ↔ tells v a = true ∧ ∀ b, tells v b = true → b = a := by
  have key : ∀ a, (tells v a && dirs.all fun b => !tells v b || decide (b = a)) = true ↔
      tells v a = true ∧ ∀ b, tells v b = true → b = a := fun a => by
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
    refine and_congr_right fun _ => ⟨fun h b hb => ?_, fun h b _ => ?_⟩
    · rcases h b (all_dirs b) with h' | h'
      · rw [hb] at h'; cases h'
      · exact h'
    · cases hb : tells v b with
      | false => exact Or.inl rfl
      | true => exact Or.inr (h b hb)
  constructor
  · intro h
    have h' := List.find?_some h
    exact (key a).1 h'
  · intro h
    unfold pick
    cases hf : dirs.find? fun a => tells v a && dirs.all fun b => !tells v b || decide (b = a) with
    | none =>
      exact absurd ((key a).2 h) (List.find?_eq_none.1 hf a (all_dirs a))
    | some b =>
      have h' := List.find?_some hf
      rw [h.2 b ((key b).1 h').1]

theorem snake_lone : LoneStays snake := by
  rintro v ⟨-, h2⟩
  have b : ∀ d e, isC (v.far d e) = false := fun d e => by rcases h2 d e with h | h | h <;> rw [h] <;> rfl
  have hs : ∀ a, tells v a = false := fun a => by
    unfold tells fits
    simp [b]
  have : pick v = none := by
    cases hp : pick v with
    | none => rfl
    | some a => have := (pick_some.1 hp).1; rw [hs] at this; cases this
  unfold snake
  rw [this]

/-! ## The rotations do not matter -/

section Free
variable {H : Node → Prop} [DecidablePred H]

theorem isC_free (f : Conf) (u : Node) (o o' : LocalOrientation) (x : Node) :
    isC (rcell H f u o x) = isC (rcell H f u o' x) := by
  unfold rcell pcell
  split_ifs <;> first
    | rfl
    | cases (full f).at x with
      | none => rfl
      | some l => dsimp only; cases ((full f).shape l).tail <;> rfl

theorem isB_free (f : Conf) (u : Node) (o o' : LocalOrientation) (x : Node) :
    isB (rcell H f u o x) = isB (rcell H f u o' x) := by
  unfold rcell pcell
  split_ifs <;> first
    | rfl
    | cases (full f).at x with
      | none => rfl
      | some l => dsimp only; cases ((full f).shape l).tail <;> rfl

theorem tells_free (f : Conf) (i : Fin 3) (k a : ZMod 6) :
    tells (rview H f i ⟨k, false⟩) a = tells (rview H f i ⟨0, false⟩) (k + a) := by
  have g : ∀ k d : ZMod 6, (⟨k, false⟩ : LocalOrientation).toGlobal d = k + d := fun _ _ => rfl
  have e1 : ∀ d p : ZMod 6, k + (a - d + p) = 0 + (k + a - d + p) := fun _ _ => by ring
  have c1 := fun x => isC_free (H := H) f ((full f).shape i).head ⟨k, false⟩ ⟨0, false⟩ x
  have c2 := fun x => isB_free (H := H) f ((full f).shape i).head ⟨k, false⟩ ⟨0, false⟩ x
  unfold tells fits
  simp only [rview, g, e1, c1, c2]

theorem pick_free (f : Conf) (i : Fin 3) (k : ZMod 6) :
    (pick (rview H f i ⟨k, false⟩)).map (k + ·) = pick (rview H f i ⟨0, false⟩) := by
  refine Option.ext fun a => ?_
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [pick_some] at hb ⊢
    refine ⟨by rw [← tells_free]; exact hb.1, fun c hc => ?_⟩
    have := hb.2 (c - k) (by rw [tells_free, add_sub_cancel]; exact hc)
    rw [← this, add_sub_cancel]
  · intro ha
    refine ⟨a - k, ?_, add_sub_cancel k a⟩
    rw [pick_some] at ha ⊢
    refine ⟨by rw [tells_free, add_sub_cancel]; exact ha.1, fun c hc => ?_⟩
    rw [tells_free] at hc
    rw [← ha.2 _ hc, add_sub_cancel_left]

theorem rdec_free (K K' : Fin 3 → ZMod 6) (f : Conf) (i : Fin 3) (S : Silbot.Shape) :
    rdec snake K H f i S = rdec snake K' H f i S := by
  have key : ∀ k, aim S.head k (snake (rview H f i ⟨k, false⟩)).2 =
      match pick (rview H f i ⟨0, false⟩) with
      | none => .stay
      | some a => .toward (S.head + dirVec a) := fun k => by
    rw [← pick_free f i k]
    unfold snake
    cases pick (rview H f i ⟨k, false⟩) <;> rfl
  unfold rdec
  rw [key, key]

/-- The motion of `snake` is the same for all rotations. -/
theorem rflow_free (K K' : Fin 3 → ZMod 6) (c : Cf) (t : ℕ) : rflow snake K H c t = rflow snake K' H c t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [rflow, rflow, ih, ract, ract, rdec_free K K']

end Free

/-! ## Traces -/

/-- A shape in a trace: the node, and the direction of the expansion, `6` if contracted. -/
abbrev Code := ℤ × ℤ × ℕ

/-- The shape of a code. -/
def dec (n : Code) : Silbot.Shape := ⟨(n.1, n.2.1), match n.2.2 with
  | 0 => some (n.1 + 1, n.2.1)
  | 1 => some (n.1, n.2.1 + 1)
  | 2 => some (n.1 - 1, n.2.1 + 1)
  | 3 => some (n.1 - 1, n.2.1)
  | 4 => some (n.1, n.2.1 - 1)
  | 5 => some (n.1 + 1, n.2.1 - 1)
  | _ => none⟩

/-- The configuration with these three shapes. -/
def cfg (a b c : Code) : Cf := ![dec a, dec b, dec c]

/-- The motion of `snake` in a window of the strip. -/
abbrev zc (lo hi : ℤ) (c : Cf) := rflow snake (fun _ => 0) (Reg lo hi) c

/-- The shape of particle `i` after its turn. -/
def nxt (lo hi : ℤ) (c : Cf) (i : Fin 3) : Silbot.Shape :=
  mv (emb c) (c i) (rdec snake (fun _ => 0) (Reg lo hi) (emb c) i (c i))

/-- The heights are in the range. -/
def inR (p q : ℤ) (a b c : Code) : Bool :=
  decide ((p ≤ a.2.1 ∧ a.2.1 ≤ q) ∧ (p ≤ b.2.1 ∧ b.2.1 ≤ q) ∧ p ≤ c.2.1 ∧ c.2.1 ≤ q)

/-- **The check of a trace**: `l` lists the new shapes of the particles that have their turns one after the other;
before each turn all heights are between `p` and `q`. -/
def chk (p q lo hi : ℤ) : ℕ → Code → Code → Code → List Code → Bool
  | _, _, _, _, [] => true
  | 0, a, b, c, n :: l => decide (nxt lo hi (cfg a b c) 0 = dec n) && inR p q a b c && chk p q lo hi 1 n b c l
  | 1, a, b, c, n :: l => decide (nxt lo hi (cfg a b c) 1 = dec n) && inR p q a b c && chk p q lo hi 2 a n c l
  | _ + 2, a, b, c, n :: l => decide (nxt lo hi (cfg a b c) 2 = dec n) && inR p q a b c && chk p q lo hi 0 a b n l

/-- The configuration of a trace after `m` turns. -/
def trc : ℕ → Code → Code → Code → List Code → ℕ → Cf
  | _, a, b, c, _, 0 => cfg a b c
  | _, a, b, c, [], _ + 1 => cfg a b c
  | 0, _, b, c, n :: l, m + 1 => trc 1 n b c l m
  | 1, a, _, c, n :: l, m + 1 => trc 2 a n c l m
  | _ + 2, a, b, _, n :: l, m + 1 => trc 0 a b n l m

theorem inR_iff {p q : ℤ} {a b c : Code} (h : inR p q a b c = true) (i : Fin 3) :
    p ≤ (cfg a b c i).head.2 ∧ (cfg a b c i).head.2 ≤ q := by
  have h := of_decide_eq_true h
  fin_cases i
  · exact h.1
  · exact h.2.1
  · exact h.2.2

theorem chk_sound {p q lo hi : ℤ} {c0 : Cf} : ∀ (l : List Code) (j : ℕ) (a b c : Code) (t : ℕ), j < 3 → t % 3 = j →
    zc lo hi c0 t = cfg a b c → chk p q lo hi j a b c l = true →
    (∀ m ≤ l.length, zc lo hi c0 (t + m) = trc j a b c l m) ∧
      ∀ m < l.length, ∀ i, p ≤ (trc j a b c l m i).head.2 ∧ (trc j a b c l m i).head.2 ≤ q := by
  intro l
  induction l with
  | nil =>
    intro j a b c t _ _ h _
    refine ⟨fun m hm => ?_, fun m hm => absurd hm (Nat.not_lt_zero _)⟩
    obtain rfl : m = 0 := Nat.le_zero.1 hm
    rw [trc]; exact h
  | cons n l ih =>
    intro j a b c t hj ht h hc
    have st : ∀ i : Fin 3, tn t = i → nxt lo hi (cfg a b c) i = dec n →
        zc lo hi c0 (t + 1) = Function.update (cfg a b c) i (dec n) := fun i ht' hn => by
      show rflow _ _ _ _ (t + 1) = _
      rw [rflow, ht']
      show ract _ _ _ (zc lo hi c0 t) i = _
      rw [h, ← hn]; rfl
    have fin : ∀ j' a' b' c', j' < 3 → (t + 1) % 3 = j' → zc lo hi c0 (t + 1) = cfg a' b' c' →
        chk p q lo hi j' a' b' c' l = true → inR p q a b c = true →
        (∀ m, trc j a b c (n :: l) (m + 1) = trc j' a' b' c' l m) →
        (∀ m ≤ (n :: l).length, zc lo hi c0 (t + m) = trc j a b c (n :: l) m) ∧
          ∀ m < (n :: l).length, ∀ i, p ≤ (trc j a b c (n :: l) m i).head.2 ∧
            (trc j a b c (n :: l) m i).head.2 ≤ q := by
      intro j' a' b' c' h1 h2 h3 h4 h5 h6
      obtain ⟨i1, i2⟩ := ih j' a' b' c' (t + 1) h1 h2 h3 h4
      have h0 : trc j a b c (n :: l) 0 = cfg a b c := by rw [trc]
      refine ⟨fun m hm => ?_, fun m hm => ?_⟩
      · cases m with
        | zero => rw [h0]; exact h
        | succ m =>
          rw [h6, ← i1 m (Nat.le_of_succ_le_succ hm)]
          congr 1; omega
      · cases m with
        | zero => rw [h0]; exact inR_iff h5
        | succ m => rw [h6]; exact i2 m (Nat.lt_of_succ_lt_succ hm)
    match j, hj with
    | 0, _ =>
      simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hc
      refine fin 1 n b c (by omega) (by omega) ?_ hc.2 hc.1.2 fun m => by rw [trc]
      rw [st 0 (Fin.ext ht) hc.1.1]
      funext i; fin_cases i <;> rfl
    | 1, _ =>
      simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hc
      refine fin 2 a n c (by omega) (by omega) ?_ hc.2 hc.1.2 fun m => by rw [trc]
      rw [st 1 (Fin.ext ht) hc.1.1]
      funext i; fin_cases i <;> rfl
    | 2, _ =>
      simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at hc
      refine fin 0 a b n (by omega) (by omega) ?_ hc.2 hc.1.2 fun m => by rw [trc]
      rw [st 2 (Fin.ext ht) hc.1.1]
      funext i; fin_cases i <;> rfl

/-- Each node in the list of a trace is entered. -/
theorem trc_mem : ∀ (l : List Code) (j : ℕ) (a b c n : Code), j < 3 → n ∈ l →
    ∃ m ≤ l.length, ∃ i, (trc j a b c l m i).head = (n.1, n.2.1) := by
  intro l
  induction l with
  | nil => intro j a b c n _ h; cases h
  | cons x l ih =>
    intro j a b c n hj h
    have fin : ∀ j' a' b' c' i, j' < 3 → (∀ m, trc j a b c (x :: l) (m + 1) = trc j' a' b' c' l m) →
        (cfg a' b' c' i).head = (x.1, x.2.1) →
        ∃ m ≤ (x :: l).length, ∃ i, (trc j a b c (x :: l) m i).head = (n.1, n.2.1) := by
      intro j' a' b' c' i h1 h2 h3
      rcases List.mem_cons.1 h with rfl | h
      · refine ⟨1, by simp, i, ?_⟩
        rw [h2 0, trc]; exact h3
      · obtain ⟨m, hm, i, hi⟩ := ih j' a' b' c' n h1 h
        exact ⟨m + 1, Nat.succ_le_succ hm, i, by rw [h2]; exact hi⟩
    match j, hj with
    | 0, _ => exact fin 1 x b c 0 (by omega) (fun m => by rw [trc]) rfl
    | 1, _ => exact fin 2 a x c 1 (by omega) (fun m => by rw [trc]) rfl
    | 2, _ => exact fin 0 a b x 2 (by omega) (fun m => by rw [trc]) rfl

/-! ### The traces of the four pieces, and of the widths 2 and 3 -/

def upL : List Code := [(0, 0, 6), (-1, 0, 1), (-2, 1, 6), (0, 0, 6), (-1, 1, 6), (-2, 1, 6), (0, 0, 1),
  (-1, 1, 6), (-2, 1, 6), (0, 1, 6), (-1, 1, 6), (-2, 1, 1), (0, 1, 6), (-1, 1, 6), (-2, 2, 6)]
def topL : List Code := [(0, 0, 6), (-1, 0, 1), (-2, 1, 6), (0, 0, 6), (-1, 1, 6), (-2, 1, 6), (0, 0, 1),
  (-1, 1, 6), (-2, 1, 6), (0, 1, 6), (-1, 1, 1), (-2, 1, 6), (0, 1, 6), (-1, 2, 6), (-2, 1, 6), (0, 1, 6),
  (-1, 2, 3), (-2, 1, 6), (0, 1, 6), (-2, 2, 6), (-2, 1, 6), (0, 1, 2), (-2, 2, 6), (-2, 1, 6), (-1, 2, 6),
  (-2, 2, 6), (-2, 1, 6), (-1, 2, 4), (-2, 2, 6), (-2, 1, 6), (-1, 1, 6), (-2, 2, 6), (-2, 1, 6), (-1, 1, 4),
  (-2, 2, 6), (-2, 1, 6), (-1, 0, 6), (-2, 2, 6), (-2, 1, 4), (-1, 0, 6), (-2, 2, 6), (-2, 0, 6), (-1, 0, 1),
  (-2, 2, 6), (-2, 0, 6), (-1, 1, 6), (-2, 2, 6), (-2, 0, 0), (-1, 1, 6), (-2, 2, 6), (-1, 0, 6), (-1, 1, 6),
  (-2, 2, 4), (-1, 0, 6), (-1, 1, 6), (-2, 1, 6), (-1, 0, 0), (-1, 1, 6), (-2, 1, 6), (0, 0, 6)]
def dnL : List Code := [(0, 0, 4), (-1, 0, 6), (1, -1, 6), (0, -1, 6), (-1, 0, 4), (1, -1, 6), (0, -1, 6),
  (-1, -1, 6), (1, -1, 4), (0, -1, 6), (-1, -1, 6), (1, -2, 6)]
def botL : List Code := [(0, 0, 6), (-1, 0, 5), (1, -1, 6), (0, 0, 6), (0, -1, 6), (1, -1, 1), (0, 0, 6),
  (0, -1, 6), (1, 0, 6), (0, 0, 6), (0, -1, 6), (1, 0, 2), (0, 0, 6), (0, -1, 6), (0, 1, 6), (0, 0, 2),
  (0, -1, 6), (0, 1, 6), (-1, 1, 6), (0, -1, 1), (0, 1, 6), (-1, 1, 6), (0, 0, 6), (0, 1, 2), (-1, 1, 6),
  (0, 0, 6), (-1, 2, 6), (-1, 1, 0), (0, 0, 6), (-1, 2, 6), (0, 1, 6), (0, 0, 2), (-1, 2, 6), (0, 1, 6),
  (-1, 1, 6), (-1, 2, 3), (0, 1, 6), (-1, 1, 6), (-2, 2, 6)]
def twoLA : List Code := [(1, -2, 6), (0, 0, 4), (1, -1, 6), (1, -2, 6), (0, -1, 6), (1, -1, 6), (1, -2, 6),
  (0, -1, 4), (1, -1, 6), (1, -2, 6), (0, -2, 6), (1, -1, 5), (1, -2, 6), (0, -2, 6), (2, -2, 6), (1, -2, 1),
  (0, -2, 6), (2, -2, 6), (1, -1, 6), (0, -2, 6), (2, -2, 6), (1, -1, 3), (0, -2, 6), (2, -2, 6), (0, -1, 6),
  (0, -2, 0), (2, -2, 6), (0, -1, 6), (1, -2, 6), (2, -2, 6), (0, -1, 0), (1, -2, 6), (2, -2, 6), (1, -1, 6),
  (1, -2, 6), (2, -2, 1), (1, -1, 6), (1, -2, 6), (2, -1, 6), (1, -1, 3), (1, -2, 6), (2, -1, 6), (0, -1, 6),
  (1, -2, 0), (2, -1, 6), (0, -1, 6), (2, -2, 6), (2, -1, 3), (0, -1, 6), (2, -2, 6), (1, -1, 6), (0, -1, 1),
  (2, -2, 6), (1, -1, 6), (0, 0, 6), (2, -2, 1), (1, -1, 6), (0, 0, 6), (2, -1, 6), (1, -1, 5), (0, 0, 6),
  (2, -1, 6), (2, -2, 6), (0, 0, 0), (2, -1, 6), (2, -2, 6), (1, 0, 6), (2, -1, 6), (2, -2, 6), (1, 0, 4),
  (2, -1, 6), (2, -2, 6), (1, -1, 6), (2, -1, 6), (2, -2, 6), (1, -1, 4), (2, -1, 6), (2, -2, 6), (1, -2, 6),
  (2, -1, 5), (2, -2, 6), (1, -2, 6), (3, -2, 6), (2, -2, 1), (1, -2, 6), (3, -2, 6), (2, -1, 6), (1, -2, 6),
  (3, -2, 6), (2, -1, 3), (1, -2, 6), (3, -2, 6), (1, -1, 6), (1, -2, 0), (3, -2, 6), (1, -1, 6), (2, -2, 6),
  (3, -2, 6), (1, -1, 0), (2, -2, 6)]
def twoLB : List Code := [(3, -2, 6), (2, -1, 6), (2, -2, 6), (3, -2, 1), (2, -1, 6), (2, -2, 6), (3, -1, 6),
  (2, -1, 3), (2, -2, 6), (3, -1, 6), (1, -1, 6), (2, -2, 0), (3, -1, 6), (1, -1, 6), (3, -2, 6), (3, -1, 3),
  (1, -1, 6), (3, -2, 6), (2, -1, 6), (1, -1, 1), (3, -2, 6), (2, -1, 6), (1, 0, 6), (3, -2, 1), (2, -1, 6),
  (1, 0, 6), (3, -1, 6), (2, -1, 5), (1, 0, 6), (3, -1, 6), (3, -2, 6), (1, 0, 0), (3, -1, 6), (3, -2, 6),
  (2, 0, 6), (3, -1, 6), (3, -2, 6), (2, 0, 4), (3, -1, 6), (3, -2, 6), (2, -1, 6), (3, -1, 6), (3, -2, 6),
  (2, -1, 4), (3, -1, 6), (3, -2, 6), (2, -2, 6), (3, -1, 5), (3, -2, 6), (2, -2, 6), (4, -2, 6), (3, -2, 1),
  (2, -2, 6), (4, -2, 6), (3, -1, 6), (2, -2, 6), (4, -2, 6), (3, -1, 3), (2, -2, 6), (4, -2, 6), (2, -1, 6),
  (2, -2, 0), (4, -2, 6), (2, -1, 6), (3, -2, 6), (4, -2, 6), (2, -1, 0), (3, -2, 6), (4, -2, 6), (3, -1, 6),
  (3, -2, 6), (4, -2, 1), (3, -1, 6), (3, -2, 6), (4, -1, 6), (3, -1, 3), (3, -2, 6), (4, -1, 6), (2, -1, 6),
  (3, -2, 0), (4, -1, 6), (2, -1, 6), (4, -2, 6), (4, -1, 3), (2, -1, 6), (4, -2, 6), (3, -1, 6), (2, -1, 1),
  (4, -2, 6), (3, -1, 6), (2, 0, 6), (4, -2, 1), (3, -1, 6), (2, 0, 6), (4, -1, 6), (3, -1, 5), (2, 0, 6),
  (4, -1, 6), (4, -2, 6), (2, 0, 0)]
def twoLC : List Code := [(4, -1, 6), (4, -2, 6), (3, 0, 6), (4, -1, 6)]
def twoL : List Code := twoLA ++ twoLB ++ twoLC
def threeLA : List Code := [(0, 0, 6), (0, -1, 4), (1, -2, 6), (0, 0, 6), (0, -2, 6), (1, -2, 1), (0, 0, 6),
  (0, -2, 6), (1, -1, 6), (0, 0, 6), (0, -2, 0), (1, -1, 6), (0, 0, 6), (1, -2, 6), (1, -1, 6), (0, 0, 4),
  (1, -2, 6), (1, -1, 6), (0, -1, 6), (1, -2, 0), (1, -1, 6), (0, -1, 6), (2, -2, 6), (1, -1, 4), (0, -1, 6),
  (2, -2, 6), (1, -2, 6), (0, -1, 4), (2, -2, 6), (1, -2, 6), (0, -2, 6), (2, -2, 4), (1, -2, 6), (0, -2, 6),
  (2, -3, 6), (1, -2, 6), (0, -2, 5), (2, -3, 6), (1, -2, 6), (1, -3, 6), (2, -3, 1), (1, -2, 6), (1, -3, 6),
  (2, -2, 6), (1, -2, 6), (1, -3, 6), (2, -2, 2), (1, -2, 6), (1, -3, 6), (1, -1, 6), (1, -2, 2), (1, -3, 6),
  (1, -1, 6), (0, -1, 6), (1, -3, 1), (1, -1, 6), (0, -1, 6), (1, -2, 6), (1, -1, 6), (0, -1, 4), (1, -2, 6),
  (1, -1, 6), (0, -2, 6), (1, -2, 2), (1, -1, 6), (0, -2, 6), (0, -1, 6), (1, -1, 4), (0, -2, 6), (0, -1, 6),
  (1, -2, 6), (0, -2, 6), (0, -1, 3), (1, -2, 6), (0, -2, 6), (-1, -1, 6), (1, -2, 6), (0, -2, 1), (-1, -1, 6),
  (1, -2, 6), (0, -1, 6), (-1, -1, 6), (1, -2, 1), (0, -1, 6), (-1, -1, 6), (1, -1, 6), (0, -1, 1),
  (-1, -1, 6), (1, -1, 6), (0, 0, 6), (-1, -1, 6), (1, -1, 6), (0, 0, 3), (-1, -1, 6), (1, -1, 6), (-1, 0, 6),
  (-1, -1, 6), (1, -1, 2), (-1, 0, 6), (-1, -1, 6)]
def threeLB : List Code := [(0, 0, 6), (-1, 0, 6), (-1, -1, 6), (0, 0, 4), (-1, 0, 6), (-1, -1, 6), (0, -1, 6),
  (-1, 0, 6), (-1, -1, 6), (0, -1, 4), (-1, 0, 6), (-1, -1, 6), (0, -2, 6), (-1, 0, 6), (-1, -1, 4),
  (0, -2, 6), (-1, 0, 6), (-1, -2, 6), (0, -2, 1), (-1, 0, 6), (-1, -2, 6), (0, -1, 6), (-1, 0, 6),
  (-1, -2, 0), (0, -1, 6), (-1, 0, 6), (0, -2, 6), (0, -1, 6), (-1, 0, 4), (0, -2, 6), (0, -1, 6), (-1, -1, 6),
  (0, -2, 0), (0, -1, 6), (-1, -1, 6), (1, -2, 6), (0, -1, 4), (-1, -1, 6), (1, -2, 6), (0, -2, 6),
  (-1, -1, 4), (1, -2, 6), (0, -2, 6), (-1, -2, 6), (1, -2, 4), (0, -2, 6), (-1, -2, 6), (1, -3, 6),
  (0, -2, 6), (-1, -2, 5), (1, -3, 6), (0, -2, 6), (0, -3, 6), (1, -3, 1), (0, -2, 6), (0, -3, 6), (1, -2, 6),
  (0, -2, 6), (0, -3, 6), (1, -2, 2), (0, -2, 6), (0, -3, 6), (0, -1, 6), (0, -2, 2), (0, -3, 6), (0, -1, 6),
  (-1, -1, 6), (0, -3, 1), (0, -1, 6), (-1, -1, 6), (0, -2, 6), (0, -1, 6), (-1, -1, 4), (0, -2, 6),
  (0, -1, 6), (-1, -2, 6), (0, -2, 2), (0, -1, 6), (-1, -2, 6), (-1, -1, 6), (0, -1, 4), (-1, -2, 6),
  (-1, -1, 6), (0, -2, 6), (-1, -2, 6), (-1, -1, 3), (0, -2, 6), (-1, -2, 6), (-2, -1, 6), (0, -2, 6),
  (-1, -2, 1), (-2, -1, 6), (0, -2, 6), (-1, -1, 6), (-2, -1, 6), (0, -2, 1), (-1, -1, 6), (-2, -1, 6),
  (0, -1, 6), (-1, -1, 1)]
def threeLC : List Code := [(-2, -1, 6), (0, -1, 6), (-1, 0, 6), (-2, -1, 6), (0, -1, 6), (-1, 0, 3),
  (-2, -1, 6), (0, -1, 6), (-2, 0, 6), (-2, -1, 6), (0, -1, 2), (-2, 0, 6), (-2, -1, 6), (-1, 0, 6),
  (-2, 0, 6), (-2, -1, 6), (-1, 0, 4), (-2, 0, 6), (-2, -1, 6), (-1, -1, 6), (-2, 0, 6), (-2, -1, 6),
  (-1, -1, 4), (-2, 0, 6), (-2, -1, 6), (-1, -2, 6), (-2, 0, 6), (-2, -1, 4), (-1, -2, 6), (-2, 0, 6),
  (-2, -2, 6), (-1, -2, 1), (-2, 0, 6), (-2, -2, 6), (-1, -1, 6), (-2, 0, 6), (-2, -2, 0), (-1, -1, 6),
  (-2, 0, 6), (-1, -2, 6), (-1, -1, 6), (-2, 0, 4), (-1, -2, 6), (-1, -1, 6), (-2, -1, 6), (-1, -2, 0),
  (-1, -1, 6), (-2, -1, 6), (0, -2, 6), (-1, -1, 4), (-2, -1, 6), (0, -2, 6), (-1, -2, 6), (-2, -1, 4),
  (0, -2, 6), (-1, -2, 6), (-2, -2, 6), (0, -2, 4), (-1, -2, 6), (-2, -2, 6), (0, -3, 6), (-1, -2, 6),
  (-2, -2, 5), (0, -3, 6), (-1, -2, 6), (-1, -3, 6), (0, -3, 1), (-1, -2, 6), (-1, -3, 6), (0, -2, 6),
  (-1, -2, 6), (-1, -3, 6), (0, -2, 2), (-1, -2, 6), (-1, -3, 6), (-1, -1, 6), (-1, -2, 2), (-1, -3, 6),
  (-1, -1, 6), (-2, -1, 6), (-1, -3, 1), (-1, -1, 6), (-2, -1, 6), (-1, -2, 6), (-1, -1, 6), (-2, -1, 4),
  (-1, -2, 6), (-1, -1, 6), (-2, -2, 6), (-1, -2, 2), (-1, -1, 6), (-2, -2, 6), (-2, -1, 6), (-1, -1, 4),
  (-2, -2, 6), (-2, -1, 6), (-1, -2, 6), (-2, -2, 6), (-2, -1, 3), (-1, -2, 6)]
def threeLD : List Code := [(-2, -2, 6), (-3, -1, 6), (-1, -2, 6), (-2, -2, 1), (-3, -1, 6), (-1, -2, 6),
  (-2, -1, 6), (-3, -1, 6), (-1, -2, 1), (-2, -1, 6), (-3, -1, 6), (-1, -1, 6), (-2, -1, 1), (-3, -1, 6),
  (-1, -1, 6), (-2, 0, 6), (-3, -1, 6), (-1, -1, 6), (-2, 0, 3), (-3, -1, 6), (-1, -1, 6), (-3, 0, 6),
  (-3, -1, 6), (-1, -1, 2), (-3, 0, 6), (-3, -1, 6), (-2, 0, 6), (-3, 0, 6), (-3, -1, 6), (-2, 0, 4),
  (-3, 0, 6), (-3, -1, 6), (-2, -1, 6), (-3, 0, 6), (-3, -1, 6), (-2, -1, 4), (-3, 0, 6), (-3, -1, 6),
  (-2, -2, 6)]
def threeL : List Code := threeLA ++ threeLB ++ threeLC ++ threeLD

/-- The group on its way up: contracted at `(0,0)`, `(-1,0)`, `(-2,1)`. -/
def upC : Cf := cfg (0, 0, 6) (-1, 0, 6) (-2, 1, 6)
/-- The group on its way down: contracted at `(0,0)`, `(-1,0)`, `(1,-1)`. -/
def dnC : Cf := cfg (0, 0, 6) (-1, 0, 6) (1, -1, 6)

theorem up_chk : chk 0 1 (-9) 9 0 (0, 0, 6) (-1, 0, 6) (-2, 1, 6) upL = true := by decide +kernel
theorem top_chk : chk 0 2 (-9) 2 0 (0, 0, 6) (-1, 0, 6) (-2, 1, 6) topL = true := by decide +kernel
theorem dn_chk : ∀ lo ∈ Finset.Icc (-3 : ℤ) (-2), ∀ hi ∈ Finset.Icc (1 : ℤ) 2,
    chk (-1) 0 lo hi 0 (0, 0, 6) (-1, 0, 6) (1, -1, 6) dnL = true := by decide +kernel
theorem bot_chk : ∀ hi ∈ Finset.Icc (3 : ℤ) 4,
    chk (-1) 2 (-1) hi 0 (0, 0, 6) (-1, 0, 6) (1, -1, 6) botL = true := by decide +kernel
theorem two_chk : chk (-2) 0 (-2) 0 0 (1, -2, 6) (0, 0, 6) (1, -1, 6) twoL = true := by decide +kernel
theorem three_chk : chk (-3) 0 (-3) 0 0 (0, 0, 6) (0, -1, 6) (1, -2, 6) threeL = true := by decide +kernel

theorem up_end : ∀ i, trc 0 (0, 0, 6) (-1, 0, 6) (-2, 1, 6) upL 15 i = shift (0, 1) upC i := by decide +kernel
theorem top_end : ∀ i, trc 0 (0, 0, 6) (-1, 0, 6) (-2, 1, 6) topL 60 i = shift (-1, 1) dnC i := by decide +kernel
theorem dn_end : ∀ i, trc 0 (0, 0, 6) (-1, 0, 6) (1, -1, 6) dnL 12 i = shift (0, -1) dnC i := by decide +kernel
theorem bot_end : ∀ i, trc 0 (0, 0, 6) (-1, 0, 6) (1, -1, 6) botL 39 i = shift (0, 1) upC i := by decide +kernel
theorem two_end : ∀ i, trc 0 (1, -2, 6) (0, 0, 6) (1, -1, 6) twoL 204 i =
    shift (3, 0) (cfg (1, -2, 6) (0, 0, 6) (1, -1, 6)) i := by decide +kernel
theorem three_end : ∀ i, trc 0 (0, 0, 6) (0, -1, 6) (1, -2, 6) threeL 339 i =
    shift (-3, 0) (cfg (0, 0, 6) (0, -1, 6) (1, -2, 6)) i := by decide +kernel

/-! ## The strip -/

/-- The motion of `snake` in the strip of width `W`. -/
abbrev zs (W : ℤ) (c : Cf) (t : ℕ) : Cf := rflow snake (fun _ => 0) (Strip 2 W) c t

theorem strip2 {W : ℤ} {x : Node} : Strip 2 W x ↔ -W ≤ x.2 ∧ x.2 ≤ 0 := by
  show (-W ≤ 0 * x.1 + 1 * x.2 ∧ 0 * x.1 + 1 * x.2 ≤ 0) ↔ _
  omega

/-- The motion in the strip, seen from the node `D`, is the motion in a window. -/
theorem window {W p q lo hi : ℤ} {c : Cf} (D : Node) {n : ℕ}
    (hr : ∀ y, p - 2 ≤ y → y ≤ q + 2 → ((-W ≤ y + D.2 ∧ y + D.2 ≤ 0) ↔ (lo ≤ y ∧ y ≤ hi)))
    (h : ∀ m < n, ∀ i, p ≤ (zc lo hi c m i).head.2 ∧ (zc lo hi c m i).head.2 ≤ q) :
    ∀ m ≤ n, zs W (shift D c) m = shift D (zc lo hi c m) := by
  intro m hm
  have dv : ∀ d : ZMod 6, -1 ≤ (dirVec d).2 ∧ (dirVec d).2 ≤ 1 := by decide
  have h1 : rflow snake (fun _ => 0) (Reg (-W - D.2) (-D.2)) c m = zc lo hi c m := by
    refine agree (fun m hm i d => ?_) m hm
    have h1 : p ≤ (rflow snake (fun _ => 0) (Reg lo hi) c m i).head.2 ∧
        (rflow snake (fun _ => 0) (Reg lo hi) c m i).head.2 ≤ q := h m hm i
    have h2 := dv d
    have key : ∀ y : Node, p - 2 ≤ y.2 → y.2 ≤ q + 2 → (Reg (-W - D.2) (-D.2) y ↔ Reg lo hi y) :=
      fun y a b => Iff.trans (by unfold Reg; omega) (hr y.2 a b)
    refine ⟨key _ ?_ ?_, fun e => ?_⟩
    · simp only [Prod.snd_add]; omega
    · simp only [Prod.snd_add]; omega
    · have h3 := dv e
      exact key _ (by simp only [Prod.snd_add]; omega) (by simp only [Prod.snd_add]; omega)
  rw [← h1]
  exact rflow_move (fun x => by rw [strip2]; unfold Reg; simp only [Prod.snd_add]; omega) c m

/-- One phase of the motion. -/
theorem phase {W p q lo hi : ℤ} {c0 : Cf} {k n : ℕ} {D D' : Node} {a b c : Code} {c' : Cf} {l : List Code}
    (h0 : zs W c0 (3 * k) = shift D (cfg a b c)) (hl : l.length = 3 * n)
    (hr : ∀ y, p - 2 ≤ y → y ≤ q + 2 → ((-W ≤ y + D.2 ∧ y + D.2 ≤ 0) ↔ (lo ≤ y ∧ y ≤ hi)))
    (h : chk p q lo hi 0 a b c l = true) (he : ∀ i, trc 0 a b c l (3 * n) i = shift D' c' i) :
    zs W c0 (3 * (k + n)) = shift (D' + D) c' ∧
      ∀ m ≤ 3 * n, zs W c0 (3 * k + m) = shift D (trc 0 a b c l m) := by
  obtain ⟨h1, h2⟩ := chk_sound (c0 := cfg a b c) l 0 a b c 0 (by omega) rfl rfl h
  simp only [Nat.zero_add] at h1
  rw [hl] at h1 h2
  have h3 : ∀ m ≤ 3 * n, zs W c0 (3 * k + m) = shift D (trc 0 a b c l m) := fun m hm => by
    show rflow _ _ _ _ _ = _
    rw [rflow_add]
    refine (congrArg (fun c => zs W c m) h0).trans ?_
    rw [← h1 m hm]
    exact window D hr (fun m hm => by rw [h1 m hm.le]; exact h2 m hm) m hm
  refine ⟨?_, h3⟩
  rw [mul_add, h3 _ le_rfl, show trc 0 a b c l (3 * n) = shift D' c' from funext he, shift_shift]

/-- The start for the widths from 4 on: the group is on its way up, two rows above the lower side. -/
def startW (W : ℤ) : Fin 3 → Node := ![(0, 2 - W), (-1, 2 - W), (-2, 3 - W)]

theorem startW_con (W : ℤ) : con (startW W) = shift (0, 2 - W) upC := by
  funext i
  fin_cases i
  all_goals simp [con, startW, upC, cfg, dec, shift, shS]
  all_goals ring

theorem up_phase (w k : ℕ) (hk : k ≤ w) :
    zs (w + 4) (con (startW (w + 4))) (3 * (5 * k)) = shift (0, -2 - w + k) upC := by
  induction k with
  | zero =>
    show con _ = _
    rw [startW_con]; congr 1
    exact Prod.ext rfl (by simp only []; push_cast; ring)
  | succ k ih =>
    have h := (phase (n := 5) (ih (by omega)) rfl (fun y a b => by simp only []; omega) up_chk up_end).1
    rw [mul_add, mul_one, h]
    congr 1
    exact Prod.ext rfl (by simp only [Prod.snd_add]; push_cast; ring)

/-- The turn at the upper side. -/
theorem top_phase (w : ℕ) :
    zs (w + 4) (con (startW (w + 4))) (3 * (5 * w + 20)) = shift (-1, -1) dnC ∧
    ∀ m ≤ 60, zs (w + 4) (con (startW (w + 4))) (3 * (5 * w) + m) =
      shift (0, -2) (trc 0 (0, 0, 6) (-1, 0, 6) (-2, 1, 6) topL m) := by
  have h0 := up_phase w w le_rfl
  rw [show (-2 - w + w : ℤ) = -2 by ring] at h0
  exact phase (n := 20) h0 rfl (fun y a b => by simp only []; omega) top_chk top_end

theorem down_phase (w k : ℕ) (hk : k ≤ w + 2) :
    zs (w + 4) (con (startW (w + 4))) (3 * (5 * w + 20 + 4 * k)) = shift (-1, -1 - k) dnC := by
  induction k with
  | zero =>
    rw [mul_zero, add_zero, (top_phase w).1]
    congr 1
  | succ k ih =>
    have h := (phase (n := 4) (lo := max (-w - 3 + k) (-3)) (hi := min (1 + k) 2) (ih (by omega)) rfl
      (fun y a b => by simp only []; omega)
      (dn_chk _ (Finset.mem_Icc.2 (by omega)) _ (Finset.mem_Icc.2 (by omega))) dn_end).1
    rw [show 5 * w + 20 + 4 * (k + 1) = 5 * w + 20 + 4 * k + 4 by ring, h]
    congr 1
    exact Prod.ext rfl (by simp only [Prod.snd_add]; push_cast; ring)

/-- The period: `27 W + 15` turns. -/
theorem round (w : ℕ) :
    zs (w + 4) (con (startW (w + 4))) (3 * (9 * w + 41)) = shift (-1, 0) (con (startW (w + 4))) := by
  have h := (phase (n := 13) (lo := -1) (hi := min (w + 3) 4) (down_phase w (w + 2) le_rfl) rfl
    (fun y a b => by simp only []; push_cast; omega)
    (bot_chk _ (Finset.mem_Icc.2 (by omega))) bot_end).1
  rw [show 9 * w + 41 = 5 * w + 20 + 4 * (w + 2) + 13 by ring, h, startW_con, shift_shift]
  congr 1
  exact Prod.ext rfl (by simp only [Prod.snd_add]; push_cast; ring)

/-! ## Every node is entered -/

theorem per {W : ℤ} {c : Cf} {Q : ℕ} {e : ℤ} (h : zs W c (3 * Q) = shift (e, 0) c) (n : ℕ) :
    zs W c (0 + 3 * Q + n) = shift (e, 0) (zs W c (0 + n)) := by
  show rflow _ _ _ _ _ = _
  rw [zero_add, zero_add, rflow_add]
  exact (congrArg (fun c => zs W c n) h).trans (rflow_shift (fun x => by rw [strip2, strip2]; simp) c n)

/-- A visited node, moved on by a multiple of the step, is entered. -/
theorem enter {W : ℤ} {c : Cf} {Q : ℕ} {e : ℤ} (h : zs W c (3 * Q) = shift (e, 0) c) {x : Node}
    (hv : ∃ t i, (zs W c t i).head.2 = x.2 ∧ ∃ a : ℕ, x.1 = (zs W c t i).head.1 + a * e) :
    ∃ t i, (zs W c t i).head = x := by
  obtain ⟨t, i, h2, a, h1⟩ := hv
  refine ⟨0 + a * (3 * Q) + t, i, ?_⟩
  rw [iterS (F := zs W c) (per h) a t]
  show (zs W c (0 + t) i).head + a • ((e, 0) : Node) = x
  rw [zero_add]
  refine Prod.ext ?_ ?_
  · simp [h1]
  · simp [h2]

theorem sweep_all {W : ℤ} {c : Cf} {Q : ℕ} {e : ℤ} (hQ : 0 < Q) (h : zs W c (3 * Q) = shift (e, 0) c)
    (K : Fin 3 → ZMod 6) : Sweep snake K (Strip 2 W) c (e, 0) := by
  refine sweep_of_eq (a := 0) (fun x => by rw [strip2, strip2]; simp) hQ ?_
  rw [rflow_free K (fun _ => 0), rflow_free K (fun _ => 0)]
  exact h

/-- Three nodes in a path are a start. -/
theorem start_path {s : Fin 3 → Node} {a b c : Fin 3} (hc : ∀ i, i = a ∨ i = b ∨ i = c)
    (h1 : ∃ d, s a = s b + dirVec d) (h2 : ∃ d, s c = s b + dirVec d) (h3 : ∀ d, s c ≠ s a + dirVec d)
    (h4 : s a ≠ s c) (hac : a ≠ c) : Start s := by
  have a1 : lattice.Adj (s b) (s a) := h1
  have a2 : lattice.Adj (s b) (s c) := h2
  have a0 : (induced (Set.range s)).Adj ⟨_, ⟨b, rfl⟩⟩ ⟨_, ⟨a, rfl⟩⟩ := a1
  have a3 : (induced (Set.range s)).Adj ⟨_, ⟨b, rfl⟩⟩ ⟨_, ⟨c, rfl⟩⟩ := a2
  refine ⟨fun i j h => ?_, SimpleGraph.connected_iff_exists_forall_reachable _ |>.2 ⟨⟨_, ⟨b, rfl⟩⟩, ?_⟩,
    fun h => ?_⟩
  · rcases hc i with rfl | rfl | rfl <;> rcases hc j with rfl | rfl | rfl <;>
      first
        | rfl
        | exact absurd h a1.ne | exact absurd h a1.ne' | exact absurd h a2.ne | exact absurd h a2.ne'
        | exact absurd h h4 | exact absurd h.symm h4
  · rintro ⟨_, ⟨i, rfl⟩⟩
    rcases hc i with rfl | rfl | rfl
    · exact a0.reachable
    · exact SimpleGraph.Reachable.refl _
    · exact a3.reachable
  · obtain ⟨d, hd⟩ := h a c hac
    exact h3 d hd

theorem startW_start (W : ℤ) : Start (startW W) := by
  refine start_path (a := 0) (b := 1) (c := 2) (by decide) ⟨0, ?_⟩ ⟨2, ?_⟩ (fun d h => ?_) (fun h => ?_) (by decide)
  · simp [startW, dirVec]
  · simp [startW, dirVec]; ring
  · have h1 := congrArg Prod.fst h
    have h3 : ∀ d : ZMod 6, -1 ≤ (dirVec d).1 := by decide
    have := h3 d
    simp [startW] at h1
    omega
  · have h1 := congrArg Prod.fst h
    simp [startW] at h1

/-- Every row is visited near the start. -/
theorem rows (w : ℕ) (y : ℤ) (h1 : -(w + 4 : ℤ) ≤ y) (h2 : y ≤ 0) :
    ∃ t i, (zs (w + 4) (con (startW (w + 4))) t i).head.2 = y ∧
      -1 ≤ (zs (w + 4) (con (startW (w + 4))) t i).head.1 ∧ (zs (w + 4) (con (startW (w + 4))) t i).head.1 ≤ 0 := by
  have hd := down_phase w (w + 2) le_rfl
  have ht := top_phase w
  by_cases a : y ≤ -2 ∧ -2 - w ≤ y
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, y = -2 - w + k := ⟨(y + 2 + w).toNat, by omega⟩
    refine ⟨3 * (5 * k), 0, ?_⟩
    rw [up_phase w k (by omega)]
    simp [shift, shS, upC, cfg, dec, hk]
  · obtain rfl | rfl | rfl | rfl : y = 0 ∨ y = -1 ∨ y = -w - 3 ∨ y = -w - 4 := by omega
    · refine ⟨3 * (5 * w) + 14, 1, ?_⟩
      rw [ht.2 14 (by omega)]
      have e : (trc 0 (0, 0, 6) (-1, 0, 6) (-2, 1, 6) topL 14 1).head = (-1, 2) := by decide +kernel
      simp [shift, shS, e]
    · refine ⟨3 * (5 * w + 20), 0, ?_⟩
      rw [ht.1]
      simp [shift, shS, dnC, cfg, dec]
    · refine ⟨3 * (5 * w + 20 + 4 * (w + 2)), 0, ?_⟩
      rw [hd]
      simp [shift, shS, dnC, cfg, dec]; ring
    · refine ⟨3 * (5 * w + 20 + 4 * (w + 2)), 2, ?_⟩
      rw [hd]
      simp [shift, shS, dnC, cfg, dec]; ring

theorem two_rows : ∀ y ∈ Finset.Icc (-2 : ℤ) 0, ∀ r ∈ Finset.Icc (0 : ℤ) 2, ∃ n ∈ twoL,
    n.2.1 = y ∧ n.1 % 3 = r ∧ n.1 ≤ 4 := by decide +kernel
theorem three_rows : ∀ y ∈ Finset.Icc (-3 : ℤ) 0, ∀ r ∈ Finset.Icc (0 : ℤ) 2, ∃ n ∈ threeL,
    n.2.1 = y ∧ n.1 % 3 = r ∧ -4 ≤ n.1 := by decide +kernel

/-- The motion in a strip that is itself the window. -/
theorem whole {W p q : ℤ} {a b c : Code} {l : List Code} (h : chk p q (-W) 0 0 a b c l = true) :
    ∀ m ≤ l.length, zs W (cfg a b c) m = trc 0 a b c l m := by
  intro m hm
  have h1 := (chk_sound (c0 := cfg a b c) l 0 a b c 0 (by omega) rfl rfl h).1 m hm
  rw [Nat.zero_add] at h1
  rw [← h1]
  have h2 := rflow_move (rule := snake) (K := fun _ => 0) (H := Reg (-W) 0) (H' := Strip 2 W) (D := 0)
    (fun x => by rw [add_zero, strip2]; exact Iff.rfl) (cfg a b c) m
  rw [shift_zero, shift_zero] at h2
  exact h2

end OneColourSmallStep

/-! ## The results -/

open OneColourSmallStep OneColourProximity OneColourSide in
/-- **For the rule `snake` the rotations do not matter**: in every region, from every configuration, the motion in the
round robin is the same for all choices of the three rotations. -/
theorem oneColourSmallStep_rotations (H : Node → Prop) [DecidablePred H] (K K' : Fin 3 → ZMod 6) (c : Cf) (t : ℕ) :
    rflow snake K H c t = rflow snake K' H c t := rflow_free K K' c t

open OneColourSmallStep OneColourSweep OneColourReturn OneColourMotions OneColourProximity OneColourSide Fresh in
/-- **Step 1 for every width `W ≥ 4` and all rotations.** One rule, `snake`, has one colour, and its lone particles
stay. In the strip of width `W` between side `2` and side `5`, from the start `startW W`, for every choice of the
three rotations: the group sweeps with the step `(-1, 0)`; this is the least step; and every node `x` of the strip
with `x.1 ≤ -1` is entered. We do not say that `snake` is a solver. -/
theorem oneColourSmallStep_step_one {W : ℤ} (hW : 4 ≤ W) : LoneStays snake ∧
    Start (startW W) ∧ (∀ i, Strip 2 W (startW W i)) ∧ ∀ K : Fin 3 → ZMod 6,
      Least snake K (Strip 2 W) (con (startW W)) (-1, 0) ∧
      ∀ x, Strip 2 W x → x.1 ≤ -1 → ∃ t i, (rflow snake K (Strip 2 W) (con (startW W)) t i).head = x := by
  obtain ⟨w, rfl⟩ : ∃ w : ℕ, W = w + 4 := ⟨(W - 4).toNat, by omega⟩
  refine ⟨snake_lone, startW_start _, fun i => ?_, fun K => ?_⟩
  · rw [strip2]
    fin_cases i <;> simp [startW] <;> omega
  have hs := sweep_all (by omega) (round w) K
  refine ⟨?_, fun x hx h1 => ?_⟩
  · obtain ⟨E, hE⟩ := least hs
    obtain ⟨a, ha, h⟩ := hE.2 _ hs
    have h1 : (-1 : ℤ) = a * E.1 := by simpa using congrArg Prod.fst h
    have h2 : a = 1 := by
      have : (a : ℤ) ∣ 1 := ⟨-E.1, by rw [mul_neg, ← h1]; norm_num⟩
      exact_mod_cast Int.eq_one_of_dvd_one (by positivity) this
    rw [h2, one_smul] at h
    rw [h]; exact hE
  · rw [strip2] at hx
    obtain ⟨t, i, a1, a2, a3⟩ := rows w x.2 hx.1 hx.2
    obtain ⟨t, i, h⟩ := enter (round w) (x := x) ⟨t, i, a1, (((zs (w + 4) (con (startW (w + 4))) t i).head.1) - x.1).toNat,
      by omega⟩
    exact ⟨t, i, by rw [rflow_free K (fun _ => 0)]; exact h⟩

open OneColourSmallStep OneColourSweep OneColourReturn OneColourMotions OneColourProximity OneColourSide Fresh in
/-- **One rule sweeps the strips of every width `W ≥ 2`, for all rotations, and enters every node ahead.** The
rule `snake` has one colour, and its lone particles stay. For every `W ≥ 2` there are a start in the strip between
side `2` and side `5` and a step `(e, 0)` with `e = -1`, `3` or `-3`, such that for every choice of the three
rotations the group sweeps with `(e, 0)` and enters every node `x` of the strip with `12 ≤ e x.1`. So unequal
rotations do not exclude a sweep that misses nothing ahead, for any width. We do not say that `snake` is a solver. -/
theorem oneColourSmallStep_sweeps : LoneStays snake ∧ ∀ W : ℤ, 2 ≤ W →
    ∃ s, Start s ∧ (∀ i, Strip 2 W (s i)) ∧ ∃ e : ℤ, (e = -1 ∨ e = 3 ∨ e = -3) ∧ ∀ K : Fin 3 → ZMod 6,
      Sweep snake K (Strip 2 W) (con s) (e, 0) ∧
      ∀ x, Strip 2 W x → 12 ≤ e * x.1 → ∃ t i, (rflow snake K (Strip 2 W) (con s) t i).head = x := by
  refine ⟨snake_lone, fun W hW => ?_⟩
  by_cases h4 : 4 ≤ W
  · obtain ⟨-, h1, h2, h3⟩ := oneColourSmallStep_step_one h4
    exact ⟨_, h1, h2, -1, Or.inl rfl, fun K => ⟨(h3 K).1.1, fun x hx h => (h3 K).2 x hx (by omega)⟩⟩
  obtain rfl | rfl : W = 2 ∨ W = 3 := by omega
  · have hc : con ![(1, -2), (0, 0), (1, -1)] = cfg (1, -2, 6) (0, 0, 6) (1, -1, 6) := by
      funext i; fin_cases i <;> rfl
    have hl : twoL.length = 204 := by decide +kernel
    have hw := whole (W := 2) two_chk
    rw [hl] at hw
    have hp : zs 2 (cfg (1, -2, 6) (0, 0, 6) (1, -1, 6)) (3 * 68) = shift (3, 0) (cfg (1, -2, 6) (0, 0, 6) (1, -1, 6)) :=
      (hw 204 le_rfl).trans (funext two_end)
    refine ⟨_, start_path (s := ![(1, -2), (0, 0), (1, -1)]) (a := 0) (b := 2) (c := 1) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), by simp only [strip2]; decide, 3, Or.inr (Or.inl rfl), fun K => ?_⟩
    rw [hc]
    refine ⟨sweep_all (by omega) hp K, fun x hx h => ?_⟩
    rw [strip2] at hx
    obtain ⟨n, hn, a1, a2, a3⟩ := two_rows x.2 (Finset.mem_Icc.2 hx) (x.1 % 3) (Finset.mem_Icc.2 (by omega))
    obtain ⟨m, hm, i, hi⟩ := trc_mem twoL 0 (1, -2, 6) (0, 0, 6) (1, -1, 6) n (by omega) hn
    rw [← hw m (hl ▸ hm)] at hi
    obtain ⟨t, i, h⟩ := enter hp (x := x) ⟨m, i, by rw [hi]; exact a1, ((x.1 - n.1) / 3).toNat, by rw [hi]; simp only []; omega⟩
    exact ⟨t, i, by rw [rflow_free K (fun _ => 0)]; exact h⟩
  · have hc : con ![(0, 0), (0, -1), (1, -2)] = cfg (0, 0, 6) (0, -1, 6) (1, -2, 6) := by
      funext i; fin_cases i <;> rfl
    have hl : threeL.length = 339 := by decide +kernel
    have hw := whole (W := 3) three_chk
    rw [hl] at hw
    have hp : zs 3 (cfg (0, 0, 6) (0, -1, 6) (1, -2, 6)) (3 * 113) = shift (-3, 0) (cfg (0, 0, 6) (0, -1, 6) (1, -2, 6)) :=
      (hw 339 le_rfl).trans (funext three_end)
    refine ⟨_, start_path (s := ![(0, 0), (0, -1), (1, -2)]) (a := 0) (b := 1) (c := 2) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide), by simp only [strip2]; decide, -3, Or.inr (Or.inr rfl), fun K => ?_⟩
    rw [hc]
    refine ⟨sweep_all (by omega) hp K, fun x hx h => ?_⟩
    rw [strip2] at hx
    obtain ⟨n, hn, a1, a2, a3⟩ := three_rows x.2 (Finset.mem_Icc.2 hx) (x.1 % 3) (Finset.mem_Icc.2 (by omega))
    obtain ⟨m, hm, i, hi⟩ := trc_mem threeL 0 (0, 0, 6) (0, -1, 6) (1, -2, 6) n (by omega) hn
    rw [← hw m (hl ▸ hm)] at hi
    obtain ⟨t, i, h⟩ := enter hp (x := x) ⟨m, i, by rw [hi]; exact a1, ((n.1 - x.1) / 3).toNat, by rw [hi]; simp only []; omega⟩
    exact ⟨t, i, by rw [rflow_free K (fun _ => 0)]; exact h⟩

end MobilityMatters.Survey.BlackHoleSearchAmoebots

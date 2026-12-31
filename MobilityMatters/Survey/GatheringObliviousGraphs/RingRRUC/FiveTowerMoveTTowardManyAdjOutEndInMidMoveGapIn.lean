module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Emmovemod

@[expose] public section

/-!
# The 5-ring tower start, pair robots toward, hole-neighbours step out, ends step in, middle moves: case GapIn (a robot two steps from its only partner always steps in between)

Piece of hub task 2822 (`RingRRUC.fiveTower_moveT_towardManyAdjOutEndInMidMove`, via 2434, 1540, 1436, 1403, 1375, [Navarra2025Oblivious] Theorem III.3, p.5).  Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two on `0`, at least one on `1`, at least two on `3`, any team.  No multiplicity detection, sequential round-robin scheduler (ONE fixed cyclic order for the whole run, orientation free per activation).  Known rule values: `V1 = {0,1,3}` fwd, `V2 = {0,2,4}` bwd, `V3 = {0,2,3}` moves, `M1 = {0,2,3,4}` bwd, `M4 = {0,1,2,3}` fwd, far robots never step toward the hole (`M2 = {0,1,3,4}` ≠ fwd, `M3 = {0,1,2,4}` ≠ bwd), ends of three consecutive step in (`{0,1,2}` fwd, `{0,3,4}` bwd), the middle robot of three consecutive moves (`{0,1,4}` ≠ stay).

Case GapIn: the two-node distance-two views both step in between (`{0,2}` fwd and `{0,3}` bwd).  The complementary case (the robot can stay or step away) is `fiveTower_moveT_towardManyAdjOutEndInMidMoveGapFree` in the parent's file (sorted order, PROVED).

Exhaustive search (`ownscratch/lane3/t2822/s2.py`, `s3.py`; rule search as `ownscratch/lane3/s1403/tree.py`): WITHOUT the two-adjacent views `{0,1}`/`{0,4}` and the full view, runs exist for `(a,b,c)` = (3,1,2) `010303`, (2,2,2) `010133`, (3,1,3) `0103033`, (2,2,3) `0101333`, (3,2,2) `0010133`, (4,1,2) `0010303` (counts on `0,1,3`); for `a = 2, b = 1` ((2,1,2), (2,1,3), (2,1,4)) NO order works without them, but with every value of `{0,1}`, `{0,4}` and the full view a run exists (checked for k ≤ 7).  Split further by start pattern (`a = 2 ∧ b = 1` against the rest) and by the two-adjacent views, with an explicit adversary per case.

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, case lemma | `fiveTower_moveT_towardManyAdjOutEndInMidMoveGapIn` | PROVED |

Proof (hub task 2886).  One adversary for every team, with no further split.  The robots
are activated in five consecutive groups: `a₀` (one robot on `0`), every robot on `1`, the
other robots on `0`, `c₀` (one robot on `3`), the other robots on `3`.  Every robot of a
group makes the same move, and each move is checked both for the group's first robot and
for the later ones (`ginChecked`, by `decide`), so the run is valid for every group size.
Per round the groups stand on `(0,1,0,3,3)`, `(1,0,1,4,4)`, `(0,1,0,0,0)`, and then, by the
move `v` of the two-adjacent view `{0,1}` (the only rule value that is not given): `v = stay`,
everybody stays on `{0,1}`; `v = fwd`, the run alternates with `(1,0,1,1,1)`; `v = bwd`, it
alternates with `(4,0,1,1,4)`.  Views used: `V1`, `V2`, `M1`, `M4`, `V3` and the middle view
(both sides), the end views, the distance-two views (`GapIn`) and `{0,1}`.  `M2`, `M3`, `{0,4}`
and the full view are not used.  The group machinery (`ginSplice`, `ginWholeRun`,
`ginRealize`) is the parent file's `emMove` helpers, generalised from three groups to `m`.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- A rule for the 5-ring, seen only through its views: given a view function from `ZMod 5` to `ℕ`, it returns the `Move` to make. It is the local form of `alg.move 5` used throughout this file. -/
abbrev GinRule := (ZMod 5 → ℕ) → Move

/-- The occupied nodes of the configuration `c`: the image of `c` under `Finset.univ`. It records which nodes of `ZMod 5` hold at least one robot, and forgets multiplicities. -/
def ginOcc {k : ℕ} (c : Fin k → ZMod 5) : Finset (ZMod 5) :=
  Finset.univ.image c

/-- Membership in `ginOcc c` is exactly occupancy by some robot: `x ∈ ginOcc c` holds if and only if there is an index `i` with `c i = x`. -/
private theorem ginMem {k : ℕ} {c : Fin k → ZMod 5} {x : ZMod 5} :
    x ∈ ginOcc c ↔ ∃ i, c i = x := by
  simp [ginOcc]

/-- The view of a robot at `x`, with orientation `o`, of the occupied set `s`: at offset `z` it is `1` when `x + sign o * z ∈ s` and `0` otherwise. This is the no-multiplicity view, so only occupancy is visible. -/
def ginView (s : Finset (ZMod 5)) (x : ZMod 5) (o : Bool) :
    ZMod 5 → ℕ :=
  fun z => if x + sign o * z ∈ s then 1 else 0

/-- `ginCan r s x y` says that rule `r`, seeing the occupied set `s` from `x` in some orientation `o`, can move the robot at `x` to `y`: `x + sign o * (r (ginView s x o)).delta = y`. The orientation is existentially quantified, so the robot's orientation is free. -/
def ginCan (r : GinRule) (s : Finset (ZMod 5)) (x y : ZMod 5) : Prop :=
  ∃ o : Bool, x + sign o * (r (ginView s x o)).delta = y

/-- The engine's view with no multiplicity detection, `view .none c x o`, agrees with `ginView (ginOcc c) x o`: at each offset it counts `1` when the target node is occupied by `c` and `0` otherwise. -/
private theorem ginEngineView {k : ℕ} (c : Fin k → ZMod 5) (x : ZMod 5)
    (o : Bool) : view .none c x o = ginView (ginOcc c) x o := by
  funext z
  let y := x + sign o * z
  let s := Finset.univ.filter (fun j => c j = y)
  have he : s.Nonempty ↔ y ∈ ginOcc c := by
    simp [s, Finset.Nonempty, ginMem]
  change min s.card 1 = if y ∈ ginOcc c then 1 else 0
  by_cases h : y ∈ ginOcc c
  · rw [ite_eq_left h, min_eq_right (Finset.card_pos.mpr (he.mpr h))]
  · rw [ite_eq_right h, Finset.not_nonempty_iff_eq_empty.mp (mt he.mp h)]
    simp

/-- Every labelling `l : Fin k → Fin m` admits a permutation `π` of `Fin k` that makes `l ∘ π` monotone. Thus the robots can be reindexed so their group labels appear in nondecreasing order, which is what the spliced runs require. -/
private theorem ginGroupOrder {k m : ℕ} (l : Fin k → Fin m) :
    ∃ π : Equiv.Perm (Fin k), Monotone (l ∘ π) := by
  classical
  let key (i : Fin k) := k * (l i).val + i.val
  have hlt {i j : Fin k} (h : l i < l j) : key i < key j := by
    have hmul := Nat.mul_le_mul_left k
      (show (l i).val + 1 ≤ (l j).val from h)
    rw [Nat.mul_add, Nat.mul_one] at hmul
    dsimp [key]
    have hi := i.isLt
    omega
  have hinj : Function.Injective key := by
    intro i j h
    have hl : l i = l j :=
      le_antisymm (le_of_not_gt fun hh => (ne_of_lt (hlt hh)) h.symm)
        (le_of_not_gt fun hh => (ne_of_lt (hlt hh)) h)
    apply Fin.ext
    simpa [key, hl] using h
  let emb : Fin k ↪ ℕ := ⟨key, hinj⟩
  let s := Finset.univ.map emb
  have hs : s.card = k := by simp [s]
  let e : Fin k ≃ ↥s := Equiv.ofBijective
    (fun i => ⟨key i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩) (by
      constructor
      · intro i j h
        exact hinj (congrArg Subtype.val h)
      · intro y
        obtain ⟨i, _, hi⟩ := Finset.mem_map.mp y.property
        exact ⟨i, Subtype.ext hi⟩)
  let o := s.orderIsoOfFin hs
  let π := o.toEquiv.trans e.symm
  have he (i : Fin k) : key (π i) = (o i).val :=
    congrArg Subtype.val (e.apply_symm_apply (o i))
  refine ⟨π, ?_⟩
  intro i j hij
  apply le_of_not_gt
  intro hji
  have hk := hlt (i := π j) (j := π i) hji
  rw [he, he] at hk
  exact (not_lt_of_ge (o.monotone hij)) hk

/-- The intermediate configuration after the first `n` robots have moved: robot `j` stands at `q (l j)` when `j.val < n` and at `p (l j)` otherwise. Here `l` assigns each robot its group, and `p` and `q` are the before- and after-positions of each group. -/
def ginSplice {k m : ℕ} (l : Fin k → Fin m) (p q : Fin m → ZMod 5)
    (n : ℕ) (j : Fin k) : ZMod 5 :=
  if j.val < n then q (l j) else p (l j)

/-- The occupied set obtained by splicing `p` and `q` at group `i`: groups before `i` contribute `q j`, groups at or after `i` contribute `p j`, and when `b` is true the target `q i` of group `i` itself is also included. This is the group-level analogue of `ginSplice`. -/
def ginBoard {m : ℕ} (p q : Fin m → ZMod 5) (i : Fin m) (b : Bool) :
    Finset (ZMod 5) :=
  (Finset.univ.image fun j => if j < i then q j else p j) ∪
    (if b then {q i} else ∅)

/-- When `l` is monotone and surjective and `b` records exactly whether some earlier robot `j` with `j.val < i.val` has the same label as `i` (`hb`), the occupied set of the spliced configuration at `i.val` equals the board `ginBoard p q (l i) b`. Monotonicity makes earlier robots lie in groups at most `l i`, and surjectivity supplies a robot for every group. -/
private theorem ginSpliceBoard {k m : ℕ} {l : Fin k → Fin m}
    (hl : Monotone l) (hs : Function.Surjective l) (p q : Fin m → ZMod 5)
    (i : Fin k) (b : Bool)
    (hb : b = true ↔ ∃ j : Fin k, j.val < i.val ∧ l j = l i) :
    ginOcc (ginSplice l p q i.val) = ginBoard p q (l i) b := by
  ext x
  simp only [ginMem, ginBoard, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩
    by_cases hji : j.val < i.val
    · have hle : l j ≤ l i := hl (le_of_lt hji)
      rcases lt_or_eq_of_le hle with hlt | he
      · exact Or.inl ⟨l j, by simpa [ginSplice, hji, hlt] using hj⟩
      · have ht := hb.mpr ⟨j, hji, he⟩
        exact Or.inr (by simpa [ht, ginSplice, hji, he] using hj.symm)
    · have hn : ¬ l j < l i := not_lt_of_ge (hl (Nat.le_of_not_gt hji))
      exact Or.inl ⟨l j, by simpa [ginSplice, hji, hn] using hj⟩
  · rintro (⟨v, hv⟩ | hx)
    · obtain ⟨j, rfl⟩ := hs v
      rcases lt_trichotomy (l j) (l i) with hlt | he | hgt
      · have hji : j.val < i.val :=
          lt_of_not_ge fun h => (not_lt_of_ge (hl h)) hlt
        exact ⟨j, by simpa [ginSplice, hji, hlt] using hv⟩
      · exact ⟨i, by simpa [ginSplice, he] using hv⟩
      · have hji : ¬ j.val < i.val :=
          fun h => (not_lt_of_ge (hl (le_of_lt h))) hgt
        exact ⟨j, by simpa [ginSplice, hji, not_lt_of_ge hgt.le] using hv⟩
    · cases b with
      | false => simp at hx
      | true =>
        obtain ⟨j, hj, he⟩ := hb.mp rfl
        have hh : x = q (l i) := by simpa using hx
        exact ⟨j, by simpa [ginSplice, hj, he] using hh.symm⟩

/-- One activation step of rule `r` from configuration `c` to configuration `d`, activating robot `i`: the move from `c i` to `d i` is permitted by `ginCan r (ginOcc c)`, and every other robot `j ≠ i` stays put (`d j = c j`). -/
def ginStep {k : ℕ} (r : GinRule) (i : Fin k)
    (c d : Fin k → ZMod 5) : Prop :=
  ginCan r (ginOcc c) (c i) (d i) ∧ ∀ j, j ≠ i → d j = c j

/-- A permitted group move yields a spliced step: if `r` can move group `l i` from `p (l i)` to `q (l i)` in the configuration spliced at `i.val` (`h`), then the spliced configuration at `i.val` steps by `ginStep r i` to the one spliced at `i.val + 1`. Only robot `i` crosses from `p` to `q`; all other robots keep the same splice status. -/
private theorem ginSpliceStep {k m : ℕ} {r : GinRule} {l : Fin k → Fin m}
    {p q : Fin m → ZMod 5} {i : Fin k}
    (h : ginCan r (ginOcc (ginSplice l p q i.val)) (p (l i)) (q (l i))) :
    ginStep r i (ginSplice l p q i.val) (ginSplice l p q (i.val + 1)) := by
  refine ⟨by simpa [ginSplice] using h, ?_⟩
  intro j hj
  have hv : j.val ≠ i.val := fun he => hj (Fin.ext he)
  have hi : j.val < i.val + 1 ↔ j.val < i.val := by omega
  simp [ginSplice, hi]

def ginIndex {k : ℕ} (hk : 0 < k) (t : ℕ) : Fin k :=
  ⟨t % k, Nat.mod_lt t hk⟩

private theorem ginMod {k : ℕ} (hk : 0 < k) (t : ℕ) :
    ((t + 1) % k = 0 ∧ t % k + 1 = k) ∨
      ((t + 1) % k = t % k + 1 ∧ t % k + 1 < k) := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Emmovemod.succ_mod_cases hk t

def ginEpoch (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | t + 1 => ginEpoch k t + if t % k + 1 = k then 1 else 0

def ginGood {k m : ℕ} (r : GinRule) (l : Fin k → Fin m)
    (p q : Fin m → ZMod 5) : Prop :=
  ∀ i : Fin k, let s := ginOcc (ginSplice l p q i.val)
    2 ≤ s.card ∧ ginCan r s (p (l i)) (q (l i))

private theorem ginWholeRun {k m : ℕ} (hk : 0 < k) {r : GinRule}
    {l : Fin k → Fin m} (p : ℕ → Fin m → ZMod 5)
    (hp : ∀ n, ginGood r l (p n) (p (n + 1))) :
    ∃ c : ℕ → Fin k → ZMod 5, c 0 = p 0 ∘ l ∧
      (∀ t, ginStep r (ginIndex hk t) (c t) (c (t + 1))) ∧
      (∀ t, 2 ≤ (ginOcc (c t)).card) := by
  let c (t : ℕ) := ginSplice l (p (ginEpoch k t))
    (p (ginEpoch k t + 1)) (t % k)
  refine ⟨c, by funext j; simp [c, ginEpoch, ginSplice], ?_, ?_⟩
  · intro t
    let n := ginEpoch k t
    let i := ginIndex hk t
    have hn : c (t + 1) = ginSplice l (p n) (p (n + 1)) (t % k + 1) := by
      rcases ginMod hk t with ⟨ht, he⟩ | ⟨ht, hlt⟩
      · funext j
        simp [c, n, ginEpoch, ht, he, ginSplice, j.isLt]
      · simp [c, n, ginEpoch, ht, ne_of_lt hlt]
    rw [hn]
    exact ginSpliceStep (i := i) (hp n i).2
  · intro t
    exact (hp (ginEpoch k t) (ginIndex hk t)).1

private theorem ginRealize (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (h5n : 3 ≤ 5) (start : (k : ℕ) → Fin k → ZMod 5)
    (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots))
    (c : ℕ → Fin alg.robots → ZMod 5)
    (hinit : ∀ j, c 0 j = start alg.robots (π j))
    (hstep : ∀ t, ginStep (alg.move 5) (ginIndex hk t) (c t) (c (t + 1)))
    (hsafe : ∀ T, ∃ t ≥ T, 2 ≤ (ginOcc (c t)).card) :
    ∃ e : Execution axes ⟨5, h5n, start⟩ alg, ¬ Gathers e.pos := by
  classical
  let pos (t : ℕ) (j : Fin alg.robots) := c t (π.symm j)
  let active : MobilityMatters.Schedule.RoundSchedule (Fin alg.robots) :=
    fun t => {π (ginIndex hk t)}
  let ori (t : ℕ) : Bool := Classical.choose (hstep t).1
  have hpos (t : ℕ) : ginOcc (pos t) = ginOcc (c t) := by
    ext x
    simp only [ginMem]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨π.symm j, hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨π j, by simpa [pos] using hj⟩
  have hsched : axes.scheduler.allows axes.order active := by
    rw [hs, ho]
    refine ⟨⟨fun t => ⟨π (ginIndex hk t), rfl⟩, ?_⟩, ⟨π, ?_⟩⟩
    · intro j t
      let u := t * alg.robots + (π.symm j).val
      have hmul := Nat.mul_le_mul_left t (show 1 ≤ alg.robots from hk)
      rw [Nat.mul_one] at hmul
      have hle : t ≤ u := by dsimp [u]; omega
      have hu : ginIndex hk u = π.symm j := by
        apply Fin.ext
        simp [ginIndex, u, Nat.add_mod, Nat.mod_eq_of_lt (π.symm j).isLt]
      exact ⟨u, hle, by simp [active, hu]⟩
    · intro t j hj
      have hix : ginIndex hk t = j := Fin.ext hj
      simp [active, hix]
  let e : Execution axes ⟨5, h5n, start⟩ alg :=
    { pos := pos
      active := active
      orient := fun t _ => ori t
      start := by funext j; simpa [pos] using hinit (π.symm j)
      step_active := by
        intro t j hj
        have he : j = π (ginIndex hk t) := by simpa [active] using hj
        subst j
        simp only [dest, hm, pos, Equiv.symm_apply_apply]
        rw [ginEngineView, hpos]
        exact (Classical.choose_spec (hstep t).1).symm
      step_idle := by
        intro t j hj
        have hne : π.symm j ≠ ginIndex hk t := by
          intro he
          apply hj
          have hh := congrArg π he
          simpa [active] using hh
        exact (hstep t).2 _ hne
      sched := hsched }
  refine ⟨e, ?_⟩
  rintro ⟨T, x, hx⟩
  obtain ⟨t, ht, hcard⟩ := hsafe T
  have hb : ginOcc (pos t) ⊆ {x} := by
    intro y hy
    obtain ⟨j, hj⟩ := ginMem.mp hy
    have hjx : pos t j = x := hx t ht j
    simp [← hj, hjx]
  have hle := Finset.card_le_card hb
  rw [hpos] at hle
  simp only [Finset.card_singleton] at hle
  omega


def ginCanB (T : List ((ZMod 5 → ℕ) × Move)) (S : List (ZMod 5 → ℕ))
    (s : Finset (ZMod 5)) (x y : ZMod 5) : Prop :=
  (∃ o : Bool, ∃ e ∈ T, ginView s x o = e.1 ∧ x + sign o * e.2.delta = y) ∨
  (∃ f ∈ S, ginView s x true = f ∧ (y = x + 1 ∨ y = x - 1))

private theorem ginCanBSound {r : GinRule} {T : List ((ZMod 5 → ℕ) × Move)}
    {S : List (ZMod 5 → ℕ)} (hT : ∀ e ∈ T, r e.1 = e.2)
    (hS : ∀ f ∈ S, r f ≠ .stay ∧ ∀ z, f (-z) = f z) {s : Finset (ZMod 5)} {x y : ZMod 5}
    (h : ginCanB T S s x y) : ginCan r s x y := by
  rcases h with ⟨o, e, he, hv, hy⟩ | ⟨f, hf, hv, hy⟩
  · exact ⟨o, by rw [hv, hT e he]; exact hy⟩
  · obtain ⟨hns, hsym⟩ := hS f hf
    have hv' : ginView s x false = f := by
      funext z
      have hz := congrFun hv (-z)
      rw [← hsym z, ← hz]
      simp [ginView, sign]
    cases hr : r f with
    | stay => exact absurd hr hns
    | fwd =>
      rcases hy with rfl | rfl
      · exact ⟨true, by rw [hv, hr]; simp [sign, Move.delta]⟩
      · exact ⟨false, by rw [hv', hr]; simp [sign, Move.delta, sub_eq_add_neg]⟩
    | bwd =>
      rcases hy with rfl | rfl
      · exact ⟨false, by rw [hv', hr]; simp [sign, Move.delta]⟩
      · exact ⟨true, by rw [hv, hr]; simp [sign, Move.delta, sub_eq_add_neg]⟩

def ginChecked {m : ℕ} (T : List ((ZMod 5 → ℕ) × Move)) (S : List (ZMod 5 → ℕ))
    (p q : Fin m → ZMod 5) : Prop :=
  ∀ i : Fin m, ∀ b : Bool, 2 ≤ (ginBoard p q i b).card ∧
    ginCanB T S (ginBoard p q i b) (p i) (q i)

private theorem ginCheckedGood {k m : ℕ} {r : GinRule} {l : Fin k → Fin m}
    (hl : Monotone l) (hs : Function.Surjective l) {T : List ((ZMod 5 → ℕ) × Move)}
    {S : List (ZMod 5 → ℕ)} (hT : ∀ e ∈ T, r e.1 = e.2)
    (hS : ∀ f ∈ S, r f ≠ .stay ∧ ∀ z, f (-z) = f z)
    {p q : Fin m → ZMod 5} (h : ginChecked T S p q) : ginGood r l p q := by
  classical
  intro i
  let b := decide (∃ j : Fin k, j.val < i.val ∧ l j = l i)
  have he := ginSpliceBoard hl hs p q i b (by simp [b])
  dsimp only
  rw [he]
  exact ⟨(h (l i) b).1, ginCanBSound hT hS (h (l i) b).2⟩

private theorem ginPeriodic {X : Type*} (G : X → X → Prop) (f : ℕ → X) (P L : ℕ)
    (hL : 0 < L) (hcyc : f (P + L) = f P) (h : ∀ n < P + L, G (f n) (f (n + 1))) :
    ∃ g : ℕ → X, g 0 = f 0 ∧ ∀ n, G (g n) (g (n + 1)) := by
  refine ⟨fun n => f (if n < P then n else P + (n - P) % L), ?_, ?_⟩
  · show f (if 0 < P then 0 else P + (0 - P) % L) = f 0
    split_ifs with h0
    · rfl
    · have hP : P = 0 := by omega
      subst hP
      simp
  · intro n
    show G (f (if n < P then n else P + (n - P) % L))
      (f (if n + 1 < P then n + 1 else P + (n + 1 - P) % L))
    by_cases hn : n < P
    · by_cases hn1 : n + 1 < P
      · rw [ite_eq_left hn, ite_eq_left hn1]
        exact h n (by omega)
      · have he : P + (n + 1 - P) % L = n + 1 := by
          have : n + 1 - P = 0 := by omega
          rw [this, Nat.zero_mod]
          omega
        rw [ite_eq_left hn, ite_eq_right hn1, he]
        exact h n (by omega)
    · have hn1 : ¬ n + 1 < P := by omega
      rw [ite_eq_right hn, ite_eq_right hn1]
      have hsub : n + 1 - P = (n - P) + 1 := by omega
      rw [hsub]
      have hlt := Nat.mod_lt (n - P) hL
      rcases ginMod hL (n - P) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [h₁, Nat.add_zero, ← hcyc]
        have hh := h (P + (n - P) % L) (by omega)
        have he : P + (n - P) % L + 1 = P + L := by omega
        rw [he] at hh
        exact hh
      · rw [h₁]
        exact h (P + (n - P) % L) (by omega)

/-- The views the run uses, with their known moves (`v` is the move of the two-adjacent
view `{0,1}`, the robot's only partner on the next node). -/
def ginT (v : Move) : List ((ZMod 5 → ℕ) × Move) :=
  [(fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0, .fwd),
   (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0, .bwd),
   (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0, .bwd),
   (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0, .fwd),
   (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0, .fwd),
   (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0, .bwd),
   (fun z => if z = 0 ∨ z = 2 then 1 else 0, .fwd),
   (fun z => if z = 0 ∨ z = 3 then 1 else 0, .bwd),
   (fun z => if z = 0 ∨ z = 1 then 1 else 0, v)]

/-- The symmetric views that move (the adversary picks the side). -/
def ginS : List (ZMod 5 → ℕ) :=
  [fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0,
   fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0]

/-- The run, per round, of the five groups in their order: `a₀`, the robots on `1`, the
other robots on `0`, `c₀`, the other robots on `3`. -/
def ginState (v : Move) : ℕ → Fin 5 → ZMod 5
  | 0 => ![0,1,0,3,3]
  | 1 => ![1,0,1,4,4]
  | 3 => match v with
    | .stay => ![0,1,0,0,0]
    | .fwd => ![1,0,1,1,1]
    | .bwd => ![4,0,1,1,4]
  | _ => ![0,1,0,0,0]

private theorem ginRunChecked (v : Move) (n : ℕ) (hn : n < 2 + 2) :
    ginChecked (ginT v) ginS (ginState v n) (ginState v (n + 1)) := by
  unfold ginChecked ginCanB
  cases v <;> interval_cases n <;> decide +kernel

theorem fiveTower_moveT_towardManyAdjOutEndInMidMoveGapIn (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h1 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd) (h2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (hc : ∃ i j, i ≠ j ∧ w.start alg.robots i = 3 ∧ w.start alg.robots j = 3)
    (hA1 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hA4 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd)
    (hM2 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 ∨ z = 4 then 1 else 0) ≠ .fwd)
    (hM3 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 4 then 1 else 0) ≠ .bwd)
    (hf12 : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .fwd)
    (hb34 : alg.move w.n (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hmid : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) ≠ .stay)
    (hg2 : alg.move w.n (fun z => if z = 0 ∨ z = 2 then 1 else 0) = .fwd)
    (hg3 : alg.move w.n (fun z => if z = 0 ∨ z = 3 then 1 else 0) = .bwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  rcases w with ⟨n, h5n, start⟩
  change n = 5 at h5
  subst n
  let r : GinRule := alg.move 5
  let s := start alg.robots
  obtain ⟨a₀, a₁, hne, ha₀, ha₁⟩ := hn.2.1
  obtain ⟨b₀, hb₀⟩ := hn.2.2.1
  obtain ⟨c₀, c₁, hcne, hc₀, hc₁⟩ := hc
  change s a₀ = 0 at ha₀
  change s a₁ = 0 at ha₁
  change s b₀ = 1 at hb₀
  change s c₀ = 3 at hc₀
  change s c₁ = 3 at hc₁
  have hall : ∀ j, s j = 0 ∨ s j = 1 ∨ s j = 3 := hn.1
  have hk : 0 < alg.robots := by
    have h₀ := a₀.isLt
    omega
  have nz₁ : (1 : ZMod 5) ≠ 0 := by decide
  have nz₃ : (3 : ZMod 5) ≠ 0 := by decide
  have no₃ : (3 : ZMod 5) ≠ 1 := by decide
  -- the five groups, in their order of activation
  let lab (j : Fin alg.robots) : Fin 5 :=
    if j = a₀ then 0 else if s j = 1 then 1 else if s j = 0 then 2 else if j = c₀ then 3 else 4
  have hba : b₀ ≠ a₀ := fun h => nz₁ (by rw [← hb₀, h, ha₀])
  have hca : c₀ ≠ a₀ := fun h => nz₃ (by rw [← hc₀, h, ha₀])
  have hc₁a : c₁ ≠ a₀ := fun h => nz₃ (by rw [← hc₁, h, ha₀])
  have hlab : Function.Surjective lab := by
    intro v
    have hv : ∀ v : Fin 5, v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by decide
    rcases hv v with rfl | rfl | rfl | rfl | rfl
    · exact ⟨a₀, by simp [lab]⟩
    · exact ⟨b₀, by simp [lab, hba, hb₀]⟩
    · exact ⟨a₁, by simp [lab, Ne.symm hne, ha₁, nz₁.symm]⟩
    · exact ⟨c₀, by simp [lab, hca, hc₀, no₃, nz₃]⟩
    · exact ⟨c₁, by simp [lab, hc₁a, hc₁, no₃, nz₃, Ne.symm hcne]⟩
  have hinit (j : Fin alg.robots) : (![0,1,0,3,3] : Fin 5 → ZMod 5) (lab j) = s j := by
    by_cases h₀ : j = a₀
    · subst j
      simp [lab, ha₀]
    by_cases h₁ : s j = 1
    · simp [lab, h₀, h₁]
    by_cases h₂ : s j = 0
    · simp [lab, h₀, h₂, nz₁.symm]
    by_cases h₃ : j = c₀
    · subst j
      simp [lab, h₀, hc₀, no₃, nz₃]
    · have h₄ : s j = 3 := by
        rcases hall j with h | h | h
        · exact absurd h h₂
        · exact absurd h h₁
        · exact h
      simp [lab, h₀, h₃, h₄, no₃, nz₃]
  obtain ⟨π, hπ⟩ := ginGroupOrder lab
  let l := lab ∘ π
  have hl : Monotone l := hπ
  have hlall : Function.Surjective l := hlab.comp π.surjective
  let v := r (fun z => if z = 0 ∨ z = 1 then 1 else 0)
  have hT : ∀ e ∈ ginT v, r e.1 = e.2 := by
    intro e he
    simp only [ginT, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1
    · exact h2
    · exact hA1
    · exact hA4
    · exact hf12
    · exact hb34
    · exact hg2
    · exact hg3
    · rfl
  have hS : ∀ f ∈ ginS, r f ≠ .stay ∧ ∀ z, f (-z) = f z := by
    intro f hf
    simp only [ginS, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact ⟨h3, by decide⟩
    · exact ⟨hmid, by decide⟩
  have hgood : ∀ n < 2 + 2, ginGood r l (ginState v n) (ginState v (n + 1)) :=
    fun n hn => ginCheckedGood hl hlall hT hS (ginRunChecked v n hn)
  obtain ⟨p, hp0, hp⟩ := ginPeriodic (ginGood r l) (ginState v) 2 2 (by decide) rfl hgood
  obtain ⟨c, hc0, hstep, hsafe⟩ := ginWholeRun hk p hp
  refine ginRealize axes hm hs ho alg h5n start hk π c ?_ hstep (fun T => ⟨T, le_rfl, hsafe T⟩)
  intro j
  rw [hc0, hp0]
  exact hinit (π j)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

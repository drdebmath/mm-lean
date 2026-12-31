module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common

@[expose] public section

/-!
# The 5-ring tower start, pair robots toward, hole-neighbours step out, ends step in: case Bounce (mid view stays, two-adjacent robots step away from the partner)

Piece of hub task 2434 (`RingRRUC.fiveTower_moveT_towardManyAdjOutEndIn`, via 1540, 1436, 1403, 1375, [Navarra2025Oblivious] Theorem III.3, p.5).  Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two on `0`, at least one on `1`, at least two on `3`, any team.  No multiplicity detection, sequential round-robin scheduler (ONE fixed cyclic order for the whole run, orientation free per activation).  Known rule values: `V1 = {0,1,3}` fwd and `V2 = {0,2,4}` bwd (pair robots on `0`, `1` always cross to the partner), `V3 = {0,2,3}` moves (the robot on `3` of `{0,1,3}` steps to `2` or `4`, adversary's choice), `M1 = {0,2,3,4}` bwd and `M4 = {0,1,2,3}` fwd (in a four-node configuration a robot next to the hole always steps OUT, to the far node beside it).  Further views: `M2 = {0,1,3,4}`, `M3 = {0,1,2,4}` (far robot, two steps from the hole: `M2`/fwd and `M3`/bwd step toward the hole); three consecutive nodes: middle view `{0,1,4}`, end views `{0,1,2}` and `{0,3,4}` (`{0,1,2}`/bwd and `{0,3,4}`/fwd step OUT of the block, `{0,1,2}`/fwd and `{0,3,4}`/bwd step IN, onto the middle node).  Two-node view `{0,1}` (mirror `{0,4}`): `fwd` steps onto the other node, `bwd` steps away.

Case (on top of #2434's: far robots never step toward the hole, `move {0,1,2} = fwd`, `move {0,3,4} = bwd`): the middle robot of three consecutive nodes stays and a robot of a two-node configuration on adjacent nodes steps away from the other node (`move {0,1} = bwd`), making three consecutive nodes again, whose end then steps back in.  Search (`ownscratch/lane1/t1540/t4.py`, k ≤ 7) wins with order pattern `01033` for every start; the run alternates between two adjacent and three consecutive occupied nodes (e.g. counts `13100` ↔ `14000`, never one node).  Trace: `python3 ownscratch/lane1/t1540/tr2.py "{13:0,11:0,9:0,3:1,12:-1,1:-1,8:1}" any 2,1,2 3,1,2 2,2,2 3,1,3`.  Find an invariant of the reachable configurations under the chosen order (e.g. a periodic phase of the run after round 1) with an explicit adversary, as in the sibling `RingRRUC/FiveTowerMoveTTowardManyAdjOutFreeze.lean`; split further by start counts if needed.

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3, case lemma | `fiveTower_moveT_towardManyAdjOutEndInBounce` | proof obligation |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- `bounceSupport p s` says the set of nodes occupied by the robots of the placement `p` is exactly `s`: a node `x` carries some robot `j` with `p j = x` if and only if `x ∈ s`. -/
def bounceSupport {k : ℕ} (p : Fin k → ZMod 5) (s : Finset (ZMod 5)) : Prop :=
  ∀ x, (∃ j, p j = x) ↔ x ∈ s

/-- If the occupied set of `p` is `s` (`hs : bounceSupport p s`) and `s` contains two distinct nodes `x ≠ y`, then `p` is not `Gathered`: robots standing on `x` and `y` cannot share a node. -/
private theorem bounceApart {k : ℕ} {p : Fin k → ZMod 5} {s : Finset (ZMod 5)}
    (hs : bounceSupport p s) {x y : ZMod 5} (hx : x ∈ s) (hy : y ∈ s) (hne : x ≠ y) :
    ¬ Gathered p := by
  obtain ⟨i, hi⟩ := (hs x).2 hx
  obtain ⟨j, hj⟩ := (hs y).2 hy
  intro hg
  exact hne (hi.symm.trans ((hg i j).trans hj))

/-- `bounceLegal alg p j x` says robot `j`, placed by `p`, can reach node `x` in one activation under the program `alg` without multiplicity detection: for some orientation `o : Bool`, `dest .none alg p o j = x`. -/
def bounceLegal (alg : RingProgram) (p : Fin alg.robots → ZMod 5)
    (j : Fin alg.robots) (x : ZMod 5) : Prop :=
  ∃ o : Bool, dest .none alg p o j = x

/-- Bridges a rule value to a legal move. If `p` has occupied set `s` (`hs`), robot `j` sits on `x` (`hj`), the view `v` seen from `x` with orientation `o` is the indicator of `s` (`hv`), `alg.move 5 v = m` (`hm`) and `x + sign o * m.delta = y` (`hd`), then `bounceLegal alg p j y`: the robot can move to `y`. -/
private theorem bounceMask (alg : RingProgram) {p : Fin alg.robots → ZMod 5}
    {j : Fin alg.robots} {s : Finset (ZMod 5)} {x y : ZMod 5}
    {o : Bool} {v : ZMod 5 → ℕ} {m : Move}
    (hs : bounceSupport p s) (hj : p j = x)
    (hv : ∀ z, (if x + sign o * z ∈ s then 1 else 0) = v z)
    (hm : alg.move 5 v = m) (hd : x + sign o * m.delta = y) :
    bounceLegal alg p j y := by
  have hcap (u : ZMod 5) : cap .none (count p u) = if u ∈ s then 1 else 0 := by
    by_cases hu : u ∈ s
    · obtain ⟨i, hi⟩ := (hs u).2 hu
      have hp : 0 < count p u := by
        unfold count
        exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩
      simpa only [cap, ite_eq_left hu] using
        (Nat.min_eq_right (show 1 ≤ count p u by omega))
    · have hz : (Finset.univ.filter (fun i => p i = u)) = ∅ := by
        ext i
        have hi : p i ≠ u := fun h => hu ((hs u).1 ⟨i, h⟩)
        simp [hi]
      simp [count, cap, hz, hu]
  have hview : view .none p x o = v := by
    funext z
    exact (hcap (x + sign o * z)).trans (hv z)
  refine ⟨o, ?_⟩
  unfold dest
  rw [hj, hview, hm]
  exact hd

/-- The nine one-step moves forced by the rule values of the Bounce case, each phrased with `bounceLegal`. For `p` with the stated occupied set and `p j` the stated node: `gapZero`/`gapOne`/`gapThree` (support `{0,1,3}`, robots on 0, 1, 3) can go to 1, 0, 2; `fourThree` (support `{0,1,2,3}`, robot on 3) to 2; `blockZero`/`blockOne`/`blockTwo` (support `{0,1,2}`, robots on 0, 1, 2) all to 1; `pairLeft` (support `{0,1}`, robot on 1) to 2; `pairRight` (support `{1,2}`, robot on 1) to 0. -/
structure BounceMoves (alg : RingProgram) where
  gapZero : ∀ {p j}, bounceSupport p {0, 1, 3} → p j = 0 → bounceLegal alg p j 1
  gapOne : ∀ {p j}, bounceSupport p {0, 1, 3} → p j = 1 → bounceLegal alg p j 0
  gapThree : ∀ {p j}, bounceSupport p {0, 1, 3} → p j = 3 → bounceLegal alg p j 2
  fourThree : ∀ {p j}, bounceSupport p {0, 1, 2, 3} → p j = 3 → bounceLegal alg p j 2
  blockZero : ∀ {p j}, bounceSupport p {0, 1, 2} → p j = 0 → bounceLegal alg p j 1
  blockOne : ∀ {p j}, bounceSupport p {0, 1, 2} → p j = 1 → bounceLegal alg p j 1
  blockTwo : ∀ {p j}, bounceSupport p {0, 1, 2} → p j = 2 → bounceLegal alg p j 1
  pairLeft : ∀ {p j}, bounceSupport p {0, 1} → p j = 1 → bounceLegal alg p j 2
  pairRight : ∀ {p j}, bounceSupport p {1, 2} → p j = 1 → bounceLegal alg p j 0

/-- Builds `BounceMoves alg` from the rule values: `h1` (view `{0,1,3}` is `fwd`), `h2` (`{0,2,4}` is `bwd`), `h3` (`{0,2,3}` is not `stay`), `h4` (`{0,1,2,3}` is `fwd`), `hl` (`{0,1,2}` is `fwd`), `hr` (`{0,3,4}` is `bwd`), `hm` (middle view `{0,1,4}` is `stay`) and `hp` (pair view `{0,1}` is `bwd`). Each field follows from `bounceMask` with the matching orientation. -/
private theorem bounceMoves (alg : RingProgram)
    (h1 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .fwd)
    (h2 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .bwd)
    (h3 : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (h4 : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 then 1 else 0) = .fwd)
    (hl : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .fwd)
    (hr : alg.move 5 (fun z => if z = 0 ∨ z = 3 ∨ z = 4 then 1 else 0) = .bwd)
    (hm : alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) = .stay)
    (hp : alg.move 5 (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .bwd) :
    BounceMoves alg := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p j hs hj
    exact bounceMask alg (o := true) hs hj (by decide) h1 (by decide)
  · intro p j hs hj
    exact bounceMask alg (o := true) hs hj (by decide) h2 (by decide)
  · intro p j hs hj
    cases h : alg.move 5 (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) with
    | stay => exact (h3 h).elim
    | fwd => exact bounceMask alg (o := false) hs hj (by decide) h (by decide)
    | bwd => exact bounceMask alg (o := true) hs hj (by decide) h (by decide)
  · intro p j hs hj
    exact bounceMask alg (o := false) hs hj (by decide) h4 (by decide)
  · intro p j hs hj
    exact bounceMask alg (o := true) hs hj (by decide) hl (by decide)
  · intro p j hs hj
    exact bounceMask alg (o := true) hs hj (by decide) hm (by decide)
  · intro p j hs hj
    exact bounceMask alg (o := true) hs hj (by decide) hr (by decide)
  · intro p j hs hj
    exact bounceMask alg (o := false) hs hj (by decide) hp (by decide)
  · intro p j hs hj
    exact bounceMask alg (o := true) hs hj (by decide) hp (by decide)

/-- In rank order, the first robot comes from node 0, followed by the robots from node 1,
the remaining robots from node 0, and the robots from node 3. The cut ranks are `d` and `c`. -/
def bounceBegin (d c i : ℕ) : ZMod 5 :=
  if i = 0 then 0 else if i < d then 1 else if i < c then 0 else 3

/-- Rank-indexed placement after each robot has moved once in the first cycle, with cut ranks `d` and `c`: rank 0 is on node 1, ranks `< d` on node 0, ranks `< c` on node 1, and the rest on node 2. -/
def bounceAfterOne (d c i : ℕ) : ZMod 5 :=
  if i = 0 then 1 else if i < d then 0 else if i < c then 1 else 2

/-- Rank-indexed placement after the second cycle's moves, with cut rank `d`: rank `d` is on node 0 and every other rank on node 1. -/
def bounceAfterTwo (d i : ℕ) : ZMod 5 :=
  if i = d then 0 else 1

/-- `bounceRankPos π f` places robot `j` on node `f (π.symm j).val`, i.e. the node `f` assigns to the rank of `j` under the activation order `π`. -/
def bounceRankPos {k : ℕ} (π : Equiv.Perm (Fin k)) (f : ℕ → ZMod 5) :
    Fin k → ZMod 5 :=
  fun j => f (π.symm j).val

/-- A robot `j` equals `π i` exactly when its rank `(π.symm j).val` equals `i.val`. -/
private theorem bounceRankEq {k : ℕ} (π : Equiv.Perm (Fin k)) (j i : Fin k) :
    j = π i ↔ (π.symm j).val = i.val := by
  constructor
  · rintro rfl
    simp
  · intro h
    exact (π.apply_symm_apply j).symm.trans (congrArg π (Fin.ext h))

/-- For a monotone `f : Fin k → ℕ` and a threshold `m` reached by some `f i` (`hex`), there is a cut `b : Fin k` with `m ≤ f i ↔ b ≤ i` for all `i`. -/
private theorem bounceCut {k : ℕ} (f : Fin k → ℕ) (hf : Monotone f) (m : ℕ)
    (hex : ∃ i, m ≤ f i) : ∃ b : Fin k, ∀ i, m ≤ f i ↔ b ≤ i := by
  classical
  have he : ∃ r : ℕ, ∃ h : r < k, m ≤ f ⟨r, h⟩ := by
    obtain ⟨i, hi⟩ := hex
    exact ⟨i.val, i.isLt, hi⟩
  obtain ⟨hb, hmb⟩ := Nat.find_spec he
  refine ⟨⟨Nat.find he, hb⟩, fun i => ⟨?_, ?_⟩⟩
  · intro h
    exact Nat.find_min' he ⟨i.isLt, h⟩
  · intro h
    exact hmb.trans (hf h)

/-- Normal form of a start `s` on the 5-ring: if every robot is on 0, 1 or 3 (`hall`), at least two on 0 (`hzero`), one on 1 (`hone`), and at least two on 3 (`hthree`), then there are an order `π` and cut ranks `d`, `c` with `2 ≤ d`, `d < c`, `c + 2 ≤ k` such that `s = bounceRankPos π (bounceBegin d c)`. -/
private theorem bounceOrder {k : ℕ} (s : Fin k → ZMod 5)
    (hall : ∀ j, s j = 0 ∨ s j = 1 ∨ s j = 3)
    (hzero : ∃ i j, i ≠ j ∧ s i = 0 ∧ s j = 0)
    (hone : ∃ j, s j = 1)
    (hthree : ∃ i j, i ≠ j ∧ s i = 3 ∧ s j = 3) :
    ∃ (π : Equiv.Perm (Fin k)) (d c : ℕ), 2 ≤ d ∧ d < c ∧ c + 2 ≤ k ∧
      s = bounceRankPos π (bounceBegin d c) := by
  obtain ⟨A, D, hAD, hA, hD⟩ := hzero
  obtain ⟨B, hB⟩ := hone
  obtain ⟨C, E, hCE, hC, hE⟩ := hthree
  let key (j : Fin k) : ℕ :=
    if j = A then 0 else if s j = 1 then 1 else if s j = 0 then 2 else 3
  let π := Tuple.sort key
  let f (i : Fin k) := key (π i)
  have hmono : Monotone f := Tuple.monotone_sort key
  have hk0 (j : Fin k) : key j = 0 ↔ j = A := by
    by_cases h : j = A
    · simp [key, h]
    · by_cases h1 : s j = 1 <;> by_cases h0 : s j = 0 <;> simp [key, h, h1, h0]
      decide
  have hf1 (j : Fin k) (h : s j = 1) : f (π.symm j) = 1 := by
    have hj : j ≠ A := by
      rintro rfl
      exact (show (0 : ZMod 5) ≠ 1 by decide) (hA.symm.trans h)
    simp [f, key, hj, h]
  have hf2 (j : Fin k) (hj : j ≠ A) (h : s j = 0) : f (π.symm j) = 2 := by
    simp [f, key, hj, h, show (0 : ZMod 5) ≠ 1 by decide]
  have hf3 (j : Fin k) (h : s j = 3) : f (π.symm j) = 3 := by
    have hj : j ≠ A := by
      rintro rfl
      exact (show (0 : ZMod 5) ≠ 3 by decide) (hA.symm.trans h)
    simp [f, key, hj, h, show (3 : ZMod 5) ≠ 1 by decide,
      show (3 : ZMod 5) ≠ 0 by decide]
  let z : Fin k := ⟨0, Fin.pos A⟩
  have hfA : f (π.symm A) = 0 := by simp [f, key]
  have hfz : f z = 0 := by
    have h := hmono (show z ≤ π.symm A from Nat.zero_le _)
    omega
  have hza : π z = A := (hk0 (π z)).mp hfz
  have hz (i : Fin k) : f i = 0 ↔ i.val = 0 := by
    change key (π i) = 0 ↔ i.val = 0
    rw [hk0]
    constructor
    · intro h
      exact congrArg Fin.val (π.injective (h.trans hza.symm))
    · intro h
      exact (congrArg π (show i = z from Fin.ext h)).trans hza
  obtain ⟨d, hd⟩ := bounceCut f hmono 2 ⟨π.symm D, by rw [hf2 D hAD.symm hD]⟩
  obtain ⟨c, hc⟩ := bounceCut f hmono 3 ⟨π.symm C, by rw [hf3 C hC]⟩
  have hdlt (i : Fin k) : i.val < d.val ↔ f i < 2 := by
    have h := hd i
    change (2 ≤ f i ↔ d.val ≤ i.val) at h
    omega
  have hclt (i : Fin k) : i.val < c.val ↔ f i < 3 := by
    have h := hc i
    change (3 ≤ f i ↔ c.val ≤ i.val) at h
    omega
  have hbval := hf1 B hB
  have hbne : (π.symm B).val ≠ 0 := fun h => by
    have := (hz (π.symm B)).2 h
    omega
  have hbd := (hdlt (π.symm B)).2 (show f (π.symm B) < 2 by omega)
  have hdval := hf2 D hAD.symm hD
  have hdc₁ : d.val ≤ (π.symm D).val := (hd _).1 (by omega)
  have hdc₂ : (π.symm D).val < c.val := (hclt _).2 (by omega)
  have hcc : c.val ≤ (π.symm C).val := (hc _).1 (by rw [hf3 C hC])
  have hce : c.val ≤ (π.symm E).val := (hc _).1 (by rw [hf3 E hE])
  have hne : (π.symm C).val ≠ (π.symm E).val :=
    fun h => hCE (π.symm.injective (Fin.ext h))
  have hck₁ := (π.symm C).isLt
  have hck₂ := (π.symm E).isLt
  refine ⟨π, d.val, c.val, by omega, by omega, by omega, ?_⟩
  funext j
  change s j = bounceBegin d.val c.val (π.symm j).val
  by_cases hj : j = A
  · subst j
    simp [bounceBegin, hA, (hz _).mp hfA]
  · rcases hall j with h | h | h
    · have hf := hf2 j hj h
      have h0 : (π.symm j).val ≠ 0 := fun he => by
        have := (hz _).2 he
        omega
      have hd' : ¬ (π.symm j).val < d.val := fun he => by
        have := (hdlt _).1 he
        omega
      have hc' : (π.symm j).val < c.val := (hclt _).2 (by omega)
      simp [bounceBegin, h, h0, hd', hc']
    · have hf := hf1 j h
      have h0 : (π.symm j).val ≠ 0 := fun he => by
        have := (hz _).2 he
        omega
      have hd' : (π.symm j).val < d.val := (hdlt _).2 (by omega)
      simp [bounceBegin, h, h0, hd']
    · have hf := hf3 j h
      have h0 : (π.symm j).val ≠ 0 := fun he => by
        have := (hz _).2 he
        omega
      have hd' : ¬ (π.symm j).val < d.val := fun he => by
        have := (hdlt _).1 he
        omega
      have hc' : ¬ (π.symm j).val < c.val := fun he => by
        have := (hclt _).1 he
        omega
      simp [bounceBegin, h, h0, hd', hc']

/-- `bounceMix f g t i` is `g i` when `i < t` and `f i` otherwise: ranks before the cut `t` have switched from `f` to `g`, and ranks at or after `t` still use `f`. -/
def bounceMix (f g : ℕ → ZMod 5) (t i : ℕ) : ZMod 5 :=
  if i < t then g i else f i

/-- `bounceReplace p j x` is the placement `p` with robot `j` moved to node `x`: it sends `j` to `x` and every other robot `i` to `p i`. -/
def bounceReplace {k : ℕ} (p : Fin k → ZMod 5) (j : Fin k) (x : ZMod 5) :
    Fin k → ZMod 5 :=
  fun i => if i = j then x else p i

/-- With cut `t = 0`, `bounceMix f g 0` equals `f`: no rank `i` satisfies `i < 0`, so every rank still uses `f`. -/
private theorem bounceMixZero (f g : ℕ → ZMod 5) : bounceMix f g 0 = f := by
  funext i
  simp [bounceMix]

/-- For `π : Equiv.Perm (Fin k)` and any `f g : ℕ → ZMod 5`, `bounceRankPos π (bounceMix f g k)` equals `bounceRankPos π g`: every rank `(π.symm j).val` is `< k`, so the mix uses `g` at every rank. -/
private theorem bounceMixFull {k : ℕ} (π : Equiv.Perm (Fin k)) (f g : ℕ → ZMod 5) :
    bounceRankPos π (bounceMix f g k) = bounceRankPos π g := by
  funext j
  simp [bounceRankPos, bounceMix, (π.symm j).isLt]

/-- Advancing the cut from `t` to `t + 1` (with `ht : t < k`) changes only rank `t`, from `f t` to `g t`: replacing robot `π ⟨t, ht⟩` in `bounceRankPos π (bounceMix f g t)` by `g t` gives `bounceRankPos π (bounceMix f g (t + 1))`. -/
private theorem bounceMixNext {k : ℕ} (π : Equiv.Perm (Fin k))
    (f g : ℕ → ZMod 5) (t : ℕ) (ht : t < k) :
    bounceReplace (bounceRankPos π (bounceMix f g t)) (π ⟨t, ht⟩) (g t) =
      bounceRankPos π (bounceMix f g (t + 1)) := by
  funext j
  let i := (π.symm j).val
  have hiff : j = π ⟨t, ht⟩ ↔ i = t := bounceRankEq π j ⟨t, ht⟩
  change (if j = π ⟨t, ht⟩ then g t else bounceMix f g t i) = bounceMix f g (t + 1) i
  by_cases h : j = π ⟨t, ht⟩
  · simp [h, hiff.mp h, bounceMix]
  · have hi : i ≠ t := fun he => h (hiff.mpr he)
    have hlt : i < t + 1 ↔ i < t := by omega
    simp [h, bounceMix, hlt]

/-- If `ha` says `f i ∈ s` for every `i < k` and `hb` says every `x ∈ s` is `f i` for some `i < k`, then `bounceRankPos π f` has occupied set exactly `s`, i.e. `bounceSupport (bounceRankPos π f) s`. -/
private theorem bounceRankSupport {k : ℕ} (π : Equiv.Perm (Fin k))
    {f : ℕ → ZMod 5} {s : Finset (ZMod 5)}
    (ha : ∀ i < k, f i ∈ s) (hb : ∀ x ∈ s, ∃ i < k, f i = x) :
    bounceSupport (bounceRankPos π f) s := by
  intro x
  constructor
  · rintro ⟨j, rfl⟩
    exact ha _ (π.symm j).isLt
  · intro h
    obtain ⟨i, hi, he⟩ := hb x h
    exact ⟨π ⟨i, hi⟩, by simpa [bounceRankPos] using he⟩

/-- Under `hd : 2 ≤ d`, `hdc : d < c`, `hc : c + 2 ≤ k` and `ht : t < k`, the first-cycle placement `bounceRankPos π (bounceMix (bounceBegin d c) (bounceAfterOne d c) t)` has occupied set `{0, 1, 3}` when `t ≤ c` and `{0, 1, 2, 3}` when `t > c`. -/
private theorem bounceFirstSupport {k d c t : ℕ} (π : Equiv.Perm (Fin k))
    (hd : 2 ≤ d) (hdc : d < c) (hc : c + 2 ≤ k) (ht : t < k) :
    bounceSupport (bounceRankPos π (bounceMix (bounceBegin d c) (bounceAfterOne d c) t))
      (if t ≤ c then {0, 1, 3} else {0, 1, 2, 3}) := by
  by_cases h : t ≤ c
  · rw [ite_eq_left h]
    apply bounceRankSupport
    · intro i hi
      unfold bounceMix bounceBegin bounceAfterOne
      split_ifs <;> first | omega | simp
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · refine ⟨if t = 0 then 0 else if t < d then d else 1, ?_, ?_⟩
        · split_ifs <;> omega
        · by_cases ht0 : t = 0
          · simp [ht0, bounceMix, bounceBegin]
          · by_cases htd : t < d
            · simp [bounceMix, bounceBegin, ht0, htd,
                show ¬ d < t by omega, show d ≠ 0 by omega, hdc]
            · simp [bounceMix, bounceAfterOne, ht0, htd,
                show 1 < t by omega, show 1 < d by omega]
      · refine ⟨if t = 0 then 1 else 0, ?_, ?_⟩
        · split_ifs <;> omega
        · by_cases ht0 : t = 0
          · simp [ht0, bounceMix, bounceBegin, show 1 < d by omega]
          · simp [bounceMix, bounceAfterOne, ht0, Nat.pos_of_ne_zero ht0]
      · refine ⟨c, by omega, ?_⟩
        unfold bounceMix bounceBegin bounceAfterOne
        split_ifs <;> first | rfl | omega
  · rw [ite_eq_right h]
    apply bounceRankSupport
    · intro i hi
      unfold bounceMix bounceBegin bounceAfterOne
      split_ifs <;> simp
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨1, by omega, by simp [bounceMix, bounceAfterOne,
          show 1 < t by omega, show 1 < d by omega]⟩
      · refine ⟨0, by omega, ?_⟩
        unfold bounceMix bounceBegin bounceAfterOne
        split_ifs <;> first | rfl | omega
      · refine ⟨c, by omega, ?_⟩
        unfold bounceMix bounceBegin bounceAfterOne
        split_ifs <;> first | rfl | omega
      · refine ⟨t, ht, ?_⟩
        unfold bounceMix bounceBegin bounceAfterOne
        split_ifs <;> first | rfl | omega

/-- Under `hd : 2 ≤ d`, `hdc : d < c`, `hc : c + 2 ≤ k` and `ht : t < k`, the second-cycle placement `bounceRankPos π (bounceMix (bounceAfterOne d c) (bounceAfterTwo d) t)` has occupied set `{1, 2}` when `t = d` and `{0, 1, 2}` when `t ≠ d`. -/
private theorem bounceSecondSupport {k d c t : ℕ} (π : Equiv.Perm (Fin k))
    (hd : 2 ≤ d) (hdc : d < c) (hc : c + 2 ≤ k) (ht : t < k) :
    bounceSupport (bounceRankPos π (bounceMix (bounceAfterOne d c) (bounceAfterTwo d) t))
      (if t = d then {1, 2} else {0, 1, 2}) := by
  by_cases h : t = d
  · subst t
    rw [ite_eq_left rfl]
    apply bounceRankSupport
    · intro i hi
      unfold bounceMix bounceAfterOne bounceAfterTwo
      split_ifs <;> first | omega | simp
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · refine ⟨0, by omega, ?_⟩
        unfold bounceMix bounceAfterOne bounceAfterTwo
        split_ifs <;> first | rfl | omega
      · refine ⟨c, by omega, ?_⟩
        unfold bounceMix bounceAfterOne bounceAfterTwo
        split_ifs <;> first | rfl | omega
  · rw [ite_eq_right h]
    apply bounceRankSupport
    · intro i hi
      unfold bounceMix bounceAfterOne bounceAfterTwo
      split_ifs <;> simp
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · refine ⟨if t = 0 then 1 else if t < d then t else d, ?_, ?_⟩
        · split_ifs <;> omega
        · by_cases ht0 : t = 0
          · simp [ht0, bounceMix, bounceAfterOne, show 1 < d by omega]
          · by_cases htd : t < d
            · simp [bounceMix, bounceAfterOne, ht0, htd]
            · simp [bounceMix, bounceAfterTwo, ht0, htd, show d < t by omega]
      · refine ⟨0, by omega, ?_⟩
        unfold bounceMix bounceAfterOne bounceAfterTwo
        split_ifs <;> first | rfl | omega
      · refine ⟨if t < c then c else t, ?_, ?_⟩
        · split_ifs <;> omega
        · by_cases htc : t < c
          · simp [bounceMix, bounceAfterOne, htc, show ¬ c < t by omega,
              show c ≠ 0 by omega, show ¬ c < d by omega]
          · simp [bounceMix, bounceAfterOne, htc, show t ≠ 0 by omega,
              show ¬ t < d by omega]

/-- First-cycle step: with `moves : BounceMoves alg` and `hd : 2 ≤ d`, `hdc : d < c`, `hc : c + 2 ≤ alg.robots`, `ht : t < alg.robots`, the placement `p := bounceRankPos π (bounceMix (bounceBegin d c) (bounceAfterOne d c) t)` is not `Gathered`, and robot `π ⟨t, ht⟩` can legally move under `alg` to `bounceAfterOne d c t` (`bounceLegal alg p (π ⟨t, ht⟩) (bounceAfterOne d c t)`). -/
private theorem bounceFirst {alg : RingProgram} (moves : BounceMoves alg)
    (π : Equiv.Perm (Fin alg.robots)) {d c t : ℕ}
    (hd : 2 ≤ d) (hdc : d < c) (hc : c + 2 ≤ alg.robots) (ht : t < alg.robots) :
    let p := bounceRankPos π (bounceMix (bounceBegin d c) (bounceAfterOne d c) t)
    ¬ Gathered p ∧ bounceLegal alg p (π ⟨t, ht⟩) (bounceAfterOne d c t) := by
  dsimp only
  have hs := bounceFirstSupport π hd hdc hc ht
  have hp : bounceRankPos π (bounceMix (bounceBegin d c) (bounceAfterOne d c) t)
      (π ⟨t, ht⟩) = bounceBegin d c t := by
    simp [bounceRankPos, bounceMix]
  by_cases h : t ≤ c
  · rw [ite_eq_left h] at hs
    refine ⟨bounceApart hs (x := 0) (y := 1) (by simp) (by simp) (by decide), ?_⟩
    by_cases htc : t < c
    · by_cases h0 : t = 0
      · simpa [bounceAfterOne, h0] using
          (moves.gapZero hs (hp.trans (by simp [bounceBegin, h0])))
      · by_cases htd : t < d
        · simpa [bounceAfterOne, h0, htd] using
            (moves.gapOne hs (hp.trans (by simp [bounceBegin, h0, htd])))
        · simpa [bounceAfterOne, h0, htd, htc] using
            (moves.gapZero hs (hp.trans (by simp [bounceBegin, h0, htd, htc])))
    · have h0 : t ≠ 0 := by omega
      have htd : ¬ t < d := by omega
      simpa [bounceAfterOne, h0, htd, htc] using
        (moves.gapThree hs (hp.trans (by simp [bounceBegin, h0, htd, htc])))
  · rw [ite_eq_right h] at hs
    have h0 : t ≠ 0 := by omega
    have htd : ¬ t < d := by omega
    have htc : ¬ t < c := by omega
    refine ⟨bounceApart hs (x := 0) (y := 1) (by simp) (by simp) (by decide), ?_⟩
    simpa [bounceAfterOne, h0, htd, htc] using
      (moves.fourThree hs (hp.trans (by simp [bounceBegin, h0, htd, htc])))

/-- Second-cycle step: with `moves : BounceMoves alg` and `hd : 2 ≤ d`, `hdc : d < c`, `hc : c + 2 ≤ alg.robots`, `ht : t < alg.robots`, the placement `p := bounceRankPos π (bounceMix (bounceAfterOne d c) (bounceAfterTwo d) t)` is not `Gathered`, and robot `π ⟨t, ht⟩` can legally move under `alg` to `bounceAfterTwo d t` (`bounceLegal alg p (π ⟨t, ht⟩) (bounceAfterTwo d t)`). -/
private theorem bounceSecond {alg : RingProgram} (moves : BounceMoves alg)
    (π : Equiv.Perm (Fin alg.robots)) {d c t : ℕ}
    (hd : 2 ≤ d) (hdc : d < c) (hc : c + 2 ≤ alg.robots) (ht : t < alg.robots) :
    let p := bounceRankPos π (bounceMix (bounceAfterOne d c) (bounceAfterTwo d) t)
    ¬ Gathered p ∧ bounceLegal alg p (π ⟨t, ht⟩) (bounceAfterTwo d t) := by
  dsimp only
  have hs := bounceSecondSupport π hd hdc hc ht
  have hp : bounceRankPos π (bounceMix (bounceAfterOne d c) (bounceAfterTwo d) t)
      (π ⟨t, ht⟩) = bounceAfterOne d c t := by
    simp [bounceRankPos, bounceMix]
  by_cases h : t = d
  · rw [ite_eq_left h] at hs
    have h0 : t ≠ 0 := by omega
    have htd : ¬ t < d := by omega
    have htc : t < c := by omega
    refine ⟨bounceApart hs (x := 1) (y := 2) (by simp) (by simp) (by decide), ?_⟩
    simpa [bounceAfterTwo, h] using
      (moves.pairRight hs (hp.trans (by simp [bounceAfterOne, h0, htd, htc])))
  · rw [ite_eq_right h] at hs
    refine ⟨bounceApart hs (x := 0) (y := 1) (by simp) (by simp) (by decide), ?_⟩
    by_cases h0 : t = 0
    · simpa [bounceAfterTwo, h] using
        (moves.blockOne hs (hp.trans (by simp [bounceAfterOne, h0])))
    · by_cases htd : t < d
      · simpa [bounceAfterTwo, h] using
          (moves.blockZero hs (hp.trans (by simp [bounceAfterOne, h0, htd])))
      · by_cases htc : t < c
        · simpa [bounceAfterTwo, h] using
            (moves.blockOne hs (hp.trans (by simp [bounceAfterOne, h0, htd, htc])))
        · simpa [bounceAfterTwo, h] using
            (moves.blockTwo hs (hp.trans (by simp [bounceAfterOne, h0, htd, htc])))

/-- The robot active at time `t` in the cyclic order `π`, when `hk : 0 < k`: `bounceActive π hk t` is `π` applied to the rank `t % k`, so the activation order repeats every `k` steps. -/
def bounceActive {k : ℕ} (π : Equiv.Perm (Fin k)) (hk : 0 < k) (t : ℕ) :
    Fin k :=
  π ⟨t % k, Nat.mod_lt _ hk⟩

/-- At time `k * e + r` with `hr : r < k`, the active robot is `π ⟨r, hr⟩`: in cycle `e`, offset `r` activates the robot at rank `r` under `π`. -/
private theorem bounceActiveAt {k : ℕ} (π : Equiv.Perm (Fin k)) (hk : 0 < k)
    (e r : ℕ) (hr : r < k) : bounceActive π hk (k * e + r) = π ⟨r, hr⟩ :=
  congrArg π (Fin.ext (by simp [Nat.mod_eq_of_lt hr]))

private theorem bounceActivePeriod {k : ℕ} (π : Equiv.Perm (Fin k)) (hk : 0 < k) (t : ℕ) :
    bounceActive π hk (t + k) = bounceActive π hk t :=
  congrArg π (Fin.ext (by simp))

private theorem bounceActiveSep {k : ℕ} (π : Equiv.Perm (Fin k)) (hk : 0 < k)
    (s t : ℕ) (hst : s ≤ t) (ht : t < s + k)
    (h : bounceActive π hk s = bounceActive π hk t) : s = t := by
  have he : s % k = t % k := congrArg Fin.val (π.injective h)
  have hs := Nat.mod_lt s hk
  have hdiff : t - s < k := by omega
  have hm := Nat.add_mod s (t - s) k
  rw [Nat.add_sub_of_le hst, Nat.mod_eq_of_lt hdiff] at hm
  by_cases hb : s % k + (t - s) < k
  · rw [Nat.mod_eq_of_lt hb] at hm
    omega
  · have ha : s % k + (t - s) = (s % k + (t - s) - k) + k := by omega
    have hr : (s % k + (t - s)) % k = s % k + (t - s) - k := by
      calc
        _ = ((s % k + (t - s) - k) + k) % k := congrArg (fun u => u % k) ha
        _ = _ := by simp [Nat.mod_eq_of_lt (show s % k + (t - s) - k < k by omega)]
    omega

def bounceSingle {k : ℕ} (b : Fin k) (y : ZMod 5) : Fin k → ZMod 5 :=
  fun j => if j = b then y else 1

def bounceDouble {k : ℕ} (a b : Fin k) (x y : ZMod 5) : Fin k → ZMod 5 :=
  fun j => if j = a then x else if j = b then y else 1

private theorem bounceSingleSupport {k : ℕ} {b m : Fin k} (hmb : m ≠ b) (y : ZMod 5) :
    bounceSupport (bounceSingle b y) {1, y} := by
  intro z
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    unfold bounceSingle
    split_ifs <;> simp
  · rintro (rfl | rfl)
    · exact ⟨m, by simp [bounceSingle, hmb]⟩
    · exact ⟨b, by simp [bounceSingle]⟩

private theorem bounceDoubleSupport {k : ℕ} {a b m : Fin k}
    (hab : a ≠ b) (hma : m ≠ a) (hmb : m ≠ b) (x y : ZMod 5) :
    bounceSupport (bounceDouble a b x y) {x, 1, y} := by
  intro z
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩
    unfold bounceDouble
    split_ifs <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨a, by simp [bounceDouble]⟩
    · exact ⟨m, by simp [bounceDouble, hma, hmb]⟩
    · exact ⟨b, by simp [bounceDouble, hab.symm]⟩

def bounceEnds (x y : ZMod 5) : Prop :=
  (x = 0 ∧ y = 2) ∨ (x = 2 ∧ y = 0)

/-- After the first two cycles, all but one or two robots are at node 1.
The offsets identify the next activations of the robots at the ends. In the two-end
case a middle robot is scheduled between them, and in the one-end case the next
middle robot moves to the vacant end. -/
def bounceTail {k : ℕ} (act : ℕ → Fin k) (t : ℕ) (p : Fin k → ZMod 5) : Prop :=
  (∃ (a b : ℕ) (x y : ZMod 5), a + 2 ≤ b ∧ b < k ∧ bounceEnds x y ∧
    p = bounceDouble (act (t + a)) (act (t + b)) x y) ∨
  (∃ (b : ℕ) (x y : ZMod 5), 1 ≤ b ∧ b + 2 ≤ k ∧ bounceEnds x y ∧
    p = bounceSingle (act (t + b)) y)

private theorem bounceTailStep {alg : RingProgram} (moves : BounceMoves alg)
    (act : ℕ → Fin alg.robots)
    (hperiod : ∀ t, act (t + alg.robots) = act t)
    (hsep : ∀ s t, s ≤ t → t < s + alg.robots → act s = act t → s = t)
    (t : ℕ) (p : Fin alg.robots → ZMod 5) (hp : bounceTail act t p) :
    ¬ Gathered p ∧ ∃ o : Bool,
      bounceTail act (t + 1) (bounceReplace p (act t) (dest .none alg p o (act t))) := by
  have hne (a b : ℕ) (hab : a < b) (hb : b < alg.robots) :
      act (t + a) ≠ act (t + b) := by
    intro he
    have := hsep (t + a) (t + b) (by omega) (by omega) he
    omega
  rcases hp with ⟨a, b, x, y, hab, hb, hxy, rfl⟩ | ⟨b, x, y, hb, hbk, hxy, rfl⟩
  · have hs := bounceDoubleSupport (hne a b (by omega) hb)
        (hne a (a + 1) (by omega) (by omega)).symm (hne (a + 1) b (by omega) hb) x y
    have hset : ({x, 1, y} : Finset (ZMod 5)) = {0, 1, 2} := by
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    rw [hset] at hs
    refine ⟨bounceApart hs (x := 0) (y := 1) (by simp) (by simp) (by decide), ?_⟩
    by_cases ha : a = 0
    · subst a
      have hi : act t ≠ act (t + b) := by simpa using hne 0 b (by omega) hb
      have hcur : bounceDouble (act (t + 0)) (act (t + b)) x y (act t) = x := by
        simp [bounceDouble]
      have hmove : bounceLegal alg (bounceDouble (act (t + 0)) (act (t + b)) x y)
          (act t) 1 := by
        rcases hxy with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact moves.blockZero hs (hcur.trans hx)
        · exact moves.blockTwo hs (hcur.trans hx)
      obtain ⟨o, ho⟩ := hmove
      refine ⟨o, Or.inr ⟨b - 1, x, y, by omega, by omega, hxy, ?_⟩⟩
      rw [ho, show t + 1 + (b - 1) = t + b by omega]
      funext j
      by_cases hj : j = act t
      · subst j
        simp [bounceReplace, bounceSingle, hi]
      · simp [bounceReplace, bounceDouble, bounceSingle, hj]
    · have hi : act t ≠ act (t + a) := by simpa using hne 0 a (by omega) (by omega)
      have hj : act t ≠ act (t + b) := by simpa using hne 0 b (by omega) hb
      have hcur : bounceDouble (act (t + a)) (act (t + b)) x y (act t) = 1 := by
        simp [bounceDouble, hi, hj]
      obtain ⟨o, ho⟩ := moves.blockOne hs hcur
      refine ⟨o, Or.inl ⟨a - 1, b - 1, x, y, by omega, by omega, hxy, ?_⟩⟩
      rw [ho, show t + 1 + (a - 1) = t + a by omega, show t + 1 + (b - 1) = t + b by omega]
      funext j
      by_cases he : j = act t
      · subst j
        simp [bounceReplace, hcur]
      · simp [bounceReplace, he]
  · have hi : act t ≠ act (t + b) := by simpa using hne 0 b (by omega) (by omega)
    have hs := bounceSingleSupport hi y
    have hy : (1 : ZMod 5) ≠ y := by
      rcases hxy with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
    refine ⟨bounceApart hs (x := 1) (y := y) (by simp) (by simp) hy, ?_⟩
    have hcur : bounceSingle (act (t + b)) y (act t) = 1 := by simp [bounceSingle, hi]
    have hmove : bounceLegal alg (bounceSingle (act (t + b)) y) (act t) x := by
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact moves.pairRight hs hcur
      · rw [show ({1, 0} : Finset (ZMod 5)) = {0, 1} by decide] at hs
        exact moves.pairLeft hs hcur
    obtain ⟨o, ho⟩ := hmove
    have hyx : bounceEnds y x := by
      rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · exact Or.inr ⟨hy, hx⟩
      · exact Or.inl ⟨hy, hx⟩
    refine ⟨o, Or.inl ⟨b - 1, alg.robots - 1, y, x, by omega, by omega, hyx, ?_⟩⟩
    rw [ho, show t + 1 + (b - 1) = t + b by omega,
      show t + 1 + (alg.robots - 1) = t + alg.robots by omega, hperiod t]
    funext j
    by_cases hj : j = act t
    · subst j
      simp [bounceReplace, bounceDouble, hi]
    · simp [bounceReplace, bounceDouble, bounceSingle, hj]

theorem fiveTower_moveT_towardManyAdjOutEndInBounce (axes : GatherAxes) (hm : axes.multiplicity = .none)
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
    (hmid : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 4 then 1 else 0) = .stay)
    (hT : alg.move w.n (fun z => if z = 0 ∨ z = 1 then 1 else 0) = .bwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  rcases w with ⟨n, hn3, start⟩
  change n = 5 at h5
  subst n
  obtain ⟨π, d, c, hd, hdc, hck, hstart⟩ :=
    bounceOrder (start alg.robots) hn.1 hn.2.1 hn.2.2.1 hc
  have hk : 0 < alg.robots := by omega
  let act := bounceActive π hk
  let moves := bounceMoves alg h1 h2 h3 hA4 hf12 hb34 hmid hT
  let inv (t : ℕ) (p : Fin alg.robots → ZMod 5) : Prop :=
    if t < alg.robots then
      p = bounceRankPos π (bounceMix (bounceBegin d c) (bounceAfterOne d c) t)
    else if t < alg.robots * 2 then
      p = bounceRankPos π
        (bounceMix (bounceAfterOne d c) (bounceAfterTwo d) (t - alg.robots))
    else bounceTail act t p
  have hstep (t : ℕ) (p : Fin alg.robots → ZMod 5) (hp : inv t p) :
      ¬ Gathered p ∧ ∃ o : Bool,
        inv (t + 1) (bounceReplace p (act t) (dest .none alg p o (act t))) := by
    by_cases ht : t < alg.robots
    · have hp' : p = bounceRankPos π (bounceMix (bounceBegin d c) (bounceAfterOne d c) t) := by
        simpa only [inv, ite_eq_left ht] using hp
      subst p
      obtain ⟨hg, o, hdest⟩ := bounceFirst moves π hd hdc hck ht
      refine ⟨hg, o, ?_⟩
      have ha : act t = π ⟨t, ht⟩ := congrArg π (Fin.ext (Nat.mod_eq_of_lt ht))
      rw [ha, hdest, bounceMixNext]
      by_cases ht' : t + 1 < alg.robots
      · simp [inv, ht']
      · have he : t + 1 = alg.robots := by omega
        rw [he]
        simp [inv, show alg.robots < alg.robots * 2 by omega, bounceMixFull, bounceMixZero]
    · by_cases ht₂ : t < alg.robots * 2
      · let u := t - alg.robots
        have hu : u < alg.robots := by dsimp [u]; omega
        have ha : act t = π ⟨u, hu⟩ := by
          have he : alg.robots * 1 + u = t := by dsimp [u]; omega
          simpa only [he] using bounceActiveAt π hk 1 u hu
        have hp' : p = bounceRankPos π (bounceMix (bounceAfterOne d c) (bounceAfterTwo d) u) := by
          simpa only [inv, ite_eq_right ht, ite_eq_left ht₂, u] using hp
        subst p
        obtain ⟨hg, o, hdest⟩ := bounceSecond moves π hd hdc hck hu
        refine ⟨hg, o, ?_⟩
        rw [ha, hdest, bounceMixNext]
        by_cases ht' : t + 1 < alg.robots * 2
        · have he : t + 1 - alg.robots = u + 1 := by dsimp [u]; omega
          simp [inv, show ¬ t + 1 < alg.robots by omega, ht', he]
        · have he : t + 1 = alg.robots * 2 := by omega
          have hu' : u + 1 = alg.robots := by dsimp [u]; omega
          rw [he, hu', bounceMixFull]
          simp only [inv, ite_eq_right (show ¬ alg.robots * 2 < alg.robots by omega),
            Nat.lt_irrefl, ite_false]
          refine Or.inr ⟨d, 2, 0, by omega, by omega, Or.inr ⟨rfl, rfl⟩, ?_⟩
          have hd' : d < alg.robots := by omega
          rw [show act (alg.robots * 2 + d) = π ⟨d, hd'⟩ from bounceActiveAt π hk 2 d hd']
          funext j
          have hiff := bounceRankEq π j ⟨d, hd'⟩
          by_cases hj : j = π ⟨d, hd'⟩
          · simp [bounceRankPos, bounceAfterTwo, bounceSingle, hj]
          · have hn' : (π.symm j).val ≠ d := fun he' => hj (hiff.mpr he')
            simp [bounceRankPos, bounceAfterTwo, bounceSingle, hj, hn']
      · have hp' : bounceTail act t p := by simpa only [inv, ite_eq_right ht, ite_eq_right ht₂] using hp
        have htail := bounceTailStep moves act (bounceActivePeriod π hk)
          (bounceActiveSep π hk) t p hp'
        simpa only [inv, ite_eq_right (show ¬ t + 1 < alg.robots by omega),
          ite_eq_right (show ¬ t + 1 < alg.robots * 2 by omega)] using htail
  have hzero : inv 0 (start alg.robots) := by
    simpa only [inv, ite_eq_left hk, bounceMixZero] using hstart
  let run (t : ℕ) : {p : Fin alg.robots → ZMod 5 // inv t p} :=
    Nat.rec (motive := fun t => {p : Fin alg.robots → ZMod 5 // inv t p})
      ⟨start alg.robots, hzero⟩
      (fun t p =>
        ⟨bounceReplace p.1 (act t)
          (dest .none alg p.1 (Classical.choose ((hstep t p.1 p.2).2)) (act t)),
          Classical.choose_spec ((hstep t p.1 p.2).2)⟩) t
  let ori (t : ℕ) : Bool := Classical.choose ((hstep t (run t).1 (run t).2).2)
  have hrun (t : ℕ) : (run (t + 1)).1 =
      bounceReplace (run t).1 (act t) (dest .none alg (run t).1 (ori t) (act t)) := rfl
  refine ⟨{ pos := fun t => (run t).1
            active := fun t => {act t}
            orient := fun t _ => ori t
            start := rfl
            step_active := ?_
            step_idle := ?_
            sched := ?_ }, ?_⟩
  · intro t j hj
    have hj' : j = act t := hj
    subst j
    change (run (t + 1)).1 (act t) =
      dest axes.multiplicity alg (run t).1 (ori t) (act t)
    rw [hm, hrun]
    simp [bounceReplace]
  · intro t j hj
    change (run (t + 1)).1 j = (run t).1 j
    rw [hrun]
    exact ite_eq_right (fun h => hj (Set.mem_singleton_iff.mpr h))
  · rw [hs, ho]
    refine ⟨⟨fun t => ⟨act t, rfl⟩, fun a t => ?_⟩, ⟨π, fun t j htj => ?_⟩⟩
    · refine ⟨alg.robots * t + (π.symm a).val, ?_, ?_⟩
      · have := Nat.le_mul_of_pos_left t hk
        omega
      · show a = act (alg.robots * t + (π.symm a).val)
        rw [show act (alg.robots * t + (π.symm a).val) = π (π.symm a) from
          bounceActiveAt π hk t (π.symm a).val (π.symm a).isLt]
        exact (π.apply_symm_apply a).symm
    · show ({act t} : Set (Fin alg.robots)) = {π j}
      have ha : act t = π j := congrArg π (Fin.ext htj)
      rw [ha]
  · exact not_gathers_of_forall (fun t => (hstep t (run t).1 (run t).2).1)

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

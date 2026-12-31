module

public import MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAHCube

@[expose] public section

/-!
# Algorithm `A_H` on hypercubes, step 2: the moves, the rule, and where a robot lands
(13 Nov 2026)

Step 2 of the Lean plan of `proof/cheap-rows-2026-11-11.md` §12.6.  The algorithm is the
corrected `A_H` of [Cicerone2025Gathering] §5, transcribed from the reference simulation
`search/hypercube-ah/sim.py` (`Cube._moves`, `T1` with `FIX_44`):

* `core S p`: the coordinates a robot at `p` may flip when the occupied set is `S`, in the
  coordinates of `S` as given:
  - `|S| ≤ 1`: none (gathered);
  - `b ≤ 3` (`b = |free S|`): Task T1, the table of Figure 6 (`t1Table`) with the fix in class
    4.4 (an inner robot moves to its own end of the path), matched only when `S` **is** the
    class representative (embedded in the first three coordinates); the full sub-cube `Q_3`
    (8 nodes, not in Figure 6) is read as T8, as in the simulation;
  - `b ≥ 4`: Tasks T2–T8 of §5.2, by the sets `L0 ⊇ L1 ⊇ L2 ⊇ L3` of half-cube cuts and the
    three failures (a), (b), (c) of the DMA condition.
* `ahFlips = sym core` (step 1): the union over every automorphism of the moves `core` gives in
  the image.  So the class representative of T1 is matched in every position, exactly as the
  simulation matches it ("some automorphism maps the configuration to the representative and the
  robot's node to the move's source"), and `ahFlips` is **equivariant by construction**
  (`ahFlips_actSet`).  The other tasks are defined from invariant data (cuts, counts, the bounding
  sub-cube), so the symmetrisation adds nothing to them; this is not needed by any proof.
* `ahRule`: in its frame the robot reads the occupied set `F` (the nodes it sees occupied, its
  own node being the origin) and flips the least coordinate `j` with `j ∈ ahFlips F 0` (the
  choice among several moves is the adversary's through the frame), or stays.
* **`ahRule_dest`**: in every frame, the node the robot at `p` moves to lies in
  `ahNext (occ c) p` — `p` itself if `ahFlips (occ c) p` is empty, else `flip p i` for some
  `i ∈ ahFlips (occ c) p` (and then it does move).  So the real run follows the moves of the real
  configuration, whatever frames the adversary picks.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

open MobilityMatters.Assemble.ObliviousGraphGathering

variable {d : ℕ}

/-! ## Task T1: Figure 6 (with the fix in class 4.4) -/

/-- A word of `Q_3` from its coordinates `(x, y, z)` (the simulation's `N(x, y, z)`: `x` is
coordinate `0`). -/
def N3 (x y z : ℕ) : Fin 3 → Bool := ![x == 1, y == 1, z == 1]

/-- An entry of Figure 6: the class representative (its occupied nodes in `Q_3`), the node of the
robot that moves, and the coordinate it flips. -/
structure T1Entry where
  rep : List (Fin 3 → Bool)
  src : Fin 3 → Bool
  j : ℕ

/-- All nodes of `Q_3` but the listed ones. -/
def allBut (l : List (Fin 3 → Bool)) : List (Fin 3 → Bool) :=
  [N3 0 0 0, N3 1 0 0, N3 0 1 0, N3 1 1 0, N3 0 0 1, N3 1 0 1, N3 0 1 1, N3 1 1 1].filter
    (fun x => x ∉ l)

/-- **Figure 6** of [Cicerone2025Gathering] (Task T1), as read at 600 dpi into
`search/hypercube-ah/sim.py`, with the fix in class 4.4: one entry per class, the move written as
`(source, flipped coordinate)` (`dst = src ⊕ e_j`). -/
def t1Table : List T1Entry :=
  [ ⟨[N3 0 0 0, N3 0 0 1], N3 0 0 0, 2⟩,                                   -- 2.1
    ⟨[N3 0 1 0, N3 0 0 1], N3 0 1 0, 1⟩,                                   -- 2.2
    ⟨[N3 1 1 0, N3 0 0 1], N3 1 1 0, 0⟩,                                   -- 2.3
    ⟨[N3 0 1 0, N3 1 1 0, N3 0 0 1], N3 1 1 0, 0⟩,                         -- 3.1
    ⟨[N3 0 1 0, N3 1 1 1, N3 0 0 1], N3 1 1 1, 2⟩,                         -- 3.2
    ⟨[N3 0 1 0, N3 0 0 0, N3 0 0 1], N3 0 1 0, 1⟩,                         -- 3.3
    ⟨[N3 1 1 0, N3 1 1 1, N3 0 0 1, N3 0 0 0], N3 1 1 0, 0⟩,               -- 4.1
    ⟨[N3 0 1 0, N3 1 1 1, N3 0 0 1, N3 0 0 0], N3 1 1 1, 2⟩,               -- 4.2
    ⟨[N3 0 1 0, N3 0 0 1, N3 0 0 0, N3 1 0 0], N3 1 0 0, 1⟩,               -- 4.3
    ⟨[N3 0 1 0, N3 1 1 0, N3 0 0 1, N3 0 0 0], N3 0 0 0, 2⟩,               -- 4.4 (fixed)
    ⟨[N3 0 1 1, N3 0 1 0, N3 0 0 1, N3 0 0 0], N3 0 1 1, 0⟩,               -- 4.5
    ⟨[N3 0 1 1, N3 1 1 0, N3 1 0 1, N3 0 0 0], N3 1 1 0, 0⟩,               -- 4.6
    ⟨[N3 0 1 0, N3 1 1 0, N3 1 1 1, N3 0 0 1, N3 0 0 0], N3 1 1 1, 2⟩,     -- 5.1
    ⟨[N3 0 1 1, N3 0 1 0, N3 1 1 0, N3 0 0 1, N3 0 0 0], N3 0 1 1, 2⟩,     -- 5.2
    ⟨[N3 0 1 1, N3 0 1 0, N3 1 1 0, N3 1 0 1, N3 0 0 0], N3 1 0 1, 0⟩,     -- 5.3
    ⟨allBut [N3 1 1 1, N3 1 0 0], N3 1 0 1, 0⟩,                            -- 6.1
    ⟨allBut [N3 1 0 1, N3 1 0 0], N3 1 1 1, 0⟩,                            -- 6.2
    ⟨allBut [N3 0 1 1, N3 1 0 0], N3 1 1 1, 0⟩,                            -- 6.3
    ⟨allBut [N3 1 0 0], N3 1 0 1, 1⟩ ]                                     -- 7.1

/-- `Q_3` embedded in `Q_d` on the first three coordinates. -/
def emb (x : Fin 3 → Bool) : W d := fun i => if h : i.val < 3 then x ⟨i.val, h⟩ else false

/-- **Task T1 in canonical position**: the robot at `p` flips `i` when `S` is a class
representative of Figure 6, `p` its moving node and `i` its coordinate. -/
def coreT1 (S : Finset (W d)) (p : W d) : Finset (Fin d) :=
  Finset.univ.filter (fun i => ∃ e ∈ t1Table,
    S = (e.rep.map emb).toFinset ∧ p = emb e.src ∧ i.val = e.j)

/-! ## Tasks T2–T8: the half-cube cuts -/

/-- The cuts of the bounding sub-cube: a free coordinate `i` and a side `s`; the half `S`-side is
`{x | x i = s}`, the `D`-side the other half. -/
def pairs (S : Finset (W d)) : Finset (Fin d × Bool) := free S ×ˢ Finset.univ

/-- Occupied nodes on the `S`-side of the cut. -/
def oS (S : Finset (W d)) (pr : Fin d × Bool) : ℕ := (S.filter (fun v => v pr.1 = pr.2)).card

/-- Occupied nodes on the `D`-side of the cut. -/
def oD (S : Finset (W d)) (pr : Fin d × Bool) : ℕ := (S.filter (fun v => v pr.1 ≠ pr.2)).card

/-- The largest `D`-side occupancy. -/
def mx (S : Finset (W d)) : ℕ := (pairs S).sup (oD S)

/-- `L0`: the cuts of largest `D`-side occupancy. -/
def L0 (S : Finset (W d)) : Finset (Fin d × Bool) := (pairs S).filter (fun pr => oD S pr = mx S)

/-- `L1`: those whose `S`-side has fewer occupied nodes. -/
def L1 (S : Finset (W d)) : Finset (Fin d × Bool) :=
  (L0 S).filter (fun pr => oS S pr < oD S pr)

/-- Half the nodes of the bounding sub-cube. -/
def half (S : Finset (W d)) : ℕ := 2 ^ (free S).card / 2

/-- The empty nodes of the bounding sub-cube on the `D`-side of the cut. -/
def dEmpty (S : Finset (W d)) (pr : Fin d × Bool) : Finset (W d) :=
  Finset.univ.filter (fun x => inQb S x ∧ x pr.1 ≠ pr.2 ∧ x ∉ S)

/-- DMA failure (a): one robot node on the `S`-side, the `D`-side full. -/
def failA (S : Finset (W d)) (pr : Fin d × Bool) : Prop := oS S pr = 1 ∧ oD S pr = half S

/-- DMA failure (b): one node `v` on the `S`-side, and the only empty node of the `D`-side is its
neighbour across the cut. -/
def failB (S : Finset (W d)) (pr : Fin d × Bool) : Prop :=
  oS S pr = 1 ∧ (dEmpty S pr).card = 1 ∧
    ∀ v ∈ S, v pr.1 = pr.2 → flip v pr.1 ∈ dEmpty S pr

/-- DMA failure (c): two adjacent nodes on the `S`-side, one empty node on the `D`-side, the
neighbour across the cut of one of them. -/
def failC (S : Finset (W d)) (pr : Fin d × Bool) : Prop :=
  oS S pr = 2 ∧
    (∀ u ∈ S, ∀ v ∈ S, u pr.1 = pr.2 → v pr.1 = pr.2 → u ≠ v → ∃ k, v = flip u k) ∧
    (dEmpty S pr).card = 1 ∧ ∃ v ∈ S, v pr.1 = pr.2 ∧ flip v pr.1 ∈ dEmpty S pr

instance (S : Finset (W d)) (pr : Fin d × Bool) : Decidable (failA S pr) := by
  unfold failA; infer_instance
instance (S : Finset (W d)) (pr : Fin d × Bool) : Decidable (failB S pr) := by
  unfold failB; infer_instance
instance (S : Finset (W d)) (pr : Fin d × Bool) : Decidable (failC S pr) := by
  unfold failC; infer_instance

/-- `L2`: the cuts of `L1` that meet the DMA condition. -/
def L2 (S : Finset (W d)) : Finset (Fin d × Bool) :=
  (L1 S).filter (fun pr => ¬ (failA S pr ∨ failB S pr ∨ failC S pr))

/-- `L3`: those with a robot node on the `S`-side whose neighbour across the cut is empty. -/
def L3 (S : Finset (W d)) : Finset (Fin d × Bool) :=
  (L2 S).filter (fun pr => ∃ v ∈ S, v pr.1 = pr.2 ∧ flip v pr.1 ∉ S)

/-- **Tasks T2–T8** (`b ≥ 4`), as `Cube._moves` of the simulation. -/
def coreBig (S : Finset (W d)) (p : W d) : Finset (Fin d) :=
  if (L1 S).Nonempty then
    if (L2 S).Nonempty then
      if (L2 S).card = 1 then
        -- T2: the only cut; the robots of its `S`-side cross it
        Finset.univ.filter (fun i => ∃ s, (i, s) ∈ L2 S ∧ p i = s)
      else if (L3 S).Nonempty then
        -- T3: cross a cut of `L3` onto an empty node
        Finset.univ.filter (fun i => ∃ s, (i, s) ∈ L3 S ∧ p i = s ∧ flip p i ∉ S)
      else
        -- T4: cross a cut of `L2` from a node with an empty `S`-side neighbour in `Q_b`
        Finset.univ.filter (fun i => ∃ s, (i, s) ∈ L2 S ∧ p i = s ∧
          ∃ k, inQb S (flip p k) ∧ flip p k i = s ∧ flip p k ∉ S)
    else if ((L1 S).filter (failA S)).Nonempty then
      -- T5.a: the robots next to the lone `S`-side node join it
      Finset.univ.filter (fun i => ∃ s, (i, s) ∈ (L1 S).filter (failA S) ∧
        ∃ v ∈ S, v i = s ∧ p = flip v i)
    else if ((L1 S).filter (failB S)).Nonempty then
      -- T5.b: the lone `S`-side node moves within its side
      Finset.univ.filter (fun k => ∃ i s, (i, s) ∈ (L1 S).filter (failB S) ∧ p i = s ∧
        inQb S (flip p k) ∧ flip p k i = s)
    else
      -- T5.c: the `S`-side node next to the empty `D`-side node joins the other one
      Finset.univ.filter (fun k => ∃ i s, (i, s) ∈ (L1 S).filter (failC S) ∧
        ∃ w ∈ dEmpty S (i, s), p = flip w i ∧ ∃ v₂ ∈ S, v₂ i = s ∧ v₂ ≠ p ∧ flip p k = v₂)
  else if S.card < 2 ^ (free S).card then
    if ∃ pr ∈ L0 S, ∃ v ∈ S, v pr.1 = pr.2 ∧ flip v pr.1 ∉ S then
      -- T6: cross a cut of `L0` onto an empty node
      Finset.univ.filter (fun i => ∃ s, (i, s) ∈ L0 S ∧ p i = s ∧ flip p i ∉ S)
    else
      -- T7: move within the `S`-side onto an empty node of `Q_b`
      Finset.univ.filter (fun k => ∃ i s, (i, s) ∈ L0 S ∧ p i = s ∧
        inQb S (flip p k) ∧ flip p k i = s ∧ flip p k ∉ S)
  else
    -- T8: `Q_b` full, leave it
    Finset.univ.filter (fun k => flip p k ∉ S)

/-- **The corrected `A_H`**, in the coordinates of `S` as given (see the module doc). -/
def core (S : Finset (W d)) (p : W d) : Finset (Fin d) :=
  if S.card ≤ 1 then ∅
  else if (free S).card ≤ 3 then
    (if S.card = 8 then Finset.univ.filter (fun k => flip p k ∉ S) else coreT1 S p)
  else coreBig S p

/-- **The moves of `A_H`**: the coordinates a robot at `p` may flip when the occupied set is `S`,
in every position (the symmetrisation of `core`). -/
def ahFlips (S : Finset (W d)) (p : W d) : Finset (Fin d) := sym core S p

/-- **Equivariance**: the moves at `g p` in `g S` are the images of the moves at `p` in `S`. -/
theorem ahFlips_actSet (g : Auto d) (S : Finset (W d)) (p : W d) :
    ahFlips (actSet g S) (act g p) = (ahFlips S p).image g.perm :=
  sym_actSet core g S p

/-- The nodes a robot at `p` may be at after its activation. -/
def ahNext (S : Finset (W d)) (p : W d) : Finset (W d) :=
  if ahFlips S p = ∅ then {p} else (ahFlips S p).image (flip p)

theorem ahNext_actSet (g : Auto d) (S : Finset (W d)) (p : W d) :
    ahNext (actSet g S) (act g p) = (ahNext S p).image (act g) := by
  unfold ahNext
  rw [ahFlips_actSet]
  by_cases h : ahFlips S p = ∅
  · simp [h]
  · have h' : (ahFlips S p).image g.perm ≠ ∅ := by
      simpa [Finset.image_eq_empty] using h
    simp only [h, h', ↓reduceIte]
    rw [Finset.image_image, Finset.image_image]
    apply Finset.image_congr
    intro i _
    simp [Function.comp, act_flip]

/-! ## The rule -/

/-- The origin of a frame. -/
def zeroW : W d := fun _ => false

/-- **The robots' rule**: in its frame, with `F` the nodes it sees occupied, flip the least
coordinate `j` with `j ∈ ahFlips F 0`, or stay. -/
def ahRule : HRule where
  move d V :=
    if h : ∃ j, j ∈ ahFlips (Finset.univ.filter (fun z : W d => V z ≠ 0)) zeroW then
      some (Fin.find _ h)
    else none

/-- The occupied nodes of a configuration. -/
def occ {k : ℕ} (c : Fin k → W d) : Finset (W d) := Finset.univ.image c

theorem mem_occ {k : ℕ} (c : Fin k → W d) (x : W d) : x ∈ occ c ↔ ∃ j, c j = x := by
  simp [occ]

/-- What a robot at `p` sees occupied through the frame `π` (multiplicity `none`): the real
occupied set, pulled back by the frame. -/
theorem frame_occ {k : ℕ} (c : Fin k → W d) (p : W d) (π : Equiv.Perm (Fin d)) :
    Finset.univ.filter (fun z : W d => hview .none c p π z ≠ 0) =
      actSet (⟨π, p⟩ : Auto d)⁻¹ (occ c) := by
  ext z
  rw [Finset.mem_filter, mem_actSet, inv_inv, mem_occ, ← hframe_eq_act]
  simp only [Finset.mem_univ, true_and, hview, cap, hcount]
  constructor
  · intro h
    have : (Finset.univ.filter (fun j => c j = hframe p π z)).Nonempty := by
      rw [← Finset.card_pos]; omega
    obtain ⟨j, hj⟩ := this
    exact ⟨j, (Finset.mem_filter.1 hj).2⟩
  · rintro ⟨j, hj⟩
    have : 0 < (Finset.univ.filter (fun j => c j = hframe p π z)).card :=
      Finset.card_pos.2 ⟨j, by simp [hj]⟩
    omega

theorem unitW_eq_flip (j : Fin d) : unitW j = flip zeroW j := by
  funext i; simp [flip, zeroW]

/-- **Where the robot lands.**  Whatever the frame `π` the adversary picks, the robot at `p`
running `ahRule` moves to a node of `ahNext (occ c) p`. -/
theorem ahRule_dest {k : ℕ} (c : Fin k → W d) (p : W d) (π : Equiv.Perm (Fin d)) :
    hdest p π (ahRule.move d (hview .none c p π)) ∈ ahNext (occ c) p := by
  set σ : Auto d := ⟨π, p⟩
  have hp : act σ⁻¹ p = zeroW := by
    have : act σ zeroW = p := act_frame_zero p π
    rw [← this, act_inv_act]
  have hF : ahFlips (Finset.univ.filter (fun z : W d => hview .none c p π z ≠ 0)) zeroW =
      (ahFlips (occ c) p).image π.symm := by
    rw [frame_occ, ← hp, ahFlips_actSet]; rfl
  unfold ahRule
  simp only
  rw [hF]
  split_ifs with h
  · -- the robot moves, across `π j`
    have hj := Fin.find_spec h
    obtain ⟨i, hi, hij⟩ := Finset.mem_image.1 hj
    have hne : ahFlips (occ c) p ≠ ∅ := Finset.ne_empty_of_mem hi
    unfold ahNext
    simp only [hne, ↓reduceIte]
    refine Finset.mem_image.2 ⟨i, hi, ?_⟩
    show flip p i = hframe p π (unitW (Fin.find _ h))
    have hz : act σ zeroW = p := act_frame_zero p π
    rw [hframe_eq_act, unitW_eq_flip, act_flip, hz, ← hij]
    simp
  · -- no move in the frame, so none in the real configuration
    have hemp : ahFlips (occ c) p = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      exact h ⟨π.symm i, Finset.mem_image.2 ⟨i, hi, rfl⟩⟩
    unfold ahNext
    simp only [hemp, ↓reduceIte]
    simp [hdest]

/-- Every node of `ahNext S p` is `p` or one of its neighbours. -/
theorem mem_ahNext {S : Finset (W d)} {p q : W d} (h : q ∈ ahNext S p) :
    (ahFlips S p = ∅ ∧ q = p) ∨ ∃ i ∈ ahFlips S p, q = flip p i := by
  unfold ahNext at h
  split_ifs at h with hh
  · exact Or.inl ⟨hh, Finset.mem_singleton.1 h⟩
  · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
    exact Or.inr ⟨i, hi, rfl⟩

/-! ## The branches of `ahFlips` (the entry points of steps 3 and 4) -/

/-- The branch `core` takes depends only on invariants of `S`. -/
theorem core_actSet (g : Auto d) (S : Finset (W d)) (q : W d) :
    core (actSet g S) q =
      if S.card ≤ 1 then ∅
      else if (free S).card ≤ 3 then
        (if S.card = 8 then Finset.univ.filter (fun k => flip q k ∉ actSet g S)
         else coreT1 (actSet g S) q)
      else coreBig (actSet g S) q := by
  simp only [core, card_actSet, card_free_actSet]

/-- **Gathered**: nobody moves. -/
theorem ahFlips_gathered {S : Finset (W d)} (h : S.card ≤ 1) (p : W d) : ahFlips S p = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro j hj
  obtain ⟨g, hg⟩ := (mem_sym core S p j).1 hj
  simp only [core_actSet, h, ↓reduceIte] at hg
  simp at hg

theorem ahNext_gathered {S : Finset (W d)} (h : S.card ≤ 1) (p : W d) : ahNext S p = {p} := by
  unfold ahNext; rw [ahFlips_gathered h]; simp

/-- **Task T1** (`2 ≤ |S|`, `b ≤ 3`, `S` not a full `Q_3`): a move is the move of Figure 6 in
some position. -/
theorem mem_ahFlips_T1 {S : Finset (W d)} (h1 : ¬ S.card ≤ 1) (h3 : (free S).card ≤ 3)
    (h8 : S.card ≠ 8) (p : W d) (j : Fin d) :
    j ∈ ahFlips S p ↔ ∃ g : Auto d, g.perm j ∈ coreT1 (actSet g S) (act g p) := by
  unfold ahFlips; rw [mem_sym]
  simp only [core_actSet, h1, h3, h8, ↓reduceIte]

/-- **The full sub-cube `Q_3`** (`b ≤ 3`, `8` nodes): read as T8, leave it. -/
theorem mem_ahFlips_full3 {S : Finset (W d)} (h3 : (free S).card ≤ 3) (h8 : S.card = 8)
    (p : W d) (j : Fin d) : j ∈ ahFlips S p ↔ flip p j ∉ S := by
  unfold ahFlips; rw [mem_sym]
  simp only [core_actSet, h3, h8, ↓reduceIte, Nat.reduceLeDiff, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨g, hg⟩
    rwa [← act_flip, act_mem_actSet] at hg
  · intro hj; exact ⟨1, by simpa using hj⟩

/-- **Tasks T2–T8** (`b ≥ 4`): a move is a move of `coreBig` in some position. -/
theorem mem_ahFlips_big {S : Finset (W d)} (h4 : ¬ (free S).card ≤ 3) (p : W d) (j : Fin d) :
    j ∈ ahFlips S p ↔ ∃ g : Auto d, g.perm j ∈ coreBig (actSet g S) (act g p) := by
  have h1 : ¬ S.card ≤ 1 := by
    intro h
    apply h4
    have : free S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      obtain ⟨u, hu, v, hv, huv⟩ := (Finset.mem_filter.1 hi).2
      exact huv (by rw [Finset.card_le_one.1 h u hu v hv])
    simp [this]
  unfold ahFlips; rw [mem_sym]
  simp only [core_actSet, h1, h4, ↓reduceIte]

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeAH

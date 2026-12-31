module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10

@[expose] public section

/-!
# The 5-ring tower start: the robot on 3 moves, the pair robots may move either way

Piece of hub task 1403 (`RingRRUC.fiveTower_moveT`, itself a piece of 1375 `fiveTower_never`, [Navarra2025Oblivious] Theorem III.3, p.5; proof only sketched there for k = 5).  Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two on `0`, at least one on `1` and on `3`, any team (k >= 4).  No multiplicity detection, sequential round-robin scheduler (ONE fixed cyclic order for the whole run, orientation free per activation).  Views (frame `z`, node `p + sign o * z`): `V1 = {0,1,3}` and `V2 = {0,2,4}` are the two views of a robot of the pair `0, 1` (partner at `+1` resp. `-1`; `V1`/`fwd` and `V2`/`bwd` move toward the partner, `V1`/`bwd` and `V2`/`fwd` move away); `V3 = {0,2,3}` is the (symmetric) view of a robot on the isolated node, and here it moves (the adversary picks the side).

Case of this file: the pair robots have both options, toward the partner and away from it
(`move V1 = move V2 ≠ stay`).

Adversary (found and checked by lane 3 of hub 1403, `ownscratch/lane3/s1403/greedy.py`: no failure for
every a in 2..8, b, c in 1..8): the order lists the robots on `0`, then those on `3`, then those on `1`; a
robot of a pair node moves toward its partner if it shares its node and away from it if it is alone; no
robot is ever activated on the isolated node.  Invariant at the start of every cycle: the robots in
order sit as three blocks `[u]^p [u+3]^q [u+1]^r` (`p, q, r >= 1`, `u : ZMod 5`); one cycle maps
`(u; p, q, r)` to `(u+1; p-1, q, r+1)` if `p >= 2` and to `(u+4; q, r, 1)` if `p = 1`.  Every configuration
of the run occupies three nodes `{x, x+1, x+3}`, so the run never gathers.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-!
## Proof (hub task 1434)

| source | Lean name | status |
|---|---|---|
| [Navarra2025Oblivious] Thm III.3 (p.5), rule case: robot on 3 moves, pair robots free | `fiveTower_moveT_free` | PROVED |

The order `σ = Tuple.sort` of the start classes (`0`, then `3`, then `1`; `mtfCls`).  At round `t`,
read the robots in the order from the active index `t % k` (offset `mtfOff`): they sit as the blocks
`[u]` on offsets `[0, p)`, `[u+3]` on `[p, q)`, `[u+1]` on `[q, k)`, `1 ≤ p < q < k` (`mtfBlk`, state
`mtfSt`, invariant `mtfSt_inv`).  The active robot is on `u`, a pair node (partner `u+1`); its view is
`V1` (orientation `+1`) or `V2` (`-1`), and the rule gives the same non-stay move `m` in both
(`hF`, `hns`), so the orientation picks the side: toward `u+1` if `p ≥ 2` (state `(u, p-1, q-1)`),
away to `u+4` if `p = 1` (state `(u+3, q-1, k-1)`).  The robots on the isolated node are never
active, so `h3` is not used.  Every round occupies the three distinct nodes `u, u+3, u+1`, so the run
never gathers.  The per-activation invariant refines the per-cycle one of the stub docstring.
-/

/-- Round robin in the order `π`. -/
def mtfSched (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) : Schedule.RoundSchedule (Fin k) :=
  fun t => {π ⟨t % k, Nat.mod_lt t hk⟩}

/-- The schedule `mtfSched k hk π` is allowed by `axes` when `hs` says the scheduler is
sequential and `ho` says the order is round-robin. At round `t` it activates exactly the
single robot `π ⟨t % k, Nat.mod_lt t hk⟩`, so the active robot cycles through `π` in
order and every robot is activated again after at most `k` rounds. -/
theorem mtfSched_allows (axes : GatherAxes) (hs : axes.scheduler = .sequential)
    (ho : axes.order = .roundRobin) (k : ℕ) (hk : 0 < k) (π : Equiv.Perm (Fin k)) :
    axes.scheduler.allows axes.order (mtfSched k hk π) := by
  rw [hs, ho]
  refine ⟨⟨fun t => ⟨_, rfl⟩, ?_⟩, π, fun t j htj => ?_⟩
  · intro a t
    obtain ⟨t', ht', hmem⟩ := rrSchedule_fair k hk (π.symm a) t
    refine ⟨t', ht', ?_⟩
    simp only [rrSchedule, Set.mem_singleton_iff] at hmem
    simp only [mtfSched, Set.mem_singleton_iff]
    rw [← hmem]
    simp
  · have hj : (⟨t % k, Nat.mod_lt t hk⟩ : Fin k) = j := Fin.ext htj
    simp only [mtfSched, hj]

/-- The step of the round-robin index. -/
theorem mtf_step_mod (k t : ℕ) (hk : 0 < k) :
    ((t + 1) % k = t % k + 1 ∧ t % k + 1 < k) ∨ ((t + 1) % k = 0 ∧ t % k + 1 = k) := by
  have ha := Nat.mod_lt t hk
  rw [Nat.add_mod]
  rcases Nat.lt_or_ge 1 k with h1 | h1
  · rw [Nat.mod_eq_of_lt h1]
    by_cases h : t % k + 1 < k
    · exact Or.inl ⟨Nat.mod_eq_of_lt h, h⟩
    · have he : t % k + 1 = k := by omega
      exact Or.inr ⟨by rw [he, Nat.mod_self], he⟩
  · have hk1 : k = 1 := by omega
    subst hk1
    right
    simp [Nat.mod_one]

/-- A threshold of a monotone function on `Fin k`. -/
theorem mtf_threshold {k : ℕ} (g : Fin k → ℕ) (hg : Monotone g) (v : ℕ) :
    ∃ p, p ≤ k ∧ ∀ d : Fin k, (g d ≤ v ↔ d.val < p) := by
  classical
  have hex : ∃ m, m = k ∨ ∃ h : m < k, v < g ⟨m, h⟩ := ⟨k, Or.inl rfl⟩
  refine ⟨Nat.find hex, ?_, fun d => ⟨fun hd => ?_, fun hd => ?_⟩⟩
  · exact Nat.find_min' hex (Or.inl rfl)
  · by_contra hlt
    replace hlt := Nat.le_of_not_lt hlt
    rcases Nat.find_spec hex with he | ⟨h, hv⟩
    · omega
    · have : g ⟨Nat.find hex, h⟩ ≤ g d := hg (Fin.mk_le_of_le_val hlt)
      omega
  · have := Nat.find_min hex hd
    by_contra hv
    replace hv := Nat.lt_of_not_le hv
    exact this (Or.inr ⟨d.isLt, hv⟩)

/-- The nodes of the three blocks. -/
def mtfBlk (s : ZMod 5 × ℕ × ℕ) (d : ℕ) : ZMod 5 :=
  if d < s.2.1 then s.1 else if d < s.2.2 then s.1 + 3 else s.1 + 1

/-- One step of the block state `(u, p, q)` (blocks `[0,p)`, `[p,q)`, `[q,k)`). -/
def mtfNext (k : ℕ) (s : ZMod 5 × ℕ × ℕ) : ZMod 5 × ℕ × ℕ :=
  if 2 ≤ s.2.1 then (s.1, s.2.1 - 1, s.2.2 - 1) else (s.1 + 3, s.2.2 - 1, k - 1)

/-- The block state at round `t`. -/
def mtfSt (k : ℕ) (s0 : ZMod 5 × ℕ × ℕ) : ℕ → ZMod 5 × ℕ × ℕ
  | 0 => s0
  | t + 1 => mtfNext k (mtfSt k s0 t)

/-- The block-state bounds are preserved by `mtfSt`. If the initial state `s0` satisfies
`h0`, namely `1 ≤ s0.2.1`, `s0.2.1 < s0.2.2` and `s0.2.2 < k` (so the first block is
nonempty and the two cut points are strictly increasing and below `k`), then every iterate
`(mtfSt k s0 t)` satisfies the same three bounds, for every `t`. -/
theorem mtfSt_inv (k : ℕ) (s0 : ZMod 5 × ℕ × ℕ) (h0 : 1 ≤ s0.2.1 ∧ s0.2.1 < s0.2.2 ∧ s0.2.2 < k)
    (t : ℕ) : 1 ≤ (mtfSt k s0 t).2.1 ∧ (mtfSt k s0 t).2.1 < (mtfSt k s0 t).2.2 ∧
      (mtfSt k s0 t).2.2 < k := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    simp only [mtfSt, mtfNext]
    split_ifs with h <;> simp only <;> omega

/-- The offset of a robot in the order, counted from the active index `i`. -/
def mtfOff (k i a : ℕ) : ℕ := if i ≤ a then a - i else a + k - i

/-- The class of a start node in the order: `0`, then `3`, then `1`. -/
def mtfCls (x : ZMod 5) : ℕ := if x = 0 then 0 else if x = 3 then 1 else 2

/-- For a start node `x` in `{0, 1, 3}`, the class `mtfCls x` records its position in the
order: class `0` exactly for `x = 0`, class `1` exactly for `x = 3`, and class `2`
exactly for `x = 1`. The hypothesis `x = 0 ∨ x = 1 ∨ x = 3` is needed because `mtfCls`
sends every other node to `2`, colliding with the class of `1`. -/
theorem mtfCls_spec : ∀ x : ZMod 5, (x = 0 ∨ x = 1 ∨ x = 3) →
    ((mtfCls x = 0 ↔ x = 0) ∧ (mtfCls x = 1 ↔ x = 3) ∧ (mtfCls x = 2 ↔ x = 1)) := by decide

/-- Every class value is at most `2`: `mtfCls x` is `0`, `1` or `2` for every
`x : ZMod 5`, since the definition returns only those three values. -/
theorem mtfCls_le : ∀ x : ZMod 5, mtfCls x ≤ 2 := by decide

/-- Arithmetic and distinctness facts for the three block nodes on `ZMod 5`, for any
base node `u`: shifting twice by `3` gives `u + 1`, shifting by `3` then by `1` gives
`u + 4`, and `u`, `u + 3` and `u + 1` are pairwise distinct. -/
theorem mtf_ring1 : ∀ u : ZMod 5, u + 3 + 3 = u + 1 ∧ u + 3 + 1 = u + 4 ∧ u ≠ u + 3 ∧
    u ≠ u + 1 ∧ u + 3 ≠ u + 1 := by decide

/-- The view of a robot at node `u` under orientation `sign true = 1`: the frame offsets
`z` whose node `u + z` is one of the occupied nodes `u`, `u + 3`, `u + 1` are exactly
`z ∈ {0, 1, 3}`. Hence the indicator function on the left equals the indicator of
`{0, 1, 3}` on the right. -/
theorem mtf_vt (u : ZMod 5) :
    (fun z : ZMod 5 => if (u + sign true * z = u ∨ u + sign true * z = u + 3 ∨
      u + sign true * z = u + 1) then 1 else 0) =
      fun z => if z = 0 ∨ z = 1 ∨ z = 3 then (1 : ℕ) else 0 := by
  funext z
  refine if_congr ?_ rfl rfl
  revert z u
  decide

/-- The view of a robot at node `u` under orientation `sign false = -1`: the frame offsets
`z` whose node `u - z` is one of the occupied nodes `u`, `u + 3`, `u + 1` are exactly
`z ∈ {0, 2, 4}` (since `u - 2 = u + 3` and `u - 4 = u + 1` in `ZMod 5`). Hence the
indicator function on the left equals the indicator of `{0, 2, 4}` on the right. -/
theorem mtf_vf (u : ZMod 5) :
    (fun z : ZMod 5 => if (u + sign false * z = u ∨ u + sign false * z = u + 3 ∨
      u + sign false * z = u + 1) then 1 else 0) =
      fun z => if z = 0 ∨ z = 2 ∨ z = 4 then (1 : ℕ) else 0 := by
  funext z
  refine if_congr ?_ rfl rfl
  revert z u
  decide

/-- The two destination nodes for a non-stay move `m` from `u`, with the orientation
chosen from `m` itself. Choosing orientation `decide (m = .fwd)` (so `sign` is `1` for
`.fwd` and `-1` for `.bwd`) makes `sign * m.delta = 1`, landing at `u + 1`, the partner
node. Choosing orientation `decide (m = .bwd)` makes `sign * m.delta = -1`, landing at
`u + 4 = u - 1`, away from the partner. The hypothesis `hm : m ≠ .stay` excludes the
case `m.delta = 0`. -/
theorem mtf_target (u : ZMod 5) (m : Move) (hm : m ≠ .stay) :
    u + sign (decide (m = .fwd)) * (m.delta : ZMod 5) = u + 1 ∧
      u + sign (decide (m = .bwd)) * (m.delta : ZMod 5) = u + 4 := by
  revert u
  cases m
  · exact absurd rfl hm
  · decide
  · decide

/-- **The 5-ring tower start, pair robots free** ([Navarra2025Oblivious] Theorem III.3). The robot on `3` moves; a pair robot may move toward or away from its partner. -/
theorem fiveTower_moveT_free (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hF : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0))
    (hns : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) ≠ .stay) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  obtain ⟨wn, w3, wst⟩ := w
  change wn = 5 at h5
  subst h5
  dsimp only at hn h3 hF hns
  obtain ⟨hall, ⟨r0, -, -, hr0, -⟩, ⟨b1, hb1⟩, ⟨c3, hc3⟩⟩ := hn
  have hk : 0 < alg.robots := Nat.lt_of_le_of_lt (Nat.zero_le _) r0.isLt
  -- the order: robots on 0, then on 3, then on 1
  let f : Fin alg.robots → ℕ := fun j => mtfCls (wst alg.robots j)
  let σ : Equiv.Perm (Fin alg.robots) := Tuple.sort f
  have hmono : Monotone (f ∘ σ) := Tuple.monotone_sort f
  obtain ⟨p0, -, hp0⟩ := mtf_threshold (f ∘ σ) hmono 0
  obtain ⟨q0, -, hq0⟩ := mtf_threshold (f ∘ σ) hmono 1
  have hcls : ∀ j, (f j = 0 ↔ wst alg.robots j = 0) ∧ (f j = 1 ↔ wst alg.robots j = 3) ∧ (f j = 2 ↔ wst alg.robots j = 1) := by
    intro j
    exact mtfCls_spec _ (hall j)
  have hfσ : ∀ d : Fin alg.robots, f (σ d) ≤ 2 := by
    intro d
    exact mtfCls_le _
  have hin : 1 ≤ p0 ∧ p0 < q0 ∧ q0 < alg.robots := by
    have e0 := (hp0 (σ.symm r0)).1 (by simp [(hcls r0).1.2 hr0])
    have e3a := (hq0 (σ.symm c3)).1 (by simp [(hcls c3).2.1.2 hc3])
    have e3b : ¬ (σ.symm c3).val < p0 := fun h => by
      have := (hp0 (σ.symm c3)).2 h
      simp [(hcls c3).2.1.2 hc3] at this
    have e1 : ¬ (σ.symm b1).val < q0 := fun h => by
      have := (hq0 (σ.symm b1)).2 h
      simp [(hcls b1).2.2.2 hb1] at this
    have := (σ.symm b1).isLt
    omega
  let st : ℕ → ZMod 5 × ℕ × ℕ := mtfSt alg.robots ((0 : ZMod 5), p0, q0)
  have hinv : ∀ t, 1 ≤ (st t).2.1 ∧ (st t).2.1 < (st t).2.2 ∧ (st t).2.2 < alg.robots :=
    mtfSt_inv alg.robots _ hin
  let off : ℕ → Fin alg.robots → ℕ := fun t j => mtfOff alg.robots (t % alg.robots) (σ.symm j).val
  let P : ℕ → Fin alg.robots → ZMod 5 := fun t j => mtfBlk (st t) (off t j)
  let m : Move := alg.move 5 (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0)
  let ori : ℕ → Fin alg.robots → Bool := fun t _ =>
    if 2 ≤ (st t).2.1 then decide (m = .fwd) else decide (m = .bwd)
  have hoffk : ∀ t j, off t j < alg.robots := by
    intro t j
    have := Nat.mod_lt t hk
    have := (σ.symm j).isLt
    simp only [off, mtfOff]
    split_ifs <;> omega
  -- the robot at offset d
  have hrob : ∀ t d, d < alg.robots → ∃ j, off t j = d := by
    intro t d hd
    have hi := Nat.mod_lt t hk
    refine ⟨σ ⟨(t % alg.robots + d) % alg.robots, Nat.mod_lt _ hk⟩, ?_⟩
    simp only [off, mtfOff, Equiv.symm_apply_apply]
    by_cases hlt : t % alg.robots + d < alg.robots
    · rw [Nat.mod_eq_of_lt hlt]
      split_ifs <;> omega
    · rw [Nat.mod_eq_sub_mod (show alg.robots ≤ t % alg.robots + d by omega),
        Nat.mod_eq_of_lt (show t % alg.robots + d - alg.robots < alg.robots by omega)]
      split_ifs <;> omega
  -- occupancy
  have hocc : ∀ t x, (x = (st t).1 ∨ x = (st t).1 + 3 ∨ x = (st t).1 + 1) ↔ ∃ j, P t j = x := by
    intro t x
    obtain ⟨i1, i2, i3⟩ := hinv t
    constructor
    · rintro (rfl | rfl | rfl)
      · obtain ⟨j, hj⟩ := hrob t 0 (by omega)
        exact ⟨j, by simp only [P, mtfBlk, hj]; rw [ite_eq_left (by omega)]⟩
      · obtain ⟨j, hj⟩ := hrob t (st t).2.1 (by omega)
        exact ⟨j, by simp only [P, mtfBlk, hj]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]⟩
      · obtain ⟨j, hj⟩ := hrob t (st t).2.2 (by omega)
        exact ⟨j, by simp only [P, mtfBlk, hj]; rw [ite_eq_right (by omega), ite_eq_right (by omega)]⟩
    · rintro ⟨j, rfl⟩
      simp only [P, mtfBlk]
      split_ifs <;> simp
  -- the offsets after one round
  have hoffs : ∀ t j, (off t j = 0 ∧ off (t + 1) j = alg.robots - 1) ∨
      (1 ≤ off t j ∧ off (t + 1) j = off t j - 1) := by
    intro t j
    have hi := Nat.mod_lt t hk
    have ha := (σ.symm j).isLt
    simp only [off, mtfOff]
    rcases mtf_step_mod alg.robots t hk with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;> split_ifs <;> omega
  have hactive : ∀ t j, j = σ ⟨t % alg.robots, Nat.mod_lt t hk⟩ ↔ off t j = 0 := by
    intro t j
    have hi := Nat.mod_lt t hk
    have ha := (σ.symm j).isLt
    constructor
    · rintro rfl
      simp [off, mtfOff]
    · intro h
      simp only [off, mtfOff] at h
      have : (σ.symm j).val = t % alg.robots := by split_ifs at h <;> omega
      rw [← Equiv.apply_symm_apply σ j]
      congr 1
      exact Fin.ext this
  have hmove : ∀ (u : ZMod 5) (o : Bool),
      alg.move 5 (fun z : ZMod 5 => if (u + sign o * z = u ∨ u + sign o * z = u + 3 ∨
        u + sign o * z = u + 1) then 1 else 0) = m := by
    intro u o
    cases o
    · rw [mtf_vf]; exact hF.symm
    · rw [mtf_vt]
  refine ⟨⟨P, mtfSched alg.robots hk σ, ori, ?_, ?_, ?_, mtfSched_allows axes hs ho alg.robots hk σ⟩, ?_⟩
  · -- start
    funext j
    have hd := (σ.symm j).isLt
    have e1 := hp0 (σ.symm j)
    have e2 := hq0 (σ.symm j)
    have hfj : (f ∘ σ) (σ.symm j) = f j := by simp
    rw [hfj] at e1 e2
    have hc := hcls j
    show mtfBlk ((0 : ZMod 5), p0, q0) (mtfOff alg.robots (0 % alg.robots) (σ.symm j).val) = wst alg.robots j
    simp only [Nat.zero_mod, mtfOff, Nat.zero_le, ↓reduceIte, Nat.sub_zero, mtfBlk]
    rcases hall j with h | h | h
    · have : f j = 0 := hc.1.2 h
      rw [ite_eq_left (e1.1 (by omega))]; exact h.symm
    · have : f j = 2 := hc.2.2.2 h
      rw [ite_eq_right (fun h' => by have := e1.2 h'; omega), ite_eq_right (fun h' => by have := e2.2 h'; omega)]
      rw [h]; simp
    · have : f j = 1 := hc.2.1.2 h
      rw [ite_eq_right (fun h' => by have := e1.2 h'; omega), ite_eq_left (e2.1 (by omega))]
      rw [h]; simp
  · -- active step
    intro t j hj
    simp only [mtfSched, Set.mem_singleton_iff] at hj
    have h0 : off t j = 0 := (hactive t j).1 hj
    rw [hm]
    obtain ⟨i1, i2, i3⟩ := hinv t
    have hpj : P t j = (st t).1 := by
      simp only [P, mtfBlk, h0]; rw [ite_eq_left (by omega)]
    have hk1 : off (t + 1) j = alg.robots - 1 := by
      rcases hoffs t j with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · omega
    have hv := tower5_view_indicator (P t) _ (hocc t) (P t j) (ori t j)
    simp only [dest]
    rw [hv, hpj, hmove]
    have htg := mtf_target (st t).1 m hns
    show mtfBlk (st (t + 1)) (off (t + 1) j) = _
    rw [hk1]
    show mtfBlk (mtfNext alg.robots (st t)) (alg.robots - 1) = _
    simp only [mtfNext, mtfBlk, ori]
    by_cases h2 : 2 ≤ (st t).2.1
    · simp only [h2, ↓reduceIte]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      exact htg.1.symm
    · simp only [h2, ↓reduceIte]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [htg.2, (mtf_ring1 _).2.1]
  · -- idle step
    intro t j hj
    simp only [mtfSched, Set.mem_singleton_iff] at hj
    have hne : off t j ≠ 0 := fun h => hj ((hactive t j).2 h)
    obtain ⟨i1, i2, i3⟩ := hinv t
    have hd := hoffk t j
    have h1 : off (t + 1) j = off t j - 1 := by
      rcases hoffs t j with ⟨h, _⟩ | ⟨_, h⟩
      · exact absurd h hne
      · exact h
    show mtfBlk (st (t + 1)) (off (t + 1) j) = mtfBlk (st t) (off t j)
    rw [h1]
    show mtfBlk (mtfNext alg.robots (st t)) (off t j - 1) = _
    simp only [mtfNext, mtfBlk]
    by_cases h2 : 2 ≤ (st t).2.1
    · simp only [h2, ↓reduceIte]
      split_ifs <;> first | rfl | omega
    · simp only [h2, ↓reduceIte]
      have hp1 : (st t).2.1 = 1 := by omega
      split_ifs <;> first | rfl | omega | exact (mtf_ring1 _).1
  · -- never gathered
    apply not_gathers_of_forall
    intro t hg
    obtain ⟨j1, hj1⟩ := (hocc t (st t).1).1 (Or.inl rfl)
    obtain ⟨j2, hj2⟩ := (hocc t ((st t).1 + 1)).1 (Or.inr (Or.inr rfl))
    have := hg j1 j2
    simp only at this
    rw [hj1, hj2] at this
    exact (mtf_ring1 _).2.2.2.1 this


end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

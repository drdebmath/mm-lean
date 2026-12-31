module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.Common
public import MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC.Shared.Helpers10

@[expose] public section

/-!
# The 5-ring tower start, the robot on 3 moves, a pair robot may stay: case OneSStayIn

Piece of hub task 1402 (`RingRRUC.fiveTower_moveS`, [Navarra2025Oblivious] Theorem III.3, p.5).
Normalised start on the 5-ring: every robot on `0`, `1` or `3`, at least two robots on `0`, at
least one on `1` and on `3`; no multiplicity detection, sequential round robin (ONE cyclic order
for the whole run, chosen by the adversary; orientation free per activation).  Views (frame `z`,
node `p + sign o * z`): `V1 = {0,1,3}`, `V2 = {0,2,4}` (pair robots), `V3 = {0,2,3}` (robot on `3`).
Here `V3` moves (the adversary picks the side) and a pair robot can be made to stay (`hS`).

Case: one robot on `3`; centre view `S = {-1,0,1}` stays; the end views `E = {0,1,2}`, `E' = {0,-1,-2}` never stay, and an end robot can be sent inward.
After the first robot on `3` moves (to `4`, say), the occupied nodes are three consecutive nodes
`4, 0, 1` (one robot on `3`: centre view `S = {-1,0,1}` on `0`, end views `E = {0,1,2}` /
`E' = {0,-1,-2}` on `4` and `1`) or four nodes with hole `2` (two or more on `3`: every robot
sees the hole behind it at distance one, `F1`, or two, `F2`, in a suitable frame).
WARNING: the sibling from-start theorems (`threeConsecutive_never`, `fiveFour_never`) cannot be
chained after a prefix, because the round-robin order is fixed from round 0: build the
adversary directly (closed-form positions plus an invariant, as in `RingRRUC/FullTower.lean`,
`RingRRUC/FiveTowerToggle.lean`), or prove a continuation lemma here.  Helpers proved in
`RingRRUC/FiveTowerMoveS.lean` (`mvs_view`, `mvs_stay_of`, `mvsSched_allows`, `mvs_oneMove`,
`mvs_to4`) show the pattern; copy what you need (do not import that file: it imports this one).
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-!
| Source | Lean name | Status |
| --- | --- | --- |
| Navarra2025Oblivious, Theorem III.3(a), p. 5 | `fiveTowerMoveS_oneSStayIn` | PROVED for the case above, with any team satisfying the start hypotheses |
-/

/-- The view of a pair robot whose occupied nodes are exactly the two nodes at offsets `0` and `1` in the current frame. It returns `1` when `z = 0` or `z = 1`, and `0` otherwise. -/
def sis_pairView {n : ℕ} (z : ZMod n) : ℕ := if z = 0 ∨ z = 1 then 1 else 0

/-- If the occupied nodes are exactly `c j` and `c j + sign o`, as stated by `hP`, then robot `j`, with orientation `o`, sees the pair view `sis_pairView`. -/
private theorem sis_view_pair {alg : RingProgram} {n : ℕ} (c : Fin alg.robots → ZMod n)
    (j : Fin alg.robots) (o : Bool)
    (hP : ∀ x, x = c j ∨ x = c j + sign o ↔ ∃ i, c i = x) :
    view .none c (c j) o = sis_pairView := by
  rw [tower5_view_indicator c _ hP]
  funext z
  cases o <;> simp [sis_pairView, sign]

/-- The numeral facts used on `ZMod 5`: `0`, `1` and `3` are pairwise distinct, `4` differs from `0` and `1`, stepping from `0` with `sign false` gives `4`, stepping from `4` with `sign true` gives `0`, `3 + 1 = 4`, and for every orientation `o`, `sign o * (-1) ≠ sign o`. -/
private theorem sis_numerals : ∀ n, n = 5 →
    (0 : ZMod n) ≠ 3 ∧ (1 : ZMod n) ≠ 3 ∧ (0 : ZMod n) ≠ 1 ∧
    (4 : ZMod n) ≠ 0 ∧ (4 : ZMod n) ≠ 1 ∧
    (0 : ZMod n) + sign false = 4 ∧ (4 : ZMod n) + sign true = 0 ∧
    (3 : ZMod n) + 1 = 4 ∧
    (∀ o : Bool, (sign o : ZMod n) * (-1) ≠ sign o) := by
  rintro n rfl
  decide

/-- A step that gathers must start with every inactive robot on one adjacent node.
If the adjacent-pair view allows stay or an outward move, that step can be avoided. -/
private theorem sis_safe {n : ℕ} (h5 : n = 5) (alg : RingProgram)
    (hpair : alg.move n sis_pairView ≠ .fwd) (c : Fin alg.robots → ZMod n)
    (j : Fin alg.robots) :
    ∃ o : Bool, ¬ Gathered c → ¬ Gathered (Function.update c j (dest .none alg c o j)) := by
  classical
  by_cases h : Gathered (Function.update c j (dest .none alg c true j))
  · set y := dest .none alg c true j with hy
    have he (i) (hi : i ≠ j) : c i = y := by
      simpa [Function.update_of_ne hi] using h i j
    by_cases hg : Gathered c
    · exact ⟨true, fun hn => (hn hg).elim⟩
    have hne : c j ≠ y := by
      intro hjy
      have hall (i) : c i = y := by
        by_cases hi : i = j
        · simpa [hi] using hjy
        · exact he _ hi
      exact hg (fun i i' => (hall i).trans (hall i').symm)
    have hh : ∃ o : Bool, y = c j + sign o := by
      unfold y dest
      cases hd : alg.move n (view .none c (c j) true)
      · exact False.elim (hne (by simp [hy, dest, hd, Move.delta]))
      · exact ⟨true, by simp [Move.delta]⟩
      · exact ⟨false, by simp [Move.delta, sign]⟩
    obtain ⟨o, ho⟩ := hh
    obtain ⟨i, hi⟩ : ∃ i, i ≠ j := by
      by_contra! h
      exact hg (fun i i' => by rw [h i, h i'])
    have hP (x) : x = c j ∨ x = c j + sign o ↔ ∃ i, c i = x := by
      rw [← ho]
      constructor
      · rintro (rfl | rfl)
        · exact ⟨j, rfl⟩
        · exact ⟨i, he i hi⟩
      · rintro ⟨i', rfl⟩
        by_cases hi' : i' = j
        · exact Or.inl (congrArg c hi')
        · exact Or.inr (he i' hi')
    refine ⟨o, fun _ hG => ?_⟩
    have hdest : dest .none alg c o j = y := by
      simpa [Function.update_of_ne hi, he i hi] using hG j i
    rw [dest, sis_view_pair c j o hP, ho] at hdest
    have hd := add_left_cancel hdest
    cases hm : alg.move n sis_pairView with
    | stay => exact hne (by rw [ho, ← hd]; simp [hm, Move.delta])
    | fwd => exact hpair hm
    | bwd =>
      obtain ⟨_, _, _, _, _, _, _, _, hne'⟩ := sis_numerals n h5
      exact hne' o (by simpa [hm, Move.delta] using hd)
  · exact ⟨true, fun _ => h⟩

/-- For `n = 5`, the indicator of the occupied set `{0, 1, 3}` in the frame at node `0` is `z ∈ {0, 1, 3}` when the orientation is `true` and `z ∈ {0, 2, 4}` when it is `false`; in the frame at node `3`, for either orientation `o`, it is `z ∈ {0, 2, 3}`. -/
private theorem sis_initial_geometry : ∀ n, n = 5 →
    (∀ z : ZMod n,
      (if ((0 : ZMod n) + sign true * z = 0 ∨ (0 : ZMod n) + sign true * z = 1 ∨
        (0 : ZMod n) + sign true * z = 3) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) ∧
    (∀ z : ZMod n,
      (if ((0 : ZMod n) + sign false * z = 0 ∨ (0 : ZMod n) + sign false * z = 1 ∨
        (0 : ZMod n) + sign false * z = 3) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) ∧
    (∀ (o : Bool) (z : ZMod n),
      (if ((3 : ZMod n) + sign o * z = 0 ∨ (3 : ZMod n) + sign o * z = 1 ∨
        (3 : ZMod n) + sign o * z = 3) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) := by
  rintro n rfl
  decide

/-- For `n = 5`, the indicator of the occupied set `{4, 0, 1}` in the frame at node `0` with orientation `true` is `z ∈ {-1, 0, 1}`; in the frame at node `1` it is `z ∈ {0, 1, 2}` with orientation `false` and `z ∈ {0, -1, -2}` with orientation `true`. -/
private theorem sis_triple_geometry : ∀ n, n = 5 →
    (∀ z : ZMod n,
      (if ((0 : ZMod n) + sign true * z = 4 ∨ (0 : ZMod n) + sign true * z = 0 ∨
        (0 : ZMod n) + sign true * z = 1) then 1 else 0 : ℕ) =
        if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) ∧
    (∀ z : ZMod n,
      (if ((1 : ZMod n) + sign false * z = 4 ∨ (1 : ZMod n) + sign false * z = 0 ∨
        (1 : ZMod n) + sign false * z = 1) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) ∧
    (∀ z : ZMod n,
      (if ((1 : ZMod n) + sign true * z = 4 ∨ (1 : ZMod n) + sign true * z = 0 ∨
        (1 : ZMod n) + sign true * z = 1) then 1 else 0 : ℕ) =
        if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) := by
  rintro n rfl
  decide

/-- The robot activated at round `t` under the round-robin permutation `π`: the robot `π ⟨t % k, _⟩`, so the activation order cycles through `π` in order. -/
def sis_act {k : ℕ} (hk : 0 < k) (π : Equiv.Perm (Fin k)) (t : ℕ) : Fin k :=
  π ⟨t % k, Nat.mod_lt _ hk⟩

/-- The positions produced by activating `sis_act hk π t` at each round `t`, starting from `c0`. At round `t + 1` only the active robot moves, to `dest .none alg` at the current position, using the orientation `orient t` supplies for that round and robot. -/
noncomputable def sis_pos {n : ℕ} (alg : RingProgram) (hk : 0 < alg.robots)
    (π : Equiv.Perm (Fin alg.robots)) (c0 : Fin alg.robots → ZMod n)
    (orient : ℕ → (Fin alg.robots → ZMod n) → Fin alg.robots → Bool) :
    ℕ → Fin alg.robots → ZMod n
  | 0 => c0
  | t + 1 => Function.update (sis_pos alg hk π c0 orient t) (sis_act hk π t)
      (dest .none alg (sis_pos alg hk π c0 orient t)
        (orient t (sis_pos alg hk π c0 orient t) (sis_act hk π t)) (sis_act hk π t))

/-- The execution on axes `axes` (with multiplicity `.none`, scheduler `.sequential` and order `.roundRobin`, as `hm`, `hs` and `ho` state) whose positions are `sis_pos` from the instance start `w.start alg.robots`, whose active set at round `t` is the singleton `{sis_act hk π t}`, and whose orientations come from `orient`. -/
noncomputable def sis_exec (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin) (alg : RingProgram)
    (w : RingInstance) (hk : 0 < alg.robots) (π : Equiv.Perm (Fin alg.robots))
    (orient : ℕ → (Fin alg.robots → ZMod w.n) → Fin alg.robots → Bool) :
    Execution axes w alg where
  pos := sis_pos alg hk π (w.start alg.robots) orient
  active t := {sis_act hk π t}
  orient t := orient t (sis_pos alg hk π (w.start alg.robots) orient t)
  start := rfl
  step_active t j hj := by
    rw [Set.mem_singleton_iff] at hj
    subst j
    rw [hm, sis_pos, Function.update_self]
  step_idle t j hj := by
    rw [sis_pos, Function.update_of_ne (show j ≠ sis_act hk π t from hj)]
  sched := by
    rw [hs, ho]
    refine ⟨⟨fun t => ⟨_, rfl⟩, ?_⟩, π, fun t j htj => ?_⟩
    · intro a t
      obtain ⟨u, htu, hu⟩ := rrSchedule_fair _ hk (π.symm a) t
      have hu' : (⟨u % alg.robots, Nat.mod_lt u hk⟩ : Fin alg.robots) = π.symm a := by
        exact (Set.mem_singleton_iff.mp hu).symm
      exact ⟨u, htu, by simp [sis_act, hu']⟩
    · change ({sis_act hk π t} : Set (Fin alg.robots)) = {π j}
      rw [sis_act, show (⟨t % alg.robots, Nat.mod_lt t hk⟩ : Fin alg.robots) = j from Fin.ext htj]

/-- When `3 ≤ k` and `a`, `d` and `b` are pairwise distinct (`had`, `hab` and `hdb`), there is a permutation `π` of `Fin k` sending `⟨0, _⟩` to `a`, `⟨1, _⟩` to `d` and `⟨2, _⟩` to `b`, so these three robots are activated first, in that order. -/
private theorem sis_perm {k : ℕ} (hk : 3 ≤ k) (a d b : Fin k) (had : a ≠ d)
    (hab : a ≠ b) (hdb : d ≠ b) :
    ∃ π : Equiv.Perm (Fin k),
      π ⟨0, by omega⟩ = a ∧ π ⟨1, by omega⟩ = d ∧ π ⟨2, by omega⟩ = b := by
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  let i₂ : Fin k := ⟨2, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  let p := Equiv.swap i₀ a
  have h0 : p i₀ = a := Equiv.swap_apply_left _ _
  let q := p.trans (Equiv.swap (p i₁) d)
  have hq0 : q i₀ = a := by
    change Equiv.swap (p i₁) d (p i₀) = a
    rw [Equiv.swap_apply_of_ne_of_ne (fun h => h01 (p.injective h)) (h0.trans_ne had), h0]
  have hq1 : q i₁ = d := Equiv.swap_apply_left _ _
  let π := q.trans (Equiv.swap (q i₂) b)
  refine ⟨π, ?_, ?_, Equiv.swap_apply_left _ _⟩
  · change Equiv.swap (q i₂) b (q i₀) = a
    rw [Equiv.swap_apply_of_ne_of_ne (fun h => h02 (q.injective h)) (hq0.trans_ne hab), hq0]
  · change Equiv.swap (q i₂) b (q i₁) = d
    rw [Equiv.swap_apply_of_ne_of_ne (fun h => h12 (q.injective h)) (hq1.trans_ne hdb), hq1]

/-- A configuration `c` is a pair configuration when every robot is on node `4` or node `0` and the configuration is not gathered. -/
def sis_pair {n k : ℕ} (c : Fin k → ZMod n) : Prop :=
  (∀ i, c i = 4 ∨ c i = 0) ∧ ¬ Gathered c

/-- If `n = 5`, the program moves forward on `sis_pairView` (`hf`) and `c` is a pair configuration (`hP`), then the robot `j` moves between the two occupied nodes: with the orientation `decide (c j = 4)`, its destination is `0` when `c j = 4` and `4` otherwise. -/
private theorem sis_pair_dest {n : ℕ} (h5 : n = 5) (alg : RingProgram)
    (hf : alg.move n sis_pairView = .fwd) (c : Fin alg.robots → ZMod n)
    (hP : sis_pair c) (j : Fin alg.robots) :
    dest .none alg c (decide (c j = 4)) j = if c j = 4 then 0 else 4 := by
  obtain ⟨_, _, _, h40, _, h04, h40', _, _⟩ := sis_numerals n h5
  have opposite (o : Bool) (x : ZMod n) (hx : c j + sign o = x)
      (hc : ∀ i, c i = c j ∨ c i = x) :
      ∀ y, y = c j ∨ y = c j + sign o ↔ ∃ i, c i = y := by
    rw [hx]
    have hn : ∃ i, c i = x := by
      by_contra! he
      have hh (i) := (hc i).resolve_right (he i)
      exact hP.2 (fun i i' => (hh i).trans (hh i').symm)
    intro y
    constructor
    · rintro (rfl | rfl)
      · exact ⟨j, rfl⟩
      · exact hn
    · rintro ⟨i, rfl⟩
      exact hc i
  rcases hP.1 j with hj | hj
  · have hp := opposite true 0 (hj ▸ h40') (fun i => by rw [hj]; exact hP.1 i)
    rw [decide_eq_true hj, ite_eq_left hj, dest, sis_view_pair c j true hp,
      hf, Move.delta, mul_one, hj, h40']
  · have hj4 := hj.trans_ne h40.symm
    have hp := opposite false 4 (hj ▸ h04) (fun i => by rw [hj]; exact (hP.1 i).symm)
    rw [decide_eq_false_iff_not.mpr hj4, ite_eq_right hj4, dest, sis_view_pair c j false hp,
      hf, Move.delta, mul_one, hj, h04]

/-- Track three consecutive robots in the order. Starting with the first and third
on one node and the second on the other, each of their activations leaves an
opposite pair and their three activations restore the equality pattern. -/
def sis_tracked {n k : ℕ} (a d b : Fin k) (r : ℕ) (c : Fin k → ZMod n) : Prop :=
  if r = 1 then c a = c d ∧ c b ≠ c d
  else if r = 2 then c b = c d ∧ c a ≠ c b
  else c a = c b ∧ c a ≠ c d

/-- A configuration satisfying the tracked pattern `sis_tracked a d b r c` for some phase `r` is not gathered: in each phase, two of `a`, `d` and `b` occupy distinct nodes. -/
private theorem sis_tracked_ne {n k : ℕ} {a d b : Fin k} {r : ℕ} {c : Fin k → ZMod n}
    (h : sis_tracked a d b r c) : ¬ Gathered c := by
  intro hg
  unfold sis_tracked at h
  split_ifs at h
  · exact h.2 (hg b d)
  · exact h.2 (hg a b)
  · exact h.2 (hg a d)

private theorem sis_track_step {n k : ℕ} (hk : 3 ≤ k) {a d b : Fin k}
    (had : a ≠ d) (hab : a ≠ b) (hdb : d ≠ b) (π : Equiv.Perm (Fin k))
    (ha : π ⟨0, by omega⟩ = a) (hd : π ⟨1, by omega⟩ = d) (hb : π ⟨2, by omega⟩ = b)
    {c : Fin k → ZMod n} (h4 : (4 : ZMod n) ≠ 0) (hp : sis_pair c)
    (t : ℕ) (h : sis_tracked a d b (t % k) c) :
    let j := sis_act (by omega : 0 < k) π t
    let c' := Function.update c j (if c j = 4 then 0 else 4)
    (∀ i, c' i = 4 ∨ c' i = 0) ∧ sis_tracked a d b ((t + 1) % k) c' := by
  classical
  let j := sis_act (by omega : 0 < k) π t
  let c' := Function.update c j (if c j = 4 then 0 else 4)
  change (∀ i, c' i = 4 ∨ c' i = 0) ∧ sis_tracked a d b ((t + 1) % k) c'
  have hflip : (if c j = 4 then 0 else 4) ≠ c j := by
    rcases hp.1 j with h | h
    · simp [h, h4.symm]
    · simp [h, h4, h4.symm]
  have hset (i) : c' i = 4 ∨ c' i = 0 := by
    by_cases hi : i = j
    · subst i
      simp only [c', Function.update_self]
      split_ifs <;> simp
    · simpa only [c', Function.update_of_ne hi] using hp.1 i
  refine ⟨hset, ?_⟩
  have other {x y z : ZMod n} (hx : x = 4 ∨ x = 0) (hy : y = 4 ∨ y = 0)
      (hz : z = 4 ∨ z = 0) (hxy : x ≠ y) (hzy : z ≠ y) : x = z := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
      first | rfl | exact (hxy rfl).elim | exact (hzy rfl).elim
  have ja : j = a ↔ t % k = 0 := by
    rw [← ha, show j = π ⟨t % k, Nat.mod_lt t (by omega)⟩ from rfl, π.injective.eq_iff, Fin.ext_iff]
  have jd : j = d ↔ t % k = 1 := by
    rw [← hd, show j = π ⟨t % k, Nat.mod_lt t (by omega)⟩ from rfl, π.injective.eq_iff, Fin.ext_iff]
  have jb : j = b ↔ t % k = 2 := by
    rw [← hb, show j = π ⟨t % k, Nat.mod_lt t (by omega)⟩ from rfl, π.injective.eq_iff, Fin.ext_iff]
  have hmod : (t + 1) % k = (t % k + 1) % k := by rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < k)]
  by_cases h0 : t % k = 0
  · have hj := ja.2 h0
    have hr : (t + 1) % k = 1 := by rw [hmod, h0]; exact Nat.mod_eq_of_lt (by omega)
    have hlast : c a = c b ∧ c a ≠ c d := by simpa [sis_tracked, h0] using h
    have hsame := other (hset a) (hp.1 a) (hp.1 d)
      (by simpa [c', hj] using hflip) (Ne.symm hlast.2)
    simp [sis_tracked, hr, c', hj, had.symm, hab.symm] at hsame ⊢
    exact ⟨hsame, hlast.1 ▸ hlast.2⟩
  by_cases h1 : t % k = 1
  · have hj := jd.2 h1
    have hr : (t + 1) % k = 2 := by rw [hmod, h1]; exact Nat.mod_eq_of_lt (by omega)
    have hlast : c a = c d ∧ c b ≠ c d := by simpa [sis_tracked, h1] using h
    have hsame := other (hset d) (hp.1 d) (hp.1 b)
      (by simpa [c', hj] using hflip) hlast.2
    simp [sis_tracked, hr, c', hj, had, hdb.symm] at hsame ⊢
    exact ⟨hsame.symm, hlast.1 ▸ hlast.2.symm⟩
  by_cases h2 : t % k = 2
  · have hj := jb.2 h2
    have hr1 : (t + 1) % k ≠ 1 := by
      rw [hmod, h2]
      change 3 % k ≠ 1
      have : k = 3 ∨ 3 < k := by omega
      rcases this with rfl | hl <;> simp [Nat.mod_eq_of_lt, *]
    have hr2 : (t + 1) % k ≠ 2 := by
      rw [hmod, h2]
      change 3 % k ≠ 2
      have : k = 3 ∨ 3 < k := by omega
      rcases this with rfl | hl <;> simp [Nat.mod_eq_of_lt, *]
    have hlast : c b = c d ∧ c a ≠ c b := by simpa [sis_tracked, h2] using h
    have hsame := other (hset b) (hp.1 b) (hp.1 a)
      (by simpa [c', hj] using hflip) hlast.2
    simp [sis_tracked, hr1, hr2, c', hj, hab, hdb] at hsame ⊢
    exact ⟨hsame.symm, hlast.1 ▸ hlast.2⟩
  have hr : (t + 1) % k ≠ 1 ∧ (t + 1) % k ≠ 2 := by
    have hl := Nat.mod_lt t (by omega : 0 < k)
    rw [hmod]
    by_cases he : t % k + 1 = k
    · simp [he]
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have hja := fun h => h0 (ja.1 h)
  have hjd := fun h => h1 (jd.1 h)
  have hjb := fun h => h2 (jb.1 h)
  simpa [sis_tracked, hr.1, hr.2, c', Ne.symm hja, Ne.symm hjd, Ne.symm hjb] using
    (show c a = c b ∧ c a ≠ c d from by simpa [sis_tracked, h1, h2] using h)

/-- **The 5-ring tower start, the robot on 3 moves, a pair robot may stay: OneSStayIn**
([Navarra2025Oblivious] Theorem III.3). -/
theorem fiveTowerMoveS_oneSStayIn (axes : GatherAxes) (hm : axes.multiplicity = .none)
    (hs : axes.scheduler = .sequential) (ho : axes.order = .roundRobin)
    (alg : RingProgram) (w : RingInstance) (h5 : w.n = 5)
    (hn : (∀ j, w.start alg.robots j = 0 ∨ w.start alg.robots j = 1 ∨ w.start alg.robots j = 3) ∧
      (∃ i j, i ≠ j ∧ w.start alg.robots i = 0 ∧ w.start alg.robots j = 0) ∧ (∃ j, w.start alg.robots j = 1) ∧ (∃ j, w.start alg.robots j = 3))
    (h3 : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) ≠ .stay)
    (hS : (alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 3 then 1 else 0) = .stay ∨ alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 4 then 1 else 0) = .stay))
    (hc1 : ∀ i j, w.start alg.robots i = 3 → w.start alg.robots j = 3 → i = j)
    (hSc : alg.move w.n (fun z => if z = -1 ∨ z = 0 ∨ z = 1 then 1 else 0) = .stay)
    (hE : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) ≠ .stay) (hE' : alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) ≠ .stay)
    (hIn : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) = .fwd ∨ alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) = .bwd) :
    ∃ e : Execution axes w alg, ¬ Gathers e.pos := by
  classical
  obtain ⟨hstart, ⟨a, _, _, ha, _⟩, ⟨b, hb⟩, ⟨d, hd⟩⟩ := hn
  obtain ⟨h03, h13, h01, h40, h41, _, _, h34, _⟩ := sis_numerals w.n h5
  have had : a ≠ d := fun h => h03 (ha.symm.trans (h ▸ hd))
  have hab : a ≠ b := fun h => h01 (ha.symm.trans (h ▸ hb))
  have hdb : d ≠ b := fun h => h13 (hb.symm.trans (h ▸ hd))
  let k := alg.robots
  let c₀ := w.start k
  change c₀ a = 0 at ha
  change c₀ b = 1 at hb
  change c₀ d = 3 at hd
  have hk : 3 ≤ k := by
    have ha' := a.isLt
    have hb' := b.isLt
    have hd' := d.isLt
    rw [ne_eq, Fin.ext_iff] at had hab hdb
    change 3 ≤ alg.robots
    omega
  have hk0 : 0 < k := by omega
  obtain ⟨π, hπa, hπd, hπb⟩ := sis_perm hk a d b had hab hdb
  by_cases hf : alg.move w.n sis_pairView = .fwd
  swap
  · choose o ho' using sis_safe h5 alg hf
    let e := sis_exec axes hm hs ho alg w hk0 π (fun _ c j => o c j)
    refine ⟨e, not_gathers_of_forall ?_⟩
    intro t
    induction t with
    | zero => exact fun h => h01 (ha.symm.trans ((h a b).trans hb))
    | succ t ih => exact ho' (e.pos t) (sis_act hk0 π t) ih
  have hsupp (x : ZMod w.n) : x = 0 ∨ x = 1 ∨ x = 3 ↔ ∃ j, c₀ j = x := by
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨a, ha⟩
      · exact ⟨b, hb⟩
      · exact ⟨d, hd⟩
    · rintro ⟨j, rfl⟩
      exact hstart j
  obtain ⟨oA, hA⟩ : ∃ o, dest .none alg c₀ o a = 0 := by
    obtain ⟨g₀, g₁, _⟩ := sis_initial_geometry w.n h5
    rcases hS with hstay | hstay
    · refine ⟨true, ?_⟩
      rw [dest, ha, tower5_view_indicator c₀ _ hsupp, funext g₀, hstay]
      simp [Move.delta]
    · refine ⟨false, ?_⟩
      rw [dest, ha, tower5_view_indicator c₀ _ hsupp, funext g₁, hstay]
      simp [Move.delta]
  obtain ⟨oD, hD⟩ : ∃ o, dest .none alg c₀ o d = 4 := by
    have g := (sis_initial_geometry w.n h5).2.2
    cases hmv : alg.move w.n (fun z => if z = 0 ∨ z = 2 ∨ z = 3 then 1 else 0) with
    | stay => exact (h3 hmv).elim
    | fwd =>
      refine ⟨true, ?_⟩
      rw [dest, hd, tower5_view_indicator c₀ _ hsupp, funext (g true), hmv]
      simpa [sign, Move.delta] using h34
    | bwd =>
      refine ⟨false, ?_⟩
      rw [dest, hd, tower5_view_indicator c₀ _ hsupp, funext (g false), hmv]
      simpa [sign, Move.delta] using h34
  obtain ⟨oB, hB⟩ :
      ∃ o : Bool, ∀ (c : Fin k → ZMod w.n) (j : Fin k),
        (∀ x, x = 4 ∨ x = 0 ∨ x = 1 ↔ ∃ i, c i = x) →
        c j = 1 → dest .none alg c o j = 0 := by
    obtain ⟨_, g₁, g₂⟩ := sis_triple_geometry w.n h5
    cases hE₁ : alg.move w.n (fun z => if z = 0 ∨ z = 1 ∨ z = 2 then 1 else 0) with
    | stay => exact (hE hE₁).elim
    | fwd =>
      refine ⟨false, fun c j hP hj => ?_⟩
      rw [dest, hj, tower5_view_indicator c _ hP, funext g₁, hE₁]
      simp [sign, Move.delta]
    | bwd =>
      cases hE₂ : alg.move w.n (fun z => if z = 0 ∨ z = -1 ∨ z = -2 then 1 else 0) with
      | stay => exact (hE' hE₂).elim
      | fwd => simp [hE₁, hE₂] at hIn
      | bwd =>
        refine ⟨true, fun c j hP hj => ?_⟩
        rw [dest, hj, tower5_view_indicator c _ hP, funext g₂, hE₂]
        simp [sign, Move.delta]
  let orient (t : ℕ) (c : Fin k → ZMod w.n) (j : Fin k) : Bool :=
    if t = 0 then oA else if t = 1 then oD
    else if ∃ i, c i = 1 then (if c j = 0 then true else oB)
    else decide (c j = 4)
  have horientTriple (t : ℕ) (c : Fin k → ZMod w.n) (j : Fin k)
      (ht0 : t ≠ 0) (ht1 : t ≠ 1) (h : ∃ i, c i = 1) :
      orient t c j = if c j = 0 then true else oB := by
    unfold orient
    rw [ite_eq_right ht0, ite_eq_right ht1, ite_eq_left h]
  have horientPair (t : ℕ) (c : Fin k → ZMod w.n) (j : Fin k)
      (ht0 : t ≠ 0) (ht1 : t ≠ 1) (h : ¬ ∃ i, c i = 1) :
      orient t c j = decide (c j = 4) := by
    unfold orient
    rw [ite_eq_right ht0, ite_eq_right ht1, ite_eq_right h]
  let e := sis_exec axes hm hs ho alg w hk0 π orient
  let p := e.pos
  let act := sis_act hk0 π
  let rank (j : Fin k) := (π.symm j).val
  have hstep (t : ℕ) : p (t + 1) =
      Function.update (p t) (act t) (dest .none alg (p t) (orient t (p t) (act t)) (act t)) := rfl
  have hirank (i j) (h : rank i = rank j) : i = j := π.symm.injective (Fin.ext h)
  have hra : rank a = 0 := by simp [rank, ← hπa]
  have hrd : rank d = 1 := by simp [rank, ← hπd]
  have hrb : rank b = 2 := by simp [rank, ← hπb]
  have hract (t : ℕ) : rank (act t) = t % k := by
    change (π.symm (π ⟨t % k, Nat.mod_lt t hk0⟩)).val = t % k
    rw [Equiv.symm_apply_apply]
  have htact (t : ℕ) (ht : t < k) : rank (act t) = t :=
    (hract t).trans (Nat.mod_eq_of_lt ht)
  have h0 : p 0 = c₀ := rfl
  have h1 : p 1 = c₀ := by
    have hj := hirank (act 0) a ((htact 0 hk0).trans hra.symm)
    rw [hstep 0, h0, hj, show orient 0 c₀ a = oA by simp [orient], hA, ← ha]
    simp
  have h2 : p 2 = Function.update c₀ d 4 := by
    have hj := hirank (act 1) d ((htact 1 (by omega)).trans hrd.symm)
    rw [hstep 1, h1, hj, show orient 1 c₀ d = oD by simp [orient], hD]
  -- Through the rest of the first epoch, an unactivated robot is still at its
  -- start, and a robot from node 1 moves inward on its first activation.
  have hpref (t : ℕ) (ht₂ : 2 ≤ t) (htk : t ≤ k) :
      p t a = 0 ∧ p t d = 4 ∧
      (∀ i, t ≤ rank i → p t i = c₀ i) ∧
      (∀ i, rank i < t → (p t i = 4 ∨ p t i = 0) ∧ (c₀ i = 1 → p t i = 0)) := by
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases hbase : t + 1 = 2
      · rw [hbase, h2]
        refine ⟨by simpa [Function.update_of_ne had] using ha, Function.update_self d 4 c₀,
          ?_, ?_⟩
        · intro i hi
          rw [Function.update_of_ne (show i ≠ d from fun he => by rw [he, hrd] at hi; omega)]
        · intro i hi
          by_cases hid : i = d
          · subst i
            rw [Function.update_self]
            exact ⟨Or.inl rfl, fun h => (h13 (h.symm.trans hd)).elim⟩
          · have hi0 : rank i = 0 := by
              have hn : rank i ≠ 1 := fun h => hid (hirank i d (h.trans hrd.symm))
              omega
            have hia := hirank i a (hi0.trans hra.symm)
            simp [hia, Function.update_of_ne had, ha]
      have ht : 2 ≤ t := by omega
      obtain ⟨hpa, hpd, hu, hp⟩ := ih ht (by omega)
      have hr := htact t (by omega)
      have hja : a ≠ act t := fun h => by rw [← h, hra] at hr; omega
      have hjd : d ≠ act t := fun h => by rw [← h, hrd] at hr; omega
      have h01' (i) (hi : t ≤ rank i) : c₀ i = 0 ∨ c₀ i = 1 := by
        rcases hstart i with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · have he := hc1 i d h hd
          rw [he, hrd] at hi
          omega
      have hall (i) : p t i = 4 ∨ p t i = 0 ∨ p t i = 1 := by
        by_cases hi : t ≤ rank i
        · exact Or.inr (by rw [hu i hi]; exact h01' i hi)
        · rcases (hp i (by omega)).1 with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
      have hnew : (p (t + 1) (act t) = 4 ∨ p (t + 1) (act t) = 0) ∧
          (c₀ (act t) = 1 → p (t + 1) (act t) = 0) := by
        have hj := hu (act t) (by omega)
        have ht0 : t ≠ 0 := by omega
        have ht1 : t ≠ 1 := by omega
        rw [hstep, Function.update_self]
        by_cases hex : ∃ i, p t i = 1
        · obtain ⟨l, hl⟩ := hex
          have hP (x) : x = 4 ∨ x = 0 ∨ x = 1 ↔ ∃ i, p t i = x := by
            constructor
            · rintro (rfl | rfl | rfl)
              · exact ⟨d, hpd⟩
              · exact ⟨a, hpa⟩
              · exact ⟨l, hl⟩
            · rintro ⟨i, rfl⟩
              exact hall i
          have hh : ∃ i, p t i = 1 := ⟨l, hl⟩
          rcases h01' (act t) (by omega) with h | h
          · have hz := hj.trans h
            rw [horientTriple t (p t) (act t) ht0 ht1 hh, ite_eq_left hz]
            rw [dest, hz, tower5_view_indicator (p t) _ hP,
              funext (sis_triple_geometry w.n h5).1, hSc]
            simp [Move.delta]
          · have hz := hj.trans h
            have hne := hz.trans_ne h01.symm
            rw [horientTriple t (p t) (act t) ht0 ht1 hh, ite_eq_right hne]
            rw [hB (p t) (act t) hP hz]
            simp
        · have hP : sis_pair (p t) :=
            ⟨fun i => by
              rcases hall i with h | h | h
              · exact Or.inl h
              · exact Or.inr h
              · exact (hex ⟨i, h⟩).elim,
              fun hg => h40 (hpd.symm.trans ((hg d a).trans hpa))⟩
          rw [horientPair t (p t) (act t) ht0 ht1 hex]
          rw [sis_pair_dest h5 alg hf _ hP]
          exact ⟨by split_ifs <;> simp, fun h => (hex ⟨act t, hj.trans h⟩).elim⟩
      have idle (i) (hi : i ≠ act t) : p (t + 1) i = p t i := by
        rw [hstep, Function.update_of_ne hi]
      refine ⟨(idle a hja).trans hpa, (idle d hjd).trans hpd, ?_, ?_⟩
      · intro i hi
        rw [idle i (fun he => by rw [he, hr] at hi; omega)]
        exact hu i (by omega)
      · intro i hi
        by_cases he : i = act t
        · simpa [he] using hnew
        · rw [idle i he]
          have hne : rank i ≠ t := fun h => he (hirank i (act t) (h.trans hr.symm))
          exact hp i (by omega)
  -- The pair has formed by the epoch boundary, with a and b at 0 and d at 4.
  have htail (s : ℕ) : sis_pair (p (k + s)) ∧ sis_tracked a d b ((k + s) % k) (p (k + s)) := by
    induction s with
    | zero =>
      obtain ⟨hpa, hpd, _, hp⟩ := hpref k (by omega) le_rfl
      have hpb : p k b = 0 := (hp b (by omega)).2 hb
      have hnd : p k a ≠ p k d := by rw [hpa, hpd]; exact h40.symm
      rw [Nat.add_zero, Nat.mod_self]
      exact ⟨⟨fun i => (hp i (π.symm i).isLt).1, fun h => hnd (h a d)⟩,
        by simpa [sis_tracked] using And.intro (hpa.trans hpb.symm) hnd⟩
    | succ s ih =>
      obtain ⟨hP, htrack⟩ := ih
      let t := k + s
      have ht0 : t ≠ 0 := by dsimp [t]; omega
      have ht1 : t ≠ 1 := by dsimp [t]; omega
      have hex : ¬ ∃ i, p t i = 1 := by
        rintro ⟨i, hi⟩
        rcases hP.1 i with hg | hg
        · exact h41 (hg.symm.trans hi)
        · exact h01 (hg.symm.trans hi)
      have hnext := sis_track_step hk had hab hdb π hπa hπd hπb h40 hP t htrack
      change sis_pair (p (t + 1)) ∧ sis_tracked a d b ((t + 1) % k) (p (t + 1))
      rw [hstep]
      change sis_pair (p t) at hP
      rw [horientPair t (p t) (act t) ht0 ht1 hex, sis_pair_dest h5 alg hf _ hP]
      exact ⟨⟨hnext.1, sis_tracked_ne hnext.2⟩, hnext.2⟩
  refine ⟨e, not_gathers_of_forall fun t hg => ?_⟩
  change Gathered (p t) at hg
  by_cases ht : k ≤ t
  · have hh := (htail (t - k)).1.2
    rw [Nat.add_sub_of_le ht] at hh
    exact hh hg
  by_cases ht₂ : 2 ≤ t
  · obtain ⟨hpa, hpd, _, _⟩ := hpref t ht₂ (by omega)
    exact h40 (hpd.symm.trans ((hg d a).trans hpa))
  have hq : p t = c₀ := by
    have : t = 0 ∨ t = 1 := by omega
    rcases this with rfl | rfl
    · exact h0
    · exact h1
  rw [hq] at hg
  exact h01 (ha.symm.trans ((hg a b).trans hb))

end MobilityMatters.Survey.GatheringObliviousGraphs.RingRRUC

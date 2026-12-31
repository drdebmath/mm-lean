module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr

@[expose] public section

/-!
# Gathering on hypercubes under round robin: the full cube and the 3-node path are unsolvable

**Source.** [Cicerone2025Gathering] (S. Cicerone, A. Di Fonso, G. Di Stefano, A. Navarra,
*Gathering in vertex- and edge-transitive graphs without multiplicity detection under round
robin*, arXiv:2511.08222v1), §3 (configurations, "ungatherable": for every algorithm some
placement of the robots on the occupied nodes is not gathered) and §4, Theorem 1 (every node
occupied) and Corollary 1 (a 3-node path, all `P₃` alike in `Q_d`).

The model is the engine `Assemble/ObliviousHypercubeGathering.lean` with the axes of
`model_hypercube_rr` (sequential round-robin scheduler, no multiplicity detection): a robot at
`p` sees the cube through `z ↦ p ⊕ π z`, `π` a permutation of the coordinates chosen by the
adversary at every activation, and the rule answers which coordinate of the frame to flip.

## 1. The full cube

The start `w9` on `Q₃`: nine robots, robot `i < 8` on the node `gᵢ` of the Gray cycle
`000, 100, 110, 010, 011, 111, 101, 001` and robot `8` on `g₀` (the source's hidden tower:
`n + 1` robots, one node with two).  Every node is occupied, so every robot always sees the
full view `Vfull`, whatever its frame.

* If the rule stays at `Vfull`, no robot ever moves.
* If it answers a coordinate `j`, the adversary activates the robots in the order `0, 1, …, 8`
  and gives the active robot the frame `swap j c`, `c` the coordinate from its node to the next
  node of the Gray cycle: the robot leaves a node with two robots for the next node, so every
  node stays occupied, the tower walks round the cycle, and the run is periodic with period
  `72` (`orbit_step`).

## 2. The 3-node path

The start `wP3` on `Q₃`: three single robots, on `100`, `000`, `010` (a `P₃` centred at `000`).
The source's argument (Corollary 1: an algorithm must pass through a `P₃` again, which it cannot
tell from the start) is informal; it is replaced here by a **checked case analysis**, in the
style of `RingRRFive.lean`.

* Words are coded by numbers below `8` (`dec`, `code`) and the six frames by tables (`fr`); the
  view of a robot is then its **pattern**, the occupancy of the seven other words of its frame
  (`pat`, `view_eq`), and its move is a XOR with a unit (`hdest_mvE`).  A rule acts through
  `ruleOn u m = u.move 3 (toView m)`.
* The **certificate** (`cert`) is a tree: an inner node asks the rule's answer at one pattern
  (stay, or one of the three coordinates of the frame) and has a subtree per answer; a leaf gives
  a round-robin order and a lasso of frames (a prefix, then a cycle of whole epochs) whose run,
  with the answers fixed on the branch, is never gathered and comes back to the configuration the
  cycle started from.  It was found offline by a search over the answers at the patterns the
  runs meet (canonical frames only); only the checker is trusted.  The checker `ok` runs by
  `decide +kernel` (`cert_ok`), and its soundness (`ok_sound`, `leaf_never`) turns the accepted
  leaf that agrees with the rule into an execution (`execLeaf`) that is never gathered.  The tree
  has 362 questions and 1087 leaves; the lassos have at most 42 rounds.

So **one** placement (one robot per node) defeats every rule; the source's notion
("ungatherable") would allow the placement to depend on the rule.

## Correspondence

| source step | Lean name | status |
|---|---|---|
| Thm 1, every node occupied: the placement with `n + 1` robots (`Q₃`) | `w9`, `w9_every_node` | defined; proved |
| — every robot sees the same view | `view_full` | proved |
| — the adversary's activations and destinations (the tower walks round the cube) | `orb`, `orbit_step`, `pos9_orbit` | proved (`decide +kernel` on the 72 rounds of the period) |
| — no rule gathers it | `pos9_never`, `full_cube_not_solved`, **`full_cube_unsolvable`** | proved, over `model_hypercube_rr` |
| Cor. 1, the occupied nodes form a `P₃` (`Q₃`): the placement | `wP3`, `path3_start` | defined; proved |
| — views and moves on codes | `hframe_dec`, `hdest_mvE`, `cap_count`, `view_eq` | proved |
| — the case analysis over the rule's answers | `Cert`, `ok`, `ok_sound`, `leafOk`, `leaf_never`, `cert`, `cert_ok` | proved (checked certificate, `decide +kernel`) |
| — no rule gathers it | `execLeaf`, `path3_not_solved`, **`path3_unsolvable`** | proved, over `model_hypercube_rr` |

## What is not proved here

* Only `Q₃` is treated, not `Q_d` for every `d`, and for the `P₃` only the path `100 – 000 – 010`
  (in `Q₃` every `P₃` is the image of this one by an automorphism, but that transfer is not
  formalised).
* For the full cube only the placement of the source's proof (nine robots, one tower) is shown
  ungathered.  The start of eight single robots, also in the class `cubeEveryNode` that the
  generated rows exclude, is not shown ungathered by every rule: the source's notion
  ("ungatherable") needs one failing placement per configuration, which `w9` is.
* The source's argument for Corollary 1 is not formalised as such; the certificate replaces it.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUnsolvable

open MobilityMatters.Formalization
open MobilityMatters.Schedule
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The words of `Q₃`. -/
abbrev W := Fin 3 → Bool

/-- The word `p` with the coordinate `c` flipped. -/
def flipW (p : W) (c : Fin 3) : W := fun i => xor (p i) (decide (i = c))

/-- **The adversary's frame for a move along `c`**: with the frame `swap j c`, the answer `j`
moves the robot along the coordinate `c`. -/
theorem hdest_swap : ∀ (p : W) (j c : Fin 3), hdest p (Equiv.swap j c) (some j) = flipW p c := by
  decide

/-! ## 1. The full cube -/

/-- The full view: every word of the frame is occupied. -/
def Vfull : W → ℕ := fun _ => 1

/-- **On a fully occupied cube every robot sees `Vfull`**, whatever its frame. -/
theorem view_full {k : ℕ} (c : Fin k → W) (hc : ∀ x, ∃ r, c r = x) (p : W)
    (π : Equiv.Perm (Fin 3)) : hview .none c p π = Vfull := by
  funext z
  obtain ⟨r, hr⟩ := hc (hframe p π z)
  have hpos : 0 < hcount c (hframe p π z) :=
    Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
  show min (hcount c (hframe p π z)) 1 = 1
  omega

/-- The Gray cycle `000, 100, 110, 010, 011, 111, 101, 001` of `Q₃`. -/
def gray : Fin 8 → W :=
  ![![false, false, false], ![true, false, false], ![true, true, false], ![false, true, false],
    ![false, true, true], ![true, true, true], ![true, false, true], ![false, false, true]]

/-- The coordinate from `gray i` to `gray (i + 1)`. -/
def gbit : Fin 8 → Fin 3 := ![0, 1, 0, 2, 0, 1, 0, 2]

/-- The round of the period. -/
def idx (t : ℕ) : Fin 72 := ⟨t % 72, Nat.mod_lt _ (by norm_num)⟩

/-- The next round of the period. -/
def succI (i : Fin 72) : Fin 72 := ⟨(i.val + 1) % 72, Nat.mod_lt _ (by norm_num)⟩

/-- For every natural round `t`, the period index of the next round is the successor of the current period index: `idx (t + 1) = succI (idx t)`. Here `idx t` is `t % 72` as a `Fin 72`, and `succI` increments that value modulo `72`. -/
theorem idx_succ (t : ℕ) : idx (t + 1) = succI (idx t) :=
  Fin.ext (show (t + 1) % 72 = (t % 72 + 1) % 72 by omega)

/-- The robot activated at the round `i` of the period: the order `0, 1, …, 8`. -/
def actI (i : Fin 72) : Fin 9 := ⟨i.val % 9, Nat.mod_lt _ (by norm_num)⟩

/-- **The configuration at the round `i = 9e + s` of the period**: robot `r < 8` is on
`g_{r + e}`, or on `g_{r + e + 1}` if it has already moved in this epoch (`r < s`); robot `8`
is on `g_e`. -/
def orb (i : Fin 72) : Fin 9 → W := fun r =>
  if r.val < 8 then
    gray ⟨(r.val + i.val / 9 + (if r.val < i.val % 9 then 1 else 0)) % 8, Nat.mod_lt _ (by norm_num)⟩
  else gray ⟨(i.val / 9) % 8, Nat.mod_lt _ (by norm_num)⟩

/-- The coordinate the active robot moves along at the round `i` of the period. -/
def bitAt (i : Fin 72) : Fin 3 :=
  gbit ⟨(if i.val % 9 < 8 then i.val % 9 + i.val / 9 else i.val / 9) % 8,
    Nat.mod_lt _ (by norm_num)⟩

/-- **The period**: the active robot steps to the next node of the Gray cycle. -/
theorem orbit_step : ∀ i : Fin 72,
    Function.update (orb i) (actI i) (flipW (orb i (actI i)) (bitAt i)) = orb (succI i) := by
  decide +kernel

/-- Every node is occupied at every round of the period. -/
theorem orb_full : ∀ (i : Fin 72) (x : W), ∃ r, orb i r = x := by
  decide +kernel

/-- No configuration of the period is gathered. -/
theorem orb_not_gathered : ∀ i : Fin 72, ¬ Gathered (orb i) := by
  unfold Gathered
  decide +kernel

/-- The adversary's frame at round `t`: `swap j c` when the rule answers `j` at `Vfull`. -/
def frame9 (u : HRule) (t : ℕ) : Equiv.Perm (Fin 3) :=
  match u.move 3 Vfull with
  | some j => Equiv.swap j (bitAt (idx t))
  | none => 1

/-- The positions of the run of the rule `u` from `w9`. -/
def pos9 (u : HRule) : ℕ → Fin 9 → W
  | 0 => orb 0
  | t + 1 => Function.update (pos9 u t) (actI (idx t))
      (hdest (pos9 u t (actI (idx t))) (frame9 u t)
        (u.move 3 (hview .none (pos9 u t) (pos9 u t (actI (idx t))) (frame9 u t))))

/-- **A rule that moves at `Vfull` walks the tower round the cube.** -/
theorem pos9_orbit (u : HRule) {j : Fin 3} (hj : u.move 3 Vfull = some j) :
    ∀ t, pos9 u t = orb (idx t) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    have hf : frame9 u t = Equiv.swap j (bitAt (idx t)) := by
      unfold frame9
      rw [hj]
    show Function.update (pos9 u t) (actI (idx t))
      (hdest (pos9 u t (actI (idx t))) (frame9 u t)
        (u.move 3 (hview .none (pos9 u t) (pos9 u t (actI (idx t))) (frame9 u t)))) = _
    rw [ih, view_full _ (orb_full _), hj, hf, hdest_swap, orbit_step, idx_succ]

/-- **A rule that stays at `Vfull` never moves.** -/
theorem pos9_stay (u : HRule) (hn : u.move 3 Vfull = none) : ∀ t, pos9 u t = orb 0 := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    show Function.update (pos9 u t) (actI (idx t))
      (hdest (pos9 u t (actI (idx t))) (frame9 u t)
        (u.move 3 (hview .none (pos9 u t) (pos9 u t (actI (idx t))) (frame9 u t)))) = _
    rw [ih, view_full _ (orb_full _), hn]
    exact Function.update_eq_self _ _

/-- **The run of every rule from `w9` is never gathered.** -/
theorem pos9_never (u : HRule) : ∀ t, ¬ Gathered (pos9 u t) := by
  intro t
  cases hj : u.move 3 Vfull with
  | none => rw [pos9_stay u hj t]; exact orb_not_gathered 0
  | some j => rw [pos9_orbit u hj t]; exact orb_not_gathered _

/-- The start of the full cube with a hidden tower: nine robots, two of them on `000`. -/
def w9 : HInstance where
  d := 3
  one_le_d := by norm_num
  k := 9
  one_le := by norm_num
  start := orb 0

/-- Every node of the cube is occupied in `w9`. -/
theorem w9_every_node : Models.cubeEveryNode w9.start := orb_full 0

/-- The round-robin schedule `0, 1, …, 8`. -/
def sched9 : RoundSchedule (Fin 9) := fun t => {actI (idx t)}

/-- The schedule `sched9`, which activates exactly the single robot `actI (idx t)` at round `t`, is allowed by the scheduler and order of `model_hypercube_rr`: it is sequential (one active robot per round) and round-robin (the activated robots run through `0, 1, …, 8` in order, so each robot is activated once in every block of nine rounds). There are no extra hypotheses. -/
theorem sched9_ok :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order sched9 := by
  show IsSequential sched9 ∧ RoundRobin sched9
  refine ⟨⟨fun t => ⟨actI (idx t), rfl⟩, fun a t => ?_⟩, ⟨1, fun t j hj => ?_⟩⟩
  · refine ⟨9 * t + a.val, by omega, ?_⟩
    show a ∈ ({actI (idx (9 * t + a.val))} : Set (Fin 9))
    rw [Set.mem_singleton_iff]
    have ha := a.isLt
    apply Fin.ext
    simp only [actI, idx]
    omega
  · show ({actI (idx t)} : Set (Fin 9)) = {(1 : Equiv.Perm (Fin 9)) j}
    congr 1
    apply Fin.ext
    simp only [actI, idx, Equiv.Perm.one_apply]
    omega

/-- **The execution of a rule from `w9`.** -/
def exec9 (u : HRule) : HExecution Models.axes_hypercube_rr w9 u where
  pos := pos9 u
  active := sched9
  frame t _ := frame9 u t
  start := rfl
  step_active t j hj := by
    have hj' : j = actI (idx t) := hj
    subst hj'
    show Function.update _ _ _ (actI (idx t)) = _
    rw [Function.update_self]
    rfl
  step_idle t j hj := by
    have hj' : j ≠ actI (idx t) := hj
    exact Function.update_of_ne hj' _ _
  sched := sched9_ok

/-- **No rule gathers `w9`.** -/
theorem full_cube_not_solved (u : HRule) : ¬ hSolves Models.axes_hypercube_rr u w9 :=
  fun h => not_gathers_of_forall (pos9_never u) (h.2 (exec9 u))

/-- **[Cicerone2025Gathering] Theorem 1, every node occupied, on `Q₃`, over the generated
model**: the start `w9` is admitted, every node is occupied, and no rule meets the goal on it. -/
theorem full_cube_unsolvable :
    (∀ u, Models.model_hypercube_rr.admits u w9) ∧ Models.cubeEveryNode w9.start ∧
      ∀ u : Models.model_hypercube_rr.Algo, ¬ Models.model_hypercube_rr.Solves u w9 :=
  ⟨fun _ => trivial, w9_every_node, full_cube_not_solved⟩

/-! ## 2. The 3-node path: coded words and frames -/

/-- The word of a code: its coordinate `i` is the bit `i` of the code. -/
def dec (n : ℕ) : W := fun i => n.testBit i.val

/-- The code of a word. -/
def code (z : W) : ℕ := (if z 0 then 1 else 0) + (if z 1 then 2 else 0) + (if z 2 then 4 else 0)

/-- For every word `z : W` of `Q₃`, decoding its code recovers the word: `dec (code z) = z`. The code uses the weights `1`, `2` and `4` for coordinates `0`, `1` and `2`, and `dec` reads the corresponding bits back. -/
theorem dec_code : ∀ z : W, dec (code z) = z := by decide +kernel

/-- For every word `z : W` of `Q₃`, its code is below `8`: `code z < 8`. The three weights `1`, `2` and `4` sum to at most `7`. -/
theorem code_lt : ∀ z : W, code z < 8 := by decide

/-- If `n < 8`, then coding the word decoded from `n` recovers `n`: `code (dec n) = n`. The hypothesis `n < 8` says that `n` uses only the three coordinate bits, so no information is lost in decoding it. -/
theorem code_dec : ∀ n, n < 8 → code (dec n) = n := by decide +kernel

/-- If `a` and `b` are both below `8` and their decoded words agree, `dec a = dec b`, then the codes agree, `a = b`. The bounds say that both codes use only the three coordinate bits, so the decoded word determines the code. -/
theorem dec_inj : ∀ a, a < 8 → ∀ b, b < 8 → dec a = dec b → a = b := by decide +kernel

/-- If `a < 8` and `b < 8`, then their bitwise xor also stays below `8`: `a ^^^ b < 8`. Both operands use only the three coordinate bits, and xoring bits cannot create a higher bit. -/
theorem xor_lt : ∀ a, a < 8 → ∀ b, b < 8 → a ^^^ b < 8 := by decide

/-- The six permutations of the coordinates, as tables: `tbl f j` is the image of `j`. -/
def tbl : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![1, 2, 0], ![2, 0, 1], ![2, 1, 0]]

/-- Their inverses. -/
def tblInv : Fin 6 → Fin 3 → Fin 3 :=
  ![![0, 1, 2], ![0, 2, 1], ![1, 0, 2], ![2, 0, 1], ![1, 2, 0], ![2, 1, 0]]

/-- For every frame index `f : Fin 6` and coordinate `j : Fin 3`, applying the inverse table after the frame table returns the coordinate: `tblInv f (tbl f j) = j`. Thus `tblInv f` is a left inverse of the coordinate permutation `tbl f`. -/
theorem tbl_left : ∀ (f : Fin 6) (j : Fin 3), tblInv f (tbl f j) = j := by decide

/-- For every frame index `f : Fin 6` and coordinate `j : Fin 3`, applying the frame table after the inverse table returns the coordinate: `tbl f (tblInv f j) = j`. Thus `tbl f` is a left inverse of `tblInv f`, so the two tables are inverse permutations. -/
theorem tbl_right : ∀ (f : Fin 6) (j : Fin 3), tbl f (tblInv f j) = j := by decide

/-- **The frame `f`**: the permutation `tbl f` of the coordinates. -/
def fr (f : Fin 6) : Equiv.Perm (Fin 3) where
  toFun := tbl f
  invFun := tblInv f
  left_inv := tbl_left f
  right_inv := tbl_right f

/-- The code of the word `z` of the frame `f`, seen from the origin of the frame. -/
def pc (f : Fin 6) (z : ℕ) : ℕ := code (fun i => dec z (tblInv f i))

/-- For every frame index `f : Fin 6` and every natural `z`, the frame code `pc f z` is below `8`: `pc f z < 8`. No bound on `z` is needed, because `pc` is defined through `code`, and `code_lt` bounds every word's code. -/
theorem pc_lt (f : Fin 6) (z : ℕ) : pc f z < 8 := code_lt _

/-- For every frame index `f : Fin 6`, the frame code of `0` is `0`: `pc f 0 = 0`. The decoded zero word has no coordinate set, whatever frame `f` is used. -/
theorem pc_zero : ∀ f : Fin 6, pc f 0 = 0 := by decide

/-- **The frame on codes**: the word `z` of the frame `f` of a robot on the node coded `p` is the
node coded `p ^^^ pc f z`. -/
theorem hframe_dec (p z : ℕ) (f : Fin 6) :
    hframe (dec p) (fr f) (dec z) = dec (p ^^^ pc f z) := by
  funext i
  have h : dec (pc f z) i = dec z (tblInv f i) := congrFun (dec_code _) i
  show xor (dec p i) (dec z (tblInv f i)) = (p ^^^ pc f z).testBit i.val
  rw [Nat.testBit_xor, ← h]
  rfl

/-- For every coordinate `a : Fin 3`, the unit word `unitW a` (the word true exactly at `a`) is the decoding of the single-bit code `2 ^ a.val`: `unitW a = dec (2 ^ a.val)`. -/
theorem unitW_dec : ∀ a : Fin 3, unitW a = dec (2 ^ a.val) := by decide

/-- For every frame `f : Fin 6` and coordinate `a : Fin 3`, the frame code `pc f (2 ^ a.val)` of the single-bit code of `a` is the single-bit code of the coordinate `tbl f a` in that frame: `pc f (2 ^ a.val) = 2 ^ (tbl f a).val`. -/
theorem pc_unit : ∀ (f : Fin 6) (a : Fin 3), pc f (2 ^ a.val) = 2 ^ (tbl f a).val := by decide

/-- For every coordinate `a : Fin 3`, `2 ^ a.val < 8`: since `a.val < 3`, the single-bit code of `a` is one of `1`, `2` or `4`, hence below the number of words of `Q₃`. -/
theorem pow_lt : ∀ a : Fin 3, 2 ^ a.val < 8 := by decide

/-- Where a robot on the node coded `p` goes on the answer `a`, in the frame `f`. -/
def mvE (p : ℕ) (f : Fin 6) : Option (Fin 3) → ℕ
  | none => p
  | some a => p ^^^ 2 ^ (tbl f a).val

/-- If the start code `p` satisfies `p < 8`, then for every frame `f : Fin 6` and every answer `a`, the destination code `mvE p f a` also satisfies `mvE p f a < 8`: staying (`none`) leaves `p` unchanged, and moving (`some _`) xors `p` with `2 ^ (tbl f _).val`, which is below `8` by `pow_lt`. -/
theorem mvE_lt {p : ℕ} (hp : p < 8) (f : Fin 6) : ∀ a, mvE p f a < 8
  | none => hp
  | some _ => xor_lt _ hp _ (pow_lt _)

/-- **The move on codes.** -/
theorem hdest_mvE (p : ℕ) (f : Fin 6) : ∀ a, hdest (dec p) (fr f) a = dec (mvE p f a)
  | none => rfl
  | some a => by
    show hframe (dec p) (fr f) (unitW a) = _
    rw [unitW_dec, hframe_dec, pc_unit]
    rfl

/-! ## 3. The 3-node path: views as patterns -/

/-- A configuration of three robots, as codes. -/
abbrev E := Fin 3 → ℕ

/-- Node `y` is occupied. -/
def occE (e : E) (y : ℕ) : Bool := e 0 == y || e 1 == y || e 2 == y

/-- Every `r : Fin 3` is one of the three coordinates `0`, `1` or `2`. -/
theorem fin3_cases : ∀ r : Fin 3, r = 0 ∨ r = 1 ∨ r = 2 := by decide

/-- Robot `j` stands on the node coded `e j`, so that node is occupied in the configuration `e`: `occE e (e j) = true`. -/
theorem occE_self (e : E) (j : Fin 3) : occE e (e j) = true := by
  rcases fin3_cases j with rfl | rfl | rfl <;> simp [occE]

/-- **What a robot reads of a node**: one robot or more there, capped to `1`. -/
theorem cap_count (e : E) (he : ∀ r, e r < 8) (y : ℕ) (hy : y < 8) :
    cap .none (hcount (fun r => dec (e r)) (dec y)) = if occE e y then 1 else 0 := by
  have key : (∃ r, dec (e r) = dec y) ↔ occE e y = true := by
    constructor
    · rintro ⟨r, hr⟩
      have h := dec_inj _ (he r) _ hy hr
      rcases fin3_cases r with rfl | rfl | rfl <;> simp [occE, h]
    · intro h
      simp only [occE, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with (h | h) | h
      · exact ⟨0, by rw [h]⟩
      · exact ⟨1, by rw [h]⟩
      · exact ⟨2, by rw [h]⟩
  show min (hcount (fun r => dec (e r)) (dec y)) 1 = _
  by_cases ho : occE e y = true
  · obtain ⟨r, hr⟩ := key.2 ho
    have hpos : 0 < hcount (fun r => dec (e r)) (dec y) :=
      Finset.card_pos.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩⟩
    rw [ite_eq_left ho]
    omega
  · have h0 : hcount (fun r => dec (e r)) (dec y) = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro r _ hr
      exact ho (key.1 ⟨r, hr⟩)
    rw [ite_eq_right ho, h0, Nat.zero_min]

/-- A flag as a number. -/
def bitv (b : Bool) : ℕ := if b then 1 else 0

/-- Seven flags as a number. -/
def pk (b1 b2 b3 b4 b5 b6 b7 : Bool) : ℕ :=
  bitv b1 + 2 * bitv b2 + 4 * bitv b3 + 8 * bitv b4 + 16 * bitv b5 + 32 * bitv b6 +
    64 * bitv b7

/-- The packed seven-flag number `pk b1 b2 b3 b4 b5 b6 b7` has `bi` as its `i`-th bit: its test bits at positions `0` through `6` are `b1` through `b7`, in order. -/
theorem pk_bits : ∀ b1 b2 b3 b4 b5 b6 b7 : Bool,
    (pk b1 b2 b3 b4 b5 b6 b7).testBit 0 = b1 ∧ (pk b1 b2 b3 b4 b5 b6 b7).testBit 1 = b2 ∧
    (pk b1 b2 b3 b4 b5 b6 b7).testBit 2 = b3 ∧ (pk b1 b2 b3 b4 b5 b6 b7).testBit 3 = b4 ∧
    (pk b1 b2 b3 b4 b5 b6 b7).testBit 4 = b5 ∧ (pk b1 b2 b3 b4 b5 b6 b7).testBit 5 = b6 ∧
    (pk b1 b2 b3 b4 b5 b6 b7).testBit 6 = b7 := by
  decide +kernel

/-- **The pattern** of robot `j` in the frame `f`: the occupancy of the words `1, …, 7` of the
frame. -/
def pat (e : E) (j : Fin 3) (f : Fin 6) : ℕ :=
  pk (occE e (e j ^^^ pc f 1)) (occE e (e j ^^^ pc f 2)) (occE e (e j ^^^ pc f 3))
    (occE e (e j ^^^ pc f 4)) (occE e (e j ^^^ pc f 5)) (occE e (e j ^^^ pc f 6))
    (occE e (e j ^^^ pc f 7))

/-- For every `k` with `1 ≤ k < 8`, bit `k - 1` of the pattern `pat e j f` is the occupancy flag `occE e (e j ^^^ pc f k)`, i.e. whether the `k`-th word of the frame `f`, seen from robot `j`'s node `e j`, is occupied. -/
theorem pat_bit (e : E) (j : Fin 3) (f : Fin 6) :
    ∀ k, 1 ≤ k → k < 8 → (pat e j f).testBit (k - 1) = occE e (e j ^^^ pc f k) := by
  intro k h1 h2
  have H := pk_bits (occE e (e j ^^^ pc f 1)) (occE e (e j ^^^ pc f 2)) (occE e (e j ^^^ pc f 3))
    (occE e (e j ^^^ pc f 4)) (occE e (e j ^^^ pc f 5)) (occE e (e j ^^^ pc f 6))
    (occE e (e j ^^^ pc f 7))
  unfold pat
  interval_cases k
  · exact H.1
  · exact H.2.1
  · exact H.2.2.1
  · exact H.2.2.2.1
  · exact H.2.2.2.2.1
  · exact H.2.2.2.2.2.1
  · exact H.2.2.2.2.2.2

/-- The view of a pattern. -/
def toView (m : ℕ) : W → ℕ := fun z => if code z = 0 then 1 else bitv (m.testBit (code z - 1))

/-- Assume every robot's code in `e` is below `8` (`he`) and `z < 8`. Then the capped occupancy count at the word of frame `f` coded `z` from robot `j`'s node `dec (e j)` equals the value that the view of the pattern `pat e j f` gives at `dec z`: the view of a robot is determined pointwise by its pattern. -/
theorem view_eq_at (e : E) (he : ∀ r, e r < 8) (j : Fin 3) (f : Fin 6) (z : ℕ) (hz : z < 8) :
    cap .none (hcount (fun r => dec (e r)) (hframe (dec (e j)) (fr f) (dec z))) =
      toView (pat e j f) (dec z) := by
  rw [hframe_dec, cap_count e he _ (xor_lt _ (he j) _ (pc_lt f z))]
  unfold toView
  rw [code_dec z hz]
  by_cases h0 : z = 0
  · subst h0
    rw [pc_zero, Nat.xor_zero, occE_self, ite_eq_left rfl, ite_eq_left rfl]
  · rw [ite_eq_right h0, pat_bit e j f z (by omega) hz]
    rfl

/-- **The view of a robot is the view of its pattern.** -/
theorem view_eq (e : E) (he : ∀ r, e r < 8) (j : Fin 3) (f : Fin 6) :
    hview .none (fun r => dec (e r)) (dec (e j)) (fr f) = toView (pat e j f) := by
  funext z
  rw [← dec_code z]
  exact view_eq_at e he j f (code z) (code_lt z)

/-! ## 4. Runs on codes, with a rule given on patterns and with a partial rule -/

/-- The robot of round `t` under the order `o`: robots `tbl o 0, tbl o 1, tbl o 2`, repeated. -/
def rob (o : Fin 6) (t : ℕ) : Fin 3 := tbl o ⟨t % 3, Nat.mod_lt _ (by norm_num)⟩

/-- One round under the rule `R` on patterns, in the frame `f`. -/
def stepR (R : ℕ → Option (Fin 3)) (o : Fin 6) (c : E) (t : ℕ) (f : Fin 6) : E :=
  Function.update c (rob o t) (mvE (c (rob o t)) f (R (pat c (rob o t) f)))

/-- A partial rule: answers at some patterns (the first entry counts). -/
abbrev PR := List (ℕ × Option (Fin 3))

/-- One round under a partial rule; `none` when its answer is not given. -/
def stepP (P : PR) (o : Fin 6) (c : E) (t : ℕ) (f : Fin 6) : Option E :=
  (P.lookup (pat c (rob o t) f)).map fun a =>
    Function.update c (rob o t) (mvE (c (rob o t)) f a)

/-- The rule agrees with the partial rule. -/
def Consistent (R : ℕ → Option (Fin 3)) (P : PR) : Prop :=
  ∀ v a, P.lookup v = some a → R v = a

/-- The empty partial rule `[]` is consistent with every rule `R : ℕ → Option (Fin 3)`, because `P.lookup v` is `none` for every `v`, so the defining condition `P.lookup v = some a → R v = a` is vacuous. -/
theorem Consistent.nil (R : ℕ → Option (Fin 3)) : Consistent R [] := fun _ _ h => by simp at h

/-- If the rule `R` is consistent with the partial rule `P` (`h`), then it is also consistent with the partial rule `(v, R v) :: P` obtained by recording `R`'s answer at the pattern `v` as the first entry: a lookup of `v` returns `R v` itself, and a lookup of any other pattern falls through to `P`, where consistency is given by `h`. -/
theorem Consistent.cons {R : ℕ → Option (Fin 3)} {P : PR} (h : Consistent R P) (v : ℕ) :
    Consistent R ((v, R v) :: P) := by
  intro w a hw
  by_cases hv : w = v
  · subst hv; simp [List.lookup] at hw; exact hw
  · have : (w == v) = false := by simpa using hv
    simp only [List.lookup, this] at hw
    exact h w a hw

/-- If the rule `R` is consistent with the partial rule `P` (`hc`) and one round under `P` in frame `f` from configuration `c` succeeds with result `c'` (`stepP P o c t f = some c'`), then the same round under the full rule `R` gives the same result, `stepR R o c t f = c'`: the partial rule's answer at the active robot's pattern is `R`'s answer there, by consistency. -/
theorem stepP_sound {R : ℕ → Option (Fin 3)} {P : PR} (hc : Consistent R P) {o : Fin 6}
    {c c' : E} {t : ℕ} {f : Fin 6} (h : stepP P o c t f = some c') : stepR R o c t f = c' := by
  unfold stepP at h
  cases hl : P.lookup (pat c (rob o t) f) with
  | none => rw [hl] at h; simp at h
  | some a =>
    rw [hl] at h; simp only [Option.map_some, Option.some.injEq] at h
    subst h; unfold stepR; rw [hc _ _ hl]

/-- Gathered, as a Boolean. -/
def gB (c : E) : Bool := c 0 == c 1 && c 1 == c 2

/-- If every code in `c` is below `8` (`hc`) and the decoded configuration `fun r => dec (c r)` is gathered (`h`), then all three codes are equal, so the Boolean gatheredness test `gB c` is `true`. -/
theorem gB_of {c : E} (hc : ∀ r, c r < 8) (h : Gathered (fun r => dec (c r))) : gB c = true := by
  have h01 := dec_inj _ (hc 0) _ (hc 1) (h 0 1)
  have h12 := dec_inj _ (hc 1) _ (hc 2) (h 1 2)
  simp [gB, h01, h12]

/-- The run from `c` at round `t0`, `i` rounds on, frames `w`. -/
def runFrom (R : ℕ → Option (Fin 3)) (o : Fin 6) (w : ℕ → Fin 6) (t0 : ℕ) (c : E) : ℕ → E
  | 0 => c
  | i + 1 => stepR R o (runFrom R o w t0 c i) (t0 + i) (w (t0 + i))

/-- Taking one round of the run `runFrom R o w t0 c` is the same as first taking the single
`stepR` round at time `t0` in frame `w t0`, and then running `i` further rounds from that
resulting configuration, with the starting time shifted to `t0 + 1`. The order `o`, the rule
`R` on patterns and the frame sequence `w` are unchanged. -/
theorem runFrom_succ' (R : ℕ → Option (Fin 3)) (o : Fin 6) (w : ℕ → Fin 6) (t0 : ℕ) (c : E) :
    ∀ i, runFrom R o w t0 c (i + 1) = runFrom R o w (t0 + 1) (stepR R o c t0 (w t0)) i
  | 0 => by simp [runFrom]
  | i + 1 => by
    rw [runFrom, runFrom_succ' R o w t0 c i, runFrom,
      show t0 + (i + 1) = t0 + 1 + i by omega]

/-- Splitting a run of `a + b` rounds from `c` at time `t0` into the first `a` rounds and the
last `b` rounds: the second part starts from the configuration reached after `a` rounds,
`runFrom R o w t0 c a`, and at the shifted time `t0 + a`. The order `o`, the rule `R` on
patterns and the frame sequence `w` are unchanged. -/
theorem runFrom_add (R : ℕ → Option (Fin 3)) (o : Fin 6) (w : ℕ → Fin 6) (t0 : ℕ) (c : E)
    (a : ℕ) : ∀ b, runFrom R o w t0 c (a + b) =
      runFrom R o w (t0 + a) (runFrom R o w t0 c a) b
  | 0 => rfl
  | b + 1 => by
    rw [← Nat.add_assoc, runFrom, runFrom_add R o w t0 c a b, runFrom,
      show t0 + (a + b) = t0 + a + b by omega]

/-- One `stepR` round preserves the bound `8` on codes: if every robot code in `c` is below
`8` (`hc`), then every robot code in `stepR R o c t f` is below `8`. Only the active robot
`rob o t` moves, and its new code is `mvE` of a code below `8`, which stays below `8`; the
other robots keep their codes. -/
theorem stepR_lt {R : ℕ → Option (Fin 3)} {o : Fin 6} {c : E} (hc : ∀ r, c r < 8) (t : ℕ)
    (f : Fin 6) : ∀ r, stepR R o c t f r < 8 := by
  intro r
  unfold stepR
  by_cases hr : r = rob o t
  · subst hr; rw [Function.update_self]; exact mvE_lt (hc _) f _
  · rw [Function.update_of_ne hr]; exact hc r

/-- Every configuration of a run stays within the codes of `Q₃`: if every robot code in the
starting configuration `c` is below `8` (`hc`), then every robot code in
`runFrom R o w t0 c i` is below `8`, for every round count `i`. This is `stepR_lt` iterated
along the run. -/
theorem runFrom_lt {R : ℕ → Option (Fin 3)} {o : Fin 6} {w : ℕ → Fin 6} {t0 : ℕ} {c : E}
    (hc : ∀ r, c r < 8) : ∀ i r, runFrom R o w t0 c i r < 8
  | 0, r => hc r
  | i + 1, r => stepR_lt (runFrom_lt hc i) _ _ r

/-- Every configuration of `f` rounds from `c` is not gathered, and every answer is given. -/
def walk (P : PR) (o : Fin 6) (w : ℕ → Fin 6) : ℕ → ℕ → E → Bool
  | 0, _, _ => true
  | f + 1, t, c => !gB c && (match stepP P o c t (w t) with
      | none => false
      | some c' => walk P o w f (t + 1) c')

/-- The configuration `f` rounds from `c` under a partial rule. -/
def runOpt (P : PR) (o : Fin 6) (w : ℕ → Fin 6) : ℕ → ℕ → E → Option E
  | 0, _, c => some c
  | f + 1, t, c => match stepP P o c t (w t) with
      | none => none
      | some c' => runOpt P o w f (t + 1) c'

/-- Soundness of the Boolean checker `walk` for a partial rule: if `R` is consistent with
`P` (`hc`), then whenever `walk P o w f t c = true`, the run under the full rule `R` from `c`
at time `t` is not gathered (as tested by `gB`) at every intermediate round `i < f`. The
hypothesis `walk ... = true` also guarantees that every answer needed by the partial rule
along those rounds is given. -/
theorem walk_sound {R : ℕ → Option (Fin 3)} {P : PR} (hc : Consistent R P) (o : Fin 6)
    (w : ℕ → Fin 6) : ∀ (f t : ℕ) (c : E), walk P o w f t c = true →
      ∀ i < f, gB (runFrom R o w t c i) = false
  | 0, _, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | f + 1, t, c, h, i, hi => by
    simp only [walk, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hg, hs⟩ := h
    cases hst : stepP P o c t (w t) with
    | none => rw [hst] at hs; simp at hs
    | some c' =>
      rw [hst] at hs
      cases i with
      | zero => exact hg
      | succ i =>
        rw [runFrom_succ', stepP_sound hc hst]
        exact walk_sound hc o w f (t + 1) c' hs i (by omega)

/-- Soundness of the partial run `runOpt`: if `R` is consistent with `P` (`hc`) and
`runOpt P o w f t c = some c'`, then the run under the full rule `R` from `c` at time `t`
reaches exactly `c'` after `f` rounds. A defined result means the partial rule gave an
answer at every round, and consistency makes those answers agree with `R`. -/
theorem runOpt_sound {R : ℕ → Option (Fin 3)} {P : PR} (hc : Consistent R P) (o : Fin 6)
    (w : ℕ → Fin 6) : ∀ (f t : ℕ) (c c' : E), runOpt P o w f t c = some c' →
      runFrom R o w t c f = c'
  | 0, _, c, c', h => by simp [runOpt] at h; exact h
  | f + 1, t, c, c', h => by
    simp only [runOpt] at h
    cases hst : stepP P o c t (w t) with
    | none => rw [hst] at h; simp at h
    | some c₁ =>
      rw [hst] at h
      rw [runFrom_succ', stepP_sound hc hst]
      exact runOpt_sound hc o w f (t + 1) c₁ c' h

/-! ## 5. The certificate checker -/

/-- The start: robot `0` on `100`, robot `1` on `000`, robot `2` on `010` (a `P₃` centred at
`000`, one robot per node). -/
def s0 : E := ![1, 0, 2]

/-- Every robot code in the start configuration `s0 = ![1, 0, 2]` is below `8`: the codes are
`1`, `0` and `2`, i.e. the nodes `100`, `000` and `010`. -/
theorem s0_lt : ∀ r, s0 r < 8 := by decide

/-- The digit `i` (base six) of `n`: a frame. -/
def dig (n i : ℕ) : Fin 6 := ⟨n / 6 ^ i % 6, Nat.mod_lt _ (by norm_num)⟩

/-- The frames of a lasso: a prefix and a cycle, each `(length, digits in base six)`. -/
def ori (pre cyc : ℕ × ℕ) (t : ℕ) : Fin 6 :=
  if t < pre.1 then dig pre.2 t else dig cyc.2 ((t - pre.1) % cyc.1)

/-- A leaf: the cycle is a non-empty number of epochs, the run of the prefix and one cycle is
never gathered, and the cycle comes back to the configuration it started from. -/
def leafOk (P : PR) (o : Fin 6) (pre cyc : ℕ × ℕ) : Bool :=
  decide (0 < cyc.1) && decide (cyc.1 % 3 = 0) &&
    walk P o (ori pre cyc) (pre.1 + cyc.1) 0 s0 &&
    (match runOpt P o (ori pre cyc) pre.1 0 s0 with
      | none => false
      | some a => decide (runOpt P o (ori pre cyc) cyc.1 pre.1 a = some a))

/-- A certificate: a leaf (an order and a lasso of frames), or a question on the rule's answer
at a pattern, with a subtree for each answer (stay, coordinate `0`, `1`, `2` of the frame). -/
inductive Cert where
  | leaf (o : Fin 6) (pre cyc : ℕ × ℕ)
  | node (v : ℕ) (a b c d : Cert)

/-- The checker. -/
def ok : Cert → PR → Bool
  | .leaf o pre cyc, P => leafOk P o pre cyc
  | .node v a b c d, P => ok a ((v, none) :: P) && ok b ((v, some 0) :: P) &&
      ok c ((v, some 1) :: P) && ok d ((v, some 2) :: P)

/-- **Soundness of the tree**: some accepted leaf agrees with the rule. -/
theorem ok_sound (R : ℕ → Option (Fin 3)) : ∀ (t : Cert) (P : PR), ok t P = true →
    Consistent R P → ∃ P' o pre cyc, Consistent R P' ∧ leafOk P' o pre cyc = true
  | .leaf o pre cyc, P, h, hc => ⟨P, o, pre, cyc, hc, h⟩
  | .node v a b c d, P, h, hc => by
    simp only [ok, Bool.and_eq_true] at h
    obtain ⟨⟨⟨ha, hb⟩, hcc⟩, hd⟩ := h
    rcases hR : R v with _ | x
    · exact ok_sound R a _ ha (by rw [← hR]; exact hc.cons v)
    · rcases fin3_cases x with rfl | rfl | rfl
      · exact ok_sound R b _ hb (by rw [← hR]; exact hc.cons v)
      · exact ok_sound R c _ hcc (by rw [← hR]; exact hc.cons v)
      · exact ok_sound R d _ hd (by rw [← hR]; exact hc.cons v)

/-- A single `stepR` round repeats after a whole number of epochs: if `L % 3 = 0` (`hL`),
then the active robot at time `t + L` is the same as at time `t`, since `rob` cycles through
the three robots with period `3`, so `stepR R o c (t + L) f = stepR R o c t f`. The frame `f`
is the same in both rounds. -/
theorem stepR_period (R : ℕ → Option (Fin 3)) (o : Fin 6) (c : E) (t L : ℕ) (hL : L % 3 = 0)
    (f : Fin 6) : stepR R o c (t + L) f = stepR R o c t f := by
  have : rob o (t + L) = rob o t := by
    unfold rob; congr 1; apply Fin.ext; simp only; omega
  unfold stepR; rw [this]

/-- **A leaf never gathers.** -/
theorem leaf_never {R : ℕ → Option (Fin 3)} {P : PR} (hc : Consistent R P) {o : Fin 6}
    {pre cyc : ℕ × ℕ} (h : leafOk P o pre cyc = true) :
    ∀ t, gB (runFrom R o (ori pre cyc) 0 s0 t) = false := by
  simp only [leafOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hL0, hL3⟩, hwalk⟩, hrun⟩ := h
  set p := pre.1
  set L := cyc.1
  set w := ori pre cyc
  set pos := runFrom R o w 0 s0
  cases hra : runOpt P o w p 0 s0 with
  | none => rw [hra] at hrun; simp at hrun
  | some a =>
    rw [hra] at hrun
    simp only [decide_eq_true_eq] at hrun
    have hpa : pos p = a := runOpt_sound hc o w p 0 s0 a hra
    have hcyc : runFrom R o w p a L = a := runOpt_sound hc o w L p a a hrun
    have hw : ∀ i, w (p + i + L) = w (p + i) := fun i => by
      show ori pre cyc _ = ori pre cyc _
      unfold ori
      rw [ite_eq_right (by omega), ite_eq_right (by omega),
        show p + i + L - pre.1 = i + L by omega, show p + i - pre.1 = i by omega,
        Nat.add_mod_right]
    have hper : ∀ i, pos (p + i + L) = pos (p + i) := by
      intro i
      induction i with
      | zero =>
        show runFrom R o w 0 s0 (p + 0 + L) = runFrom R o w 0 s0 (p + 0)
        rw [Nat.add_zero, runFrom_add R o w 0 s0 p L, Nat.zero_add]
        exact (show runFrom R o w p (pos p) L = pos p by rw [hpa]; exact hcyc)
      | succ i ih =>
        rw [show p + (i + 1) + L = (p + i + L) + 1 by omega,
          show p + (i + 1) = (p + i) + 1 by omega]
        show runFrom R o w 0 s0 (p + i + L + 1) = runFrom R o w 0 s0 (p + i + 1)
        rw [runFrom, runFrom]
        rw [show 0 + (p + i + L) = (p + i) + L by omega, show 0 + (p + i) = p + i by omega]
        have := ih
        simp only [pos] at this
        rw [this, hw i, stepR_period R o _ _ L hL3]
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      by_cases ht : t < p + L
      · exact walk_sound hc o w (p + L) 0 s0 hwalk t ht
      · have e : t = p + (t - L - p) + L := by omega
        have := hper (t - L - p)
        rw [← e] at this
        show gB (pos t) = false
        rw [this]
        exact ih _ (by omega)

/-! ## 6. The executions of a leaf -/

/-- The start of the 3-node path: one robot on each of `100`, `000`, `010`. -/
def wP3 : HInstance where
  d := 3
  one_le_d := by norm_num
  k := 3
  one_le := by norm_num
  start := fun r => dec (s0 r)

/-- The rule on patterns. -/
def ruleOn (u : HRule) : ℕ → Option (Fin 3) := fun m => u.move 3 (toView m)

/-- The schedule that activates exactly the single robot `rob o t` at round `t` is allowed by
the scheduler and order of `model_hypercube_rr`: it is sequential (one active robot per
round) and round-robin, because `rob o` runs through the three robots in the order given by
the frame `fr o`. There are no extra hypotheses. -/
theorem rr_of (o : Fin 6) :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order
      (fun t => ({rob o t} : Set (Fin 3))) := by
  show IsSequential _ ∧ RoundRobin _
  refine ⟨⟨fun t => ⟨rob o t, rfl⟩, fun a t => ⟨3 * t + (tblInv o a).val, by omega, ?_⟩⟩,
    ⟨fr o, fun t j hj => ?_⟩⟩
  · show a ∈ ({rob o _} : Set (Fin 3))
    rw [Set.mem_singleton_iff]
    have h1 : rob o (3 * t + (tblInv o a).val) = tbl o (tblInv o a) := by
      have := (tblInv o a).isLt
      unfold rob; congr 1; apply Fin.ext; simp only; omega
    rw [h1, tbl_right]
  · show ({rob o t} : Set (Fin 3)) = {tbl o j}
    congr 1; unfold rob; congr 1; exact Fin.ext hj

/-- The run from the start, round `t` in round `t`. -/
def run0 (R : ℕ → Option (Fin 3)) (o : Fin 6) (w : ℕ → Fin 6) : ℕ → E
  | 0 => s0
  | t + 1 => stepR R o (run0 R o w t) t (w t)

/-- The run `run0 R o w` from the start `s0`, counting rounds from `0`, is the same as the
general run `runFrom R o w 0 s0`: at every round `t` the two configurations agree. -/
theorem run0_eq (R : ℕ → Option (Fin 3)) (o : Fin 6) (w : ℕ → Fin 6) :
    ∀ t, run0 R o w t = runFrom R o w 0 s0 t
  | 0 => rfl
  | t + 1 => by rw [run0, run0_eq R o w t, runFrom, Nat.zero_add]

/-- The positions of the run of the rule `u` along a lasso. -/
def posL (u : HRule) (o : Fin 6) (pre cyc : ℕ × ℕ) (t : ℕ) : Fin 3 → W :=
  fun r => dec (run0 (ruleOn u) o (ori pre cyc) t r)

/-- **The execution** of the rule `u` from `wP3` along a lasso. -/
def execLeaf (u : HRule) (o : Fin 6) (pre cyc : ℕ × ℕ) :
    HExecution Models.axes_hypercube_rr wP3 u where
  pos := posL u o pre cyc
  active t := {rob o t}
  frame t _ := fr (ori pre cyc t)
  start := rfl
  step_active t j hj := by
    have hj' : j = rob o t := hj
    subst hj'
    have hlt : ∀ r, run0 (ruleOn u) o (ori pre cyc) t r < 8 := by
      rw [run0_eq]; exact runFrom_lt s0_lt t
    show dec (stepR (ruleOn u) o (run0 (ruleOn u) o (ori pre cyc) t) t (ori pre cyc t)
        (rob o t)) =
      hdest (dec (run0 (ruleOn u) o (ori pre cyc) t (rob o t))) (fr (ori pre cyc t))
        (u.move 3 (hview .none (fun r => dec (run0 (ruleOn u) o (ori pre cyc) t r))
          (dec (run0 (ruleOn u) o (ori pre cyc) t (rob o t))) (fr (ori pre cyc t))))
    rw [view_eq _ hlt, hdest_mvE]
    unfold stepR
    rw [Function.update_self]
    rfl
  step_idle t j hj := by
    have hj' : j ≠ rob o t := hj
    exact congrArg dec (Function.update_of_ne hj' _ _)
  sched := rr_of o

/-- The node coded `1` (`100`) is adjacent to the node coded `0` (`000`): the two words
differ in exactly one coordinate, coordinate `0`. -/
theorem adj10 : Models.cubeAdj (d := 3) (dec 1) (dec 0) := by
  unfold Models.cubeAdj; decide

/-- The node coded `0` (`000`) is adjacent to the node coded `2` (`010`): the two words
differ in exactly one coordinate, coordinate `1`. -/
theorem adj02 : Models.cubeAdj (d := 3) (dec 0) (dec 2) := by
  unfold Models.cubeAdj; decide

/-- The nodes coded `1` (`100`) and `2` (`010`) are different: their decoded words `dec 1` and `dec 2` differ in coordinate `0`. -/
theorem ne12 : dec 1 ≠ dec 2 := by decide

/-- The occupied nodes of `wP3` are a 3-node path. -/
theorem path3_start : Models.cubeOnPath3 wP3.start := by
  refine ⟨dec 1, dec 0, dec 2, adj10, adj02, ne12, fun j => ?_, ⟨(0 : Fin 3), rfl⟩,
    ⟨(1 : Fin 3), rfl⟩, ⟨(2 : Fin 3), rfl⟩⟩
  rcases fin3_cases j with h | h | h <;> rw [h]
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

/-! ## 7. The certificate

Found by a search over the rule's answers at the patterns the runs meet (canonical frames
only); the subtrees that occur more than once are named `c0`, …, `c35`.  The tree has 362
questions and 1087 leaves (715 distinct subtrees); the lassos have at most 42 rounds. -/

/-- A shared certificate subtree whose root asks the rule's answer at pattern `68`. Its four children, in order, are the leaves for the answers `none`, `some 0`, `some 1` and `some 2`; every leaf uses robot order `0`, and each leaf's `(pre, cyc)` lasso is checked by `leafOk` under `ok`. -/
def c0 : Cert :=
(.node 68
(.leaf 0 (1, 0) (6, 10513))
(.leaf 0 (0, 0) (6, 44268))
(.leaf 0 (0, 0) (6, 28644))
(.leaf 0 (1, 0) (6, 14977)))

/-- A shared certificate subtree whose root asks the rule's answer at pattern `68`. Its four children, in order, are the leaves for the answers `none`, `some 0`, `some 1` and `some 2`; every leaf uses robot order `0`, and each leaf's `(pre, cyc)` lasso is checked by `leafOk` under `ok`. -/
def c1 : Cert :=
(.node 68
(.leaf 0 (1, 0) (6, 11035))
(.leaf 0 (0, 0) (6, 40362))
(.leaf 0 (0, 0) (6, 24738))
(.leaf 0 (1, 0) (6, 10567)))

/-- A shared certificate subtree whose root asks the rule's answer at pattern `4`. Its four children, in order, are the leaves for the answers `none`, `some 0`, `some 1` and `some 2`; every leaf uses robot order `1`, and each leaf's `(pre, cyc)` lasso is checked by `leafOk` under `ok`. -/
def c2 : Cert :=
(.node 4
(.leaf 1 (4, 48) (3, 129))
(.leaf 1 (0, 0) (15, 53768081280))
(.leaf 1 (0, 0) (15, 215757168960))
(.leaf 1 (2, 12) (6, 10633)))

/-- A shared certificate subtree whose root asks the rule's answer at pattern `4`. Its four children, in order, are the leaves for the answers `none`, `some 0`, `some 1` and `some 2`; every leaf uses robot order `1`, and each leaf's `(pre, cyc)` lasso is checked by `leafOk` under `ok`. -/
def c3 : Cert :=
(.node 4
(.leaf 1 (4, 48) (3, 43))
(.leaf 1 (0, 0) (15, 14727068832))
(.leaf 1 (0, 0) (15, 173028194112))
(.leaf 1 (2, 12) (6, 8029)))

/-- A shared certificate subtree whose root asks the rule's answer at pattern `4`. Its four children, in order, are the leaves for the answers `none`, `some 0`, `some 1` and `some 2`; every leaf uses robot order `1`, and each leaf's `(pre, cyc)` lasso is checked by `leafOk` under `ok`. -/
def c4 : Cert :=
(.node 4
(.leaf 1 (4, 48) (3, 0))
(.leaf 1 (0, 0) (15, 1668054648))
(.leaf 1 (0, 0) (15, 159969179928))
(.leaf 1 (2, 12) (6, 9331)))

/-- A shared certificate subtree whose root asks the rule's answer at pattern `64`. The `none` (stay) child is the leaf with robot order `0` and lasso `((2, 6), (3, 0))`; the `some 0`, `some 1` and `some 2` children are the shared subtrees `c2`, `c3` and `c4`, each asking at pattern `4`. -/
def c5 : Cert :=
(.node 64
(.leaf 0 (2, 6) (3, 0))
c2
c3
c4)

/-- A shared certificate subtree whose root asks the rule's answer at pattern `64`. Its four children, in order, are the leaves for the answers `none`, `some 0`, `some 1` and `some 2`; every leaf uses robot order `0`, and each leaf's `(pre, cyc)` lasso is checked by `leafOk` under `ok`. -/
def c6 : Cert :=
(.node 64
(.leaf 0 (4, 294) (3, 0))
(.leaf 0 (2, 6) (6, 17360))
(.leaf 0 (2, 6) (6, 1736))
(.leaf 0 (2, 6) (6, 9548)))

/-- A shared certificate subtree whose root asks the rule's answer at pattern `12`. The `none` (stay) child is the shared subtree `c6`, asking at pattern `64`; the `some 0` and `some 1` children are leaves with robot order `0`; and the `some 2` child is a `64`-node whose `none` child is a leaf and whose other three children are leaves, all with robot order `0`. -/
def c7 : Cert :=
(.node 12
c6
(.leaf 0 (1, 0) (30, 45204688858164939754705))
(.leaf 0 (1, 0) (30, 45306103382652617400619))
(.node 64
(.leaf 0 (2, 6) (3, 0))
(.leaf 0 (1, 0) (6, 9553))
(.leaf 0 (1, 0) (6, 9541))
(.leaf 0 (1, 0) (6, 9547))))

/-- A shared certificate subtree whose root asks the rule's answer at pattern `64`. The `none` (stay) child is a leaf with robot order `0`, while the `some 0`, `some 1` and `some 2` children are leaves with robot order `1`; each leaf's `(pre, cyc)` lasso is checked by `leafOk` under `ok`. -/
def c8 : Cert :=
(.node 64
(.leaf 0 (2, 6) (3, 0))
(.leaf 1 (0, 0) (15, 53768081280))
(.leaf 1 (0, 0) (15, 14727068832))
(.leaf 1 (0, 0) (15, 1668054648)))

/-- A shared certificate subtree whose root asks the rule's answer at pattern `12`. The `none` (stay) child is a leaf with robot order `0`; the `some 0` and `some 1` children are leaves with robot order `1`; and the `some 2` child is a `64`-node whose `none` child is a leaf with robot order `0` and whose other three children are leaves with robot order `1`. -/
def c9 : Cert :=
(.node 12
(.leaf 0 (1, 0) (12, 489639325))
(.leaf 1 (2, 12) (6, 30163))
(.leaf 1 (2, 12) (6, 27559))
(.node 64
(.leaf 0 (2, 6) (3, 0))
(.leaf 1 (0, 0) (6, 5346))
(.leaf 1 (0, 0) (6, 1458))
(.leaf 1 (0, 0) (6, 162))))

/-- A shared certificate subtree whose root asks the rule's answer at pattern `12`. The `none` (stay) child is a leaf with robot order `0`; the `some 0` and `some 1` children are leaves with robot order `1`; and the `some 2` child is a `64`-node whose `none` child is a leaf with robot order `0` and whose other three children are leaves with robot order `1`. -/
def c10 : Cert :=
(.node 12
(.leaf 0 (1, 0) (12, 560190973))
(.leaf 1 (2, 12) (6, 29946))
(.leaf 1 (2, 12) (6, 27342))
(.node 64
(.leaf 0 (2, 6) (3, 0))
(.leaf 1 (0, 0) (6, 5382))
(.leaf 1 (0, 0) (6, 1494))
(.leaf 1 (0, 0) (6, 198))))

/-- A shared certificate subtree whose root asks the rule's answer at pattern `12`. The `none` (stay) child is a leaf with robot order `0`; the `some 0` and `some 1` children are leaves with robot order `1`; and the `some 2` child is a `64`-node whose `none` child is a leaf with robot order `0` and whose other three children are leaves with robot order `1`. Each leaf's `(pre, cyc)` lasso is checked by `leafOk` under `ok`. -/
def c11 : Cert :=
(.node 12
(.leaf 0 (1, 0) (12, 594783013))
(.leaf 1 (2, 12) (6, 24304))
(.leaf 1 (2, 12) (6, 26908))
(.node 64
(.leaf 0 (2, 6) (3, 0))
(.leaf 1 (0, 0) (6, 5340))
(.leaf 1 (0, 0) (6, 1452))
(.leaf 1 (0, 0) (6, 156))))

/-- A shared certificate subtree whose root asks the rule's answer at pattern `12`. The `none` (stay) child is a leaf with robot order `0`; the `some 0` and `some 1` children are leaves with robot order `1`; and the `some 2` child is a `64`-node whose `none` child is a leaf with robot order `0` and whose other three children are leaves with robot order `1`. Each leaf's `(pre, cyc)` lasso is checked by `leafOk` under `ok`. -/
def c12 : Cert :=
(.node 12
(.leaf 0 (1, 0) (12, 524231365))
(.leaf 1 (2, 12) (6, 24521))
(.leaf 1 (2, 12) (6, 27125))
(.node 64
(.leaf 0 (2, 6) (3, 0))
(.leaf 1 (0, 0) (6, 5376))
(.leaf 1 (0, 0) (6, 1488))
(.leaf 1 (0, 0) (6, 192))))

/-- A shared certificate subtree whose root asks the rule's answer at pattern `64`. The `none` (stay) child is the leaf with robot order `0` and lasso `((2, 6), (3, 0))`; the `some 0`, `some 1` and `some 2` children are leaves with robot order `1`, each with prefix `(0, 0)` and a cycle of length `15`. Each leaf's `(pre, cyc)` lasso is checked by `leafOk` under `ok`. -/
def c13 : Cert :=
(.node 64
(.leaf 0 (2, 6) (3, 0))
(.leaf 1 (0, 0) (15, 215757168960))
(.leaf 1 (0, 0) (15, 173028194112))
(.leaf 1 (0, 0) (15, 159969179928)))

/-- A shared certificate subtree whose root asks the rule's answer at pattern `12`. The `none` (stay) child is a leaf with robot order `0`; the `some 0` and `some 1` children are leaves with robot order `1`; and the `some 2` child is a `64`-node whose `none` child is a leaf with robot order `0` and whose other three children are leaves with robot order `1`. Each leaf's `(pre, cyc)` lasso is checked by `leafOk` under `ok`. -/
def c14 : Cert :=
(.node 12
(.leaf 0 (1, 0) (12, 489639325))
(.leaf 1 (2, 12) (6, 30163))
(.leaf 1 (2, 12) (6, 27559))
(.node 64
(.leaf 0 (2, 6) (3, 0))
(.leaf 1 (0, 0) (6, 20898))
(.leaf 1 (0, 0) (6, 17010))
(.leaf 1 (0, 0) (6, 15714))))

/-- A shared certificate subtree whose root asks the rule's answer at pattern `12`. The `none` (stay) child is a leaf with robot order `0`; the `some 0` and `some 1` children are leaves with robot order `1`; and the `some 2` child is a `64`-node whose `none` child is a leaf with robot order `0` and whose other three children are leaves with robot order `1`. Each leaf's `(pre, cyc)` lasso is checked by `leafOk` under `ok`. -/
def c15 : Cert :=
(.node 12
(.leaf 0 (1, 0) (12, 560190973))
(.leaf 1 (2, 12) (6, 29946))
(.leaf 1 (2, 12) (6, 27342))
(.node 64
(.leaf 0 (2, 6) (3, 0))
(.leaf 1 (0, 0) (6, 20934))
(.leaf 1 (0, 0) (6, 17046))
(.leaf 1 (0, 0) (6, 15750))))

/-- A shared certificate subtree whose root asks the rule's answer at pattern `12`. The `none` (stay) child is a leaf with robot order `0`; the `some 0` and `some 1` children are leaves with robot order `1`; and the `some 2` child is a `64`-node whose `none` child is a leaf with robot order `0` and whose other three children are leaves with robot order `1`. Each leaf's `(pre, cyc)` lasso is checked by `leafOk` under `ok`. -/
def c16 : Cert :=
(.node 12
(.leaf 0 (1, 0) (12, 594783013))
(.leaf 1 (2, 12) (6, 24304))
(.leaf 1 (2, 12) (6, 26908))
(.node 64
(.leaf 0 (2, 6) (3, 0))
(.leaf 1 (0, 0) (6, 20892))
(.leaf 1 (0, 0) (6, 17004))
(.leaf 1 (0, 0) (6, 15708))))

/-- A shared certificate subtree whose root asks the rule's answer at pattern `12`. The `none` (stay) child is a leaf with robot order `0`; the `some 0` and `some 1` children are leaves with robot order `1`; and the `some 2` child is a `64`-node whose `none` child is a leaf with robot order `0` and whose other three children are leaves with robot order `1`. Each leaf's `(pre, cyc)` lasso is checked by `leafOk` under `ok`. -/
def c17 : Cert :=
(.node 12
(.leaf 0 (1, 0) (12, 524231365))
(.leaf 1 (2, 12) (6, 24521))
(.leaf 1 (2, 12) (6, 27125))
(.node 64
(.leaf 0 (2, 6) (3, 0))
(.leaf 1 (0, 0) (6, 20928))
(.leaf 1 (0, 0) (6, 17040))
(.leaf 1 (0, 0) (6, 15744))))

/-- A shared certificate subtree whose root asks the rule's answer at pattern `12`. The `none` (stay), `some 0` and `some 1` children are leaves with robot order `0` and prefix `(1, 0)`, with cycles of lengths `3`, `6` and `6`; the `some 2` child is a leaf with robot order `1` and lasso `((2, 12), (6, 10633))`. Each leaf's `(pre, cyc)` lasso is checked by `leafOk` under `ok`. -/
def c18 : Cert :=
(.node 12
(.leaf 0 (1, 0) (3, 49))
(.leaf 0 (1, 0) (6, 10513))
(.leaf 0 (1, 0) (6, 11035))
(.leaf 1 (2, 12) (6, 10633)))

/-- A shared certificate subtree whose root asks the rule's answer at pattern `20`. The `none` (stay) child is a leaf with robot order `1` and lasso `((2, 12), (3, 96))`, and the `some 0` child is a leaf with robot order `1` and prefix `(0, 0)`. The `some 1` and `some 2` children are `12`-nodes: in each, the `none` and `some 2` children are leaves with robot order `0` and the `some 0` and `some 1` children are leaves with robot order `1`. Each leaf's `(pre, cyc)` lasso is checked by `leafOk` under `ok`. -/
def c19 : Cert :=
(.node 20
(.leaf 1 (2, 12) (3, 96))
(.leaf 1 (0, 0) (6, 35154))
(.node 12
(.leaf 0 (1, 0) (12, 489639325))
(.leaf 1 (2, 12) (6, 30163))
(.leaf 1 (2, 12) (6, 27559))
(.leaf 0 (1, 0) (6, 10477)))
(.node 12
(.leaf 0 (1, 0) (12, 560190973))
(.leaf 1 (2, 12) (6, 29946))
(.leaf 1 (2, 12) (6, 27342))
(.leaf 0 (1, 0) (6, 11773))))

/-- A shared certificate subtree whose root asks the rule's answer at pattern `20`. The `none` (stay) child is a leaf with robot order `1` and lasso `((2, 12), (3, 76))`, and the `some 0` child is a leaf with robot order `1` and prefix `(0, 0)`. The `some 1` and `some 2` children are `12`-nodes: in each, the `none` and `some 2` children are leaves with robot order `0` and the `some 0` and `some 1` children are leaves with robot order `1`. Each leaf's `(pre, cyc)` lasso is checked by `leafOk` under `ok`. -/
def c20 : Cert :=
(.node 20
(.leaf 1 (2, 12) (3, 76))
(.leaf 1 (0, 0) (6, 33852))
(.node 12
(.leaf 0 (1, 0) (12, 594783013))
(.leaf 1 (2, 12) (6, 24304))
(.leaf 1 (2, 12) (6, 26908))
(.leaf 0 (1, 0) (6, 10693)))
(.node 12
(.leaf 0 (1, 0) (12, 524231365))
(.leaf 1 (2, 12) (6, 24521))
(.leaf 1 (2, 12) (6, 27125))
(.leaf 0 (1, 0) (6, 11989))))

/-- A shared certificate subtree whose root asks the rule's answer at pattern `12`. The `none` (stay), `some 0` and `some 1` children are leaves with robot order `0` and prefix `(1, 0)`, with cycles of lengths `3`, `6` and `6`; the `some 2` child is a leaf with robot order `1` and lasso `((2, 12), (6, 8029))`. Each leaf's `(pre, cyc)` lasso is checked by `leafOk` under `ok`. -/
def c21 : Cert :=
(.node 12
(.leaf 0 (1, 0) (3, 49))
(.leaf 0 (1, 0) (6, 10513))
(.leaf 0 (1, 0) (6, 11035))
(.leaf 1 (2, 12) (6, 8029)))

/-- A shared certificate subtree whose root asks the rule's answer at pattern `20`. The `none` (stay) child is a leaf with robot order `1` and lasso `((2, 12), (3, 96))`, and the `some 0` child is a leaf with robot order `1` and prefix `(0, 0)`. The `some 1` and `some 2` children are `12`-nodes: in each, the `none` and `some 2` children are leaves with robot order `0` and the `some 0` and `some 1` children are leaves with robot order `1`. Each leaf's `(pre, cyc)` lasso is checked by `leafOk` under `ok`. -/
def c22 : Cert :=
(.node 20
(.leaf 1 (2, 12) (3, 96))
(.leaf 1 (0, 0) (6, 35154))
(.node 12
(.leaf 0 (1, 0) (12, 489639325))
(.leaf 1 (2, 12) (6, 30163))
(.leaf 1 (2, 12) (6, 27559))
(.leaf 0 (1, 0) (6, 12751)))
(.node 12
(.leaf 0 (1, 0) (12, 560190973))
(.leaf 1 (2, 12) (6, 29946))
(.leaf 1 (2, 12) (6, 27342))
(.leaf 0 (1, 0) (6, 11455))))

def c23 : Cert :=
(.node 20
(.leaf 1 (2, 12) (3, 76))
(.leaf 1 (0, 0) (6, 33852))
(.node 12
(.leaf 0 (1, 0) (12, 594783013))
(.leaf 1 (2, 12) (6, 24304))
(.leaf 1 (2, 12) (6, 26908))
(.leaf 0 (1, 0) (6, 12535)))
(.node 12
(.leaf 0 (1, 0) (12, 524231365))
(.leaf 1 (2, 12) (6, 24521))
(.leaf 1 (2, 12) (6, 27125))
(.leaf 0 (1, 0) (6, 11239))))

def c24 : Cert :=
(.node 12
(.leaf 0 (1, 0) (3, 49))
(.leaf 0 (1, 0) (6, 10513))
(.leaf 0 (1, 0) (6, 11035))
(.leaf 1 (2, 12) (6, 9331)))

def c25 : Cert :=
(.node 20
(.leaf 1 (2, 12) (3, 96))
(.leaf 1 (0, 0) (6, 35154))
(.node 12
(.leaf 0 (1, 0) (12, 489639325))
(.leaf 1 (2, 12) (6, 30163))
(.leaf 1 (2, 12) (6, 27559))
(.leaf 0 (1, 0) (6, 12745)))
(.node 12
(.leaf 0 (1, 0) (12, 560190973))
(.leaf 1 (2, 12) (6, 29946))
(.leaf 1 (2, 12) (6, 27342))
(.leaf 0 (1, 0) (6, 11449))))

def c26 : Cert :=
(.node 20
(.leaf 1 (2, 12) (3, 76))
(.leaf 1 (0, 0) (6, 33852))
(.node 12
(.leaf 0 (1, 0) (12, 594783013))
(.leaf 1 (2, 12) (6, 24304))
(.leaf 1 (2, 12) (6, 26908))
(.leaf 0 (1, 0) (6, 12529)))
(.node 12
(.leaf 0 (1, 0) (12, 524231365))
(.leaf 1 (2, 12) (6, 24521))
(.leaf 1 (2, 12) (6, 27125))
(.leaf 0 (1, 0) (6, 11233))))

def c27 : Cert :=
(.node 64
(.leaf 0 (2, 6) (3, 0))
(.leaf 0 (1, 0) (6, 10633))
(.leaf 0 (1, 0) (6, 8029))
(.leaf 0 (1, 0) (6, 9331)))

def c28 : Cert :=
(.node 12
(.node 65
(.leaf 0 (1, 0) (6, 9553))
(.leaf 1 (1, 0) (6, 9548))
(.node 20
(.leaf 1 (2, 12) (3, 96))
(.leaf 1 (0, 0) (6, 35154))
(.leaf 1 (1, 0) (12, 488872046))
(.leaf 1 (1, 0) (12, 549619460)))
(.node 20
(.leaf 1 (2, 12) (3, 76))
(.leaf 1 (0, 0) (6, 33852))
(.leaf 1 (1, 0) (12, 586011920))
(.leaf 1 (1, 0) (12, 525264506))))
(.leaf 0 (1, 0) (6, 14977))
(.leaf 0 (1, 0) (6, 10567))
c27)

def c29 : Cert :=
(.node 4
(.leaf 1 (2, 12) (3, 43))
(.leaf 1 (0, 0) (12, 984835956))
(.leaf 1 (0, 0) (12, 254187336))
c6)

def c30 : Cert :=
(.node 4
(.leaf 1 (2, 12) (3, 43))
(.leaf 1 (0, 0) (12, 984835956))
(.leaf 1 (0, 0) (12, 254187336))
(.leaf 0 (1, 0) (30, 45204688858164939754705)))

def c31 : Cert :=
(.node 4
(.leaf 1 (2, 12) (3, 43))
(.leaf 1 (0, 0) (12, 984835956))
(.leaf 1 (0, 0) (12, 254187336))
(.leaf 0 (1, 0) (30, 45306103382652617400619)))

def c32 : Cert :=
(.node 4
(.leaf 1 (2, 12) (3, 43))
(.leaf 1 (0, 0) (12, 984835956))
(.leaf 1 (0, 0) (12, 254187336))
(.leaf 0 (1, 0) (6, 9553)))

def c33 : Cert :=
(.node 4
(.leaf 1 (2, 12) (3, 43))
(.leaf 1 (0, 0) (12, 984835956))
(.leaf 1 (0, 0) (12, 254187336))
(.leaf 0 (1, 0) (6, 9541)))

def c34 : Cert :=
(.node 4
(.leaf 1 (2, 12) (3, 43))
(.leaf 1 (0, 0) (12, 984835956))
(.leaf 1 (0, 0) (12, 254187336))
(.leaf 0 (1, 0) (6, 9547)))

def c35 : Cert :=
(.node 4
(.leaf 1 (2, 12) (3, 43))
(.leaf 1 (0, 0) (12, 984835956))
(.leaf 1 (0, 0) (12, 254187336))
(.leaf 1 (1, 0) (6, 9548)))

/-- **The certificate.** -/
def cert : Cert :=
(.node 5
(.node 3
(.leaf 0 (0, 0) (3, 72))
(.node 4
(.leaf 2 (1, 0) (3, 0))
(.leaf 0 (0, 0) (24, 1624587887424554364))
(.leaf 0 (0, 0) (24, 1850021817248607276))
(.node 68
(.node 64
(.leaf 2 (2, 2) (3, 0))
(.node 65
(.node 12
(.leaf 2 (2, 0) (3, 144))
(.leaf 2 (2, 0) (6, 32868))
(.leaf 2 (2, 0) (6, 37692))
(.leaf 2 (7, 23328) (6, 24087)))
(.leaf 2 (1, 2) (6, 36456))
(.node 20
(.leaf 2 (4, 2) (3, 16))
(.leaf 0 (0, 0) (42, 213880676655695617340570357392896))
(.node 12
(.leaf 2 (2, 0) (12, 1486563120))
(.leaf 2 (3, 2) (6, 22134))
(.leaf 2 (3, 2) (6, 6510))
(.leaf 2 (2, 0) (6, 33048)))
(.node 12
(.leaf 2 (2, 0) (12, 1909873008))
(.leaf 2 (3, 2) (6, 20832))
(.leaf 2 (3, 2) (6, 5208))
(.leaf 2 (2, 0) (6, 40824))))
(.node 20
(.leaf 2 (4, 2) (3, 26))
(.leaf 0 (0, 0) (42, 216108600636597964854593606591040))
(.node 12
(.leaf 2 (2, 0) (12, 2007775008))
(.leaf 2 (3, 2) (6, 35154))
(.leaf 2 (3, 2) (6, 11718))
(.leaf 2 (2, 0) (6, 31752)))
(.node 12
(.leaf 2 (2, 0) (12, 1584465120))
(.leaf 2 (3, 2) (6, 33852))
(.leaf 2 (3, 2) (6, 10416))
(.leaf 2 (2, 0) (6, 39528)))))
(.node 65
(.node 12
(.leaf 2 (2, 0) (3, 144))
(.leaf 2 (2, 0) (6, 32868))
(.leaf 2 (2, 0) (6, 37692))
(.leaf 2 (7, 101088) (6, 8029)))
(.leaf 2 (1, 2) (6, 32550))
(.node 20
(.leaf 2 (4, 434) (3, 76))
(.leaf 0 (0, 0) (42, 214869279073216718593223060603040))
(.node 12
(.leaf 2 (2, 0) (12, 1486563120))
(.leaf 2 (3, 2) (6, 5642))
(.leaf 2 (3, 2) (6, 21266))
(.leaf 2 (2, 0) (6, 42984)))
(.node 12
(.leaf 2 (2, 0) (12, 1909873008))
(.leaf 2 (3, 2) (6, 6944))
(.leaf 2 (3, 2) (6, 22568))
(.leaf 2 (2, 0) (6, 35208))))
(.node 20
(.leaf 2 (4, 434) (3, 96))
(.leaf 0 (0, 0) (42, 217097187581675582522663524134624))
(.node 12
(.leaf 2 (2, 0) (12, 2007775008))
(.leaf 2 (3, 2) (6, 40796))
(.leaf 2 (3, 2) (6, 25172))
(.leaf 2 (2, 0) (6, 41688)))
(.node 12
(.leaf 2 (2, 0) (12, 1584465120))
(.leaf 2 (3, 2) (6, 39494))
(.leaf 2 (3, 2) (6, 23870))
(.leaf 2 (2, 0) (6, 33912)))))
(.node 65
(.node 12
(.leaf 2 (2, 0) (3, 144))
(.leaf 2 (2, 0) (6, 32868))
(.leaf 2 (2, 0) (6, 37692))
(.leaf 2 (7, 186624) (6, 0)))
(.leaf 2 (1, 2) (6, 31248))
(.node 20
(.leaf 2 (4, 866) (3, 146))
(.leaf 0 (0, 0) (42, 215240597347306257252522597697344))
(.node 12
(.leaf 2 (2, 0) (12, 1486563120))
(.leaf 2 (3, 2) (6, 11284))
(.leaf 2 (3, 2) (6, 34720))
(.leaf 2 (2, 0) (6, 43020)))
(.node 12
(.leaf 2 (2, 0) (12, 1909873008))
(.leaf 2 (3, 2) (6, 12586))
(.leaf 2 (3, 2) (6, 36022))
(.leaf 2 (2, 0) (6, 35244))))
(.node 20
(.leaf 2 (4, 866) (3, 156))
(.leaf 0 (0, 0) (42, 217468505631961094327521609599360))
(.node 12
(.leaf 2 (2, 0) (12, 2007775008))
(.leaf 2 (3, 2) (6, 24304))
(.leaf 2 (3, 2) (6, 39928))
(.leaf 2 (2, 0) (6, 41724)))
(.node 12
(.leaf 2 (2, 0) (12, 1584465120))
(.leaf 2 (3, 2) (6, 25606))
(.leaf 2 (3, 2) (6, 41230))
(.leaf 2 (2, 0) (6, 33948))))))
(.leaf 2 (0, 0) (12, 2045816136))
(.leaf 2 (0, 0) (12, 1323565776))
(.node 64
(.leaf 2 (2, 2) (3, 0))
(.node 65
(.node 12
(.leaf 2 (2, 0) (6, 31128))
(.leaf 2 (2, 0) (12, 1637829528))
(.leaf 2 (2, 0) (12, 1715591688))
(.leaf 2 (4, 864) (6, 5208)))
(.leaf 2 (1, 0) (6, 31248))
(.node 20
(.leaf 2 (4, 864) (3, 156))
(.leaf 0 (0, 0) (42, 213880676655695617340570357392896))
(.leaf 2 (2, 0) (12, 1544719956))
(.leaf 2 (2, 0) (12, 1905845136)))
(.node 20
(.leaf 2 (4, 864) (3, 146))
(.leaf 0 (0, 0) (42, 216108600636597964854593606591040))
(.leaf 2 (2, 0) (12, 1951195740))
(.leaf 2 (2, 0) (12, 1586711256))))
(.node 65
(.node 12
(.leaf 2 (2, 0) (6, 31128))
(.leaf 2 (2, 0) (12, 1637829528))
(.leaf 2 (2, 0) (12, 1715591688))
(.leaf 2 (4, 864) (6, 1302)))
(.leaf 2 (1, 0) (6, 31248))
(.node 20
(.leaf 2 (4, 864) (3, 156))
(.leaf 0 (0, 0) (42, 214845767861855068034953139998368))
(.leaf 2 (2, 0) (12, 1544719956))
(.leaf 2 (2, 0) (12, 1905845136)))
(.node 20
(.leaf 2 (4, 864) (3, 146))
(.leaf 0 (0, 0) (42, 215219962268350305053260229406432))
(.leaf 2 (2, 0) (12, 1951195740))
(.leaf 2 (2, 0) (12, 1586711256))))
(.node 65
(.node 12
(.leaf 2 (2, 0) (6, 31128))
(.leaf 2 (2, 0) (12, 1637829528))
(.leaf 2 (2, 0) (12, 1715591688))
(.leaf 2 (4, 864) (6, 0)))
(.leaf 2 (1, 0) (6, 31248))
(.node 20
(.leaf 2 (4, 864) (3, 156))
(.leaf 0 (0, 0) (42, 217447884657044756764874947819584))
(.leaf 2 (2, 0) (12, 1544719956))
(.leaf 2 (2, 0) (12, 1905845136)))
(.node 20
(.leaf 2 (4, 864) (3, 146))
(.leaf 0 (0, 0) (42, 215219960147294488190904211518336))
(.leaf 2 (2, 0) (12, 1951195740))
(.leaf 2 (2, 0) (12, 1586711256)))))))
(.node 4
(.leaf 2 (1, 0) (3, 0))
(.leaf 0 (0, 0) (24, 1580680106683350192))
(.leaf 0 (0, 0) (24, 1893929597989811424))
(.node 68
(.node 64
(.leaf 2 (2, 0) (3, 0))
(.node 65
(.node 12
(.leaf 2 (2, 2) (3, 144))
(.leaf 2 (2, 2) (6, 32868))
(.leaf 2 (2, 2) (6, 37692))
(.leaf 2 (7, 23330) (6, 24087)))
(.leaf 2 (1, 0) (6, 36456))
(.node 20
(.leaf 2 (4, 0) (3, 16))
(.leaf 0 (0, 0) (42, 213901305578984168229588545120268))
(.node 12
(.leaf 2 (2, 2) (12, 1486563120))
(.leaf 2 (3, 0) (6, 22134))
(.leaf 2 (3, 0) (6, 6510))
(.leaf 2 (2, 2) (6, 33048)))
(.node 12
(.leaf 2 (2, 2) (12, 1909873008))
(.leaf 2 (3, 0) (6, 20832))
(.leaf 2 (3, 0) (6, 5208))
(.leaf 2 (2, 2) (6, 40824))))
(.node 20
(.leaf 2 (4, 0) (3, 26))
(.leaf 0 (0, 0) (42, 216129229596732300652574716233036))
(.node 12
(.leaf 2 (2, 2) (12, 2007775008))
(.leaf 2 (3, 0) (6, 35154))
(.leaf 2 (3, 0) (6, 11718))
(.leaf 2 (2, 2) (6, 31752)))
(.node 12
(.leaf 2 (2, 2) (12, 1584465120))
(.leaf 2 (3, 0) (6, 33852))
(.leaf 2 (3, 0) (6, 10416))
(.leaf 2 (2, 2) (6, 39528)))))
(.node 65
(.node 12
(.leaf 2 (2, 2) (3, 144))
(.leaf 2 (2, 2) (6, 32868))
(.leaf 2 (2, 2) (6, 37692))
(.leaf 2 (7, 101090) (6, 8029)))
(.leaf 2 (1, 0) (6, 32550))
(.node 20
(.leaf 2 (4, 432) (3, 76))
(.leaf 0 (0, 0) (42, 214848650149928167704204872875692))
(.node 12
(.leaf 2 (2, 2) (12, 1486563120))
(.leaf 2 (3, 0) (6, 5642))
(.leaf 2 (3, 0) (6, 21266))
(.leaf 2 (2, 2) (6, 42984)))
(.node 12
(.leaf 2 (2, 2) (12, 1909873008))
(.leaf 2 (3, 0) (6, 6944))
(.leaf 2 (3, 0) (6, 22568))
(.leaf 2 (2, 2) (6, 35208))))
(.node 20
(.leaf 2 (4, 432) (3, 96))
(.leaf 0 (0, 0) (42, 217076558805770171269497024065772))
(.node 12
(.leaf 2 (2, 2) (12, 2007775008))
(.leaf 2 (3, 0) (6, 40796))
(.leaf 2 (3, 0) (6, 25172))
(.leaf 2 (2, 2) (6, 41688)))
(.node 12
(.leaf 2 (2, 2) (12, 1584465120))
(.leaf 2 (3, 0) (6, 39494))
(.leaf 2 (3, 0) (6, 23870))
(.leaf 2 (2, 2) (6, 33912)))))
(.node 65
(.node 12
(.leaf 2 (2, 2) (3, 144))
(.leaf 2 (2, 2) (6, 32868))
(.leaf 2 (2, 2) (6, 37692))
(.leaf 2 (7, 186626) (6, 0)))
(.leaf 2 (1, 0) (6, 31248))
(.node 20
(.leaf 2 (4, 864) (3, 146))
(.leaf 0 (0, 0) (42, 215219968387171921454541488055372))
(.node 12
(.leaf 2 (2, 2) (12, 1486563120))
(.leaf 2 (3, 0) (6, 11284))
(.leaf 2 (3, 0) (6, 34720))
(.leaf 2 (2, 2) (6, 43020)))
(.node 12
(.leaf 2 (2, 2) (12, 1909873008))
(.leaf 2 (3, 0) (6, 12586))
(.leaf 2 (3, 0) (6, 36022))
(.leaf 2 (2, 2) (6, 35244))))
(.node 20
(.leaf 2 (4, 864) (3, 156))
(.leaf 0 (0, 0) (42, 217447876708672543438503421872012))
(.node 12
(.leaf 2 (2, 2) (12, 2007775008))
(.leaf 2 (3, 0) (6, 24304))
(.leaf 2 (3, 0) (6, 39928))
(.leaf 2 (2, 2) (6, 41724)))
(.node 12
(.leaf 2 (2, 2) (12, 1584465120))
(.leaf 2 (3, 0) (6, 25606))
(.leaf 2 (3, 0) (6, 41230))
(.leaf 2 (2, 2) (6, 33948))))))
(.leaf 2 (0, 0) (12, 2025753626))
(.leaf 2 (0, 0) (12, 1303503266))
(.node 64
(.leaf 2 (2, 0) (3, 0))
(.node 65
(.node 12
(.leaf 2 (2, 2) (6, 31128))
(.leaf 2 (2, 2) (12, 1637829528))
(.leaf 2 (2, 2) (12, 1715591688))
(.leaf 2 (4, 866) (6, 5208)))
(.leaf 2 (1, 0) (6, 36456))
(.node 20
(.leaf 2 (4, 0) (3, 16))
(.leaf 0 (0, 0) (42, 214106002269043295207902494771072))
(.leaf 2 (2, 2) (12, 1544719956))
(.leaf 2 (2, 2) (12, 1905845136)))
(.node 20
(.leaf 2 (4, 0) (3, 26))
(.leaf 0 (0, 0) (42, 216129229596730993185208667202624))
(.leaf 2 (2, 2) (12, 1951195740))
(.leaf 2 (2, 2) (12, 1586711256))))
(.node 65
(.node 12
(.leaf 2 (2, 2) (6, 31128))
(.leaf 2 (2, 2) (12, 1637829528))
(.leaf 2 (2, 2) (12, 1715591688))
(.leaf 2 (4, 866) (6, 1302)))
(.leaf 2 (1, 0) (6, 32550))
(.node 20
(.leaf 2 (4, 432) (3, 76))
(.leaf 0 (0, 0) (42, 214626196286800537528685122697088))
(.leaf 2 (2, 2) (12, 1544719956))
(.leaf 2 (2, 2) (12, 1905845136)))
(.node 20
(.leaf 2 (4, 432) (3, 96))
(.leaf 0 (0, 0) (42, 215217079393188006337260457382976))
(.leaf 2 (2, 2) (12, 1951195740))
(.leaf 2 (2, 2) (12, 1586711256))))
(.node 65
(.node 12
(.leaf 2 (2, 2) (6, 31128))
(.leaf 2 (2, 2) (12, 1637829528))
(.leaf 2 (2, 2) (12, 1715591688))
(.leaf 2 (4, 866) (6, 0)))
(.leaf 2 (1, 0) (6, 31248))
(.node 20
(.leaf 2 (4, 864) (3, 146))
(.leaf 0 (0, 0) (42, 215073361890865598803850128074624))
(.leaf 2 (2, 2) (12, 1544719956))
(.leaf 2 (2, 2) (12, 1905845136)))
(.node 20
(.leaf 2 (4, 864) (3, 156))
(.leaf 0 (0, 0) (42, 217301286129688440680613782930496))
(.leaf 2 (2, 2) (12, 1951195740))
(.leaf 2 (2, 2) (12, 1586711256)))))))
(.node 20
(.leaf 2 (1, 0) (3, 156))
(.leaf 0 (0, 0) (12, 1004143680))
(.node 68
(.node 12
(.node 65
(.leaf 2 (2, 0) (3, 21))
(.node 4
(.leaf 2 (5, 756) (3, 129))
(.leaf 0 (0, 0) (24, 1667777885474015088))
(.leaf 0 (0, 0) (24, 1931021449886737584))
(.node 64
(.leaf 2 (6, 24090) (3, 0))
(.leaf 2 (4, 762) (6, 3906))
(.leaf 2 (4, 762) (6, 19530))
(.leaf 2 (4, 762) (6, 27342))))
(.leaf 2 (1, 0) (12, 1458523710))
(.leaf 2 (1, 0) (12, 1821600918)))
(.node 65
(.leaf 2 (2, 0) (6, 4347))
(.node 4
(.leaf 2 (4, 972) (3, 0))
(.leaf 0 (0, 0) (18, 35750388242772))
(.leaf 0 (0, 0) (18, 41422374212436))
(.leaf 2 (2, 6) (30, 113951779767418530516213)))
(.leaf 2 (1, 0) (6, 42966))
(.leaf 2 (1, 0) (6, 35154)))
(.node 65
(.leaf 2 (2, 0) (6, 4155))
(.node 4
(.leaf 2 (4, 540) (3, 43))
(.leaf 0 (0, 0) (18, 35789570328708))
(.leaf 0 (0, 0) (18, 41448495604356))
(.leaf 2 (2, 6) (30, 113812971108882563531289)))
(.leaf 2 (1, 0) (6, 45570))
(.leaf 2 (1, 0) (6, 37758)))
(.node 64
(.leaf 2 (3, 108) (3, 0))
(.node 4
(.leaf 2 (4, 108) (3, 129))
(.leaf 0 (0, 0) (42, 196317521367355592017759127585664))
(.leaf 0 (0, 0) (42, 169582388139234366779265690094848))
(.leaf 2 (2, 0) (6, 24087)))
(.node 4
(.leaf 2 (4, 108) (3, 43))
(.leaf 0 (0, 0) (42, 189633760309137912933812656418496))
(.leaf 0 (0, 0) (42, 162898624644077413577521522296576))
(.leaf 2 (2, 0) (6, 26691)))
(.node 4
(.leaf 2 (4, 108) (3, 0))
(.leaf 0 (0, 0) (42, 187640688453299756624617593567264))
(.leaf 0 (0, 0) (42, 160905601650696934341864273501600))
(.leaf 2 (2, 0) (6, 27993)))))
(.leaf 2 (0, 0) (6, 40362))
(.leaf 2 (0, 0) (6, 24738))
(.node 65
(.node 12
(.leaf 2 (2, 0) (6, 4017))
(.leaf 2 (2, 0) (12, 188739963))
(.leaf 2 (2, 0) (12, 182555043))
(.node 64
(.leaf 2 (3, 108) (3, 0))
(.node 4
(.leaf 2 (4, 108) (3, 129))
(.leaf 0 (0, 0) (18, 41430413890116))
(.leaf 0 (0, 0) (18, 35788193235396))
(.leaf 2 (2, 0) (6, 24087)))
(.node 4
(.leaf 2 (4, 108) (3, 43))
(.leaf 0 (0, 0) (18, 40019858843076))
(.leaf 0 (0, 0) (18, 34377638188356))
(.leaf 2 (2, 0) (6, 26691)))
(.node 4
(.leaf 2 (4, 108) (3, 0))
(.leaf 0 (0, 0) (18, 39603293359812))
(.leaf 0 (0, 0) (18, 33961072985028))
(.leaf 2 (2, 0) (6, 27993)))))
(.node 4
(.leaf 2 (4, 114) (3, 129))
(.leaf 0 (0, 0) (42, 169644275439892395452591159306052))
(.leaf 0 (0, 0) (42, 196379407695079429571214489129732))
(.leaf 2 (2, 6) (6, 24087)))
(.leaf 2 (1, 0) (12, 1494097111))
(.leaf 2 (1, 0) (12, 1855222291))))
(.node 68
(.node 12
(.node 65
(.leaf 2 (2, 0) (3, 21))
(.node 4
(.leaf 2 (5, 756) (3, 129))
(.leaf 0 (0, 0) (24, 1667676325456880532))
(.leaf 0 (0, 0) (24, 1930919889869603028))
(.node 64
(.leaf 2 (6, 24084) (3, 0))
(.leaf 2 (4, 756) (6, 3906))
(.leaf 2 (4, 756) (6, 19530))
(.leaf 2 (4, 756) (6, 27342))))
(.leaf 2 (1, 0) (12, 1821600918))
(.leaf 2 (1, 0) (12, 1458523710)))
(.node 65
(.leaf 2 (2, 0) (6, 3477))
(.node 4
(.leaf 2 (4, 978) (3, 0))
(.leaf 0 (0, 0) (18, 35750025445680))
(.leaf 0 (0, 0) (18, 41422011415344))
(.leaf 2 (2, 0) (30, 113951779767418530516213)))
(.leaf 2 (1, 0) (6, 43183))
(.leaf 2 (1, 0) (6, 35371)))
(.node 65
(.leaf 2 (2, 0) (6, 1785))
(.node 4
(.leaf 2 (4, 546) (3, 43))
(.leaf 0 (0, 0) (18, 35789207531616))
(.leaf 0 (0, 0) (18, 41448132807264))
(.leaf 2 (2, 0) (30, 113812971108882563531289)))
(.leaf 2 (1, 0) (6, 45787))
(.leaf 2 (1, 0) (6, 37975)))
(.node 64
(.leaf 2 (3, 114) (3, 0))
(.node 4
(.leaf 2 (4, 114) (3, 129))
(.leaf 0 (0, 0) (42, 196379407695071825777258627792292))
(.leaf 0 (0, 0) (42, 169644274466950600538765190301476))
(.leaf 2 (2, 6) (6, 24087)))
(.node 4
(.leaf 2 (4, 114) (3, 43))
(.leaf 0 (0, 0) (42, 189695646636854146693312156625124))
(.leaf 0 (0, 0) (42, 162960511413943066244576085478692))
(.leaf 2 (2, 6) (6, 26691)))
(.node 4
(.leaf 2 (4, 114) (3, 0))
(.leaf 0 (0, 0) (42, 187702575223165409291672156749380))
(.leaf 0 (0, 0) (42, 160967488420562587008918836683716))
(.leaf 2 (2, 6) (6, 27993)))))
(.leaf 2 (0, 0) (6, 39060))
(.leaf 2 (0, 0) (6, 23436))
(.node 65
(.node 12
(.leaf 2 (2, 0) (6, 4647))
(.leaf 2 (2, 0) (12, 264291663))
(.leaf 2 (2, 0) (12, 41634543))
(.node 64
(.leaf 2 (3, 114) (3, 0))
(.node 4
(.leaf 2 (4, 114) (3, 129))
(.leaf 0 (0, 0) (18, 41430051093024))
(.leaf 0 (0, 0) (18, 35787830438304))
(.leaf 2 (2, 6) (6, 24087)))
(.node 4
(.leaf 2 (4, 114) (3, 43))
(.leaf 0 (0, 0) (18, 40019496045984))
(.leaf 0 (0, 0) (18, 34377275391264))
(.leaf 2 (2, 6) (6, 26691)))
(.node 4
(.leaf 2 (4, 114) (3, 0))
(.leaf 0 (0, 0) (18, 39602930562720))
(.leaf 0 (0, 0) (18, 33960710187936))
(.leaf 2 (2, 6) (6, 27993)))))
(.node 4
(.leaf 2 (4, 108) (3, 129))
(.leaf 0 (0, 0) (42, 169582388670026742785536596123936))
(.leaf 0 (0, 0) (42, 196317521367363195811714988923104))
(.leaf 2 (2, 0) (6, 24087)))
(.leaf 2 (1, 0) (12, 1504128366))
(.leaf 2 (1, 0) (12, 1865253546))))))
(.node 1
(.leaf 0 (1, 0) (3, 86))
(.leaf 0 (1, 0) (6, 18662))
(.leaf 0 (0, 0) (6, 6174))
(.leaf 0 (0, 0) (6, 14160)))
(.leaf 0 (0, 0) (12, 746325372))
(.node 3
(.node 65
(.node 12
(.node 68
(.leaf 0 (1, 0) (3, 49))
(.leaf 0 (0, 0) (9, 9254382))
(.leaf 0 (0, 0) (9, 5894502))
(.leaf 0 (1, 0) (6, 9553)))
c0
c1
c5)
(.node 4
(.leaf 1 (2, 12) (3, 43))
(.leaf 1 (0, 0) (12, 984835956))
(.leaf 1 (0, 0) (12, 254187336))
(.node 68
c7
(.leaf 1 (0, 0) (15, 72089332824))
(.leaf 1 (0, 0) (15, 45964586208))
(.leaf 1 (1, 0) (6, 9548))))
(.node 20
(.leaf 1 (2, 12) (3, 96))
(.leaf 1 (0, 0) (6, 35154))
(.node 68
(.node 12
(.leaf 0 (1, 0) (12, 489639325))
(.leaf 1 (2, 12) (6, 30163))
(.leaf 1 (2, 12) (6, 27559))
(.node 64
(.leaf 0 (2, 6) (3, 0))
(.leaf 0 (1, 0) (6, 10477))
(.leaf 0 (1, 0) (6, 12751))
(.leaf 0 (1, 0) (6, 12745))))
(.leaf 1 (0, 0) (15, 69145834692))
(.leaf 1 (0, 0) (15, 43029485940))
(.leaf 1 (1, 0) (12, 488872046)))
(.node 68
(.node 12
(.leaf 0 (1, 0) (12, 560190973))
(.leaf 1 (2, 12) (6, 29946))
(.leaf 1 (2, 12) (6, 27342))
(.node 64
(.leaf 0 (2, 6) (3, 0))
(.leaf 0 (1, 0) (6, 11773))
(.leaf 0 (1, 0) (6, 11455))
(.leaf 0 (1, 0) (6, 11449))))
(.leaf 1 (0, 0) (15, 66968772456))
(.leaf 1 (0, 0) (15, 40852423704))
(.leaf 1 (1, 0) (12, 549619460))))
(.node 20
(.leaf 1 (2, 12) (3, 76))
(.leaf 1 (0, 0) (6, 33852))
(.node 68
(.node 12
(.leaf 0 (1, 0) (12, 594783013))
(.leaf 1 (2, 12) (6, 24304))
(.leaf 1 (2, 12) (6, 26908))
(.node 64
(.leaf 0 (2, 6) (3, 0))
(.leaf 0 (1, 0) (6, 10693))
(.leaf 0 (1, 0) (6, 12535))
(.leaf 0 (1, 0) (6, 12529))))
(.leaf 1 (0, 0) (15, 69370003344))
(.leaf 1 (0, 0) (15, 40607548752))
(.leaf 1 (1, 0) (12, 586011920)))
(.node 68
(.node 12
(.leaf 0 (1, 0) (12, 524231365))
(.leaf 1 (2, 12) (6, 24521))
(.leaf 1 (2, 12) (6, 27125))
(.node 64
(.leaf 0 (2, 6) (3, 0))
(.leaf 0 (1, 0) (6, 11989))
(.leaf 0 (1, 0) (6, 11239))
(.leaf 0 (1, 0) (6, 11233))))
(.leaf 1 (0, 0) (15, 67193500908))
(.leaf 1 (0, 0) (15, 42784610988))
(.leaf 1 (1, 0) (12, 525264506)))))
(.node 4
(.leaf 2 (1, 0) (3, 0))
(.node 1
(.leaf 2 (2, 2) (3, 86))
(.node 65
(.node 12
(.node 68
(.leaf 0 (1, 0) (3, 49))
(.leaf 0 (0, 0) (30, 203369039583221412124854))
(.leaf 0 (0, 0) (30, 129311521205620751342790))
(.leaf 0 (1, 0) (6, 9553)))
c0
c1
c8)
(.leaf 1 (0, 0) (12, 984835956))
(.node 20
(.leaf 1 (2, 12) (3, 96))
(.leaf 1 (0, 0) (6, 35154))
(.node 68
c9
(.leaf 1 (0, 0) (6, 16644))
(.leaf 1 (0, 0) (6, 16212))
(.leaf 1 (1, 0) (12, 488872046)))
(.node 68
c10
(.leaf 1 (0, 0) (6, 16680))
(.leaf 1 (0, 0) (6, 16248))
(.leaf 1 (1, 0) (12, 549619460))))
(.node 20
(.leaf 1 (2, 12) (3, 76))
(.leaf 1 (0, 0) (6, 33852))
(.node 68
c11
(.leaf 1 (0, 0) (6, 16650))
(.leaf 1 (0, 0) (6, 16218))
(.leaf 1 (1, 0) (12, 586011920)))
(.node 68
c12
(.leaf 1 (0, 0) (6, 16686))
(.leaf 1 (0, 0) (6, 16254))
(.leaf 1 (1, 0) (12, 525264506)))))
(.leaf 2 (0, 0) (6, 3038))
(.leaf 2 (0, 0) (6, 10850)))
(.node 1
(.leaf 2 (2, 2) (3, 0))
(.node 65
(.node 12
(.node 68
(.leaf 0 (1, 0) (3, 49))
(.leaf 0 (0, 0) (30, 203454330446223282499638))
(.leaf 0 (0, 0) (30, 129360260233655303863110))
(.leaf 0 (1, 0) (6, 9553)))
c0
c1
c13)
(.leaf 1 (0, 0) (12, 254187336))
(.node 20
(.leaf 1 (2, 12) (3, 96))
(.leaf 1 (0, 0) (6, 35154))
(.node 68
c14
(.leaf 1 (0, 0) (6, 1092))
(.leaf 1 (0, 0) (6, 660))
(.leaf 1 (1, 0) (12, 488872046)))
(.node 68
c15
(.leaf 1 (0, 0) (6, 1128))
(.leaf 1 (0, 0) (6, 696))
(.leaf 1 (1, 0) (12, 549619460))))
(.node 20
(.leaf 1 (2, 12) (3, 76))
(.leaf 1 (0, 0) (6, 33852))
(.node 68
c16
(.leaf 1 (0, 0) (6, 1098))
(.leaf 1 (0, 0) (6, 666))
(.leaf 1 (1, 0) (12, 586011920)))
(.node 68
c17
(.leaf 1 (0, 0) (6, 1134))
(.leaf 1 (0, 0) (6, 702))
(.leaf 1 (1, 0) (12, 525264506)))))
(.leaf 2 (0, 0) (6, 434))
(.leaf 2 (0, 0) (6, 8246)))
(.node 68
(.node 64
(.leaf 2 (2, 2) (3, 0))
(.node 65
c18
(.leaf 2 (1, 2) (6, 36456))
c19
c20)
(.node 65
c21
(.leaf 2 (1, 2) (6, 32550))
c22
c23)
(.node 65
c24
(.leaf 2 (1, 2) (6, 31248))
c25
c26))
(.leaf 2 (0, 0) (12, 2045816136))
(.leaf 2 (0, 0) (12, 1323565776))
c28))
(.node 4
(.leaf 2 (1, 0) (3, 0))
(.node 1
(.leaf 2 (2, 0) (3, 86))
(.node 65
(.node 12
(.node 68
(.leaf 0 (1, 0) (3, 49))
(.leaf 0 (0, 0) (30, 203383254727079648649942))
(.leaf 0 (0, 0) (30, 129302044442709015614118))
(.leaf 0 (1, 0) (6, 9553)))
c0
c1
c8)
(.leaf 1 (0, 0) (12, 984835956))
(.node 20
(.leaf 1 (2, 12) (3, 96))
(.leaf 1 (0, 0) (6, 35154))
(.node 68
c9
(.leaf 1 (0, 0) (6, 19236))
(.leaf 1 (0, 0) (6, 18804))
(.leaf 1 (1, 0) (12, 488872046)))
(.node 68
c10
(.leaf 1 (0, 0) (6, 19272))
(.leaf 1 (0, 0) (6, 18840))
(.leaf 1 (1, 0) (12, 549619460))))
(.node 20
(.leaf 1 (2, 12) (3, 76))
(.leaf 1 (0, 0) (6, 33852))
(.node 68
c11
(.leaf 1 (0, 0) (6, 19242))
(.leaf 1 (0, 0) (6, 18810))
(.leaf 1 (1, 0) (12, 586011920)))
(.node 68
c12
(.leaf 1 (0, 0) (6, 19278))
(.leaf 1 (0, 0) (6, 18846))
(.leaf 1 (1, 0) (12, 525264506)))))
(.leaf 2 (0, 0) (6, 2604))
(.leaf 2 (0, 0) (6, 10416)))
(.node 1
(.leaf 2 (2, 0) (3, 0))
(.node 65
(.node 12
(.node 68
(.leaf 0 (1, 0) (3, 49))
(.leaf 0 (0, 0) (30, 203468545590394975681110))
(.leaf 0 (0, 0) (30, 129369736996096854602022))
(.leaf 0 (1, 0) (6, 9553)))
c0
c1
c13)
(.leaf 1 (0, 0) (12, 254187336))
(.node 20
(.leaf 1 (2, 12) (3, 96))
(.leaf 1 (0, 0) (6, 35154))
(.node 68
c14
(.leaf 1 (0, 0) (6, 3684))
(.leaf 1 (0, 0) (6, 3252))
(.leaf 1 (1, 0) (12, 488872046)))
(.node 68
c15
(.leaf 1 (0, 0) (6, 3720))
(.leaf 1 (0, 0) (6, 3288))
(.leaf 1 (1, 0) (12, 549619460))))
(.node 20
(.leaf 1 (2, 12) (3, 76))
(.leaf 1 (0, 0) (6, 33852))
(.node 68
c16
(.leaf 1 (0, 0) (6, 3690))
(.leaf 1 (0, 0) (6, 3258))
(.leaf 1 (1, 0) (12, 586011920)))
(.node 68
c17
(.leaf 1 (0, 0) (6, 3726))
(.leaf 1 (0, 0) (6, 3294))
(.leaf 1 (1, 0) (12, 525264506)))))
(.leaf 2 (0, 0) (6, 0))
(.leaf 2 (0, 0) (6, 7812)))
(.node 68
(.node 64
(.leaf 2 (2, 0) (3, 0))
(.node 65
c18
(.leaf 2 (1, 0) (6, 36456))
c19
c20)
(.node 65
c21
(.leaf 2 (1, 0) (6, 32550))
c22
c23)
(.node 65
c24
(.leaf 2 (1, 0) (6, 31248))
c25
c26))
(.leaf 2 (0, 0) (12, 2025753626))
(.leaf 2 (0, 0) (12, 1303503266))
c28))
(.node 20
(.leaf 2 (1, 0) (3, 156))
(.node 65
(.node 12
(.node 68
(.leaf 0 (1, 0) (3, 49))
(.leaf 0 (0, 0) (30, 203120725113332505968406))
(.leaf 0 (0, 0) (30, 129716652813526963208742))
(.leaf 0 (1, 0) (6, 9553)))
c0
c1
c5)
(.node 4
(.leaf 1 (2, 12) (3, 43))
(.leaf 1 (0, 0) (12, 984835956))
(.leaf 1 (0, 0) (12, 254187336))
(.node 68
c7
(.leaf 1 (0, 0) (12, 1532992656))
(.leaf 1 (0, 0) (12, 1512836616))
(.leaf 1 (1, 0) (6, 9548))))
(.leaf 1 (0, 0) (6, 35154))
(.leaf 1 (0, 0) (6, 33852)))
(.node 68
(.node 12
(.node 65
(.leaf 0 (1, 0) (3, 49))
c29
(.leaf 0 (1, 0) (12, 489639325))
(.leaf 0 (1, 0) (12, 594783013)))
(.node 65
(.leaf 0 (1, 0) (6, 10513))
c30
(.leaf 2 (1, 0) (6, 42966))
(.leaf 2 (1, 0) (6, 35154)))
(.node 65
(.leaf 0 (1, 0) (6, 11035))
c31
(.leaf 2 (1, 0) (6, 45570))
(.leaf 2 (1, 0) (6, 37758)))
(.node 64
(.leaf 0 (2, 6) (3, 0))
(.node 65
c2
c32
(.leaf 0 (1, 0) (6, 10477))
(.leaf 0 (1, 0) (6, 10693)))
(.node 65
c3
c33
(.leaf 0 (1, 0) (6, 12751))
(.leaf 0 (1, 0) (6, 12535)))
(.node 65
c4
c34
(.leaf 0 (1, 0) (6, 12745))
(.leaf 0 (1, 0) (6, 12529)))))
(.leaf 2 (0, 0) (6, 40362))
(.leaf 2 (0, 0) (6, 24738))
(.node 12
(.node 65
(.leaf 0 (1, 0) (6, 9553))
c35
(.leaf 1 (1, 0) (12, 488872046))
(.leaf 1 (1, 0) (12, 586011920)))
(.leaf 0 (1, 0) (6, 14977))
(.leaf 0 (1, 0) (6, 10567))
c27))
(.node 68
(.node 12
(.node 65
(.leaf 0 (1, 0) (3, 49))
c29
(.leaf 0 (1, 0) (12, 560190973))
(.leaf 0 (1, 0) (12, 524231365)))
(.node 65
(.leaf 0 (1, 0) (6, 10513))
c30
(.leaf 2 (1, 0) (6, 43183))
(.leaf 2 (1, 0) (6, 35371)))
(.node 65
(.leaf 0 (1, 0) (6, 11035))
c31
(.leaf 2 (1, 0) (6, 45787))
(.leaf 2 (1, 0) (6, 37975)))
(.node 64
(.leaf 0 (2, 6) (3, 0))
(.node 65
c2
c32
(.leaf 0 (1, 0) (6, 11773))
(.leaf 0 (1, 0) (6, 11989)))
(.node 65
c3
c33
(.leaf 0 (1, 0) (6, 11455))
(.leaf 0 (1, 0) (6, 11239)))
(.node 65
c4
c34
(.leaf 0 (1, 0) (6, 11449))
(.leaf 0 (1, 0) (6, 11233)))))
(.leaf 2 (0, 0) (6, 39060))
(.leaf 2 (0, 0) (6, 23436))
(.node 12
(.node 65
(.leaf 0 (1, 0) (6, 9553))
c35
(.leaf 1 (1, 0) (12, 549619460))
(.leaf 1 (1, 0) (12, 525264506)))
(.leaf 0 (1, 0) (6, 14977))
(.leaf 0 (1, 0) (6, 10567))
c27)))))

/-- **The certificate is accepted.** -/
theorem cert_ok : ok cert [] = true := by decide +kernel

/-! ## 8. The theorem for the 3-node path -/

/-- **No rule gathers `wP3`**: whatever the rule, some round-robin order and some frames give a
run that is never gathered. -/
theorem path3_not_solved (u : HRule) : ¬ hSolves Models.axes_hypercube_rr u wP3 := by
  rintro ⟨-, hall⟩
  obtain ⟨P, o, pre, cyc, hc, hleaf⟩ := ok_sound (ruleOn u) cert [] cert_ok (Consistent.nil _)
  refine not_gathers_of_forall (fun t hg => ?_) (hall (execLeaf u o pre cyc))
  have hlt : ∀ r, run0 (ruleOn u) o (ori pre cyc) t r < 8 := by
    rw [run0_eq]; exact runFrom_lt s0_lt t
  have h1 := gB_of (c := run0 (ruleOn u) o (ori pre cyc) t) hlt hg
  rw [run0_eq, leaf_never hc hleaf t] at h1
  exact Bool.false_ne_true h1

/-- **[Cicerone2025Gathering] Corollary 1, the 3-node path, on `Q₃`, over the generated
model**: the start `wP3` is admitted, its occupied nodes are a 3-node path, and no rule meets the
goal on it. -/
theorem path3_unsolvable :
    (∀ u, Models.model_hypercube_rr.admits u wP3) ∧ Models.cubeOnPath3 wP3.start ∧
      ∀ u : Models.model_hypercube_rr.Algo, ¬ Models.model_hypercube_rr.Solves u wP3 :=
  ⟨fun _ => trivial, path3_start, path3_not_solved⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUnsolvable

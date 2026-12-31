module

public import MobilityMatters.Survey.PatternSequences.Lights.Turns
public import MobilityMatters.Survey.PatternSequences.Goal
public import MobilityMatters.Survey.PatternSequences.Das2015.LeaderClass

@[expose] public section

/-!
# `pattern-sequences/lights-async`, step S3: asymmetric starts ([Das2020Luminous] Lemma 16)

Hub task #6866 (plan G of #6844).  For a start of symmetricity `q(Γ) = 1` the robots form every
feasible sequence, in every fair run of the ASYNC, non-rigid model with stale *Looks*.  The result
is stated over the rules and abstract runs of `EventSteps.lean`, and once in the event engine.
**No survey row is proved here.**

**The rule is not the printed one.**  [Das2020Luminous] §IV-J (Algorithms 11-13, p. 90594-90595)
gives no proof ("follows the same lines of previous Lemmas 3-15"), and the printed rule has gaps
(see below).  Lemma 16 is therefore proved as what it says about the robots, for the rule `Act`.

## The rule `Act`

The colours give roles `0, …, M - 1` to `M` robots, `M` the largest size of a pattern.
1. **Leader.**  All robots OFF: the unique robot of the leader class (`LeaderClass.lean`) takes the
   colour `lead`.  If it stands on the centroid of the others it leaves that point, in any
   direction.  Then it takes role `0` and never moves again.
2. **Roles.**  The first OFF robot that is not at the point of robot `0` takes role `1`, in an order
   read from robot `0` and the centroid of the OFF robots.  Then the first OFF robot takes the next
   role, one at a time, in an order read from the robots `0` and `1`.
3. **Additional robots.**  When all roles are taken, the other OFF robots go to robot `0`, one at a
   time, and become BLACK for ever.
4. **Rounds.**  For pattern `i` the roles act in the order `0, 1, …`: role `j` shows (`j`, `i`, on
   the way), goes to its place, and shows (`j`, `i`, done).  The place is the image of the `j`-th
   point of `S_i` under the direct similarity that puts the points `0` and `1` of `S_i` on the
   robots `0` and `1`.  Robot `1` only has to be at another point than robot `0`, or, for a one-point
   pattern, at the same point.

At each time at most one robot has something to do, so a stale *Look* of another robot changes
nothing (`Turns.turn`).  A robot that has left keeps a colour that makes all others wait, and its place
does not depend on where it is stopped (`evt_walk`).

## Table: source → Lean name → status

| source | Lean name | status |
|---|---|---|
| Lemma 16, p. 90595: from every start with `q(Γ) = 1` the robots perform every feasible sequence | `lemma16`, `lemma16_engine` | PROVED for the rule `Act`, over `Feasible` |
| the same without `α(Γ) = α(S)` (p. 90582): additional robots, occupied centre, one-point patterns | `asym_solves` (only `size(S_i) ≤ n` is used) | PROVED |
| Algorithms 11-13, p. 90594-90595, as printed | — | NOT FORMALISED; `Act` takes their place |
| robots see colours but not their number, p. 90580, footnote 1 | `asym_readsPairs` | PROVED |
| common chirality, p. 90579 | `Act.map` | PROVED |
| palette read from the sequence, p. 90578 | `asym`, `asym_c` (`4 + 2 M m` colours) | PROVED |
| `c(Γ) ≤ α(S) + μ(S) + O(1)`, eq. (1), p. 90595 | — | NOT PROVED, and not met by this rule (step S7) |
| SETUP, p. 90594: a leader "whose removal does not destroy the SEC" exists | `no_leader_two`, `no_leader_three`, `symQ_acute` | REFUTED for `n = 2`, and for `n = 3` with `q = 1` |
| §IV-J, p. 90594: for `q(Γ) = 1` "there is a total order of the classes" | `centre_no_order` | REFUTED for the robots when the centre is occupied: no total order of the robots that similarities keep. An order of the classes is not refuted |

## The gaps of the printed rule

* **`n = 3`.**  In a triangle with acute angles the removal of any robot makes the smallest
  enclosing circle smaller, so no robot may become RAINBOW, and SETUP never ends
  (`no_leader_three`; the triangle has `q = 1`, `symQ_acute`).  For `n = 2` it is the same, but
  there `q = 2`.  This is gap G1 of #6847; for `n ≥ 4` `exists_spare` (`Das2015/BiCircular.lean`) applies.
* **Occupied centre.**  Then `q(Γ) = 1` by definition (p. 90580), and the other robots can be
  symmetric (`centre_no_order`): there is a leader, but no total order of the
  robots.  Here the leader leaves the centre first.
* **One-point patterns** (argument, not proved in Lean).  When all robots are at one point, the
  radius in Algorithm 13 is `0`, so the leader's signal is `0` for every next pattern.
* **The schedule that "trivially exists"** (p. 90595; argument, not proved in Lean).  Let `n = 4`,
  the three robots without the leader at the corners of an acute triangle, and two of them not at a
  destination.  The first one that moves enters the circle, and unless the other two are opposite
  to each other the circle of the three gets smaller, so the scale of the pattern is lost.

`Feasible` has the printed conditions and those of the ruling on #6844; for `q(Γ) = 1` only
`size(S_i) ≤ n` matters.  Import closure: 60 of 60.  Axioms:
`propext`, `Classical.choice`, `Quot.sound`.

The lemmas on turns and walks for any rule are in `Turns.lean` (moved there by hub task #6881:
`Null`, `Harmless`, `Quiet`, `nonRigid_self`, `harmless_step`, `turn`); `later_turn` and `evt_walk`
follow from the general ones there.
-/

namespace MobilityMatters.Survey.PatternSequences.Lights.Asymmetric

open MobilityMatters.Common MobilityMatters.Formalization MobilityMatters.Plane
open MobilityMatters.Assemble.Plane.Sequence
open MobilityMatters.Formalization.Symmetricity
open MobilityMatters.Survey.PatternSequences.LightsAsyncModel
open MobilityMatters.Survey.PatternSequences.Lights.EventSteps
open MobilityMatters.Survey.PatternSequences.Lights.Turns (Null Harmless Quiet nonRigid_self
  harmless_step turn)
open MobilityMatters.Survey.PatternSequences.Das2015 (toC toC_inj toC_self toC_ne_zero rotU
  rotU_val centroid_dirSim leaderClass leaderClass_subset leaderClass_dirSim
  exists_leader_of_symQ_one)

noncomputable section

/-! ## Direct similarities -/

/-- `g` is a direct similarity `x ↦ b + r R_θ x`, `r > 0`. -/
def Dir (g : P → P) : Prop := ∃ r > 0, ∃ (θ : ℝ) (b : P), g = dirSim r θ b

/-- A direct similarity multiplies the offsets by one complex number. -/
theorem Dir.factor {g : P → P} (h : Dir g) :
    ∃ k : ℂ, k ≠ 0 ∧ ∀ c x, toC (g c) (g x) = k * toC c x := by
  obtain ⟨r, hr, θ, b, rfl⟩ := h
  exact ⟨_, Das2015.simFactor_ne_zero hr θ, fun c x => Das2015.toC_dirSim r θ b c x⟩

theorem Dir.inj {g : P → P} (h : Dir g) : Function.Injective g := by
  obtain ⟨r, hr, θ, b, rfl⟩ := h
  exact Das2015.dirSim_inj hr θ b

theorem Dir.comp {g h : P → P} (hg : Dir g) (hh : Dir h) : Dir fun x => g (h x) := by
  obtain ⟨r, hr, θ, a, rfl⟩ := hg
  obtain ⟨r', hr', θ', a', rfl⟩ := hh
  refine ⟨r * r', mul_pos hr hr', θ + θ', dirSim r θ a a', funext fun x => ?_⟩
  apply P_ext <;>
    simp only [dirSim, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_add,
      Real.sin_add] <;> ring

theorem dir_id : Dir fun x => x := ⟨1, one_pos, 0, 0, dirSim_one_zero_zero.symm⟩

/-- Some direct similarity takes one given point to another. -/
theorem exists_dir_one (u a : P) : ∃ g, Dir g ∧ g u = a := by
  refine ⟨_, ⟨1, one_pos, 0, a - u, rfl⟩, ?_⟩
  apply P_ext <;> simp [dirSim]

/-- Some direct similarity takes two different points to two given different points. -/
theorem exists_dir {u v a b : P} (huv : u ≠ v) (hab : a ≠ b) :
    ∃ g, Dir g ∧ g u = a ∧ g v = b := by
  have h1 : toC u v ≠ 0 := toC_ne_zero huv.symm
  have h2 : toC a b ≠ 0 := toC_ne_zero hab.symm
  set k : ℂ := toC a b / toC u v with hk
  have hk0 : k ≠ 0 := div_ne_zero h2 h1
  have hu : dirSim ‖k‖ k.arg (a - dirSim ‖k‖ k.arg 0 u) u = a := by
    apply P_ext <;> simp [dirSim]
  refine ⟨_, ⟨‖k‖, norm_pos_iff.2 hk0, k.arg, a - dirSim ‖k‖ k.arg 0 u, rfl⟩, hu, ?_⟩
  have h3 := Das2015.toC_dirSim ‖k‖ k.arg (a - dirSim ‖k‖ k.arg 0 u) u v
  rw [hu, rotU_val, Complex.norm_mul_exp_arg_mul_I, hk, div_mul_cancel₀ _ h1] at h3
  exact toC_inj.1 h3

/-- Two direct similarities that agree at two points are equal. -/
theorem Dir.ext2 {g h : P → P} (hg : Dir g) (hh : Dir h) {u v : P} (huv : u ≠ v)
    (h1 : g u = h u) (h2 : g v = h v) (x : P) : g x = h x := by
  obtain ⟨k, -, hk⟩ := hg.factor
  obtain ⟨k', -, hk'⟩ := hh.factor
  have e : k = k' := by
    have h3 := hk u v
    rw [h1, h2, hk'] at h3
    exact (mul_right_cancel₀ (toC_ne_zero huv.symm) h3).symm
  have h4 := hk u x
  rw [h1, e, ← hk'] at h4
  exact toC_inj.1 h4

/-- The first unit vector. -/
def e1 : P := !₂[1, 0]

theorem e1_ne : (0 : P) ≠ e1 := fun h => by
  have := congrArg (fun p : P => p 0) h
  simp [e1] at this

/-- The inverse of a direct similarity. -/
theorem Dir.inv {g : P → P} (hg : Dir g) :
    ∃ h, Dir h ∧ (∀ x, h (g x) = x) ∧ ∀ x, g (h x) = x := by
  obtain ⟨h, hh, h1, h2⟩ := exists_dir (hg.inj.ne e1_ne) e1_ne
  have h3 : ∀ x, h (g x) = x := (hh.comp hg).ext2 dir_id e1_ne h1 h2
  exact ⟨h, hh, h3, fun x => hh.inj (h3 (h x))⟩

theorem Dir.centroid {g : P → P} (hg : Dir g) {V : Finset P} (hV : V.Nonempty) :
    centroid (V.image g) = g (centroid V) := by
  obtain ⟨r, hr, θ, b, rfl⟩ := hg
  exact centroid_dirSim hV hr θ b

/-! ## An agreed order of the points, from two reference points -/

/-- The coordinates of a point in the lexicographic order. -/
def lx (u : P) : ℝ ×ₗ ℝ := toLex (u 0, u 1)

theorem lx_inj {u v : P} (h : lx u = lx v) : u = v := by
  have h' := toLex.injective h
  exact P_ext (congrArg Prod.fst h') (congrArg Prod.snd h')

/-- `x` is the **first point** of `O` in the coordinates with origin `a` and unit point `b`. -/
def First (a b : P) (O : Finset P) (x : P) : Prop :=
  x ∈ O ∧ ∃ g, Dir g ∧ g 0 = a ∧ g e1 = b ∧ ∃ u, g u = x ∧ ∀ v, g v ∈ O → lx u ≤ lx v

theorem exists_first {a b : P} (hab : a ≠ b) {O : Finset P} (hO : O.Nonempty) :
    ∃ x, First a b O x := by
  obtain ⟨g, hg, h0, h1⟩ := exists_dir e1_ne hab
  obtain ⟨h, -, hgh, hhg⟩ := hg.inv
  obtain ⟨x, hx, hmin⟩ := O.exists_min_image (fun y => lx (h y)) hO
  exact ⟨x, hx, g, hg, h0, h1, h x, hhg x, fun v hv => by simpa [hgh] using hmin _ hv⟩

theorem First.unique {a b : P} {O : Finset P} {x y : P} (hx : First a b O x)
    (hy : First a b O y) : x = y := by
  obtain ⟨hx, g, hg, h0, h1, u, rfl, hu⟩ := hx
  obtain ⟨hy, g', hg', h0', h1', u', rfl, hu'⟩ := hy
  have e := hg.ext2 hg' e1_ne (h0.trans h0'.symm) (h1.trans h1'.symm)
  rw [← e] at hy ⊢
  rw [e] at hx
  rw [lx_inj (le_antisymm (hu _ hy) (hu' _ hx))]

theorem First.map {h : P → P} (hh : Dir h) {a b : P} {O : Finset P} {x : P}
    (H : First a b O x) : First (h a) (h b) (O.image h) (h x) := by
  obtain ⟨hx, g, hg, h0, h1, u, hu, hm⟩ := H
  refine ⟨Finset.mem_image_of_mem _ hx, _, hh.comp hg, by rw [h0], by rw [h1], u, by rw [hu],
    fun v hv => hm v ?_⟩
  obtain ⟨y, hy, e⟩ := Finset.mem_image.1 hv
  exact hh.inj e ▸ hy

/-! ## One turn: only one robot has something to do -/


/-! ## The rule -/

/-- The colours, for `M` roles and `m` patterns. -/
inductive Col (M m : ℕ) where
  /-- the colour at the start -/
  | off
  /-- the leader, before it has a role -/
  | lead
  /-- an additional robot on its way to robot `0` -/
  | walker
  /-- an additional robot that has reached robot `0` -/
  | black
  /-- role `j`, in the round of pattern `i`; `b` says that the robot is still on its way -/
  | id (j : Fin M) (i : Fin m) (b : Bool)
  deriving DecidableEq

/-- The four service colours, and one colour for each role, pattern and flag. -/
def colEquiv (M m : ℕ) : Col M m ≃ Fin 4 ⊕ (Fin M × Fin m × Bool) where
  toFun
    | .off => .inl 0
    | .lead => .inl 1
    | .walker => .inl 2
    | .black => .inl 3
    | .id j i b => .inr (j, i, b)
  invFun
    | .inl 0 => .off
    | .inl 1 => .lead
    | .inl 2 => .walker
    | .inl 3 => .black
    | .inr (j, i, b) => .id j i b
  left_inv c := by cases c <;> rfl
  right_inv c := by
    rcases c with c | c
    · fin_cases c <;> rfl
    · rfl

instance (M m : ℕ) : Fintype (Col M m) := .ofEquiv _ (colEquiv M m).symm

theorem card_col (M m : ℕ) : Fintype.card (Col M m) = 4 + M * (m * 2) := by
  rw [Fintype.card_congr (colEquiv M m)]
  simp

/-- The colours of a robot that may be on its way. -/
def Mover {M m : ℕ} (c : Col M m) : Prop :=
  c = .lead ∨ c = .walker ∨ ∃ j i, c = .id j i true

section Rule
variable {M m : ℕ} (T : Fin m → ℕ → P) (V : Finset (P × Col M m))

/-- No robot is on its way. -/
def Calm : Prop := ∀ a ∈ V, ¬ Mover a.2

/-- The points with an OFF robot. -/
def Offs : Finset P := open Classical in (V.filter fun a => a.2 = .off).image Prod.fst

/-- The robot with role `j` is at `p`. -/
def Pos (j : Fin M) (p : P) : Prop := ∃ i b, (p, Col.id j i b) ∈ V

/-- The places for role `j` in pattern `i`, enumerated by `T i`: the images of `T i j` under the
direct similarities that put `T i 0` on robot `0` and, for `j ≥ 2`, also `T i 1` on robot `1`. -/
def Place (i : Fin m) (j : Fin M) (D : P) : Prop :=
  ∃ z o : Fin M, z.val = 0 ∧ o.val = 1 ∧ ∃ g, Dir g ∧ Pos V z (g (T i 0)) ∧
    (2 ≤ j.val → Pos V o (g (T i 1))) ∧ D = g (T i j)

/-- **The rule.**  `Act T V x l l' D`: a robot at `x` with colour `l` that sees the pairs `V` may
take the colour `l'` and go to `D`.  A robot without such an answer keeps its colour and stays. -/
inductive Act (x : P) : Col M m → Col M m → P → Prop
  /-- all robots are OFF: the leader takes its colour -/
  | leader (h : ∀ a ∈ V, a.2 = .off) (hx : leaderClass (Offs V) = {x}) : Act x .off .lead x
  /-- the leader leaves the centroid of the other robots -/
  | leave (D : P) (hO : (Offs V).Nonempty) (h : x = centroid (Offs V)) (hD : D ≠ x) :
      Act x .lead .lead D
  /-- the leader takes role `0` -/
  | zero (z : Fin M) (i : Fin m) (hO : (Offs V).Nonempty) (hz : z.val = 0) (hi : i.val + 1 = m)
      (h : x ≠ centroid (Offs V)) : Act x .lead (.id z i false) x
  /-- the first OFF robot off the leader takes role `1` -/
  | one (z o : Fin M) (i : Fin m) (p : P) (hc : Calm V) (hz : z.val = 0) (ho : o.val = 1)
      (hi : i.val + 1 = m) (hp : Pos V z p) (hn : ∀ q, ¬ Pos V o q)
      (h : First p (centroid (Offs V)) ((Offs V).erase p) x) : Act x .off (.id o i false) x
  /-- the first OFF robot takes the next role -/
  | role (z o k : Fin M) (i : Fin m) (p q : P) (hc : Calm V) (hz : z.val = 0) (ho : o.val = 1)
      (hi : i.val + 1 = m) (hp : Pos V z p) (hq : Pos V o q)
      (hk : ∀ j : Fin M, (∃ y, Pos V j y) ↔ j.val < k.val)
      (h : First p q (Offs V) x) : Act x .off (.id k i false) x
  /-- all roles are taken: the first OFF robot becomes a walker -/
  | extra (z o : Fin M) (p q : P) (hc : Calm V) (hz : z.val = 0) (ho : o.val = 1)
      (hp : Pos V z p) (hq : Pos V o q) (hk : ∀ j : Fin M, ∃ y, Pos V j y)
      (h : First p q (Offs V) x) : Act x .off .walker x
  /-- a walker goes to robot `0` -/
  | walk (z : Fin M) (p : P) (hz : z.val = 0) (hp : Pos V z p) (h : x ≠ p) :
      Act x .walker .walker p
  /-- a walker that has reached robot `0` becomes BLACK, for ever -/
  | stay (z : Fin M) (hz : z.val = 0) (hp : Pos V z x) : Act x .walker .black x
  /-- the roles below `j` are done with pattern `i'`, the others with the pattern `i` before it:
  role `j` starts -/
  | start (j : Fin M) (i i' : Fin m) (hc : Calm V) (hoff : ∀ p, (p, Col.off) ∉ V)
      (hi : i'.val = (i.val + 1) % m) (h1 : ∀ k < j, ∃ p, (p, Col.id k i' false) ∈ V)
      (h2 : ∀ k ≥ j, ∃ p, (p, Col.id k i false) ∈ V) : Act x (.id j i false) (.id j i' true) x
  /-- role `j` goes to a place of pattern `i` -/
  | go (j : Fin M) (i : Fin m) (D : P) (h : ¬ Place T V i j x) (hD : Place T V i j D) :
      Act x (.id j i true) (.id j i true) D
  /-- role `j` has reached its place -/
  | done (j : Fin M) (i : Fin m) (h : Place T V i j x) : Act x (.id j i true) (.id j i false) x

variable {T V}

/-- While a robot may be on its way, only such robots have something to do. -/
theorem Act.mover {x D : P} {l l' : Col M m} (h : Act T V x l l' D) (hV : ∃ a ∈ V, Mover a.2) :
    Mover l := by
  obtain ⟨a, ha, hm⟩ := hV
  cases h with
  | leader h => rw [h a ha] at hm; exact hm
  | leave => exact .inl rfl
  | zero => exact .inl rfl
  | one z o i p hc => exact absurd hm (hc a ha)
  | role z o k i p q hc => exact absurd hm (hc a ha)
  | extra z o p q hc => exact absurd hm (hc a ha)
  | walk => exact .inr (.inl rfl)
  | stay => exact .inr (.inl rfl)
  | start j i i' hc => exact absurd hm (hc a ha)
  | go j i => exact .inr (.inr ⟨j, i, rfl⟩)
  | done j i => exact .inr (.inr ⟨j, i, rfl⟩)

theorem mem_offs {p : P} : p ∈ Offs V ↔ (p, Col.off) ∈ V := by
  simp [Offs]

/-! ### The rule commutes with direct similarities -/

section Map
variable {h : P → P} (hh : Dir h)
include hh

/-- The pairs seen after the direct similarity `h`. -/
abbrev mapV (h : P → P) (V : Finset (P × Col M m)) : Finset (P × Col M m) :=
  open Classical in V.image fun a => (h a.1, a.2)

theorem mem_mapV {p : P} {c : Col M m} : (h p, c) ∈ mapV h V ↔ (p, c) ∈ V := by
  simp only [Finset.mem_image, Prod.mk.injEq, Prod.exists]
  exact ⟨fun ⟨a, b, h1, h2, h3⟩ => hh.inj h2 ▸ h3 ▸ h1, fun h => ⟨p, c, h, rfl, rfl⟩⟩

omit hh in
theorem snd_mapV {q : P} {c : Col M m} (H : (q, c) ∈ mapV h V) : ∃ p, q = h p ∧ (p, c) ∈ V := by
  simp only [Finset.mem_image, Prod.mk.injEq, Prod.exists] at H
  obtain ⟨a, b, h1, rfl, rfl⟩ := H
  exact ⟨a, rfl, h1⟩

omit hh in
theorem calm_map (H : Calm V) : Calm (mapV h V) := fun a ha => by
  obtain ⟨p, -, hp⟩ := snd_mapV (q := a.1) (c := a.2) ha
  exact H (p, a.2) hp

theorem offs_map : Offs (mapV h V) = (Offs V).image h := by
  ext q
  rw [mem_offs]
  constructor
  · intro H
    obtain ⟨p, rfl, hp⟩ := snd_mapV H
    exact Finset.mem_image_of_mem h (mem_offs.2 hp)
  · intro H
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 H
    exact (mem_mapV hh).2 (mem_offs.1 hp)

theorem pos_map {j : Fin M} {p : P} : Pos (mapV h V) j (h p) ↔ Pos V j p := by
  simp only [Pos, mem_mapV hh]

theorem pos_map_ex {j : Fin M} : (∃ q, Pos (mapV h V) j q) ↔ ∃ p, Pos V j p := by
  constructor
  · rintro ⟨q, i, b, H⟩
    obtain ⟨p, -, hp⟩ := snd_mapV H
    exact ⟨p, i, b, hp⟩
  · rintro ⟨p, H⟩
    exact ⟨h p, (pos_map hh).2 H⟩

theorem place_map {i : Fin m} {j : Fin M} {D : P} (H : Place T V i j D) :
    Place T (mapV h V) i j (h D) := by
  obtain ⟨z, o, hz, ho, g, hg, h1, h2, rfl⟩ := H
  exact ⟨z, o, hz, ho, _, hh.comp hg, (pos_map hh).2 h1, fun hj => (pos_map hh).2 (h2 hj), rfl⟩

theorem place_map_iff {i : Fin m} {j : Fin M} {D : P} :
    Place T (mapV h V) i j (h D) ↔ Place T V i j D := by
  refine ⟨fun H => ?_, place_map hh⟩
  obtain ⟨k, hk, hkh, -⟩ := hh.inv
  have h1 := place_map hk H
  have h2 : mapV k (mapV h V) = V := by
    classical
    simp only [mapV, Finset.image_image, Function.comp_def, hkh, Prod.mk.eta, Finset.image_id']
  rwa [h2, hkh] at h1

/-- **The rule commutes with direct similarities**: robots with a common chirality can follow it. -/
theorem Act.map {x D : P} {l l' : Col M m} (H : Act T V x l l' D) :
    Act T (mapV h V) (h x) l l' (h D) := by
  cases H with
  | leader h1 h2 =>
    refine .leader (fun a ha => ?_) ?_
    · obtain ⟨p, -, hp⟩ := snd_mapV (q := a.1) (c := a.2) ha
      exact h1 (p, a.2) hp
    · have hne : (Offs V).Nonempty := ⟨x, leaderClass_subset _ (h2 ▸ Finset.mem_singleton_self x)⟩
      obtain ⟨r, hr, θ, b, rfl⟩ := hh
      rw [offs_map ⟨r, hr, θ, b, rfl⟩, leaderClass_dirSim hne hr, h2, Finset.image_singleton]
  | leave _ hO h1 h2 =>
    exact .leave _ (by rw [offs_map hh]; exact hO.image h)
      (by rw [offs_map hh, hh.centroid hO, ← h1]) (hh.inj.ne h2)
  | zero z i hO hz hi h1 =>
    exact .zero z i (by rw [offs_map hh]; exact hO.image h) hz hi
      (by rw [offs_map hh, hh.centroid hO]; exact hh.inj.ne h1)
  | one z o i p hc hz ho hi hp hn h1 =>
    have hne : (Offs V).Nonempty := ⟨x, Finset.mem_of_mem_erase h1.1⟩
    refine .one z o i (h p) (calm_map hc) hz ho hi ((pos_map hh).2 hp) (fun q hq => ?_) ?_
    · obtain ⟨p', h'⟩ := (pos_map_ex hh).1 ⟨q, hq⟩
      exact hn _ h'
    · rw [offs_map hh, hh.centroid hne, ← Finset.image_erase hh.inj]
      exact h1.map hh
  | role z o k i p q hc hz ho hi hp hq hk h1 =>
    refine .role z o k i (h p) (h q) (calm_map hc) hz ho hi ((pos_map hh).2 hp)
      ((pos_map hh).2 hq) (fun j => (pos_map_ex hh).trans (hk j)) ?_
    rw [offs_map hh]
    exact h1.map hh
  | extra z o p q hc hz ho hp hq hk h1 =>
    refine .extra z o (h p) (h q) (calm_map hc) hz ho ((pos_map hh).2 hp)
      ((pos_map hh).2 hq) (fun j => (pos_map_ex hh).2 (hk j)) ?_
    rw [offs_map hh]
    exact h1.map hh
  | walk z p hz hp h1 => exact .walk z _ hz ((pos_map hh).2 hp) (hh.inj.ne h1)
  | stay z hz hp => exact .stay z hz ((pos_map hh).2 hp)
  | start j i i' hc hoff hi h1 h2 =>
    refine .start j i i' (calm_map hc) (fun p hp => ?_) hi (fun k hk => ?_) fun k hk => ?_
    · obtain ⟨q, -, hq⟩ := snd_mapV hp
      exact hoff _ hq
    · obtain ⟨p, hp⟩ := h1 k hk
      exact ⟨h p, (mem_mapV hh).2 hp⟩
    · obtain ⟨p, hp⟩ := h2 k hk
      exact ⟨h p, (mem_mapV hh).2 hp⟩
  | go j i _ h1 h2 => exact .go j i _ (fun h' => h1 ((place_map_iff hh).1 h')) (place_map hh h2)
  | done j i h1 => exact .done j i (place_map hh h1)

end Map
end Rule

/-! ## The rule as a rule program -/

section Prog
variable {M m : ℕ} (T : Fin m → ℕ → P)

/-- The numbering of the colours. -/
def num (M m : ℕ) : Col M m ≃ Fin (Fintype.card (Col M m)) := Fintype.equivFin _

/-- The pairs with named colours. -/
def named (V : Finset (P × Fin (Fintype.card (Col M m)))) : Finset (P × Col M m) :=
  open Classical in V.image fun a => (a.1, (num M m).symm a.2)

/-- The rule on numbered colours. -/
def asymQ (M : ℕ) (V : Finset (P × Fin (Fintype.card (Col M m)))) (x : P)
    (l : Fin (Fintype.card (Col M m))) : Set (Fin (Fintype.card (Col M m)) × P) :=
  {o | Act T (named V) x ((num M m).symm l) ((num M m).symm o.1) o.2}

/-- **The rule program for `M` roles and the places `T`.**  It reads only the set of the occupied
pairs of a point and a colour. -/
def asymProg (M : ℕ) : RuleProg :=
  RuleProg.ofPairs (num M m .off) (asymQ T M) fun r hr θ b V x l l' D hD => by
    have h := Act.map ⟨r, hr, θ, b, rfl⟩ (show Act T (named V) x _ _ _ from hD)
    have e : mapV (dirSim r θ b) (named V) =
        named (V.image fun a => (dirSim r θ b a.1, a.2)) := by
      classical
      simp only [mapV, named, Finset.image_image, Function.comp_def]
    rwa [e] at h

theorem asymProg_readsPairs (M : ℕ) : (asymProg T M).ReadsPairs :=
  RuleProg.ofPairs_readsPairs _ _ _

theorem asymProg_c (M : ℕ) : (asymProg T M).c = 4 + M * (m * 2) := card_col M m

variable {T} {n : ℕ}

/-- A configuration with named colours. -/
abbrev Cfg (n M m : ℕ) := Fin n → P × Col M m

/-- The pairs of a configuration. -/
def seen (D : Cfg n M m) : Finset (P × Col M m) := open Classical in Finset.univ.image D

theorem mem_seen {D : Cfg n M m} {a : P × Col M m} : a ∈ seen D ↔ ∃ j, D j = a := by
  simp [seen]

/-- The same configuration with numbered colours. -/
def enc (D : Cfg n M m) : Snap n (Fintype.card (Col M m)) := fun j => ((D j).1, num M m (D j).2)

theorem named_enc (D : Cfg n M m) : named (Finset.univ.image (enc D)) = seen D := by
  classical
  simp only [named, enc, seen, Finset.image_image, Function.comp_def, Equiv.symm_apply_apply]

theorem enc_update (D : Cfg n M m) (i : Fin n) (y : P) (l : Col M m) :
    enc (Function.update D i (y, l)) = Function.update (enc D) i (y, num M m l) := by
  funext j
  by_cases h : j = i
  · subst h; simp [enc]
  · simp [enc, h]

/-- A robot without an action has nothing to do. -/
theorem null_of_noAct {D : Cfg n M m} {j : Fin n}
    (h : ∀ l y, ¬ Act T (seen D) (D j).1 (D j).2 l y) : Null (asymProg T M).R (enc D) j := by
  intro o ho
  have he : ¬ (asymQ T M (pairs (obs (enc D))) (enc D j).1 (enc D j).2).Nonempty := by
    rintro ⟨o', ho'⟩
    have ho' : Act T (named (pairs (obs (enc D)))) (D j).1 ((num M m).symm (num M m (D j).2))
      _ _ := ho'
    rw [pairs_obs, named_enc, Equiv.symm_apply_apply] at ho'
    exact h _ _ ho'
  have ho : o ∈ orStay (fun C => asymQ T M (pairs C)) (obs (enc D)) (enc D j).1 (enc D j).2 := ho
  rw [orStay_of_empty he] at ho
  exact ho

/-- The answers of a robot that has an action are its actions. -/
theorem mem_asymProg {D : Cfg n M m} {j : Fin n}
    (h : ∃ l y, Act T (seen D) (D j).1 (D j).2 l y) (l : Col M m) (y : P) :
    (num M m l, y) ∈ (asymProg T M).R (obs (enc D)) (enc D j).1 (enc D j).2 ↔
      Act T (seen D) (D j).1 (D j).2 l y := by
  have key : ∀ l y, (num M m l, y) ∈ asymQ T M (pairs (obs (enc D))) (enc D j).1 (enc D j).2 ↔
      Act T (seen D) (D j).1 (D j).2 l y := fun l y => by
    show Act T (named (pairs (obs (enc D)))) (D j).1 ((num M m).symm (num M m (D j).2))
      ((num M m).symm (num M m l)) y ↔ _
    rw [pairs_obs, named_enc, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  obtain ⟨l0, y0, h0⟩ := h
  show _ ∈ orStay (fun C => asymQ T M (pairs C)) (obs (enc D)) (enc D j).1 (enc D j).2 ↔ _
  rw [orStay_of_nonempty ⟨_, (key l0 y0).2 h0⟩]
  exact key l y

end Prog

/-! ## The run as a sequence of single actions -/

section Seq
variable {M m n : ℕ} {T : Fin m → ℕ → P} (g : ℕ → GS n (Fintype.card (Col M m)))

/-- At time `t` the configuration is `D` and no old decision is pending. -/
def At (t : ℕ) (D : Cfg n M m) : Prop := Quiet (g t) ∧ cur (g t) = enc D

/-- From `D` the run comes, now or later, to a configuration with `X`. -/
def Evt (D : Cfg n M m) (X : Cfg n M m → Prop) : Prop :=
  ∀ t, At g t D → ∃ t' ≥ t, ∃ D', At g t' D' ∧ X D'

/-- From `D` the run comes, strictly later, to a configuration with `X`. -/
def Later (D : Cfg n M m) (X : Cfg n M m → Prop) : Prop :=
  ∀ t, At g t D → ∃ t' > t, ∃ D', At g t' D' ∧ X D'

variable {g} {D : Cfg n M m} {X Y : Cfg n M m → Prop}

theorem Evt.refl (h : X D) : Evt g D X := fun t ht => ⟨t, le_rfl, D, ht, h⟩

theorem Later.evt (h : Later g D X) : Evt g D X := fun t ht => by
  obtain ⟨t', h1, h2⟩ := h t ht
  exact ⟨t', h1.le, h2⟩

theorem Evt.trans (h : Evt g D X) (h' : ∀ D', X D' → Evt g D' Y) : Evt g D Y := fun t ht => by
  obtain ⟨t', h1, D', h2, h3⟩ := h t ht
  obtain ⟨t'', h4, h5⟩ := h' D' h3 t' h2
  exact ⟨t'', h1.trans h4, h5⟩

theorem Later.trans (h : Later g D X) (h' : ∀ D', X D' → Evt g D' Y) : Later g D Y :=
  fun t ht => by
    obtain ⟨t', h1, D', h2, h3⟩ := h t ht
    obtain ⟨t'', h4, h5⟩ := h' D' h3 t' h2
    exact ⟨t'', lt_of_lt_of_le h1 h4, h5⟩

/-- The configurations with named colours are the numbered ones. -/
theorem evt_iff : Evt g D X ↔ Turns.Evt g (enc D) fun C => ∃ D', C = enc D' ∧ X D' := by
  constructor <;> intro h t ht
  · obtain ⟨t', h1, D', h2, h3⟩ := h t ht
    exact ⟨t', h1, _, h2, D', rfl, h3⟩
  · obtain ⟨t', h1, _, h2, D', rfl, h3⟩ := h t ht
    exact ⟨t', h1, D', h2, h3⟩

theorem later_iff : Later g D X ↔ Turns.Later g (enc D) fun C => ∃ D', C = enc D' ∧ X D' := by
  constructor <;> intro h t ht
  · obtain ⟨t', h1, D', h2, h3⟩ := h t ht
    exact ⟨t', h1, _, h2, D', rfl, h3⟩
  · obtain ⟨t', h1, _, h2, D', rfl, h3⟩ := h t ht
    exact ⟨t', h1, D', h2, h3⟩

variable (hg : Run (asymProg T M).R g) (hf : Fair g)
include hg hf

theorem later_turn (i : Fin n) (hex : ∃ l y, Act T (seen D) (D i).1 (D i).2 l y)
    (ho : ∀ j ≠ i, ∀ l y, ¬ Act T (seen D) (D j).1 (D j).2 l y)
    (h2 : (∀ l y, Act T (seen D) (D i).1 (D i).2 l y → y = (D i).1) ∨
      ∀ l y, Act T (seen D) (D i).1 (D i).2 l y → ∀ q, ∀ j ≠ i, ∀ l' y',
        ¬ Act T (seen (Function.update D i (q, l))) (D j).1 (D j).2 l' y')
    (h : ∀ l D' y, Act T (seen D) (D i).1 (D i).2 l D' → NonRigidMove 1 (D i).1 D' y →
      Evt g (Function.update D i (y, l)) Y) : Later g D Y := by
  have hA' : ∀ l' y, (l', y) ∈ (asymProg T M).R (obs (enc D)) (enc D i).1 (enc D i).2 →
      ∃ l, num M m l = l' ∧ Act T (seen D) (D i).1 (D i).2 l y := fun l' y hl => by
    obtain ⟨l, rfl⟩ := (num M m).surjective l'
    exact ⟨l, rfl, (mem_asymProg hex l y).1 hl⟩
  refine later_iff.2 (Turns.later_turn hg hf i (fun j hj => null_of_noAct (ho j hj)) ?_ ?_)
  · rcases h2 with h2 | h2
    · refine .inl fun o hO => ?_
      obtain ⟨l, -, hl⟩ := hA' o.1 o.2 hO
      exact h2 l _ hl
    · refine .inr fun l' y q hO j hj => ?_
      obtain ⟨l, rfl, hl⟩ := hA' l' y hO
      have k : Null (asymProg T M).R (enc (Function.update D i (q, l))) j := by
        refine null_of_noAct ?_
        rw [Function.update_of_ne hj]
        exact h2 l y hl q j hj
      exact (congrArg (fun C => Null (asymProg T M).R C j) (enc_update D i q l)).mp k
  · intro l' D' y hO hm
    obtain ⟨l, rfl, hl⟩ := hA' l' D' hO
    have k := evt_iff.1 (h l D' y hl hm)
    rwa [enc_update] at k

/-- Robot `i` has one action, a change of its colour, and the others have none. -/
theorem later_still (i : Fin n) (l0 : Col M m)
    (hex : Act T (seen D) (D i).1 (D i).2 l0 (D i).1)
    (hu : ∀ l y, Act T (seen D) (D i).1 (D i).2 l y → l = l0 ∧ y = (D i).1)
    (ho : ∀ j ≠ i, ∀ l y, ¬ Act T (seen D) (D j).1 (D j).2 l y)
    (h : Evt g (Function.update D i ((D i).1, l0)) Y) : Later g D Y := by
  refine later_turn hg hf i ⟨_, _, hex⟩ ho (.inl fun l y hl => (hu l y hl).2) ?_
  intro l D' y hl hm
  obtain ⟨rfl, rfl⟩ := hu l D' hl
  rwa [nonRigid_self hm]

omit hg hf in
/-- While robot `i` may be on its way and no other robot may be, the others have no action. -/
theorem others_wait {i : Fin n} {a : P × Col M m} (ha : Mover a.2)
    (hn : ∀ j ≠ i, ¬ Mover (D j).2) (j : Fin n) (hj : j ≠ i) (l : Col M m) (y : P) :
    ¬ Act T (seen (Function.update D i a)) (D j).1 (D j).2 l y := fun h =>
  hn j hj (h.mover ⟨a, mem_seen.2 ⟨i, Function.update_self ..⟩, ha⟩)

/-- **A walk ends.**  Robot `i` with the colour `c` of a robot on its way goes to a point of `A` as
long as it is not in `A`.  If `A` is one point, or if every departure leads into `A`, then it
reaches `A`, for all choices of the stops. -/
theorem evt_walk (i : Fin n) (c : Col M m) (hc : Mover c) (hn : ∀ j ≠ i, ¬ Mover (D j).2)
    (A : Set P) (hne : A.Nonempty)
    (hact : ∀ x ∉ A, ∀ l y, Act T (seen (Function.update D i (x, c))) x c l y ↔ l = c ∧ y ∈ A)
    (hA : A.Subsingleton ∨ ∀ x ∉ A, ∀ y ≠ x, y ∈ A) (x : P) :
    Evt g (Function.update D i (x, c)) fun D' => ∃ y ∈ A, D' = Function.update D i (y, c) := by
  have hn' : ∀ q, ∀ j ≠ i, Null (asymProg T M).R (Function.update (enc D) i (q, num M m c)) j :=
    fun q j hj => by
      have k : Null (asymProg T M).R (enc (Function.update D i (q, c))) j := by
        refine null_of_noAct ?_
        rw [Function.update_of_ne hj]
        exact others_wait hc hn j hj
      exact (congrArg (fun C => Null (asymProg T M).R C j) (enc_update D i q c)).mp k
  have hact' : ∀ x ∉ A, ∀ o ∈ (asymProg T M).R
      (obs (Function.update (enc D) i (x, num M m c))) x (num M m c), o.1 = num M m c ∧ o.2 ∈ A := by
    rintro x hx ⟨l', y⟩ ho
    obtain ⟨l, rfl⟩ := (num M m).surjective l'
    have k := mem_asymProg (T := T) (D := Function.update D i (x, c)) (j := i) (by
      obtain ⟨a, ha⟩ := hne
      rw [Function.update_self]
      exact ⟨c, a, (hact x hx c a).2 ⟨rfl, ha⟩⟩) l y
    rw [enc_update, Function.update_self, Function.update_self] at k
    obtain ⟨rfl, hy⟩ := (hact x hx l y).1 (k.1 ho)
    exact ⟨rfl, hy⟩
  have k := Turns.evt_walk hg hf i (num M m c) hn' A hne hact' hA x
  refine evt_iff.2 fun t ht => ?_
  obtain ⟨t', h1, C', h2, y, hy, rfl⟩ := k t ⟨ht.1, ht.2.trans (enc_update D i x c)⟩
  exact ⟨t', h1, _, h2, _, (enc_update D i y c).symm, y, hy, rfl⟩

end Seq

/-! ## One round: from a formed pattern to the next one -/

section Rounds
variable {M m n : ℕ} {T : Fin m → ℕ → P}

/-- All roles are given: `ρ j` is the robot with role `j`, and `f j` is its pattern and its flag.
The other robots are BLACK and stand with robot `0`. -/
structure Main (D : Cfg n M m) (ρ : Fin M → Fin n) (f : Fin M → Fin m × Bool) : Prop where
  role : ∀ j, (D (ρ j)).2 = .id j (f j).1 (f j).2
  rest : ∀ r, (∃ j, r = ρ j) ∨
    ((D r).2 = .black ∧ ∀ z : Fin M, z.val = 0 → (D r).1 = (D (ρ z)).1)

variable {D : Cfg n M m} {ρ : Fin M → Fin n} {f : Fin M → Fin m × Bool}

theorem Main.inj (h : Main D ρ f) {j k : Fin M} (e : ρ j = ρ k) : j = k := by
  have h1 := h.role j
  rw [e, h.role k] at h1
  cases h1
  rfl

theorem Main.mem (h : Main D ρ f) {p : P} {j : Fin M} {i : Fin m} {b : Bool} :
    (p, Col.id j i b) ∈ seen D ↔ p = (D (ρ j)).1 ∧ f j = (i, b) := by
  rw [mem_seen]
  constructor
  · rintro ⟨r, hr⟩
    rcases h.rest r with ⟨k, rfl⟩ | ⟨h1, -⟩
    · have h1 := h.role k
      rw [hr] at h1
      cases h1
      exact ⟨by rw [hr], rfl⟩
    · rw [hr] at h1
      cases h1
  · rintro ⟨rfl, h1⟩
    refine ⟨ρ j, Prod.ext rfl ?_⟩
    rw [h.role j, h1]

theorem Main.pos (h : Main D ρ f) {p : P} {j : Fin M} :
    Pos (seen D) j p ↔ p = (D (ρ j)).1 := by
  simp only [Pos, h.mem]
  exact ⟨fun ⟨_, _, h1, _⟩ => h1, fun h1 => ⟨_, _, h1, rfl⟩⟩

theorem Main.not_off (h : Main D ρ f) (r : Fin n) : (D r).2 ≠ .off := by
  rcases h.rest r with ⟨k, rfl⟩ | ⟨h1, -⟩
  · rw [h.role k]; simp
  · rw [h1]; simp

theorem Main.not_mover (h : Main D ρ f) {r : Fin n} (hr : ∀ j, r = ρ j → (f j).2 = false) :
    ¬ Mover (D r).2 := by
  rcases h.rest r with ⟨k, rfl⟩ | ⟨h1, -⟩
  · rw [h.role k, hr k rfl]; simp [Mover]
  · rw [h1]; simp [Mover]

theorem Main.update (h : Main D ρ f) (j : Fin M) (y : P) (i : Fin m) (b : Bool)
    (hy : j.val = 0 → y = (D (ρ j)).1) :
    Main (Function.update D (ρ j) (y, .id j i b)) ρ (Function.update f j (i, b)) := by
  constructor
  · intro k
    by_cases hk : k = j
    · subst hk; simp
    · rw [Function.update_of_ne fun e => hk (h.inj e), Function.update_of_ne hk]
      exact h.role k
  · intro r
    rcases h.rest r with h1 | ⟨h1, h2⟩
    · exact .inl h1
    by_cases hr : r = ρ j
    · exact .inl ⟨j, hr⟩
    refine .inr ?_
    rw [Function.update_of_ne hr]
    refine ⟨h1, fun z hz => ?_⟩
    by_cases hk : z = j
    · subst hk
      rw [Function.update_self, h2 z hz, hy hz]
    · rw [Function.update_of_ne fun e => hk (h.inj e)]
      exact h2 z hz

/-- The places of role `j`, from the points of the robots `0` and `1`. -/
theorem Main.place (h : Main D ρ f) {z o : Fin M} (hz : z.val = 0) (ho : o.val = 1) {i : Fin m}
    {j : Fin M} {y : P} : Place T (seen D) i j y ↔ ∃ g, Dir g ∧ g (T i 0) = (D (ρ z)).1 ∧
      (2 ≤ j.val → g (T i 1) = (D (ρ o)).1) ∧ y = g (T i j) := by
  constructor
  · rintro ⟨z', o', hz', ho', g, hg, h1, h2, h3⟩
    obtain rfl : z' = z := Fin.ext (hz'.trans hz.symm)
    obtain rfl : o' = o := Fin.ext (ho'.trans ho.symm)
    exact ⟨g, hg, h.pos.1 h1, fun hj => h.pos.1 (h2 hj), h3⟩
  · rintro ⟨g, hg, h1, h2, h3⟩
    exact ⟨z, o, hz, ho, g, hg, h.pos.2 h1, fun hj => h.pos.2 (h2 hj), h3⟩

/-- `T i 0, …, T i (M - 1)` enumerates the pattern `S i`, with two different first points when the
pattern has two points. -/
structure Good (T : Fin m → ℕ → P) (S : Fin m → Finset P) (M : ℕ) : Prop where
  two : 2 ≤ M
  len : 2 ≤ m
  img : ∀ i, ∀ y, y ∈ S i ↔ ∃ j < M, T i j = y
  one : ∀ i, T i 0 = T i 1 → ∀ j, T i j = T i 0

/-- The roles below `k` are done with pattern `i'` and stand on its places, for one direct
similarity; the other roles are still in the round of pattern `i`. -/
def Stage (T : Fin m → ℕ → P) (D : Cfg n M m) (i i' : Fin m) (k : ℕ) : Prop :=
  ∃ ρ, Main D ρ (fun j => (if j.val < k then i' else i, false)) ∧
    ∃ g, Dir g ∧ ∀ j : Fin M, j.val < k → (D (ρ j)).1 = g (T i' j)

theorem next_ne {i i' : Fin m} (hm : 2 ≤ m) (hi : i'.val = (i.val + 1) % m) : i ≠ i' := by
  rintro rfl
  have := i.isLt
  rcases Nat.lt_or_ge (i.val + 1) m with h | h
  · rw [Nat.mod_eq_of_lt h] at hi; omega
  · have : i.val + 1 = m := by omega
    rw [this, Nat.mod_self] at hi; omega

variable {S : Fin m → Finset P} {g : ℕ → GS n (Fintype.card (Col M m))}

/-- **One role**: when the roles below `k` are done, role `k` starts, walks to its place and is
done, whatever the other robots see and wherever the adversary stops it. -/
theorem stage_step (hT : Good T S M) (hg : Run (asymProg T M).R g) (hf : Fair g) {i i' : Fin m}
    (hi : i'.val = (i.val + 1) % m) {k : ℕ} (hk : k < M) (h : Stage T D i i' k) :
    Later g D fun D' => Stage T D' i i' (k + 1) := by
  obtain ⟨ρ, hD, g0, hg0, hp⟩ := h
  have hM := hT.two
  have hii := next_ne hT.len hi
  set K : Fin M := ⟨k, hk⟩ with hK
  set z : Fin M := ⟨0, by omega⟩ with hz
  set o : Fin M := ⟨1, by omega⟩ with ho
  have hcalm : Calm (seen D) := fun a ha => by
    obtain ⟨r, rfl⟩ := mem_seen.1 ha
    exact hD.not_mover fun _ _ => rfl
  have hoff : ∀ p, (p, Col.off) ∉ seen D := fun p hp => by
    obtain ⟨r, hr⟩ := mem_seen.1 hp
    exact hD.not_off r (by rw [hr])
  have hnm : ∀ r ≠ ρ K, ¬ Mover (D r).2 := fun r _ => hD.not_mover fun _ _ => rfl
  -- the only action
  have act : ∀ r l y, Act T (seen D) (D r).1 (D r).2 l y →
      r = ρ K ∧ l = .id K i' true ∧ y = (D r).1 := by
    intro r l y h
    rcases hD.rest r with ⟨j, rfl⟩ | ⟨h1, -⟩
    · have hr := hD.role j
      simp only at hr
      rw [hr] at h
      generalize hx : (D (ρ j)).1 = x at h
      generalize ha : (if j.val < k then i' else i) = a at h
      cases h with
      | start _ _ a' _ _ h1 h2 h3 =>
        rcases Nat.lt_trichotomy j.val k with hj | hj | hj
        · obtain ⟨p, hp⟩ := h3 K (Fin.le_def.2 hj.le)
          have := (hD.mem.1 hp).2
          simp only [hK, lt_irrefl, ite_false, Prod.mk.injEq, and_true] at this
          rw [ite_eq_left hj] at ha
          exact absurd (this.trans ha.symm) hii
        · obtain rfl : j = K := Fin.ext hj
          simp only [hK, lt_irrefl, ite_false] at ha
          subst ha
          obtain rfl : a' = i' := Fin.ext (h1.trans hi.symm)
          exact ⟨rfl, rfl, rfl⟩
        · obtain ⟨p, hp⟩ := h2 K (Fin.lt_def.2 hj)
          have := (hD.mem.1 hp).2
          simp only [hK, lt_irrefl, ite_false, Prod.mk.injEq, and_true] at this
          rw [ite_eq_right (by omega)] at ha
          subst ha
          exact absurd (this.trans (Fin.ext (h1.trans hi.symm))) hii
    · rw [h1] at h
      cases h
  have hrK : (D (ρ K)).2 = .id K i false := by
    have := hD.role K
    simpa [hK] using this
  refine later_still hg hf (ρ K) (.id K i' true) ?_ (fun l y h => (act _ _ _ h).2)
    (fun j hj l y h => hj (act _ _ _ h).1) ?_
  · rw [hrK]
    refine .start K i i' hcalm hoff hi (fun j hj => ⟨_, hD.mem.2 ⟨rfl, ?_⟩⟩)
      fun j hj => ⟨_, hD.mem.2 ⟨rfl, ?_⟩⟩
    · rw [ite_eq_left (Fin.lt_def.1 hj)]
    · rw [ite_eq_right (by have := Fin.le_def.1 hj; simp only [hK] at this; omega)]
  -- on the way
  set F : P → Cfg n M m := fun y => Function.update D (ρ K) (y, .id K i' true) with hF
  have hMF : ∀ y, (k = 0 → y = (D (ρ K)).1) → Main (F y) ρ
      (Function.update (fun j : Fin M => (if j.val < k then i' else i, false)) K (i', true)) :=
    fun y hy => hD.update K y i' true hy
  have hmov : Mover (Col.id K i' true) := .inr (.inr ⟨K, i', rfl⟩)
  have fin : ∀ y, (k = 0 → y = (D (ρ K)).1) → Place T (seen (F y)) i' K y →
      Evt g (F y) fun D' => Stage T D' i i' (k + 1) := by
    intro y hy hpl
    have hFs : F y (ρ K) = (y, .id K i' true) := Function.update_self ..
    refine (later_still hg hf (ρ K) (.id K i' false) ?_ ?_ ?_ (.refl ?_)).evt
    · rw [hFs]; exact .done K i' hpl
    · intro l y' h
      rw [hFs] at h ⊢
      cases h with
      | go _ _ _ h1 => exact absurd hpl h1
      | done => exact ⟨rfl, rfl⟩
    · intro j hj l y' h
      have e : F y j = D j := Function.update_of_ne hj ..
      rw [e] at h
      exact others_wait hmov hnm j hj l y' h
    · have e : Function.update (F y) (ρ K) ((F y (ρ K)).1, Col.id K i' false) =
          Function.update D (ρ K) (y, .id K i' false) := by
        rw [hFs, hF]; exact Function.update_idem ..
      rw [e]
      have hzpos : ∀ j : Fin M, j ≠ K → (F y (ρ j)).1 = (D (ρ j)).1 := fun j hj => by
        rw [hF]; simp only; rw [Function.update_of_ne fun e => hj (hD.inj e)]
      refine ⟨ρ, ?_, ?_⟩
      · have := hD.update K y i' false hy
        convert this using 1
        funext j
        by_cases hj : j = K
        · subst hj; simp [hK]
        · have : j.val ≠ k := fun e => hj (Fin.ext e)
          rw [Function.update_of_ne hj]
          by_cases h1 : j.val < k
          · rw [ite_eq_left h1, ite_eq_left (by omega)]
          · rw [ite_eq_right h1, ite_eq_right (by omega)]
      obtain ⟨g1, hg1, h1, h2, h3⟩ := ((hMF y hy).place (z := z) (o := o) rfl rfl).1 hpl
      have hcase : ∀ G : P → P, y = G (T i' k) → (∀ j : Fin M, j.val < k →
          (D (ρ j)).1 = G (T i' j)) → ∀ j : Fin M, j.val < k + 1 →
          (Function.update D (ρ K) (y, Col.id K i' false) (ρ j)).1 = G (T i' j) := by
        intro G e1 e2 j hj
        by_cases hjK : j = K
        · subst hjK
          rw [Function.update_self]; exact e1
        · rw [Function.update_of_ne fun e => hjK (hD.inj e)]
          exact e2 j (by have : j.val ≠ k := fun e => hjK (Fin.ext e)
                         omega)
      by_cases hk2 : 2 ≤ k
      · have hzK : z ≠ K := fun e => by
            have := congrArg Fin.val e; simp only [hz, hK] at this; omega
        have hoK : o ≠ K := fun e => by
            have := congrArg Fin.val e; simp only [ho, hK] at this; omega
        rw [hzpos z hzK, hp z (by simp only [hz]; omega)] at h1
        have h2 := h2 hk2
        rw [hzpos o hoK, hp o (by simp only [ho]; omega)] at h2
        refine ⟨g0, hg0, hcase g0 ?_ hp⟩
        by_cases h01 : T i' 0 = T i' 1
        · rw [h3]
          simp only [hK]
          rw [hT.one i' h01 k]; exact h1
        · rw [h3]
          exact hg1.ext2 hg0 h01 h1 h2 _
      · refine ⟨g1, hg1, hcase g1 h3 fun j hj => ?_⟩
        obtain rfl : j = z := Fin.ext (by simp only [hz]; omega)
        have hzK : z ≠ K := fun e => by
            have := congrArg Fin.val e; simp only [hz, hK] at this; omega
        rw [← hzpos z hzK]
        exact h1.symm
  by_cases hk0 : k = 0
  · -- role `0` stays where it is
    refine fin _ (fun _ => rfl) (((hMF _ fun _ => rfl).place (z := z) (o := o) rfl rfl).2 ?_)
    obtain ⟨g1, hg1, h1⟩ := exists_dir_one (T i' 0) (D (ρ K)).1
    have hzK : z = K := Fin.ext hk0.symm
    refine ⟨g1, hg1, ?_, fun h => absurd h (by simp only [hK]; omega), ?_⟩
    · rw [hzK, hF]; simp only; rw [Function.update_self]; exact h1
    · have e : K.val = 0 := hk0
      rw [e]; exact h1.symm
  -- the places do not depend on the point of role `k` itself
  have hzK : z ≠ K := fun e => hk0 (congrArg Fin.val e).symm
  set A : Set P := {y | ∃ g, Dir g ∧ g (T i' 0) = (D (ρ z)).1 ∧
    (2 ≤ k → g (T i' 1) = (D (ρ o)).1) ∧ y = g (T i' k)} with hA
  have hpl : ∀ x y, Place T (seen (F x)) i' K y ↔ y ∈ A := by
    intro x y
    rw [(hMF x fun h => absurd h hk0).place (z := z) (o := o) rfl rfl]
    have e1 : (F x (ρ z)).1 = (D (ρ z)).1 := by
      rw [hF]; simp only; rw [Function.update_of_ne fun e => hzK (hD.inj e)]
    have e2 : 2 ≤ k → (F x (ρ o)).1 = (D (ρ o)).1 := fun h2 => by
      have hoK : o ≠ K := fun e => by
            have := congrArg Fin.val e; simp only [ho, hK] at this; omega
      rw [hF]; simp only; rw [Function.update_of_ne fun e => hoK (hD.inj e)]
    constructor
    · rintro ⟨g, h1, h2, h3, h4⟩
      exact ⟨g, h1, h2.trans e1, fun h => (h3 h).trans (e2 h), h4⟩
    · rintro ⟨g, h1, h2, h3, h4⟩
      exact ⟨g, h1, h2.trans e1.symm, fun h => (h3 h).trans (e2 h).symm, h4⟩
  refine (evt_walk hg hf (ρ K) (.id K i' true) hmov hnm A ?_ ?_ ?_ _).trans ?_
  · exact ⟨g0 (T i' k), g0, hg0, (hp z (by simp only [hz]; omega)).symm,
      fun h2 => (hp o (by simp only [ho]; omega)).symm, rfl⟩
  · intro x hx l y
    constructor
    · intro h
      cases h with
      | go _ _ _ _ h2 => exact ⟨rfl, (hpl x y).1 h2⟩
      | done _ _ h1 => exact absurd ((hpl x _).1 h1) hx
    · rintro ⟨rfl, hy⟩
      exact .go K i' y (fun h => hx ((hpl x x).1 h)) ((hpl x y).2 hy)
  · by_cases h01 : T i' 0 = T i' 1
    · refine .inl ?_
      rintro y ⟨g, -, h1, -, rfl⟩ y' ⟨g', -, h1', -, rfl⟩
      rw [hT.one i' h01 k, h1, h1']
    by_cases hk2 : 2 ≤ k
    · refine .inl ?_
      rintro y ⟨g, hg, h1, h2, rfl⟩ y' ⟨g', hg', h1', h2', rfl⟩
      exact hg.ext2 hg' h01 (h1.trans h1'.symm) ((h2 hk2).trans (h2' hk2).symm) _
    · refine .inr fun x hx y hy => ?_
      have hk1 : k = 1 := by omega
      have key : ∀ y, y ≠ (D (ρ z)).1 → y ∈ A := fun y hy => by
        obtain ⟨g, hg, h1, h2⟩ := exists_dir h01 hy.symm
        exact ⟨g, hg, h1, fun h => absurd h hk2, by rw [hk1]; exact h2.symm⟩
      refine key y fun e => hy ?_
      by_contra hne
      exact hx (key x fun e' => hne (e.trans e'.symm))
  · rintro _ ⟨y, hy, rfl⟩
    exact fin y (fun h => absurd h hk0) ((hpl y y).2 hy)

/-- At the end of a round the pattern is formed. -/
theorem Stage.formed (hT : Good T S M) {i i' : Fin m} (h : Stage T D i i' M) :
    DirectSim (S i') (points fun r => (D r).1) := by
  classical
  obtain ⟨ρ, hD, _, ⟨r, hr, θ, b, rfl⟩, hp⟩ := h
  refine ⟨r, hr, θ, b, ?_⟩
  have hM := hT.two
  ext y
  simp only [points, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨r, rfl⟩
    rcases hD.rest r with ⟨j, rfl⟩ | ⟨-, h1⟩
    · exact ⟨_, (hT.img i' _).2 ⟨j, j.isLt, rfl⟩, (hp j j.isLt).symm⟩
    · refine ⟨_, (hT.img i' _).2 ⟨0, by omega, rfl⟩, ?_⟩
      rw [h1 ⟨0, by omega⟩ rfl]
      exact (hp ⟨0, by omega⟩ (by simp only; omega)).symm
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨j, hj, rfl⟩ := (hT.img i' x).1 hx
    exact ⟨ρ ⟨j, hj⟩, hp ⟨j, hj⟩ hj⟩

/-- All roles are done with pattern `i`. -/
def Ready (D : Cfg n M m) (i : Fin m) : Prop := ∃ ρ, Main D ρ fun _ => (i, false)

/-- **One round**: after pattern `i` the run comes to a configuration that forms the next pattern
and from which the next round starts. -/
theorem round (hT : Good T S M) (hg : Run (asymProg T M).R g) (hf : Fair g) {i i' : Fin m}
    (hi : i'.val = (i.val + 1) % m) (h : Ready D i) :
    Later g D fun D' => Ready D' i' ∧ DirectSim (S i') (points fun r => (D' r).1) := by
  have hM := hT.two
  have h0 : Stage T D i i' 0 := by
    obtain ⟨ρ, h⟩ := h
    exact ⟨ρ, by simpa using h, _, dir_id, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  have key : ∀ d k, k + d = M → ∀ D : Cfg n M m, Stage T D i i' k →
      Evt g D fun D' => Stage T D' i i' M := by
    intro d
    induction d with
    | zero => intro k hk D h; exact .refl (by rwa [show k = M by omega] at h)
    | succ d ih =>
      intro k hk D h
      exact (stage_step hT hg hf hi (by omega) h).evt.trans fun D' h' => ih (k + 1) (by omega) D' h'
  refine (stage_step hT hg hf hi (by omega) h0).trans fun D' h' => ?_
  refine (key (M - 1) 1 (by omega) D' h').trans fun D'' h'' => .refl ⟨?_, h''.formed hT⟩
  obtain ⟨ρ, h1, -⟩ := h''
  refine ⟨ρ, ?_⟩
  convert h1 using 2 with j
  rw [ite_eq_left j.isLt]

end Rounds

/-! ## The setup: a leader, a base robot, the roles, the BLACK robots -/

section Setup
variable {M m n : ℕ} {T : Fin m → ℕ → P}

/-- The roles below `k` are given, robots `0` and `1` stand at different points, the OFF robots
stand at different points, and BLACK robots stand with robot `0`. -/
structure Setup (D : Cfg n M m) (ρ : Fin M → Fin n) (k : ℕ) (i : Fin m) : Prop where
  two : 2 ≤ k
  le : k ≤ M
  role : ∀ j : Fin M, j.val < k → (D (ρ j)).2 = .id j i false
  rest : ∀ r, (∃ j : Fin M, j.val < k ∧ r = ρ j) ∨ (D r).2 = .off ∨
    (M ≤ k ∧ (D r).2 = .black ∧ ∀ z : Fin M, z.val = 0 → (D r).1 = (D (ρ z)).1)
  inj : ∀ r r', (D r).2 = .off → (D r').2 = .off → (D r).1 = (D r').1 → r = r'
  ne : ∀ z o : Fin M, z.val = 0 → o.val = 1 → (D (ρ z)).1 ≠ (D (ρ o)).1

variable {D : Cfg n M m} {ρ : Fin M → Fin n} {k : ℕ} {i : Fin m}

theorem Setup.mem (h : Setup D ρ k i) {p : P} {j : Fin M} {a : Fin m} {b : Bool} :
    (p, Col.id j a b) ∈ seen D ↔ j.val < k ∧ p = (D (ρ j)).1 ∧ a = i ∧ b = false := by
  rw [mem_seen]
  constructor
  · rintro ⟨r, hr⟩
    rcases h.rest r with ⟨j', hj, rfl⟩ | h1 | ⟨-, h1, -⟩
    · have h1 := h.role j' hj
      rw [hr] at h1
      cases h1
      exact ⟨hj, by rw [hr], rfl, rfl⟩
    · rw [hr] at h1; cases h1
    · rw [hr] at h1; cases h1
  · rintro ⟨h1, rfl, rfl, rfl⟩
    exact ⟨ρ j, Prod.ext rfl (h.role j h1)⟩

theorem Setup.pos (h : Setup D ρ k i) {p : P} {j : Fin M} :
    Pos (seen D) j p ↔ j.val < k ∧ p = (D (ρ j)).1 := by
  simp only [Pos, h.mem]
  exact ⟨fun ⟨_, _, h1, h2, _⟩ => ⟨h1, h2⟩, fun h1 => ⟨_, _, h1.1, h1.2, rfl, rfl⟩⟩

theorem Setup.not_mover (h : Setup D ρ k i) (r : Fin n) : ¬ Mover (D r).2 := by
  rcases h.rest r with ⟨j, hj, rfl⟩ | h1 | ⟨-, h1, -⟩
  · rw [h.role j hj]; simp [Mover]
  · rw [h1]; simp [Mover]
  · rw [h1]; simp [Mover]

theorem Setup.inj_role (h : Setup D ρ k i) {j j' : Fin M} (hj : j.val < k) (hj' : j'.val < k)
    (e : ρ j = ρ j') : j = j' := by
  have h1 := h.role j hj
  rw [e, h.role j' hj'] at h1
  cases h1; rfl

/-- The only actions during the setup: the first OFF robot takes the next role, or it becomes a
walker when all roles are taken. -/
theorem Setup.act (h : Setup D ρ k i) (hi : i.val + 1 = m) {r0 : Fin n} (h0 : (D r0).2 = .off)
    {z o : Fin M} (hz : z.val = 0) (ho : o.val = 1) {r : Fin n} {l : Col M m} {y : P}
    (H : Act T (seen D) (D r).1 (D r).2 l y) :
    (D r).2 = .off ∧ First (D (ρ z)).1 (D (ρ o)).1 (Offs (seen D)) (D r).1 ∧ y = (D r).1 ∧
      ((∃ hk : k < M, l = .id ⟨k, hk⟩ i false) ∨ (k = M ∧ l = .walker)) := by
  have h2k := h.two
  have hoff : ((D r0).1, Col.off) ∈ seen D := mem_seen.2 ⟨r0, Prod.ext rfl h0⟩
  rcases h.rest r with ⟨j, hj, rfl⟩ | h1 | ⟨-, h1, -⟩
  · rw [h.role j hj] at H
    cases H with
    | start _ _ _ _ h3 => exact absurd hoff (h3 _)
  · refine ⟨h1, ?_⟩
    rw [h1] at H
    generalize hx : (D r).1 = x at H
    cases H with
    | leader h3 =>
      have := h3 _ (h.mem.2 ⟨show z.val < k by omega, rfl, rfl, rfl⟩)
      cases this
    | one z' o' _ _ _ _ ho' _ _ hn =>
      exact absurd (h.pos.2 ⟨by omega, rfl⟩) (hn _)
    | role z' o' k' i' p q _ hz' ho' hi' hp hq hk hF =>
      obtain rfl : z' = z := Fin.ext (hz'.trans hz.symm)
      obtain rfl : o' = o := Fin.ext (ho'.trans ho.symm)
      obtain rfl := (h.pos.1 hp).2
      obtain rfl := (h.pos.1 hq).2
      obtain rfl : i' = i := Fin.ext (by omega)
      have hkk : ∀ j : Fin M, j.val < k ↔ j.val < k'.val := fun j => by
        rw [← hk j]
        exact ⟨fun hj => ⟨_, h.pos.2 ⟨hj, rfl⟩⟩, fun ⟨_, hj⟩ => (h.pos.1 hj).1⟩
      have h3 : k ≤ k'.val := by
        by_contra hc
        exact lt_irrefl _ ((hkk k').1 (by omega))
      have hkM : k < M := lt_of_le_of_lt h3 k'.isLt
      have h4 : k'.val ≤ k := by
        by_contra hc
        exact lt_irrefl _ ((hkk ⟨k, hkM⟩).2 (by simp only; omega))
      obtain rfl : k' = ⟨k, hkM⟩ := Fin.ext (le_antisymm h4 h3)
      exact ⟨hF, rfl, .inl ⟨hkM, rfl⟩⟩
    | extra z' o' p q _ hz' ho' hp hq hk hF =>
      obtain rfl : z' = z := Fin.ext (hz'.trans hz.symm)
      obtain rfl : o' = o := Fin.ext (ho'.trans ho.symm)
      obtain rfl := (h.pos.1 hp).2
      obtain rfl := (h.pos.1 hq).2
      refine ⟨hF, rfl, .inr ⟨le_antisymm h.le ?_, rfl⟩⟩
      by_contra hc
      obtain ⟨y, hy⟩ := hk ⟨k, by omega⟩
      exact lt_irrefl _ (h.pos.1 hy).1
  · rw [h1] at H; cases H

/-- The number of the OFF robots. -/
def offCount (D : Cfg n M m) : ℕ := (Finset.univ.filter fun r => (D r).2 = .off).card

theorem offCount_lt {r : Fin n} (h : (D r).2 = .off) {y : P} {l : Col M m} (hl : l ≠ .off) :
    offCount (Function.update D r (y, l)) < offCount D := by
  refine Finset.card_lt_card ⟨fun j hj => ?_, fun hs => ?_⟩
  · have hj := (Finset.mem_filter.1 hj).2
    by_cases e : j = r
    · subst e; rw [Function.update_self] at hj; exact absurd hj hl
    · rw [Function.update_of_ne e] at hj
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩
  · have := (Finset.mem_filter.1 (hs (Finset.mem_filter.2 ⟨Finset.mem_univ r, h⟩))).2
    rw [Function.update_self] at this
    exact hl this

variable {g : ℕ → GS n (Fintype.card (Col M m))}

/-- **The setup ends**: all roles are given, and all other robots are BLACK. -/
theorem setup_ends (hg : Run (asymProg T M).R g) (hf : Fair g) (hn : M ≤ n)
    (hi : i.val + 1 = m) : ∀ N : ℕ, ∀ (k : ℕ) (ρ : Fin M → Fin n) (D : Cfg n M m),
      Setup D ρ k i → offCount D ≤ N → Evt g D fun D' => Ready D' i := by
  intro N
  induction N with
  | zero =>
    intro k ρ D h hN
    have hno : ∀ r, (D r).2 ≠ .off := fun r hr => by
      have : r ∈ Finset.univ.filter fun r => (D r).2 = .off := by simp [hr]
      exact absurd (Finset.card_pos.2 ⟨r, this⟩) (by unfold offCount at hN; omega)
    have hk : k = M := by
      refine le_antisymm h.le ?_
      by_contra hc
      have hsur : Function.Surjective fun j : Fin k => ρ ⟨j, by omega⟩ := fun r => by
        rcases h.rest r with ⟨j, hj, e⟩ | h1 | ⟨h1, -⟩
        · exact ⟨⟨j, hj⟩, e.symm⟩
        · exact absurd h1 (hno r)
        · exact absurd h1 hc
      have := Fintype.card_le_of_surjective _ hsur
      simp only [Fintype.card_fin] at this
      omega
    subst hk
    refine .refl ⟨ρ, fun j => h.role j j.isLt, fun r => ?_⟩
    rcases h.rest r with ⟨j, -, e⟩ | h1 | ⟨-, h1⟩
    · exact .inl ⟨j, e⟩
    · exact absurd h1 (hno r)
    · exact .inr h1
  | succ N ih =>
    intro k ρ D h hN
    by_cases hoff : ∃ r0, (D r0).2 = .off
    swap
    · refine ih k ρ D h ?_
      have : offCount D = 0 := Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2
        fun r _ hr => hoff ⟨r, hr⟩)
      omega
    obtain ⟨r0, h0⟩ := hoff
    have h2k := h.two
    have hkM := h.le
    set z : Fin M := ⟨0, by omega⟩ with hz
    set o : Fin M := ⟨1, by omega⟩ with ho
    have hzp : Pos (seen D) z (D (ρ z)).1 := h.pos.2 ⟨by simp only [hz]; omega, rfl⟩
    have hop : Pos (seen D) o (D (ρ o)).1 := h.pos.2 ⟨by simp only [ho]; omega, rfl⟩
    have hcalm : Calm (seen D) := fun a ha => by
      obtain ⟨r, rfl⟩ := mem_seen.1 ha
      exact h.not_mover r
    obtain ⟨x, hx⟩ := exists_first (h.ne z o rfl rfl) (O := Offs (seen D))
      ⟨_, mem_offs.2 (mem_seen.2 ⟨r0, Prod.ext rfl h0⟩)⟩
    obtain ⟨r, hr⟩ := mem_seen.1 (mem_offs.1 hx.1)
    have hr1 : (D r).1 = x := by rw [hr]
    have hr2 : (D r).2 = .off := by rw [hr]
    have hother : ∀ j ≠ r, ∀ l y, ¬ Act T (seen D) (D j).1 (D j).2 l y := fun j hj l y H => by
      obtain ⟨h3, h4, -⟩ := h.act hi h0 (z := z) (o := o) rfl rfl H
      exact hj (h.inj _ _ h3 hr2 (by rw [hr1]; exact h4.unique hx))
    have hrρ : ∀ j : Fin M, j.val < k → ρ j ≠ r := fun j hj e => by
      have := h.role j hj
      rw [e, hr2] at this
      cases this
    rcases Nat.lt_or_ge k M with hk | hk
    · -- the next role
      refine (later_still hg hf r (.id ⟨k, hk⟩ i false) ?_ ?_ hother
        (ih (k + 1) (Function.update ρ ⟨k, hk⟩ r) _ ?_ ?_)).evt
      · rw [hr1, hr2]
        refine .role z o ⟨k, hk⟩ i _ _ hcalm rfl rfl hi hzp hop (fun j => ?_) hx
        exact ⟨fun ⟨_, hj⟩ => (h.pos.1 hj).1, fun hj => ⟨_, h.pos.2 ⟨hj, rfl⟩⟩⟩
      · intro l y H
        obtain ⟨-, -, h3, ⟨hk', h4⟩ | ⟨h4, -⟩⟩ := h.act hi h0 (z := z) (o := o) rfl rfl H
        · exact ⟨h4, h3⟩
        · omega
      · have hρ : ∀ j : Fin M, j.val < k → Function.update ρ ⟨k, hk⟩ r j = ρ j := fun j hj =>
          Function.update_of_ne (fun e => by rw [e] at hj; simp at hj) ..
        have hD : ∀ j : Fin M, j.val < k → Function.update D r ((D r).1, Col.id ⟨k, hk⟩ i false)
            (Function.update ρ ⟨k, hk⟩ r j) = D (ρ j) := fun j hj => by
          rw [hρ j hj, Function.update_of_ne (hrρ j hj)]
        have hoffs : ∀ s, (Function.update D r ((D r).1, Col.id ⟨k, hk⟩ i false) s).2 = .off →
            s ≠ r ∧ (D s).2 = .off := fun s hs => by
          by_cases e : s = r
          · subst e; rw [Function.update_self] at hs; cases hs
          · rw [Function.update_of_ne e] at hs; exact ⟨e, hs⟩
        refine ⟨by omega, hk, fun j hj => ?_, fun s => ?_, fun s s' hs hs' e => ?_,
          fun z' o' hz' ho' => ?_⟩
        · by_cases hjk : j.val < k
          · rw [hD j hjk]; exact h.role j hjk
          · obtain rfl : j = ⟨k, hk⟩ := Fin.ext (by simp only; omega)
            rw [Function.update_self, Function.update_self]
        · by_cases e : s = r
          · exact .inl ⟨⟨k, hk⟩, Nat.lt_succ_self k, by rw [Function.update_self, e]⟩
          · rcases h.rest s with ⟨j, hj, e'⟩ | h1 | ⟨h1, -⟩
            · exact .inl ⟨j, by omega, by rw [hρ j hj, e']⟩
            · exact .inr (.inl (by rw [Function.update_of_ne e]; exact h1))
            · omega
        · obtain ⟨h1, h2⟩ := hoffs s hs
          obtain ⟨h1', h2'⟩ := hoffs s' hs'
          rw [Function.update_of_ne h1, Function.update_of_ne h1'] at e
          exact h.inj _ _ h2 h2' e
        · rw [hD z' (by omega), hD o' (by omega)]
          exact h.ne z' o' hz' ho'
      · have := offCount_lt (D := D) hr2 (y := (D r).1) (l := .id ⟨k, hk⟩ i false) (by simp)
        omega
    · -- an additional robot
      obtain rfl : k = M := le_antisymm hkM hk
      have hmov : Mover (Col.walker : Col k m) := .inr (.inl rfl)
      have hnm : ∀ j ≠ r, ¬ Mover (D j).2 := fun j _ => h.not_mover j
      have hzr : ρ z ≠ r := hrρ z (by simp only [hz]; omega)
      have hposF : ∀ (x : P) (p : P), Pos (seen (Function.update D r (x, Col.walker))) z p ↔
          p = (D (ρ z)).1 := by
        intro x p
        simp only [Pos, mem_seen]
        constructor
        · rintro ⟨a, b, s, hs⟩
          by_cases e : s = r
          · subst e; rw [Function.update_self] at hs; cases hs
          · rw [Function.update_of_ne e] at hs
            exact (h.pos.1 ⟨a, b, mem_seen.2 ⟨s, hs⟩⟩).2
        · rintro rfl
          obtain ⟨a, b, hs⟩ := hzp
          obtain ⟨s, hs⟩ := mem_seen.1 hs
          refine ⟨a, b, s, ?_⟩
          rw [Function.update_of_ne, hs]
          rintro rfl
          rw [hs] at hr2; cases hr2
      refine (later_still hg hf r .walker ?_ ?_ hother ((evt_walk hg hf r .walker hmov hnm
        {(D (ρ z)).1} ⟨_, rfl⟩ ?_ (.inl Set.subsingleton_singleton) _).trans ?_)).evt
      · rw [hr1, hr2]
        exact .extra z o _ _ hcalm rfl rfl hzp hop (fun j => ⟨_, h.pos.2 ⟨j.isLt, rfl⟩⟩) hx
      · intro l y H
        obtain ⟨-, -, h3, ⟨hk', h4⟩ | ⟨-, h4⟩⟩ := h.act hi h0 (z := z) (o := o) rfl rfl H
        · omega
        · exact ⟨h4, h3⟩
      · intro x hx l y
        constructor
        · intro H
          cases H with
          | walk z' _ hz' h3 =>
            obtain rfl : z' = z := Fin.ext (hz'.trans rfl)
            exact ⟨rfl, (hposF _ _).1 h3⟩
          | stay z' hz' h3 =>
            obtain rfl : z' = z := Fin.ext (hz'.trans rfl)
            exact absurd ((hposF _ _).1 h3) hx
        · rintro ⟨rfl, hy⟩
          exact .walk z y rfl ((hposF _ _).2 hy) fun e => hx (e.trans hy)
      · rintro _ ⟨y, hy, rfl⟩
        have hy : y = (D (ρ z)).1 := hy
        set F := Function.update D r (y, Col.walker) with hF
        have hFr : F r = (y, .walker) := Function.update_self ..
        refine (later_still hg hf r .black ?_ ?_ ?_ ?_).evt
        · rw [hFr]; exact .stay z rfl ((hposF _ _).2 hy)
        · intro l y' H
          rw [hFr] at H ⊢
          cases H with
          | walk z' _ hz' h3 h4 =>
            obtain rfl : z' = z := Fin.ext (hz'.trans rfl)
            exact absurd (hy.trans ((hposF _ _).1 h3).symm) h4
          | stay => exact ⟨rfl, rfl⟩
        · intro j hj l y' H
          have e : F j = D j := Function.update_of_ne hj ..
          rw [e] at H
          exact others_wait hmov hnm j hj l y' H
        · have e : Function.update F r ((F r).1, Col.black) =
              Function.update D r (y, .black) := by
            rw [hFr, hF]; exact Function.update_idem ..
          rw [e]
          have hD : ∀ j : Fin k, Function.update D r (y, Col.black) (ρ j) = D (ρ j) := fun j =>
            Function.update_of_ne (hrρ j j.isLt) ..
          refine ih k ρ _ ⟨h2k, le_rfl, fun j hj => ?_, fun s => ?_, fun s s' hs hs' e => ?_,
            fun z' o' hz' ho' => ?_⟩ ?_
          · rw [hD]; exact h.role j hj
          · by_cases e : s = r
            · refine .inr (.inr ⟨le_rfl, ?_, fun z' hz' => ?_⟩)
              · rw [e, Function.update_self]
              · obtain rfl : z' = z := Fin.ext (hz'.trans rfl)
                rw [e, Function.update_self, hD]; exact hy
            · rw [Function.update_of_ne e]
              simp only [hD]
              exact h.rest s
          · have hs1 : s ≠ r := by rintro rfl; rw [Function.update_self] at hs; cases hs
            have hs2 : s' ≠ r := by rintro rfl; rw [Function.update_self] at hs'; cases hs'
            rw [Function.update_of_ne hs1] at hs e
            rw [Function.update_of_ne hs2] at hs' e
            exact h.inj _ _ hs hs' e
          · rw [hD, hD]; exact h.ne z' o' hz' ho'
          · have := offCount_lt (D := D) hr2 (y := y) (l := .black) (by simp)
            omega

/-- **The start**: from distinct points with symmetricity `1`, all robots OFF, the run comes to a
configuration in which all roles are given. -/
theorem start_ends (hg : Run (asymProg T M).R g) (hf : Fair g) (hM : 2 ≤ M) (hn : M ≤ n)
    (hi : i.val + 1 = m) {p : Config n} (hp : Function.Injective p)
    (hq : symQ (Finset.univ.image p) = 1) :
    Evt g (fun j => (p j, .off) : Cfg n M m) fun D' => Ready D' i := by
  classical
  set D : Cfg n M m := fun j => (p j, .off) with hD
  set z : Fin M := ⟨0, by omega⟩ with hz
  set o : Fin M := ⟨1, by omega⟩ with ho
  have hne : (Finset.univ.image p).Nonempty := ⟨p ⟨0, by omega⟩, by simp⟩
  have hO : Offs (seen D) = Finset.univ.image p := by
    ext y; simp [mem_offs, mem_seen, hD]
  obtain ⟨x, hx, hL⟩ := exists_leader_of_symQ_one hne hq
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
  -- the OFF robots once `a` is the leader
  set O : Finset P := (Finset.univ.erase a).image p with hOdef
  have hOffs : ∀ (x : P) (c : Col M m), c ≠ .off →
      Offs (seen (Function.update D a (x, c))) = O := by
    intro x c hc
    ext y
    simp only [mem_offs, mem_seen, hOdef, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
      and_true]
    constructor
    · rintro ⟨j, hj⟩
      by_cases e : j = a
      · subst e; rw [Function.update_self] at hj; exact absurd (congrArg Prod.snd hj) hc
      · rw [Function.update_of_ne e] at hj; exact ⟨j, e, congrArg Prod.fst hj⟩
    · rintro ⟨j, e, rfl⟩
      exact ⟨j, by rw [Function.update_of_ne e]⟩
  have hOne : O.Nonempty := by
    have : ∃ b : Fin n, b ≠ a := by
      by_cases e : a = ⟨0, by omega⟩
      · exact ⟨⟨1, by omega⟩, by rw [e]; simp⟩
      · exact ⟨_, fun h => e h.symm⟩
    obtain ⟨b, hb⟩ := this
    exact ⟨p b, Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hb, Finset.mem_univ _⟩)⟩
  have hmov : Mover (Col.lead : Col M m) := .inl rfl
  have hnm : ∀ j ≠ a, ¬ Mover (D j).2 := fun j _ => by simp [hD, Mover]
  have hfirst : ∀ r l y, Act T (seen D) (D r).1 (D r).2 l y →
      l = .lead ∧ y = (D r).1 ∧ r = a := by
    intro r l y H
    have hall : ∀ q c, (q, c) ∈ seen D → c = Col.off := fun q c h => by
      obtain ⟨j, hj⟩ := mem_seen.1 h
      exact (congrArg Prod.snd hj).symm
    cases H with
    | leader _ h2 =>
      rw [hO, hL] at h2
      exact ⟨rfl, rfl, (hp (Finset.singleton_injective h2)).symm⟩
    | one _ _ _ _ _ _ _ _ h3 => obtain ⟨_, _, h3⟩ := h3; cases hall _ _ h3
    | role _ _ _ _ _ _ _ _ _ _ h3 => obtain ⟨_, _, h3⟩ := h3; cases hall _ _ h3
    | extra _ _ _ _ _ _ _ h3 => obtain ⟨_, _, h3⟩ := h3; cases hall _ _ h3
  refine (later_still hg hf a .lead ?_ (fun l y H => ⟨(hfirst a l y H).1, (hfirst a l y H).2.1⟩)
    (fun j hj l y H => hj (hfirst j l y H).2.2) ((evt_walk hg hf a .lead hmov hnm
      {x | x ≠ centroid O} ?_ ?_ (.inr ?_) _).trans ?_)).evt
  · refine .leader (fun b hb => ?_) (by rw [hO]; exact hL)
    obtain ⟨j, rfl⟩ := mem_seen.1 hb
    rfl
  · exact ⟨centroid O + e1, fun h => e1_ne (by
      have := add_eq_left.1 h
      exact this.symm)⟩
  · intro x hx l y
    have hx : x = centroid O := not_not.1 hx
    have hOx := hOffs x .lead (by simp)
    constructor
    · intro H
      cases H with
      | leave _ _ _ h2 => exact ⟨rfl, fun e => h2 (e.trans hx.symm)⟩
      | zero _ _ _ _ _ h2 => rw [hOx] at h2; exact absurd hx h2
    · rintro ⟨rfl, hy⟩
      exact .leave y (by rw [hOx]; exact hOne) (by rw [hOx]; exact hx) fun e => hy (e.trans hx)
  · intro x hx y hy
    have hx : x = centroid O := not_not.1 hx
    exact fun e => hy (e.trans hx.symm)
  rintro _ ⟨x, hx, rfl⟩
  have hx : x ≠ centroid O := hx
  -- the leader takes role `0`
  have hOx := hOffs x .lead (by simp)
  have e1' : Function.update D a (x, Col.lead) a = (x, .lead) := Function.update_self ..
  refine (later_still hg hf a (.id z i false) ?_ ?_ ?_ ?_).evt
  · rw [e1']; exact .zero z i (by rw [hOx]; exact hOne) rfl hi (by rw [hOx]; exact hx)
  · intro l y H
    rw [e1'] at H ⊢
    cases H with
    | leave _ _ h1 => rw [hOx] at h1; exact absurd h1 hx
    | zero z' i' _ hz' hi' =>
      obtain rfl : z' = z := Fin.ext (hz'.trans rfl)
      obtain rfl : i' = i := Fin.ext (by omega)
      exact ⟨rfl, rfl⟩
  · intro j hj l y H
    rw [Function.update_of_ne hj] at H
    exact others_wait hmov hnm j hj l y H
  rw [e1', Function.update_idem]
  -- the base robot
  set E : Cfg n M m := Function.update D a (x, .id z i false) with hE
  have hEa : E a = (x, .id z i false) := Function.update_self ..
  have hEj : ∀ j ≠ a, E j = (p j, .off) := fun j hj => Function.update_of_ne hj ..
  have hOE : Offs (seen E) = O := hOffs x _ (by simp)
  have hrole : ∀ q j c b, (q, Col.id j c b) ∈ seen E → j = z ∧ q = x := by
    intro q j c b h
    obtain ⟨s, hs⟩ := mem_seen.1 h
    by_cases e : s = a
    · rw [e, hEa] at hs; cases hs; exact ⟨rfl, rfl⟩
    · rw [hEj s e] at hs; cases hs
  have hzE : Pos (seen E) z x := ⟨i, false, mem_seen.2 ⟨a, hEa⟩⟩
  have hoz : o ≠ z := fun e => by have := congrArg Fin.val e; simp [ho, hz] at this
  have hOer : (O.erase x).Nonempty := by
    by_contra hc
    rw [Finset.not_nonempty_iff_eq_empty, Finset.erase_eq_empty_iff] at hc
    rcases hc with hc | hc
    · exact hOne.ne_empty hc
    · apply hx
      rw [hc]
      simp [centroid]
  obtain ⟨y, hy⟩ := exists_first hx hOer
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.1 (Finset.mem_of_mem_erase hy.1)
  have hra : r ≠ a := (Finset.mem_erase.1 hr).1
  have hry : p r ≠ x := (Finset.mem_erase.1 hy.1).1
  have hact : ∀ s l y', Act T (seen E) (E s).1 (E s).2 l y' →
      s = r ∧ l = .id o i false ∧ y' = (E s).1 := by
    intro s l y' H
    by_cases e : s = a
    · rw [e, hEa] at H
      cases H with
      | start _ _ _ _ h1 => exact absurd (mem_seen.2 ⟨r, hEj r hra⟩) (h1 _)
    · rw [hEj s e] at H ⊢
      cases H with
      | leader h1 => cases h1 _ (mem_seen.2 ⟨a, hEa⟩)
      | one z' o' i' q _ hz' ho' hi' hq' _ hF =>
        obtain ⟨_, _, hq'⟩ := hq'
        obtain ⟨-, rfl⟩ := hrole _ _ _ _ hq'
        obtain rfl : o' = o := Fin.ext (ho'.trans rfl)
        obtain rfl : i' = i := Fin.ext (by omega)
        rw [hOE] at hF
        exact ⟨hp (hF.unique hy), rfl, rfl⟩
      | role _ o' _ _ _ _ _ _ ho' _ _ h3 =>
        obtain ⟨_, _, h3⟩ := h3
        have := (hrole _ _ _ _ h3).1
        rw [this] at ho'; simp [hz] at ho'
      | extra _ o' _ _ _ _ ho' _ h3 =>
        obtain ⟨_, _, h3⟩ := h3
        have := (hrole _ _ _ _ h3).1
        rw [this] at ho'; simp [hz] at ho'
  refine (later_still hg hf r (.id o i false) ?_ (fun l y H => (hact r l y H).2)
    (fun j hj l y H => hj (hact j l y H).1) ?_).evt
  · rw [hEj r hra]
    refine .one z o i x (fun b hb => ?_) rfl rfl hi hzE (fun q hq => ?_) (by rw [hOE]; exact hy)
    · obtain ⟨s, rfl⟩ := mem_seen.1 hb
      by_cases e : s = a
      · rw [e, hEa]; simp [Mover]
      · rw [hEj s e]; simp [Mover]
    · obtain ⟨_, _, hq⟩ := hq
      exact hoz (hrole _ _ _ _ hq).1
  rw [hEj r hra]
  set F : Cfg n M m := Function.update E r (p r, .id o i false) with hF
  have hFr : F r = (p r, .id o i false) := Function.update_self ..
  have hFa : F a = (x, .id z i false) := (Function.update_of_ne hra.symm ..).trans hEa
  have hFj : ∀ j, j ≠ a → j ≠ r → F j = (p j, .off) := fun j h1 h2 =>
    (Function.update_of_ne h2 ..).trans (hEj j h1)
  refine setup_ends hg hf hn hi (offCount F) 2 (fun j => if j.val = 0 then a else r) F
    ⟨le_rfl, hM, fun j hj => ?_, fun s => ?_, fun s s' hs hs' e => ?_, fun z' o' hz' ho' => ?_⟩
    le_rfl
  · by_cases h0 : j.val = 0
    · rw [ite_eq_left h0, hFa, show j = z from Fin.ext h0]
    · rw [ite_eq_right h0, hFr, show j = o from Fin.ext (by simp only [ho]; omega)]
  · by_cases h1 : s = a
    · exact .inl ⟨z, by simp [hz], by rw [ite_eq_left rfl]; exact h1⟩
    by_cases h2 : s = r
    · exact .inl ⟨o, by simp [ho], by rw [ite_eq_right (by simp [ho])]; exact h2⟩
    · exact .inr (.inl (by rw [hFj s h1 h2]))
  · have key : ∀ s, (F s).2 = .off → F s = (p s, .off) := fun s hs => by
      by_cases h1 : s = a
      · rw [h1, hFa] at hs; cases hs
      by_cases h2 : s = r
      · rw [h2, hFr] at hs; cases hs
      exact hFj s h1 h2
    rw [key s hs, key s' hs'] at e
    exact hp e
  · rw [ite_eq_left hz', ite_eq_right (by omega), hFa, hFr]
    exact hry.symm

end Setup

/-! ## The sequence -/

section Sequence

/-- A pattern of at most `M` points is enumerated by the numbers below `M`; its first two points
are different when it has two points. -/
theorem exists_enum {V : Finset P} (hV : V.Nonempty) {M : ℕ} (hM : V.card ≤ M) :
    ∃ f : ℕ → P, (∀ y, y ∈ V ↔ ∃ j < M, f j = y) ∧ (f 0 = f 1 → ∀ j, f j = f 0) := by
  have h0 : 0 < V.card := hV.card_pos
  let e := V.equivFin.symm
  refine ⟨fun j => if h : j < V.card then e ⟨j, h⟩ else e ⟨0, h0⟩, fun y => ⟨fun hy => ?_, ?_⟩,
    fun h => ?_⟩
  · refine ⟨V.equivFin ⟨y, hy⟩, (V.equivFin ⟨y, hy⟩).isLt.trans_le hM, ?_⟩
    simp [e]
  · rintro ⟨j, -, rfl⟩
    by_cases h : j < V.card
    · simp only [h, dite_true]; exact (e _).2
    · simp only [h, dite_false]; exact (e _).2
  · have h1 : ¬ 1 < V.card := fun h1 => by
      simp only [h0, h1, dite_true] at h
      have := e.injective (Subtype.ext h)
      simp at this
    intro j
    by_cases hj : j < V.card
    · obtain rfl : j = 0 := by omega
      rfl
    · simp only [hj, dite_false, h0, dite_true]

/-- The number of roles: the largest size of a pattern, and at least two. -/
def roles (S : SeqData) : ℕ := max 2 (Finset.univ.sup fun i => (S.2 i).card)

theorem card_le_roles (S : SeqData) (i : Fin S.1) : (S.2 i).card ≤ roles S :=
  (Finset.le_sup (f := fun i => (S.2 i).card) (Finset.mem_univ i)).trans (le_max_right _ _)

open Classical in
/-- The enumeration of the patterns that all robots use. -/
def enum (S : SeqData) (i : Fin S.1) : ℕ → P :=
  if h : (S.2 i).Nonempty then (exists_enum h (card_le_roles S i)).choose else fun _ => 0

/-- **The rule program for asymmetric starts**, from the sequence alone. -/
def asym (S : SeqData) : RuleProg := asymProg (enum S) (roles S)

/-- The rule reads only the set of the occupied pairs, as the robots of the source do. -/
theorem asym_readsPairs (S : SeqData) : (asym S).ReadsPairs := asymProg_readsPairs _ _

/-- The palette: four service colours, and one colour for each role, pattern and flag. -/
theorem asym_c (S : SeqData) : (asym S).c = 4 + roles S * (S.1 * 2) := asymProg_c _ _

variable {n m : ℕ} (w : SeqInstance n m)

/-- Two single points are directly similar. -/
theorem directSim_of_card_one {V W : Finset P} (hV : V.card = 1) (hW : W.card = 1) :
    DirectSim V W := by
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hV
  obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 hW
  obtain ⟨g, ⟨r, hr, θ, c, rfl⟩, h⟩ := exists_dir_one a b
  exact ⟨r, hr, θ, c, by rw [Finset.image_singleton, h]⟩

/-- Some pattern has two points. -/
theorem exists_two : ∃ i, 2 ≤ (w.seq i).card := by
  by_contra hc
  push Not at hc
  have h1 : ∀ i, (w.seq i).card = 1 := fun i => by
    have := hc i
    have := (w.nonempty i).card_pos
    omega
  exact w.consecutive ⟨0, w.length⟩ (directSim_of_card_one (h1 _) (h1 _))

include w in
/-- A sequence has at least two patterns. -/
theorem two_le_length : 2 ≤ m := by
  have h0 := w.length
  by_contra hc
  obtain rfl : m = 1 := by omega
  exact w.consecutive ⟨0, h0⟩ (by convert directSim_refl (w.seq ⟨0, h0⟩))

theorem good_enum : Good (enum w.data) w.seq (roles w.data) := by
  have key : ∀ i, (∀ y, y ∈ w.seq i ↔ ∃ j < roles w.data, enum w.data i j = y) ∧
      (enum w.data i 0 = enum w.data i 1 → ∀ j, enum w.data i j = enum w.data i 0) := fun i => by
    have h : (w.data.2 i).Nonempty := w.nonempty i
    have := (exists_enum h (card_le_roles w.data i)).choose_spec
    simp only [enum, h, dite_true]
    exact this
  exact ⟨le_max_left _ _, two_le_length w, fun i => (key i).1, fun i => (key i).2⟩

theorem roles_le (hs : ∀ i, (w.seq i).card ≤ n) : roles w.data ≤ n := by
  obtain ⟨i, hi⟩ := exists_two w
  exact max_le (hi.trans (hs i)) (Finset.sup_le fun i _ => hs i)

/-- **The sequence is formed from every asymmetric start**, for every team that is not smaller than
a pattern, in every fair abstract run: stale *Looks*, non-rigid moves, robots seen while moving. -/
theorem asym_solves (w : SeqWorld) (hs : ∀ i, (w.2.2.seq i).card ≤ w.1)
    (hq : symQ (startSet w) = 1) :
    SolvesAbs (asym w.2.2.data).R (asym w.2.2.data).off w := by
  obtain ⟨n, m, w⟩ := w
  intro g hg hf h0
  have hT := good_enum w
  have hm : 2 ≤ m := hT.len
  change ∀ i, (w.seq i).card ≤ n at hs
  let last : Fin m := ⟨m - 1, by omega⟩
  have hlast : last.val + 1 = m := by simp only [last]; omega
  let ix : ℕ → Fin m := fun k => ⟨k % m, Nat.mod_lt k w.length⟩
  let G : ℕ → ℕ → Prop := fun k t => ∃ D : Cfg n (roles w.data) m, At g t D ∧ Ready D (ix k) ∧
    DirectSim (w.seq (ix k)) (points fun r => (D r).1)
  have hstart : At g 0 (fun j => (w.start j, .off) : Cfg n (roles w.data) m) := by
    have e : g 0 = start w.start (num (roles w.data) m .off) := h0
    constructor
    · intro j
      rw [e]
      constructor <;> intros <;> simp_all [start]
    · rw [e]; rfl
  obtain ⟨t0, -, D0, hD0, hR0⟩ := start_ends hg hf hT.two (roles_le w hs) hlast w.startDistinct
    hq 0 hstart
  have hfirst : ∃ t, G 0 t := by
    obtain ⟨t, -, D, h1, h2, h3⟩ := round hT hg hf (i := last) (i' := ix 0)
      (by
        show 0 % m = (last.val + 1) % m
        rw [hlast, Nat.mod_self, Nat.zero_mod]) hR0 t0 hD0
    exact ⟨t, D, h1, h2, h3⟩
  have hnext : ∀ k t, G k t → ∃ t' > t, G (k + 1) t' := by
    rintro k t ⟨D, h1, h2, -⟩
    obtain ⟨t', h3, D', h4, h5, h6⟩ := round hT hg hf (i := ix k) (i' := ix (k + 1))
      (Nat.mod_add_mod k m 1).symm h2 t h1
    exact ⟨t', h3, D', h4, h5, h6⟩
  let τ : (k : ℕ) → {t // G k t} := fun k => Nat.rec ⟨hfirst.choose, hfirst.choose_spec⟩
    (fun k t => ⟨(hnext k t.1 t.2).choose, (hnext k t.1 t.2).choose_spec.2⟩) k
  refine ⟨fun k => (τ k).1, strictMono_nat_of_lt_succ fun k =>
    (hnext k (τ k).1 (τ k).2).choose_spec.1, fun k => ?_⟩
  obtain ⟨D, h1, -, h3⟩ := (τ k).2
  have e : (g (τ k).1).pos = fun r => (D r).1 :=
    funext fun r => congrArg Prod.fst (congrFun h1.2 r)
  show DirectSim (w.seq (ix k)) (points (g (τ k).1).pos)
  rw [e]
  exact h3

/-- **Lemma 16** ([Das2020Luminous], p. 90595), as a statement about what the robots can do: one
rule program, computed from the sequence and reading only the pairs (point, colour), forms every
feasible sequence from every start of symmetricity `1`, in every fair abstract run.  The rule is
`Act`, **not** the printed ASYMMETRICPATTERNSEQUENCE (see the module docstring). -/
theorem lemma16 : ∃ A : SeqData → RuleProg, (∀ S, (A S).ReadsPairs) ∧
    ∀ w, Feasible w → symQ (startSet w) = 1 →
      SolvesAbs (A w.2.2.data).R (A w.2.2.data).off w :=
  ⟨asym, asym_readsPairs, fun w hw hq => asym_solves w hw.size hq⟩

/-- Lemma 16 in the event engine of `model_lights_async`: Theorem 17 for the starts of
symmetricity `1`. -/
theorem lemma16_engine : ∃ A : Protocol, ∀ w, Feasible w → symQ (startSet w) = 1 →
    SeqSolves MobilityMatters.Assemble.Plane.Sequence.NonVacuity.axesLA
      MobilityMatters.Assemble.Plane.Sequence.NonVacuity.goalLA
      MobilityMatters.Assemble.Plane.Sequence.NonVacuity.partsLA .direct (A.on w) w :=
  ⟨fun S => progU (asym S), fun w hw hq => solves_of_rule (asym w.2.2.data) w
    (asym_solves w hw.size hq)⟩

end Sequence

/-! ## Where the printed rule does not apply -/

section Gaps
open MobilityMatters.Survey.UniformCircleFormation.AsyncCircle (IsSED)

/-- **No leader for `n = 2`**: with two robots every removal changes the smallest enclosing circle,
so no robot satisfies the printed condition of SETUP (p. 90594).  (Two points have symmetricity
`2`, so this case does not occur with `q = 1`.) -/
theorem no_leader_two {a b : P} (hab : a ≠ b) (c : P) (ρ : ℝ) (h : IsSED {a, b} c ρ) :
    ¬ IsSED {b} c ρ := fun h' => by
  have h1 : ρ ≤ 0 := h'.2 b 0 (by simp)
  have h2 := h.1 a (by simp)
  have h3 := h.1 b (by simp)
  exact hab ((dist_le_zero.1 (h2.trans h1)).trans (dist_le_zero.1 (h3.trans h1)).symm)

/-- The coordinates of a triangle with three acute angles and three different sides. -/
def acute : Fin 3 → P := ![!₂[0, 0], !₂[4, 0], !₂[1, 3]]

theorem dist_sq (x y : P) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 :=
  MobilityMatters.Survey.PatternSequences.sq_dist_coord x y

/-- A circle through or around `x`, `y` that is smallest for `{x, y}` has its centre in the middle,
so it leaves out every `v` that sees `x y` under an acute angle. -/
theorem not_sed_pair {x y v c : P} {ρ : ℝ}
    (hac : 0 < (x 0 - v 0) * (y 0 - v 0) + (x 1 - v 1) * (y 1 - v 1))
    (hv : dist v c ≤ ρ) : ¬ IsSED {x, y} c ρ := fun h => by
  set o : P := !₂[(x 0 + y 0) / 2, (x 1 + y 1) / 2] with ho
  have o0 : o 0 = (x 0 + y 0) / 2 := rfl
  have o1 : o 1 = (x 1 + y 1) / 2 := rfl
  have hxy : dist y o = dist x o := by
    have : dist y o ^ 2 = dist x o ^ 2 := by rw [dist_sq, dist_sq, o0, o1]; ring
    exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 this
  have h1 : ρ ≤ dist x o := h.2 o (dist x o) (by simp [hxy])
  have hx := h.1 x (by simp)
  have hy := h.1 y (by simp)
  have sq : ∀ a : P, dist a c ≤ ρ → dist a c ^ 2 ≤ dist x o ^ 2 := fun a ha =>
    pow_le_pow_left₀ dist_nonneg (ha.trans h1) 2
  have s1 := sq x hx
  have s2 := sq y hy
  have s3 := sq v hv
  rw [dist_sq, dist_sq, o0, o1] at s1 s2 s3
  have hc : (c 0 - (x 0 + y 0) / 2) ^ 2 + (c 1 - (x 1 + y 1) / 2) ^ 2 ≤ 0 := by nlinarith
  have c0 : c 0 = (x 0 + y 0) / 2 := by
    have h0 := sq_nonneg (c 0 - (x 0 + y 0) / 2)
    have h1 := sq_nonneg (c 1 - (x 1 + y 1) / 2)
    have h2 : (c 0 - (x 0 + y 0) / 2) ^ 2 = 0 := by linarith
    linarith [pow_eq_zero_iff two_ne_zero |>.1 h2]
  have c1 : c 1 = (x 1 + y 1) / 2 := by
    have h0 := sq_nonneg (c 0 - (x 0 + y 0) / 2)
    have h1 := sq_nonneg (c 1 - (x 1 + y 1) / 2)
    have h2 : (c 1 - (x 1 + y 1) / 2) ^ 2 = 0 := by linarith
    linarith [pow_eq_zero_iff two_ne_zero |>.1 h2]
  rw [c0, c1] at s3
  nlinarith

/-- **No leader for `n = 3`**: in the triangle `acute` the removal of any robot changes the smallest
enclosing circle, so no robot satisfies the printed condition of SETUP (p. 90594). -/
theorem no_leader_three (c : P) (ρ : ℝ) (h : IsSED (Finset.univ.image acute) c ρ) :
    ¬ IsSED {acute 1, acute 2} c ρ ∧ ¬ IsSED {acute 0, acute 2} c ρ ∧
      ¬ IsSED {acute 0, acute 1} c ρ := by
  have hd : ∀ i, dist (acute i) c ≤ ρ := fun i => h.1 _ (Finset.mem_image_of_mem _ (by simp))
  refine ⟨not_sed_pair ?_ (hd 0), not_sed_pair ?_ (hd 1), not_sed_pair ?_ (hd 2)⟩ <;>
    norm_num [acute]

theorem acute_inj : Function.Injective acute := by
  intro i j h
  have h0 := congrArg (fun p : P => p 0) h
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [acute] at h0)

/-- The triangle `acute` has symmetricity `1`. -/
theorem symQ_acute : symQ (Finset.univ.image acute) = 1 := by
  classical
  set V := Finset.univ.image acute with hV
  have hcard : V.card = 3 := by
    rw [hV, Finset.card_image_of_injective _ acute_inj]; simp
  have hne : V.Nonempty := Finset.card_pos.1 (by omega)
  have c0 : centroid V 0 = 5 / 3 := by
    rw [Das2015.centroid_apply, hcard, hV, Finset.sum_image acute_inj.injOn, Fin.sum_univ_three]
    norm_num [acute]
  have c1 : centroid V 1 = 1 := by
    rw [Das2015.centroid_apply, hcard, hV, Finset.sum_image acute_inj.injOn, Fin.sum_univ_three]
    norm_num [acute]
  rw [← Das2015.card_leaderClass hne, Finset.card_eq_one]
  obtain ⟨x, hx⟩ := Das2015.leaderClass_nonempty hne
  refine ⟨x, Finset.eq_singleton_iff_unique_mem.2 ⟨hx, fun y hy => ?_⟩⟩
  have hd := Das2015.dist_of_mem_orbit (Das2015.leaderClass_eq_orbit hx ▸ hy)
  have hd2 : dist y (centroid V) ^ 2 = dist x (centroid V) ^ 2 := by rw [hd]
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (leaderClass_subset V hx)
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (leaderClass_subset V hy)
  rw [dist_sq, dist_sq, c0, c1] at hd2
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num [acute] at hd2)

/-- **No total order of the robots with an occupied centre** (nothing is said about the classes).
For every odd `n ≥ 3` there is a feasible instance with `q(Γ) = 1` whose start is mapped onto itself by a half turn, and only the central robot keeps
its point. -/
theorem centre_no_order (h : ℕ) (hh : 1 ≤ h) : Feasible (gonWorld h hh) ∧
    symQ (startSet (gonWorld h hh)) = 1 ∧ ∃ g, Dir g ∧
      (∀ x ∈ startSet (gonWorld h hh), g x ∈ startSet (gonWorld h hh)) ∧
      ∀ x, g x = x → x = 0 := by
  have hneg : ∀ x : P, dirSim 1 Real.pi 0 x = -x := fun x => by
    apply P_ext <;> simp [dirSim]
  refine ⟨(gon_feasible h hh).2, symQ_gonStart h hh, _, ⟨1, one_pos, Real.pi, 0, rfl⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_image.2 ⟨i.rev, Finset.mem_univ _, ?_⟩
    rw [hneg]
    show lineStart h i.rev = - lineStart h i
    have := i.isLt
    apply P_ext
    · simp only [lineStart, PiLp.neg_apply, PiLp.toLp_apply, Matrix.cons_val_zero, Fin.val_rev]
      rw [Nat.cast_sub (by omega)]
      have e : ((gonWorld h hh).1 : ℝ) = 2 * h + 1 := by
        show ((2 * h + 1 : ℕ) : ℝ) = _
        push_cast; ring
      push_cast
      linarith
    · simp [lineStart]
  · intro x hx
    rw [hneg] at hx
    have h0 : -x 0 = x 0 := congrArg (fun p : P => p 0) hx
    have h1 : -x 1 = x 1 := congrArg (fun p : P => p 1) hx
    apply P_ext
    · show x 0 = 0
      linarith
    · show x 1 = 0
      linarith

end Gaps

end

end MobilityMatters.Survey.PatternSequences.Lights.Asymmetric

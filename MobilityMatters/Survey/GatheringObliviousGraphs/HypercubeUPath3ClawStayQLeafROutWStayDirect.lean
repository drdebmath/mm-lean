module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HypercubeRrSched
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.HviewNone

@[expose] public section

/-!
# Hypercube round robin gathering after the fifth-coordinate move

Source: Cicerone2025Gathering, Theorem 3 p. 7 and Corollary 1 p. 8.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1, case of the answer at w (stay) | `path3_bad_clawStay_qLeaf_rOut_wstay_direct` | PROVED (CONDITIONAL: four direct rule-answer cases) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawStayQLeafROutWStayDirect

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs

/-- The word `p` with the coordinate `i` flipped. -/
def flipR {d : ℕ} (p : Fin d → Bool) (i : Fin d) : Fin d → Bool :=
  fun l => xor (p l) (decide (l = i))

/-- A word over the hypercube of dimension `d`: a function from its coordinates to `Bool`. --/
abbrev Wd (d : ℕ) := Fin d → Bool

/-- With no multiplicity detection (`hview .none`), the view at `p` through frame `π` reports `1` at a word `z` exactly when some robot `r` in the configuration `c` stands at the node `hframe p π z` named by `z`, and `0` otherwise. --/
private theorem hviewN {d k : ℕ} (c : Fin k → Wd d) (p : Wd d) (π : Equiv.Perm (Fin d))
    (z : Wd d) : hview .none c p π z = if ∃ r, c r = hframe p π z then 1 else 0 :=
  Shared.HviewNone.hview_none c p π z

/-- The robot activated at round `t` by the round-robin schedule: robot `t % k`, well defined because `hk : 1 ≤ k`. --/
def actId (k : ℕ) (hk : 1 ≤ k) (t : ℕ) : Fin k := Shared.HypercubeRrSched.actId k hk t

open MobilityMatters.Schedule in
/-- The singleton round schedule activating exactly `actId k hk t` at each round `t`. --/
def schedId (k : ℕ) (hk : 1 ≤ k) : RoundSchedule (Fin k) := Shared.HypercubeRrSched.schedId k hk

open MobilityMatters.Schedule in
/-- The schedule `schedId k hk` is allowed by the hypercube round-robin axes: it is sequential (one robot per round) and round robin in the sense of `RoundRobin`, with the identity permutation as witness: whenever `t % k = j.val`, the schedule at `t` is `{j}`. --/
theorem schedId_ok (k : ℕ) (hk : 1 ≤ k) :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order (schedId k hk) :=
  Shared.HypercubeRrSched.schedId_ok k hk

/-- Build an `HExecution` for the rule `u` on the instance with start `st`, from a position history `pos` and frame history `F`, given `h0 : pos 0 = st` and `hstep`, which says that at each round `t` only the active robot `actId k hk t` moves, to the destination `hdest` prescribes from its view `hview .none` under frame `F t (actId k hk t)`. --/
def mkExec {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (st : Fin k → Wd d) (u : HRule)
    (pos : ℕ → Fin k → Wd d) (F : ℕ → Fin k → Equiv.Perm (Fin d)) (h0 : pos 0 = st)
    (hstep : ∀ t, pos (t + 1) = Function.update (pos t) (actId k hk t)
      (hdest (pos t (actId k hk t)) (F t (actId k hk t))
        (u.move d (hview .none (pos t) (pos t (actId k hk t)) (F t (actId k hk t)))))) :
    HExecution Models.axes_hypercube_rr ⟨d, hd, k, hk, st⟩ u where
  pos := pos
  active := schedId k hk
  frame := F
  start := h0
  sched := schedId_ok k hk
  step_active t j hj := by
    have hj' : j = actId k hk t := hj
    subst hj'
    rw [hstep, Function.update_self]
    rfl
  step_idle t j hj := by
    have hj' : j ≠ actId k hk t := hj
    rw [hstep]; exact Function.update_of_ne hj' _ _

/-- If the execution `e` of the rule `u` on the instance with start `st` is never gathered (`¬ Gathered (e.pos t)` for every round `t`), then `u` does not solve that instance under the hypercube round-robin axes. --/
private theorem not_solves_of {d k : ℕ} {hd : 1 ≤ d} {hk : 1 ≤ k} {st : Fin k → Wd d} {u : HRule}
    (e : HExecution Models.axes_hypercube_rr ⟨d, hd, k, hk, st⟩ u)
    (h : ∀ t, ¬ Gathered (e.pos t)) : ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, st⟩ :=
  fun hs => not_gathers_of_forall h (hs.2 e)

/-- The relabelling of a word `v` by the coordinate permutation `σ`, xor-shifted from `y` to `y'`: coordinate `l` is `y' l` xor `y (σ.symm l)` xor `v (σ.symm l)`. It is the change of coordinates used to transport an execution between two bases of the hypercube. --/
def gM {d : ℕ} (y y' : Wd d) (σ : Equiv.Perm (Fin d)) (v : Wd d) : Wd d :=
  fun l => xor (y' l) (xor (y (σ.symm l)) (v (σ.symm l)))

/-- The relabelling `gM y y' σ` is injective: if it sends `v` and `w` to the same word, then `v = w`. --/
private theorem gM_inj {d : ℕ} (y y' : Wd d) (σ : Equiv.Perm (Fin d)) {v w : Wd d}
    (h : gM y y' σ v = gM y y' σ w) : v = w := by
  funext m
  have hm := congrFun h (σ m)
  simp only [gM, Equiv.symm_apply_apply] at hm
  exact Bool.xor_right_inj.mp (Bool.xor_right_inj.mp hm)

/-- `hframe` commutes with the relabelling `gM y y' σ`: framing `gM y y' σ p` by `σ` at the word `z` gives `gM y y' σ` applied to framing `p` by the identity frame at `z`. --/
private theorem hframe_gM {d : ℕ} (y y' : Wd d) (σ : Equiv.Perm (Fin d)) (p z : Wd d) :
    hframe (gM y y' σ p) σ z = gM y y' σ (hframe p 1 z) := by
  funext l
  change xor (xor (y' l) (xor (y (σ.symm l)) (p (σ.symm l)))) (z (σ.symm l)) =
    xor (y' l) (xor (y (σ.symm l)) (xor (p (σ.symm l)) (z (σ.symm l))))
  cases y' l <;> cases y (σ.symm l) <;> cases p (σ.symm l) <;> cases z (σ.symm l) <;> rfl

/-- Views are preserved by the relabelling `gM y y' σ`: if the set of occupied nodes of `c'` is exactly the `gM y y' σ`-image of the occupied nodes of `c`, then the no-multiplicity view of `gM y y' σ p` under frame `σ` equals the view of `p` under the identity frame. --/
private theorem view_gM {d k k' : ℕ} (y y' : Wd d) (σ : Equiv.Perm (Fin d))
    (c : Fin k → Wd d) (c' : Fin k' → Wd d) (p : Wd d)
    (h : ∀ w, (∃ r, c' r = w) ↔ (∃ r, gM y y' σ (c r) = w)) :
    hview .none c' (gM y y' σ p) σ = hview .none c p 1 := by
  funext z
  rw [hviewN, hviewN, hframe_gM]
  refine if_congr ?_ rfl rfl
  rw [h]
  exact ⟨fun ⟨r, hr⟩ => ⟨r, gM_inj y y' σ hr⟩, fun ⟨r, hr⟩ => ⟨r, by rw [hr]⟩⟩

/-- Destinations commute with the relabelling `gM y y' σ`: moving from `gM y y' σ p` under frame `σ` by the answer `m` gives `gM y y' σ` applied to moving from `p` under the identity frame by `m` (staying put for `m = none`, flipping the appropriate coordinate for `m = some j`). --/
private theorem hdest_gM {d : ℕ} (y y' : Wd d) (σ : Equiv.Perm (Fin d)) (p : Wd d)
    (m : Option (Fin d)) :
    hdest (gM y y' σ p) σ m = gM y y' σ (hdest p 1 m) := by
  cases m with
  | none => rfl
  | some j => exact hframe_gM y y' σ p (unitW j)

/-- Under the identity frame, answering `some j` moves from `p` to `flipR p j`: the word `p` with coordinate `j` flipped. No hypothesis is needed; the equality is definitional. --/
private theorem hdest_one {d : ℕ} (p : Wd d) (j : Fin d) : hdest p 1 (some j) = flipR p j := by
  funext l; rfl

/-! ## 2. Three-robot rotating placements and five-coordinate permutations -/

/-- The residue of `n` modulo `3`, as an element of `Fin 3`: the cyclic index used to rotate the three placements of `place3` as `n` increases. --/
abbrev i3 (n : ℕ) : Fin 3 := ⟨n % 3, Nat.mod_lt _ (by decide)⟩

/-- Consecutive indices differ: `i3 n` is not `i3 (n + 1)`, since their residues modulo `3` differ by one. --/
private theorem i3_ne1 (n : ℕ) : i3 n ≠ i3 (n + 1) := by
  intro h; have := congrArg Fin.val h; simp at this; omega

/-- Indices two apart differ: `i3 n` is not `i3 (n + 2)`, since their residues modulo `3` differ by two. --/
private theorem i3_ne2 (n : ℕ) : i3 n ≠ i3 (n + 2) := by
  intro h; have := congrArg Fin.val h; simp at this; omega

/-- The second and third rotated indices differ: `i3 (n + 1)` is not `i3 (n + 2)`, since their residues modulo `3` differ by one. --/
private theorem i3_ne12 (n : ℕ) : i3 (n + 1) ≠ i3 (n + 2) := by
  intro h; have := congrArg Fin.val h; simp at this; omega

/-- Every robot `r : Fin 3` is one of the three rotated indices: `r = i3 n`, or `r = i3 (n + 1)`, or `r = i3 (n + 2)`, according to `r.val` modulo `3`. There are no hypotheses beyond `r` and `n`. --/
private theorem i3_cases (n : ℕ) (r : Fin 3) :
    r = i3 n ∨ r = i3 (n + 1) ∨ r = i3 (n + 2) := by
  have hr : r.val = n % 3 ∨ r.val = (n + 1) % 3 ∨ r.val = (n + 2) % 3 := by omega
  rcases hr with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

/-- The three-robot placement at stage `n`: robot `r` stands at `u0` if `r = i3 n`, at `u1` if `r = i3 (n + 1)`, and at `u2` otherwise (which, by `i3_cases`, means `r = i3 (n + 2)`). --/
def place3 {d : ℕ} (n : ℕ) (u0 u1 u2 : Wd d) (r : Fin 3) : Wd d :=
  if r = i3 n then u0 else if r = i3 (n + 1) then u1 else u2

/-- At the first rotated index, `place3` takes its first word: `place3 n u0 u1 u2 (i3 n) = u0`, by the first branch of the definition. --/
private theorem place3_0 {d : ℕ} (n : ℕ) (u0 u1 u2 : Wd d) :
    place3 n u0 u1 u2 (i3 n) = u0 := by
  simp [place3]

/-- At the second rotated index, `place3` takes its second word: `place3 n u0 u1 u2 (i3 (n + 1)) = u1`. The first branch does not apply, since `i3 (n + 1) ≠ i3 n` by `i3_ne1`. --/
private theorem place3_1 {d : ℕ} (n : ℕ) (u0 u1 u2 : Wd d) :
    place3 n u0 u1 u2 (i3 (n + 1)) = u1 := by
  simp [place3, (i3_ne1 n).symm]

/-- At the third rotated index, `place3` takes its third word: `place3 n u0 u1 u2 (i3 (n + 2)) = u2`. Neither earlier branch applies, since `i3 (n + 2)` differs from `i3 n` by `i3_ne2` and from `i3 (n + 1)` by `i3_ne12`. --/
private theorem place3_2 {d : ℕ} (n : ℕ) (u0 u1 u2 : Wd d) :
    place3 n u0 u1 u2 (i3 (n + 2)) = u2 := by
  simp [place3, (i3_ne2 n).symm, (i3_ne12 n).symm]

/-- Updating the placement `place3 n u0 u1 u2` at the first rotated index `i3 n` to the new word `u0'` rotates the placement: the result is `place3 (n + 1) u1 u2 u0'`, so `u1` and `u2` move one slot earlier and `u0'` takes the last slot. --/
private theorem place3_update0 {d : ℕ} (n : ℕ) (u0 u1 u2 u0' : Wd d) :
    Function.update (place3 n u0 u1 u2) (i3 n) u0' = place3 (n + 1) u1 u2 u0' := by
  funext r
  rcases i3_cases n r with rfl | rfl | rfl
  · rw [Function.update_self,
      show i3 n = i3 (n + 1 + 2) from by apply Fin.ext; simp; omega, place3_2]
  · rw [Function.update_of_ne (i3_ne1 n).symm, place3_1, place3_0]
  · rw [Function.update_of_ne (i3_ne2 n).symm, place3_2,
      show i3 (n + 2) = i3 (n + 1 + 1) from rfl, place3_1]

/-- At stage `0` the rotated indices are `0`, `1` and `2` in order, so `place3 0 u0 u1 u2` is the vector literal `![u0, u1, u2]`. --/
private theorem place3_zero_eq {d : ℕ} (u0 u1 u2 : Wd d) :
    place3 0 u0 u1 u2 = ![u0, u1, u2] := by
  funext r; fin_cases r <;> rfl

/-- The five distinguished coordinates `a, b, e, f, r` as a function `Fin 5 → Fin d`, in the order `![a, b, e, f, r]`. The entries correspond to mask weights `1, 2, 4, 8, 16` respectively. -/
def dir5 {d : ℕ} (a b e f r : Fin d) : Fin 5 → Fin d := ![a, b, e, f, r]

/-- If the five coordinates `a, b, e, f, r` are pairwise distinct — `a ≠ b`, `e ≠ a`, `e ≠ b`, `f ≠ a`, `f ≠ b`, `f ≠ e`, `r ≠ a`, `r ≠ b`, `r ≠ e` and `r ≠ f` — then `dir5 a b e f r` is injective, so distinct indices of `Fin 5` name distinct coordinates. -/
private theorem dir5_inj {d : ℕ} {a b e f r : Fin d}
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hfa : f ≠ a) (hfb : f ≠ b) (hfe : f ≠ e)
    (hra : r ≠ a) (hrb : r ≠ b) (hre : r ≠ e) (hrf : r ≠ f) :
    Function.Injective (dir5 a b e f r) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [dir5] at hij ⊢ <;>
    first
    | exact hab hij | exact hab hij.symm
    | exact hea hij | exact hea hij.symm
    | exact heb hij | exact heb hij.symm
    | exact hfa hij | exact hfa hij.symm
    | exact hfb hij | exact hfb hij.symm
    | exact hfe hij | exact hfe hij.symm
    | exact hra hij | exact hra hij.symm
    | exact hrb hij | exact hrb hij.symm
    | exact hre hij | exact hre hij.symm
    | exact hrf hij | exact hrf hij.symm

/-- The three-robot start `![y, flipR y a, flipR y b]` is a `P3`: every entry is one of `y`, `flipR y a` and `flipR y b`, and each of those three words occurs at some index. No distinctness hypothesis on `a` and `b` is assumed; the conclusion is only membership and occurrence. -/
private theorem p3_start_ok {d : ℕ} (y : Wd d) (a b : Fin d) :
    (∀ j : Fin 3, (![y, flipR y a, flipR y b] : Fin 3 → Wd d) j = flipR y a ∨
        (![y, flipR y a, flipR y b] : Fin 3 → Wd d) j = y ∨
        (![y, flipR y a, flipR y b] : Fin 3 → Wd d) j = flipR y b) ∧
      (∃ j : Fin 3, (![y, flipR y a, flipR y b] : Fin 3 → Wd d) j = flipR y a) ∧
      (∃ j : Fin 3, (![y, flipR y a, flipR y b] : Fin 3 → Wd d) j = y) ∧
      (∃ j : Fin 3, (![y, flipR y a, flipR y b] : Fin 3 → Wd d) j = flipR y b) := by
  refine ⟨fun j => ?_, ⟨1, rfl⟩, ⟨0, rfl⟩, ⟨2, rfl⟩⟩
  fin_cases j
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr rfl)


/-! A table lists robots in activation order, so each transition rotates the
three entries and moves the first entry to the last slot. The final row may
return to an earlier row by a translation and a coordinate permutation.
The mask bits for coordinates `a, b, e, f, r` have weights `1, 2, 4, 8, 16`.
For example, `9` encodes the word obtained by flipping `a` and `f`. -/

/-- A mask over the five distinguished coordinates: a function `Fin 5 → Bool`, whose `i`-th entry says whether the coordinate named by the `i`-th entry of a `dir5` list is flipped. -/
abbrev Mask := Fin 5 → Bool

/-- The mask of the natural number `n`: its `i`-th entry is `n.testBit i.val`, so coordinate `i` is set exactly when the `i`-th binary bit of `n` is `1`. Thus `1, 2, 4, 8, 16` name the single coordinates `a, b, e, f, r`, and e.g. `9` sets `a` and `f`. -/
def bits (n : ℕ) : Mask := fun i => n.testBit i.val

/-- Whether coordinate `l` is flipped by mask `m` under the distinguished-coordinate list `D`: `true` exactly when some index `i` has `D i = l` and `m i = true`. Coordinates outside the range of `D` are never flipped. -/
def bitAt {d : ℕ} (D : Fin 5 → Fin d) (m : Mask) (l : Fin d) : Bool :=
  decide (∃ i, D i = l ∧ m i = true)

/-- The word obtained from `y` by flipping exactly the coordinates `l` with `bitAt D m l = true`: coordinate `l` is `xor (y l) (bitAt D m l)`. The mask `m` is read through the distinguished-coordinate list `D`. -/
def render {d : ℕ} (D : Fin 5 → Fin d) (y : Wd d) (m : Mask) : Wd d :=
  fun l => xor (y l) (bitAt D m l)

/-- If `D` is injective, then at a coordinate in the range of `D`, `bitAt D m (D i) = m i`: injectivity rules out any other index `j ≠ i` with `D j = D i` supplying a differing mask bit. -/
private theorem bitAt_image {d : ℕ} {D : Fin 5 → Fin d} (hD : Function.Injective D)
    (m : Mask) (i : Fin 5) : bitAt D m (D i) = m i := by
  cases hm : m i <;> simp [bitAt, hD.eq_iff, hm]

/-- If `D` is injective, then `render D y` is injective as a function of the mask `m`: two masks rendering to the same word agree at every coordinate `D i` by `bitAt_image`, hence are equal. -/
private theorem render_inj {d : ℕ} {D : Fin 5 → Fin d} (hD : Function.Injective D) (y : Wd d) :
    Function.Injective (render D y) := by
  intro v w h
  funext i
  have hi := congrFun h (D i)
  simpa [render, bitAt_image hD] using hi

/-- The mask obtained from `m` by toggling the bit at `i` exactly when `opt = some i`. For `opt = none` the mask is unchanged; for `opt = some j` only bit `j` flips. -/
def maskMove (m : Mask) (opt : Option (Fin 5)) : Mask :=
  fun i => xor (m i) (decide (opt = some i))

/-- If `D` is injective, moving the mask by `opt` and then rendering equals rendering first and then moving under the identity frame by `opt.map D`: `render D y (maskMove m opt) = hdest (render D y m) 1 (opt.map D)`. Thus `some j` flips coordinate `D j`, and `none` stays put. -/
private theorem render_dest {d : ℕ} {D : Fin 5 → Fin d} (hD : Function.Injective D)
    (y : Wd d) (m : Mask) (opt : Option (Fin 5)) :
    render D y (maskMove m opt) = hdest (render D y m) 1 (opt.map D) := by
  funext l
  by_cases hl : l ∈ Set.range D
  · obtain ⟨i, rfl⟩ := hl
    cases opt with
    | none => simp [render, bitAt_image hD, maskMove, hdest]
    | some j =>
      simp only [Option.map_some, hdest_one, render, flipR, bitAt_image hD, maskMove, hD.eq_iff,
        Option.some.injEq]
      by_cases hij : i = j
      · subst j
        simp
      · simp [hij, Ne.symm hij]
  · have hz (v : Mask) : bitAt D v l = false := by
      simp [bitAt, show ¬ ∃ i, D i = l ∧ v i = true from fun ⟨i, hi, _⟩ => hl ⟨i, hi⟩]
    cases opt with
    | none => simp [render, hz, hdest]
    | some j =>
      simp [hdest_one, flipR, render, hz, show l ≠ D j from fun h => hl ⟨j, h.symm⟩]

/-- The zero mask `bits 0` flips no coordinate, so `render D y (bits 0) = y`. No hypothesis on `D` or `y` is needed. -/
private theorem render_zero {d : ℕ} (D : Fin 5 → Fin d) (y : Wd d) :
    render D y (bits 0) = y := by
  funext l
  simp [render, bitAt, bits]

/-- The mask `m` transported by the coordinate permutation `π` and then xor-shifted by `s`: at coordinate `i` the result is `xor (s i) (m (π.symm i))`, so the bit of `m` at `π.symm i` is moved to `i` before the shift `s` is applied. -/
def maskMap (π : Equiv.Perm (Fin 5)) (s m : Mask) : Mask :=
  fun i => xor (s i) (m (π.symm i))

/-- Rendering commutes with relabelling a mask. Under `hD : Function.Injective D` and `hτ : ∀ i, τ (D i) = D (π i)`, which aligns the permutation `τ` on the ambient coordinates with `π` on the distinguished coordinates, rendering `maskMap π s m` from `y'` through `σ ∘ D` equals relabelling, by `gM y (render (σ ∘ D) y' s) (σ * τ)`, the word obtained by rendering `m` from `y` through `D`. -/
private theorem render_map {d : ℕ} {D : Fin 5 → Fin d} (hD : Function.Injective D)
    (y y' : Wd d) (σ : Equiv.Perm (Fin d)) (π : Equiv.Perm (Fin 5))
    (s m : Mask) (τ : Equiv.Perm (Fin d)) (hτ : ∀ i, τ (D i) = D (π i)) :
    render (σ ∘ D) y' (maskMap π s m) =
      gM y (render (σ ∘ D) y' s) (σ * τ) (render D y m) := by
  funext l
  have hσ : Function.Injective (σ ∘ D) := σ.injective.comp hD
  have hmul (i : Fin d) : (σ * τ).symm i = τ.symm (σ.symm i) := by
    change (σ * τ)⁻¹ i = τ⁻¹ (σ⁻¹ i)
    rw [mul_inv_rev]
    rfl
  by_cases hl : l ∈ Set.range (σ ∘ D)
  · obtain ⟨i, rfl⟩ := hl
    have hi : (σ * τ).symm ((σ ∘ D) i) = D (π.symm i) := by
      rw [hmul]
      change τ.symm (σ.symm (σ (D i))) = _
      rw [Equiv.symm_apply_apply, ← Equiv.apply_eq_iff_eq τ, Equiv.apply_symm_apply, hτ,
        Equiv.apply_symm_apply]
    simp only [gM, render, bitAt_image hσ, hi, bitAt_image hD, maskMap]
    cases y' ((σ ∘ D) i) <;> cases s i <;> cases y (D (π.symm i)) <;>
      cases m (π.symm i) <;> rfl
  · have hz (v : Mask) : bitAt (σ ∘ D) v l = false := by
      exact decide_eq_false (show ¬ ∃ i, (σ ∘ D) i = l ∧ v i = true from
        fun ⟨i, hi, _⟩ => hl ⟨i, hi⟩)
    have hz' : bitAt D m ((σ * τ).symm l) = false := by
      have h : ¬ ∃ i, D i = (σ * τ).symm l ∧ m i = true := by
        rintro ⟨i, hi, _⟩
        apply hl
        refine ⟨π i, ?_⟩
        rw [← (σ * τ).apply_symm_apply l, ← hi]
        change σ (D (π i)) = σ (τ (D i))
        rw [hτ]
      simp [bitAt, h]
    simp [gM, render, hz, hz']

/-- One recorded response in a table: `view` gives the three masks seen by the robots, `active` gives the mask of the active robot, and `answer` is the rule's answer, `none` for staying or `some` for a coordinate flip. -/
structure Response where
  view : Fin 3 → Mask
  active : Mask
  answer : Option (Fin 5)

/-- One row of a table: `state` gives the three robots' masks, `response` indexes the response table, `frame` is the coordinate permutation applied to the row (default `1`), and `shift` is the xor-shift applied to the row (default `bits 0`). -/
structure Phase where
  state : Fin 3 → Mask
  response : Fin 6
  frame : Equiv.Perm (Fin 5) := 1
  shift : Mask := bits 0

/-- The six views at the initial centre, the first and second leaves, then at w, p and v. -/
def responses (p v : Option (Fin 5)) : Fin 6 → Response :=
  ![⟨![bits 1, bits 0, bits 2], bits 0, some 2⟩,
    ⟨![bits 1, bits 2, bits 4], bits 1, some 3⟩,
    ⟨![bits 9, bits 2, bits 4], bits 2, some 4⟩,
    ⟨![bits 4, bits 9, bits 18], bits 4, none⟩,
    ⟨![bits 4, bits 9, bits 18], bits 9, p⟩,
    ⟨![bits 9, bits 2, bits 4], bits 9, v⟩]

/-- The successor of `i` in a table of length `n`: `⟨i.val + 1, _⟩` when `i.val + 1 < n`, and the loop target `loop` when `i` is the last index. -/
def nextPhase {n : ℕ} (loop : Fin n) (i : Fin n) : Fin n :=
  if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else loop

/-- Whether `row` can be followed by `row'` under the transition `(π, s)`. With `rule := resp row.response`, `M := maskMap row.frame row.shift` and `N := maskMap π s`, this requires that `M` transports the views of `rule` onto exactly the states of `row` and conversely, that `row.state 0 = M rule.active`, that `row.state 1 = N (row'.state 0)` and `row.state 2 = N (row'.state 1)`, that moving the active mask by `rule.answer` gives `N (row'.state 2)`, and that `row.state 0` differs from `row.state j` for some `j`. -/
abbrev checkPhase (resp : Fin 6 → Response) (row row' : Phase)
    (π : Equiv.Perm (Fin 5)) (s : Mask) : Prop :=
  let rule := resp row.response
  let M := maskMap row.frame row.shift
  let N := maskMap π s
  (∀ j, ∃ k, row.state j = M (rule.view k)) ∧
  (∀ k, ∃ j, row.state j = M (rule.view k)) ∧
  row.state 0 = M rule.active ∧
  row.state 1 = N (row'.state 0) ∧
  row.state 2 = N (row'.state 1) ∧
  M (maskMove rule.active rule.answer) = N (row'.state 2) ∧
  ∃ j, row.state 0 ≠ row.state j

/-- The phase with state `![bits p, bits q, bits r]`, response index `resp`, coordinate permutation `frame` (default `1`) and xor-shift `bits shift` (default `bits 0` from `shift := 0`). -/
def row (p q r : ℕ) (resp : Fin 6) (frame : Equiv.Perm (Fin 5) := 1)
    (shift : ℕ := 0) : Phase :=
  ⟨![bits p, bits q, bits r], resp, frame, bits shift⟩

/-- The permutation swapping coordinates `0` and `1` and coordinates `3` and `4`, as the product `Equiv.swap 0 1 * Equiv.swap 3 4`. -/
def swapArms : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 3 4

/-- The permutation `Equiv.swap 0 1 * (Equiv.swap 2 4 * Equiv.swap 3 4)`, swapping `0` with `1`, `2` with `4` and `3` with `4`. -/
def armTwist : Equiv.Perm (Fin 5) :=
  Equiv.swap 0 1 * (Equiv.swap 2 4 * Equiv.swap 3 4)

/-- The permutation `(Equiv.swap 0 1 * Equiv.swap 1 2) * Equiv.swap 3 4`, a three-cycle on coordinates `0, 1, 2` together with the swap of `3` and `4`. -/
def stayTwist : Equiv.Perm (Fin 5) :=
  (Equiv.swap 0 1 * Equiv.swap 1 2) * Equiv.swap 3 4

/-- The permutation `Equiv.swap 0 2 * Equiv.swap 1 2`, a three-cycle on coordinates `0, 1, 2`. -/
def backTwist : Equiv.Perm (Fin 5) :=
  Equiv.swap 0 2 * Equiv.swap 1 2

/-- The return frame: `Equiv.swap 0 3` when `flipA` is true, and the identity permutation `1` when `flipA` is false. -/
def returnFrame (flipA : Bool) : Equiv.Perm (Fin 5) :=
  if flipA then Equiv.swap 0 3 else 1

def armFrame (flipFar : Bool) : Equiv.Perm (Fin 5) :=
  if flipFar then Equiv.swap 1 4 else 1

def stayRows : Fin 6 → Phase :=
  ![row 0 1 2 0, row 1 2 4 1, row 2 4 9 2, row 4 9 18 3,
    row 9 18 4 4, row 18 4 9 4 swapArms]

def armRows (flipFar : Bool) : Fin 6 → Phase :=
  ![row 0 1 2 0, row 1 2 4 1, row 2 4 9 2, row 4 9 18 3,
    row 9 18 4 4 (armFrame flipFar), row 18 4 11 3 armTwist 2]

def returnStayRows (flipA : Bool) : Fin 9 → Phase :=
  ![row 0 1 2 0, row 1 2 4 1, row 2 4 9 2, row 4 9 18 3,
    row 9 18 4 4 (returnFrame flipA), row 18 4 1 5 swapArms,
    row 4 1 18 2 stayTwist, row 1 18 12 3 (Equiv.swap 0 2),
    row 18 12 1 4 (stayTwist * returnFrame flipA)]

def returnBackRows (flipP flipV : Bool) : Fin 6 → Phase :=
  ![row 0 1 2 0, row 1 2 4 1, row 2 4 9 2, row 4 9 18 3,
    row 9 18 4 4 (returnFrame flipP), row 18 4 1 5 (swapArms * returnFrame flipV)]

def lastPerm {n : ℕ} (twist : Equiv.Perm (Fin 5)) (i : Fin n) :
    Equiv.Perm (Fin 5) := if i.val + 1 < n then 1 else twist

def lastShift {n : ℕ} (s : Mask) (i : Fin n) : Mask :=
  if i.val + 1 < n then bits 0 else s

def checkTable {n : ℕ} (resp : Fin 6 → Response) (rows : Fin n → Phase)
    (loop : Fin n) (twist : Equiv.Perm (Fin 5)) (s : Mask) : Prop :=
  ∀ i, checkPhase resp (rows i) (rows (nextPhase loop i)) (lastPerm twist i) (lastShift s i)

private theorem checkStay : checkTable (responses none none) stayRows 3 1 (bits 0) := by
  intro i
  fin_cases i <;> decide

private theorem checkArm (flipFar : Bool) :
    checkTable (responses (some (if flipFar then 4 else 1)) none) (armRows flipFar) 4 armTwist (bits 2) := by
  intro i
  cases flipFar <;> fin_cases i <;> decide

private theorem checkReturnStay (flipA : Bool) :
    checkTable (responses (some (if flipA then 0 else 3)) none) (returnStayRows flipA) 5 stayTwist (bits 0) := by
  intro i
  cases flipA <;> fin_cases i <;> decide

private theorem checkReturnBack (flipP flipV : Bool) :
    checkTable (responses (some (if flipP then 0 else 3)) (some (if flipV then 0 else 3)))
      (returnBackRows flipP flipV) 1 backTwist (bits 0) := by
  intro i
  cases flipP <;> cases flipV <;> fin_cases i <;> decide

open Classical in
noncomputable def liftFrame {d : ℕ} {D : Fin 5 → Fin d}
    (hD : Function.Injective D) (π : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin d) :=
  π.extendDomain (Equiv.ofInjective D hD)

private theorem liftFrame_apply {d : ℕ} {D : Fin 5 → Fin d}
    (hD : Function.Injective D) (π : Equiv.Perm (Fin 5)) (i : Fin 5) :
    liftFrame hD π (D i) = D (π i) :=
  Equiv.Perm.extendDomain_apply_image π (Equiv.ofInjective D hD) i

private theorem rendered_move {d : ℕ} {D : Fin 5 → Fin d} (hD : Function.Injective D)
    (u : HRule) (y o : Wd d) (σ : Equiv.Perm (Fin d))
    (c : Fin 3 → Mask) (rule : Response) (π : Equiv.Perm (Fin 5)) (s : Mask)
    (h₁ : ∀ j, ∃ k, c j = maskMap π s (rule.view k))
    (h₂ : ∀ k, ∃ j, c j = maskMap π s (rule.view k))
    (ha : c 0 = maskMap π s rule.active)
    (hm : u.move d (hview .none (fun j => render D y (rule.view j))
      (render D y rule.active) 1) = rule.answer.map D) (n : ℕ) :
    let R := render (σ ∘ D) o
    let F := σ * liftFrame hD π
    let pos := place3 n (R (c 0)) (R (c 1)) (R (c 2))
    hdest (pos (i3 n)) F (u.move d (hview .none pos (pos (i3 n)) F)) =
      R (maskMap π s (maskMove rule.active rule.answer)) := by
  let R := render (σ ∘ D) o
  let F := σ * liftFrame hD π
  let origin := R s
  let pos := place3 n (R (c 0)) (R (c 1)) (R (c 2))
  have hmap (m : Mask) : R (maskMap π s m) = gM y origin F (render D y m) :=
    render_map hD y o σ π s m (liftFrame hD π) (liftFrame_apply hD π)
  have active : pos (i3 n) = gM y origin F (render D y rule.active) := by
    change place3 n _ _ _ (i3 n) = _
    rw [place3_0, ha, hmap]
  have occ (w : Wd d) : (∃ j, pos j = w) ↔ (∃ j, gM y origin F (render D y (rule.view j)) = w) := by
    have occ' : (∃ j, pos j = w) ↔ (∃ j, R (c j) = w) := by
      constructor
      · rintro ⟨j, hj⟩
        rcases i3_cases n j with rfl | rfl | rfl
        · exact ⟨0, (place3_0 n _ _ _).symm.trans hj⟩
        · exact ⟨1, (place3_1 n _ _ _).symm.trans hj⟩
        · exact ⟨2, (place3_2 n _ _ _).symm.trans hj⟩
      · rintro ⟨j, hj⟩
        fin_cases j
        · exact ⟨i3 n, (place3_0 n _ _ _).trans hj⟩
        · exact ⟨i3 (n + 1), (place3_1 n _ _ _).trans hj⟩
        · exact ⟨i3 (n + 2), (place3_2 n _ _ _).trans hj⟩
    rw [occ']
    constructor
    · rintro ⟨j, hj⟩
      obtain ⟨k, hk⟩ := h₁ j
      exact ⟨k, by rw [← hmap, ← hk, hj]⟩
    · rintro ⟨k, hk⟩
      obtain ⟨j, hj⟩ := h₂ k
      exact ⟨j, by rw [hj, hmap, hk]⟩
  change hdest (pos (i3 n)) F (u.move d (hview .none pos (pos (i3 n)) F)) = _
  rw [active, view_gM y origin F _ pos _ occ, hm, hdest_gM, ← render_dest hD]
  exact (hmap _).symm

structure TraceState (d n : ℕ) where
  index : Fin n
  origin : Wd d
  perm : Equiv.Perm (Fin d)

noncomputable def traceIter {d n : ℕ} {D : Fin 5 → Fin d} (hD : Function.Injective D)
    (first loop : Fin n) (y : Wd d) (twist : Equiv.Perm (Fin 5)) (s : Mask) :
    ℕ → TraceState d n
  | 0 => ⟨first, y, 1⟩
  | t + 1 =>
    let st := traceIter hD first loop y twist s t
    ⟨nextPhase loop st.index,
      render (st.perm ∘ D) st.origin (lastShift s st.index),
      st.perm * liftFrame hD (lastPerm twist st.index)⟩

private theorem table_run (u : HRule) {d n : ℕ} (hd : 1 ≤ d)
    {D : Fin 5 → Fin d} (hD : Function.Injective D) (y : Wd d) (start : Fin 3 → Wd d)
    (resp : Fin 6 → Response) (rows : Fin n → Phase) (first loop : Fin n)
    (twist : Equiv.Perm (Fin 5)) (s : Mask)
    (htable : checkTable resp rows loop twist s)
    (hstart : (fun j => render D y ((rows first).state j)) = start)
    (hresp : ∀ i, u.move d (hview .none (fun j => render D y ((resp (rows i).response).view j))
      (render D y (resp (rows i).response).active) 1) = (resp (rows i).response).answer.map D) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, start⟩ := by
  let iter := traceIter hD first loop y twist s
  let paint (t : ℕ) (j : Fin 3) :=
    render ((iter t).perm ∘ D) (iter t).origin ((rows (iter t).index).state j)
  let pos (t : ℕ) := place3 t (paint t 0) (paint t 1) (paint t 2)
  let F (t : ℕ) (_ : Fin 3) := (iter t).perm * liftFrame hD (rows (iter t).index).frame
  have h0 : pos 0 = start := by
    rw [show pos 0 = ![paint 0 0, paint 0 1, paint 0 2] from place3_zero_eq _ _ _, ← hstart]
    funext j
    fin_cases j <;> rfl
  refine not_solves_of (mkExec hd (by decide) start u pos F h0 ?_) ?_
  · intro t
    let st := iter t
    let row := rows st.index
    let row' := rows (nextPhase loop st.index)
    let R := render (st.perm ∘ D) st.origin
    let π := lastPerm twist st.index
    let sh := lastShift s st.index
    let resp' := resp row.response
    obtain ⟨h₁, h₂, ha, h01, h12, hmove, _⟩ := htable st.index
    change row.state 1 = maskMap π sh (row'.state 0) at h01
    change row.state 2 = maskMap π sh (row'.state 1) at h12
    change maskMap row.frame row.shift (maskMove resp'.active resp'.answer) =
      maskMap π sh (row'.state 2) at hmove
    have hnext (j : Fin 3) : paint (t + 1) j = R (maskMap π sh (row'.state j)) := by
      change render ((st.perm * liftFrame hD π) ∘ D) (R sh) (row'.state j) = _
      have hD' : ((st.perm * liftFrame hD π) ∘ D) = ((st.perm ∘ D) ∘ π) := by
        funext i
        change st.perm (liftFrame hD π (D i)) = st.perm (D (π i))
        rw [liftFrame_apply]
      rw [hD']
      funext l
      have hinj : Function.Injective (st.perm ∘ D) := st.perm.injective.comp hD
      by_cases hl : l ∈ Set.range (st.perm ∘ D)
      · obtain ⟨i, rfl⟩ := hl
        have hb : bitAt ((st.perm ∘ D) ∘ π) (row'.state j) ((st.perm ∘ D) i) =
            row'.state j (π.symm i) := by
          rw [← π.apply_symm_apply i] at *
          simpa only [Function.comp_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply] using
            bitAt_image (hinj.comp π.injective) (row'.state j) (π.symm i)
        simp only [R, render, hb, bitAt_image hinj, maskMap]
        cases st.origin ((st.perm ∘ D) i) <;> cases sh i <;> cases row'.state j (π.symm i) <;> rfl
      · have hz (m : Mask) : bitAt (st.perm ∘ D) m l = false := by
          exact decide_eq_false (show ¬ ∃ i, (st.perm ∘ D) i = l ∧ m i = true from
            fun ⟨i, hi, _⟩ => hl ⟨i, hi⟩)
        have hz' : bitAt ((st.perm ∘ D) ∘ π) (row'.state j) l = false := by
          exact decide_eq_false (show ¬ ∃ i, (st.perm ∘ D) (π i) = l ∧ row'.state j i = true from
            fun ⟨i, hi, _⟩ => hl ⟨π i, hi⟩)
        simp [R, render, hz, hz']
    have hstep := rendered_move hD u y st.origin st.perm row.state resp' row.frame row.shift
      h₁ h₂ ha (hresp st.index) t
    change pos (t + 1) = Function.update (pos t) (i3 t)
      (hdest (pos t (i3 t)) (F t (i3 t))
        (u.move d (hview .none (pos t) (pos t (i3 t)) (F t (i3 t)))))
    rw [hstep, place3_update0]
    change place3 (t + 1) (paint (t + 1) 0) (paint (t + 1) 1) (paint (t + 1) 2) =
      place3 (t + 1) (R (row.state 1)) (R (row.state 2)) (R _)
    rw [hnext, hnext, hnext, h01, h12, hmove]
  · intro t hG
    let st := iter t
    let row := rows st.index
    obtain ⟨j, hj⟩ := (htable st.index).2.2.2.2.2.2
    have hinj : Function.Injective (render (st.perm ∘ D) st.origin) :=
      render_inj (st.perm.injective.comp hD) st.origin
    have hpaint : paint t 0 ≠ paint t j := fun h => hj (hinj h)
    have h (j : Fin 3) : paint t 0 = paint t j := by
      fin_cases j
      · rfl
      · exact (place3_0 t _ _ _).symm.trans ((hG (i3 t) (i3 (t + 1))).trans (place3_1 t _ _ _))
      · exact (place3_0 t _ _ _).symm.trans ((hG (i3 t) (i3 (t + 2))).trans (place3_2 t _ _ _))
    exact hpaint (h j)

/-- A bad P3 start when the post-prefix robot at w answers stay. -/

theorem path3_bad_clawStay_qLeaf_rOut_wstay_direct (u : HRule) {d : ℕ} (hd : 1 ≤ d) (y : Fin d → Bool) (a b e : Fin d)
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = none)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b) (hfe : f ≠ e)
    (hL : u.move d (hview .none ![flipR y a, flipR y b, flipR y e] (flipR y a) 1) = some f)
    (hK : u.move d (hview .none ![flipR y a, y, flipR y b, flipR y e] (flipR y a) 1) = none)
    (h : Fin d) (hh : h = a ∨ h = b ∨ h = e)
    (hQ : u.move d (hview .none ![y, flipR y a, flipR y b, flipR y e] y 1) = some h)
    (r : Fin d) (hra : r ≠ a) (hrb : r ≠ b) (hre : r ≠ e) (hrf : r ≠ f)
    (hR : u.move d (hview .none ![flipR (flipR y a) f, flipR y b, flipR y e] (flipR y b) 1) = some r)
    (hW : u.move d (hview .none ![flipR y e, flipR (flipR y a) f, flipR (flipR y b) r] (flipR y e) 1) = none)
    (hEasy : u.move d (hview .none ![flipR y e, flipR (flipR y a) f, flipR (flipR y b) r] (flipR (flipR y a) f) 1) = none ∨
      (∃ s, (s = b ∨ s = r) ∧ u.move d (hview .none ![flipR y e, flipR (flipR y a) f, flipR (flipR y b) r] (flipR (flipR y a) f) 1) = some s) ∨
      ∃ s, (s = a ∨ s = f) ∧ u.move d (hview .none ![flipR y e, flipR (flipR y a) f, flipR (flipR y b) r] (flipR (flipR y a) f) 1) = some s ∧
        (u.move d (hview .none ![flipR (flipR y a) f, flipR y b, flipR y e] (flipR (flipR y a) f) 1) = none ∨ ∃ t, (t = a ∨ t = f) ∧ u.move d (hview .none ![flipR (flipR y a) f, flipR y b, flipR y e] (flipR (flipR y a) f) 1) = some t)) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  let D := dir5 a b e f r
  have hD : Function.Injective D := dir5_inj hab hea heb hfa hfb hfe hra hrb hre hrf
  let R := render D y
  have r0 : R (bits 0) = y := render_zero D y
  have toggle (v w : ℕ) (i : Fin 5) (hb : maskMove (bits v) (some i) = bits w) :
      R (bits w) = flipR (R (bits v)) (D i) := by
    rw [← hb]
    exact (render_dest hD y (bits v) (some i)).trans (hdest_one _ _)
  have r1 : R (bits 1) = flipR y a := by
    rw [toggle 0 1 0 (by decide), r0]
    rfl
  have r2 : R (bits 2) = flipR y b := by
    rw [toggle 0 2 1 (by decide), r0]
    rfl
  have r4 : R (bits 4) = flipR y e := by
    rw [toggle 0 4 2 (by decide), r0]
    rfl
  have r9 : R (bits 9) = flipR (flipR y a) f := by
    rw [toggle 1 9 3 (by decide), r1]
    rfl
  have r18 : R (bits 18) = flipR (flipR y b) r := by
    rw [toggle 2 18 4 (by decide), r2]
    rfl
  have vec (x z w : Mask) :
      (fun j => R ((![x, z, w] : Fin 3 → Mask) j)) = ![R x, R z, R w] := by
    funext j
    fin_cases j <;> rfl
  have hstart : (fun j => R ((![bits 0, bits 1, bits 2] : Fin 3 → Mask) j)) =
      ![y, flipR y a, flipR y b] := by
    rw [vec, r0, r1, r2]

  have finish {n : ℕ} (p v : Option (Fin 5)) (rows : Fin n → Phase)
      (first loop : Fin n) (twist : Equiv.Perm (Fin 5)) (shift : Mask)
      (ht : checkTable (responses p v) rows loop twist shift)
      (hs : (rows first).state = ![bits 0, bits 1, bits 2])
      (hp : u.move d (hview .none ![flipR y e, flipR (flipR y a) f, flipR (flipR y b) r]
        (flipR (flipR y a) f) 1) = p.map D)
      (hv : (∃ i, (rows i).response = 5) →
        u.move d (hview .none ![flipR (flipR y a) f, flipR y b, flipR y e]
          (flipR (flipR y a) f) 1) = v.map D) :
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, ![y, flipR y a, flipR y b]⟩ := by
    apply table_run u hd hD y _ (responses p v) rows first loop twist shift ht
    · rw [hs]
      exact hstart
    · intro i
      by_cases hi : (rows i).response = 5
      · rw [hi]
        change u.move d (hview .none (fun j => R ((![bits 9, bits 2, bits 4] : Fin 3 → Mask) j))
          (R (bits 9)) 1) = v.map D
        rw [vec, r9, r2, r4]
        exact hv ⟨i, hi⟩
      · have hc : (rows i).response = 0 ∨ (rows i).response = 1 ∨
            (rows i).response = 2 ∨ (rows i).response = 3 ∨ (rows i).response = 4 := by
          generalize (rows i).response = j at *
          fin_cases j <;> simp_all
        rcases hc with hc | hc | hc | hc | hc
        · rw [hc]
          change u.move d (hview .none (fun j => R ((![bits 1, bits 0, bits 2] : Fin 3 → Mask) j))
            (R (bits 0)) 1) = some e
          rw [vec, r1, r0, r2]
          exact hC
        · rw [hc]
          change u.move d (hview .none (fun j => R ((![bits 1, bits 2, bits 4] : Fin 3 → Mask) j))
            (R (bits 1)) 1) = some f
          rw [vec, r1, r2, r4]
          exact hL
        · rw [hc]
          change u.move d (hview .none (fun j => R ((![bits 9, bits 2, bits 4] : Fin 3 → Mask) j))
            (R (bits 2)) 1) = some r
          rw [vec, r9, r2, r4]
          exact hR
        · rw [hc]
          change u.move d (hview .none (fun j => R ((![bits 4, bits 9, bits 18] : Fin 3 → Mask) j))
            (R (bits 4)) 1) = none
          rw [vec, r4, r9, r18]
          exact hW
        · rw [hc]
          change u.move d (hview .none (fun j => R ((![bits 4, bits 9, bits 18] : Fin 3 → Mask) j))
            (R (bits 9)) 1) = p.map D
          rw [vec, r4, r9, r18]
          exact hp

  obtain ⟨hc1, hc2, hc3, hc4⟩ := p3_start_ok y a b
  refine ⟨3, by decide, ![y, flipR y a, flipR y b], hc1, hc2, hc3, hc4, ?_⟩
  rcases hEasy with hp | ⟨s, hs, hp⟩ | ⟨s, hs, hp, hv⟩
  · exact finish none none stayRows 0 3 1 (bits 0) checkStay rfl hp (by
      rintro ⟨i, hi⟩
      fin_cases i <;> contradiction)
  · rcases hs with rfl | rfl
    · exact finish _ none (armRows false) 0 4 armTwist (bits 2) (checkArm false) rfl hp (by
        rintro ⟨i, hi⟩
        fin_cases i <;> contradiction)
    · exact finish _ none (armRows true) 0 4 armTwist (bits 2) (checkArm true) rfl hp (by
        rintro ⟨i, hi⟩
        fin_cases i <;> contradiction)
  · rcases hs with rfl | rfl
    · rcases hv with hv | ⟨t, ht, hv⟩
      · exact finish _ none (returnStayRows true) 0 5 stayTwist (bits 0) (checkReturnStay true)
          rfl hp (fun _ => hv)
      · rcases ht with rfl | rfl
        · exact finish _ _ (returnBackRows true true) 0 1 backTwist (bits 0) (checkReturnBack true true)
            rfl hp (fun _ => hv)
        · exact finish _ _ (returnBackRows true false) 0 1 backTwist (bits 0) (checkReturnBack true false)
            rfl hp (fun _ => hv)
    · rcases hv with hv | ⟨t, ht, hv⟩
      · exact finish _ none (returnStayRows false) 0 5 stayTwist (bits 0) (checkReturnStay false)
          rfl hp (fun _ => hv)
      · rcases ht with rfl | rfl
        · exact finish _ _ (returnBackRows false true) 0 1 backTwist (bits 0) (checkReturnBack false true)
            rfl hp (fun _ => hv)
        · exact finish _ _ (returnBackRows false false) 0 1 backTwist (bits 0) (checkReturnBack false false)
            rfl hp (fun _ => hv)

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3ClawStayQLeafROutWStayDirect

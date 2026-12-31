module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, dimension at least 4, the centre and the star leave, the next leaf stays, the far node leaves the cube of a, b, f, g, then the robot at z moves back to the centre y

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #2046
(`path3_bad_endOut_high_cOut_tOut_qStay_rOut`, `HypercubeUPath3EndOutHighCOutTFQStayROut.lean`), split by
the answer `Z` of the rule at the view of the robot at `flipR y b` (frame `1`, occupied
`flipR (flipR (flipR y a) g) h`, `flipR y b`, `flipR y f`): here the robot at z moves back to the centre y.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, the robot at z moves back to the centre y | `path3_bad_endOut_high_cOut_tOut_qStay_rOut_zBack` | PROVED |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTFQStayROutZBack

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- A word in the hypercube `Q_d`: an assignment of a `Bool` to each coordinate `i : Fin d`. -/
abbrev zbWord (d : ℕ) := Fin d → Bool

/-- A configuration of three robots in `Q_d`: a `zbWord d` position for each robot `i : Fin 3`. -/
abbrev zbConf (d : ℕ) := Fin 3 → zbWord d

/-- Flipping coordinate `i` changes the word `p`, so `flipR p i` is never equal to `p`. -/
private theorem zb_flip_ne {d : ℕ} (p : zbWord d) (i : Fin d) : flipR p i ≠ p := by
  intro h
  exact bool_not_ne (p i) ((flipR_self p i).symm.trans (congrFun h i))

/-- If flipping coordinates `i` and `j` in the same word `p` gives the same result, then `i = j`. -/
private theorem zb_flip_index {d : ℕ} {p : zbWord d} {i j : Fin d}
    (h : flipR p i = flipR p j) : i = j := by
  by_contra hn
  have hh := congrFun h i
  rw [flipR_self, flipR_of_ne p hn] at hh
  exact bool_not_ne (p i) hh

/-- Flipping coordinates `i` and `j` in `p` commutes: the order of the two flips does not matter. -/
private theorem zb_flip_comm {d : ℕ} (p : zbWord d) (i j : Fin d) :
    flipR (flipR p i) j = flipR (flipR p j) i := by
  funext k
  unfold flipR
  cases p k <;> cases decide (k = i) <;> cases decide (k = j) <;> rfl

/-- `zbAdj p q` means `q` is adjacent to `p` in `Q_d`: `q` is obtained from `p` by flipping exactly one coordinate `i`. -/
def zbAdj {d : ℕ} (p q : zbWord d) : Prop :=
  ∃ i, q = flipR p i

/-- `zbTwo p q` means `q` is at distance two from `p` in `Q_d`: `q` is obtained from `p` by flipping two distinct coordinates `i` and `j`, with `i ≠ j`. -/
def zbTwo {d : ℕ} (p q : zbWord d) : Prop :=
  ∃ i j, i ≠ j ∧ q = flipR (flipR p i) j

/-- Adjacency is symmetric: if `q` is obtained from `p` by one flip, then `p` is obtained from `q` by that same flip, since flipping a coordinate is an involution. -/
private theorem zb_adj_symm {d : ℕ} {p q : zbWord d} (h : zbAdj p q) : zbAdj q p := by
  obtain ⟨i, rfl⟩ := h
  exact ⟨i, (flipR_flipR p i).symm⟩

/-- Being at distance two is symmetric: if `q` is obtained from `p` by flipping two distinct coordinates, then `p` is obtained from `q` by flipping those same coordinates in the reverse order. -/
private theorem zb_two_symm {d : ℕ} {p q : zbWord d} (h : zbTwo p q) : zbTwo q p := by
  obtain ⟨i, j, hn, rfl⟩ := h
  exact ⟨j, i, Ne.symm hn, by rw [flipR_flipR, flipR_flipR]⟩

/-- A word at distance two from `p` differs from `p`: the two distinct flips do not cancel each other. -/
private theorem zb_two_ne {d : ℕ} {p q : zbWord d} (h : zbTwo p q) : q ≠ p := by
  obtain ⟨i, j, hn, rfl⟩ := h
  intro he
  have hh := congrFun he i
  rw [flipR_of_ne _ hn, flipR_self] at hh
  exact bool_not_ne (p i) hh

/-- A word at distance two from `p` is not adjacent to `p`: it cannot be obtained from `p` by a single flip. -/
private theorem zb_two_not_adj {d : ℕ} {p q : zbWord d} (h : zbTwo p q) : ¬ zbAdj p q := by
  obtain ⟨i, j, hn, hq⟩ := h
  rintro ⟨k, hk⟩
  by_cases hki : k = i
  · subst k
    have hh := congrFun (hq.symm.trans hk) j
    rw [flipR_self, flipR_of_ne p (Ne.symm hn)] at hh
    exact bool_not_ne (p j) hh
  · have hh := congrFun (hq.symm.trans hk) i
    rw [flipR_of_ne _ hn, flipR_self, flipR_of_ne p (Ne.symm hki)] at hh
    exact bool_not_ne (p i) hh

/-- Two adjacency steps, from `p` to `q` and from `q` to `r`, with `p ≠ r`, put `r` at distance two from `p`: the two flips must be at distinct coordinates, since flipping the same coordinate twice would return to `p`. -/
private theorem zb_adj_adj {d : ℕ} {p q r : zbWord d}
    (h₁ : zbAdj p q) (h₂ : zbAdj q r) (hn : p ≠ r) : zbTwo p r := by
  obtain ⟨i, hi⟩ := h₁
  obtain ⟨j, hj⟩ := h₂
  rw [hi] at hj
  refine ⟨i, j, ?_, hj⟩
  intro he
  subst j
  rw [flipR_flipR] at hj
  exact hn hj.symm

/-- If `flipR p k` is adjacent to `flipR (flipR p i) j` in `Q_d` (`h`), and the two
flips on the right are at distinct coordinates (`hij : i ≠ j`), then `k` is one of
those two coordinates: `k = i ∨ k = j`. A single flip from the left word cannot
reach a word at distance two from `p` by flipping a third coordinate. -/
private theorem zb_mid {d : ℕ} (p : zbWord d) {i j k : Fin d} (hij : i ≠ j)
    (h : zbAdj (flipR p k) (flipR (flipR p i) j)) : k = i ∨ k = j := by
  by_contra hn
  have hki : k ≠ i := fun he => hn (Or.inl he)
  have hkj : k ≠ j := fun he => hn (Or.inr he)
  obtain ⟨l, hl⟩ := h
  have hlk : l = k := by
    by_contra hne
    have hh := congrFun hl k
    rw [flipR_of_ne _ hkj, flipR_of_ne _ hki, flipR_of_ne _ (Ne.symm hne), flipR_self] at hh
    exact bool_not_ne (p k) hh.symm
  subst l
  rw [flipR_flipR] at hl
  exact zb_two_ne (⟨i, j, hij, rfl⟩ : zbTwo p (flipR (flipR p i) j)) hl

/-- The destination of a robot at `p` whose rule answers `some i` in the frame `π`
is `flipR p (π i)`: the frame coordinate `i` is read back as the coordinate
`π i` of `Q_d`. No hypothesis is needed; this is the definition of `hdest`
through `hframe` and `unitW`. -/
private theorem zb_some {d : ℕ} (p : zbWord d) (π : Equiv.Perm (Fin d)) (i : Fin d) :
    hdest p π (some i) = flipR p (π i) := by
  funext j
  have he : (π.symm j = i) ↔ j = π i := by
    constructor
    · intro h
      simpa only [Equiv.apply_symm_apply] using congrArg π h
    · rintro rfl
      exact π.symm_apply_apply i
  simp only [hdest, hframe, unitW, flipR, he]

/-- In the identity frame `1`, the destination of a robot at `p` answering
`some i` is `flipR p i`: the coordinate is read back unchanged. This is the
special case `π = 1` of `zb_some`. -/
private theorem zb_one {d : ℕ} (p : zbWord d) (i : Fin d) :
    hdest p 1 (some i) = flipR p i :=
  zb_some p 1 i

/-- The word transport `zbMap q y π` sends a word `p` to the word obtained by
re-expressing `p` relative to the base word `y` through the permutation `π`
and re-basing it at `q`: at coordinate `i` it is
`xor (q i) (xor (y (π.symm i)) (p (π.symm i)))`. It sends `y` to `q`
(`zb_map_base`), is the identity when `q = y` and `π = 1` (`zb_map_id`), and
is injective (`zb_map_inj`). -/
def zbMap {d : ℕ} (q y : zbWord d) (π : Equiv.Perm (Fin d)) (p : zbWord d) :
    zbWord d :=
  fun i => xor (q i) (xor (y (π.symm i)) (p (π.symm i)))

/-- The base word is sent to the target word: `zbMap q y π y = q`, for every
`q`, `y` and `π`. The two occurrences of `y` at `π.symm i` cancel. -/
private theorem zb_map_base {d : ℕ} (q y : zbWord d) (π : Equiv.Perm (Fin d)) :
    zbMap q y π y = q := by
  funext i
  unfold zbMap
  cases q i <;> cases y (π.symm i) <;> rfl

/-- When the target and base words coincide (`q = y`) and the permutation is
the identity, `zbMap y y 1` is the identity on words: `zbMap y y 1 p = p`. -/
private theorem zb_map_id {d : ℕ} (y p : zbWord d) : zbMap y y 1 p = p := by
  funext i
  change xor (y i) (xor (y i) (p i)) = p i
  cases y i <;> cases p i <;> rfl

/-- `zbMap q y π` is injective on words, for every `q`, `y` and `π`: two words
equal after transport are equal, since the transport only xors with fixed
words and reindexes coordinates by the permutation `π`. -/
private theorem zb_map_inj {d : ℕ} (q y : zbWord d) (π : Equiv.Perm (Fin d)) :
    Function.Injective (zbMap q y π) := by
  intro p p' h
  funext i
  have hi := congrFun h (π i)
  simp only [zbMap, Equiv.symm_apply_apply] at hi
  cases q (π i) <;> cases y i <;> simpa using hi

/-- Transport commutes with taking a frame: transporting `hframe p 1 z`
(the node `p ⊕ z` in the identity frame) by `zbMap q y π` gives
`hframe (zbMap q y π p) π z`, the frame of the transported word under `π`.
No hypothesis is needed. -/
private theorem zb_map_frame {d : ℕ} (q y p z : zbWord d) (π : Equiv.Perm (Fin d)) :
    zbMap q y π (hframe p 1 z) = hframe (zbMap q y π p) π z := by
  funext i
  change xor (q i) (xor (y (π.symm i)) (xor (p (π.symm i)) (z (π.symm i)))) =
    xor (xor (q i) (xor (y (π.symm i)) (p (π.symm i)))) (z (π.symm i))
  cases q i <;> cases y (π.symm i) <;> cases p (π.symm i) <;> cases z (π.symm i) <;> rfl

/-- Transport commutes with taking a destination: for every answer
`m : Option (Fin d)`, transporting `hdest p 1 m` (the destination from `p`
in the identity frame) by `zbMap q y π` gives `hdest (zbMap q y π p) π m`,
the destination from the transported word in the frame `π`. For `m = none`
both sides are the (transported) starting word; for `m = some i` this is
`zb_map_frame` at the unit word `unitW i`. -/
private theorem zb_map_dest {d : ℕ} (q y p : zbWord d) (π : Equiv.Perm (Fin d))
    (m : Option (Fin d)) :
    zbMap q y π (hdest p 1 m) = hdest (zbMap q y π p) π m := by
  cases m with
  | none => rfl
  | some i => exact zb_map_frame q y p (unitW i) π

/-- Transport commutes with flipping a coordinate: transporting `flipR p i`
by `zbMap q y π` gives `flipR (zbMap q y π p) (π i)`. The flipped
coordinate `i` is read back through the permutation `π`; this is
`zb_map_dest` at the answer `some i`, via `zb_one` and `zb_some`. -/
private theorem zb_map_flip {d : ℕ} (q y p : zbWord d) (π : Equiv.Perm (Fin d))
    (i : Fin d) : zbMap q y π (flipR p i) = flipR (zbMap q y π p) (π i) := by
  rw [← zb_one, ← zb_some]
  exact zb_map_dest q y p π (some i)

/-- Transport reflects adjacency: if the transported words `zbMap q y π p`
and `zbMap q y π r` are adjacent in `Q_d` (`h`, i.e. one is a single flip
of the other), then `p` and `r` themselves are adjacent, `zbAdj p r`. The
witness coordinate is `π.symm` of the coordinate witnessing `h`, using
`zb_map_flip` and injectivity (`zb_map_inj`). -/
private theorem zb_map_adj {d : ℕ} (q y p r : zbWord d) (π : Equiv.Perm (Fin d))
    (h : zbAdj (zbMap q y π p) (zbMap q y π r)) : zbAdj p r := by
  obtain ⟨i, hi⟩ := h
  refine ⟨π.symm i, zb_map_inj q y π ?_⟩
  rw [zb_map_flip, Equiv.apply_symm_apply]
  exact hi

/-- Transports compose: transporting `z` first by `zbMap p y σ` (base `y`,
target `p`, permutation `σ`) and then by `zbMap q y π` (base `y`, target
`q`, permutation `π`) is the single transport
`zbMap (zbMap q y π p) y (σ.trans π) z`, whose target is the transported
`p` and whose permutation is `σ` followed by `π`. The common base word `y`
is what makes the composition collapse to one transport. -/
private theorem zb_map_comp {d : ℕ} (q p y z : zbWord d) (π σ : Equiv.Perm (Fin d)) :
    zbMap q y π (zbMap p y σ z) = zbMap (zbMap q y π p) y (σ.trans π) z := by
  funext i
  change
    xor (q i) (xor (y (π.symm i))
      (xor (p (π.symm i)) (xor (y (σ.symm (π.symm i))) (z (σ.symm (π.symm i)))))) =
    xor (xor (q i) (xor (y (π.symm i)) (p (π.symm i))))
      (xor (y (σ.symm (π.symm i))) (z (σ.symm (π.symm i))))
  cases q i <;> cases y (π.symm i) <;> cases p (π.symm i) <;>
    cases y (σ.symm (π.symm i)) <;> cases z (σ.symm (π.symm i)) <;> rfl

/-- For the no-multiplicity-detection view, `hview .none c p π z` is `1` exactly when some robot position `c r` equals the framed word `hframe p π z`, and `0` otherwise. No hypothesis is needed. -/
private theorem zb_view_none {d k : ℕ} (c : Fin k → zbWord d) (p : zbWord d)
    (π : Equiv.Perm (Fin d)) (z : zbWord d) :
    hview .none c p π z = if ∃ r, c r = hframe p π z then 1 else 0 := by
  show min (hcount c (hframe p π z)) 1 = _
  unfold hcount
  split_ifs with h
  · obtain ⟨r, hr⟩ := h
    have : 0 < (Finset.univ.filter (fun j => c j = hframe p π z)).card :=
      Finset.card_pos.mpr ⟨r, by simp [hr]⟩
    omega
  · have he : Finset.univ.filter (fun j => c j = hframe p π z) = ∅ :=
      Finset.filter_eq_empty_iff.mpr (fun r _ hr => h ⟨r, hr⟩)
    simp [he]

/-- If the propositions `P` and `Q` are equivalent (`h : P ↔ Q`), then their `1`/`0` indicators agree. The `Decidable` instances for `P` and `Q` fix which branch each `if` takes. -/
private theorem zb_indicator_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1 : ℕ) else 0) = (if Q then 1 else 0) := by
  by_cases hp : P
  · rw [if_pos hp, if_pos (h.mp hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.mpr hq))]

/-- If `c` and `s` occupy the same set of words, in the sense that for every `x`, `x` occurs among the `c i` exactly when it occurs among the `s i` (`ho`), then their no-multiplicity-detection views from `p` in the frame `π` are equal as functions of `z`. -/
private theorem zb_view_occ {d k l : ℕ} (c : Fin k → zbWord d) (s : Fin l → zbWord d)
    (p : zbWord d) (π : Equiv.Perm (Fin d))
    (ho : ∀ x, (∃ i, c i = x) ↔ ∃ i, s i = x) :
    hview .none c p π = hview .none s p π := by
  funext z
  simp only [zb_view_none]
  exact zb_indicator_congr (ho (hframe p π z))

/-- The destination of robot `0` in the configuration `c` under the rule `u` and the frame `π`: the rule's answer to the no-multiplicity-detection view `hview .none c (c 0) π`, read back from the starting word `c 0` by `hdest`. -/
def zbDest {d : ℕ} (u : HRule) (c : zbConf d) (π : Equiv.Perm (Fin d)) : zbWord d :=
  hdest (c 0) π (u.move d (hview .none c (c 0) π))

/-- One round-robin step with robot `0` active: robots `1` and `2` keep their positions `c 1` and `c 2`, and robot `0` moves to `zbDest u c π`. As a vector this is `![c 1, c 2, zbDest u c π]`. -/
def zbNext {d : ℕ} (u : HRule) (c : zbConf d) (π : Equiv.Perm (Fin d)) : zbConf d :=
  ![c 1, c 2, zbDest u c π]

/-- Transporting a destination. If `hp` identifies the transported reference word `zbMap q y π p` with `s 0`, if `ho` says the occupied words of `s` are exactly the transports of the occupied words of `c`, and if the rule answers `m` at the reference view in the identity frame (`hm`), then the destination of robot `0` in `s` under frame `π` is the transport of `hdest p 1 m`. -/
private theorem zb_dest_map {d k : ℕ} (u : HRule) (s : zbConf d) (c : Fin k → zbWord d)
    (q y p : zbWord d) (π : Equiv.Perm (Fin d)) (m : Option (Fin d))
    (hp : s 0 = zbMap q y π p)
    (ho : ∀ x, (∃ i, s i = x) ↔ ∃ i, zbMap q y π (c i) = x)
    (hm : u.move d (hview .none c p 1) = m) :
    zbDest u s π = zbMap q y π (hdest p 1 m) := by
  have hv : hview .none s (s 0) π = hview .none c p 1 := by
    funext z
    rw [hp]
    simp only [zb_view_none]
    apply zb_indicator_congr
    calc
      (∃ i, s i = hframe (zbMap q y π p) π z) ↔
          (∃ i, zbMap q y π (c i) = hframe (zbMap q y π p) π z) := ho _
      _ ↔ (∃ i, zbMap q y π (c i) = zbMap q y π (hframe p 1 z)) := by
        rw [zb_map_frame]
      _ ↔ (∃ i, c i = hframe p 1 z) :=
        ⟨fun ⟨i, hi⟩ => ⟨i, zb_map_inj q y π hi⟩,
         fun ⟨i, hi⟩ => ⟨i, congrArg (zbMap q y π) hi⟩⟩
  rw [zbDest, hv, hm, hp, zb_map_dest]

/-- Transporting a whole configuration commutes with one step: taking `zbNext` in the frame `π` of the configuration obtained by transporting every entry of `c` by `zbMap q y π` gives the transport of `zbNext u c 1`. The first two entries are unchanged by transport, and the moved entry follows from `zb_dest_map`. -/
private theorem zb_next_map {d : ℕ} (u : HRule) (c : zbConf d) (q y : zbWord d)
    (π : Equiv.Perm (Fin d)) :
    zbNext u (fun i => zbMap q y π (c i)) π = fun i => zbMap q y π (zbNext u c 1 i) := by
  have hh := zb_dest_map u (fun i => zbMap q y π (c i)) c q y (c 0) π
    (u.move d (hview .none c (c 0) 1)) rfl (fun _ => Iff.rfl) rfl
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact hh

/-- The destination of robot `0` is either its starting word `c 0` (when the rule answers `none`) or adjacent to it, `zbAdj (c 0) (zbDest u c π)` (when the rule answers `some i`, the destination being the single flip at `π i`). -/
private theorem zb_motion {d : ℕ} (u : HRule) (c : zbConf d) (π : Equiv.Perm (Fin d)) :
    zbDest u c π = c 0 ∨ zbAdj (c 0) (zbDest u c π) := by
  unfold zbDest
  cases u.move d (hview .none c (c 0) π) with
  | none => exact Or.inl rfl
  | some i => exact Or.inr ⟨π i, zb_some _ _ _⟩

/-- A word `q` distinct from `c 0` (`hn`) and not adjacent to it (`ha`) cannot be the destination of robot `0`, by `zb_motion`. -/
private theorem zb_motion_ne {d : ℕ} (u : HRule) (c : zbConf d) (π : Equiv.Perm (Fin d))
    {q : zbWord d} (hn : c 0 ≠ q) (ha : ¬ zbAdj (c 0) q) : zbDest u c π ≠ q := by
  intro he
  rcases zb_motion u c π with h | h
  · exact hn (h.symm.trans he)
  · exact ha (he ▸ h)

/-- The active robot at time `t`: the index `t % 3` viewed as an element of `Fin 3`, cycling through `0`, `1`, `2`. -/
def zbAct (t : ℕ) : Fin 3 := ⟨t % 3, by omega⟩

/-- The active robot advances by one at each step: `zbAct (t + 1) = zbAct t + 1` in `Fin 3`, i.e. `(t + 1) % 3 = (t % 3 + 1) % 3`. -/
private theorem zb_act_succ (t : ℕ) : zbAct (t + 1) = zbAct t + 1 := by
  apply Fin.ext
  change (t + 1) % 3 = (t % 3 + 1) % 3
  omega

/-- The singleton schedule that activates only `zbAct t` at time `t` is allowed by the hypercube round-robin scheduler and order: it is sequential and round-robin, as shown by the two components of the proof. -/
private theorem zb_sched :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order
      (fun t => {zbAct t}) := by
  show MobilityMatters.Schedule.IsSequential (fun t => ({zbAct t} : Set (Fin 3))) ∧
    RoundRobin (fun t => {zbAct t})
  refine ⟨⟨fun t => ⟨zbAct t, rfl⟩, fun j t => ?_⟩, ⟨1, fun t j hj => ?_⟩⟩
  · refine ⟨t * 3 + j.val, by omega, ?_⟩
    change j = zbAct (t * 3 + j.val)
    apply Fin.ext
    change j.val = (t * 3 + j.val) % 3
    have := j.isLt
    omega
  · have he : zbAct t = j := Fin.ext hj
    change ({zbAct t} : Set (Fin 3)) = {j}
    rw [he]

private theorem zb_invariant {d : ℕ} (hd : 1 ≤ d) (u : HRule) (c : zbConf d)
    (good : zbConf d → Prop) (hc : good c)
    (step : ∀ s, good s → ∃ π, good (zbNext u s π))
    (sep : ∀ s, good s → ∃ i j, s i ≠ s j) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, c⟩ := by
  classical
  let frame (s : {s // good s}) := Classical.choose (step s.val s.property)
  have hf (s : {s // good s}) : good (zbNext u s.val (frame s)) :=
    Classical.choose_spec (step s.val s.property)
  let state : ℕ → {s // good s} :=
    Nat.rec ⟨c, hc⟩ (fun _ s => ⟨zbNext u s.val (frame s), hf s⟩)
  let pos (t : ℕ) (j : Fin 3) := (state t).val (j - zbAct t)
  have hsurj : ∀ i a : Fin 3, ∃ j : Fin 3, j - a = i := by decide
  have hself : ∀ a : Fin 3, a - a = 0 := by decide
  have hzero : ∀ j : Fin 3, j - 0 = j := by decide
  have hpos (t : ℕ) : pos t (zbAct t) = (state t).val 0 := by
    change (state t).val (zbAct t - zbAct t) = _
    rw [hself]
  have hocc (t : ℕ) (x : zbWord d) :
      (∃ j, pos t j = x) ↔ ∃ i, (state t).val i = x := by
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨j - zbAct t, hj⟩
    · rintro ⟨i, hi⟩
      obtain ⟨j, hj⟩ := hsurj i (zbAct t)
      exact ⟨j, (congrArg (state t).val hj).trans hi⟩
  have hstep (t : ℕ) (j : Fin 3) :
      pos (t + 1) j =
        if j = zbAct t then zbDest u (state t).val (frame (state t)) else pos t j := by
    change (![ (state t).val 1, (state t).val 2, zbDest u (state t).val (frame (state t))] :
      Fin 3 → zbWord d) (j - zbAct (t + 1)) = _
    rw [zb_act_succ]
    exact vecCons_rotate_apply _ _ _ _
  let run : HExecution Models.axes_hypercube_rr ⟨d, hd, 3, by decide, c⟩ u :=
    { pos := pos
      active := fun t => {zbAct t}
      frame := fun t _ => frame (state t)
      start := by
        funext j
        change c (j - 0) = c j
        rw [hzero]
      step_active := by
        intro t j hj
        have hj' : j = zbAct t := hj
        subst j
        change pos (t + 1) (zbAct t) = hdest (pos t (zbAct t)) (frame (state t))
          (u.move d (hview .none (pos t) (pos t (zbAct t)) (frame (state t))))
        rw [hstep, if_pos rfl, hpos, zb_view_occ _ _ _ _ (hocc t)]
        rfl
      step_idle := by
        intro t j hj
        have hn : j ≠ zbAct t := fun he => hj he
        rw [hstep, if_neg hn]
      sched := zb_sched }
  intro hs
  refine not_gathers_of_forall (pos := pos) (fun t hg => ?_) (hs.2 run)
  obtain ⟨i, j, hij⟩ := sep (state t).val (state t).property
  obtain ⟨i', hi'⟩ := hsurj i (zbAct t)
  obtain ⟨j', hj'⟩ := hsurj j (zbAct t)
  have he : (state t).val (i' - zbAct t) = (state t).val (j' - zbAct t) := hg i' j'
  rw [hi', hj'] at he
  exact hij he

def zbPath {d : ℕ} (c : zbConf d) : Prop :=
  ∃ q : zbWord d, ∃ i j : Fin d, i ≠ j ∧
    ∀ x, (∃ r, c r = x) ↔ q = x ∨ flipR q i = x ∨ flipR q j = x

private theorem zb_path_of {d : ℕ} {c : zbConf d} {p q r : zbWord d}
    (ho : ∀ x, (∃ i, c i = x) ↔ p = x ∨ q = x ∨ r = x)
    (hp : zbAdj q p) (hr : zbAdj q r) (hne : p ≠ r) : zbPath c := by
  obtain ⟨i, rfl⟩ := hp
  obtain ⟨j, rfl⟩ := hr
  refine ⟨q, i, j, fun he => hne (congrArg (flipR q) he), fun x => ?_⟩
  rw [ho]
  tauto

private theorem zb_path_exit {d : ℕ} (u : HRule) (y : zbWord d) {a b e f : Fin d}
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b) (hfa : f ≠ a) (hfb : f ≠ b)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    {c : zbConf d} (hp : zbPath c) : ∃ π, ∀ r, zbDest u c π ≠ c r := by
  obtain ⟨q, i, j, hij, ho⟩ := hp
  let ref : zbConf d := ![flipR y a, y, flipR y b]
  have go (i j : Fin d) (hij : i ≠ j)
      (ho : ∀ x, (∃ r, c r = x) ↔ q = x ∨ flipR q i = x ∨ flipR q j = x)
      (hc : q = c 0 ∨ flipR q i = c 0) : ∃ π, ∀ r, zbDest u c π ≠ c r := by
    obtain ⟨π, ha, hb⟩ := exists_perm_two hab hij
    have h₀ : zbMap q y π (ref 0) = flipR q i := by
      change zbMap q y π (flipR y a) = _
      rw [zb_map_flip, zb_map_base, ha]
    have h₁ : zbMap q y π (ref 1) = q := zb_map_base q y π
    have h₂ : zbMap q y π (ref 2) = flipR q j := by
      change zbMap q y π (flipR y b) = _
      rw [zb_map_flip, zb_map_base, hb]
    have ho' (x : zbWord d) :
        (∃ r, c r = x) ↔ ∃ r, zbMap q y π (ref r) = x := by
      rw [ho, exists_fin3_eq_iff (fun r => zbMap q y π (ref r)) x]
      change _ ↔ zbMap q y π (ref 0) = x ∨ zbMap q y π (ref 1) = x ∨
        zbMap q y π (ref 2) = x
      rw [h₀, h₁, h₂]
      tauto
    have out (p : zbWord d) (m : Option (Fin d)) (hn : c 0 = zbMap q y π p)
        (hm : u.move d (hview .none ref p 1) = m)
        (hd : ∀ r, hdest p 1 m ≠ ref r) : ∀ r, zbDest u c π ≠ c r := by
      have he := zb_dest_map u c ref q y p π m hn ho' hm
      intro r hr
      obtain ⟨s, hs⟩ := (ho' _).mp ⟨r, hr.symm⟩
      exact hd s (zb_map_inj q y π (he.symm.trans hs.symm))
    refine ⟨π, ?_⟩
    rcases hc with hc | hc
    · refine out y (some f) (hc.symm.trans h₁.symm) hC ?_
      rw [zb_one]
      intro r
      fin_cases r
      · exact fun he => hfa (zb_flip_index he)
      · exact zb_flip_ne y f
      · exact fun he => hfb (zb_flip_index he)
    · refine out (flipR y a) (some e) (hc.symm.trans h₀.symm) hE ?_
      rw [zb_one]
      have ht : zbTwo y (flipR (flipR y a) e) := ⟨a, e, Ne.symm hea, rfl⟩
      intro r
      fin_cases r
      · exact zb_flip_ne (flipR y a) e
      · exact zb_two_ne ht
      · exact fun he => zb_two_not_adj ht ⟨b, he⟩
  rcases (ho (c 0)).mp ⟨0, rfl⟩ with hc | hc | hc
  · exact go i j hij ho (Or.inl hc)
  · exact go i j hij ho (Or.inr hc)
  · refine go j i (Ne.symm hij) (fun x => ?_) (Or.inr hc)
    rw [ho]
    tauto

def zbTowards {d : ℕ} (m : Option (Fin d)) (a e : Fin d) : Prop :=
  m = some a ∨ m = some e

private theorem zb_pair_choice {d : ℕ} (u : HRule) (y : zbWord d) {a e : Fin d}
    (hae : a ≠ e) (D : Option (Fin d))
    (hD : u.move d (hview .none ![y, flipR (flipR y a) e] y 1) = D)
    (c : zbConf d) (q : zbWord d)
    (ho : ∀ x, (∃ i, c i = x) ↔ c 0 = x ∨ q = x)
    (hn : c 0 ≠ q) (ha : ¬ zbAdj (c 0) q) :
    ∃ π, zbDest u c π ≠ q ∧
      (¬ (zbTowards D a e ∧ zbTwo (c 0) q) → ¬ zbAdj (zbDest u c π) q) ∧
      (zbTowards D a e ∧ zbTwo (c 0) q → zbDest u c π ≠ c 0) := by
  by_cases ht : zbTwo (c 0) q
  · obtain ⟨i, j, hij, hq⟩ := ht
    obtain ⟨π, hi, hj⟩ := exists_perm_two hae hij
    let P := flipR (flipR y a) e
    have hP : zbMap (c 0) y π P = q := by
      dsimp only [P]
      rw [zb_map_flip, zb_map_flip, zb_map_base, hi, hj, ← hq]
    have he := zb_dest_map u c (![y, P] : Fin 2 → zbWord d) (c 0) y y π D
      (zb_map_base _ _ _).symm (fun x => by
        rw [ho, exists_fin2_eq_iff (fun r => zbMap (c 0) y π (![y, P] r)) x]
        change _ ↔ zbMap (c 0) y π y = x ∨ zbMap (c 0) y π P = x
        rw [zb_map_base, hP]) hD
    refine ⟨π, zb_motion_ne u c π hn ha, ?_, ?_⟩
    · intro hbad hadj
      rw [he, ← hP] at hadj
      have hadj' := zb_map_adj _ _ _ _ _ hadj
      apply hbad
      refine ⟨?_, ⟨i, j, hij, hq⟩⟩
      cases h : D with
      | none =>
        rw [h] at hadj'
        exact (zb_two_not_adj (⟨a, e, hae, rfl⟩ : zbTwo y P) hadj').elim
      | some k =>
        rw [h, zb_one] at hadj'
        rcases zb_mid y hae hadj' with hk | hk
        · exact Or.inl (congrArg some hk)
        · exact Or.inr (congrArg some hk)
    · rintro ⟨hT, _⟩ hstay
      have hstay' : hdest y 1 D = y :=
        zb_map_inj (c 0) y π (he.symm.trans (hstay.trans (zb_map_base _ _ _).symm))
      rcases hT with h | h
      · rw [h, zb_one] at hstay'
        exact zb_flip_ne y a hstay'
      · rw [h, zb_one] at hstay'
        exact zb_flip_ne y e hstay'
  · refine ⟨1, zb_motion_ne u c 1 hn ha, ?_, fun h => (ht h.2).elim⟩
    intro _ hadj
    rcases zb_motion u c 1 with he | hm
    · rw [he] at hadj
      exact ha hadj
    · exact ht (zb_adj_adj hm hadj hn)

def zbSafe {d : ℕ} (T : Prop) (c : zbConf d) : Prop :=
  (c 0 = c 1 → c 0 ≠ c 2 ∧ ¬ zbAdj (c 0) (c 2)) ∧
  (c 0 = c 2 → c 0 ≠ c 1 ∧ ¬ zbAdj (c 0) (c 1)) ∧
  (c 1 = c 2 → c 0 ≠ c 1 ∧ ¬ zbAdj (c 0) (c 1) ∧ ¬ (T ∧ zbTwo (c 0) (c 1)))

private theorem zb_safe_next {d : ℕ} (T : Prop) (u : HRule) (c : zbConf d)
    (π : Equiv.Perm (Fin d)) :
    zbSafe T (zbNext u c π) ↔
      let w := zbDest u c π
      (c 1 = c 2 → c 1 ≠ w ∧ ¬ zbAdj (c 1) w) ∧
      (c 1 = w → c 1 ≠ c 2 ∧ ¬ zbAdj (c 1) (c 2)) ∧
      (c 2 = w → c 1 ≠ c 2 ∧ ¬ zbAdj (c 1) (c 2) ∧ ¬ (T ∧ zbTwo (c 1) (c 2))) :=
  Iff.rfl

private theorem zb_no_collision {d : ℕ} (u : HRule) (c : zbConf d)
    (π : Equiv.Perm (Fin d)) (h₁ : c 0 ≠ c 1) (h₂ : c 0 ≠ c 2) (h₃ : c 1 ≠ c 2)
    (hp : ¬ zbPath c) :
    ∀ T : Prop, (T → zbTwo (c 2) (c 1) → zbAdj (c 2) (c 0) → zbDest u c π ≠ c 2) →
      zbSafe T (zbNext u c π) := by
  intro T havoid
  apply (zb_safe_next T u c π).2
  have ha (i : Fin 3) (hn : c 0 ≠ c i) (he : c i = zbDest u c π) : zbAdj (c 0) (c i) := by
    rcases zb_motion u c π with hs | hm
    · exact (hn (hs.symm.trans he.symm)).elim
    · exact he.symm ▸ hm
  refine ⟨fun hn => (h₃ hn).elim, ?_, ?_⟩
  · intro he
    refine ⟨h₃, fun hj => hp ?_⟩
    exact zb_path_of (fun x => exists_fin3_eq_iff c x) (zb_adj_symm (ha 1 h₁ he)) hj h₂
  · intro he
    have hh := zb_adj_symm (ha 2 h₂ he)
    refine ⟨h₃, fun hj => hp ?_, ?_⟩
    · refine zb_path_of (p := c 0) (q := c 2) (r := c 1) (fun x => ?_) hh
        (zb_adj_symm hj) h₁
      rw [exists_fin3_eq_iff]
      tauto
    · rintro ⟨hT, ht⟩
      exact havoid hT (zb_two_symm ht) hh he.symm

private theorem zb_safe_step {d : ℕ} (u : HRule) (y : zbWord d) {a b e f : Fin d}
    (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b) (hfa : f ≠ a) (hfb : f ≠ b)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (D U : Option (Fin d))
    (hD : u.move d (hview .none ![y, flipR (flipR y a) e] y 1) = D)
    (hU : u.move d (hview .none ![flipR y b, y, flipR (flipR y a) e] (flipR y b) 1) = U)
    (hbad : ¬ (zbTowards D a e ∧ U = some b))
    (c : zbConf d) (hc : zbSafe (zbTowards D a e) c) :
    ∃ π, zbSafe (zbTowards D a e) (zbNext u c π) := by
  let T := zbTowards D a e
  by_cases h₃ : c 1 = c 2
  · obtain ⟨hn, ha, ht⟩ := hc.2.2 h₃
    obtain ⟨π, hw, hwa, _⟩ := zb_pair_choice u y (Ne.symm hea) D hD c (c 1)
      (fun x => by rw [exists_fin3_eq_iff, ← h₃]; tauto) hn ha
    refine ⟨π, (zb_safe_next T u c π).2 ?_⟩
    change (c 1 = c 2 → c 1 ≠ zbDest u c π ∧ ¬ zbAdj (c 1) (zbDest u c π)) ∧
      (c 1 = zbDest u c π → c 1 ≠ c 2 ∧ ¬ zbAdj (c 1) (c 2)) ∧
      (c 2 = zbDest u c π → c 1 ≠ c 2 ∧ ¬ zbAdj (c 1) (c 2) ∧
        ¬ (T ∧ zbTwo (c 1) (c 2)))
    rw [← h₃]
    exact ⟨fun _ => ⟨Ne.symm hw, fun h => hwa ht (zb_adj_symm h)⟩,
      fun h => (hw h.symm).elim, fun h => (hw h.symm).elim⟩
  by_cases h₁ : c 0 = c 1
  · obtain ⟨hn, ha⟩ := hc.1 h₁
    obtain ⟨π, hw, _, _⟩ := zb_pair_choice u y (Ne.symm hea) D hD c (c 2)
      (fun x => by rw [exists_fin3_eq_iff, ← h₁]; tauto) hn ha
    refine ⟨π, (zb_safe_next T u c π).2 ?_⟩
    have ha' : ¬ zbAdj (c 1) (c 2) := by rwa [← h₁]
    exact ⟨fun h => (h₃ h).elim, fun _ => ⟨h₃, ha'⟩, fun h => (hw h.symm).elim⟩
  by_cases h₂ : c 0 = c 2
  · obtain ⟨hn, ha⟩ := hc.2.1 h₂
    obtain ⟨π, hw, _, hw'⟩ := zb_pair_choice u y (Ne.symm hea) D hD c (c 1)
      (fun x => by rw [exists_fin3_eq_iff, ← h₂]; tauto) hn ha
    refine ⟨π, (zb_safe_next T u c π).2 ?_⟩
    refine ⟨fun h => (h₃ h).elim, fun h => (hw h.symm).elim, ?_⟩
    intro he
    refine ⟨h₃, fun h => ha (by rw [h₂]; exact zb_adj_symm h), ?_⟩
    rintro ⟨hT, ht⟩
    apply hw' ⟨hT, by rw [h₂]; exact zb_two_symm ht⟩
    exact he.symm.trans h₂.symm
  by_cases hp : zbPath c
  · obtain ⟨π, hw⟩ := zb_path_exit u y hab hea heb hfa hfb hE hC hp
    exact ⟨π, (zb_safe_next T u c π).2
      ⟨fun h => (h₃ h).elim, fun h => (hw 1 h.symm).elim, fun h => (hw 2 h.symm).elim⟩⟩
  by_cases hdanger : T ∧ zbTwo (c 2) (c 1) ∧ zbAdj (c 2) (c 0)
  · obtain ⟨hT, ⟨i, j, hij, hq⟩, ⟨k, hk⟩⟩ := hdanger
    have noAdj : ¬ zbAdj (c 0) (c 1) := by
      intro ha
      apply hp
      refine zb_path_of (p := c 2) (q := c 0) (r := c 1) (fun x => ?_)
        (zb_adj_symm ⟨k, hk⟩) ha (Ne.symm h₃)
      rw [exists_fin3_eq_iff]
      tauto
    have hik : i ≠ k := by
      intro he
      subst k
      exact noAdj ⟨j, by rw [hk, hq]⟩
    have hjk : j ≠ k := by
      intro he
      subst k
      exact noAdj ⟨i, by rw [hk, hq, zb_flip_comm]⟩
    obtain ⟨π, hi, hj, hb⟩ := exists_perm_three (Ne.symm hea) hab heb hij hik hjk
    let P := flipR (flipR y a) e
    have hB : zbMap (c 2) y π (flipR y b) = c 0 := by
      rw [zb_map_flip, zb_map_base, hb, ← hk]
    have hP : zbMap (c 2) y π P = c 1 := by
      dsimp only [P]
      rw [zb_map_flip, zb_map_flip, zb_map_base, hi, hj, ← hq]
    have hm := zb_dest_map u c ![flipR y b, y, P] (c 2) y (flipR y b) π U hB.symm
      (fun x => by
        rw [exists_fin3_eq_iff c x, exists_fin3_eq_iff (fun r => zbMap (c 2) y π (![flipR y b, y, P] r)) x]
        change _ ↔ zbMap (c 2) y π (flipR y b) = x ∨ zbMap (c 2) y π y = x ∨
          zbMap (c 2) y π P = x
        rw [hB, zb_map_base, hP]
        tauto) hU
    refine ⟨π, zb_no_collision u c π h₁ h₂ h₃ hp T (fun _ _ _ hw => ?_)⟩
    have he : hdest (flipR y b) 1 U = y :=
      zb_map_inj (c 2) y π (hm.symm.trans (hw.trans (zb_map_base _ _ _).symm))
    apply hbad
    refine ⟨hT, ?_⟩
    cases h : U with
    | none =>
      rw [h] at he
      exact (zb_flip_ne y b he).elim
    | some l =>
      rw [h, zb_one] at he
      exact congrArg some (zb_flip_index (he.trans (flipR_flipR y b).symm))
  · exact ⟨1, zb_no_collision u c 1 h₁ h₂ h₃ hp T
      (fun hT ht ha => (hdanger ⟨hT, ht, ha⟩).elim)⟩

private theorem zb_loop {d : ℕ} (hd : 1 ≤ d) (u : HRule) (y : zbWord d) {a b e : Fin d}
    (hab : a ≠ b) (hea : e ≠ a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (D : Option (Fin d))
    (hD : u.move d (hview .none ![y, flipR (flipR y a) e] y 1) = D)
    (hU : u.move d (hview .none ![flipR y b, y, flipR (flipR y a) e] (flipR y b) 1) = some b)
    (hT : zbTowards D a e) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, by decide, ![flipR y a, flipR y b, y]⟩ := by
  let P := flipR (flipR y a) e
  let A : zbConf d := ![flipR y a, flipR y b, y]
  let B : zbConf d := ![flipR y b, y, P]
  let C : zbConf d := ![y, P, y]
  let m := hdest y 1 D
  have hAB : zbNext u A 1 = B := by
    have ho (x : zbWord d) :
        (∃ r, A r = x) ↔ ∃ r, (![flipR y a, y, flipR y b] : zbConf d) r = x := by
      rw [exists_fin3_eq_iff, exists_fin3_eq_iff]
      change (flipR y a = x ∨ flipR y b = x ∨ y = x) ↔
        (flipR y a = x ∨ y = x ∨ flipR y b = x)
      tauto
    have he := zb_view_occ A ![flipR y a, y, flipR y b] (flipR y a) 1 ho
    have hm : zbDest u A 1 = P := by
      change hdest (flipR y a) 1 (u.move d (hview .none A (flipR y a) 1)) = P
      rw [he, hE, zb_one]
    change (![flipR y b, y, zbDest u A 1] : zbConf d) = B
    rw [hm]
  have hBC : zbNext u B 1 = C := by
    have hm : zbDest u B 1 = y := by
      change hdest (flipR y b) 1 (u.move d (hview .none B (flipR y b) 1)) = y
      rw [show u.move d (hview .none B (flipR y b) 1) = some b from hU,
        zb_one, flipR_flipR]
    change (![y, P, zbDest u B 1] : zbConf d) = C
    rw [hm]
  have hCA : ∃ σ : Equiv.Perm (Fin d), zbNext u C 1 = fun r => zbMap m y σ (A r) := by
    have ho (x : zbWord d) :
        (∃ r, C r = x) ↔ ∃ r, (![y, P] : Fin 2 → zbWord d) r = x := by
      rw [exists_fin3_eq_iff, exists_fin2_eq_iff]
      change (y = x ∨ P = x ∨ y = x) ↔ (y = x ∨ P = x)
      tauto
    have he := zb_view_occ C ![y, P] y 1 ho
    have hm : zbDest u C 1 = m := by
      change hdest y 1 (u.move d (hview .none C y 1)) = hdest y 1 D
      rw [he, hD]
    have hmid : ∃ i j, i ≠ j ∧ flipR m i = P ∧ flipR m j = y := by
      rcases hT with h | h
      · have hh : m = flipR y a := by dsimp only [m]; rw [h, zb_one]
        exact ⟨e, a, hea, by rw [hh], by rw [hh, flipR_flipR]⟩
      · have hh : m = flipR y e := by dsimp only [m]; rw [h, zb_one]
        exact ⟨a, e, Ne.symm hea, by rw [hh, zb_flip_comm], by rw [hh, flipR_flipR]⟩
    obtain ⟨i, j, hij, hi, hj⟩ := hmid
    obtain ⟨σ, hσa, hσb⟩ := exists_perm_two hab hij
    refine ⟨σ, ?_⟩
    change (![P, y, zbDest u C 1] : zbConf d) = _
    rw [hm]
    funext r
    fin_cases r
    · change P = zbMap m y σ (flipR y a)
      rw [zb_map_flip, zb_map_base, hσa, hi]
    · change y = zbMap m y σ (flipR y b)
      rw [zb_map_flip, zb_map_base, hσb, hj]
    · exact (zb_map_base m y σ).symm
  let good (c : zbConf d) := ∃ q : zbWord d, ∃ π : Equiv.Perm (Fin d),
    c = (fun r => zbMap q y π (A r)) ∨
    c = (fun r => zbMap q y π (B r)) ∨
    c = (fun r => zbMap q y π (C r))
  have hgood : good A := ⟨y, 1, Or.inl (funext fun r => (zb_map_id y (A r)).symm)⟩
  refine zb_invariant hd u A good hgood ?_ ?_
  · intro c hc
    obtain ⟨q, π, (rfl | rfl | rfl)⟩ := hc
    · exact ⟨π, q, π, Or.inr (Or.inl (by rw [zb_next_map, hAB]))⟩
    · exact ⟨π, q, π, Or.inr (Or.inr (by rw [zb_next_map, hBC]))⟩
    · obtain ⟨σ, hσ⟩ := hCA
      refine ⟨π, zbMap q y π m, σ.trans π, Or.inl ?_⟩
      rw [zb_next_map, hσ]
      exact funext (fun r => zb_map_comp q m y (A r) π σ)
  · intro c hc
    obtain ⟨q, π, (rfl | rfl | rfl)⟩ := hc
    · exact ⟨0, 2, fun h => zb_flip_ne y a (zb_map_inj q y π h)⟩
    · exact ⟨0, 1, fun h => zb_flip_ne y b (zb_map_inj q y π h)⟩
    · exact ⟨1, 0, fun h =>
        zb_two_ne (⟨a, e, Ne.symm hea, rfl⟩ : zbTwo y P) (zb_map_inj q y π h)⟩

/-- At the view `Z`, the robot at z moves back to the centre y. -/
theorem path3_bad_endOut_high_cOut_tOut_qStay_rOut_zBack (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some f)
    (g : Fin d) (hga : g ≠ a) (hgb : g ≠ b) (hgf : g ≠ f) (hT : u.move d (hview .none ![flipR y a, flipR y b, flipR y f] (flipR y a) 1) = some g)
    (hQ : u.move d (hview .none ![flipR (flipR y a) g, flipR y b, flipR y f] (flipR y b) 1) = none)
    (h : Fin d) (hha : h ≠ a) (hhb : h ≠ b) (hhf : h ≠ f) (hhg : h ≠ g)
    (hR : u.move d (hview .none ![flipR (flipR y a) g, flipR y b, flipR y f] (flipR (flipR y a) g) 1) = some h)
    (hZ : u.move d (hview .none ![flipR (flipR (flipR y a) g) h, flipR y b, flipR y f] (flipR y b) 1) = some b) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  let A : zbConf d := ![flipR y a, flipR y b, y]
  let P := flipR (flipR y a) e
  let D := u.move d (hview .none ![y, P] y 1)
  let U := u.move d (hview .none ![flipR y b, y, P] (flipR y b) 1)
  refine ⟨3, by decide, A, ?_, ⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩, ?_⟩
  · intro j
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl rfl)
  · by_cases hbad : zbTowards D a e ∧ U = some b
    · exact zb_loop hd u y hab hea hE D rfl hbad.2 hbad.1
    · apply zb_invariant hd u A (zbSafe (zbTowards D a e))
      · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
        · exact (hab (zb_flip_index h)).elim
        · exact (zb_flip_ne y a h).elim
        · exact (zb_flip_ne y b h).elim
      · exact zb_safe_step u y hab hea heb hfa hfb hE hC D U rfl rfl hbad
      · intro c hc
        by_cases he : c 0 = c 1
        · exact ⟨0, 2, (hc.1 he).1⟩
        · exact ⟨0, 1, he⟩

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOutTFQStayROutZBack

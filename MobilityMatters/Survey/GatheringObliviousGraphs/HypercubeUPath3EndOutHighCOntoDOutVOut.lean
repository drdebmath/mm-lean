module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Doutviewbit
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.DupDoutrangetwo
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.OutFar

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, the endpoint leaves the square, dimension at least 4, the centre moves onto an endpoint, the distance-2 pair leaves the square, the distance-3 pair moves away

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #1484
(`path3_bad_endOut_high_cOnto_dOut`, `HypercubeUPath3EndOutHighCOntoDOut.lean`), split by the
answer `V` of the rule at the distance-3 pair (robot at `flipR y b`, frame `1`, occupied
`flipR y b`, `flipR (flipR y a) g`); `V = none` is proved there.

Proof idea: the adversary keeps two robots on words at distance at least `2` forever.  When the
active robot would destroy this, the occupied words form a three-node path with the active robot
at an endpoint, or a distance-2 pair; a frame aligning that shape with the stub's views `hE`
(endpoint leaves along `e`) or `hD` (pair robot leaves along `g`) makes the robot step along a
fresh direction, to distance `3` from its far partner.  Only `hE` and `hD` are used, so the answer
`V` at the distance-3 pair is irrelevant to this proof.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, centre onto an endpoint, distance-2 pair leaves the square, distance-3 pair moves along `f ∉ {a, b, g}` | `path3_bad_endOut_high_cOnto_dOut_vOut` | PROVED (this case of Corollary 1) |
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOntoDOutVOut

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-- The words `p` and `q` are **far**: they differ in two distinct coordinates (shared `outFar`). -/
abbrev vOutFar {d : ℕ} (p q : Fin d → Bool) : Prop :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.OutFar.outFar p q

/-- Being far is symmetric. -/
private theorem vOut_far_symm {d : ℕ} {p q : Fin d → Bool} (h : vOutFar p q) :
    vOutFar q p := by
  obtain ⟨i, j, hij, hi, hj⟩ := h
  exact ⟨i, j, hij, hi.symm, hj.symm⟩

/-- No word is far from itself. -/
private theorem vOut_far_irrefl {d : ℕ} (p : Fin d → Bool) : ¬ vOutFar p p := by
  rintro ⟨i, j, hij, hi, hj⟩
  exact hi rfl

/-- A word is not far from its neighbour `flipR p i` (they differ only at `i`). -/
private theorem vOut_not_far_flip {d : ℕ} (p : Fin d → Bool) (i : Fin d) :
    ¬ vOutFar (flipR p i) p :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.OutFar.outFar_flip p i

/-- Two words that are not far are equal or adjacent: `p = q` or `p = flipR q i` for some `i`. -/
private theorem vOut_eq_or_flip {d : ℕ} {p q : Fin d → Bool} (h : ¬ vOutFar p q) :
    p = q ∨ ∃ i, p = flipR q i :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.OutFar.out_eq_or_flip h

/-- Two distinct neighbours `flipR p i`, `flipR p j` (`i ≠ j`) of a node are far (distance `2`). -/
private theorem vOut_far_neighbors {d : ℕ} (p : Fin d → Bool) (i j : Fin d)
    (hij : i ≠ j) : vOutFar (flipR p i) (flipR p j) := by
  refine ⟨i, j, hij, ?_, ?_⟩
  · rw [flipR_self, flipR_of_ne p hij]
    cases p i <;> decide
  · rw [flipR_of_ne p hij.symm, flipR_self]
    cases p j <;> decide

/-- For pairwise distinct `i, j, n`, the words `flipR p n` and `flipR (flipR p i) j` are far
(they differ at `i` and at `j`; in fact they are at distance `3`).  This is the step that keeps
the adversary's invariant after the active robot leaves along a fresh direction `n`. -/
private theorem vOut_far_after_flip {d : ℕ} (p : Fin d → Bool) (i j n : Fin d)
    (hij : i ≠ j) (hin : i ≠ n) (hjn : j ≠ n) :
    vOutFar (flipR p n) (flipR (flipR p i) j) := by
  refine ⟨i, j, hij, ?_, ?_⟩
  · rw [flipR_of_ne p hin, flipR_of_ne _ hij, flipR_self]
    cases p i <;> decide
  · rw [flipR_of_ne p hjn, flipR_self, flipR_of_ne p hij.symm]
    cases p j <;> decide

/-- The frame `hframe p π` turns a flip of the frame coordinate `i` into a flip of the node
coordinate `π i`. -/
private theorem vOut_frame_flip {d : ℕ} (p z : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) (i : Fin d) :
    hframe p π (flipR z i) = flipR (hframe p π z) (π i) :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.OutFar.frame_flip p z π i

/-- The unit word `e_i` of the frame of a robot at `p` is its neighbour `flipR p (π i)`: the
answer `some i` moves the robot along the coordinate `π i`. -/
private theorem vOut_frame_unit {d : ℕ} (p : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) (i : Fin d) :
    hframe p π (unitW i) = flipR p (π i) := by
  have h : flipR (fun _ : Fin d => false) i = unitW i := by
    funext l
    by_cases hl : l = i <;> simp [flipR, unitW, hl]
  rw [← h, vOut_frame_flip, hframe_zero]

/-- Without multiplicity detection (`.none`) the view at the frame word `z` is `1` if some robot
stands at `hframe p π z` and `0` otherwise. -/
private theorem vOut_view_bit {d k : ℕ} (c : Fin k → (Fin d → Bool)) (p : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) (z : Fin d → Bool) :
    hview .none c p π z = if ∃ r, c r = hframe p π z then 1 else 0 := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Doutviewbit.hview_none_bit c p π z

/-- If the occupied words are `p`, (when `mid` holds) `flipR p (π a)`, and
`flipR (flipR p (π a)) (π b)`, then, in the frame `π` of the robot at `p`, the occupied frame words
are `0`, (when `mid`) `e_a`, and `e_a + e_b`. -/
private theorem vOut_view_marks {d k : ℕ} {c : Fin k → (Fin d → Bool)}
    {p : Fin d → Bool} {π : Equiv.Perm (Fin d)} {a b : Fin d} (mid : Prop)
    (hr : ∀ w, (∃ r, c r = w) ↔
      w = p ∨ (mid ∧ w = flipR p (π a)) ∨ w = flipR (flipR p (π a)) (π b))
    (z : Fin d → Bool) :
    (∃ r, c r = hframe p π z) ↔
      z = (fun _ => false) ∨ (mid ∧ z = unitW a) ∨ z = flipR (unitW a) b :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.OutFar.out_view_marks mid hr z

/-- Two configurations whose occupied words have the same shape `p`, (if `mid`) `p + π a`,
`p + π a + π b` relative to the observing robot and its frame give the same view (no
multiplicity, so only the occupied set matters, not the numbers of robots). -/
private theorem vOut_same_view {d k l : ℕ} {c : Fin k → (Fin d → Bool)}
    {c' : Fin l → (Fin d → Bool)} {p p' : Fin d → Bool}
    {π π' : Equiv.Perm (Fin d)} {a b : Fin d} {mid : Prop}
    (hr : ∀ w, (∃ r, c r = w) ↔
      w = p ∨ (mid ∧ w = flipR p (π a)) ∨ w = flipR (flipR p (π a)) (π b))
    (hr' : ∀ w, (∃ r, c' r = w) ↔
      w = p' ∨ (mid ∧ w = flipR p' (π' a)) ∨ w = flipR (flipR p' (π' a)) (π' b)) :
    hview .none c p π = hview .none c' p' π' := by
  funext z
  have h := (vOut_view_marks mid hr z).trans (vOut_view_marks mid hr' z).symm
  rw [vOut_view_bit c p π z, vOut_view_bit c' p' π' z]
  by_cases hz : ∃ r, c r = hframe p π z
  · rw [if_pos hz, if_pos (h.mp hz)]
  · rw [if_neg hz, if_neg (fun hz' => hz (h.mpr hz'))]

/-- The occupied words of `![x, y]` are `x` and `y`. -/
private theorem vOut_range_two {α : Type*} (x y w : α) :
    (∃ r : Fin 2, (![x, y] : Fin 2 → α) r = w) ↔ w = x ∨ w = y :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.DupDoutrangetwo.range_two x y w

/-- The occupied words of `![x, y, z]` are `x`, `y` and `z`. -/
private theorem vOut_range_three {α : Type*} (x y z w : α) :
    (∃ r : Fin 3, (![x, y, z] : Fin 3 → α) r = w) ↔ w = x ∨ w = y ∨ w = z :=
  MobilityMatters.Survey.GatheringObliviousGraphs.Shared.DupDoutrangetwo.range_three x y z w

/-- The adversary's **invariant**: some two robots stand on far words (distance at least `2`).
It implies the robots are not gathered. -/
def vOutSpread {d k : ℕ} (c : Fin k → (Fin d → Bool)) : Prop :=
  ∃ r l, vOutFar (c r) (c l)

/-- One round-robin round: only the robot `r` is active, it reads its view through the frame `π`
and moves by the rule `u`; the other robots stay. -/
def vOutNext {d k : ℕ} (u : HRule) (c : Fin k → (Fin d → Bool))
    (r : Fin k) (π : Equiv.Perm (Fin d)) : Fin k → (Fin d → Bool) :=
  fun l => if l = r then hdest (c r) π (u.move d (hview .none c (c r) π)) else c l

/-- **The adversary keeps two robots far apart** (the inductive step).  Assume the rule `u`
sends the endpoint of the three-node path `{flipR y a, y, flipR y b}` (robot at `flipR y a`, frame
`1`) along `e ∉ {a, b}` (`hE`) and a robot of the distance-2 pair `{flipR y a, flipR y b}` (robot
at `flipR y a`, frame `1`) along `g ∉ {a, b}` (`hD`).  Then for any configuration `c` with two
far robots and any active robot `r`, some frame `π` keeps two robots far after `r` moves.

Proof: if the identity frame already works, take it.  Otherwise the robot `r` (at `p`) is far
from some robot `l`, under the identity frame it moves to a neighbour `s = flipR p i`, and every
other robot stands on `s` or on `c l = flipR s j` with `j ≠ i`.  So the occupied words are
`p`, `s`, `c l` (a three-node path with `p` an endpoint) or `p`, `c l` (a distance-2 pair).  Choose
`π` with `π a = i`, `π b = j` (`exists_perm_two`); then the view of `r` equals the view of `hE`,
resp. `hD` (`vOut_same_view`), so `r` moves along `π n` with `n ∉ {a, b}`, to a word at distance
`3` from `c l` (`vOut_far_after_flip`). -/
private theorem vOut_preserve {d k : ℕ} (u : HRule) (y : Fin d → Bool)
    (a b e g : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hga : g ≠ a) (hgb : g ≠ b)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hD : u.move d (hview .none ![flipR y a, flipR y b] (flipR y a) 1) = some g)
    (c : Fin k → (Fin d → Bool)) (r : Fin k) (hc : vOutSpread c) :
    ∃ π : Equiv.Perm (Fin d), vOutSpread (vOutNext u c r π) := by
  classical
  let c₁ := vOutNext u c r 1
  by_cases h₁ : vOutSpread c₁
  · exact ⟨1, h₁⟩
  have hbad (l m : Fin k) : ¬ vOutFar (c₁ l) (c₁ m) :=
    fun h => h₁ ⟨l, m, h⟩
  have hidle (l : Fin k) (hl : l ≠ r) : c₁ l = c l := by
    simp [c₁, vOutNext, hl]
  obtain ⟨l, hl, hfar⟩ : ∃ l, l ≠ r ∧ vOutFar (c r) (c l) := by
    obtain ⟨m, n, hmn⟩ := hc
    by_cases hm : m = r
    · subst m
      refine ⟨n, ?_, hmn⟩
      rintro rfl
      exact vOut_far_irrefl _ hmn
    · by_cases hn : n = r
      · subst n
        exact ⟨m, hm, vOut_far_symm hmn⟩
      · exact False.elim (hbad m n (by rwa [hidle m hm, hidle n hn]))
  let p := c r
  let s := hdest p 1 (u.move d (hview .none c p 1))
  have hactive : c₁ r = s := by
    simp [c₁, vOutNext, s, p]
  have hsfar : ¬ vOutFar (c l) s := by
    simpa only [hidle l hl, hactive] using hbad l r
  obtain ⟨i, hsi⟩ : ∃ i, s = flipR p i := by
    cases hmove : u.move d (hview .none c p 1) with
    | none =>
      have hs : s = p := by
        change hdest p 1 (u.move d (hview .none c p 1)) = p
        simp only [hmove, hdest]
      exact False.elim (hsfar (by rw [hs]; exact vOut_far_symm hfar))
    | some i =>
      refine ⟨i, ?_⟩
      change hdest p 1 (u.move d (hview .none c p 1)) = flipR p i
      have hone : (1 : Equiv.Perm (Fin d)) i = i := rfl
      simpa only [hmove, hdest, hone] using vOut_frame_unit p 1 i
  rcases vOut_eq_or_flip hsfar with hls | ⟨j, hqj⟩
  · exact False.elim (vOut_not_far_flip p i (by
      simpa only [hls, hsi] using vOut_far_symm hfar))
  have hq : c l = flipR (flipR p i) j := by
    simpa only [hsi] using hqj
  have hij : i ≠ j := by
    intro he
    subst j
    have heq : c l = p := hq.trans (flipR_flipR p i)
    exact vOut_far_irrefl p (by simpa only [heq] using hfar)
  have hidle_range (m : Fin k) (hm : m ≠ r) : c m = s ∨ c m = c l := by
    have hms : ¬ vOutFar (c m) s := by
      simpa only [hidle m hm, hactive] using hbad m r
    rcases vOut_eq_or_flip hms with he | ⟨n, hn⟩
    · exact Or.inl he
    · by_cases hnj : n = j
      · exact Or.inr ((congrArg (flipR s) hnj ▸ hn).trans hqj.symm)
      · exfalso
        apply hbad m l
        rw [hidle m hm, hidle l hl, hn, hqj]
        exact vOut_far_neighbors s n j hnj
  obtain ⟨π, ha, hb⟩ := exists_perm_two hab hij
  have hsπ : flipR p (π a) = s := by simpa only [ha] using hsi.symm
  have hqπ : flipR (flipR p (π a)) (π b) = c l := by
    simpa only [ha, hb] using hq.symm
  obtain ⟨n, hna, hnb, hn⟩ :
      ∃ n, n ≠ a ∧ n ≠ b ∧ u.move d (hview .none c p π) = some n := by
    by_cases hmid : ∃ m, m ≠ r ∧ c m = s
    · have hr (w : Fin d → Bool) : (∃ m, c m = w) ↔ w = p ∨ w = s ∨ w = c l := by
        constructor
        · rintro ⟨m, rfl⟩
          by_cases hm : m = r
          · exact Or.inl (congrArg c hm)
          · exact Or.inr (hidle_range m hm)
        · rintro (rfl | rfl | rfl)
          · exact ⟨r, rfl⟩
          · obtain ⟨m, _, hm⟩ := hmid
            exact ⟨m, hm⟩
          · exact ⟨l, rfl⟩
      have hv : hview .none c p π = hview .none ![flipR y a, y, flipR y b] (flipR y a) 1 := by
        apply vOut_same_view (a := a) (b := b) (mid := True)
        · intro w
          rw [hqπ, hsπ]
          simpa only [true_and] using hr w
        · intro w
          change _ ↔ w = flipR y a ∨ (True ∧ w = flipR (flipR y a) a) ∨
            w = flipR (flipR (flipR y a) a) b
          simpa only [true_and, flipR_flipR] using vOut_range_three (flipR y a) y (flipR y b) w
      exact ⟨e, hea, heb, hv.symm ▸ hE⟩
    · have hr (w : Fin d → Bool) : (∃ m, c m = w) ↔ w = p ∨ w = c l := by
        constructor
        · rintro ⟨m, rfl⟩
          by_cases hm : m = r
          · exact Or.inl (congrArg c hm)
          · exact Or.inr ((hidle_range m hm).resolve_left (fun he => hmid ⟨m, hm, he⟩))
        · rintro (rfl | rfl)
          · exact ⟨r, rfl⟩
          · exact ⟨l, rfl⟩
      have hv : hview .none c p π = hview .none ![flipR y a, flipR y b] (flipR y a) 1 := by
        apply vOut_same_view (a := a) (b := b) (mid := False)
        · intro w
          rw [hqπ]
          simpa only [false_and, false_or] using hr w
        · intro w
          change _ ↔ w = flipR y a ∨ (False ∧ w = flipR (flipR y a) a) ∨
            w = flipR (flipR (flipR y a) a) b
          simpa only [false_and, false_or, flipR_flipR] using
            vOut_range_two (flipR y a) (flipR y b) w
      exact ⟨g, hga, hgb, hv.symm ▸ hD⟩
  have hin : i ≠ π n := by
    intro he
    exact hna (π.injective (he.symm.trans ha.symm))
  have hjn : j ≠ π n := by
    intro he
    exact hnb (π.injective (he.symm.trans hb.symm))
  refine ⟨π, r, l, ?_⟩
  simp only [vOutNext, if_pos rfl, if_neg hl]
  change vOutFar (hdest p π (u.move d (hview .none c p π))) (c l)
  rw [hn, hdest, vOut_frame_unit, hq]
  exact vOut_far_after_flip p i j (π n) hij hin hjn

/-- The robot active at round `t`: `t mod k`, the cyclic order `0, 1, …, k - 1`. -/
def vOut_active (k : ℕ) (hk : 1 ≤ k) (t : ℕ) : Fin k :=
  ⟨t % k, Nat.mod_lt _ hk⟩

open MobilityMatters.Schedule in
/-- The round-robin schedule activating the single robot `vOut_active k hk t` at round `t`. -/
def vOut_schedule (k : ℕ) (hk : 1 ≤ k) : RoundSchedule (Fin k) :=
  fun t => {vOut_active k hk t}

open MobilityMatters.Schedule in
/-- The cyclic schedule is sequential and round robin in the order `1` (the identity), so the
model `axes_hypercube_rr` admits it. -/
private theorem vOut_schedule_ok (k : ℕ) (hk : 1 ≤ k) :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order (vOut_schedule k hk) := by
  show IsSequential (vOut_schedule k hk) ∧ RoundRobin (vOut_schedule k hk)
  refine ⟨⟨fun t => ⟨vOut_active k hk t, rfl⟩, fun a t => ?_⟩, ⟨1, fun t j hj => ?_⟩⟩
  · refine ⟨t * k + a.val, by nlinarith, ?_⟩
    show a ∈ ({vOut_active k hk (t * k + a.val)} : Set (Fin k))
    rw [Set.mem_singleton_iff]
    ext
    simp [vOut_active, Nat.add_comm (t * k), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
  · show ({vOut_active k hk t} : Set (Fin k)) = {(1 : Equiv.Perm (Fin k)) j}
    congr 1
    ext
    simp [vOut_active, hj]

/-- **[Cicerone2025Gathering] Corollary 1 p.8, the case of this file.**  On `Q_d`, `d ≥ 4`
(`hd4`; `hd` is the engine's `1 ≤ d`), for a rule `u` whose answers, each read by the robot at the
named word in the frame `1` (the identity permutation) and without multiplicity detection, are:
* `hA`: a robot of the adjacent pair `{y, flipR y a}` at `y` moves along `a` (onto the other robot);
* `hE`: the endpoint `flipR y a` of the three-node path `{flipR y a, y, flipR y b}` leaves the
  square of `a, b`, along `e ∉ {a, b}`;
* `hC`: the centre `y` of that path moves along `a` or `b`, onto an endpoint;
* `hD`: a robot of the distance-2 pair `{flipR y a, flipR y b}` at `flipR y a` leaves the square,
  along `g ∉ {a, b}`;
* `hV`: a robot of the distance-3 pair `{flipR y b, flipR (flipR y a) g}` at `flipR y b` moves
  along `f ∉ {a, b, g}`;
some placement of the occupancy `{flipR y a, y, flipR y b}` (a `P₃`: three robots, one per word)
is not gathered by `u` under the model `axes_hypercube_rr` ("an occupancy is gatherable if one
algorithm gathers all its placements", §3 p.4).

Proof: the adversary runs the cyclic round-robin order `0, 1, 2` and chooses each frame with
`vOut_preserve`, so two robots stay on far words (`vOutSpread`) in every round and the robots are
never gathered (`not_gathers_of_forall`).  The proof uses only `hE`, `hD` and the distinctness
hypotheses `hab`, `hea`, `heb`, `hga`, `hgb`; `hA`, `hC`, `hV`, `hfa`, `hfb`, `hfg` and `hd4` are
not used (they record the case of the split of #1484 that this file closes). -/
theorem path3_bad_endOut_high_cOnto_dOut_vOut (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some a ∨
      u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = some b)
    (g : Fin d) (hga : g ≠ a) (hgb : g ≠ b)
    (hD : u.move d (hview .none ![flipR y a, flipR y b] (flipR y a) 1) = some g)
    (f : Fin d) (hfa : f ≠ a) (hfb : f ≠ b) (hfg : f ≠ g)
    (hV : u.move d (hview .none ![flipR y b, flipR (flipR y a) g] (flipR y b) 1) = some f) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  classical
  have hk : 1 ≤ (3 : ℕ) := by decide
  let c : Fin 3 → (Fin d → Bool) := ![flipR y a, y, flipR y b]
  have hstart : vOutSpread c := ⟨0, 2, vOut_far_neighbors y a b hab⟩
  have good (p : Fin 3 → (Fin d → Bool)) (r : Fin 3) (hp : vOutSpread p) :
      ∃ π : Equiv.Perm (Fin d), vOutSpread (vOutNext u p r π) :=
    vOut_preserve u y a b e g hab hea heb hga hgb hE hD p r hp
  let active := vOut_active 3 hk
  let frame (p : Fin 3 → (Fin d → Bool)) (r : Fin 3) : Equiv.Perm (Fin d) :=
    if hp : vOutSpread p then Classical.choose (good p r hp) else 1
  let pos : ℕ → Fin 3 → (Fin d → Bool) :=
    Nat.rec c (fun t p => vOutNext u p (active t) (frame p (active t)))
  have hstep (t : ℕ) :
      pos (t + 1) = vOutNext u (pos t) (active t) (frame (pos t) (active t)) := rfl
  have hpos (t : ℕ) : vOutSpread (pos t) := by
    induction t with
    | zero => exact hstart
    | succ t ih =>
      change vOutSpread (vOutNext u (pos t) (active t) (frame (pos t) (active t)))
      simpa only [frame, dif_pos ih] using Classical.choose_spec (good (pos t) (active t) ih)
  refine ⟨3, hk, c, ?_, ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ?_⟩
  · intro j
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · intro hsol
    let run : HExecution Models.axes_hypercube_rr ⟨d, hd, 3, hk, c⟩ u :=
      { pos := pos
        active := vOut_schedule 3 hk
        frame := fun t _ => frame (pos t) (active t)
        start := rfl
        step_active := by
          intro t j hj
          change j ∈ ({active t} : Set (Fin 3)) at hj
          have he : j = active t := Set.mem_singleton_iff.mp hj
          subst j
          change pos (t + 1) (active t) = hdest (pos t (active t)) (frame (pos t) (active t))
            (u.move d (hview .none (pos t) (pos t (active t)) (frame (pos t) (active t))))
          calc
            pos (t + 1) (active t) =
                vOutNext u (pos t) (active t) (frame (pos t) (active t)) (active t) :=
              congrFun (hstep t) (active t)
            _ = _ := by
              unfold vOutNext
              exact if_pos (show active t = active t from rfl)
        step_idle := by
          intro t j hj
          change j ∉ ({active t} : Set (Fin 3)) at hj
          have he : j ≠ active t := fun h => hj (Set.mem_singleton_iff.mpr h)
          change pos (t + 1) j = pos t j
          calc
            pos (t + 1) j =
                vOutNext u (pos t) (active t) (frame (pos t) (active t)) j :=
              congrFun (hstep t) j
            _ = _ := by
              unfold vOutNext
              exact if_neg he
        sched := vOut_schedule_ok 3 hk }
    have hnever (t : ℕ) : ¬ Gathered (pos t) := by
      intro hg
      obtain ⟨i, j, hij⟩ := hpos t
      have he : pos t i = pos t j := by
        first
        | exact hg i j
        | obtain ⟨w, hw⟩ := hg
          first
          | exact (hw i).trans (hw j).symm
          | exact (hw i).symm.trans (hw j)
      exact vOut_far_irrefl _ (by simpa only [he] using hij)
    exact (not_gathers_of_forall hnever) (hsol.2 run)

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCOntoDOutVOut

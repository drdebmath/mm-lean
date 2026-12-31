module

public import MobilityMatters.Survey.GatheringObliviousGraphs.Models.HypercubeRr
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.T0HviewNone
public import MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

@[expose] public section

/-!
# Hypercubes, round robin: a three-node path, the endpoint leaves the square, dimension at least 4, the centre stays twice, the endpoint `flipR y b` stays, then the robot at `flipR (flipR y a) e` moves along `b`

Source: [Cicerone2025Gathering] Theorem 3 p.7, Corollary 1 p.8, §5.2 p.9, §3 p.4 (an occupancy
is gatherable if one algorithm gathers all its placements).  Subtask of #1610
(`path3_bad_endOut_high_cStay_yStay_zStay`, `HypercubeUPath3EndOutHighCStayY0Z0.lean`), split by
the answer `X` of the rule at the moved endpoint `flipR (flipR y a) e` (frame `1`) in `Q1`:
occupied `flipR (flipR y a) e`, `y`, `flipR y b`; relative occupancy `{0, a+e, a+b+e}`.

| Source | Lean name | Status |
| --- | --- | --- |
| Corollary 1 p.8, dimension at least 4, `Z` zStay, `X` along `b` | `path3_bad_endOut_high_cStay_yStay_zStay_xAlongB` | PROVED |

**Proof.** Three single robots `x = flipR y a, y, z = flipR y b`, round-robin order `x, y, z`,
frames `1`.  Round 0: `x` sees the view of `hE` and moves to `x' = flipR x e`, giving `Q1`.  In
`Q1` the robots at `y` and `z` stay (`hY`, `hZ`) and the robot at `x'` moves to
`x'' = flipR x' b` (`hX`), giving `Q2 = {x'', y, z}`.  `Q2` is the translate of `Q1` by the unit
word of `b` (it swaps `y` and `z` and sends `x'` to `x''`), so in `Q2` (frames `1`) the robot at
`y` sees the view of `hZ`, the robot at `z` the view of `hY` (both stay), and the robot at `x''`
the view of `hX`: it moves along `b`, back to `x'`.  The run alternates `Q1`, `Q2` with period 6,
and the robots `1, 2` stay on `y ≠ z` for ever.  `hA`, `hC`, `a ≠ b`, `e ≠ a`, `e ≠ b` and `4 ≤ d` are not needed.
-/

namespace MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCStayY0Z0XB

open MobilityMatters.Formalization
open MobilityMatters.Assemble.ObliviousGraphGathering
open MobilityMatters.Survey.GatheringObliviousGraphs
open MobilityMatters.Survey.GatheringObliviousGraphs.Shared.Helpers06

/-! ## Helpers (copied from `HypercubeUPath3EndOutHighCOutTFQStayRStay.lean` under the prefix `xb`) -/

/-- The robot activated in round `t` of the round robin `0, 1, …, k - 1`. -/
def xbActId (k : ℕ) (hk : 1 ≤ k) (t : ℕ) : Fin k := ⟨t % k, Nat.mod_lt _ hk⟩

/-- The round robin `0, 1, …, k - 1`. -/
def xbSched (k : ℕ) (hk : 1 ≤ k) : MobilityMatters.Schedule.RoundSchedule (Fin k) :=
  fun t => {xbActId k hk t}

/-- **The round robin is an admitted schedule** of `hypercube_rr` (`scheduler = sequential`,
`order = round-robin`): `xbSched k hk` activates exactly one robot per round, every robot `a` is
activated again in round `t * k + a` after any round `t` (fairness, so `IsSequential`), and in
round `t` it activates the robot `t % k`, i.e. `RoundRobin` with the identity permutation as the
fixed cyclic order. -/
theorem xbSched_ok (k : ℕ) (hk : 1 ≤ k) :
    Models.axes_hypercube_rr.scheduler.allows Models.axes_hypercube_rr.order (xbSched k hk) := by
  show MobilityMatters.Schedule.IsSequential (xbSched k hk) ∧
    RoundRobin (xbSched k hk)
  refine ⟨⟨fun t => ⟨xbActId k hk t, rfl⟩, fun a t => ?_⟩, ⟨1, fun t j hj => ?_⟩⟩
  · refine ⟨t * k + a.val, by nlinarith, ?_⟩
    show a ∈ ({xbActId k hk (t * k + a.val)} : Set (Fin k))
    rw [Set.mem_singleton_iff]
    ext
    simp [xbActId, Nat.add_comm (t * k), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]
  · show ({xbActId k hk t} : Set (Fin k)) = {(1 : Equiv.Perm (Fin k)) j}
    congr 1; ext; simp [xbActId, hj]

/-- An execution from a recursion, one robot per round in the order `0, 1, …, k - 1`. -/
def xbExec {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) (st : Fin k → Fin d → Bool) (u : HRule)
    (pos : ℕ → Fin k → Fin d → Bool) (F : ℕ → Fin k → Equiv.Perm (Fin d)) (h0 : pos 0 = st)
    (hstep : ∀ t, pos (t + 1) = Function.update (pos t) (xbActId k hk t)
      (hdest (pos t (xbActId k hk t)) (F t (xbActId k hk t))
        (u.move d (hview .none (pos t) (pos t (xbActId k hk t)) (F t (xbActId k hk t)))))) :
    HExecution Models.axes_hypercube_rr ⟨d, hd, k, hk, st⟩ u where
  pos := pos
  active := xbSched k hk
  frame := F
  start := h0
  sched := xbSched_ok k hk
  step_active t j hj := by
    have hj' : j = xbActId k hk t := hj
    subst hj'
    rw [hstep, Function.update_self]
    rfl
  step_idle t j hj := by
    have hj' : j ≠ xbActId k hk t := hj
    rw [hstep]; exact Function.update_of_ne hj' _ _

/-- Without multiplicity detection a node of the view is `1` iff it is occupied. -/
theorem xb_hview_none {d k : ℕ} (c : Fin k → Fin d → Bool) (p : Fin d → Bool)
    (π : Equiv.Perm (Fin d)) (z : Fin d → Bool) :
    hview .none c p π z = if ∃ r, c r = hframe p π z then 1 else 0 := by
  exact MobilityMatters.Survey.GatheringObliviousGraphs.Shared.T0HviewNone.hview_none c p π z

/-- The position, in the frame `(p, π)`, of the node `n`. -/
def xbTr {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) (n : Fin d → Bool) :
    Fin d → Bool :=
  fun j => xor (p (π j)) (n (π j))

/-- **Inverting the frame**: the node `n` is the image of the frame word `q` under the frame
`(p, π)` iff `q` is the position `xbTr p π n` of `n` in that frame. -/
theorem xb_hframe_iff {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) (n q : Fin d → Bool) :
    n = hframe p π q ↔ q = xbTr p π n := by
  constructor
  · intro h
    funext j
    have h1 := congrFun h (π j)
    simp only [hframe, Equiv.symm_apply_apply] at h1
    simp only [xbTr]
    revert h1
    cases p (π j) <;> cases q j <;> cases n (π j) <;> simp
  · intro h
    subst h
    funext i
    simp only [hframe, xbTr, Equiv.apply_symm_apply]
    cases p i <;> cases n i <;> simp

/-- Two configurations whose nodes have the same positions in the two frames give the same view. -/
theorem xb_view_eq {d k k' : ℕ} (c : Fin k → Fin d → Bool) (c' : Fin k' → Fin d → Bool)
    (p p' : Fin d → Bool) (π π' : Equiv.Perm (Fin d))
    (h1 : ∀ r, ∃ r', xbTr p π (c r) = xbTr p' π' (c' r'))
    (h2 : ∀ r', ∃ r, xbTr p' π' (c' r') = xbTr p π (c r)) :
    hview .none c p π = hview .none c' p' π' := by
  funext q
  rw [xb_hview_none, xb_hview_none]
  have e : (∃ r, c r = hframe p π q) ↔ (∃ r', c' r' = hframe p' π' q) := by
    simp only [xb_hframe_iff]
    constructor
    · rintro ⟨r, hr⟩
      obtain ⟨r', h⟩ := h1 r
      exact ⟨r', hr.trans h⟩
    · rintro ⟨r', hr⟩
      obtain ⟨r, h⟩ := h2 r'
      exact ⟨r, hr.trans h⟩
  by_cases hz : ∃ r, c r = hframe p π q
  · simp only [hz, e.mp hz, ite_true]
  · have hz' : ¬ ∃ r', c' r' = hframe p' π' q := fun h' => hz (e.mpr h')
    simp only [hz, hz', ite_false]

/-- Every robot sits at the origin of its own frame: the position of `p` in the frame `(p, π)`
does not depend on `p` or `π` (it is the all-`false` word). Used to match the viewing robot's own
node in `xb_view_eq`. -/
theorem xb_tr_self {d : ℕ} (p : Fin d → Bool) (π : Equiv.Perm (Fin d)) (p' : Fin d → Bool)
    (π' : Equiv.Perm (Fin d)) : xbTr p π p = xbTr p' π' p' := by
  funext j
  simp [xbTr]

/-- With the identity frame `1`, the answer `some g` moves the robot at `p` along the coordinate
`g`, to `flipR p g`. -/
theorem xb_hdest_one {d : ℕ} (p : Fin d → Bool) (g : Fin d) : hdest p 1 (some g) = flipR p g := by
  funext j
  rfl

/-- In the identity frame `1`, two positions agree if the coordinatewise `xor`s agree: the
position of `n` seen from `p` is `p ⊕ n`. -/
theorem xb_tr_one {d : ℕ} (p n p' n' : Fin d → Bool) (h : ∀ j, xor (p j) (n j) = xor (p' j) (n' j)) :
    xbTr p 1 n = xbTr p' 1 n' :=
  funext h

/-- **The lasso**: `x` moves along `e` to `x'`, then the robot alternates `x'`, `x''` along `b`
while the robots at `y` and `z` stay. -/
theorem xb_core (u : HRule) {d : ℕ} (hd : 1 ≤ d) (e b : Fin d) (x x' x'' y z : Fin d → Bool)
    (hyz : y ≠ z)
    (h0 : u.move d (hview .none ![x, y, z] x 1) = some e) (hx0 : flipR x e = x')
    (h1 : u.move d (hview .none ![x', y, z] x' 1) = some b) (hx1 : flipR x' b = x'')
    (h2 : u.move d (hview .none ![x'', y, z] x'' 1) = some b) (hx2 : flipR x'' b = x')
    (s1y : u.move d (hview .none ![x', y, z] y 1) = none)
    (s1z : u.move d (hview .none ![x', y, z] z 1) = none)
    (s2y : u.move d (hview .none ![x'', y, z] y 1) = none)
    (s2z : u.move d (hview .none ![x'', y, z] z 1) = none) (hk : 1 ≤ 3) :
    ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, 3, hk, ![x, y, z]⟩ := by
  intro hs
  let X : ℕ → Fin d → Bool := fun t => if t = 0 then x else if (t + 2) / 3 % 2 = 1 then x' else x''
  let pos : ℕ → Fin 3 → Fin d → Bool := fun t => ![X t, y, z]
  let F : ℕ → Fin 3 → Equiv.Perm (Fin d) := fun _ _ => 1
  have hv : ∀ t, t ≠ 0 → X t = x' ∨ X t = x'' := by
    intro t ht
    show (if t = 0 then x else if (t + 2) / 3 % 2 = 1 then x' else x'') = x' ∨
      (if t = 0 then x else if (t + 2) / 3 % 2 = 1 then x' else x'') = x''
    rw [ite_eq_right ht]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hsy : ∀ t, t ≠ 0 → u.move d (hview .none ![X t, y, z] y 1) = none := by
    intro t ht
    rcases hv t ht with h | h <;> rw [h] <;> assumption
  have hsz : ∀ t, t ≠ 0 → u.move d (hview .none ![X t, y, z] z 1) = none := by
    intro t ht
    rcases hv t ht with h | h <;> rw [h] <;> assumption
  have hstep : ∀ t, pos (t + 1) = Function.update (pos t) (xbActId 3 hk t)
      (hdest (pos t (xbActId 3 hk t)) (F t (xbActId 3 hk t))
        (u.move d (hview .none (pos t) (pos t (xbActId 3 hk t)) (F t (xbActId 3 hk t))))) := by
    intro t
    show ![X (t + 1), y, z] = Function.update ![X t, y, z] (xbActId 3 hk t)
      (hdest (![X t, y, z] (xbActId 3 hk t)) 1
        (u.move d (hview .none ![X t, y, z] (![X t, y, z] (xbActId 3 hk t)) 1)))
    have hmod : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hmod with h | h | h
    · have ha : xbActId 3 hk t = 0 := Fin.ext h
      rw [ha]
      by_cases ht0 : t = 0
      · subst ht0
        have e1 : X 0 = x := rfl
        have e2 : X (0 + 1) = x' := by
          show (if 0 + 1 = 0 then x else if (0 + 1 + 2) / 3 % 2 = 1 then x' else x'') = x'
          rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        rw [e1, e2]
        show ![x', y, z] = Function.update ![x, y, z] 0 (hdest x 1 (u.move d (hview .none ![x, y, z] x 1)))
        rw [h0, xb_hdest_one, hx0]
        funext r; fin_cases r <;> rfl
      · by_cases hp : (t + 2) / 3 % 2 = 1
        · have e1 : X t = x' := by
            show (if t = 0 then x else if (t + 2) / 3 % 2 = 1 then x' else x'') = x'
            rw [ite_eq_right ht0, ite_eq_left hp]
          have e2 : X (t + 1) = x'' := by
            show (if t + 1 = 0 then x else if (t + 1 + 2) / 3 % 2 = 1 then x' else x'') = x''
            rw [ite_eq_right (by omega), ite_eq_right (by omega)]
          rw [e1, e2]
          show ![x'', y, z] = Function.update ![x', y, z] 0
            (hdest x' 1 (u.move d (hview .none ![x', y, z] x' 1)))
          rw [h1, xb_hdest_one, hx1]
          funext r; fin_cases r <;> rfl
        · have e1 : X t = x'' := by
            show (if t = 0 then x else if (t + 2) / 3 % 2 = 1 then x' else x'') = x''
            rw [ite_eq_right ht0, ite_eq_right hp]
          have e2 : X (t + 1) = x' := by
            show (if t + 1 = 0 then x else if (t + 1 + 2) / 3 % 2 = 1 then x' else x'') = x'
            rw [ite_eq_right (by omega), ite_eq_left (by omega)]
          rw [e1, e2]
          show ![x', y, z] = Function.update ![x'', y, z] 0
            (hdest x'' 1 (u.move d (hview .none ![x'', y, z] x'' 1)))
          rw [h2, xb_hdest_one, hx2]
          funext r; fin_cases r <;> rfl
    · have ha : xbActId 3 hk t = 1 := Fin.ext h
      have ht0 : t ≠ 0 := by omega
      have e : X (t + 1) = X t := by
        show (if t + 1 = 0 then x else if (t + 1 + 2) / 3 % 2 = 1 then x' else x'') =
          (if t = 0 then x else if (t + 2) / 3 % 2 = 1 then x' else x'')
        have hq : (t + 1 + 2) / 3 = (t + 2) / 3 := by omega
        rw [ite_eq_right (by omega), ite_eq_right ht0, hq]
      rw [ha, e]
      show ![X t, y, z] = Function.update ![X t, y, z] 1
        (hdest y 1 (u.move d (hview .none ![X t, y, z] y 1)))
      rw [hsy t ht0]
      funext r; fin_cases r <;> rfl
    · have ha : xbActId 3 hk t = 2 := Fin.ext h
      have ht0 : t ≠ 0 := by omega
      have e : X (t + 1) = X t := by
        show (if t + 1 = 0 then x else if (t + 1 + 2) / 3 % 2 = 1 then x' else x'') =
          (if t = 0 then x else if (t + 2) / 3 % 2 = 1 then x' else x'')
        have hq : (t + 1 + 2) / 3 = (t + 2) / 3 := by omega
        rw [ite_eq_right (by omega), ite_eq_right ht0, hq]
      rw [ha, e]
      show ![X t, y, z] = Function.update ![X t, y, z] 2
        (hdest z 1 (u.move d (hview .none ![X t, y, z] z 1)))
      rw [hsz t ht0]
      funext r; fin_cases r <;> rfl
  exact not_gathers_of_forall (fun t hg => hyz (hg 1 2)) (hs.2 (xbExec hd hk _ u pos F rfl hstep))

/-- After the endpoint leaves along `e`, the centre and the endpoint `flipR y b` stay, then the robot at `flipR (flipR y a) e` moves along `b`.

The occupancy `{flipR y a, y, flipR y b}` (a `P₃` with centre `y`) is not gatherable: the witness
is three single robots in the order `flipR y a, y, flipR y b`, and `xb_core` gives a never-gathered
round-robin execution with frames `1`.  Roles: `hE` (round 0), `hY`, `hZ`, `hX` (the views of `Q1`,
reused in `Q2` through the translation by the unit word of `b`, facts `w1`-`w5`).  The hypotheses
`hA`, `hC`, `hab`, `hea`, `heb` and `hd4` record the branch of the case split of #1610 and are not
used by the proof. -/
theorem path3_bad_endOut_high_cStay_yStay_zStay_xAlongB (u : HRule) {d : ℕ} (hd : 1 ≤ d) (hd4 : 4 ≤ d) (y : Fin d → Bool)
    (a b e : Fin d) (hab : a ≠ b) (hea : e ≠ a) (heb : e ≠ b)
    (hA : u.move d (hview .none ![y, flipR y a] y 1) = some a)
    (hE : u.move d (hview .none ![flipR y a, y, flipR y b] (flipR y a) 1) = some e)
    (hC : u.move d (hview .none ![flipR y a, y, flipR y b] y 1) = none)
    (hY : u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] y 1) = none)
    (hZ : u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] (flipR y b) 1) = none)
    (hX : u.move d (hview .none ![flipR (flipR y a) e, y, flipR y b] (flipR (flipR y a) e) 1) = some b) :
    ∃ k, ∃ hk : 1 ≤ k, ∃ c : Fin k → (Fin d → Bool),
      (∀ j, c j = flipR y a ∨ c j = y ∨ c j = flipR y b) ∧ (∃ j, c j = flipR y a) ∧
      (∃ j, c j = y) ∧ (∃ j, c j = flipR y b) ∧
      ¬ hSolves Models.axes_hypercube_rr u ⟨d, hd, k, hk, c⟩ := by
  -- the translation by the unit word of `b`, coordinate by coordinate
  have w1 : xbTr y 1 (flipR (flipR (flipR y a) e) b) = xbTr (flipR y b) 1 (flipR (flipR y a) e) :=
    xb_tr_one _ _ _ _ (fun j => by
      simp only [flipR]
      cases y j <;> cases decide (j = a) <;> cases decide (j = b) <;> cases decide (j = e) <;> rfl)
  have w2 : xbTr (flipR (flipR (flipR y a) e) b) 1 y = xbTr (flipR (flipR y a) e) 1 (flipR y b) :=
    xb_tr_one _ _ _ _ (fun j => by
      simp only [flipR]
      cases y j <;> cases decide (j = a) <;> cases decide (j = b) <;> cases decide (j = e) <;> rfl)
  have w3 : xbTr (flipR (flipR (flipR y a) e) b) 1 (flipR y b) = xbTr (flipR (flipR y a) e) 1 y :=
    xb_tr_one _ _ _ _ (fun j => by
      simp only [flipR]
      cases y j <;> cases decide (j = a) <;> cases decide (j = b) <;> cases decide (j = e) <;> rfl)
  have w4 : xbTr (flipR y b) 1 (flipR (flipR (flipR y a) e) b) = xbTr y 1 (flipR (flipR y a) e) :=
    xb_tr_one _ _ _ _ (fun j => by
      simp only [flipR]
      cases y j <;> cases decide (j = a) <;> cases decide (j = b) <;> cases decide (j = e) <;> rfl)
  have w5 : xbTr y 1 (flipR y b) = xbTr (flipR y b) 1 y :=
    xb_tr_one _ _ _ _ (fun j => by
      simp only [flipR]
      cases y j <;> cases decide (j = b) <;> rfl)
  have hyz : y ≠ flipR y b := by
    intro h
    have h1 := congrFun h b
    cases hb : y b <;> simp [flipR, hb] at h1
  -- `Q2` at `x''` sees the view of `hX`
  have h2 : u.move d (hview .none ![flipR (flipR (flipR y a) e) b, y, flipR y b]
      (flipR (flipR (flipR y a) e) b) 1) = some b := by
    refine Eq.trans (congrArg (u.move d) ?_) hX
    apply xb_view_eq
    · intro r; fin_cases r
      · exact ⟨0, xb_tr_self _ _ _ _⟩
      · exact ⟨2, w2⟩
      · exact ⟨1, w3⟩
    · intro r; fin_cases r
      · exact ⟨0, xb_tr_self _ _ _ _⟩
      · exact ⟨2, w3.symm⟩
      · exact ⟨1, w2.symm⟩
  -- `Q2` at `y` sees the view of `hZ`
  have s2y : u.move d (hview .none ![flipR (flipR (flipR y a) e) b, y, flipR y b] y 1) = none := by
    refine Eq.trans (congrArg (u.move d) ?_) hZ
    apply xb_view_eq
    · intro r; fin_cases r
      · exact ⟨0, w1⟩
      · exact ⟨2, xb_tr_self _ _ _ _⟩
      · exact ⟨1, w5⟩
    · intro r; fin_cases r
      · exact ⟨0, w1.symm⟩
      · exact ⟨2, w5.symm⟩
      · exact ⟨1, xb_tr_self _ _ _ _⟩
  -- `Q2` at `z` sees the view of `hY`
  have s2z : u.move d (hview .none ![flipR (flipR (flipR y a) e) b, y, flipR y b] (flipR y b) 1) =
      none := by
    refine Eq.trans (congrArg (u.move d) ?_) hY
    apply xb_view_eq
    · intro r; fin_cases r
      · exact ⟨0, w4⟩
      · exact ⟨2, w5.symm⟩
      · exact ⟨1, xb_tr_self _ _ _ _⟩
    · intro r; fin_cases r
      · exact ⟨0, w4.symm⟩
      · exact ⟨2, xb_tr_self _ _ _ _⟩
      · exact ⟨1, w5⟩
  refine ⟨3, by norm_num, ![flipR y a, y, flipR y b], ?_, ⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ?_⟩
  · intro j
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · exact xb_core u hd e b _ _ _ y _ hyz hE rfl hX rfl h2 (flipR_flipR _ _) hY hZ s2y s2z _

end MobilityMatters.Survey.GatheringObliviousGraphs.HypercubeUPath3EndOutHighCStayY0Z0XB

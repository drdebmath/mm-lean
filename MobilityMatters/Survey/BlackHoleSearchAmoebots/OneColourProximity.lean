module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.OneColourFixed

@[expose] public section

/-!
# One colour and the proximity goal: the motion far from the boundary

Hub task #7378 (continues #7367). Model: `model_proximity` of `ParticleModel.lean`, unchanged, with its
declared restrictions (three particles, no Δ start), rotations fixed for the run. Source:
[DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages.

| Source | Lean name | Status |
|---|---|---|
| Corollary 2, second half (p. 6): 3 particles, 1 colour, proximity goal; row `obligation_lb_DiLuna2026Proximity_proximity_1` | `cor2_three_one` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| the same with rotations chosen anew at each look | `cor2_three_one_fresh` (`UniformLower.lean`) | STATED ONLY |
| not in the source: in the plane the motion is periodic up to a translation, or the group separates for ever | `oneColourProximity_periodic` | PROVED for every one-colour rule, all rotations, every start. No hypothesis |
| not in the source: a rule whose motion in the plane is bounded fails the proximity goal | `oneColourProximity_bounded_fails` | PROVED. Hypotheses: `Start s` (an initial configuration that is not a Δ); the motion from `s` stays in a box |
| not in the source: the motion of a solver has a translation `D ≠ 0`, or the group separates for ever | `oneColourProximity_solver` | PROVED. Hypotheses: `Start s`; the rule solves every admitted instance |
| not in the source: the same without the second case | `oneColourProximity_drift` | PROVED. Hypotheses: as before, and a particle that sees nobody and no boundary stays (`(rule seesNone).2 = .stay`) |

**No survey row is proved here.** The last two theorems speak about a rule that solves every admitted
instance. If Corollary 2 holds there is none; they are necessary conditions, a step towards a proof or
a guide to an algorithm. The source (p. 6) says that one colour "can only make the particles explore in
a fixed way"; the theorems are what we can prove of this. They do not say that the drift is the same
for all starts or rotations.

## The proofs

`flow` is the motion in the plane without boundary and black hole; the particles look and move in the
order 0, 1, 2, 0, … (`act`). It commutes with translations (`flow_shift`). `run_plane`: in a large
rhombus the run of the model agrees with `flow` as long as nobody enters the black hole.

* `recur` (pigeonhole): up to translation there are finitely many configurations of a bounded size. If
  the group has the same size bound again and again, one of them returns, and the motion repeats.
* `bounded_fails`: put the black hole outside the box. The survivors are never within two hops of it.
* `new_infinite`: so the group of a solver enters new nodes for ever.
* `others_close`: let a new node be the black hole. If the two survivors are far from each other, each
  finishes at most one expansion and then sees nobody and stays, so they are not both within two hops
  of the black hole. `mover_close`: the particle that enters the node had seen somebody the turn before.
* Hence the group is together at each new node, `recur` applies, and `D = 0` would be a bounded motion.

If a lone particle walks, `others_close` can fail: two survivors that do not see each other could walk
to the boundary and come back. This case is open.

## What the search says (a guide, not proved in Lean)

About 10 CPU-minutes, SAT solver plus failing runs, `ownscratch/lane3/t7378`. *Sequential* rules only:
one entry per view up to rotation, exactly one particle enabled in each reachable configuration, and
each move, also to an old node, ends next to one of the others and within distance 2 of both.
* One one-colour table covers all 13 areas (up to rotation) whose three extents are at most 5, from
  every start (checked by a second program). So small areas alone do not prove the bound.
* On 8 single areas there is no such table, for example the hexagon `0 ≤ x ≤ 5, 0 ≤ y ≤ 6, 2 ≤ x+y ≤ 8`
  (33 nodes) and the rhombus with six nodes per side (36 nodes): the solver reports UNSAT.
* Not decided within the time limits: general rules (not sequential) on areas with 25 to 36 nodes, and
  sequential rules that use the particle's own rotation, on areas with 33 and 36 nodes. So the UNSAT
  results say nothing about these two classes, and the row is about all rules.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace OneColourProximity

open Fresh OneColourFixedOpp

/-! ## From a solver to its runs -/

section Bridge
variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {out : View 1 → Finset (List (ZMod 6))}
  {K : Fin 3 → ZMod 6} {w : World}

/-- **The bridge for the proximity goal**: every fair run of a solver comes to rest, and then
every survivor is within two hops of the black hole. -/
theorem solved_run (hs : Solves .proximity (alg rule out) w) (ms : ℕ → Mac)
    (hf : ∀ i t, ∃ u ≥ t, (ms u).Has i) :
    ∃ t, (∀ u ≥ t, sq rule w.area K w.hole ms (strt w) u = sq rule w.area K w.hole ms (strt w) t) ∧
      ∀ i S, sq rule w.area K w.hole ms (strt w) t i = some S → InN2 S.head w.hole := by
  let r : Silbot.Run (Fin 3) := ⟨fun t => blk (ms (t / 4)) (t % 4), ori K⟩
  have hev : ∀ n k, k < 4 → r.ev (4 * n + k) = blk (ms n) k := by
    intro n k hk
    show blk (ms ((4 * n + k) / 4)) ((4 * n + k) % 4) = _
    rw [show (4 * n + k) / 4 = n by omega, show (4 * n + k) % 4 = k by omega]
  have hst : ∀ t, states (alg rule out) w r (t + 1) =
      (states (alg rule out) w r t).step (alg rule out) w (ori K) (r.ev t) := fun _ => rfl
  have main : ∀ n, Rel (states (alg rule out) w r (4 * n)) (sq rule w.area K w.hole ms (strt w) n)
      fun _ => none := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun i => rfl, fun i S hS => Option.some.inj hS, fun _ _ => rfl⟩
    | succ n ih =>
      obtain ⟨s1, s2, s3, e1, e2, e3, -, -, -, -, hr⟩ :=
        st_blk (rule := rule) (out := out) (w := w) (K := K) ih (ms n)
      have f0 := hst (4 * n)
      have f1 := hst (4 * n + 1)
      have f2 := hst (4 * n + 2)
      have f3 := hst (4 * n + 3)
      have e0 := hev n 0 (by omega)
      rw [add_zero] at e0
      rw [e0, ← e1] at f0
      rw [f0, hev n 1 (by omega), ← e2] at f1
      rw [f1, hev n 2 (by omega), ← e3] at f2
      rw [f2, hev n 3 (by omega)] at f3
      rw [show 4 * (n + 1) = 4 * n + 3 + 1 by omega, f3]
      exact hr
  have hph : ∀ t, Ph (states (alg rule out) w r t) (r.ev t) := by
    intro t
    obtain ⟨n, hN⟩ : ∃ n, t = 4 * n ∨ t = 4 * n + 1 ∨ t = 4 * n + 2 ∨ t = 4 * n + 3 :=
      ⟨t / 4, by omega⟩
    obtain ⟨s1, s2, s3, e1, e2, e3, p0, p1, p2, p3, -⟩ :=
      st_blk (rule := rule) (out := out) (w := w) (K := K) (main n) (ms n)
    have f0 := hst (4 * n)
    have f1 := hst (4 * n + 1)
    have f2 := hst (4 * n + 2)
    have e0 := hev n 0 (by omega)
    rw [add_zero] at e0
    rw [e0, ← e1] at f0
    rw [f0, hev n 1 (by omega), ← e2] at f1
    rw [f1, hev n 2 (by omega), ← e3] at f2
    rcases hN with h | h | h | h
    · rw [h, e0]; exact p0
    · rw [h, f0, hev n 1 (by omega)]; exact p1
    · rw [h, f1, hev n 2 (by omega)]; exact p2
    · rw [h, f2, hev n 3 (by omega)]; exact p3
  have hfair : Silbot.Fair r := by
    intro i t
    obtain ⟨u, hu, hm⟩ := hf i t
    have h0 := hev u 0 (by omega)
    have h1 := hev u 1 (by omega)
    have h2 := hev u 2 (by omega)
    have h3 := hev u 3 (by omega)
    cases hmu : ms u with
    | nop => rw [hmu] at hm; exact hm.elim
    | one j =>
      rw [hmu] at hm h0 h1
      obtain rfl : i = j := hm
      exact ⟨⟨4 * u + 0, by omega, h0⟩, ⟨4 * u + 1, by omega, h1⟩⟩
    | two j k hjk =>
      rw [hmu] at hm h0 h1 h2 h3
      rcases (hm : i = j ∨ i = k) with rfl | rfl
      · exact ⟨⟨4 * u + 0, by omega, h0⟩, ⟨4 * u + 2, by omega, h2⟩⟩
      · exact ⟨⟨4 * u + 1, by omega, h1⟩, ⟨4 * u + 3, by omega, h3⟩⟩
  obtain ⟨t, -, hc, hg⟩ := hs r ⟨fun _ => rfl, hph, hfair⟩
  obtain ⟨ha, hsh, -⟩ := main t
  have hcc := hc (4 * t) (by omega)
  rw [hcc] at ha hsh
  refine ⟨t, fun u hu => ?_, fun i S hS => ?_⟩
  · exact rel_unique (main u) (main t) ((hc (4 * u) (by omega)).trans (hc (4 * t) (by omega)).symm)
  · have h1 := hg i (by rw [ha, hS]; rfl)
    have h2 := (h1.2 _ h1.1).1
    rw [hsh i S hS] at h2
    exact h2

end Bridge

/-! ## The motion in the plane without boundary and without black hole -/

/-- Three living particles. -/
abbrev Cf := Fin 3 → Silbot.Shape

/-- The same, as a configuration in which particles can be missing. -/
def emb (c : Cf) : Conf := fun i => some (c i)

/-- What a particle at `u` reads at `x` when no boundary is in range. -/
def pcell (f : Conf) (u : Node) (o : LocalOrientation) (x : Node) : Cell 1 :=
  if x = u then .self
  else match (full f).at x with
    | none => .empty
    | some j => match ((full f).shape j).tail with
      | none => .contracted 0
      | some y => .expanded 0 (if y = u ∨ InN2 u y then dirTo o x y else none)

/-- The view of particle `i` when no boundary is in range. -/
def pview (f : Conf) (i : Fin 3) (o : LocalOrientation) : View 1 :=
  { near := fun d => pcell f ((full f).shape i).head o (((full f).shape i).head + dirVec (o.toGlobal d))
    far := fun d e => pcell f ((full f).shape i).head o
      (((full f).shape i).head + dirVec (o.toGlobal d) + dirVec (o.toGlobal e))
    own := ((full f).shape i).tail.bind (dirTo o ((full f).shape i).head) }

section Plane
variable (rule : View 1 → Option (Fin 1) × Silbot.Action) (K : Fin 3 → ZMod 6)

/-- The target of an action. -/
def aim (h : Node) (k : ZMod 6) : Silbot.Action → Silbot.Decision
  | .stay => .stay
  | .expand d => .toward (h + dirVec ((⟨k, false⟩ : LocalOrientation).toGlobal d))

/-- The decision of particle `i` when no boundary is in range. -/
def pdec (f : Conf) (i : Fin 3) (S : Silbot.Shape) : Silbot.Decision :=
  if S.tail = none then aim S.head (K i) (rule (pview f i ⟨K i, false⟩)).2 else .stay

/-- Particle `i` looks and moves. -/
def act (c : Cf) (i : Fin 3) : Cf :=
  Function.update c i (mv (emb c) (c i) (pdec rule K (emb c) i (c i)))

/-- The particle whose turn it is. -/
def tn (t : ℕ) : Fin 3 := ⟨t % 3, Nat.mod_lt _ (by decide)⟩

/-- **The motion of the group in the plane**: no boundary, no black hole, rotations `K`, and the
particles look and move one after the other in the order `0, 1, 2, 0, …`. -/
def flow (c : Cf) : ℕ → Cf
  | 0 => c
  | t + 1 => act rule K (flow c t) (tn t)

/-- The start on three nodes. -/
def con (s : Fin 3 → Node) : Cf := fun i => ⟨s i, none⟩

end Plane

/-- A shifted shape. -/
def shS (D : Node) (S : Silbot.Shape) : Silbot.Shape := ⟨S.head + D, S.tail.map (· + D)⟩

/-- A shifted configuration. -/
def shift (D : Node) (c : Cf) : Cf := fun i => shS D (c i)

/-- A shifted decision. -/
def shD (D : Node) : Silbot.Decision → Silbot.Decision
  | .stay => .stay
  | .toward w => .toward (w + D)

/-- All particles are within distance `R` of each other, coordinate by coordinate. -/
def Together (R : ℤ) (c : Cf) : Prop := ∀ j k, Box R ((c j).head - (c k).head)

/-! ### The motion commutes with translations -/

theorem add_shift (x v D : Node) : x + D + v = x + v + D := add_right_comm _ _ _

theorem eq_shift (y x v D : Node) : y + D = x + D + v ↔ y = x + v := by
  rw [add_shift, add_left_inj]

theorem eq_shift' (y x v v' D : Node) : y + D = x + D + v + v' ↔ y = x + v + v' := by
  rw [add_shift x v D, add_shift (x + v) v' D, add_left_inj]

theorem inN2_shift (D u y : Node) : InN2 (u + D) (y + D) ↔ InN2 u y := by
  unfold InN2
  simp only [eq_shift, eq_shift', ne_eq, add_left_inj]

theorem dirTo_shift (D : Node) (o : LocalOrientation) (x y : Node) :
    dirTo o (x + D) (y + D) = dirTo o x y := by
  unfold dirTo
  congr 1
  funext d
  simp only [eq_shift]

theorem at_shift (D : Node) (c : Cf) (x : Node) :
    (full (emb (shift D c))).at (x + D) = (full (emb c)).at x := by
  unfold Config.at
  congr 1
  funext j
  by_cases h : (c j).head = x <;> simp [full, emb, shift, shS, h]

theorem pcell_shift (D : Node) (c : Cf) (u : Node) (o : LocalOrientation) (x : Node) :
    pcell (emb (shift D c)) (u + D) o (x + D) = pcell (emb c) u o x := by
  unfold pcell
  rw [at_shift]
  simp only [add_left_inj]
  split_ifs with h
  · rfl
  · cases (full (emb c)).at x with
    | none => rfl
    | some j =>
      have e : ((full (emb (shift D c))).shape j).tail = ((full (emb c)).shape j).tail.map (· + D) := rfl
      simp only [e]
      cases ((full (emb c)).shape j).tail with
      | none => rfl
      | some y => simp only [Option.map_some, add_left_inj, inN2_shift, dirTo_shift]

theorem pview_shift (D : Node) (c : Cf) (i : Fin 3) (o : LocalOrientation) :
    pview (emb (shift D c)) i o = pview (emb c) i o := by
  have e : ((full (emb (shift D c))).shape i).head = ((full (emb c)).shape i).head + D := rfl
  have e' : ((full (emb (shift D c))).shape i).tail = ((full (emb c)).shape i).tail.map (· + D) := rfl
  unfold pview
  simp only [e, e', View.mk.injEq]
  refine ⟨funext fun d => ?_, funext fun d => funext fun e => ?_, ?_⟩
  · rw [add_shift, pcell_shift]
  · rw [add_shift _ (dirVec _) D, add_shift (_ + _) (dirVec _) D, pcell_shift]
  · cases ((full (emb c)).shape i).tail with
    | none => rfl
    | some y => simp only [Option.map_some, Option.bind_some, dirTo_shift]

theorem occ_shift (D : Node) (c : Cf) (t : Node) : Occ (emb (shift D c)) (t + D) ↔ Occ (emb c) t := by
  simp [Occ, emb, shift, shS]

theorem edg_shift (D : Node) (c : Cf) (h t : Node) :
    Edg (emb (shift D c)) (h + D) (t + D) ↔ Edg (emb c) h t := by
  have key : ∀ (S : Silbot.Shape) (a b : Node), shS D S = ⟨a + D, some (b + D)⟩ ↔ S = ⟨a, some b⟩ := by
    rintro ⟨p, _ | q⟩ a b <;> simp [shS]
  simp only [Edg, emb, shift, Option.some.injEq, key]

theorem mv_shift (D : Node) (c : Cf) (S : Silbot.Shape) (a : Silbot.Decision) :
    mv (emb (shift D c)) (shS D S) (shD D a) = shS D (mv (emb c) S a) := by
  obtain ⟨p, _ | q⟩ := S
  · cases a with
    | stay => rfl
    | toward w =>
      simp only [mv, shS, shD, Option.map_none, edg_shift, eq_shift]
      split_ifs <;> rfl
  · simp only [mv, shS, Option.map_some, occ_shift]
    split_ifs <;> rfl

section Plane
variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {K : Fin 3 → ZMod 6}

theorem act_shift (D : Node) (c : Cf) (i : Fin 3) :
    act rule K (shift D c) i = shift D (act rule K c i) := by
  have hd : pdec rule K (emb (shift D c)) i (shS D (c i)) = shD D (pdec rule K (emb c) i (c i)) := by
    unfold pdec
    rw [pview_shift]
    have : (shS D (c i)).tail = none ↔ (c i).tail = none := by simp [shS]
    simp only [this]
    split_ifs
    · cases (rule (pview (emb c) i ⟨K i, false⟩)).2 with
      | stay => rfl
      | expand d => simp only [aim, shD, shS, add_shift]
    · rfl
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [act, shift, Function.update_self]
    rw [← mv_shift, ← hd]
  · simp only [act, shift, Function.update_of_ne hj]

/-- **Determinism up to translation.** -/
theorem flow_shift {c : Cf} {D : Node} {s t : ℕ} (hm : tn t = tn s)
    (h : flow rule K c t = shift D (flow rule K c s)) (n : ℕ) :
    flow rule K c (t + n) = shift D (flow rule K c (s + n)) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have e : tn (t + n) = tn (s + n) := by
      have := congrArg Fin.val hm
      simp only [tn] at this
      exact Fin.ext (by simp only [tn]; omega)
    rw [← add_assoc, ← add_assoc, flow, flow, ih, e, act_shift]

/-! ### Simple invariants of the motion -/

theorem mv_head (f : Conf) (S : Silbot.Shape) (a : Silbot.Decision) :
    (mv f S a).head = S.head ∨ S.tail = some (mv f S a).head := by
  obtain ⟨p, _ | q⟩ := S
  · cases a with
    | stay => exact Or.inl rfl
    | toward w => left; simp only [mv]; split_ifs <;> rfl
  · simp only [mv]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The target of an expansion is a neighbour. -/
def Val (S : Silbot.Shape) : Prop := ∀ w, S.tail = some w → ∃ d, w = S.head + dirVec d

theorem mv_val {f : Conf} {S : Silbot.Shape} (h : Val S) (a : Silbot.Decision) : Val (mv f S a) := by
  obtain ⟨p, _ | q⟩ := S
  · cases a with
    | stay => exact h
    | toward w =>
      simp only [mv]
      split_ifs with hc
      · intro x hx; cases hx; exact hc.1
      · exact h
  · simp only [mv]
    split_ifs
    · exact h
    · intro x hx; cases hx

theorem flow_val (s : Fin 3 → Node) (t : ℕ) (i : Fin 3) : Val (flow rule K (con s) t i) := by
  induction t generalizing i with
  | zero => intro w hw; cases hw
  | succ t ih =>
    rw [flow, act]
    by_cases h : i = tn t
    · subst h; rw [Function.update_self]; exact mv_val (ih _) _
    · rw [Function.update_of_ne h]; exact ih i

theorem flow_other {c : Cf} {t : ℕ} {i : Fin 3} (h : i ≠ tn t) :
    flow rule K c (t + 1) i = flow rule K c t i := by
  rw [flow, act, Function.update_of_ne h]

theorem flow_self (c : Cf) (t : ℕ) : flow rule K c (t + 1) (tn t) =
    mv (emb (flow rule K c t)) (flow rule K c t (tn t))
      (pdec rule K (emb (flow rule K c t)) (tn t) (flow rule K c t (tn t))) := by
  rw [flow, act, Function.update_self]

theorem box_dir (d : ZMod 6) : Box 1 (dirVec d) := by
  have := dirVec_le d; simp only [Box]; omega

/-- A particle moves by at most one node in one turn. -/
theorem flow_near (s : Fin 3 → Node) (t : ℕ) (i : Fin 3) :
    Box 1 ((flow rule K (con s) (t + 1) i).head - (flow rule K (con s) t i).head) := by
  by_cases h : i = tn t
  · subst h
    rw [flow_self]
    rcases mv_head (emb (flow rule K (con s) t)) (flow rule K (con s) t (tn t))
      (pdec rule K (emb (flow rule K (con s) t)) (tn t) (flow rule K (con s) t (tn t))) with h | h
    · rw [h, sub_self]; simp [Box]
    · obtain ⟨d, hd⟩ := flow_val s t (tn t) _ h
      rw [hd, add_sub_cancel_left]; exact box_dir d
  · rw [flow_other h, sub_self]; simp [Box]

theorem flow_box {s : Fin 3 → Node} {n : ℤ} (hn : ∀ i, Box n (s i)) (t : ℕ) (i : Fin 3) :
    Box (n + t) (flow rule K (con s) t i).head := by
  induction t with
  | zero => simpa [flow, con] using hn i
  | succ t ih =>
    have := flow_near (rule := rule) (K := K) s t i
    simp only [Box, Prod.fst_sub, Prod.snd_sub, Nat.cast_add, Nat.cast_one] at *
    omega

/-! ### The motion in a large area -/

theorem has_sy {N : ℤ} {x : Node} (h : Box N x) : (sy N 0).Has x := by
  simp only [Box] at h
  simp only [Area.Has, sy, Prod.fst_zero, Prod.snd_zero]
  omega

theorem vf_plane {A : Area} {f : Conf} {i : Fin 3} {S : Silbot.Shape} (hS : f i = some S)
    (h1 : ∀ d, A.Has (S.head + dirVec d)) (h2 : ∀ d e, A.Has (S.head + dirVec d + dirVec e)) :
    vf A K f i = pview f i ⟨K i, false⟩ := by
  have s1 : (full f).shape i = S := by simp [full, hS]
  have hc : ∀ x o, A.Has x → cell A (full f) S.head o x = pcell f S.head o x := by
    intro x o a
    unfold cell pcell
    rw [ite_eq_right (not_not.2 a)]
    rfl
  unfold vf look pview
  simp only [s1, View.mk.injEq]
  exact ⟨funext fun d => hc _ _ (h1 _), funext fun d => funext fun e => hc _ _ (h2 _ _), trivial⟩

theorem wf_plane {N : ℤ} {f : Conf} {i : Fin 3} {S : Silbot.Shape} (hS : f i = some S)
    (hb : Box N S.head) : wf rule (sy (N + 2) 0) K f i = pdec rule K f i S := by
  have h1 : ∀ d, (sy (N + 2) 0).Has (S.head + dirVec d) := fun d =>
    has_sy ((hb.add d).mono (by omega))
  have h2 : ∀ d e, (sy (N + 2) 0).Has (S.head + dirVec d + dirVec e) := fun d e =>
    has_sy (((hb.add d).add e).mono (by omega))
  unfold wf pdec
  rw [vf_plane hS h1 h2]
  simp only [hS]
  split_ifs
  · cases (rule (pview f i ⟨K i, false⟩)).2 with
    | stay => rfl
    | expand d => simp only [resolve, aim]; rw [ite_eq_left (h1 _)]
  · rfl

/-- The pieces of the run: one particle after the other. -/
def rr (t : ℕ) : Mac := .one (tn t)

theorem rr_fair (i : Fin 3) (t : ℕ) : ∃ u ≥ t, (rr u).Has i := by
  have := i.isLt
  exact ⟨3 * t + i, by omega, Fin.ext (by simp only [tn]; omega)⟩

/-- **As long as the group sees no boundary and does not enter the black hole, it moves as in the
plane.** -/
theorem run_plane {b : Node} {N : ℤ} {c : Cf} {T : ℕ}
    (hN : ∀ t < T, ∀ i, Box N (flow rule K c t i).head)
    (hb : ∀ t < T, ∀ i, (flow rule K c (t + 1) i).head ≠ b) :
    ∀ t ≤ T, sq rule (sy (N + 2) 0) K b rr (emb c) t = emb (flow rule K c t) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have hw := wf_plane (rule := rule) (K := K) (f := emb (flow rule K c t)) (i := tn t) rfl
      (hN t (by omega) (tn t))
    have hne := hb t (by omega) (tn t)
    rw [flow_self] at hne
    rw [OneColourFixedOpp.sq, ih (by omega), rr, ap, hw]
    funext j
    by_cases hj : j = tn t
    · subst hj
      simp only [push, emb, Function.update_self]
      rw [ite_eq_right hne, flow_self]
    · simp only [push, emb, Function.update_of_ne hj]
      rw [flow_other hj]

/-! ### A bounded motion misses a node -/

/-- An initial configuration (Def. 1, p. 4) that is not a Δ. -/
structure Start (s : Fin 3 → Node) : Prop where
  distinct : Function.Injective s
  connected : ConnectedShape (Set.range s)
  not_delta : ¬ IsDelta s

/-- The straight start is one of these starts. -/
theorem start_row : Start rowStart :=
  ⟨by show Function.Injective rowStart; decide, row_connected, row_not_delta⟩

theorem start_box (s : Fin 3 → Node) : ∃ n : ℤ, 20 ≤ n ∧ ∀ i, Box n (s i) := by
  refine ⟨20 + (|(s 0).1| + |(s 0).2| + |(s 1).1| + |(s 1).2| + |(s 2).1| + |(s 2).2|), ?_, ?_⟩
  · have := abs_nonneg (s 0).1; have := abs_nonneg (s 0).2; have := abs_nonneg (s 1).1
    have := abs_nonneg (s 1).2; have := abs_nonneg (s 2).1; have := abs_nonneg (s 2).2; omega
  · intro i
    have h := fun x : ℤ => And.intro (neg_abs_le x) (And.intro (le_abs_self x) (abs_nonneg x))
    have a1 := h (s 0).1
    have a2 := h (s 0).2
    have a3 := h (s 1).1
    have a4 := h (s 1).2
    have a5 := h (s 2).1
    have a6 := h (s 2).2
    fin_cases i <;> simp only [Box, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> omega

theorem admitted {s : Fin 3 → Node} (hs : Start s) {N : ℤ} (hN : 20 ≤ N) (hn : ∀ i, Box N (s i))
    {b : Node} (hb : Box N b) (hsb : ∀ i, s i ≠ b) : (⟨sy N 0, b, s⟩ : World).Admitted :=
  ⟨(sy_big (by simp [Box]) hN).1, has_sy hb, fun i => has_sy (hn i), hsb, hs.distinct, hs.connected,
    hs.not_delta⟩

variable {out : View 1 → Finset (List (ZMod 6))}

/-- **A group whose motion in the plane is bounded fails**, for every one-colour rule. -/
theorem bounded_fails {s : Fin 3 → Node} (hs : Start s) {N : ℤ}
    (hN : ∀ t i, Box N (flow rule K (con s) t i).head) :
    ∃ w : World, w.Admitted ∧ ¬ Solves .proximity (alg rule out) w := by
  obtain ⟨n, hn, hsn⟩ := start_box s
  have hM : ∀ t i, Box (max n N) (flow rule K (con s) t i).head := fun t i =>
    (hN t i).mono (le_max_right _ _)
  obtain ⟨M, hMe⟩ : ∃ M, M = max n N := ⟨_, rfl⟩
  rw [← hMe] at hM
  have hnM : n ≤ M := hMe ▸ le_max_left _ _
  have hfar : ∀ t i, ¬ InN2 (flow rule K (con s) t i).head (M + 3, 0) := by
    rintro t i ⟨-, d, h⟩
    have h0 := hM t i
    have h1 := dirVec_le d
    rcases h with h | ⟨e, h⟩
    · have := congrArg Prod.fst h
      simp only [Box, Prod.fst_add] at *; omega
    · have h2 := dirVec_le e
      have := congrArg Prod.fst h
      simp only [Box, Prod.fst_add] at *; omega
  have hne : ∀ t i, (flow rule K (con s) t i).head ≠ (M + 3, 0) := by
    intro t i h
    have h0 := hM t i
    have := congrArg Prod.fst h
    simp only [Box] at *; omega
  refine ⟨⟨sy (M + 3 + 2) 0, (M + 3, 0), s⟩, admitted hs (by omega)
    (fun i => (hsn i).mono (by omega)) (by simp only [Box]; omega) (fun i => hne 0 i), fun hsol => ?_⟩
  obtain ⟨t, -, hg⟩ := solved_run (K := K) hsol rr rr_fair
  have hr := run_plane (rule := rule) (K := K) (b := (M + 3, 0)) (N := M + 3) (c := con s) (T := t)
    (fun u _ i => (hM u i).mono (by omega)) (fun u _ i => hne _ i) t le_rfl
  have h0 := hg 0 (flow rule K (con s) t 0) (by
    show sq rule (sy (M + 3 + 2) 0) K (M + 3, 0) rr (emb (con s)) t 0 = _
    rw [hr]; rfl)
  exact hfar t 0 h0

/-! ### Pigeonhole: together again and again means periodic up to a translation -/

theorem finite_box (n : ℤ) : {p : Node | Box n p}.Finite := by
  refine (Set.finite_Icc ((-n, -n) : ℤ × ℤ) (n, n)).subset ?_
  rintro ⟨x, y⟩ h
  simp only [Set.mem_ofPred_eq, Box] at h
  exact ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩

theorem finite_cf (n : ℤ) :
    {c : Cf | ∀ i, Box n (c i).head ∧ ∀ w, (c i).tail = some w → Box n w}.Finite := by
  have h1 : {S : Silbot.Shape | Box n S.head ∧ ∀ w, S.tail = some w → Box n w}.Finite := by
    have h2 : ((fun x : Node × Option Node => (⟨x.1, x.2⟩ : Silbot.Shape)) ''
        ({p : Node | Box n p} ×ˢ (insert none (some '' {p : Node | Box n p})))).Finite :=
      ((finite_box n).prod (((finite_box n).image _).insert _)).image _
    refine h2.subset ?_
    rintro ⟨p, _ | q⟩ ⟨h, h'⟩
    · exact ⟨(p, none), ⟨h, Or.inl rfl⟩, rfl⟩
    · exact ⟨(p, some q), ⟨h, Or.inr ⟨q, h' q rfl, rfl⟩⟩, rfl⟩
  exact (Set.Finite.pi' fun _ : Fin 3 => h1)

/-- **The motion is eventually periodic up to the translation `D`.** -/
def Drift (rule : View 1 → Option (Fin 1) × Silbot.Action) (K : Fin 3 → ZMod 6) (c : Cf) (D : Node) :
    Prop :=
  ∃ s q, 0 < q ∧ ∀ n, flow rule K c (s + q + n) = shift D (flow rule K c (s + n))

theorem recur {s : Fin 3 → Node} {R : ℤ}
    (h : ∀ T, ∃ t ≥ T, Together R (flow rule K (con s) t)) : ∃ D, Drift rule K (con s) D := by
  let nf : ℕ → Fin 3 × Cf := fun t =>
    (tn t, shift (-(flow rule K (con s) t 0).head) (flow rule K (con s) t))
  have hinf : {t | Together R (flow rule K (con s) t)}.Infinite :=
    Set.infinite_of_forall_exists_gt fun T => by
      obtain ⟨t, ht, h1⟩ := h (T + 1)
      exact ⟨t, h1, by omega⟩
  have hmaps : Set.MapsTo nf {t | Together R (flow rule K (con s) t)}
      (Set.univ ×ˢ {c : Cf | ∀ i, Box (R + 1) (c i).head ∧ ∀ w, (c i).tail = some w → Box (R + 1) w}) := by
    intro t ht
    refine ⟨trivial, fun i => ?_⟩
    have h0 := ht i 0
    refine ⟨?_, fun w hw => ?_⟩
    · show Box (R + 1) ((flow rule K (con s) t i).head + -(flow rule K (con s) t 0).head)
      rw [← sub_eq_add_neg]; exact h0.mono (by omega)
    · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hw
      obtain ⟨d, rfl⟩ := flow_val s t i x hx
      have := h0.add d
      rwa [sub_eq_add_neg, add_right_comm] at this
  obtain ⟨a, -, b, -, hab, he⟩ := hinf.exists_lt_map_eq_of_mapsTo hmaps
    (Set.finite_univ.prod (finite_cf (R + 1)))
  have e1 : tn a = tn b := congrArg Prod.fst he
  have e2 := congrArg Prod.snd he
  refine ⟨(flow rule K (con s) b 0).head - (flow rule K (con s) a 0).head, a, b - a, by omega,
    fun n => ?_⟩
  rw [show a + (b - a) = b by omega]
  refine flow_shift e1.symm ?_ n
  funext i
  have e3 : shS _ (flow rule K (con s) a i) = shS _ (flow rule K (con s) b i) := congrFun e2 i
  revert e3
  simp only [shift]
  generalize flow rule K (con s) a i = S
  generalize flow rule K (con s) b i = T
  generalize (flow rule K (con s) a 0).head = u
  generalize (flow rule K (con s) b 0).head = v
  intro e3
  have h1 : S.head + -u = T.head + -v := congrArg (fun S : Silbot.Shape => S.head) e3
  have h2 : S.tail.map (· + -u) = T.tail.map (· + -v) := congrArg (fun S : Silbot.Shape => S.tail) e3
  obtain ⟨p, p'⟩ := S
  obtain ⟨q, q'⟩ := T
  simp only at h1 h2
  have hq : ∀ x y : Node, x + -u = y + -v → y = x + (v - u) := fun x y h => by
    have : y = x + -u + v := by rw [h]; abel
    rw [this]; abel
  have e4 : q' = p'.map (· + (v - u)) := by
    cases p' <;> cases q' <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
      Option.some.injEq] at h2 ⊢
    exact hq _ _ h2
  simp only [shS, ← e4, ← hq _ _ h1]

theorem drift_ne_zero {s : Fin 3 → Node} (hs : Start s) {D : Node} (hD : Drift rule K (con s) D)
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) : D ≠ 0 := by
  rintro rfl
  obtain ⟨a, q, hq, h⟩ := hD
  have h' : ∀ n, flow rule K (con s) (a + q + n) = flow rule K (con s) (a + n) := by
    intro n
    rw [h n]
    funext i
    simp only [shift, shS, add_zero]
    generalize flow rule K (con s) (a + n) i = S
    obtain ⟨p, _ | q⟩ := S <;> rfl
  obtain ⟨n, -, hn⟩ := start_box s
  have hb : ∀ t i, Box (n + (a + q : ℕ)) (flow rule K (con s) t i).head := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro i
      by_cases ht : t ≤ a + q
      · exact (flow_box hn t i).mono (by exact_mod_cast by omega)
      · have := h' (t - (a + q))
        rw [show a + q + (t - (a + q)) = t by omega] at this
        rw [this]
        exact ih _ (by omega) i
  obtain ⟨w, hw, hn⟩ := bounded_fails (out := out) hs hb
  exact hn (hsol w hw)

/-! ### If a lone particle stays, the group is together whenever it enters a new node -/

/-- The particle whose turn it is at `t` enters a node on which nobody has been. -/
def New (rule : View 1 → Option (Fin 1) × Silbot.Action) (K : Fin 3 → ZMod 6) (c : Cf) (t : ℕ) : Prop :=
  ∀ u ≤ t, ∀ j, (flow rule K c u j).head ≠ (flow rule K c (t + 1) (tn t)).head

theorem new_infinite {s : Fin 3 → Node} (hs : Start s)
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) (T : ℕ) :
    ∃ t ≥ T, New rule K (con s) t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨n, -, hn⟩ := start_box s
  have hb : ∀ t i, Box (n + T) (flow rule K (con s) t i).head := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro i
      by_cases ht : t ≤ T
      · exact (flow_box hn t i).mono (by exact_mod_cast by omega)
      · obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
        by_cases hi : i = tn r
        · subst hi
          have := hcon r (by omega)
          unfold New at this
          push Not at this
          obtain ⟨u, hu, j, hj⟩ := this
          rw [← hj]; exact ih u (by omega) j
        · rw [flow_other hi]; exact ih r (by omega) i
  obtain ⟨w, hw, hn⟩ := bounded_fails (out := out) hs hb
  exact hn (hsol w hw)

/-- A contracted particle with nobody within two hops sees nobody. -/
theorem pview_none {f : Conf} {i : Fin 3} {p : Node} (hf : f i = some ⟨p, none⟩)
    (h : ∀ j S, j ≠ i → f j = some S → ¬ Box 2 (S.head - p)) (o : LocalOrientation)
    (ho : o = ⟨o.rot, false⟩) : pview f i o = seesNone := by
  have s1 : (full f).shape i = ⟨p, none⟩ := by simp [full, hf]
  have hc : ∀ x, Box 2 (x - p) → pcell f p o x = if x = p then .self else .empty := by
    intro x hx
    unfold pcell
    split_ifs with hp
    · rfl
    · have : (full f).at x = none := by
        refine List.find?_eq_none.2 fun j _ hj => ?_
        cases hfj : f j with
        | none => simp [full, hfj] at hj
        | some S =>
          simp only [full, hfj, Option.isSome_some, Option.getD_some, Bool.true_and,
            decide_eq_true_eq] at hj
          by_cases hji : j = i
          · subst hji; rw [hf] at hfj; cases hfj; exact hp hj.symm
          · exact h j S hji hfj (hj ▸ hx)
      rw [this]
  have b1 : ∀ d, Box 2 (p + dirVec d - p) := fun d => by
    rw [add_sub_cancel_left]; exact (box_dir d).mono (by norm_num)
  have b2 : ∀ d e, Box 2 (p + dirVec d + dirVec e - p) := fun d e => by
    rw [add_assoc, add_sub_cancel_left]; exact (box_dir d).add e
  rw [ho]
  unfold pview seesNone
  rw [ho] at hc
  simp only [s1, View.mk.injEq]
  refine ⟨funext fun d => ?_, funext fun d => funext fun e => ?_, rfl⟩
  · rw [hc _ (b1 _)]; simp [dirVec_ne]
  · rw [hc _ (b2 _ _)]
    simp only [add_assoc, add_eq_left]
    exact if_congr (rot_zero o.rot d e) rfl rfl

/-- The survivors `p`, `q` of the shapes `c`, far from each other: each has at most finished its
expansion, or has died in doing so. -/
def Left (b : Node) (c : Cf) (i : Fin 3) (f : Conf) : Prop :=
  f i = none ∧ ∀ j, j ≠ i → f j = some (c j) ∨ (f j = none ∧ (c j).tail = some b) ∨
    ∃ w, w ≠ b ∧ (c j).tail = some w ∧ f j = some ⟨w, none⟩

theorem Left.near {b : Node} {c : Cf} {i : Fin 3} {f : Conf} (h : Left b c i f) (hv : ∀ j, Val (c j))
    {j : Fin 3} (hj : j ≠ i) {S : Silbot.Shape} (hS : f j = some S) : Box 1 (S.head - (c j).head) := by
  rcases h.2 j hj with h | ⟨h, -⟩ | ⟨w, -, hw, h⟩
  · rw [h] at hS; cases hS; simp [Box]
  · rw [h] at hS; cases hS
  · rw [h] at hS; cases hS
    obtain ⟨d, rfl⟩ := hv j w hw
    rw [add_sub_cancel_left]; exact box_dir d

theorem left_step (hst : (rule seesNone).2 = .stay) {b : Node} {c : Cf} {i : Fin 3} {f : Conf} {N : ℤ}
    (h : Left b c i f) (hv : ∀ j, Val (c j)) (hb : ∀ j, j ≠ i → (c j).head ≠ b)
    (hN : ∀ j, Box N (c j).head)
    (hfar : ∀ j k, j ≠ i → k ≠ i → j ≠ k → ¬ Box 4 ((c j).head - (c k).head)) (x : Fin 3) :
    Left b c i (ap rule (sy (N + 1 + 2) 0) K b f (.one x)) := by
  cases hfx : f x with
  | none => rw [ap_dead hfx]; exact h
  | some S =>
    have hx : x ≠ i := by rintro rfl; rw [h.1] at hfx; cases hfx
    have h1 := h.near hv hx hfx
    have hbox : Box (N + 1) S.head := by
      have := hN x
      simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega
    simp only [ap]
    rw [wf_plane hfx hbox]
    -- the new shape of `x`
    have key : push b f x (pdec rule K f x S) = f ∨ ∃ w, (c x).tail = some w ∧
        push b f x (pdec rule K f x S) = Function.update f x (if w = b then none else some ⟨w, none⟩) := by
      have hpu : push b f x (pdec rule K f x S) = Function.update f x
          (if (mv f S (pdec rule K f x S)).head = b then none else some (mv f S (pdec rule K f x S))) := by
        simp only [push, hfx]
      have hSb : S.head ≠ b := by
        rcases h.2 x hx with h | ⟨h, -⟩ | ⟨w, hw, -, h⟩ <;> rw [h] at hfx <;> cases hfx
        · exact hb x hx
        · exact hw
      have same : mv f S (pdec rule K f x S) = S → push b f x (pdec rule K f x S) = f := by
        intro e
        rw [hpu, e, ite_eq_right hSb, ← hfx, Function.update_eq_self]
      obtain ⟨p, tl⟩ := S
      cases tl with
      | none =>
        left
        apply same
        have hn : pview f x ⟨K x, false⟩ = seesNone := by
          refine pview_none hfx (fun j T hj hT hbx => ?_) _ rfl
          have hji : j ≠ i := by rintro rfl; rw [h.1] at hT; cases hT
          have h2 := h.near hv hji hT
          apply hfar j x hji hx hj
          simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega
        simp only [pdec, hn, hst, aim, ↓reduceIte, mv]
      | some w =>
        have hc : (c x).tail = some w := by
          rcases h.2 x hx with h | ⟨h, -⟩ | ⟨w', -, -, h⟩ <;> rw [h] at hfx
          · rw [Option.some.inj hfx]
          · cases hfx
          · cases hfx
        by_cases ho : Occ f w
        · left; apply same; simp only [mv, ho, ↓reduceIte]
        · right
          refine ⟨w, hc, ?_⟩
          rw [hpu]; simp only [mv, ho, ↓reduceIte]
    rcases key with e | ⟨w, hw, e⟩
    · rw [e]; exact h
    · rw [e]
      refine ⟨by rw [Function.update_of_ne hx.symm]; exact h.1, fun j hj => ?_⟩
      by_cases hjx : j = x
      · subst hjx
        rw [Function.update_self]
        by_cases hwb : w = b
        · right; left; exact ⟨ite_eq_left hwb, hwb ▸ hw⟩
        · right; right; exact ⟨w, hwb, hw, ite_eq_right hwb⟩
      · rw [Function.update_of_ne hjx]; exact h.2 j hj

theorem box_of_inN2 {u b : Node} (h : InN2 u b) : Box 2 (b - u) := by
  obtain ⟨-, d, h | ⟨e, h⟩⟩ := h
  · rw [h, add_sub_cancel_left]; exact (box_dir d).mono (by norm_num)
  · rw [h, add_assoc, add_sub_cancel_left]; exact (box_dir d).add e

theorem two_left : ∀ z x y j k : Fin 3, x ≠ z → y ≠ z → x ≠ y → j ≠ z → k ≠ z → j ≠ k →
    (x = j ∧ y = k) ∨ (x = k ∧ y = j) := by decide

/-- **The survivors are close to each other.** If a lone particle stays and the rule solves every
instance, then the two other particles are close to each other whenever one enters a new node: that
node could be the black hole, and particles that do not see each other never move again. -/
theorem others_close (hst : (rule seesNone).2 = .stay) {s : Fin 3 → Node} (hs : Start s)
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) {t : ℕ}
    (hnew : New rule K (con s) t) {j k : Fin 3} (hj : j ≠ tn t) (hk : k ≠ tn t) (hjk : j ≠ k) :
    Box 6 ((flow rule K (con s) t j).head - (flow rule K (con s) t k).head) := by
  by_contra hcon
  obtain ⟨n, hn, hsn⟩ := start_box s
  obtain ⟨b, hb⟩ : ∃ b, b = (flow rule K (con s) (t + 1) (tn t)).head := ⟨_, rfl⟩
  have hnew' : ∀ u ≤ t, ∀ j, (flow rule K (con s) u j).head ≠ b := by rw [hb]; exact hnew
  have hbB : Box (n + (t + 1 : ℕ)) b := hb ▸ flow_box hsn (t + 1) (tn t)
  let N : ℤ := n + t
  have hN : ∀ u ≤ t, ∀ i, Box N (flow rule K (con s) u i).head := fun u hu i =>
    (flow_box hsn u i).mono (by simp only [N]; omega)
  have hsol' := hsol ⟨sy (N + 1 + 2) 0, b, s⟩ (admitted hs (by simp only [N]; omega)
    (fun i => (hsn i).mono (by simp only [N]; omega))
    (hbB.mono (by simp only [N]; push_cast; omega)) (fun i => hnew' 0 (by omega) i))
  obtain ⟨u, hrest, hg⟩ := solved_run (K := K) hsol' rr rr_fair
  change ∀ v ≥ u, sq rule (sy (N + 1 + 2) 0) K b rr (emb (con s)) v =
    sq rule (sy (N + 1 + 2) 0) K b rr (emb (con s)) u at hrest
  change ∀ i S, sq rule (sy (N + 1 + 2) 0) K b rr (emb (con s)) u i = some S → InN2 S.head b at hg
  have hr : ∀ v ≤ t, sq rule (sy (N + 1 + 2) 0) K b rr (emb (con s)) v = emb (flow rule K (con s) v) :=
    run_plane (fun v hv i => (hN v hv.le i).mono (by omega)) fun v hv i => hnew' (v + 1) hv i
  have hval := flow_val (rule := rule) (K := K) s t
  have hfar : ∀ x y, x ≠ tn t → y ≠ tn t → x ≠ y →
      ¬ Box 4 ((flow rule K (con s) t x).head - (flow rule K (con s) t y).head) := by
    intro x y hx hy hxy hB
    apply hcon
    have : (x = j ∧ y = k) ∨ (x = k ∧ y = j) := two_left _ _ _ _ _ hx hy hxy hj hk hjk
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega)
  have hleft : ∀ m, Left b (flow rule K (con s) t) (tn t)
      (sq rule (sy (N + 1 + 2) 0) K b rr (emb (con s)) (t + 1 + m)) := by
    intro m
    induction m with
    | zero =>
      have hw := wf_plane (rule := rule) (K := K) (N := N + 1) (f := emb (flow rule K (con s) t))
        (i := tn t) rfl ((hN t le_rfl (tn t)).mono (by omega))
      have e : sq rule (sy (N + 1 + 2) 0) K b rr (emb (con s)) (t + 1) =
          Function.update (emb (flow rule K (con s) t)) (tn t) none := by
        rw [OneColourFixedOpp.sq, hr t le_rfl, rr, ap, hw]
        simp only [push, emb]
        rw [ite_eq_left (by rw [hb, flow_self])]
      rw [add_zero, e]
      exact ⟨Function.update_self _ _ _, fun x hx => Or.inl (Function.update_of_ne hx _ _)⟩
    | succ m ih =>
      rw [← add_assoc, OneColourFixedOpp.sq]
      exact left_step hst ih hval (fun x _ => hnew' t le_rfl x) (hN t le_rfl) hfar _
  -- the final configuration also occurs after the death
  have hl := hleft u
  have hclose : ∀ x, x ≠ tn t → Box 3 (b - (flow rule K (con s) t x).head) := by
    intro x hx
    cases hfx : sq rule (sy (N + 1 + 2) 0) K b rr (emb (con s)) (t + 1 + u) x with
    | none =>
      rcases hl.2 x hx with h | ⟨-, h⟩ | ⟨w, -, -, h⟩
      · rw [hfx] at h; cases h
      · obtain ⟨d, hd⟩ := hval x b h
        rw [hd, add_sub_cancel_left]; exact (box_dir d).mono (by norm_num)
      · rw [hfx] at h; cases h
    | some S =>
      have h1 := hl.near hval hx hfx
      rw [hrest (t + 1 + u) (by omega)] at hfx
      have h2 := box_of_inN2 (hg x S hfx)
      simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega
  have h1 := hclose j hj
  have h2 := hclose k hk
  apply hcon
  simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega

/-- **The particle that enters a new node is close to another one**, if a lone particle stays. -/
theorem mover_close (hst : (rule seesNone).2 = .stay) {s : Fin 3 → Node} {t : ℕ}
    (hnew : New rule K (con s) t) : ∃ j, j ≠ tn t ∧
      Box 5 ((flow rule K (con s) t j).head - (flow rule K (con s) t (tn t)).head) := by
  -- it was expanded toward the new node
  have htl : (flow rule K (con s) t (tn t)).tail = some (flow rule K (con s) (t + 1) (tn t)).head := by
    have h := mv_head (emb (flow rule K (con s) t)) (flow rule K (con s) t (tn t))
      (pdec rule K (emb (flow rule K (con s) t)) (tn t) (flow rule K (con s) t (tn t)))
    rw [← flow_self] at h
    exact h.resolve_left fun h => hnew t le_rfl _ h.symm
  -- so this is not its first turn
  obtain ⟨r, rfl⟩ : ∃ r, t = r + 3 := by
    by_contra hc
    have ht : t = 0 ∨ t = 1 ∨ t = 2 := by
      by_contra h; exact hc ⟨t - 3, by omega⟩
    have h0 : flow rule K (con s) t (tn t) = con s (tn t) := by
      rcases ht with rfl | rfl | rfl
      · rfl
      · rw [flow_other (by decide)]; rfl
      · rw [flow_other (by decide), flow_other (by decide)]; rfl
    rw [h0] at htl
    cases htl
  have e : tn (r + 3) = tn r := Fin.ext (by simp only [tn]; omega)
  have e1 : tn r ≠ tn (r + 1) := fun h => by
    have := congrArg Fin.val h; simp only [tn] at this; omega
  have e2 : tn r ≠ tn (r + 2) := fun h => by
    have := congrArg Fin.val h; simp only [tn] at this; omega
  have e3 : flow rule K (con s) (r + 3) (tn (r + 3)) = flow rule K (con s) (r + 1) (tn r) := by
    rw [e, flow_other e2, flow_other e1]
  obtain ⟨v, hv⟩ : ∃ v, v = (flow rule K (con s) (r + 3 + 1) (tn (r + 3))).head := ⟨_, rfl⟩
  have hnew' : ∀ u ≤ r + 3, ∀ j, (flow rule K (con s) u j).head ≠ v := by rw [hv]; exact hnew
  rw [← hv, e3, flow_self] at htl
  -- at the turn before, it saw somebody
  have hsee : (flow rule K (con s) r (tn r)).tail = none ∧
      ∃ j, j ≠ tn r ∧ Box 2 ((flow rule K (con s) r j).head - (flow rule K (con s) r (tn r)).head) := by
    cases hS : flow rule K (con s) r (tn r) with
    | mk p tl =>
      rw [hS] at htl
      cases tl with
      | some w =>
        exfalso
        simp only [mv] at htl
        split_ifs at htl with ho
        · cases htl
          obtain ⟨j, hj⟩ := ho
          exact hnew' r (by omega) j (Option.some.inj hj)
      | none =>
        refine ⟨rfl, ?_⟩
        by_contra hcon
        push Not at hcon
        have hn : pview (emb (flow rule K (con s) r)) (tn r) ⟨K (tn r), false⟩ = seesNone := by
          refine pview_none (p := p) (congrArg some hS) (fun j T hj hT => ?_) _ rfl
          cases hT; exact hcon j hj
        simp only [pdec, hn, hst, aim, ↓reduceIte, mv] at htl
        cases htl
  obtain ⟨hnone, j, hj, hB⟩ := hsee
  have hhead : (flow rule K (con s) (r + 3) (tn (r + 3))).head =
      (flow rule K (con s) r (tn r)).head := by
    rw [e3, flow_self]
    exact (mv_head _ _ _).resolve_right (by rw [hnone]; simp)
  refine ⟨j, e ▸ hj, ?_⟩
  rw [hhead]
  have h1 := flow_near (rule := rule) (K := K) s r j
  have h2 : Box 1 ((flow rule K (con s) (r + 2) j).head - (flow rule K (con s) (r + 1) j).head) :=
    flow_near s (r + 1) j
  have h3 : Box 1 ((flow rule K (con s) (r + 3) j).head - (flow rule K (con s) (r + 2) j).head) :=
    flow_near s (r + 2) j
  simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega

theorem together_new (hst : (rule seesNone).2 = .stay) {s : Fin 3 → Node} (hs : Start s)
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) {t : ℕ}
    (hnew : New rule K (con s) t) : Together 11 (flow rule K (con s) t) := by
  obtain ⟨j, hj, hB⟩ := mover_close hst hnew
  have ho := fun {x y} => others_close (j := x) (k := y) hst hs hsol hnew
  have h1 : ∀ x, Box 11 ((flow rule K (con s) t x).head - (flow rule K (con s) t (tn t)).head) := by
    intro x
    by_cases hx : x = tn t
    · rw [hx, sub_self]; simp [Box]
    by_cases hxj : x = j
    · rw [hxj]; exact hB.mono (by norm_num)
    · have := ho hx hj hxj
      simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega
  intro x y
  by_cases hx : x = tn t
  · subst hx
    have := h1 y
    simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega
  by_cases hy : y = tn t
  · subst hy; exact h1 x
  by_cases hxy : x = y
  · subst hxy; rw [sub_self]; simp [Box]
  · exact (ho hx hy hxy).mono (by norm_num)

end Plane
end OneColourProximity

open OneColourProximity Fresh

/-- **Item (1), any rule.** With one colour, for every rule, all rotations and every start: in the plane
the motion is eventually periodic up to a translation `D`, or the group separates for ever (for each
`R`, from some time on, two particles are more than `R` apart in some coordinate). -/
theorem oneColourProximity_periodic (rule : View 1 → Option (Fin 1) × Silbot.Action)
    (K : Fin 3 → ZMod 6) (s : Fin 3 → Node) :
    (∃ D, Drift rule K (con s) D) ∨ ∀ R, ∃ T, ∀ t ≥ T, ¬ Together R (flow rule K (con s) t) := by
  by_cases h : ∃ R, ∀ T, ∃ t ≥ T, Together R (flow rule K (con s) t)
  · obtain ⟨R, h⟩ := h
    exact Or.inl (recur h)
  · right
    intro R
    by_contra hc
    push Not at hc
    exact h ⟨R, hc⟩

/-- **A bounded motion fails the proximity goal.** If, for some rotations and some start, the group
stays in a bounded region of the plane, the one-colour algorithm fails on an admitted instance. -/
theorem oneColourProximity_bounded_fails (rule : View 1 → Option (Fin 1) × Silbot.Action)
    (out : View 1 → Finset (List (ZMod 6))) (K : Fin 3 → ZMod 6) {s : Fin 3 → Node} (hs : Start s)
    (h : ∃ N, ∀ t i, Box N (flow rule K (con s) t i).head) :
    ∃ w : World, w.Admitted ∧ ¬ Solves .proximity (alg rule out) w :=
  h.elim fun _ h => bounded_fails hs h

/-- **A solver drifts or separates**: for all rotations and every start, the motion in the plane is
eventually periodic up to a translation `D ≠ 0`, or the group separates for ever. -/
theorem oneColourProximity_solver (rule : View 1 → Option (Fin 1) × Silbot.Action)
    (out : View 1 → Finset (List (ZMod 6)))
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w)
    (K : Fin 3 → ZMod 6) {s : Fin 3 → Node} (hs : Start s) :
    (∃ D, D ≠ 0 ∧ Drift rule K (con s) D) ∨
      ∀ R, ∃ T, ∀ t ≥ T, ¬ Together R (flow rule K (con s) t) :=
  (oneColourProximity_periodic rule K s).imp_left fun ⟨D, hD⟩ => ⟨D, drift_ne_zero hs hD hsol, hD⟩

/-- **A solver whose lone particles stay drifts.** If a particle that sees nobody and no boundary
stays, then for all rotations and every start the motion of a solver in the plane is eventually periodic
up to a translation `D ≠ 0`. -/
theorem oneColourProximity_drift (rule : View 1 → Option (Fin 1) × Silbot.Action)
    (out : View 1 → Finset (List (ZMod 6)))
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w)
    (hst : (rule seesNone).2 = .stay) (K : Fin 3 → ZMod 6) {s : Fin 3 → Node} (hs : Start s) :
    ∃ D, D ≠ 0 ∧ Drift rule K (con s) D := by
  obtain ⟨D, hD⟩ := recur (rule := rule) (K := K) (s := s) (R := 11) fun T => by
    obtain ⟨t, ht, hn⟩ := new_infinite (K := K) hs hsol T
    exact ⟨t, ht, together_new hst hs hsol hn⟩
  exact ⟨D, drift_ne_zero hs hD hsol, hD⟩

end MobilityMatters.Survey.BlackHoleSearchAmoebots

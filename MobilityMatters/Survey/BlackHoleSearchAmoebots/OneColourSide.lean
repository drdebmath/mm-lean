module

public import MobilityMatters.Survey.BlackHoleSearchAmoebots.OneColourProximity

@[expose] public section

/-!
# One colour and the proximity goal: the motion at a straight side

Hub task #7383 (continues #7378). Model: `model_proximity` of `ParticleModel.lean`, unchanged, with its
declared restrictions (three particles, no Δ start), rotations fixed for the run. Source:
[DiLuna2026Proximity], arXiv 2611.12170v1; pages are PDF pages. The schedule of all theorems here is
the round robin 0, 1, 2, 0, …, and a particle looks and moves in one turn. A solver has to handle every
fair schedule, so one schedule is enough for a necessary condition.

| Source | Lean name | Status |
|---|---|---|
| Corollary 2, second half (p. 6): 3 particles, 1 colour, proximity goal; row `obligation_lb_DiLuna2026Proximity_proximity_1` | `cor2_three_one` (`Lower.lean`) | STATED ONLY; neither proved nor refuted here |
| the same with rotations chosen anew at each look | `cor2_three_one_fresh` (`UniformLower.lean`) | STATED ONLY; not treated here |
| not in the source: the four outcomes at a straight side | `oneColourSide_outcomes` | PROVED for every one-colour rule and all rotations. Hypotheses: `Side a b` (one of the six directions); the start is in the half-plane |
| not in the source: the outcomes for a solver | `oneColourSide_solver` | PROVED. Hypotheses: as before; `Start s` (an initial configuration that is not a Δ); the rule solves every admitted instance; a particle that sees nobody and no boundary stays (`(rule seesNone).2 = .stay`) |
| not in the source: a periodic motion with one side misses a part of the half-plane | `oneColourSide_misses` | PROVED. Hypotheses: `Side a b`; the motion is periodic up to a translation `D ≠ 0` |

**No survey row is proved here.** If Corollary 2 holds, no rule satisfies the hypotheses of
`oneColourSide_solver`: it is a necessary condition, a step towards a proof or a guide to an algorithm.

## The four outcomes

The half-plane `Half a b` is `a x + b y ≤ 0`; the side passes through the origin and the start is
arbitrary, so this covers every distance from the side. The motion `rflow` in the half-plane
1. is periodic up to a translation along the side (it may be `0` for a rule that is no solver), or
2. leaves the side for ever and is periodic up to a translation that leads away from it, or
3. separates for ever, or
4. comes together deeper and deeper, each time in a configuration from which it would separate for ever
   in the plane; so before it meets again a particle has read the boundary.

The theorem does not say that 3 or 4 happens for some rule. We found no argument that excludes them for
a solver, even if a lone particle stays:
* 3: a particle that sees nobody but reads the boundary may walk along the side. So two survivors that
  do not see each other can meet again there. `side_together` therefore needs a new node at depth 40.
* 4: two particles may walk to the side and back over old nodes, while the third one waits.

## The proofs

* `follow`: a group that does not read the boundary moves as in the plane. `rflow_shift`: the motion
  commutes with the translations of the region. `pigeon`: of infinitely many configurations of bounded
  size one occurs again and again, up to translation.
* `outcomes`: if the group is together near the side again and again, `pigeon` gives 1. Otherwise, if it
  is together again and again, one configuration occurs deeper and deeper. If it drifts in the plane, it
  either comes back to the side together, again and again, or never; the second gives 2.
* `sideArea`: a hexagon that agrees with the half-plane near the origin; so `run_region` turns the motion
  into runs on admitted instances.
* `side_together`: a new node at depth 40 could be the black hole. One survivor is near it
  (`mover_near`), sees no boundary and stays. The other one stays too, or it is near the boundary and
  moves only there. So it must be near the black hole from the beginning.

## What is missing for Corollary 2

* `oneColourSide_misses` is about one side. An area has at least three, and a group that turns at each
  side can sweep an area if it has enough different periodic motions. A proof must bound the number of
  these motions for one rule; the theorems here do not.
* The outcomes 3 and 4, and rules whose lone particle walks.
-/

namespace MobilityMatters.Survey.BlackHoleSearchAmoebots

open MobilityMatters MobilityMatters.Matter MobilityMatters.Formalization
open MobilityMatters.Assemble.Matter

namespace OneColourSide

open Fresh OneColourFixedOpp OneColourProximity

/-! ## The motion in a region, without black hole -/

section Region
variable (rule : View 1 → Option (Fin 1) × Silbot.Action) (K : Fin 3 → ZMod 6)
  (H : Node → Prop) [DecidablePred H]

/-- What a particle at `u` reads at `x`, if the nodes outside `H` are the boundary. -/
def rcell (f : Conf) (u : Node) (o : LocalOrientation) (x : Node) : Cell 1 :=
  if ¬ H x then .boundary else pcell f u o x

/-- The view of particle `i` in the region `H`. -/
def rview (f : Conf) (i : Fin 3) (o : LocalOrientation) : View 1 :=
  { near := fun d => rcell H f ((full f).shape i).head o (((full f).shape i).head + dirVec (o.toGlobal d))
    far := fun d e => rcell H f ((full f).shape i).head o
      (((full f).shape i).head + dirVec (o.toGlobal d) + dirVec (o.toGlobal e))
    own := ((full f).shape i).tail.bind (dirTo o ((full f).shape i).head) }

/-- An expansion toward a node outside `H` is not executed. -/
def clip : Silbot.Decision → Silbot.Decision
  | .stay => .stay
  | .toward w => if H w then .toward w else .stay

/-- The decision of particle `i` in the region `H`. -/
def rdec (f : Conf) (i : Fin 3) (S : Silbot.Shape) : Silbot.Decision :=
  if S.tail = none then clip H (aim S.head (K i) (rule (rview H f i ⟨K i, false⟩)).2) else .stay

/-- Particle `i` looks and moves in the region `H`. -/
def ract (c : Cf) (i : Fin 3) : Cf :=
  Function.update c i (mv (emb c) (c i) (rdec rule K H (emb c) i (c i)))

/-- **The motion of the group in the region `H`**: no black hole, rotations `K`, and the particles
look and move one after the other in the order `0, 1, 2, 0, …`. -/
def rflow (c : Cf) : ℕ → Cf
  | 0 => c
  | t + 1 => ract rule K H (rflow c t) (tn t)

/-- **The motion in `H` is eventually periodic up to the translation `D`.** -/
def RDrift (c : Cf) (D : Node) : Prop :=
  ∃ s q, 0 < q ∧ ∀ n, rflow rule K H c (s + q + n) = shift D (rflow rule K H c (s + n))

/-- The particle whose turn it is at `t` enters a node on which nobody has been. -/
def RNew (c : Cf) (t : ℕ) : Prop :=
  ∀ u ≤ t, ∀ j, (rflow rule K H c u j).head ≠ (rflow rule K H c (t + 1) (tn t)).head

end Region

/-- **The group separates for ever**: for each `R`, from some time on, two particles are more than `R`
apart in some coordinate. -/
def Apart (m : ℕ → Cf) : Prop := ∀ R, ∃ T, ∀ t ≥ T, ¬ Together R (m t)

/-- Nobody at `u` reads the boundary. -/
def Deep (H : Node → Prop) (u : Node) : Prop :=
  ∀ d, H (u + dirVec d) ∧ ∀ e, H (u + dirVec d + dirVec e)

/-! ### Shifts -/

theorem shift_shift (D E : Node) (c : Cf) : shift D (shift E c) = shift (E + D) c := by
  funext i
  simp only [shift]
  generalize c i = S
  obtain ⟨p, _ | q⟩ := S <;> simp [shS, add_assoc]

theorem shift_zero (c : Cf) : shift 0 c = c := by
  funext i
  simp only [shift]
  generalize c i = S
  obtain ⟨p, _ | q⟩ := S <;> simp [shS]

theorem shift_eq {u v : Node} {c c' : Cf} (h : shift (-u) c = shift (-v) c') : c' = shift (v - u) c := by
  have := congrArg (shift v) h
  rw [shift_shift, shift_shift, neg_add_cancel, shift_zero] at this
  rw [← this]; congr 1; abel

theorem shift_comm (D E : Node) (c : Cf) : shift D (shift E c) = shift E (shift D c) := by
  rw [shift_shift, shift_shift, add_comm]

theorem together_shift {R : ℤ} {D : Node} {c : Cf} : Together R (shift D c) ↔ Together R c := by
  simp only [Together, shift, shS, add_sub_add_right_eq_sub]

theorem val_shift {D : Node} {c : Cf} (h : ∀ i, Val (c i)) (i : Fin 3) : Val (shift D c i) := by
  intro w hw
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hw
  obtain ⟨d, rfl⟩ := h i x hx
  exact ⟨d, add_right_comm _ _ _⟩

theorem tog_nonneg {R : ℤ} {c : Cf} (h : Together R c) : 0 ≤ R := by
  have := h 0 0
  simp only [Box, Prod.fst_sub, Prod.snd_sub] at this; omega

theorem tog_mono {R R' : ℤ} {c : Cf} (h : Together R c) (hR : R ≤ R') : Together R' c :=
  fun i j => (h i j).mono hR

section Region
variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {K : Fin 3 → ZMod 6}
  {H : Node → Prop} [DecidablePred H]

theorem rview_deep {f : Conf} {i : Fin 3} {S : Silbot.Shape} (hS : f i = some S) (h : Deep H S.head)
    (o : LocalOrientation) : rview H f i o = pview f i o := by
  have s1 : (full f).shape i = S := by simp [full, hS]
  unfold rview pview rcell
  simp only [s1, View.mk.injEq]
  exact ⟨funext fun d => ite_eq_right (not_not.2 (h _).1),
    funext fun d => funext fun e => ite_eq_right (not_not.2 ((h _).2 _)), trivial⟩

theorem rdec_deep {f : Conf} {i : Fin 3} {S : Silbot.Shape} (hS : f i = some S) (h : Deep H S.head) :
    rdec rule K H f i S = pdec rule K f i S := by
  unfold rdec pdec
  rw [rview_deep hS h]
  split_ifs
  · cases (rule (pview f i ⟨K i, false⟩)).2 with
    | stay => rfl
    | expand d => simp only [aim, clip]; rw [ite_eq_left (h _).1]
  · rfl

/-- As long as nobody reads the boundary, the group moves as in the plane. -/
theorem follow {c : Cf} {T : ℕ} (h : ∀ m < T, ∀ i, Deep H (flow rule K c m i).head) :
    ∀ m ≤ T, rflow rule K H c m = flow rule K c m := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro hm
    rw [rflow, flow, ih (by omega), ract, act, rdec_deep rfl (h m (by omega) _)]

theorem flow_eq (c : Cf) (t : ℕ) : flow rule K c t = rflow rule K (fun _ => True) c t :=
  (follow (fun _ _ _ _ => ⟨trivial, fun _ => trivial⟩) t le_rfl).symm

theorem ract_shift {D : Node} (hD : ∀ x, H (x + D) ↔ H x) (c : Cf) (i : Fin 3) :
    ract rule K H (shift D c) i = shift D (ract rule K H c i) := by
  have hc : ∀ u o x, rcell H (emb (shift D c)) (u + D) o (x + D) = rcell H (emb c) u o x := by
    intro u o x
    unfold rcell
    rw [pcell_shift]; simp only [hD]
  have hv : ∀ o, rview H (emb (shift D c)) i o = rview H (emb c) i o := by
    intro o
    have e : ((full (emb (shift D c))).shape i).head = ((full (emb c)).shape i).head + D := rfl
    have e' := congrArg View.own (pview_shift D c i o)
    simp only [pview] at e'
    unfold rview
    simp only [View.mk.injEq]
    refine ⟨funext fun d => ?_, funext fun d => funext fun g => ?_, e'⟩
    · rw [e, add_shift, hc]
    · rw [e, add_shift _ (dirVec _) D, add_shift (_ + _) (dirVec _) D, hc]
  have hd : rdec rule K H (emb (shift D c)) i (shS D (c i)) = shD D (rdec rule K H (emb c) i (c i)) := by
    unfold rdec
    rw [hv]
    have : (shS D (c i)).tail = none ↔ (c i).tail = none := by simp [shS]
    simp only [this]
    split_ifs
    · cases (rule (rview H (emb c) i ⟨K i, false⟩)).2 with
      | stay => rfl
      | expand d =>
        show clip H (.toward ((c i).head + D + dirVec _)) = _
        rw [add_shift]
        simp only [aim, clip, hD]
        split_ifs <;> rfl
    · rfl
  funext j
  by_cases hj : j = i
  · subst hj
    simp only [ract, shift, Function.update_self]
    rw [← mv_shift, ← hd]
  · simp only [ract, shift, Function.update_of_ne hj]

theorem rflow_shift {D : Node} (hD : ∀ x, H (x + D) ↔ H x) (c : Cf) (t : ℕ) :
    rflow rule K H (shift D c) t = shift D (rflow rule K H c t) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [rflow, rflow, ih, ract_shift hD]

theorem flow_shiftc (D : Node) (c : Cf) (t : ℕ) :
    flow rule K (shift D c) t = shift D (flow rule K c t) := by
  rw [flow_eq, flow_eq, rflow_shift fun _ => Iff.rfl]

theorem rflow_add (c : Cf) (k n : ℕ) :
    rflow rule K H c (3 * k + n) = rflow rule K H (rflow rule K H c (3 * k)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : tn (3 * k + n) = tn n := Fin.ext (by simp only [tn]; omega)
    rw [← add_assoc, rflow, rflow, ih, e]

theorem rflow_other {c : Cf} {t : ℕ} {i : Fin 3} (h : i ≠ tn t) :
    rflow rule K H c (t + 1) i = rflow rule K H c t i := by
  rw [rflow, ract, Function.update_of_ne h]

theorem rflow_self (c : Cf) (t : ℕ) : rflow rule K H c (t + 1) (tn t) =
    mv (emb (rflow rule K H c t)) (rflow rule K H c t (tn t))
      (rdec rule K H (emb (rflow rule K H c t)) (tn t) (rflow rule K H c t (tn t))) := by
  rw [rflow, ract, Function.update_self]

theorem rflow_val {c : Cf} (hv : ∀ i, Val (c i)) (t : ℕ) (i : Fin 3) : Val (rflow rule K H c t i) := by
  induction t generalizing i with
  | zero => exact hv i
  | succ t ih =>
    by_cases h : i = tn t
    · subst h; rw [rflow_self]; exact mv_val (ih _) _
    · rw [rflow_other h]; exact ih i

theorem con_val (s : Fin 3 → Node) (i : Fin 3) : Val (con s i) := fun _ h => by cases h

theorem rflow_near {c : Cf} (hv : ∀ i, Val (c i)) (t : ℕ) (i : Fin 3) :
    Box 1 ((rflow rule K H c (t + 1) i).head - (rflow rule K H c t i).head) := by
  by_cases h : i = tn t
  · subst h
    rw [rflow_self]
    rcases OneColourProximity.mv_head (emb (rflow rule K H c t)) (rflow rule K H c t (tn t))
      (rdec rule K H (emb (rflow rule K H c t)) (tn t) (rflow rule K H c t (tn t))) with h | h
    · rw [h, sub_self]; simp [Box]
    · obtain ⟨d, hd⟩ := rflow_val hv t (tn t) _ h
      rw [hd, add_sub_cancel_left]; exact box_dir d
  · rw [rflow_other h, sub_self]; simp [Box]

theorem rflow_near' {c : Cf} (hv : ∀ i, Val (c i)) (t n : ℕ) (i : Fin 3) :
    Box n ((rflow rule K H c (t + n) i).head - (rflow rule K H c t i).head) := by
  induction n with
  | zero => simp [Box]
  | succ n ih =>
    have := rflow_near (rule := rule) (K := K) (H := H) hv (t + n) i
    rw [← add_assoc]
    simp only [Box, Prod.fst_sub, Prod.snd_sub, Nat.cast_add, Nat.cast_one] at *
    omega

theorem rflow_box {c : Cf} (hv : ∀ i, Val (c i)) {n : ℤ} (hn : ∀ i, Box n (c i).head) (t : ℕ)
    (i : Fin 3) : Box (n + t) (rflow rule K H c t i).head := by
  have h1 := rflow_near' (rule := rule) (K := K) (H := H) hv 0 t i
  have h2 := hn i
  rw [zero_add] at h1
  simp only [rflow, Box, Prod.fst_sub, Prod.snd_sub] at *
  omega

/-- The group stays in the region. -/
theorem rflow_in {c : Cf} (h : ∀ i, H (c i).head ∧ ∀ w, (c i).tail = some w → H w) (t : ℕ) (i : Fin 3) :
    H (rflow rule K H c t i).head ∧ ∀ w, (rflow rule K H c t i).tail = some w → H w := by
  induction t generalizing i with
  | zero => exact h i
  | succ t ih =>
    by_cases hi : i = tn t
    · subst hi
      rw [rflow_self]
      have h0 := ih (tn t)
      have h1 : ∀ w, rdec rule K H (emb (rflow rule K H c t)) (tn t) (rflow rule K H c t (tn t)) =
          .toward w → H w := by
        intro w hw
        unfold rdec at hw
        split_ifs at hw
        generalize aim _ _ _ = a at hw
        cases a with
        | stay => cases hw
        | toward v =>
          simp only [clip] at hw
          split_ifs at hw with hv
          cases hw; exact hv
      revert h0 h1
      generalize rdec rule K H _ _ _ = a
      generalize rflow rule K H c t (tn t) = S
      intro h0 h1
      obtain ⟨p, _ | q⟩ := S
      · cases a with
        | stay => exact h0
        | toward w =>
          simp only [mv]
          split_ifs
          · exact ⟨h0.1, fun x hx => by cases hx; exact h1 _ rfl⟩
          · exact ⟨h0.1, fun _ h => h.elim⟩
      · simp only [mv]
        split_ifs
        · exact h0
        · exact ⟨h0.2 q rfl, fun x hx => by cases hx⟩
    · rw [rflow_other hi]; exact ih i

/-! ### Pigeonhole -/

/-- Among infinitely many configurations of bounded size around the nodes `G k`, one occurs again and
again up to translation. -/
theorem pigeon {c : ℕ → Cf} {G : ℕ → Node} {S : Set ℕ} {B : ℤ} (hS : ∀ T, ∃ k ∈ S, T < k)
    (hv : ∀ k i, Val (c k i)) (hB : ∀ k ∈ S, ∀ i, Box B ((c k i).head - G k)) :
    ∃ a ∈ S, ∀ T, ∃ b ∈ S, T < b ∧ c b = shift (G b - G a) (c a) := by
  by_contra hcon
  push Not at hcon
  have hinf : S.Infinite := Set.infinite_of_forall_exists_gt fun T => hS T
  let nf : ℕ → Cf := fun k => shift (-(G k)) (c k)
  refine hinf (Set.Finite.of_finite_fibers nf ((finite_cf (B + 1)).subset ?_) ?_)
  · rintro _ ⟨k, hk, rfl⟩ i
    have h0 := hB k hk i
    refine ⟨?_, fun w hw => ?_⟩
    · show Box (B + 1) ((c k i).head + -(G k))
      rw [← sub_eq_add_neg]; exact h0.mono (by omega)
    · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hw
      obtain ⟨d, rfl⟩ := hv k i x hx
      have := h0.add d
      rwa [sub_eq_add_neg, add_right_comm] at this
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨T, hT⟩ := hcon a ha
    refine (Set.finite_Iic T).subset ?_
    rintro b ⟨hb, he⟩
    by_contra hlt
    exact hT b hb (not_le.1 hlt) (shift_eq (Eq.symm he))

/-- A configuration that returns up to a translation of the region gives a periodic motion. -/
theorem drift_of_eq {c : Cf} {E : Node} (hE : ∀ x, H (x + E) ↔ H x) {a b : ℕ} (hab : a < b)
    (h : rflow rule K H c (3 * b) = shift E (rflow rule K H c (3 * a))) : RDrift rule K H c E := by
  refine ⟨3 * a, 3 * b - 3 * a, by omega, fun n => ?_⟩
  rw [show 3 * a + (3 * b - 3 * a) + n = 3 * b + n by omega, rflow_add, h, rflow_shift hE, ← rflow_add]

/-- If the group is together again and again, then also at times divisible by three. -/
theorem thrice {c : Cf} (hv : ∀ i, Val (c i)) {R : ℤ} (t : ℕ) (h : Together R (rflow rule K H c t)) :
    ∃ k, t ≤ 3 * k ∧ 3 * k ≤ t + 2 ∧ Together (R + 6) (rflow rule K H c (3 * k)) ∧
      ∀ i, Box 2 ((rflow rule K H c (3 * k) i).head - (rflow rule K H c t i).head) := by
  refine ⟨(t + 2) / 3, by omega, by omega, ?_⟩
  obtain ⟨n, hn, h2⟩ : ∃ n, 3 * ((t + 2) / 3) = t + n ∧ n ≤ 2 :=
    ⟨3 * ((t + 2) / 3) - t, by omega, by omega⟩
  rw [hn]
  have h1 : ∀ i, Box 2 ((rflow rule K H c (t + n) i).head - (rflow rule K H c t i).head) := fun i =>
    (rflow_near' hv t n i).mono (by exact_mod_cast h2)
  refine ⟨fun i j => ?_, h1⟩
  have a1 := h1 i
  have a2 := h1 j
  have a3 := h i j
  simp only [Box, Prod.fst_sub, Prod.snd_sub] at *
  omega

/-- The recurrence in the plane, from any configuration. -/
theorem plane_recur {c : Cf} (hv : ∀ i, Val (c i)) {R : ℤ}
    (h : ∀ T, ∃ t ≥ T, Together R (flow rule K c t)) : ∃ D, Drift rule K c D := by
  simp only [flow_eq] at h
  obtain ⟨a, -, ha⟩ := pigeon (c := fun k => rflow rule K (fun _ => True) c (3 * k))
    (G := fun k => (rflow rule K (fun _ => True) c (3 * k) 0).head)
    (S := {k | Together (R + 6) (rflow rule K (fun _ => True) c (3 * k))}) (B := R + 6)
    (fun T => by
      obtain ⟨t, ht, h⟩ := h (3 * T + 1)
      obtain ⟨k, h1, -, h2, -⟩ := thrice hv t h
      exact ⟨k, h2, by omega⟩)
    (fun k i => rflow_val hv _ i) (fun k hk i => hk i 0)
  obtain ⟨b, -, hab, h⟩ := ha a
  obtain ⟨s, q, hq, h⟩ := drift_of_eq (fun _ => Iff.rfl) hab h
  exact ⟨_, s, q, hq, fun n => by rw [flow_eq, flow_eq]; exact h n⟩

/-- A periodic motion stays together. -/
theorem drift_together {c : Cf} (hv : ∀ i, Val (c i)) {D : Node} (h : RDrift rule K H c D) :
    ∃ R, ∀ t, Together R (rflow rule K H c t) := by
  obtain ⟨s, q, hq, h⟩ := h
  obtain ⟨n, -, hn⟩ := start_box fun i => (c i).head
  refine ⟨2 * (n + (s + q : ℕ)), fun t => ?_⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    by_cases ht : t < s + q
    · intro i j
      have h1 := rflow_box (rule := rule) (K := K) (H := H) hv hn t i
      have h2 := rflow_box (rule := rule) (K := K) (H := H) hv hn t j
      have h3 : (t : ℤ) ≤ (s + q : ℕ) := by exact_mod_cast ht.le
      simp only [Box, Prod.fst_sub, Prod.snd_sub] at *
      omega
    · have := h (t - (s + q))
      rw [show s + q + (t - (s + q)) = t by omega] at this
      rw [this, together_shift]
      exact ih _ (by omega)

end Region

/-! ## A straight side -/

/-- The six directions of a side, as the coefficients of the height above it. -/
def Side (a b : ℤ) : Prop :=
  (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) ∨ (a = 1 ∧ b = 1) ∨
    (a = -1 ∧ b = -1)

/-- The height of a node: `0` on the side, negative inside, positive outside. -/
def ht (a b : ℤ) (x : Node) : ℤ := a * x.1 + b * x.2

/-- **The half-plane** below the side through the origin. -/
def Half (a b : ℤ) (x : Node) : Prop := ht a b x ≤ 0

instance (a b : ℤ) : DecidablePred (Half a b) := fun _ => by unfold Half; infer_instance

theorem ht_add (a b : ℤ) (x y : Node) : ht a b (x + y) = ht a b x + ht a b y := by
  simp only [ht, Prod.fst_add, Prod.snd_add]; ring

theorem ht_sub (a b : ℤ) (x y : Node) : ht a b (x - y) = ht a b x - ht a b y := by
  simp only [ht, Prod.fst_sub, Prod.snd_sub]; ring

theorem half_shift {a b : ℤ} {E : Node} (h : ht a b E = 0) (x : Node) :
    Half a b (x + E) ↔ Half a b x := by
  simp only [Half, ht_add, h, add_zero]

/-- The node of the side that belongs to `x`. -/
def foot (a b : ℤ) (x : Node) : Node := if a = 0 then (x.1, 0) else (-(a * b) * x.2, x.2)

section Side
variable {a b : ℤ} (hs : Side a b)
include hs

theorem ht_dir (d : ZMod 6) : -1 ≤ ht a b (dirVec d) ∧ ht a b (dirVec d) ≤ 1 := by
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    (revert d; decide)

theorem ht_box {R : ℤ} {x : Node} (h : Box R x) : -(2 * R) ≤ ht a b x ∧ ht a b x ≤ 2 * R := by
  simp only [Box] at h
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [ht] <;> omega

theorem ht_box_sub {R : ℤ} {x y : Node} (h : Box R (x - y)) :
    ht a b y - 2 * R ≤ ht a b x ∧ ht a b x ≤ ht a b y + 2 * R := by
  have := ht_box hs h
  rw [ht_sub] at this; omega

theorem ht_foot (x : Node) : ht a b (foot a b x) = 0 := by
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [ht, foot]

theorem foot_box {R : ℤ} {x : Node} (h : -R ≤ ht a b x) (h' : ht a b x ≤ 0) : Box R (x - foot a b x) := by
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [ht, foot, Box] at * <;> omega

theorem deep_half {x : Node} (h : ht a b x ≤ -2) : Deep (Half a b) x := by
  intro d
  have h1 := ht_dir hs d
  refine ⟨by simp only [Half, ht_add]; omega, fun e => ?_⟩
  have h2 := ht_dir hs e
  simp only [Half, ht_add]; omega

variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {K : Fin 3 → ZMod 6}

/-- **The second periodic motion**: together near the side again and again gives a motion that is
periodic up to a translation along the side. -/
theorem side_recur {c : Cf} (hv : ∀ i, Val (c i))
    (hin : ∀ i, Half a b (c i).head ∧ ∀ w, (c i).tail = some w → Half a b w) {R : ℤ}
    (h : ∀ T, ∃ t ≥ T, Together R (rflow rule K (Half a b) c t) ∧
      ∀ i, -R ≤ ht a b (rflow rule K (Half a b) c t i).head) :
    ∃ E, ht a b E = 0 ∧ RDrift rule K (Half a b) c E := by
  obtain ⟨m, -, hm⟩ := pigeon (c := fun k => rflow rule K (Half a b) c (3 * k))
    (G := fun k => foot a b (rflow rule K (Half a b) c (3 * k) 0).head)
    (S := {k | Together (R + 6) (rflow rule K (Half a b) c (3 * k)) ∧
      ∀ i, -(R + 6) ≤ ht a b (rflow rule K (Half a b) c (3 * k) i).head}) (B := R + 6 + (R + 6))
    (fun T => by
      obtain ⟨t, ht, h, h'⟩ := h (3 * T + 1)
      obtain ⟨k, h1, -, h2, h3⟩ := thrice hv t h
      refine ⟨k, ⟨h2, fun i => ?_⟩, by omega⟩
      have := ht_box_sub hs (h3 i)
      have := h' i
      omega)
    (fun k i => rflow_val hv _ i) (fun k hk i => by
      have h1 := hk.1 i 0
      have h2 := foot_box hs (hk.2 0) (rflow_in hin (3 * k) 0).1
      simp only [Box, Prod.fst_sub, Prod.snd_sub] at *
      omega)
  obtain ⟨n, -, hmn, h⟩ := hm m
  have hE : ht a b (foot a b (rflow rule K (Half a b) c (3 * n) 0).head -
      foot a b (rflow rule K (Half a b) c (3 * m) 0).head) = 0 := by
    rw [ht_sub, ht_foot hs, ht_foot hs, sub_self]
  exact ⟨_, hE, drift_of_eq (half_shift hE) hmn h⟩

/-- **The four outcomes at a straight side.** -/
theorem outcomes {c : Cf} (hv : ∀ i, Val (c i))
    (hin : ∀ i, Half a b (c i).head ∧ ∀ w, (c i).tail = some w → Half a b w) :
    (∃ E, ht a b E = 0 ∧ RDrift rule K (Half a b) c E) ∨
    (∃ D, ht a b D < 0 ∧ ∃ r q, 0 < q ∧ ∀ n,
      (∀ i, ht a b (rflow rule K (Half a b) c (r + n) i).head ≤ -2) ∧
      rflow rule K (Half a b) c (r + q + n) = shift D (rflow rule K (Half a b) c (r + n))) ∨
    Apart (rflow rule K (Half a b) c) ∨
    ∀ T : ℕ, ∃ r ≥ T, 3 ∣ r ∧ (∀ i, ht a b (rflow rule K (Half a b) c r i).head ≤ -T) ∧
      Apart (flow rule K (rflow rule K (Half a b) c r)) := by
  by_cases h1 : ∃ R : ℤ, ∀ T, ∃ t ≥ T, Together R (rflow rule K (Half a b) c t) ∧
      ∀ i, -R ≤ ht a b (rflow rule K (Half a b) c t i).head
  · obtain ⟨R, h⟩ := h1
    exact Or.inl (side_recur hs hv hin h)
  right
  by_cases h2 : ∃ R, ∀ T, ∃ t ≥ T, Together R (rflow rule K (Half a b) c t)
  swap
  · right; left
    intro R
    by_contra hc
    push Not at hc
    exact h2 ⟨R, hc⟩
  obtain ⟨R, h⟩ := h2
  let F : ℕ → Cf := fun k => rflow rule K (Half a b) c (3 * k)
  have hF : ∀ k i, Val (F k i) := fun k i => rflow_val hv _ i
  obtain ⟨m, hmS, hm⟩ := pigeon (c := F) (G := fun k => (F k 0).head)
    (S := {k | Together (R + 6) (F k)}) (B := R + 6)
    (fun T => by
      obtain ⟨t, ht, h⟩ := h (3 * T + 1)
      obtain ⟨k, h1, -, h2, -⟩ := thrice hv t h
      exact ⟨k, h2, by omega⟩) hF (fun k hk i => hk i 0)
  by_cases h3 : ∃ R, ∀ T, ∃ t ≥ T, Together R (flow rule K (F m) t)
  · -- the class drifts in the plane
    obtain ⟨R', h3⟩ := h3
    obtain ⟨D, hD⟩ := plane_recur (hF m) h3
    obtain ⟨R0, hR0⟩ : ∃ R, ∀ t, Together R (flow rule K (F m) t) := by
      have : RDrift rule K (fun _ => True) (F m) D := by
        obtain ⟨s, q, hq, h⟩ := hD
        exact ⟨s, q, hq, fun n => by rw [← flow_eq, ← flow_eq]; exact h n⟩
      obtain ⟨R, hR⟩ := drift_together (hF m) this
      exact ⟨R, fun t => by rw [flow_eq]; exact hR t⟩
    by_cases h4 : ∃ k X, F k = shift X (F m) ∧ ∀ n i, ht a b (flow rule K (F k) n i).head ≤ -2
    · left
      obtain ⟨k, X, hX, hlow⟩ := h4
      have hfl : ∀ n, rflow rule K (Half a b) c (3 * k + n) = shift X (flow rule K (F m) n) := by
        intro n
        rw [rflow_add, ← flow_shiftc, ← hX]
        exact follow (fun j _ i => deep_half hs (hlow j i)) n le_rfl
      obtain ⟨s, q, hq, hD⟩ := hD
      have hper : ∀ n, rflow rule K (Half a b) c (3 * k + s + q + n) =
          shift D (rflow rule K (Half a b) c (3 * k + s + n)) := by
        intro n
        rw [show 3 * k + s + q + n = 3 * k + (s + q + n) by omega,
          show 3 * k + s + n = 3 * k + (s + n) by omega, hfl, hfl, hD, shift_comm]
      refine ⟨D, ?_, 3 * k + s, q, hq, fun n => ⟨fun i => ?_, hper n⟩⟩
      · by_contra hneg
        have hup : ∀ j : ℕ, ht a b (rflow rule K (Half a b) c (3 * k + s) 0).head ≤
            ht a b (rflow rule K (Half a b) c (3 * k + s + j * q) 0).head := by
          intro j
          induction j with
          | zero => simp
          | succ j ih =>
            have := hper (j * q)
            rw [show 3 * k + s + q + j * q = 3 * k + s + (j + 1) * q by ring] at this
            rw [this]
            simp only [shift, shS, ht_add]
            omega
        apply h1
        obtain ⟨M, hM⟩ : ∃ M, M = |ht a b (rflow rule K (Half a b) c (3 * k + s) 0).head| := ⟨_, rfl⟩
        have hM1 := neg_abs_le (ht a b (rflow rule K (Half a b) c (3 * k + s) 0).head)
        have hM2 := abs_nonneg (ht a b (rflow rule K (Half a b) c (3 * k + s) 0).head)
        rw [← hM] at hM1 hM2
        have hR00 := tog_nonneg (hR0 0)
        refine ⟨M + 2 * R0, fun T => ⟨3 * k + s + T * q, by nlinarith, ?_, fun i => ?_⟩⟩
        · rw [show 3 * k + s + T * q = 3 * k + (s + T * q) by omega, hfl, together_shift]
          exact tog_mono (hR0 _) (by omega)
        · have h5 : Together R0 (rflow rule K (Half a b) c (3 * k + s + T * q)) := by
            rw [show 3 * k + s + T * q = 3 * k + (s + T * q) by omega, hfl, together_shift]
            exact hR0 _
          have := ht_box_sub hs (h5 i 0)
          have := hup T
          omega
      · rw [show 3 * k + s + n = 3 * k + (s + n) by omega, hfl, ← flow_shiftc, ← hX]
        exact hlow _ i
    · -- it reaches the side again and again
      exfalso
      push Not at h4
      apply h1
      refine ⟨2 * R0 + 1, fun T => ?_⟩
      obtain ⟨k, -, hTk, hk⟩ := hm T
      have hex := h4 k _ hk
      classical
      obtain ⟨i, hi⟩ := Nat.find_spec hex
      have hmin := fun j (hj : j < Nat.find hex) => Nat.find_min hex hj
      revert hi hmin
      generalize Nat.find hex = n
      intro hi hmin
      push Not at hmin
      have hfl : rflow rule K (Half a b) c (3 * k + n) = flow rule K (F k) n := by
        rw [rflow_add]
        exact follow (fun j hj i => deep_half hs (hmin j hj i)) n le_rfl
      have h5 : Together R0 (rflow rule K (Half a b) c (3 * k + n)) := by
        rw [hfl, hk, flow_shiftc, together_shift]; exact hR0 n
      have h0 := tog_nonneg h5
      refine ⟨3 * k + n, by omega, tog_mono h5 (by omega), fun j => ?_⟩
      have := ht_box_sub hs (h5 j i)
      rw [← hfl] at hi
      omega
  · -- the class separates in the plane
    right; right
    intro T
    push Not at h1
    have h0 : 0 ≤ R + 6 := tog_nonneg hmS
    obtain ⟨T1, hT1⟩ := h1 (2 * (R + 6) + T)
    obtain ⟨k, hkS, hTk, hk⟩ := hm (T + T1)
    refine ⟨3 * k, by omega, ⟨k, rfl⟩, fun i => ?_, fun R' => ?_⟩
    · have hkS' : Together (R + 6) (rflow rule K (Half a b) c (3 * k)) := hkS
      obtain ⟨j, hj⟩ := hT1 (3 * k) (by omega) (tog_mono hkS' (by omega))
      have := ht_box_sub hs (hkS' i j)
      omega
    · push Not at h3
      obtain ⟨T2, h⟩ := h3 R'
      refine ⟨T2, fun t ht hc => h t ht ?_⟩
      have hk' : rflow rule K (Half a b) c (3 * k) = shift ((F k 0).head - (F m 0).head) (F m) := hk
      rw [hk', flow_shiftc, together_shift] at hc
      exact hc

end Side

/-! ## Large areas with this side -/

/-- The regular hexagon with centre `(p, q)` and `2 N + 1` nodes on each side. -/
def hexa (p q N : ℤ) : Area :=
  ⟨p - 2 * N, p + 2 * N, q - 2 * N, q + 2 * N, p + q - 2 * N, p + q + 2 * N⟩

theorem hexa_proper (p q : ℤ) {N : ℤ} (hN : 1 ≤ N) : (hexa p q N).Proper := by
  have key : ∀ (P : Node → Prop) [DecidablePred P] (x y z : Node), (hexa p q N).Has x →
      (hexa p q N).Has y → (hexa p q N).Has z → P x → P y → P z → x ≠ y → x ≠ z → y ≠ z →
      SideOK ((hexa p q N).nodes.filter P) := fun P _ x y z h1 h2 h3 k1 k2 k3 a b c =>
    Or.inr (Finset.two_lt_card_iff.2 ⟨x, y, z, Finset.mem_filter.2 ⟨Area.mem_nodes.2 h1, k1⟩,
      Finset.mem_filter.2 ⟨Area.mem_nodes.2 h2, k2⟩, Finset.mem_filter.2 ⟨Area.mem_nodes.2 h3, k3⟩,
      a, b, c⟩)
  refine ⟨⟨by simp only [hexa]; omega, by simp only [hexa]; omega, by simp only [hexa]; omega⟩,
    ⟨key _ (p - 2 * N, q) (p - 2 * N, q + 1) (p - 2 * N, q + 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
      key _ (p + 2 * N, q) (p + 2 * N, q - 1) (p + 2 * N, q - 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩,
    ⟨key _ (p, q - 2 * N) (p + 1, q - 2 * N) (p + 2, q - 2 * N) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
      key _ (p, q + 2 * N) (p - 1, q + 2 * N) (p - 2, q + 2 * N) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩,
    key _ (p - 2 * N, q) (p - 2 * N + 1, q - 1) (p - 2 * N + 2, q - 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_,
    key _ (p + 2 * N, q) (p + 2 * N - 1, q + 1) (p + 2 * N - 2, q + 2) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩ <;>
  first
    | exact rfl
    | (simp only [Area.Has, hexa]; omega)
    | (simp only [ne_eq, Prod.mk.injEq]; omega)

/-- A hexagon that agrees with the half-plane near the origin. -/
def sideArea (a b N : ℤ) : Area := hexa (-(N * (2 * a - b))) (-(N * (2 * b - a))) N

section Side
variable {a b : ℤ} (hs : Side a b)
include hs

theorem sideArea_has {B N : ℤ} (hN : 2 * B ≤ N) {x : Node} (h : Box B x) :
    (sideArea a b N).Has x ↔ Half a b x := by
  simp only [Box] at h
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [Area.Has, sideArea, hexa, Half, ht] <;> constructor <;> intro h' <;> omega

theorem admitted_side {s : Fin 3 → Node} (hst : Start s) {B N : ℤ} (hB : 1 ≤ N) (hN : 2 * B ≤ N)
    (hn : ∀ i, Box B (s i)) (hh : ∀ i, Half a b (s i)) {h : Node} (hb : Box B h) (hbh : Half a b h)
    (hsb : ∀ i, s i ≠ h) : (⟨sideArea a b N, h, s⟩ : World).Admitted :=
  ⟨hexa_proper _ _ hB, (sideArea_has hs hN hb).2 hbh, fun i => (sideArea_has hs hN (hn i)).2 (hh i),
    hsb, hst.distinct, hst.connected, hst.not_delta⟩

end Side

section Region
variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {K : Fin 3 → ZMod 6}
  {H : Node → Prop} [DecidablePred H]

/-- In an area that looks like `H` around the particle, the decision is that of the region. -/
theorem wf_region {A : Area} {f : Conf} {i : Fin 3} {S : Silbot.Shape} (hS : f i = some S)
    (hA : ∀ x, Box 2 (x - S.head) → (A.Has x ↔ H x)) : wf rule A K f i = rdec rule K H f i S := by
  have b1 : ∀ d, Box 2 (S.head + dirVec d - S.head) := fun d => by
    rw [add_sub_cancel_left]; exact (box_dir d).mono (by norm_num)
  have b2 : ∀ d e, Box 2 (S.head + dirVec d + dirVec e - S.head) := fun d e => by
    rw [add_assoc, add_sub_cancel_left]; exact (box_dir d).add e
  have s1 : (full f).shape i = S := by simp [full, hS]
  have hc : ∀ x o, Box 2 (x - S.head) → cell A (full f) S.head o x = rcell H f S.head o x := by
    intro x o hx
    unfold cell rcell pcell
    simp only [hA x hx]
    rfl
  have hv : vf A K f i = rview H f i ⟨K i, false⟩ := by
    unfold vf look rview
    simp only [s1, View.mk.injEq]
    exact ⟨funext fun d => hc _ _ (b1 _), funext fun d => funext fun e => hc _ _ (b2 _ _), trivial⟩
  unfold wf rdec
  rw [hv]
  simp only [hS]
  split_ifs
  · cases (rule (rview H f i ⟨K i, false⟩)).2 with
    | stay => rfl
    | expand d => simp only [resolve, aim, clip, hA _ (b1 _)]
  · rfl

/-- **As long as nobody enters the black hole, the run in a large area is the motion in the region.** -/
theorem run_region {A : Area} {b : Node} {N : ℤ} {c : Cf} {T : ℕ}
    (hA : ∀ x, Box (N + 2) x → (A.Has x ↔ H x))
    (hN : ∀ t < T, ∀ i, Box N (rflow rule K H c t i).head)
    (hb : ∀ t < T, ∀ i, (rflow rule K H c (t + 1) i).head ≠ b) :
    ∀ t ≤ T, sq rule A K b rr (emb c) t = emb (rflow rule K H c t) := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have hw := wf_region (rule := rule) (K := K) (H := H) (A := A) (f := emb (rflow rule K H c t))
      (i := tn t) rfl (fun x hx => hA x (by
        have := hN t (by omega) (tn t)
        simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega))
    have hne := hb t (by omega) (tn t)
    rw [rflow_self] at hne
    rw [OneColourFixedOpp.sq, ih (by omega), rr, ap, hw]
    funext j
    by_cases hj : j = tn t
    · subst hj
      simp only [push, emb, Function.update_self]
      rw [ite_eq_right hne, rflow_self]
    · simp only [push, emb, Function.update_of_ne hj]
      rw [rflow_other hj]

/-! ### Survivors that are far from each other -/

/-- The particle is where it was, or it has finished its expansion, or has died in doing so. -/
def Held (b : Node) (S0 : Silbot.Shape) (o : Option Silbot.Shape) : Prop :=
  o = some S0 ∨ (o = none ∧ S0.tail = some b) ∨ ∃ w, w ≠ b ∧ S0.tail = some w ∧ o = some ⟨w, none⟩

/-- The particle is near the boundary of the area. -/
def Rim (A : Area) (o : Option Silbot.Shape) : Prop :=
  ∃ S, o = some S ∧ ∃ y, ¬ A.Has y ∧ Box 3 (y - S.head) ∧ ∀ w, S.tail = some w → Box 3 (y - w)

theorem Held.near {b : Node} {S0 S : Silbot.Shape} (hv : Val S0) (h : Held b S0 (some S)) :
    Box 1 (S.head - S0.head) := by
  rcases h with h | ⟨h, -⟩ | ⟨w, -, hw, h⟩
  · cases h; simp [Box]
  · cases h
  · cases h
    obtain ⟨d, rfl⟩ := hv w hw
    rw [add_sub_cancel_left]; exact box_dir d

/-- One turn of a particle that sees nobody: it stays, or finishes its expansion, or it reads the
boundary. -/
theorem lone_turn (hst : (rule seesNone).2 = .stay) {A : Area} {b : Node} {f : Conf} {x : Fin 3}
    {S : Silbot.Shape} (hx : f x = some S) (hSb : S.head ≠ b)
    (hsee : ∀ j T, j ≠ x → f j = some T → ¬ Box 2 (T.head - S.head)) :
    ap rule A K b f (.one x) = f ∨
    (∃ w, S.tail = some w ∧
      ap rule A K b f (.one x) = Function.update f x (if w = b then none else some ⟨w, none⟩)) ∨
    (S.tail = none ∧ (∃ y, ¬ A.Has y ∧ Box 2 (y - S.head)) ∧ ∃ d,
      ap rule A K b f (.one x) = Function.update f x (some ⟨S.head, some (S.head + dirVec d)⟩)) := by
  have hpu : ap rule A K b f (.one x) = Function.update f x
      (if (mv f S (wf rule A K f x)).head = b then none else some (mv f S (wf rule A K f x))) := by
    simp only [ap, push, hx]
  have same : mv f S (wf rule A K f x) = S → ap rule A K b f (.one x) = f := by
    intro e
    rw [hpu, e, ite_eq_right hSb, ← hx, Function.update_eq_self]
  obtain ⟨p, tl⟩ := S
  cases tl with
  | some w =>
    by_cases ho : Occ f w
    · left; apply same; simp only [mv, ho, ↓reduceIte]
    · right; left
      refine ⟨w, rfl, ?_⟩
      rw [hpu]; simp only [mv, ho, ↓reduceIte]
  | none =>
    by_cases hy : ∃ y, ¬ A.Has y ∧ Box 2 (y - p)
    · cases hw : wf rule A K f x with
      | stay => left; apply same; rw [hw]; rfl
      | toward w =>
        by_cases hc : (∃ d, w = p + dirVec d) ∧ ¬ Edg f p w
        · right; right
          obtain ⟨d, hd⟩ := hc.1
          refine ⟨rfl, hy, d, ?_⟩
          have : mv f ⟨p, none⟩ (.toward w) = ⟨p, some w⟩ := by
            simp only [mv]; rw [ite_eq_left hc]
          rw [hpu, hw, this, ite_eq_right hSb, hd]
        · left; apply same; rw [hw]; simp only [mv]; rw [ite_eq_right hc]
    · left; apply same
      push Not at hy
      have e : wf rule A K f x = pdec rule K f x ⟨p, none⟩ := by
        rw [wf_region (H := fun _ => True) hx fun y h =>
          ⟨fun _ => trivial, fun _ => by_contra fun h' => hy y h' h⟩]
        exact rdec_deep hx fun _ => ⟨trivial, fun _ => trivial⟩
      have hn : pview f x ⟨K x, false⟩ = seesNone := pview_none hx (fun j T hj hT => hsee j T hj hT) _ rfl
      rw [e]
      simp only [pdec, hn, hst, aim, ↓reduceIte, mv]

/-- Particle `z` is dead, `y` is far from the boundary and has at most finished its expansion, and so
has `x`, unless it is near the boundary. -/
def Sep (A : Area) (b : Node) (c : Cf) (z y x : Fin 3) (f : Conf) : Prop :=
  f z = none ∧ Held b (c y) (f y) ∧ (Held b (c x) (f x) ∨ Rim A (f x))

theorem sep_step (hst : (rule seesNone).2 = .stay) {A : Area} {b : Node} {c : Cf} {z y x : Fin 3}
    {f : Conf} (hzy : z ≠ y) (hzx : z ≠ x) (hyx : y ≠ x) (h : Sep A b c z y x f) (hv : ∀ j, Val (c j))
    (hb : ∀ j, (c j).head ≠ b) (hA : ∀ v, Box 20 (v - b) → A.Has v) (hy : Box 6 ((c y).head - b))
    (hfar : ¬ Box 4 ((c x).head - (c y).head)) (k : Fin 3) :
    Sep A b c z y x (ap rule A K b f (.one k)) := by
  obtain ⟨hz, hhy, hhx⟩ := h
  -- `x` and `y` do not see each other
  have hsee : ∀ S T, f y = some S → f x = some T → ¬ Box 2 (T.head - S.head) := by
    intro S T hS hT hB
    have h1 := Held.near (hv y) (hS ▸ hhy)
    rcases hhx with h | ⟨T', hT', v, hv', h3, -⟩
    · have h2 := Held.near (hv x) (hT ▸ h)
      apply hfar
      simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega
    · rw [hT] at hT'; cases hT'
      apply hv' (hA v _)
      simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega
  have hcase : ∀ m : Fin 3, m = z ∨ m = y ∨ m = x := by
    revert hzy hzx hyx; clear * -; revert z y x; decide
  have held_ne : ∀ {j : Fin 3} {S : Silbot.Shape}, Held b (c j) (some S) → S.head ≠ b := by
    intro j S h
    rcases h with h | ⟨h, -⟩ | ⟨w, hw, -, h⟩ <;> cases h
    · exact hb j
    · exact hw
  have held_tail : ∀ {j : Fin 3} {S : Silbot.Shape} {w : Node}, Held b (c j) (some S) → S.tail = some w →
      Held b (c j) (if w = b then none else some ⟨w, none⟩) := by
    intro j S w h hw
    rcases h with h | ⟨h, -⟩ | ⟨w', -, -, h⟩ <;> cases h
    · by_cases hwb : w = b
      · right; left; exact ⟨ite_eq_left hwb, hwb ▸ hw⟩
      · right; right; exact ⟨w, hwb, hw, ite_eq_right hwb⟩
    · cases hw
  rcases hcase k with rfl | rfl | rfl
  · rw [ap_dead hz]; exact ⟨hz, hhy, hhx⟩
  · cases hS : f k with
    | none => rw [ap_dead hS]; exact ⟨hz, hhy, hhx⟩
    | some S =>
      have hhy' : Held b (c k) (some S) := hS ▸ hhy
      have h1 := Held.near (hv k) hhy'
      rcases lone_turn (K := K) (A := A) (b := b) hst hS (held_ne hhy') (fun j T hj hT => by
        rcases hcase j with rfl | rfl | rfl
        · rw [hz] at hT; cases hT
        · exact absurd rfl hj
        · exact hsee S T hS hT) with e | ⟨w, hw, e⟩ | ⟨-, ⟨v, hv', h3⟩, -⟩
      · rw [e]; exact ⟨hz, hhy, hhx⟩
      · rw [e]
        refine ⟨by rw [Function.update_of_ne hzy]; exact hz, ?_, by
          rw [Function.update_of_ne hyx.symm]; exact hhx⟩
        rw [Function.update_self]; exact held_tail hhy' hw
      · exact absurd (hA v (by simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega)) hv'
  · cases hS : f k with
    | none => rw [ap_dead hS]; exact ⟨hz, hhy, hhx⟩
    | some S =>
      have hSb : S.head ≠ b := by
        rcases hhx with h | ⟨S', hS', v, hv', h3, -⟩
        · exact held_ne (hS ▸ h)
        · rw [hS] at hS'; cases hS'
          intro h
          exact hv' (hA v (h ▸ h3.mono (by norm_num)))
      have hz' : ∀ o, Function.update f k o z = none := fun o => by
        rw [Function.update_of_ne hzx]; exact hz
      have hy' : ∀ o, Held b (c y) (Function.update f k o y) := fun o => by
        rw [Function.update_of_ne hyx]; exact hhy
      rcases lone_turn (K := K) (A := A) (b := b) hst hS hSb (fun j T hj hT hB => by
        rcases hcase j with rfl | rfl | rfl
        · rw [hz] at hT; cases hT
        · refine hsee T S hT hS ?_
          simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega
        · exact absurd rfl hj) with e | ⟨w, hw, e⟩ | ⟨-, ⟨v, hv', h3⟩, d, e⟩
      · rw [e]; exact ⟨hz, hhy, hhx⟩
      · rw [e]
        refine ⟨hz' _, hy' _, ?_⟩
        rw [Function.update_self]
        rcases hhx with h | ⟨S', hS', v, hv', h3, h4⟩
        · exact Or.inl (held_tail (hS ▸ h) hw)
        · rw [hS] at hS'; cases hS'
          right
          have hwb : w ≠ b := fun h => hv' (hA v (h ▸ (h4 w hw).mono (by norm_num)))
          rw [ite_eq_right hwb]
          exact ⟨_, rfl, v, hv', h4 w hw, fun _ h => by cases h⟩
      · rw [e]
        refine ⟨hz' _, hy' _, Or.inr ?_⟩
        rw [Function.update_self]
        refine ⟨_, rfl, v, hv', h3.mono (by norm_num), fun w hw => ?_⟩
        cases hw
        have := dirVec_le d
        simp only [Box, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at *; omega

/-- **The particle that enters a new node far from the boundary is close to another one**, if a lone
particle stays. -/
theorem mover_near (hst : (rule seesNone).2 = .stay) {s : Fin 3 → Node} {t : ℕ}
    (hnew : RNew rule K H (con s) t)
    (hdeep : ∀ v, Box 20 (v - (rflow rule K H (con s) (t + 1) (tn t)).head) → H v) : ∃ j, j ≠ tn t ∧
      Box 5 ((rflow rule K H (con s) t j).head - (rflow rule K H (con s) t (tn t)).head) := by
  have hv := con_val s
  have htl : (rflow rule K H (con s) t (tn t)).tail = some (rflow rule K H (con s) (t + 1) (tn t)).head := by
    have h := OneColourProximity.mv_head (emb (rflow rule K H (con s) t)) (rflow rule K H (con s) t (tn t))
      (rdec rule K H (emb (rflow rule K H (con s) t)) (tn t) (rflow rule K H (con s) t (tn t)))
    rw [← rflow_self] at h
    exact h.resolve_left fun h => hnew t le_rfl _ h.symm
  obtain ⟨r, rfl⟩ : ∃ r, t = r + 3 := by
    by_contra hc
    have ht : t = 0 ∨ t = 1 ∨ t = 2 := by
      by_contra h; exact hc ⟨t - 3, by omega⟩
    have h0 : rflow rule K H (con s) t (tn t) = con s (tn t) := by
      rcases ht with rfl | rfl | rfl
      · rfl
      · rw [rflow_other (by decide)]; rfl
      · rw [rflow_other (by decide), rflow_other (by decide)]; rfl
    rw [h0] at htl
    cases htl
  have e : tn (r + 3) = tn r := Fin.ext (by simp only [tn]; omega)
  have e1 : tn r ≠ tn (r + 1) := fun h => by
    have := congrArg Fin.val h; simp only [tn] at this; omega
  have e2 : tn r ≠ tn (r + 2) := fun h => by
    have := congrArg Fin.val h; simp only [tn] at this; omega
  have e3 : rflow rule K H (con s) (r + 3) (tn (r + 3)) = rflow rule K H (con s) (r + 1) (tn r) := by
    rw [e, rflow_other e2, rflow_other e1]
  obtain ⟨v, hv'⟩ : ∃ v, v = (rflow rule K H (con s) (r + 3 + 1) (tn (r + 3))).head := ⟨_, rfl⟩
  have hnew' : ∀ u ≤ r + 3, ∀ j, (rflow rule K H (con s) u j).head ≠ v := by rw [hv']; exact hnew
  rw [← hv'] at hdeep
  have hpv : Box 1 (v - (rflow rule K H (con s) (r + 3) (tn (r + 3))).head) := by
    rw [hv']; exact rflow_near hv _ _
  rw [← hv', e3, rflow_self] at htl
  have hhead0 : (rflow rule K H (con s) (r + 3) (tn (r + 3))).head =
      (rflow rule K H (con s) (r + 1) (tn r)).head := by rw [e3]
  have hnear := rflow_near (rule := rule) (K := K) (H := H) hv r (tn r)
  have hsee : (rflow rule K H (con s) r (tn r)).tail = none ∧
      ∃ j, j ≠ tn r ∧ Box 2 ((rflow rule K H (con s) r j).head - (rflow rule K H (con s) r (tn r)).head) := by
    rw [hhead0] at hpv
    cases hS : rflow rule K H (con s) r (tn r) with
    | mk p tl =>
      rw [hS] at htl hnear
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
        have hd : Deep H p := by
          intro d
          have h1 := dirVec_le d
          refine ⟨hdeep _ ?_, fun g => hdeep _ ?_⟩
          · simp only [Box, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at *; omega
          · have h2 := dirVec_le g
            simp only [Box, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add] at *; omega
        have hn : pview (emb (rflow rule K H (con s) r)) (tn r) ⟨K (tn r), false⟩ = seesNone := by
          refine pview_none (p := p) (congrArg some hS) (fun j T hj hT => ?_) _ rfl
          cases hT; exact hcon j hj
        rw [rdec_deep (congrArg some hS) hd] at htl
        simp only [pdec, hn, hst, aim, ↓reduceIte, mv] at htl
        cases htl
  obtain ⟨hnone, j, hj, hB⟩ := hsee
  have hhead : (rflow rule K H (con s) (r + 3) (tn (r + 3))).head =
      (rflow rule K H (con s) r (tn r)).head := by
    rw [e3, rflow_self]
    exact (OneColourProximity.mv_head _ _ _).resolve_right (by rw [hnone]; simp)
  refine ⟨j, e ▸ hj, ?_⟩
  rw [hhead]
  have h1 := rflow_near' (rule := rule) (K := K) (H := H) hv r 3 j
  simp only [Box, Prod.fst_sub, Prod.snd_sub, Nat.cast_ofNat] at *; omega

end Region

/-! ## Solvers in the half-plane -/

section Solver
variable {a b : ℤ} (hs : Side a b) {rule : View 1 → Option (Fin 1) × Silbot.Action}
  {K : Fin 3 → ZMod 6} {out : View 1 → Finset (List (ZMod 6))}
include hs

omit hs in
theorem con_in {s : Fin 3 → Node} (hh : ∀ i, Half a b (s i)) (i : Fin 3) :
    Half a b (con s i).head ∧ ∀ w, (con s i).tail = some w → Half a b w :=
  ⟨hh i, fun _ h => by cases h⟩

/-- **A bounded motion in the half-plane fails.** -/
theorem side_bounded_fails {s : Fin 3 → Node} (hst : Start s) (hh : ∀ i, Half a b (s i)) {N : ℤ}
    (hN : ∀ t i, Box N (rflow rule K (Half a b) (con s) t i).head) :
    ∃ w : World, w.Admitted ∧ ¬ Solves .proximity (alg rule out) w := by
  have hN0 : 0 ≤ N := by have := hN 0 0; simp only [Box] at this; omega
  obtain ⟨h, hh1, hh2, hh3⟩ : ∃ h : Node, Half a b h ∧ Box (2 * (N + 3)) h ∧ ¬ Box (N + 2) h := by
    refine ⟨(-((N + 3) * (2 * a - b)), -((N + 3) * (2 * b - a))), ?_⟩
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [Half, ht, Box] <;> omega
  have hne : ∀ t i, (rflow rule K (Half a b) (con s) t i).head ≠ h := fun t i e =>
    hh3 (e ▸ (hN t i).mono (by omega))
  refine ⟨⟨sideArea a b (4 * (N + 4)), h, s⟩, admitted_side hs hst (B := 2 * (N + 4)) (by omega) (by omega)
    (fun i => (hN 0 i).mono (by omega)) hh (hh2.mono (by omega)) hh1 (fun i => hne 0 i), fun hsol => ?_⟩
  obtain ⟨t, -, hg⟩ := solved_run (K := K) hsol rr rr_fair
  have hr := run_region (rule := rule) (K := K) (H := Half a b) (A := sideArea a b (4 * (N + 4))) (b := h)
    (N := N) (c := con s) (T := t) (fun x hx => sideArea_has hs (by omega) hx)
    (fun u _ i => hN u i) (fun u _ i => hne _ i) t le_rfl
  have h0 := hg 0 (rflow rule K (Half a b) (con s) t 0) (by
    show sq rule (sideArea a b (4 * (N + 4))) K h rr (emb (con s)) t 0 = _
    rw [hr]; rfl)
  have h1 := box_of_inN2 h0
  have h2 := hN t 0
  apply hh3
  simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega

theorem side_new_infinite {s : Fin 3 → Node} (hst : Start s) (hh : ∀ i, Half a b (s i))
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) (T : ℕ) :
    ∃ t ≥ T, RNew rule K (Half a b) (con s) t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨n, -, hn⟩ := start_box s
  have hb : ∀ t i, Box (n + T) (rflow rule K (Half a b) (con s) t i).head := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro i
      by_cases ht : t ≤ T
      · exact (rflow_box (con_val s) hn t i).mono (by exact_mod_cast by omega)
      · obtain ⟨r, rfl⟩ : ∃ r, t = r + 1 := ⟨t - 1, by omega⟩
        by_cases hi : i = tn r
        · subst hi
          have := hcon r (by omega)
          unfold RNew at this
          push Not at this
          obtain ⟨u, hu, j, hj⟩ := this
          rw [← hj]; exact ih u (by omega) j
        · rw [rflow_other hi]; exact ih r (by omega) i
  obtain ⟨w, hw, hn⟩ := side_bounded_fails (out := out) hs hst hh hb
  exact hn (hsol w hw)

/-- The translation of a solver is not zero. -/
theorem side_drift_ne {s : Fin 3 → Node} (hst : Start s) (hh : ∀ i, Half a b (s i))
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) {E : Node}
    (hE : RDrift rule K (Half a b) (con s) E) : E ≠ 0 := by
  rintro rfl
  obtain ⟨m, q, hq, h⟩ := hE
  obtain ⟨n, -, hn⟩ := start_box s
  have hb : ∀ t i, Box (n + (m + q : ℕ)) (rflow rule K (Half a b) (con s) t i).head := by
    intro t
    induction t using Nat.strong_induction_on with
    | _ t ih =>
      intro i
      by_cases ht : t ≤ m + q
      · exact (rflow_box (con_val s) hn t i).mono (by exact_mod_cast by omega)
      · have := h (t - (m + q))
        rw [show m + q + (t - (m + q)) = t by omega, shift_zero] at this
        rw [this]
        exact ih _ (by omega) i
  obtain ⟨w, hw, hn⟩ := side_bounded_fails (out := out) hs hst hh hb
  exact hn (hsol w hw)

/-- **Together at each new node far from the side.** If a lone particle stays and the rule solves
every instance, then the group is together whenever one enters a new node at depth 40 or more. -/
theorem side_together (hstay : (rule seesNone).2 = .stay) {s : Fin 3 → Node} (hst : Start s)
    (hh : ∀ i, Half a b (s i))
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w) {t : ℕ}
    (hnew : RNew rule K (Half a b) (con s) t)
    (hd : ht a b (rflow rule K (Half a b) (con s) (t + 1) (tn t)).head ≤ -40) :
    Together 11 (rflow rule K (Half a b) (con s) t) := by
  have hdeep : ∀ v, Box 20 (v - (rflow rule K (Half a b) (con s) (t + 1) (tn t)).head) → Half a b v := by
    intro v hv
    have := ht_box_sub hs hv
    simp only [Half]; omega
  obtain ⟨y, hy, hyB⟩ := mover_near hstay hnew hdeep
  obtain ⟨x, hxz, hxy⟩ : ∃ x, x ≠ tn t ∧ x ≠ y := by
    revert hy; clear * -; generalize tn t = z; revert z y; decide
  obtain ⟨h, hhe⟩ : ∃ h, h = (rflow rule K (Half a b) (con s) (t + 1) (tn t)).head := ⟨_, rfl⟩
  rw [← hhe] at hdeep hd
  have hval := rflow_val (rule := rule) (K := K) (H := Half a b) (con_val s) t
  have hz1 : Box 1 (h - (rflow rule K (Half a b) (con s) t (tn t)).head) := by
    rw [hhe]; exact rflow_near (con_val s) _ _
  have hyx : Box 6 ((rflow rule K (Half a b) (con s) t x).head -
      (rflow rule K (Half a b) (con s) t y).head) := by
    by_contra hcon
    obtain ⟨n, hn, hsn⟩ := start_box s
    have hnew' : ∀ u ≤ t, ∀ j, (rflow rule K (Half a b) (con s) u j).head ≠ h := by rw [hhe]; exact hnew
    have hbB : Box (n + (t + 1 : ℕ)) h := hhe ▸ rflow_box (con_val s) hsn (t + 1) (tn t)
    obtain ⟨N, hNe⟩ : ∃ N : ℤ, N = n + t + 21 := ⟨_, rfl⟩
    have hN : ∀ u ≤ t, ∀ i, Box N (rflow rule K (Half a b) (con s) u i).head := fun u hu i =>
      (rflow_box (con_val s) hsn u i).mono (by omega)
    have hbN : Box (N - 20) h := hbB.mono (by push_cast; omega)
    have hhole : Half a b h := hdeep h (by rw [sub_self]; simp [Box])
    have hsol' := hsol ⟨sideArea a b (2 * (N + 2)), h, s⟩ (admitted_side hs hst (B := N + 2) (by omega)
      (by omega) (fun i => (hsn i).mono (by omega)) hh (hbN.mono (by omega)) hhole
      (fun i => hnew' 0 (by omega) i))
    obtain ⟨u, hrest, hg⟩ := solved_run (K := K) hsol' rr rr_fair
    change ∀ v ≥ u, sq rule (sideArea a b (2 * (N + 2))) K h rr (emb (con s)) v =
      sq rule (sideArea a b (2 * (N + 2))) K h rr (emb (con s)) u at hrest
    change ∀ i S, sq rule (sideArea a b (2 * (N + 2))) K h rr (emb (con s)) u i = some S →
      InN2 S.head h at hg
    have hagree : ∀ v, Box (N + 2) v → ((sideArea a b (2 * (N + 2))).Has v ↔ Half a b v) := fun v hv =>
      sideArea_has hs le_rfl hv
    have hr := run_region (rule := rule) (K := K) (b := h) (c := con s) (T := t) hagree
      (fun v hv i => hN v hv.le i) (fun v hv i => hnew' (v + 1) hv i)
    have hA : ∀ v, Box 20 (v - h) → (sideArea a b (2 * (N + 2))).Has v := fun v hv =>
      (hagree v (by simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega)).2 (hdeep v hv)
    have hsep : ∀ m, Sep (sideArea a b (2 * (N + 2))) h (rflow rule K (Half a b) (con s) t) (tn t) y x
        (sq rule (sideArea a b (2 * (N + 2))) K h rr (emb (con s)) (t + 1 + m)) := by
      intro m
      induction m with
      | zero =>
        have hw := wf_region (rule := rule) (K := K) (H := Half a b) (A := sideArea a b (2 * (N + 2)))
          (f := emb (rflow rule K (Half a b) (con s) t)) (i := tn t) rfl (fun v hv => hagree v (by
            have := hN t le_rfl (tn t)
            simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega))
        have e : sq rule (sideArea a b (2 * (N + 2))) K h rr (emb (con s)) (t + 1) =
            Function.update (emb (rflow rule K (Half a b) (con s) t)) (tn t) none := by
          rw [OneColourFixedOpp.sq, hr t le_rfl, rr, ap, hw]
          simp only [push, emb]
          rw [ite_eq_left (by rw [hhe, rflow_self])]
        rw [add_zero, e]
        exact ⟨Function.update_self _ _ _, Or.inl (Function.update_of_ne hy _ _),
          Or.inl (Or.inl (Function.update_of_ne hxz _ _))⟩
      | succ m ih =>
        rw [← add_assoc, OneColourFixedOpp.sq]
        refine sep_step hstay hy.symm hxz.symm hxy.symm ih hval (fun j => hnew' t le_rfl j) hA ?_
          (fun h => hcon (h.mono (by norm_num))) _
        simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega
    obtain ⟨-, h1, h2⟩ := hsep u
    have hclose : ∀ j, Held h (rflow rule K (Half a b) (con s) t j)
        (sq rule (sideArea a b (2 * (N + 2))) K h rr (emb (con s)) (t + 1 + u) j) →
        Box 3 (h - (rflow rule K (Half a b) (con s) t j).head) := by
      intro j hj
      cases hf : sq rule (sideArea a b (2 * (N + 2))) K h rr (emb (con s)) (t + 1 + u) j with
      | none =>
        rw [hf] at hj
        rcases hj with h | ⟨-, h⟩ | ⟨w, -, -, h⟩
        · cases h
        · obtain ⟨d, hd⟩ := hval j _ h
          rw [hd, add_sub_cancel_left]; exact (box_dir d).mono (by norm_num)
        · cases h
      | some S =>
        have h3 := Held.near (hval j) (hf ▸ hj)
        rw [hrest (t + 1 + u) (by omega)] at hf
        have h4 := box_of_inN2 (hg j S hf)
        simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega
    have hx3 : Box 3 (h - (rflow rule K (Half a b) (con s) t x).head) := by
      rcases h2 with h2 | ⟨S, hS, v, hv, h3, -⟩
      · exact hclose x h2
      · exfalso
        rw [hrest (t + 1 + u) (by omega)] at hS
        have h4 := box_of_inN2 (hg x S hS)
        apply hv (hA v _)
        simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega
    have hy3 := hclose y h1
    apply hcon
    simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega
  have hcase : ∀ m : Fin 3, m = tn t ∨ m = y ∨ m = x := by
    revert hy hxz hxy; clear * -; generalize tn t = z; revert z y x; decide
  intro i j
  rcases hcase i with rfl | rfl | rfl <;> rcases hcase j with rfl | rfl | rfl <;>
    (simp only [Box, Prod.fst_sub, Prod.snd_sub] at *; omega)

end Solver

/-! ## A periodic motion misses a part of the half-plane -/

/-- The cross product with `D`. -/
def cr (D x : Node) : ℤ := D.1 * x.2 - D.2 * x.1

theorem cr_add (D x y : Node) : cr D (x + y) = cr D x + cr D y := by
  simp only [cr, Prod.fst_add, Prod.snd_add]; ring

section Miss
variable {rule : View 1 → Option (Fin 1) × Silbot.Action} {K : Fin 3 → ZMod 6}
  {H : Node → Prop} [DecidablePred H]

/-- A periodic motion stays in a strip along its translation. -/
theorem strip {c : Cf} {D : Node} (h : RDrift rule K H c D) :
    ∃ W : ℤ, ∀ t i, |cr D (rflow rule K H c t i).head| ≤ W := by
  obtain ⟨s, q, hq, h⟩ := h
  obtain ⟨W, hW⟩ := ((Finset.range (s + q) ×ˢ (Finset.univ : Finset (Fin 3))).image
    fun p => |cr D (rflow rule K H c p.1 p.2).head|).exists_le
  refine ⟨W, fun t => ?_⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro i
    by_cases ht : t < s + q
    · exact hW _ (Finset.mem_image.2 ⟨(t, i), by simp [ht], rfl⟩)
    · have := h (t - (s + q))
      rw [show s + q + (t - (s + q)) = t by omega] at this
      rw [this]
      have e : cr D (shift D (rflow rule K H c (s + (t - (s + q)))) i).head =
          cr D (rflow rule K H c (s + (t - (s + q))) i).head := by
        simp only [shift, shS, cr_add]
        simp only [cr]; ring
      rw [e]; exact ih _ (by omega) i

theorem misses {a b : ℤ} (hs : Side a b) {c : Cf} {D : Node} (hD : D ≠ 0)
    (h : RDrift rule K (Half a b) c D) (m : ℤ) :
    ∃ x, Half a b x ∧ ∀ t i, ¬ Box m (x - (rflow rule K (Half a b) c t i).head) := by
  obtain ⟨W, hW⟩ := strip h
  -- a direction into the half-plane that is not parallel to `D`
  obtain ⟨v, hv, hcv⟩ : ∃ v : Node, ht a b v ≤ 0 ∧ cr D v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h1 := hcon (-(2 * a - b), -(2 * b - a))
    have h2 := hcon (b, -a)
    apply hD
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      (simp only [ht, cr] at h1 h2
       have h1 := h1 (by norm_num)
       have h2 := h2 (by norm_num)
       exact Prod.ext (by simp only [Prod.fst_zero]; omega) (by simp only [Prod.snd_zero]; omega))
  have hW0 : 0 ≤ W := (abs_nonneg _).trans (hW 0 0)
  let k : ℤ := W + (|D.1| + |D.2|) * |m| + 1
  have hk : 0 < k := by positivity
  refine ⟨(k * v.1, k * v.2), ?_, fun t i hB => ?_⟩
  · have e : ht a b (k * v.1, k * v.2) = k * ht a b v := by simp only [ht]; ring
    simp only [Half, e]
    exact mul_nonpos_of_nonneg_of_nonpos hk.le hv
  · have e : cr D (k * v.1, k * v.2) = k * cr D v := by simp only [cr]; ring
    have h1 : k ≤ |cr D (k * v.1, k * v.2)| := by
      rw [e, abs_mul, abs_of_pos hk]
      exact le_mul_of_one_le_right hk.le (Int.one_le_abs hcv)
    have h2 := hW t i
    revert hB h2
    generalize (rflow rule K (Half a b) c t i).head = u
    intro hB h2
    have h3 : |cr D ((k * v.1, k * v.2) - u)| ≤ (|D.1| + |D.2|) * |m| := by
      obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hB
      have hm := le_abs_self m
      have c1 := abs_le.2 ⟨(neg_le_neg hm).trans b1, b2.trans hm⟩
      have c2 := abs_le.2 ⟨(neg_le_neg hm).trans b3, b4.trans hm⟩
      calc _ ≤ |D.1 * ((k * v.1, k * v.2) - u).2| + |D.2 * ((k * v.1, k * v.2) - u).1| := abs_sub _ _
        _ ≤ |D.1| * |m| + |D.2| * |m| := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left c2 (abs_nonneg _))
            (mul_le_mul_of_nonneg_left c1 (abs_nonneg _))
        _ = _ := by ring
    have h4 : cr D (k * v.1, k * v.2) = cr D ((k * v.1, k * v.2) - u) + cr D u := by
      rw [← cr_add, sub_add_cancel]
    have h5 := abs_add_le (cr D ((k * v.1, k * v.2) - u)) (cr D u)
    rw [← h4] at h5
    have : k = W + (|D.1| + |D.2|) * |m| + 1 := rfl
    omega

end Miss

end OneColourSide

open OneColourProximity OneColourSide Fresh

/-- **Item (1), any rule: what a straight side does.** One colour, any rule, rotations `K`, a start `s`
in the half-plane below a side of one of the six directions; the particles move in turn. Then
1. the motion is eventually periodic up to a translation `E` along the side (`E = 0`: it stays in a
   bounded region, for example it stops); or
2. from some time on nobody reads the boundary, and the motion is periodic up to a translation `D` that
   leads away from the side: the group returns into the plane; or
3. the group separates for ever; or
4. again and again, at depths beyond every bound, it is in a configuration from which it would separate
   for ever in the plane. -/
theorem oneColourSide_outcomes (rule : View 1 → Option (Fin 1) × Silbot.Action) (K : Fin 3 → ZMod 6)
    {a b : ℤ} (hs : Side a b) (s : Fin 3 → Node) (hh : ∀ i, Half a b (s i)) :
    (∃ E, ht a b E = 0 ∧ RDrift rule K (Half a b) (con s) E) ∨
    (∃ D, ht a b D < 0 ∧ ∃ r q, 0 < q ∧ ∀ n,
      (∀ i, ht a b (rflow rule K (Half a b) (con s) (r + n) i).head ≤ -2) ∧
      rflow rule K (Half a b) (con s) (r + q + n) = shift D (rflow rule K (Half a b) (con s) (r + n))) ∨
    Apart (rflow rule K (Half a b) (con s)) ∨
    ∀ T : ℕ, ∃ r ≥ T, 3 ∣ r ∧ (∀ i, ht a b (rflow rule K (Half a b) (con s) r i).head ≤ -T) ∧
      Apart (flow rule K (rflow rule K (Half a b) (con s) r)) :=
  outcomes hs (con_val s) (con_in hh)

/-- **A solver at a straight side.** If the rule solves every admitted instance and a particle that sees
nobody and no boundary stays, then the four outcomes of `oneColourSide_outcomes` hold with more: in the
first `E ≠ 0`, so the group does not stop; in the third, from some time on every new node is at depth
less than 40. -/
theorem oneColourSide_solver (rule : View 1 → Option (Fin 1) × Silbot.Action)
    (out : View 1 → Finset (List (ZMod 6)))
    (hsol : ∀ w : World, w.Admitted → Solves .proximity (alg rule out) w)
    (hst : (rule seesNone).2 = .stay) (K : Fin 3 → ZMod 6) {a b : ℤ} (hs : Side a b)
    {s : Fin 3 → Node} (h0 : Start s) (hh : ∀ i, Half a b (s i)) :
    (∃ E, E ≠ 0 ∧ ht a b E = 0 ∧ RDrift rule K (Half a b) (con s) E) ∨
    (∃ D, ht a b D < 0 ∧ ∃ r q, 0 < q ∧ ∀ n,
      (∀ i, ht a b (rflow rule K (Half a b) (con s) (r + n) i).head ≤ -2) ∧
      rflow rule K (Half a b) (con s) (r + q + n) = shift D (rflow rule K (Half a b) (con s) (r + n))) ∨
    (Apart (rflow rule K (Half a b) (con s)) ∧ ∃ T, ∀ t ≥ T, RNew rule K (Half a b) (con s) t →
      -40 < ht a b (rflow rule K (Half a b) (con s) (t + 1) (tn t)).head) ∨
    ∀ T : ℕ, ∃ r ≥ T, 3 ∣ r ∧ (∀ i, ht a b (rflow rule K (Half a b) (con s) r i).head ≤ -T) ∧
      Apart (flow rule K (rflow rule K (Half a b) (con s) r)) := by
  rcases oneColourSide_outcomes rule K hs s hh with ⟨E, hE, hD⟩ | h | h | h
  · exact Or.inl ⟨E, side_drift_ne hs h0 hh hsol hD, hE, hD⟩
  · exact Or.inr (Or.inl h)
  · refine Or.inr (Or.inr (Or.inl ⟨h, ?_⟩))
    obtain ⟨T, hT⟩ := h 11
    exact ⟨T, fun t ht hn => not_le.1 fun hd => hT t ht (side_together hs hst h0 hh hsol hn hd)⟩
  · exact Or.inr (Or.inr (Or.inr h))

/-- **One side is not enough.** A motion in the half-plane that is periodic up to a translation `D ≠ 0`
(the first two outcomes for a solver) stays away from some node by any given distance `m`. -/
theorem oneColourSide_misses (rule : View 1 → Option (Fin 1) × Silbot.Action) (K : Fin 3 → ZMod 6)
    {a b : ℤ} (hs : Side a b) (s : Fin 3 → Node) {D : Node} (hD : D ≠ 0)
    (h : RDrift rule K (Half a b) (con s) D) (m : ℤ) :
    ∃ x, Half a b x ∧ ∀ t i, ¬ Box m (x - (rflow rule K (Half a b) (con s) t i).head) :=
  misses hs hD h m

end MobilityMatters.Survey.BlackHoleSearchAmoebots

module

public import MobilityMatters.Common.ClogBounds
public import MobilityMatters.Assemble.GraphAgents.Directed

@[expose] public section

/-!
# Dispersion on directed graphs (12 Nov 2026, defect queue item 37)

Over the directed engine `Assemble/DirectedAgents.lean`:

* **`Ω(k)` rounds** ([Italiano2022Directed] Theorem 3): on the directed cycle of `k` nodes with
  the `k` agents on one node, an agent is at most `t` arcs from the start after `t` rounds, so
  the agents are on distinct nodes only from round `k − 1` on (`cycle_lower`, `needsOmega`).
* **A solver** (the non-vacuity witness), `rotorProg`: a settled agent keeps a rotor (its memory
  `r + 1`); an unsettled agent on a node with a settled agent leaves by that agent's rotor, which
  then advances; on a node without one, the unsettled agent with the least label settles.  On a
  strongly connected digraph an agent that stayed unsettled for ever would, from the round on
  which no agent settles any more, visit some node infinitely often, hence (the rotor there
  cycling through the out-ports) every node, including a node without a settled agent, where it
  would settle (`rotor_solves`).
* **The identifier charge** (task 501): `log2_le_clog_charge`, `log2_team_le_dBits`: every
  program is charged at least `log₂ k` bits by `dBits`; the single copy used by the directed
  `Ω(log k)` memory rows (`DirectedMemoryLower.lean`, `Rows/Directed.lean`).
-/

namespace MobilityMatters.Survey.Dispersion.DirectedRows

open MobilityMatters.Formalization
open MobilityMatters.Assemble.DirectedAgents

/-! ## The directed cycle and the lower bound -/

/-- The directed cycle on `k` nodes. -/
def cycleGraph (k : ℕ) (hk : 1 ≤ k) : DiGraph k where
  deg _ := 1
  head v _ := ⟨(v.val + 1) % k, Nat.mod_lt _ (by omega)⟩

theorem cycle_reach_add (k : ℕ) (hk : 1 ≤ k) (d : ℕ) (v : Fin k) :
    (cycleGraph k hk).Reach v ⟨(v.val + d) % k, Nat.mod_lt _ (by omega)⟩ := by
  induction d generalizing v with
  | zero =>
    have : (⟨(v.val + 0) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = v :=
      Fin.ext (by simp [Nat.mod_eq_of_lt v.isLt])
    rw [this]; exact .refl v
  | succ d ih =>
    refine .step v ⟨0, by simp [cycleGraph]⟩ _ ?_
    have h := ih ((cycleGraph k hk).head v ⟨0, by simp [cycleGraph]⟩)
    have e : (⟨(((cycleGraph k hk).head v ⟨0, by simp [cycleGraph]⟩).val + d) % k,
        Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨(v.val + (d + 1)) % k, Nat.mod_lt _ (by omega)⟩ := by
      apply Fin.ext
      simp only [cycleGraph]
      rw [Nat.mod_add_mod]; congr 1; ring
    rw [e] at h; exact h

theorem cycle_strong (k : ℕ) (hk : 1 ≤ k) : (cycleGraph k hk).StronglyConnected := by
  intro v u
  have h := cycle_reach_add k hk (u.val + k - v.val) v
  have e : (⟨(v.val + (u.val + k - v.val)) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = u := by
    apply Fin.ext
    simp only
    have := v.isLt
    rw [show v.val + (u.val + k - v.val) = u.val + k by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt u.isLt]
  rw [e] at h; exact h

/-- **The rooted cycle**: `k` agents on node `0` of the directed cycle of `k` nodes. -/
def cycleInst (k : ℕ) (hk : 1 ≤ k) : DInstance where
  n := k
  G := cycleGraph k hk
  team := k
  hteam := hk
  start _ := ⟨0, by omega⟩
  labels i := i.val

theorem cycleInst_ok (k : ℕ) (hk : 1 ≤ k) : InstanceOk (cycleInst k hk) :=
  ⟨cycle_strong k hk, le_rfl, fun a b h => Fin.ext h, fun i => by
    show i.val < k + k ^ 2; have : i.val < k := i.isLt; nlinarith⟩

/-- A move on the cycle advances by at most one node. -/
theorem moveBy_cycle_le (k : ℕ) (hk : 1 ≤ k) (v : Fin k) (o : Option ℕ) :
    (moveBy (cycleGraph k hk) v o).val ≤ v.val + 1 := by
  cases o with
  | none => simp [moveBy]
  | some p =>
    simp only [moveBy]
    split_ifs
    · simp only [cycleGraph]; exact (Nat.mod_le _ _)
    · omega

/-- After `t` rounds every agent is on a node `≤ t`. -/
theorem pos_le (hop : Bool) (alg : DProgram) (k : ℕ) (hk : 1 ≤ k) :
    ∀ t i, (run hop alg (cycleInst k hk) t i).1.val ≤ t
  | 0, i => by simp [run, cycleInst]
  | t + 1, i => by
    have ih := pos_le hop alg k hk t i
    show (moveBy (cycleGraph k hk) _ _).val ≤ t + 1
    exact (moveBy_cycle_le k hk _ _).trans (by omega)

/-- **The agents are dispersed on the rooted cycle only from round `k − 1`.** -/
theorem cycle_lower (hop : Bool) (alg : DProgram) (k : ℕ) (hk : 1 ≤ k) (t : ℕ)
    (hd : DispersedAt hop alg (cycleInst k hk) t) : k ≤ t + 1 := by
  have hinj := hd.1
  let g : Fin k → Fin (t + 1) := fun i =>
    ⟨(run hop alg (cycleInst k hk) t i).1.val, Nat.lt_succ_of_le (pos_le hop alg k hk t i)⟩
  have hg : Function.Injective g := by
    intro a b hab
    apply hinj
    exact Fin.ext (by simpa [g] using congrArg Fin.val hab)
  simpa using Fintype.card_le_of_injective g hg

/-- **[Italiano2022Directed] Theorem 3, on the directed engine**: every program that disperses on
every admitted instance needs at least `k − 1` rounds on the rooted cycle of `k` nodes. -/
theorem needsOmega (axes : MobilityMatters.Assemble.GraphAgents.GraphAgentAxes)
    (goal : MobilityMatters.Assemble.GraphAgents.GraphAgentGoal)
    (communication : MobilityMatters.Assemble.GraphAgents.Assumptions.Model.Communication.Meaning) :
    NeedsOmegaTimeT (composeDirected axes goal communication) (fun w => (composeDirected axes goal communication).team w) := by
  intro alg hsol
  refine ⟨1, one_pos, fun N => ?_⟩
  have hk : 1 ≤ N + 1 := by omega
  refine ⟨cycleInst (N + 1) hk, cycleInst_ok _ hk, trivial, le_succ_of_le le_rfl, Or.inr ?_⟩
  obtain ⟨⟨t, ht⟩, -⟩ := hsol _ (cycleInst_ok _ hk) trivial
  have hb : ∃ T, DTimeBound _ alg (cycleInst (N + 1) hk) T := ⟨t, t, le_rfl, ht⟩
  have := dTime_ge hb (fun t' h => Nat.sub_le_of_le_add (cycle_lower _ alg (N + 1) hk t' h))
  show N + 1 ≤ 1 * dTime _ alg (cycleInst (N + 1) hk) + 1
  omega
where le_succ_of_le {a b : ℕ} (h : a ≤ b) : a ≤ b + 1 := Nat.le_succ_of_le h

/-! ## The rotor solver -/

open Classical in
/-- The rotor of a settled agent among `s` (there is at most one on a node). -/
noncomputable def settledRotor (s : Multiset (ℕ × ℕ)) : Option ℕ :=
  if h : ∃ x ∈ s, 1 ≤ x.2 then some ((Classical.choose h).2 - 1) else none

open Classical in
/-- **The step**: memory `0` unsettled, `r + 1` settled with rotor `r`.  A settled agent stays
and advances its rotor when unsettled agents are on its node; an unsettled agent leaves by the
rotor of the settled agent on its node, or settles there (rotor `0`) if there is none and its
label is the least among the agents there. -/
noncomputable def rotorStep (v : DView) : ℕ × Option ℕ :=
  if 1 ≤ v.own then
    ((if ∃ x ∈ v.others, x.2 = 0 then v.own % v.outDeg + 1 else v.own), none)
  else match settledRotor v.others with
    | some r => (0, some r)
    | none => ((if ∀ x ∈ v.others, v.label < x.1 then 1 else 0), none)

/-- **The rotor program.** -/
noncomputable def rotorProg : DProgram := ⟨0, rotorStep⟩

section run

variable (hop : Bool) (w : DInstance)

/-- Agent `i` is settled in `c`. -/
def St (c : DConf w) (i : Fin w.team) : Prop := 1 ≤ (c i).2

/-- The invariant: at most one settled agent per node, and a settled agent's memory (its rotor
plus one) is at most the out-degree of its node. -/
def Inv (c : DConf w) : Prop :=
  (∀ i j, St w c i → St w c j → (c i).1 = (c j).1 → i = j) ∧
    ∀ i, St w c i → (c i).2 ≤ w.G.deg (c i).1

variable {hop w}

theorem mem_others (c : DConf w) (i : Fin w.team) (x : ℕ × ℕ) :
    x ∈ (view hop w c i).others ↔ ∃ j, j ≠ i ∧ (c j).1 = (c i).1 ∧ (w.labels j, (c j).2) = x := by
  classical
  simp only [view, agentsAt, Multiset.mem_map, Finset.mem_val, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, ⟨h1, h2⟩, h3⟩; exact ⟨j, fun h => h2 (by rw [h]), h1, h3⟩
  · rintro ⟨j, h1, h2, h3⟩; exact ⟨j, ⟨h2, fun h => h1 (Option.some_inj.1 h)⟩, h3⟩

theorem round_eq (c : DConf w) (i : Fin w.team) :
    round hop rotorProg w c i =
      (moveBy w.G (c i).1 (rotorStep (view hop w c i)).2, (rotorStep (view hop w c i)).1) := rfl

/-- (A) A settled agent stays; its rotor advances iff an unsettled agent is on its node. -/
theorem round_settled (c : DConf w) (i : Fin w.team) (hi : St w c i) :
    (round hop rotorProg w c i).1 = (c i).1 ∧
      (round hop rotorProg w c i).2 =
        if (∃ j, j ≠ i ∧ (c j).1 = (c i).1 ∧ (c j).2 = 0) then (c i).2 % w.G.deg (c i).1 + 1
        else (c i).2 := by
  classical
  have hown : 1 ≤ (view hop w c i).own := hi
  have hex : (∃ x ∈ (view hop w c i).others, x.2 = 0) ↔
      ∃ j, j ≠ i ∧ (c j).1 = (c i).1 ∧ (c j).2 = 0 := by
    constructor
    · rintro ⟨x, hx, h0⟩
      obtain ⟨j, h1, h2, rfl⟩ := (mem_others c i x).1 hx
      exact ⟨j, h1, h2, h0⟩
    · rintro ⟨j, h1, h2, h0⟩
      exact ⟨_, (mem_others c i _).2 ⟨j, h1, h2, rfl⟩, h0⟩
  rw [round_eq]
  simp only [rotorStep, hown, ↓reduceIte, moveBy, true_and]
  simp only [hex]
  rfl

/-- (B) An unsettled agent on a node with a settled agent `j` leaves by `j`'s rotor. -/
theorem round_follow (c : DConf w) (hinv : Inv w c) (i j : Fin w.team) (hi : (c i).2 = 0)
    (hj : St w c j) (hij : (c j).1 = (c i).1) :
    round hop rotorProg w c i = (moveBy w.G (c i).1 (some ((c j).2 - 1)), 0) := by
  classical
  have hji : j ≠ i := by rintro rfl; unfold St at hj; omega
  have hex : ∃ x ∈ (view hop w c i).others, 1 ≤ x.2 :=
    ⟨_, (mem_others c i _).2 ⟨j, hji, hij, rfl⟩, hj⟩
  have hsr : settledRotor (view hop w c i).others = some ((c j).2 - 1) := by
    unfold settledRotor
    rw [dif_pos hex]
    obtain ⟨hmem, hge⟩ := Classical.choose_spec hex
    obtain ⟨j', _, h2, h3⟩ := (mem_others c i _).1 hmem
    have hj' : St w c j' := by unfold St; rw [← h3] at hge; exact hge
    have := hinv.1 j' j hj' hj (h2.trans hij.symm)
    subst this
    rw [← h3]
  have hown : ¬ 1 ≤ (view hop w c i).own := by show ¬ 1 ≤ (c i).2; omega
  rw [round_eq]
  simp only [rotorStep, hown, ↓reduceIte, hsr]

/-- (C) An unsettled agent on a node without a settled agent stays, and settles iff its label is
the least there. -/
theorem round_free (c : DConf w) (i : Fin w.team) (hi : (c i).2 = 0)
    (hno : ∀ j, (c j).1 = (c i).1 → (c j).2 = 0) :
    round hop rotorProg w c i = ((c i).1,
      if (∀ j, j ≠ i → (c j).1 = (c i).1 → w.labels i < w.labels j) then 1 else 0) := by
  classical
  have hsr : settledRotor (view hop w c i).others = none := by
    unfold settledRotor
    rw [dif_neg]
    rintro ⟨x, hx, hge⟩
    obtain ⟨j, _, h2, rfl⟩ := (mem_others c i x).1 hx
    have := hno j h2; simp only at hge; omega
  have hown : ¬ 1 ≤ (view hop w c i).own := by show ¬ 1 ≤ (c i).2; omega
  have hall : (∀ x ∈ (view hop w c i).others, (view hop w c i).label < x.1) ↔
      ∀ j, j ≠ i → (c j).1 = (c i).1 → w.labels i < w.labels j := by
    constructor
    · intro h j h1 h2; exact h _ ((mem_others c i _).2 ⟨j, h1, h2, rfl⟩)
    · intro h x hx
      obtain ⟨j, h1, h2, rfl⟩ := (mem_others c i x).1 hx
      exact h j h1 h2
  rw [round_eq]
  simp only [rotorStep, hown, ↓reduceIte, hsr, moveBy, hall]

/-- An unsettled agent stays unsettled or settles; a settled agent stays settled and does not
move. -/
theorem round_cases (c : DConf w) (hinv : Inv w c) (i : Fin w.team) :
    (St w c i → St w (round hop rotorProg w c) i ∧ (round hop rotorProg w c i).1 = (c i).1) ∧
    (¬ St w c i → St w (round hop rotorProg w c) i →
      (round hop rotorProg w c i).1 = (c i).1 ∧ (∀ j, (c j).1 = (c i).1 → (c j).2 = 0) ∧
      ∀ j, j ≠ i → (c j).1 = (c i).1 → w.labels i < w.labels j) := by
  classical
  constructor
  · intro hi
    obtain ⟨h1, h2⟩ := round_settled (hop := hop) c i hi
    refine ⟨?_, h1⟩
    unfold St; rw [h2]; split_ifs <;> [omega; exact hi]
  · intro hi hs
    have hi0 : (c i).2 = 0 := by unfold St at hi; omega
    by_cases hset : ∃ j, St w c j ∧ (c j).1 = (c i).1
    · obtain ⟨j, hj, hij⟩ := hset
      have := round_follow (hop := hop) c hinv i j hi0 hj hij
      unfold St at hs; rw [this] at hs; simp at hs
    · have hno : ∀ j, (c j).1 = (c i).1 → (c j).2 = 0 := by
        intro j hj; by_contra h; exact hset ⟨j, by unfold St; omega, hj⟩
      have := round_free (hop := hop) c i hi0 hno
      unfold St at hs; rw [this] at hs
      refine ⟨by rw [this], hno, ?_⟩
      simp only at hs
      split_ifs at hs with hmin
      · exact hmin
      · omega

theorem inv_round (c : DConf w) (hinv : Inv w c) (hdeg : ∀ v, 1 ≤ w.G.deg v)
    : Inv w (round hop rotorProg w c) := by
  classical
  refine ⟨fun i j hi hj hij => ?_, fun i hi => ?_⟩
  · by_cases hci : St w c i <;> by_cases hcj : St w c j
    · have ei := ((round_cases (hop := hop) c hinv i).1 hci).2
      have ej := ((round_cases (hop := hop) c hinv j).1 hcj).2
      exact hinv.1 i j hci hcj (by rw [← ei, ← ej, hij])
    · exfalso
      obtain ⟨ej, hnoj, -⟩ := (round_cases (hop := hop) c hinv j).2 hcj hj
      have ei := ((round_cases (hop := hop) c hinv i).1 hci).2
      have := hnoj i (by rw [← ei, hij, ej]); unfold St at hci; omega
    · exfalso
      obtain ⟨ei, hnoi, -⟩ := (round_cases (hop := hop) c hinv i).2 hci hi
      have ej := ((round_cases (hop := hop) c hinv j).1 hcj).2
      have := hnoi j (by rw [← ej, ← hij, ei]); unfold St at hcj; omega
    · by_contra hne
      obtain ⟨ei, -, hmi⟩ := (round_cases (hop := hop) c hinv i).2 hci hi
      obtain ⟨ej, -, hmj⟩ := (round_cases (hop := hop) c hinv j).2 hcj hj
      have h1 := hmi j (Ne.symm hne) (by rw [← ej, ← hij, ei])
      have h2 := hmj i hne (by rw [← ei, hij, ej])
      omega
  · by_cases hci : St w c i
    · obtain ⟨h1, h2⟩ := round_settled (hop := hop) c i hci
      rw [h1, h2]
      have hd := hdeg (c i).1
      split_ifs
      · have := Nat.mod_lt (c i).2 (show 0 < w.G.deg (c i).1 by omega); omega
      · exact hinv.2 i hci
    · obtain ⟨ei, hno, hmin⟩ := (round_cases (hop := hop) c hinv i).2 hci hi
      have hi0 : (c i).2 = 0 := by unfold St at hci; omega
      rw [round_free (hop := hop) c i hi0 hno]
      simp only [if_pos hmin]
      exact hdeg _

end run

/-! ## The rotor program disperses -/

section main

variable {hop : Bool} {w : DInstance}

theorem deg_pos_of_reach {n : ℕ} {G : DiGraph n} {v u : Fin n} (h : G.Reach v u) (hne : v ≠ u) :
    1 ≤ G.deg v := by
  cases h with
  | refl => exact absurd rfl hne
  | step _ p _ _ => exact Nat.one_le_iff_ne_zero.2 fun h0 => Fin.elim0 (h0 ▸ p)

theorem deg_pos (hsc : w.G.StronglyConnected) (hn : 2 ≤ w.n) (v : Fin w.n) : 1 ≤ w.G.deg v := by
  by_cases hv : v.val = 0
  · exact deg_pos_of_reach (hsc v ⟨1, by omega⟩) (fun h => by
      have := congrArg Fin.val h; simp at this; omega)
  · exact deg_pos_of_reach (hsc v ⟨0, by omega⟩) (fun h => by
      have := congrArg Fin.val h; simp at this; omega)

theorem inv_run (hdeg : ∀ v, 1 ≤ w.G.deg v) :
    ∀ t, Inv w (run hop rotorProg w t)
  | 0 => ⟨fun i _ hi => by simp [St, run, rotorProg] at hi, fun i hi => by
      simp [St, run, rotorProg] at hi⟩
  | t + 1 => inv_round _ (inv_run hdeg t) hdeg

theorem settled_stays (hdeg : ∀ v, 1 ≤ w.G.deg v) {t : ℕ} {i : Fin w.team}
    (h : St w (run hop rotorProg w t) i) :
    ∀ e, St w (run hop rotorProg w (t + e)) i ∧
      (run hop rotorProg w (t + e) i).1 = (run hop rotorProg w t i).1
  | 0 => ⟨h, rfl⟩
  | e + 1 => by
    obtain ⟨h1, h2⟩ := settled_stays hdeg h e
    have := (round_cases (hop := hop) _ (inv_run hdeg (t + e)) i).1 h1
    exact ⟨this.1, this.2.trans h2⟩

/-- A monotone bounded sequence of naturals is eventually constant. -/
theorem eventually_const (f : ℕ → ℕ) (mono : ∀ t, f t ≤ f (t + 1)) (B : ℕ)
    (bdd : ∀ t, f t ≤ B) : ∃ T, ∀ t ≥ T, f t = f T := by
  have mono' : ∀ a b, a ≤ b → f a ≤ f b := fun a b h => by
    induction b, h using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ ih => exact ih.trans (mono b)
  have aux : ∀ m T, B - f T ≤ m → ∃ T', ∀ t ≥ T', f t = f T' := by
    intro m
    induction m with
    | zero =>
      intro T hT
      refine ⟨T, fun t ht => le_antisymm ?_ (mono' T t ht)⟩
      have := bdd t; omega
    | succ m ih =>
      intro T hT
      by_cases h : ∀ t ≥ T, f t = f T
      · exact ⟨T, h⟩
      · push_neg at h
        obtain ⟨t, ht, hne⟩ := h
        have hlt : f T < f t := lt_of_le_of_ne (mono' T t ht) (Ne.symm hne)
        exact ih t (by have := bdd t; omega)
  exact aux _ 0 le_rfl

/-- **The rotor program disperses on every admitted instance.** -/
theorem rotor_solves (hw : InstanceOk w) : ∃ t, DispersedAt hop rotorProg w t := by
  classical
  obtain ⟨hsc, hkn, hlab, -⟩ := hw
  set R := run hop rotorProg w with hR
  by_cases hn : w.n ≤ 1
  · refine ⟨0, fun a b _ => Fin.ext (by have := a.isLt; have := b.isLt; omega), ?_⟩
    intro t' _ i
    apply Fin.ext
    have := (R t' i).1.isLt; have := (R 0 i).1.isLt; omega
  have hdeg : ∀ v, 1 ≤ w.G.deg v := deg_pos hsc (by omega)
  have hinv : ∀ t, Inv w (R t) := inv_run (hop := hop) hdeg
  -- the settled sets grow and are eventually constant
  let SS : ℕ → Finset (Fin w.team) := fun t => Finset.univ.filter fun i => St w (R t) i
  have hsub : ∀ t, SS t ⊆ SS (t + 1) := by
    intro t i hi
    simp only [SS, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (settled_stays (hop := hop) hdeg hi 1).1
  obtain ⟨T0, hT0⟩ := eventually_const (fun t => (SS t).card)
    (fun t => Finset.card_le_card (hsub t)) w.team
    (fun t => (Finset.card_le_univ _).trans (by simp))
  have hsubT : ∀ e, SS T0 ⊆ SS (T0 + e) := by
    intro e
    induction e with
    | zero => exact le_rfl
    | succ e ih => exact ih.trans (hsub _)
  have hSS : ∀ t ≥ T0, SS t = SS T0 := by
    intro t ht
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact (Finset.eq_of_subset_of_card_le (hsubT e) (hT0 _ ht).le).symm
  have hSt : ∀ t ≥ T0, ∀ i, St w (R t) i ↔ St w (R T0) i := by
    intro t ht i
    have := congrArg (fun S => i ∈ S) (hSS t ht)
    simpa [SS] using this
  by_cases hall : ∀ i, St w (R T0) i
  · refine ⟨T0, fun a b hab => (hinv T0).1 a b (hall a) (hall b) hab, ?_⟩
    intro t' ht' i
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le ht'
    exact (settled_stays (hop := hop) hdeg (hall i) e).2
  exfalso
  push_neg at hall
  obtain ⟨a, ha⟩ := hall
  have hunset : ∀ t ≥ T0, ¬ St w (R t) a := fun t ht h => ha ((hSt t ht a).1 h)
  -- (a) after `T0`, an unsettled agent is always on a node with a settled agent
  have hnofree : ∀ t ≥ T0, ∀ i, ¬ St w (R t) i → ∃ j, St w (R t) j ∧ (R t j).1 = (R t i).1 := by
    intro t ht i hi
    by_contra hcon
    push_neg at hcon
    let A := Finset.univ.filter fun j => (R t j).1 = (R t i).1
    obtain ⟨m, hmA, hmin⟩ := Finset.exists_min_image A w.labels ⟨i, by simp [A]⟩
    have hmv : (R t m).1 = (R t i).1 := by simpa [A] using hmA
    have hno : ∀ j, (R t j).1 = (R t m).1 → (R t j).2 = 0 := by
      intro j hj
      by_contra h0
      exact hcon j (by unfold St; omega) (hj.trans hmv)
    have hm0 : (R t m).2 = 0 := hno m rfl
    have hfree := round_free (hop := hop) (R t) m hm0 hno
    have hlt : ∀ j, j ≠ m → (R t j).1 = (R t m).1 → w.labels m < w.labels j := by
      intro j hjm hj
      have hle := hmin j (by simp [A, hj.trans hmv])
      exact lt_of_le_of_ne hle (fun h => hjm (hlab h).symm)
    have hst : St w (R (t + 1)) m := by
      show 1 ≤ (round hop rotorProg w (R t) m).2
      rw [hfree]; simp only; rw [if_pos hlt]
    have h1 := (hSt (t + 1) (by omega) m).1 hst
    have h2 := (hSt t ht m).2 h1
    unfold St at h2; omega
  -- occupation by unsettled agents
  let Occ : Fin w.n → ℕ → Prop := fun v t => ∃ i, ¬ St w (R t) i ∧ (R t i).1 = v
  let InfOcc : Fin w.n → Prop := fun v => ∀ T, ∃ t ≥ T, t ≥ T0 ∧ Occ v t
  -- an occupied node after `T0` has a settled agent from `T0` on
  have hset_of_occ : ∀ v t, t ≥ T0 → Occ v t →
      ∃ j, St w (R T0) j ∧ (R T0 j).1 = v := by
    rintro v t ht ⟨i, hi, rfl⟩
    obtain ⟨j, hj, hji⟩ := hnofree t ht i hi
    have hj0 := (hSt t ht j).1 hj
    obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le ht
    exact ⟨j, hj0, ((settled_stays (hop := hop) hdeg hj0 e).2).symm.trans hji⟩
  -- (d) the rotor of the settled agent of an infinitely occupied node visits every port
  have hspread : ∀ v, InfOcc v → ∀ p : Fin (w.G.deg v), InfOcc (w.G.head v p) := by
    intro v hio p
    obtain ⟨T1, -, hT1, hocc1⟩ := hio T0
    obtain ⟨s, hs, hsv⟩ := hset_of_occ v T1 hT1 hocc1
    have hdpos : 0 < w.G.deg v := hdeg v
    -- the settled agent `s` stays on `v`
    have hsat : ∀ t ≥ T0, St w (R t) s ∧ (R t s).1 = v := by
      intro t ht
      obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le ht
      obtain ⟨h1, h2⟩ := settled_stays (hop := hop) hdeg hs e
      exact ⟨h1, h2.trans hsv⟩
    let Rot : ℕ → ℕ := fun t => (R t s).2 - 1
    have hrot_lt : ∀ t ≥ T0, Rot t < (w.G.deg v) := by
      intro t ht
      obtain ⟨h1, h2⟩ := hsat t ht
      have := (hinv t).2 s h1
      unfold St at h1; rw [h2] at this
      show (R t s).2 - 1 < (w.G.deg v); omega
    have hrot_step : ∀ t ≥ T0, Rot (t + 1) = if Occ v t then (Rot t + 1) % (w.G.deg v) else Rot t := by
      intro t ht
      obtain ⟨h1, h2⟩ := hsat t ht
      obtain ⟨-, hm⟩ := round_settled (hop := hop) (R t) s h1
      have hiff : (∃ j, j ≠ s ∧ (R t j).1 = (R t s).1 ∧ (R t j).2 = 0) ↔ Occ v t := by
        constructor
        · rintro ⟨j, -, hj1, hj2⟩; exact ⟨j, by unfold St; omega, hj1.trans h2⟩
        · rintro ⟨j, hj1, hj2⟩
          refine ⟨j, fun h => hj1 (h ▸ h1), hj2.trans h2.symm, by unfold St at hj1; omega⟩
      have hm' : (R (t + 1) s).2 = if Occ v t then (R t s).2 % (w.G.deg v) + 1 else (R t s).2 := by
        show (round hop rotorProg w (R t) s).2 = _
        rw [hm]
        by_cases hO : Occ v t
        · rw [if_pos (hiff.2 hO), if_pos hO, h2]
        · rw [if_neg (fun h => hO (hiff.1 h)), if_neg hO]
      have hge : 1 ≤ (R t s).2 := h1
      show (R (t + 1) s).2 - 1 = _
      rw [hm']
      split_ifs
      · show (R t s).2 % (w.G.deg v) + 1 - 1 = ((R t s).2 - 1 + 1) % (w.G.deg v)
        rw [Nat.sub_add_cancel hge]; omega
      · rfl
    -- the rotor is constant between occupations
    have hrot_const : ∀ T ≥ T0, ∀ e, (∀ s', T ≤ s' → s' < T + e → ¬ Occ v s') →
        Rot (T + e) = Rot T := by
      intro T hT e
      induction e with
      | zero => intro _; rfl
      | succ e ih =>
        intro hno
        rw [← Nat.add_assoc, hrot_step (T + e) (by omega), if_neg (hno _ (by omega) (by omega)),
          ih (fun s' h1 h2 => hno s' h1 (by omega))]
    -- the next occupation keeps the rotor
    have hnext : ∀ T ≥ T0, ∃ t ≥ T, Occ v t ∧ Rot t = Rot T := by
      intro T hT
      have hex : ∃ e, Occ v (T + e) := by
        obtain ⟨t, ht, -, hocc⟩ := hio T
        exact ⟨t - T, by rw [Nat.add_sub_cancel' ht]; exact hocc⟩
      let e := Nat.find hex
      refine ⟨T + e, by omega, Nat.find_spec hex, hrot_const T hT e ?_⟩
      intro s' h1 h2 hocc
      have := Nat.find_min hex (show s' - T < e by omega)
      rw [Nat.add_sub_cancel' h1] at this
      exact this hocc
    have hcyc : ∀ m, ∀ T ≥ T0, ∃ t ≥ T, Occ v t ∧ Rot t = (Rot T + m) % (w.G.deg v) := by
      intro m
      induction m with
      | zero =>
        intro T hT
        obtain ⟨t, ht, hocc, hr⟩ := hnext T hT
        exact ⟨t, ht, hocc, by rw [hr, Nat.add_zero, Nat.mod_eq_of_lt (hrot_lt T hT)]⟩
      | succ m ih =>
        intro T hT
        obtain ⟨t, ht, hocc, hr⟩ := ih T hT
        obtain ⟨t', ht', hocc', hr'⟩ := hnext (t + 1) (by omega)
        refine ⟨t', by omega, hocc', ?_⟩
        rw [hr', hrot_step t (by omega), if_pos hocc, hr, ← Nat.add_assoc,
          Nat.add_mod (Rot T + m) 1, Nat.add_mod ((Rot T + m) % _) 1, Nat.mod_mod]
    intro T
    obtain ⟨t, ht, hocc, hr⟩ := hcyc (p.val + (w.G.deg v) - Rot (max T T0)) (max T T0) (le_max_right _ _)
    have hrp : Rot t = p.val := by
      rw [hr]
      have := hrot_lt (max T T0) (le_max_right _ _)
      rw [show Rot (max T T0) + (p.val + (w.G.deg v) - Rot (max T T0)) = p.val + (w.G.deg v) by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
    obtain ⟨i, hi, hiv⟩ := hocc
    have htT0 : t ≥ T0 := le_trans (le_max_right _ _) ht
    obtain ⟨hs1, hs2⟩ := hsat t htT0
    have hi0 : (R t i).2 = 0 := by unfold St at hi; omega
    have hfol := round_follow (hop := hop) (R t) (hinv t) i s hi0 hs1 (hs2.trans hiv.symm)
    refine ⟨t + 1, by omega, by omega, i, ?_, ?_⟩
    · show ¬ 1 ≤ (round hop rotorProg w (R t) i).2
      rw [hfol]; omega
    · show (round hop rotorProg w (R t) i).1 = _
      rw [hfol]
      have hlt : (R t s).2 - 1 < w.G.deg (R t i).1 := by
        rw [hiv]; exact hrot_lt t htT0
      simp only [moveBy, dif_pos hlt]
      have key : ∀ (x : Fin w.n) (hx : x = v) (q : Fin (w.G.deg x)), q.val = p.val →
          w.G.head x q = w.G.head v p := by
        rintro x rfl q hq; rw [Fin.ext hq]
      exact key _ hiv _ hrp
  -- (e) infinite occupation spreads along arcs
  have hreach : ∀ v u, w.G.Reach v u → InfOcc v → InfOcc u := by
    intro v u h
    induction h with
    | refl => exact id
    | step v p u _ ih => exact fun hio => ih (hspread v hio p)
  -- (g) the agent `a` is infinitely often on some node
  have hsome : ∃ v, InfOcc v := by
    by_contra hcon
    push_neg at hcon
    have : ∀ v, ∃ T, ∀ t ≥ T, (R t a).1 ≠ v := by
      intro v
      have h' : ¬ ∀ T, ∃ t ≥ T, t ≥ T0 ∧ Occ v t := hcon v
      push Not at h'
      obtain ⟨T, hT⟩ := h'
      refine ⟨max T T0, fun t ht hpos => ?_⟩
      exact hT t (le_trans (le_max_left _ _) ht) (le_trans (le_max_right _ _) ht)
        ⟨a, hunset t (le_trans (le_max_right _ _) ht), hpos⟩
    choose Tv hTv using this
    let T' := max T0 (Finset.univ.sup Tv)
    exact hTv (R T' a).1 T' (le_trans (Finset.le_sup (Finset.mem_univ _)) (le_max_right _ _)) rfl
  -- (h) some node has no settled agent
  have hfree : ∃ u : Fin w.n, ∀ j, St w (R T0) j → (R T0 j).1 ≠ u := by
    by_contra hcon
    push_neg at hcon
    have hcard : (SS T0).card < w.team := by
      have : SS T0 ≠ Finset.univ := fun h => ha (by
        have : a ∈ SS T0 := h ▸ Finset.mem_univ a
        simpa [SS] using this)
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨Finset.subset_univ _, this⟩)
      simpa using this
    have hsurj : (Finset.univ : Finset (Fin w.n)) ⊆ (SS T0).image fun j => (R T0 j).1 := by
      intro u _
      obtain ⟨j, hj, hju⟩ := hcon u
      exact Finset.mem_image.2 ⟨j, by simp [SS, hj], hju⟩
    have := (Finset.card_le_card hsurj).trans Finset.card_image_le
    simp at this
    omega
  obtain ⟨v, hv⟩ := hsome
  obtain ⟨u, hu⟩ := hfree
  obtain ⟨t, -, ht, hocc⟩ := hreach v u (hsc v u) hv 0
  obtain ⟨j, hj, hju⟩ := hset_of_occ u t ht hocc
  exact hu j hj hju

end main

/-! ## The memory of the rotor program -/

section memory

variable {hop : Bool} {w : DInstance}

/-- **Every register of the rotor program is at most `Δ_out + 1`.** -/
theorem rotor_mem_le (hw : InstanceOk w) :
    ∀ t i, (run hop rotorProg w t i).2 ≤ w.G.maxOut + 1 := by
  obtain ⟨hsc, hkn, -, -⟩ := hw
  by_cases hn : w.n ≤ 1
  · -- one agent: it settles with rotor `0` and never advances it
    have hk : w.team ≤ 1 := hkn.trans hn
    have hone : ∀ i j : Fin w.team, i = j := fun i j => Fin.ext (by omega)
    intro t
    induction t with
    | zero => intro i; simp [run, rotorProg]
    | succ t ih =>
      intro i
      by_cases hi : St w (run hop rotorProg w t) i
      · obtain ⟨-, h2⟩ := round_settled (hop := hop) (run hop rotorProg w t) i hi
        show (round hop rotorProg w (run hop rotorProg w t) i).2 ≤ _
        rw [h2, if_neg (by rintro ⟨j, hj, -⟩; exact hj (hone j i))]
        exact ih i
      · have hi0 : (run hop rotorProg w t i).2 = 0 := by unfold St at hi; omega
        have := round_free (hop := hop) (run hop rotorProg w t) i hi0
          (fun j _ => by rw [hone j i]; exact hi0)
        show (round hop rotorProg w (run hop rotorProg w t) i).2 ≤ _
        rw [this]; simp only; split_ifs <;> omega
  · have hdeg : ∀ v, 1 ≤ w.G.deg v := deg_pos hsc (by omega)
    intro t i
    by_cases hi : St w (run hop rotorProg w t) i
    · have h := (inv_run (hop := hop) hdeg t).2 i hi
      have : w.G.deg (run hop rotorProg w t i).1 ≤ w.G.maxOut :=
        Finset.le_sup (f := w.G.deg) (Finset.mem_univ _)
      omega
    · unfold St at hi; omega

/-- **The memory of the rotor program is `O(log (k + Δ_out))` bits**: `≤ 3 log₂ (k + Δ_out) + 4`. -/
theorem rotor_bits_le (hw : InstanceOk w) :
    dBits hop rotorProg w ≤ 3 * Nat.log2 (w.team + w.G.maxOut) + 4 := by
  classical
  set L := Nat.log2 (w.team + w.G.maxOut)
  have hk := w.hteam
  have hB : MemBound hop rotorProg w (L + 1) := by
    intro t i
    have h := rotor_mem_le (hop := hop) hw t i
    have hlt : w.G.maxOut + 1 < 2 ^ (L + 1) :=
      lt_of_le_of_lt (by omega) (Nat.lt_log2_self (n := w.team + w.G.maxOut))
    exact (Nat.size_le_size h).trans (Nat.size_le.2 hlt)
  have hfind : (if h : ∃ B, MemBound hop rotorProg w B then Nat.find h else 0) ≤ L + 1 := by
    rw [dif_pos ⟨_, hB⟩]; exact Nat.find_min' _ hB
  have hid : Nat.clog 2 (w.team + w.team ^ 2) ≤ 2 * L + 3 := by
    have h1 := MobilityMatters.Common.clog_add_sq_le w.team
    have h2 : Nat.log2 w.team ≤ L := by
      simp only [L, Nat.log2_eq_log_two]; exact Nat.log_mono_right (by omega)
    omega
  unfold dBits
  omega

/-- The rotor program disperses with a register bound (`Δ_out + 1`), as the directed `Solves`
asks (GA-dir-mem). -/
theorem rotor_solves_mem (hw : InstanceOk w) :
    (∃ t, DispersedAt hop rotorProg w t) ∧ ∃ B, MemBound hop rotorProg w B :=
  ⟨rotor_solves hw, _, memBound_of_le (rotor_mem_le hw)⟩

end memory

/-! ## The identifier charge (shared by the `Ω(log k)` memory rows)

Used by `Survey/Dispersion/DirectedMemoryLower.lean` (row `lb_directed_hop_3`) and
`Survey/Dispersion/Rows/Directed.lean` (row `lb_directed_4`); one copy here (task 501). -/

/-- The identifier charge alone is at least `log₂ k`. -/
theorem log2_le_clog_charge (k : ℕ) : Nat.log2 k ≤ Nat.clog 2 (k + k ^ 2) := by
  rw [Nat.log2_eq_log_two]
  exact (Nat.log_le_clog 2 k).trans (Nat.clog_mono_right 2 (Nat.le_add_right k _))

/-- Every program of the directed engine is charged at least `log₂ k` bits. -/
theorem log2_team_le_dBits (hop : Bool) (alg : DProgram) (w : DInstance) :
    Nat.log2 w.team ≤ dBits hop alg w := by
  unfold dBits
  exact (log2_le_clog_charge w.team).trans (Nat.le_add_left _ _)

end MobilityMatters.Survey.Dispersion.DirectedRows

#print axioms MobilityMatters.Survey.Dispersion.DirectedRows.rotor_solves
#print axioms MobilityMatters.Survey.Dispersion.DirectedRows.needsOmega
#print axioms MobilityMatters.Survey.Dispersion.DirectedRows.rotor_bits_le

module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStepDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitPhaseS1

@[expose] public section

/-!
# bfs-agents / dispersed: stage S1 stamps every agent with its root label and depth (GuessVisitStepS1.lean, gvStep_s1) (subtask of hub task 3177)

[Chand2025Trees] Alg. 2-6, one phase of gvProg; definitions in GuessVisitStepDefs.lean and GuessVisitDefs.lean (stages S1-S6 in its docstring).

| source | Lean name | status |
|---|---|---|
| Alg. 2-6, one phase | `gvStep_s1` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- The fields that stage `S1` never changes. -/
def S1Keep (x y : GvState) : Prop :=
  y.L = x.L ∧ y.B = x.B ∧ y.par = x.par ∧ y.lport = x.lport ∧ y.cnt = x.cnt ∧
    y.sdeg = x.sdeg ∧ y.mdeg = x.mdeg ∧ y.mlab = x.mlab ∧ y.dec = x.dec ∧ y.dw = x.dw ∧
    y.dst = x.dst ∧ y.ok = x.ok

/-- The local values that one round of `S1` resets. -/
def S1Reset (y : GvState) : Prop :=
  y.lbest = ⊤ ∧ y.aw = ⊤ ∧ y.aport = ⊤ ∧ y.aopen = false ∧ y.done = false ∧ y.mtl = false

/-- `S1Keep` is reflexive: a state keeps all the fields of `S1Keep` relative to itself. -/
theorem s1Keep_refl (x : GvState) : S1Keep x x :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `S1Keep` is transitive: if `y` keeps the `S1Keep` fields of `x` and `z` keeps those of `y`, then `z` keeps those of `x`. Used to chain the kept fields over the rounds of stage `S1`. -/
theorem s1Keep_trans {x y z : GvState} (h1 : S1Keep x y) (h2 : S1Keep y z) : S1Keep x z := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := h2
  unfold S1Keep
  rw [a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12]
  exact h1

/-- The update `gvS1` keeps the fields of `S1Keep` and resets those of `S1Reset`. -/
theorem s1_frame (d l : ℕ) (x : GvState) (st : ℕ) (me : Option ℕ)
    (obs : Multiset (ℕ × ℕ × Option ℕ)) :
    S1Keep x (gvS1 d l x st me obs) ∧ S1Reset (gvS1 d l x st me obs) := by
  unfold S1Keep S1Reset gvS1
  rcases hp : x.par with _ | q
  · simp
  · by_cases hf : x.fst = st
    · simp [hf]
    · simp only [hf, ite_false]
      rcases me with _ | m
      · simp
      · rcases hh : gvHostSt x.L obs with _ | h
        · simp
        · by_cases h2 : h.2.fst = st <;> simp [h2]

/-- One round of `S1`. -/
theorem s1_round (w : GraphAgentInstance) (L B ph t : ℕ) (i : Fin w.team) (hfit : gvFit L B)
    (hph : ph < gvP B) (ht : t < gvT B) (hl : w.labels i < 2 ^ L) (hb : Ps1B w L B ph t i) :
    S1Keep (gvSt w L B (ph * gvPhi B + t) i) (gvSt w L B (ph * gvPhi B + (t + 1)) i) ∧
      S1Reset (gvSt w L B (ph * gvPhi B + (t + 1)) i) := by
  rw [ps1_step w L B ph t i hfit hph ht hl hb]
  exact s1_frame _ _ _ _ _ _

/-- The record equation from the kept and reset fields. -/
theorem s1_eta (x y : GvState) (hk : S1Keep x y) (hr : S1Reset y) (hlo : y.lopen = false) :
    y = { x with
      clk := y.clk, fid := y.fid, fst := y.fst, dep := y.dep,
      lbest := ⊤, lopen := false, aw := ⊤, aport := ⊤, aopen := false, done := false,
      mtl := false } := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := hk
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hr
  cases x
  cases y
  simp only at a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 b1 b2 b3 b4 b5 b6 hlo
  subst a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 b1 b2 b3 b4 b5 b6 hlo
  rfl

/-- Stage S1 stamps every agent with its root label and depth. -/
theorem gvStep_s1 (w : GraphAgentInstance) (L B ph : ℕ) (hc : GvPhCtx w L B ph)
    (rt : Fin w.team → Fin w.team) (dd : Fin w.team → ℕ) (hf : GvFrag w L B ph rt dd) :
    GvAtS1 w L B ph rt dd := by
  obtain ⟨hw, hL, hfits, hK, hT, hfit, hph, hG, -⟩ := hc
  have hinj : Function.Injective w.start := hw.1.2.2.2.2.1
  obtain ⟨dp, hdp⟩ := hG.2
  have hTp : 0 < gvT B := by omega
  have P := fun i => gvPhase_s1 w hw L B hL hfits hK hT hfit ph hph hG i
  -- the kept fields along the whole stage
  have keep : ∀ t, t ≤ gvT B → ∀ i,
      S1Keep (gvSt w L B (ph * gvPhi B) i) (gvSt w L B (ph * gvPhi B + t) i) := by
    intro t
    induction t with
    | zero => intro _ i; exact s1Keep_refl _
    | succ t ih =>
      intro htT i
      have ht : t < gvT B := htT
      exact s1Keep_trans (ih (le_of_lt ht) i) (s1_round w L B ph t i hfit hph ht (hfits i)
        (ps1_inv w hinj L B hfits hK hfit ph hph hG dp hdp t (le_of_lt ht) i).1).1
  -- ids and depths
  have key : ∀ m, ∀ i, dd i = m →
      (gvSt w L B (ph * gvPhi B + gvT B) i).fid = w.labels (rt i) ∧
        (gvSt w L B (ph * gvPhi B + gvT B) i).dep = dd i := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hm
      obtain ⟨-, -, -, -, -, -, hpar, -, hroot, hgp⟩ := P i
      rcases (hG.1 i).2.2.2.2.2.2 with hn | ⟨j, hj⟩
      · obtain ⟨e1, e2⟩ := (hf i).2.2.1 hn
        obtain ⟨r1, r2⟩ := hroot (hpar.trans hn)
        rw [e1, e2]
        exact ⟨r1, r2⟩
      · obtain ⟨e1, e2⟩ := (hf i).2.2.2 j hj
        obtain ⟨ij1, ij2⟩ := ih (dd j) (by omega) j rfl
        obtain ⟨g1, g2⟩ := hgp j hj
        refine ⟨by rw [← g1, ij1, e1], by omega⟩
  intro i
  obtain ⟨-, -, -, hclk, hfst, -, -, hlo, -, -⟩ := P i
  have hr := (s1_round w L B ph (gvT B - 1) i hfit hph (by omega) (hfits i)
    (ps1_inv w hinj L B hfits hK hfit ph hph hG dp hdp (gvT B - 1) (by omega) i).1).2
  have e : gvT B - 1 + 1 = gvT B := by omega
  rw [e] at hr
  obtain ⟨k1, k2⟩ := key (dd i) i rfl
  refine (s1_eta _ _ (keep (gvT B) le_rfl i) hr hlo).trans ?_
  rw [hclk, hfst, k1, k2]

end MobilityMatters.Survey.BfsAgents.DispersedAbs

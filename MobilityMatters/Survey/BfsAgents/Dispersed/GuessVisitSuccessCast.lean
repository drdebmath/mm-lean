module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStamp
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitFrozen
public import Mathlib.Logic.Relation
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Union
public import Mathlib.Data.Finset.Card
public import MobilityMatters.Survey.BfsAgents.Shared.Gvs3cAct

@[expose] public section

/-!
# bfs-agents / dispersed: the convergecast of S3 is sound (subtask of hub task 3175)

Induction on the rounds of `S3`: `done` is reset in `S1`; a home agent receiving in its children's parity round is `done` iff all visiting stamped children are, and the visitors are exactly its stamped children (`GvStamp`, injective start). Capped sums satisfy `min B (1 + Σ min B c) = min B (1 + Σ c)`.

| source | Lean name | status |
|---|---|---|
| convergecast S3 (§4.3 aggregation) | `gvSucc_cast` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- Division by the phase length. -/
theorem gvCast_dm {Φ : ℕ} (hΦ : 0 < Φ) (ph c : ℕ) (hc : c < Φ) :
    (ph * Φ + c) / Φ = ph ∧ (ph * Φ + c) % Φ = c := by
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hΦ, Nat.div_eq_of_lt hc, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

/-- Capped sums: capping the summands first does not change the capped sum. -/
theorem gvCast_cap {ι : Type*} (s : Finset ι) (f : ι → ℕ) (B a : ℕ) :
    min B (a + ∑ j ∈ s, min B (f j)) = min B (a + ∑ j ∈ s, f j) := by
  by_cases h : ∃ j ∈ s, B ≤ f j
  · obtain ⟨j, hj, hB⟩ := h
    have h1 : min B (f j) ≤ ∑ j ∈ s, min B (f j) :=
      Finset.single_le_sum (f := fun j => min B (f j)) (fun i _ => Nat.zero_le _) hj
    have h2 : f j ≤ ∑ j ∈ s, f j := Finset.single_le_sum (fun i _ => Nat.zero_le _) hj
    have h3 : min B (f j) = B := min_eq_left hB
    rw [min_eq_left (by omega), min_eq_left (by omega)]
  · simp only [not_exists, not_and, not_le] at h
    rw [Finset.sum_congr rfl (fun j hj => min_eq_right (h j hj).le)]

/-- Paths along a relation that lowers a depth by one. -/
theorem gvCast_rtg_le {α : Type*} (Q : α → α → Prop) (dp : α → ℕ)
    (hQ : ∀ a b, Q a b → dp b + 1 = dp a) {a b : α} (h : Relation.ReflTransGen Q a b) :
    dp b ≤ dp a := by
  induction h with
  | refl => exact le_refl _
  | tail _ hbc ih => have := hQ _ _ hbc; omega

theorem gvCast_rtg_eq {α : Type*} (Q : α → α → Prop) (dp : α → ℕ)
    (hQ : ∀ a b, Q a b → dp b + 1 = dp a) {a b : α} (h : Relation.ReflTransGen Q a b)
    (he : dp b = dp a) : a = b := by
  rcases Relation.ReflTransGen.cases_head h with h | ⟨c, hac, hcb⟩
  · exact h
  · have h1 := gvCast_rtg_le Q dp hQ hcb
    have h2 := hQ _ _ hac
    omega

/-- Along a functional relation lowering a depth, the ancestor of a given depth is unique. -/
theorem gvCast_rtg_uniq {α : Type*} (Q : α → α → Prop) (dp : α → ℕ)
    (hQ : ∀ a b, Q a b → dp b + 1 = dp a) (hF : ∀ a b c, Q a b → Q a c → b = c)
    {a b c : α} (hb : Relation.ReflTransGen Q a b) (hc : Relation.ReflTransGen Q a c)
    (he : dp b = dp c) : b = c := by
  revert hc
  induction hb using Relation.ReflTransGen.head_induction_on with
  | refl => intro hc; exact gvCast_rtg_eq Q dp hQ hc he.symm
  | head hac hcb ih =>
    intro hc
    rcases Relation.ReflTransGen.cases_head hc with h | ⟨c', hac', hc'⟩
    · subst h
      exact (gvCast_rtg_eq Q dp hQ (Relation.ReflTransGen.head hac hcb) he).symm
    · rw [hF _ _ _ hac' hac] at hc'
      exact ih hc'

/-- `S1` resets `done`. -/
theorem gvCast_s1_done (d l : ℕ) (x : GvState) (st : ℕ) (me : Option ℕ)
    (obs : Multiset (ℕ × ℕ × Option ℕ)) : (gvS1 d l x st me obs).done = false := by
  unfold gvS1
  (repeat' split) <;> simp_all

/-- `S2` keeps `done`. -/
theorem gvCast_stage_s2 (d l : ℕ) (x : GvState) (me : Option ℕ)
    (obs : Multiset (ℕ × ℕ × Option ℕ)) (h1 : gvT x.B ≤ x.clk % gvPhi x.B)
    (h2 : x.clk % gvPhi x.B < gvE2 x.L x.B) : (gvStage d l x me obs).done = x.done := by
  unfold gvStage
  rw [ite_eq_right (by omega), ite_eq_left h2]
  unfold gvS2
  (repeat' split) <;> simp_all

/-- The stage of `S3`. -/
theorem gvCast_stage_s3 (d l : ℕ) (x : GvState) (me : Option ℕ)
    (obs : Multiset (ℕ × ℕ × Option ℕ)) (h1 : gvE2 x.L x.B ≤ x.clk % gvPhi x.B)
    (h2 : x.clk % gvPhi x.B < gvE3 x.L x.B) :
    gvStage d l x me obs =
      if me = none ∧ x.fst = x.clk / gvPhi x.B + 1 ∧
          (x.dep + 1) % 2 = (x.clk % gvPhi x.B - gvE2 x.L x.B) % 2
        then gvS3 d l x (gvKids x.L (x.clk / gvPhi x.B + 1) obs) else x := by
  have hT : gvT x.B ≤ gvE2 x.L x.B := by unfold gvE2; omega
  unfold gvStage
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h2]

/-- The move of `S3`. -/
theorem gvCast_act_s3 (d l : ℕ) (x : GvState) (hl : l < 2 ^ x.L) (hok : x.ok = false)
    (hon : gvOn x = true) (h1 : gvE2 x.L x.B ≤ x.clk % gvPhi x.B)
    (h2 : x.clk % gvPhi x.B < gvE3 x.L x.B) :
    gvAct d l x = if x.fst = x.clk / gvPhi x.B + 1 ∧
        x.dep % 2 = (x.clk % gvPhi x.B - gvE2 x.L x.B) % 2 then x.par else none := by
  have hT : gvT x.B ≤ gvE2 x.L x.B := by unfold gvE2; omega
  unfold gvAct
  rw [ite_eq_left ⟨hl, hok, hon⟩, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left h2]

/-- `S3` keeps the fragment fields and the local flag. -/
theorem gvCast_s3_keep (d l : ℕ) (x : GvState) (kids : Multiset (WithTop ℕ × GvState)) :
    (gvS3 d l x kids).fst = x.fst ∧ (gvS3 d l x kids).fid = x.fid ∧
    (gvS3 d l x kids).dep = x.dep ∧ (gvS3 d l x kids).par = x.par ∧
    (gvS3 d l x kids).lopen = x.lopen := by
  unfold gvS3; split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- A receiving round that ends `done`. -/
theorem gvCast_s3_done (d l : ℕ) (x : GvState) (kids : Multiset (WithTop ℕ × GvState))
    (h : (gvS3 d l x kids).done = true) :
    (∀ k ∈ kids, k.2.done = true) ∧
    (gvS3 d l x kids).aopen = (x.lopen || !decide (∀ k ∈ kids, k.2.aopen = false)) ∧
    (gvS3 d l x kids).cnt = min x.B (1 + (kids.map fun k => k.2.cnt).sum) ∧
    (gvS3 d l x kids).sdeg = min (x.B * x.B) (d + (kids.map fun k => k.2.sdeg).sum) ∧
    (gvS3 d l x kids).mdeg = max d (kids.map fun k => k.2.mdeg).sup ∧
    (gvS3 d l x kids).mlab = max l (kids.map fun k => k.2.mlab).sup := by
  unfold gvS3 at h ⊢
  split_ifs at h ⊢ with hk <;> exact ⟨hk, rfl, rfl, rfl, rfl, rfl⟩

/-- An active agent takes one stage. -/
theorem gvCast_act (w : GraphAgentInstance) (L B : ℕ) (hL : 0 < L) (hfit : gvFit L B) (k : ℕ)
    (hP : k / gvPhi B < gvP B) (i : Fin w.team) (hl : w.labels i < 2 ^ L)
    (hok : (gvSt w L B k i).ok = false) :
    (gvSt w L B k i).clk = k ∧ (gvSt w L B k i).L = L ∧ (gvSt w L B k i).B = B ∧
    gvSt w L B (k + 1) i =
      { gvStage (w.G.degree (w.start i)) (w.labels i) (gvSt w L B k i)
          (vArr gvProg w (gvRun w L B k) i) (vObs gvProg w (gvRun w L B k) i) with
        clk := k + 1 } :=
  gvAct_step w L B hL hfit k hP i hl hok

/-- An unfit or finished agent keeps its state. -/
theorem gvCast_frz (w : GraphAgentInstance) (L B : ℕ) (hL : 0 < L) (k : ℕ) (i : Fin w.team)
    (h : ¬ (w.labels i < 2 ^ L ∧ (gvSt w L B k i).ok = false)) :
    gvSt w L B (k + 1) i = gvSt w L B k i := by
  by_cases hl : w.labels i < 2 ^ L
  · have hok : (gvSt w L B k i).ok = true := by simpa [hl] using h
    unfold gvSt
    rw [(gv_frozen w L B hL k i).2 hok]
  · unfold gvSt
    rw [(gv_frozen w L B hL (k + 1) i).1 hl, (gv_frozen w L B hL k i).1 hl]

/-- A raised flag stays. -/
theorem gvCast_frozen (w : GraphAgentInstance) (L B : ℕ) (hL : 0 < L) (k : ℕ) (i : Fin w.team)
    (h : (gvSt w L B k i).ok = true) : ∀ m, gvRun w L B (k + m) i = gvRun w L B k i
  | 0 => rfl
  | m + 1 => by
    have ih := gvCast_frozen w L B hL k i h m
    rw [← Nat.add_assoc, (gv_frozen w L B hL (k + m) i).2 (by unfold gvOk; rw [ih]; exact h), ih]

/-- `S2` keeps `done`, for every agent. -/
theorem gvCast_s2_done (w : GraphAgentInstance) (L B : ℕ) (hL : 0 < L) (hfit : gvFit L B)
    (k : ℕ) (hP : k / gvPhi B < gvP B) (h1 : gvT B ≤ k % gvPhi B) (h2 : k % gvPhi B < gvE2 L B)
    (i : Fin w.team) : (gvSt w L B (k + 1) i).done = (gvSt w L B k i).done := by
  by_cases h : w.labels i < 2 ^ L ∧ (gvSt w L B k i).ok = false
  · obtain ⟨hc, hL', hB', hst⟩ := gvCast_act w L B hL hfit k hP i h.1 h.2
    rw [hst]
    exact gvCast_stage_s2 _ _ _ _ _ (by rw [hc, hB']; exact h1) (by rw [hc, hB', hL']; exact h2)
  · rw [gvCast_frz w L B hL k i h]

/-- `S3` keeps the fragment fields and the local flag, for every agent. -/
theorem gvCast_s3_fields (w : GraphAgentInstance) (L B : ℕ) (hL : 0 < L) (hfit : gvFit L B)
    (k : ℕ) (hP : k / gvPhi B < gvP B) (h1 : gvE2 L B ≤ k % gvPhi B)
    (h2 : k % gvPhi B < gvE3 L B) (i : Fin w.team) :
    (gvSt w L B (k + 1) i).fst = (gvSt w L B k i).fst ∧
    (gvSt w L B (k + 1) i).fid = (gvSt w L B k i).fid ∧
    (gvSt w L B (k + 1) i).dep = (gvSt w L B k i).dep ∧
    (gvSt w L B (k + 1) i).par = (gvSt w L B k i).par ∧
    (gvSt w L B (k + 1) i).lopen = (gvSt w L B k i).lopen := by
  by_cases h : w.labels i < 2 ^ L ∧ (gvSt w L B k i).ok = false
  · obtain ⟨hc, hL', hB', hst⟩ := gvCast_act w L B hL hfit k hP i h.1 h.2
    have hs := gvCast_stage_s3 (w.G.degree (w.start i)) (w.labels i) (gvSt w L B k i)
      (vArr gvProg w (gvRun w L B k) i) (vObs gvProg w (gvRun w L B k) i)
      (by rw [hc, hB', hL']; exact h1) (by rw [hc, hB', hL']; exact h2)
    rw [hst]
    dsimp only
    rw [hs]
    split_ifs
    · exact gvCast_s3_keep _ _ _ _
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rw [gvCast_frz w L B hL k i h]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The visiting stamped children, as a multiset of states. -/
theorem gvCast_kids (w : GraphAgentInstance) (L B t st : ℕ) (y : Fin w.team) :
    (gvKids L st (vObs gvProg w (gvRun w L B t) y)).map Prod.snd =
      (Finset.univ.filter (fun j => (j ≠ y ∧
          vLoc gvProg w (gvRun w L B t) j = vLoc gvProg w (gvRun w L B t) y) ∧
        ((vArr gvProg w (gvRun w L B t) j).isSome = true ∧ w.labels j < 2 ^ L) ∧
        (gvSt w L B t j).fst = st)).val.map (gvSt w L B t) := by
  simp only [gvKids, vObs, Multiset.filter_map, Multiset.map_map, Multiset.filter_filter,
    Finset.filter_val]
  congr 1
  apply Multiset.filter_congr
  intro j _
  simp only [Function.comp_apply]
  exact ⟨fun ⟨a, b, c⟩ => ⟨c, b, a⟩, fun ⟨a, b, c⟩ => ⟨c, b, a⟩⟩


/-- Agent `a` is stamped `st` and agent `b` stands behind its parent port. -/
def GvQ (w : GraphAgentInstance) (L B k st : ℕ) (a b : Fin w.team) : Prop :=
  (gvSt w L B k a).fst = st ∧ GvPar w L B k a b

/-- The convergecast invariant in macro round `t`, `s` rounds into `S3` of phase `ph`. -/
def GvCastInv (w : GraphAgentInstance) (L B ph t s : ℕ) : Prop :=
  ∀ y : Fin w.team, (gvSt w L B t y).fst = ph + 1 → (gvSt w L B t y).done = true →
    ∃ U : Finset (Fin w.team), y ∈ U ∧
      (∀ i ∈ U, (gvSt w L B t i).fst = ph + 1 ∧ (gvSt w L B t i).fid = (gvSt w L B t y).fid ∧
        (gvSt w L B t i).dep < (gvSt w L B t y).dep + s ∧
        Relation.ReflTransGen (GvQ w L B t (ph + 1)) i y) ∧
      (∀ i j, j ∈ U → (gvSt w L B t i).fst = ph + 1 → GvPar w L B t i j → i ∈ U) ∧
      (gvSt w L B t y).cnt = min B U.card ∧
      (gvSt w L B t y).sdeg = min (B * B) (∑ i ∈ U, w.G.degree (w.start i)) ∧
      (gvSt w L B t y).mdeg = U.sup (fun i => w.G.degree (w.start i)) ∧
      (gvSt w L B t y).mlab = U.sup w.labels ∧
      ((gvSt w L B t y).aopen = false → ∀ i ∈ U, (gvSt w L B t i).lopen = false)

/-- At the start of `S3` no stamped agent is `done`. -/
theorem gvCast_done0 (w : GraphAgentInstance) (L B : ℕ) (hL : 0 < L) (hfit : gvFit L B)
    (ph : ℕ) (hph : ph < gvP B) (i : Fin w.team)
    (hx : (gvSt w L B (ph * gvPhi B + gvE2 L B) i).fst = ph + 1)
    (hok : (gvSt w L B (ph * gvPhi B + gvE2 L B) i).ok = false) :
    (gvSt w L B (ph * gvPhi B + gvE2 L B) i).done = false := by
  have hΦ : 0 < gvPhi B := by unfold gvFit at hfit; omega
  have hE : gvE2 L B + gvT B + gvT B + 2 * L < gvPhi B := by
    have h := hfit; unfold gvFit gvE5 gvE4 gvE3 at h; omega
  have hl : w.labels i < 2 ^ L := gvStamp_fit_of_fst w L B _ hL i (by rw [hx]; omega)
  rcases Nat.eq_zero_or_pos (gvT B) with hT | hT
  · exfalso
    have hK : gvK L B = 0 := by
      have h8 : gvPhi B < 8 := by unfold gvT at hT; omega
      unfold gvK
      exact Nat.div_eq_of_lt (by omega)
    have hE2 : gvE2 L B = 0 := by unfold gvE2; rw [hT, hK]; simp
    rw [hE2, Nat.add_zero] at hx
    rcases Nat.eq_zero_or_pos ph with h0 | h0
    · subst h0
      have : (gvSt w L B 0 i).fst = 0 := by
        show (gvView (encGuess L B)).fst = 0
        rw [gvView_encGuess B hL]; rfl
      rw [Nat.zero_mul] at hx
      omega
    · obtain ⟨q, rfl⟩ : ∃ q, ph = q + 1 := ⟨ph - 1, by omega⟩
      have hm := (gvCast_dm hΦ q (gvPhi B - 1) (by omega)).1
      obtain ⟨-, -, -, hle⟩ := gvStamp_fit_succ w L B (q * gvPhi B + (gvPhi B - 1))
        (gvStamp_inv0 w L B hL _) i hl
      have he : q * gvPhi B + (gvPhi B - 1) + 1 = (q + 1) * gvPhi B := by
        rw [Nat.succ_mul]; omega
      rw [he, hm] at hle
      omega
  · have hk1 := gvCast_dm hΦ ph (gvT B - 1) (by omega)
    have hP1 : (ph * gvPhi B + (gvT B - 1)) / gvPhi B < gvP B := by rw [hk1.1]; exact hph
    have hok1 : (gvSt w L B (ph * gvPhi B + (gvT B - 1)) i).ok = false := by
      by_contra hc
      have h' := gvCast_frozen w L B hL _ i (by simpa using hc) (2 * L * gvK L B + 1)
      have he : ph * gvPhi B + (gvT B - 1) + (2 * L * gvK L B + 1) =
          ph * gvPhi B + gvE2 L B := by unfold gvE2; omega
      rw [he] at h'
      apply hc
      rw [← hok]; unfold gvSt; rw [h']
    obtain ⟨hc1, -, hB1, hst1⟩ := gvCast_act w L B hL hfit _ hP1 i hl hok1
    have hd1 : (gvSt w L B (ph * gvPhi B + (gvT B - 1) + 1) i).done = false := by
      rw [hst1]
      show (gvStage _ _ _ _ _).done = false
      have hlt : (gvSt w L B (ph * gvPhi B + (gvT B - 1)) i).clk %
          gvPhi (gvSt w L B (ph * gvPhi B + (gvT B - 1)) i).B <
          gvT (gvSt w L B (ph * gvPhi B + (gvT B - 1)) i).B := by
        rw [hc1, hB1, hk1.2]; omega
      unfold gvStage
      rw [ite_eq_left hlt]
      exact gvCast_s1_done _ _ _ _ _ _
    have hS2 : ∀ m, m ≤ 2 * L * gvK L B →
        (gvSt w L B (ph * gvPhi B + (gvT B + m)) i).done = false := by
      intro m
      induction m with
      | zero =>
        intro _
        rw [show ph * gvPhi B + (gvT B + 0) = ph * gvPhi B + (gvT B - 1) + 1 by omega]
        exact hd1
      | succ m ih =>
        intro hm
        have hdm := gvCast_dm hΦ ph (gvT B + m) (by unfold gvE2 at hE; omega)
        rw [show ph * gvPhi B + (gvT B + (m + 1)) = ph * gvPhi B + (gvT B + m) + 1 by omega,
          gvCast_s2_done w L B hL hfit _ (by rw [hdm.1]; exact hph) (by rw [hdm.2]; omega)
            (by rw [hdm.2]; unfold gvE2; omega) i]
        exact ih (by omega)
    have := hS2 (2 * L * gvK L B) le_rfl
    rwa [show ph * gvPhi B + (gvT B + 2 * L * gvK L B) = ph * gvPhi B + gvE2 L B by
      unfold gvE2; omega] at this

/-- One round of `S3` keeps the convergecast invariant. -/
theorem gvCast_stepInv (hS : GvStamp) (w : GraphAgentInstance) (hw : Admitted w) (L B : ℕ)
    (hL : 0 < L) (hfit : gvFit L B) (ph : ℕ) (hph : ph < gvP B)
    (hO : ∀ (k : ℕ) (i : Fin w.team), k % gvPhi B ≤ gvE3 L B →
      (gvSt w L B k i).fst = k / gvPhi B + 1 → (gvSt w L B k i).ok = false)
    (s t : ℕ) (hs : s < gvT B) (ht : t = ph * gvPhi B + (gvE2 L B + s))
    (ih : GvCastInv w L B ph t s) : GvCastInv w L B ph (t + 1) (s + 1) := by
  classical
  have hinj : Function.Injective w.start := by
    obtain ⟨⟨-, -, -, -, hinit, -, -⟩, -⟩ := hw
    exact hinit
  have hΦ : 0 < gvPhi B := by unfold gvFit at hfit; omega
  have hE : gvE2 L B + gvT B + gvT B + 2 * L < gvPhi B := by
    have h := hfit; unfold gvFit gvE5 gvE4 gvE3 at h; omega
  obtain ⟨hq, hr⟩ := gvCast_dm hΦ ph (gvE2 L B + s) (by omega)
  rw [← ht] at hq hr
  have hP : t / gvPhi B < gvP B := by rw [hq]; exact hph
  have hw1 : gvE2 L B ≤ t % gvPhi B := by rw [hr]; omega
  have hw2 : t % gvPhi B < gvE3 L B := by rw [hr]; unfold gvE3; omega
  have hact : ∀ j, (gvSt w L B t j).fst = ph + 1 →
      w.labels j < 2 ^ L ∧ (gvSt w L B t j).ok = false := by
    intro j hj
    exact ⟨gvStamp_fit_of_fst w L B t hL j (by rw [hj]; omega),
      hO t j (by rw [hr]; unfold gvE3; omega) (by rw [hq]; exact hj)⟩
  have hkeep := gvCast_s3_fields w L B hL hfit t hP hw1 hw2
  have hpar : ∀ j a, GvQ w L B t (ph + 1) j a → (gvSt w L B t a).fst = ph + 1 ∧
      (gvSt w L B t a).fid = (gvSt w L B t j).fid ∧
      (gvSt w L B t a).dep + 1 = (gvSt w L B t j).dep := by
    rintro j a ⟨hj, p0, hp0, -, hn0⟩
    obtain ⟨-, hc⟩ := hS w hw L B hL hfit t j hP (by rw [hr]; unfold gvE5 gvE4 gvE3; omega) (by rw [hq]; exact hj)
    rcases hc with ⟨hn, -, -⟩ | ⟨p, j', hp, -, hn, h1, h2, h3⟩
    · rw [hn] at hp0; cases hp0
    · have hpp : p = p0 := by rw [hp] at hp0; exact Fin.ext (Option.some.inj hp0)
      subst hpp
      have : j' = a := hinj (hn.symm.trans hn0)
      subst this
      rw [hq] at h1
      exact ⟨h1, h2, h3⟩
  have hfun : ∀ j a b, GvQ w L B t (ph + 1) j a → GvQ w L B t (ph + 1) j b → a = b := by
    rintro j a b ⟨-, p, hp, -, hn⟩ ⟨-, p', hp', -, hn'⟩
    have : p = p' := by rw [hp] at hp'; exact Fin.ext (Option.some.inj hp')
    subst this
    exact hinj (hn.symm.trans hn')
  have hdQ : ∀ a b, GvQ w L B t (ph + 1) a b →
      (fun i => (gvSt w L B t i).dep) b + 1 = (fun i => (gvSt w L B t i).dep) a :=
    fun a b h => (hpar a b h).2.2
  have hQm : ∀ a b, GvQ w L B t (ph + 1) a b → GvQ w L B (t + 1) (ph + 1) a b := by
    rintro a b ⟨ha, p, hp, hlt, hn⟩
    obtain ⟨k1, -, -, k4, -⟩ := hkeep a
    exact ⟨k1.trans ha, p, k4.trans hp, hlt, hn⟩
  have hPm : ∀ a b, (gvSt w L B (t + 1) a).fst = ph + 1 → GvPar w L B (t + 1) a b →
      (gvSt w L B t a).fst = ph + 1 ∧ GvPar w L B t a b := by
    rintro a b ha ⟨p, hp, hlt, hn⟩
    obtain ⟨k1, -, -, k4, -⟩ := hkeep a
    exact ⟨k1.symm.trans ha, p, k4.symm.trans hp, hlt, hn⟩
  -- the moves of the stamped agents
  have hA : ∀ j, (gvSt w L B t j).fst = ph + 1 →
      gvProg.act (w.G.degree (w.start j)) (w.labels j) (gvRun w L B t j) =
        if (gvSt w L B t j).dep % 2 = s % 2 then (gvSt w L B t j).par else none := by
    intro j hj
    obtain ⟨hl, hok⟩ := hact j hj
    obtain ⟨hc, hL', hB', -⟩ := gvCast_act w L B hL hfit t hP j hl hok
    have hon : gvOn (gvSt w L B t j) = true := by simp [gvOn, hB', hc, hfit, hP, hL']
    have h := gvCast_act_s3 (w.G.degree (w.start j)) (w.labels j) (gvSt w L B t j)
      (by rw [hL']; exact hl) hok hon (by rw [hc, hB', hL']; exact hw1)
      (by rw [hc, hB', hL']; exact hw2)
    rw [hc, hB', hL', hq, hr, Nat.add_sub_cancel_left] at h
    show gvAct _ _ (gvSt w L B t j) = _
    rw [h]
    by_cases hp : (gvSt w L B t j).dep % 2 = s % 2
    · rw [ite_eq_left ⟨hj, hp⟩, ite_eq_left hp]
    · rw [ite_eq_right (fun h' => hp h'.2), ite_eq_right hp]
  have hport : ∀ j, (gvSt w L B t j).fst = ph + 1 → ∀ p : Fin w.D,
      vPort gvProg w (gvRun w L B t) j = some p →
      (gvSt w L B t j).dep % 2 = s % 2 ∧ (gvSt w L B t j).par = some p.val ∧
        p.val < w.G.degree (w.start j) := by
    intro j hj p hp
    obtain ⟨h1, h2⟩ := gvStamp_vPort w _ j p hp
    rw [hA j hj] at h1
    split_ifs at h1 with hd
    exact ⟨hd, h1, h2⟩
  have hport2 : ∀ j, (gvSt w L B t j).fst = ph + 1 → ∀ p : Fin w.D,
      (gvSt w L B t j).dep % 2 = s % 2 → (gvSt w L B t j).par = some p.val →
      p.val < w.G.degree (w.start j) → vPort gvProg w (gvRun w L B t) j = some p := by
    intro j hj p hd hp hlt
    unfold vPort
    rw [hA j hj, ite_eq_left hd, hp]
    simp [hlt]
  -- the agent `y`
  unfold GvCastInv at ih ⊢
  intro y hy1 hd1
  obtain ⟨ky1, ky2, ky3, -, -⟩ := hkeep y
  have hy : (gvSt w L B t y).fst = ph + 1 := ky1.symm.trans hy1
  obtain ⟨hly, hoky⟩ := hact y hy
  obtain ⟨hcy, hLy, hBy, hsty⟩ := gvCast_act w L B hL hfit t hP y hly hoky
  have hs3 := gvCast_stage_s3 (w.G.degree (w.start y)) (w.labels y) (gvSt w L B t y)
    (vArr gvProg w (gvRun w L B t) y) (vObs gvProg w (gvRun w L B t) y)
    (by rw [hcy, hBy, hLy]; exact hw1) (by rw [hcy, hBy, hLy]; exact hw2)
  rw [hcy, hBy, hLy, hq, hr, Nat.add_sub_cancel_left] at hs3
  have lift : ∀ U : Finset (Fin w.team),
      (∀ i ∈ U, (gvSt w L B t i).fst = ph + 1 ∧ (gvSt w L B t i).fid = (gvSt w L B t y).fid ∧
        (gvSt w L B t i).dep < (gvSt w L B t y).dep + (s + 1) ∧
        Relation.ReflTransGen (GvQ w L B t (ph + 1)) i y) →
      (∀ i j, j ∈ U → (gvSt w L B t i).fst = ph + 1 → GvPar w L B t i j → i ∈ U) →
      (∀ i ∈ U, (gvSt w L B (t + 1) i).fst = ph + 1 ∧
        (gvSt w L B (t + 1) i).fid = (gvSt w L B (t + 1) y).fid ∧
        (gvSt w L B (t + 1) i).dep < (gvSt w L B (t + 1) y).dep + (s + 1) ∧
        Relation.ReflTransGen (GvQ w L B (t + 1) (ph + 1)) i y) ∧
      (∀ i j, j ∈ U → (gvSt w L B (t + 1) i).fst = ph + 1 → GvPar w L B (t + 1) i j →
        i ∈ U) := by
    intro U h1 h2
    refine ⟨fun i hi => ?_, fun i j hj hi hp => ?_⟩
    · obtain ⟨a1, a2, a3, a4⟩ := h1 i hi
      obtain ⟨k1, k2, k3, -, -⟩ := hkeep i
      exact ⟨k1.trans a1, by rw [k2, ky2]; exact a2, by rw [k3, ky3]; exact a3,
        Relation.ReflTransGen.mono hQm _ _ a4⟩
    · obtain ⟨b1, b2⟩ := hPm i j hi hp
      exact h2 i j hj b1 b2
  by_cases hcond : vArr gvProg w (gvRun w L B t) y = none ∧
      ((gvSt w L B t y).dep + 1) % 2 = s % 2
  · -- a receiving round
    rw [ite_eq_left ⟨hcond.1, hy, hcond.2⟩] at hs3
    have hvy : vPort gvProg w (gvRun w L B t) y = none := by
      have h := hcond.1
      simpa [vArr] using h
    have hlocy : vLoc gvProg w (gvRun w L B t) y = w.start y := by simp [vLoc, hvy]
    have hRC : ∀ j, ((j ≠ y ∧
          vLoc gvProg w (gvRun w L B t) j = vLoc gvProg w (gvRun w L B t) y) ∧
        ((vArr gvProg w (gvRun w L B t) j).isSome = true ∧ w.labels j < 2 ^ L) ∧
        (gvSt w L B t j).fst = ph + 1) ↔ GvQ w L B t (ph + 1) j y := by
      intro j
      constructor
      · rintro ⟨⟨-, hloc⟩, ⟨hsome, -⟩, hj⟩
        cases hvp : vPort gvProg w (gvRun w L B t) j with
        | none => simp [vArr, hvp] at hsome
        | some p =>
          obtain ⟨-, hpar', hlt⟩ := hport j hj p hvp
          refine ⟨hj, p, hpar', hlt, ?_⟩
          rw [← hlocy, ← hloc]; simp [vLoc, hvp]
      · rintro ⟨hj, p, hp, hlt, hn⟩
        have hd := (hpar j y ⟨hj, p, hp, hlt, hn⟩).2.2
        have hvp := hport2 j hj p (by rw [← hd]; exact hcond.2) hp hlt
        refine ⟨⟨?_, ?_⟩, ⟨by simp [vArr, hvp], (hact j hj).1⟩, hj⟩
        · rintro rfl; omega
        · rw [hlocy]; simp [vLoc, hvp, hn]
    obtain ⟨kids, hkids⟩ : ∃ kids, kids = gvKids L (ph + 1) (vObs gvProg w (gvRun w L B t) y) :=
      ⟨_, rfl⟩
    obtain ⟨C, hC⟩ : ∃ C : Finset (Fin w.team),
        C = Finset.univ.filter (fun j => GvQ w L B t (ph + 1) j y) := ⟨_, rfl⟩
    rw [← hkids] at hs3
    have hK : kids.map Prod.snd = C.val.map (gvSt w L B t) := by
      rw [hkids, hC, gvCast_kids w L B t (ph + 1) y, Finset.filter_congr (fun j _ => hRC j)]
    have hyS : gvSt w L B (t + 1) y =
        { gvS3 (w.G.degree (w.start y)) (w.labels y) (gvSt w L B t y) kids with clk := t + 1 } := by
      rw [hsty, hs3]
    obtain ⟨hall, haop, hcnt, hsdeg, hmdeg, hmlab⟩ := gvCast_s3_done (w.G.degree (w.start y))
      (w.labels y) (gvSt w L B t y) kids (by rw [hyS] at hd1; exact hd1)
    rw [hBy] at hcnt hsdeg
    have hmap : ∀ {β : Type} (f : GvState → β),
        kids.map (fun k => f k.2) = C.val.map (fun j => f (gvSt w L B t j)) := by
      intro β f
      rw [show kids.map (fun k => f k.2) = (kids.map Prod.snd).map f by
        rw [Multiset.map_map]; rfl, hK, Multiset.map_map]
      rfl
    have hallC : ∀ P : GvState → Prop, (∀ k ∈ kids, P k.2) → ∀ j ∈ C, P (gvSt w L B t j) := by
      intro P h j hj
      have hm : gvSt w L B t j ∈ kids.map Prod.snd := by
        rw [hK]; exact Multiset.mem_map_of_mem _ (Finset.mem_val.mpr hj)
      obtain ⟨k, hk, hk2⟩ := Multiset.mem_map.mp hm
      rw [← hk2]; exact h k hk
    have hCq : ∀ j ∈ C, GvQ w L B t (ph + 1) j y := by
      intro j hj; rw [hC] at hj; exact (Finset.mem_filter.mp hj).2
    have hCd := hallC (fun z => z.done = true) hall
    have hF0 := fun j (hj : j ∈ C) => ih j (hCq j hj).1 (hCd j hj)
    choose! F hF using hF0
    have hdep : ∀ j ∈ C, (gvSt w L B t y).dep + 1 = (gvSt w L B t j).dep :=
      fun j hj => (hpar j y (hCq j hj)).2.2
    have hdisj : (C : Set (Fin w.team)).PairwiseDisjoint F := by
      intro j1 h1 j2 h2 hne
      rw [Function.onFun, Finset.disjoint_left]
      intro i hi1 hi2
      apply hne
      exact gvCast_rtg_uniq _ (fun i => (gvSt w L B t i).dep) hdQ hfun
        ((hF j1 h1).2.1 i hi1).2.2.2 ((hF j2 h2).2.1 i hi2).2.2.2
        (by show (gvSt w L B t j1).dep = (gvSt w L B t j2).dep
            rw [← hdep j1 h1, ← hdep j2 h2])
    have hyn : y ∉ C.biUnion F := by
      intro h
      obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.mp h
      have h3 : (gvSt w L B t j).dep ≤ (gvSt w L B t y).dep :=
        gvCast_rtg_le _ (fun i => (gvSt w L B t i).dep) hdQ ((hF j hj).2.1 y hyj).2.2.2
      have := hdep j hj
      omega
    obtain ⟨g1, g2⟩ := lift (insert y (C.biUnion F))
      (by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl | hi
        · exact ⟨hy, rfl, by omega, Relation.ReflTransGen.refl⟩
        · obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp hi
          obtain ⟨a1, a2, a3, a4⟩ := (hF j hj).2.1 i hij
          have := hdep j hj
          exact ⟨a1, a2.trans (hpar j y (hCq j hj)).2.1.symm, by omega,
            Relation.ReflTransGen.tail a4 (hCq j hj)⟩)
      (by
        intro i j' hj' hi hp
        rcases Finset.mem_insert.mp hj' with h | hj'
        · subst h
          have hiC : i ∈ C := by
            rw [hC]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, hp⟩
          exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, hiC, (hF i hiC).1⟩)
        · obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp hj'
          exact Finset.mem_insert_of_mem
            (Finset.mem_biUnion.mpr ⟨j, hj, (hF j hj).2.2.1 i j' hij hi hp⟩))
    refine ⟨insert y (C.biUnion F), Finset.mem_insert_self _ _, g1, g2, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show (gvSt w L B (t + 1) y).cnt = _ by rw [hyS], hcnt,
        hmap (fun z => z.cnt), ← Finset.sum_eq_multiset_sum,
        Finset.sum_congr rfl (fun j hj => (hF j hj).2.2.2.1), gvCast_cap,
        Finset.card_insert_of_notMem hyn, Finset.card_biUnion hdisj, Nat.add_comm]
    · rw [show (gvSt w L B (t + 1) y).sdeg = _ by rw [hyS], hsdeg,
        hmap (fun z => z.sdeg), ← Finset.sum_eq_multiset_sum,
        Finset.sum_congr rfl (fun j hj => (hF j hj).2.2.2.2.1), gvCast_cap,
        Finset.sum_insert hyn, Finset.sum_biUnion hdisj]
    · rw [show (gvSt w L B (t + 1) y).mdeg = _ by rw [hyS], hmdeg,
        hmap (fun z => z.mdeg), ← Finset.sup_def,
        Finset.sup_congr rfl (fun j hj => (hF j hj).2.2.2.2.2.1),
        Finset.sup_insert, Finset.sup_biUnion]
    · rw [show (gvSt w L B (t + 1) y).mlab = _ by rw [hyS], hmlab,
        hmap (fun z => z.mlab), ← Finset.sup_def,
        Finset.sup_congr rfl (fun j hj => (hF j hj).2.2.2.2.2.2.1),
        Finset.sup_insert, Finset.sup_biUnion]
    · intro ha i hi
      rw [show (gvSt w L B (t + 1) y).aopen = _ by rw [hyS], haop] at ha
      simp only [Bool.or_eq_false_iff, Bool.not_eq_false', decide_eq_true_eq] at ha
      rw [(hkeep i).2.2.2.2]
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact ha.1
      · obtain ⟨j, hj, hij⟩ := Finset.mem_biUnion.mp hi
        exact (hF j hj).2.2.2.2.2.2.2 (hallC (fun z => z.aopen = false) ha.2 j hj) i hij
  · -- no receiving
    rw [ite_eq_right (fun h => hcond ⟨h.1, h.2.2⟩)] at hs3
    have hyt : gvSt w L B (t + 1) y = { gvSt w L B t y with clk := t + 1 } := by rw [hsty, hs3]
    have hd : (gvSt w L B t y).done = true := by rw [hyt] at hd1; exact hd1
    obtain ⟨U, hyU, h1, h2, h3, h4, h5, h6, h7⟩ := ih y hy hd
    obtain ⟨g1, g2⟩ := lift U
      (fun i hi => let ⟨a1, a2, a3, a4⟩ := h1 i hi; ⟨a1, a2, by omega, a4⟩) h2
    refine ⟨U, hyU, g1, g2, by rw [hyt]; exact h3, by rw [hyt]; exact h4,
      by rw [hyt]; exact h5, by rw [hyt]; exact h6, fun ha i hi => ?_⟩
    rw [(hkeep i).2.2.2.2]
    exact h7 (by rw [hyt] at ha; exact ha) i hi

/-- A stamped agent `done` at the start of `S4` holds the exact (capped) aggregates of its subtree of stamped agents, of height below `T`. -/
theorem gvSucc_cast (hS : GvStamp) (w : GraphAgentInstance) (hw : Admitted w) (L B : ℕ)
    (hL : 0 < L) (hfit : gvFit L B) (ph : ℕ) (hph : ph < gvP B)
    (hO : ∀ (k : ℕ) (i : Fin w.team), k % gvPhi B ≤ gvE3 L B →
      (gvSt w L B k i).fst = k / gvPhi B + 1 → (gvSt w L B k i).ok = false)
    (x : Fin w.team) (hx : (gvSt w L B (ph * gvPhi B + gvE3 L B) x).fst = ph + 1)
    (hd : (gvSt w L B (ph * gvPhi B + gvE3 L B) x).done = true) :
    ∃ U : Finset (Fin w.team), x ∈ U ∧
      (∀ i ∈ U, (gvSt w L B (ph * gvPhi B + gvE3 L B) i).fst = ph + 1 ∧
        (gvSt w L B (ph * gvPhi B + gvE3 L B) i).fid =
          (gvSt w L B (ph * gvPhi B + gvE3 L B) x).fid ∧
        (gvSt w L B (ph * gvPhi B + gvE3 L B) i).dep <
          (gvSt w L B (ph * gvPhi B + gvE3 L B) x).dep + gvT B) ∧
      (∀ i j, j ∈ U → (gvSt w L B (ph * gvPhi B + gvE3 L B) i).fst = ph + 1 →
        GvPar w L B (ph * gvPhi B + gvE3 L B) i j → i ∈ U) ∧
      (gvSt w L B (ph * gvPhi B + gvE3 L B) x).cnt = min B U.card ∧
      (gvSt w L B (ph * gvPhi B + gvE3 L B) x).sdeg =
        min (B * B) (∑ i ∈ U, w.G.degree (w.start i)) ∧
      (gvSt w L B (ph * gvPhi B + gvE3 L B) x).mdeg = U.sup (fun i => w.G.degree (w.start i)) ∧
      (gvSt w L B (ph * gvPhi B + gvE3 L B) x).mlab = U.sup w.labels ∧
      ((gvSt w L B (ph * gvPhi B + gvE3 L B) x).aopen = false →
        ∀ i ∈ U, (gvSt w L B (ph * gvPhi B + gvE3 L B) i).lopen = false) := by
  have hΦ : 0 < gvPhi B := by unfold gvFit at hfit; omega
  have hInv : ∀ s, s ≤ gvT B → GvCastInv w L B ph (ph * gvPhi B + (gvE2 L B + s)) s := by
    intro s
    induction s with
    | zero =>
      intro _
      unfold GvCastInv
      intro y hy hd
      exfalso
      rw [Nat.add_zero] at hy hd
      have hdm := gvCast_dm hΦ ph (gvE2 L B)
        (by have h := hfit; unfold gvFit gvE5 gvE4 gvE3 at h; omega)
      have hok := hO _ y (by rw [hdm.2]; unfold gvE3; omega) (by rw [hdm.1]; exact hy)
      rw [gvCast_done0 w L B hL hfit ph hph y hy hok] at hd
      exact Bool.false_ne_true hd
    | succ s ihs =>
      intro hs
      have h := gvCast_stepInv hS w hw L B hL hfit ph hph hO s _ (by omega) rfl (ihs (by omega))
      have he : ph * gvPhi B + (gvE2 L B + (s + 1)) = ph * gvPhi B + (gvE2 L B + s) + 1 := by
        omega
      rw [he]; exact h
  have he : ph * gvPhi B + gvE3 L B = ph * gvPhi B + (gvE2 L B + gvT B) := rfl
  rw [he] at hx hd
  obtain ⟨U, hxU, h1, h2, h3, h4, h5, h6, h7⟩ := hInv (gvT B) le_rfl x hx hd
  rw [he]
  exact ⟨U, hxU, fun i hi => let ⟨a1, a2, a3, _⟩ := h1 i hi; ⟨a1, a2, a3⟩, h2, h3, h4, h5, h6, h7⟩


end MobilityMatters.Survey.BfsAgents.DispersedAbs

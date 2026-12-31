module

public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitStepDefs
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitPhaseS1
public import MobilityMatters.Survey.BfsAgents.Dispersed.GuessVisitSuccessMeet

@[expose] public section

/-!
# bfs-agents / dispersed: stage S2 (Meeting with Neighbor) gives each agent its lightest edge to another fragment (GuessVisitStepS2.lean, gvStep_s2) (subtask of hub task 3177)

[Chand2025Trees] Alg. 2-6, one phase of gvProg; definitions in GuessVisitStepDefs.lean and GuessVisitDefs.lean (stages S1-S6 in its docstring).

Proof: one `S2` round changes only `lbest`, `lport`, `lopen` (and the clock), keeps
`lopen = (lbest ≠ ⊤)`, never raises `lbest`, and lowers it to at most the weight of the edge to a
met host of another fragment (`gvS2_frame`). By induction on the offset (`gvS2_inv`), after slot
offset `m` the value `lbest` is at most the weight of every edge whose meeting slot
(`meetMove_sep`, Meeting.lean) came before `m`, and is the weight of the edge behind `lport`.
At `E2` every slot `p < degree ≤ maxDeg ≤ K` is over.

| source | Lean name | status |
|---|---|---|
| Alg. 2-6, one phase | `gvStep_s2` | PROVED |
-/

namespace MobilityMatters.Survey.BfsAgents.DispersedAbs

open MobilityMatters.Formalization
open MobilityMatters.Assemble.GraphAgents

/-- One `S2` update of a stamped agent of degree `≤ K` whose open flag reads `lbest ≠ ⊤`, when
every host fits and is stamped: only `lbest`, `lport`, `lopen` change, `lbest` does not rise,
a new `lbest` is the weight to a met host of another fragment, and such a host bounds `lbest`. -/
theorem gvS2_frame (d l : ℕ) (x : GvState) (st p : ℕ) (me : Option ℕ)
    (obs : Multiset (ℕ × ℕ × Option ℕ)) (hd : d ≤ gvK x.L x.B) (hst : x.fst = st)
    (hlo : x.lopen = decide (x.lbest ≠ ⊤))
    (hobs : ∀ h, gvHost obs = some h → h.1 < 2 ^ x.L ∧ (gvView h.2).fst = st) :
    ∃ (b : WithTop ℕ) (q : ℕ),
      gvS2 d l x st p me obs = { x with lbest := b, lport := q, lopen := decide (b ≠ ⊤) } ∧
      b ≤ x.lbest ∧
      ((b = x.lbest ∧ q = x.lport) ∨ ∃ m h, me = some m ∧ gvHost obs = some h ∧
        (gvView h.2).fid ≠ x.fid ∧
        b = ((Nat.pair (min l h.1) (max l h.1) : ℕ) : WithTop ℕ) ∧ q = p) ∧
      (∀ m h, me = some m → gvHost obs = some h → (gvView h.2).fid ≠ x.fid →
        b ≤ ((Nat.pair (min l h.1) (max l h.1) : ℕ) : WithTop ℕ)) := by
  have e : { x with lopen := x.lopen || decide (gvK x.L x.B < d) || decide (x.fst ≠ st) } =
      { x with lbest := x.lbest, lport := x.lport, lopen := decide (x.lbest ≠ ⊤) } := by
    have : (x.lopen || decide (gvK x.L x.B < d) || decide (x.fst ≠ st)) =
        decide (x.lbest ≠ ⊤) := by
      simp [hlo, hst, Nat.not_lt.mpr hd]
    rw [this]
  unfold gvS2
  rcases me with _ | m
  · exact ⟨x.lbest, x.lport, e, le_rfl, Or.inl ⟨rfl, rfl⟩, fun m h hm => by cases hm⟩
  cases hh : gvHost obs with
  | none =>
    exact ⟨x.lbest, x.lport, e, le_rfl, Or.inl ⟨rfl, rfl⟩, fun m h _ hh' => by cases hh'⟩
  | some h =>
    simp only []
    obtain ⟨h1, h2⟩ := hobs h hh
    rw [ite_eq_left h1]
    by_cases hf : (gvView h.2).fid = x.fid
    · rw [ite_eq_left ⟨h2, hst, hf⟩]
      refine ⟨x.lbest, x.lport, e, le_rfl, Or.inl ⟨rfl, rfl⟩, ?_⟩
      intro m' h' _ hh' hne
      cases hh'
      exact absurd hf hne
    · rw [ite_eq_right (fun c => hf c.2.2), ite_eq_left ⟨h2, hst⟩]
      by_cases hlt : ((Nat.pair (min l h.1) (max l h.1) : ℕ) : WithTop ℕ) < x.lbest
      · rw [ite_eq_left hlt]
        refine ⟨_, p, ?_, hlt.le, Or.inr ⟨m, h, rfl, rfl, hf, rfl, rfl⟩, ?_⟩
        · rw [show decide (((Nat.pair (min l h.1) (max l h.1) : ℕ) : WithTop ℕ) ≠ ⊤) = true from
            decide_eq_true (WithTop.coe_ne_top)]
        · intro m' h' _ hh' _
          cases hh'
          exact le_rfl
      · rw [ite_eq_right hlt]
        have hne : x.lbest ≠ ⊤ := fun ht => hlt (by rw [ht]; exact WithTop.coe_lt_top _)
        refine ⟨x.lbest, x.lport, ?_, le_rfl, Or.inl ⟨rfl, rfl⟩, ?_⟩
        · rw [show decide (x.lbest ≠ ⊤) = true from decide_eq_true hne]
        · intro m' h' _ hh' _
          cases hh'
          exact not_lt.mp hlt

/-- A host of a meeting node is an agent at home there. -/
theorem gvS2_host (w : GraphAgentInstance) (s : Fin w.team → ℕ) (i : Fin w.team)
    (h : ℕ × ℕ) (hh : gvHost (vObs gvProg w s i) = some h) :
    ∃ j, vLoc gvProg w s j = vLoc gvProg w s i ∧ vArr gvProg w s j = none ∧
      h = (w.labels j, s j) := by
  unfold gvHost at hh
  have hmem := List.mem_of_mem_head? hh
  rw [Multiset.mem_toList, Multiset.mem_map] at hmem
  obtain ⟨o, ho, rfl⟩ := hmem
  rw [Multiset.mem_filter] at ho
  obtain ⟨ho, hnone⟩ := ho
  unfold vObs at ho
  rw [Multiset.mem_map] at ho
  obtain ⟨j, hj, rfl⟩ := ho
  simp only [Finset.mem_val, Finset.mem_filter, Finset.mem_univ, true_and] at hj
  exact ⟨j, hj.2, hnone, rfl⟩

/-- Stage S2 (Meeting with Neighbor) gives each agent its lightest edge to another fragment. -/
theorem gvStep_s2 (w : GraphAgentInstance) (L B ph : ℕ) (hc : GvPhCtx w L B ph)
    (rt : Fin w.team → Fin w.team) (dd : Fin w.team → ℕ) (hf : GvFrag w L B ph rt dd)
    (h1 : GvAtS1 w L B ph rt dd) :
    ∃ (lb : Fin w.team → WithTop ℕ) (lp : Fin w.team → ℕ),
      GvMwoe w rt lb lp ∧ GvAtS2 w L B ph lb lp := by
  obtain ⟨hw, hL, hfits, hK, hT, hfit, hph, hG, -⟩ := hc
  obtain ⟨⟨-, hlab, -, -, hinj, -, -⟩, -⟩ := hw
  have hfit' := hfit
  unfold gvFit gvE5 gvE4 gvE3 at hfit'
  have hE2 : gvE2 L B < gvPhi B := by omega
  have hTE2 : gvT B ≤ gvE2 L B := by unfold gvE2; omega
  have hdeg : ∀ i : Fin w.team, w.G.degree (w.start i) ≤ gvK L B := fun i =>
    le_trans (Finset.le_sup (f := fun v => w.G.degree v) (Finset.mem_univ (w.start i))) hK
  have hS : ∀ i, (gvSt w L B (ph * gvPhi B + gvT B) i).ok = false ∧
      (gvSt w L B (ph * gvPhi B + gvT B) i).L = L ∧
      (gvSt w L B (ph * gvPhi B + gvT B) i).B = B ∧
      (gvSt w L B (ph * gvPhi B + gvT B) i).fst = ph + 1 ∧
      (gvSt w L B (ph * gvPhi B + gvT B) i).fid = w.labels (rt i) := by
    intro i
    rw [h1 i]
    obtain ⟨a1, a2, a3, -⟩ := hG.1 i
    exact ⟨a1, a2, a3, rfl, rfl⟩
  have inv : ∀ m, gvT B + m ≤ gvE2 L B → ∀ i : Fin w.team, ∃ (b : WithTop ℕ) (q : ℕ),
      gvSt w L B (ph * gvPhi B + (gvT B + m)) i =
        { gvSt w L B (ph * gvPhi B + gvT B) i with
          clk := ph * gvPhi B + (gvT B + m), lbest := b, lport := q, lopen := decide (b ≠ ⊤) } ∧
      (∀ (p : Fin w.D) (j : Fin w.team) (s : ℕ), p.val < w.G.degree (w.start i) →
        w.G.nbr (w.start i) p = w.start j → rt j ≠ rt i → s < 2 * L →
        meetMove L (w.labels i) s = true → meetMove L (w.labels j) s = false →
        2 * L * p.val + s < m → b ≤ ((gvWt w i j : ℕ) : WithTop ℕ)) ∧
      (b ≠ ⊤ → ∃ (p : Fin w.D) (j : Fin w.team), p.val = q ∧
        p.val < w.G.degree (w.start i) ∧ w.G.nbr (w.start i) p = w.start j ∧ rt j ≠ rt i ∧
        b = ((gvWt w i j : ℕ) : WithTop ℕ)) := by
    intro m
    induction m with
    | zero =>
      intro _ i
      refine ⟨⊤, (gvSt w L B (ph * gvPhi B + gvT B) i).lport, ?_,
        fun _ _ _ _ _ _ _ _ _ hm => absurd hm (Nat.not_lt_zero _), fun h => absurd rfl h⟩
      rw [Nat.add_zero, show decide ((⊤ : WithTop ℕ) ≠ ⊤) = false by simp]
      conv_lhs => rw [h1 i]
      rw [h1 i]
    | succ m ih =>
      intro hm i
      have ih' := ih (by omega)
      have ho : gvT B + m < gvPhi B := by omega
      obtain ⟨hdq, hmd⟩ := ps1_div (ph := ph) ho
      set k := ph * gvPhi B + (gvT B + m) with hk
      rw [show ph * gvPhi B + (gvT B + (m + 1)) = k + 1 by omega]
      have hX : ∀ a, (gvSt w L B k a).ok = false ∧ (gvSt w L B k a).L = L ∧
          (gvSt w L B k a).B = B ∧ (gvSt w L B k a).clk = k ∧
          (gvSt w L B k a).fst = ph + 1 ∧ (gvSt w L B k a).fid = w.labels (rt a) ∧
          (gvSt w L B k a).lopen = decide ((gvSt w L B k a).lbest ≠ ⊤) := by
        intro a
        obtain ⟨b, q, he, -, -⟩ := ih' a
        obtain ⟨a1, a2, a3, a4, a5⟩ := hS a
        rw [he]
        exact ⟨a1, a2, a3, rfl, a4, a5, rfl⟩
      have hon : ∀ a, gvOn (gvSt w L B k a) = true := by
        intro a
        obtain ⟨-, h2, h3, h4, -⟩ := hX a
        unfold gvOn
        rw [h2, h3, h4, hdq]
        simp [hfit, hph]
      have hact : ∀ a, gvAct (w.G.degree (w.start a)) (w.labels a) (gvSt w L B k a) =
          if m / (2 * L) < w.G.degree (w.start a) ∧
            meetMove L (w.labels a) (m % (2 * L)) = true then some (m / (2 * L)) else none := by
        intro a
        obtain ⟨a1, a2, a3, a4, -⟩ := hX a
        rw [gvM_act2 _ _ _ L B (gvT B + m) a2 a3 (hfits a) a1 (hon a) (by rw [a4]; exact hmd)
          (by omega) (by omega), Nat.add_sub_cancel_left]
      obtain ⟨h1', h2, h3, h4, h5, h6, h7⟩ := hX i
      have hstep : gvSt w L B (k + 1) i =
          { gvS2 (w.G.degree (w.start i)) (w.labels i) (gvSt w L B k i) (ph + 1) (m / (2 * L))
              (vArr gvProg w (gvRun w L B k) i) (vObs gvProg w (gvRun w L B k) i) with
            clk := k + 1 } := by
        rw [gvStamp_st_succ, ite_eq_left ⟨by rw [h2]; exact hfits i, h1'⟩, ite_eq_left (hon i),
          gvM_stage2 _ _ _ _ _ L B (gvT B + m) ph h2 h3 (by rw [h4]; exact hmd)
            (by rw [h4]; exact hdq) (by omega) (by omega), h4, Nat.add_sub_cancel_left]
      have hobs : ∀ h, gvHost (vObs gvProg w (gvRun w L B k) i) = some h →
          h.1 < 2 ^ (gvSt w L B k i).L ∧ (gvView h.2).fst = ph + 1 := by
        intro h hh
        obtain ⟨j, -, -, rfl⟩ := gvS2_host w _ i h hh
        exact ⟨by rw [h2]; exact hfits j, (hX j).2.2.2.2.1⟩
      obtain ⟨b', q', hy, hle, hor, hall⟩ := gvS2_frame (w.G.degree (w.start i)) (w.labels i)
        (gvSt w L B k i) (ph + 1) (m / (2 * L)) _ _ (by rw [h2, h3]; exact hdeg i) h5 h7 hobs
      obtain ⟨b, q, he, hA, hB⟩ := ih' i
      have eb : (gvSt w L B k i).lbest = b := by rw [he]
      have eq : (gvSt w L B k i).lport = q := by rw [he]
      refine ⟨b', q', ?_, ?_, ?_⟩
      · rw [hstep, hy, he]
      · intro p j s hp hnb hrt hs hmi hmj hlt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | heq
        · exact hle.trans (eb ▸ hA p j s hp hnb hrt hs hmi hmj hlt)
        · have hslot : m / (2 * L) = p.val ∧ m % (2 * L) = s :=
            (Nat.div_mod_unique (by omega)).2 ⟨by omega, hs⟩
          have hji : j ≠ i := fun e => hrt (by rw [e])
          have hai := hact i
          rw [hslot.1, hslot.2, ite_eq_left ⟨hp, hmi⟩] at hai
          have haj := hact j
          rw [hslot.2, hmj] at haj
          simp only [Bool.false_eq_true, and_false, ite_false] at haj
          have hpi := ps1_vPort_some w L B k i p hp hai
          have hpj := ps1_vPort_none w L B k j haj
          have harrj : vArr gvProg w (gvRun w L B k) j = none := by unfold vArr; rw [hpj]; rfl
          have hlocx : vLoc gvProg w (gvRun w L B k) i = w.start j := by
            unfold vLoc; rw [hpi]; exact hnb
          have hlocj : vLoc gvProg w (gvRun w L B k) j = w.start j := by unfold vLoc; rw [hpj]
          have hhost := gvM_host w (gvRun w L B k) i j hji (by rw [hlocj, hlocx]) harrj
            (fun a ha hn => ps1_home w hinj _ j a (ha.trans hlocx) hn)
          have harri : vArr gvProg w (gvRun w L B k) i = some (w.G.rev (w.start i) p).val := by
            unfold vArr; rw [hpi]; rfl
          refine hall _ _ harri hhost ?_
          show (gvSt w L B k j).fid ≠ (gvSt w L B k i).fid
          rw [(hX j).2.2.2.2.2.1, h6]
          exact fun e => hrt (hlab e)
      · intro hb'
        rcases hor with ⟨e1, e2⟩ | ⟨mm, h, hme, hh, hfd, e1, e2⟩
        · rw [e1, eb] at hb' ⊢
          rw [e2, eq]
          exact hB hb'
        · obtain ⟨r, hr⟩ : ∃ r, vPort gvProg w (gvRun w L B k) i = some r := by
            cases hv : vPort gvProg w (gvRun w L B k) i with
            | none => simp [vArr, hv] at hme
            | some r => exact ⟨r, rfl⟩
          obtain ⟨hpa, hrd⟩ := gvStamp_vPort w _ i r hr
          have hrv : r.val = m / (2 * L) := by
            have hact' : gvAct (w.G.degree (w.start i)) (w.labels i) (gvSt w L B k i) =
                some r.val := hpa
            rw [hact i] at hact'
            split_ifs at hact' with hc
            exact (Option.some.inj hact').symm
          obtain ⟨j, hlj, harj, rfl⟩ := gvS2_host w _ i h hh
          have hpj : vPort gvProg w (gvRun w L B k) j = none := by
            cases hv : vPort gvProg w (gvRun w L B k) j with
            | none => rfl
            | some q => simp [vArr, hv] at harj
          have hnb : w.G.nbr (w.start i) r = w.start j := by
            have f1 : vLoc gvProg w (gvRun w L B k) i = w.G.nbr (w.start i) r := by
              unfold vLoc; rw [hr]
            have f2 : vLoc gvProg w (gvRun w L B k) j = w.start j := by unfold vLoc; rw [hpj]
            rw [← f1, ← hlj, f2]
          refine ⟨r, j, by rw [e2, hrv], hrd, hnb, ?_, e1⟩
          intro e
          apply hfd
          show (gvSt w L B k j).fid = (gvSt w L B k i).fid
          rw [(hX j).2.2.2.2.2.1, h6, e]
  have hfin := inv (gvE2 L B - gvT B) (by omega)
  rw [show gvT B + (gvE2 L B - gvT B) = gvE2 L B by omega] at hfin
  choose lb lp hlb using hfin
  refine ⟨lb, lp, fun i => ⟨?_, (hlb i).2.2⟩, fun i => (hlb i).1⟩
  intro p j hp hnb hrt
  have hji : j ≠ i := fun e => hrt (by rw [e])
  obtain ⟨s, hs, hmi, hmj⟩ := meetMove_sep (fun e => hji (hlab e).symm) (hfits i) (hfits j)
  apply (hlb i).2.1 p j s hp hnb hrt hs hmi hmj
  have hpK : p.val + 1 ≤ gvK L B := by have := hdeg i; omega
  have hmul : 2 * L * (p.val + 1) ≤ 2 * L * gvK L B := Nat.mul_le_mul_left _ hpK
  rw [Nat.mul_succ] at hmul
  unfold gvE2
  omega

end MobilityMatters.Survey.BfsAgents.DispersedAbs

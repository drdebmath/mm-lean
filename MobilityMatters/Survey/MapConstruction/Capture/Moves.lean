module

public import MobilityMatters.Survey.MapConstruction.Capture.Complete
public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# Explore-and-Capture: phases, moves, and the end of every execution

Hub task 6810.  Every execution comes to rest (`freeze`); at rest nobody waits for a Token or for
DEFEATED, there is a leader if `gcd(n, k) = 1`, and every agent has stopped with its map.

| [Das2007Map] | Lean | status |
|---|---|---|
| Lemma 6.2 (b), p.46: at most half of the agents of a phase reach the next | `half` | PROVED |
| Theorem 6.1, p.47, "at most log(k) phases" | `ph_le`, `phases_le` | PROVED as `log2 k + 1` (the paper's inequality gives this; by hand, not in Lean: for `k = 2`, `n` odd, two phases are needed) |
| no circular wait (implicit in the paper) | `no_wait` | PROVED |
| Lemma 6.2 (a), p.46, with the proof of Theorem 6.1: a leader appears | `leader_exists` | PROVED |
| Theorem 6.2, p.47: `O(m)` moves in a phase | `total_moves` (seven for every port) | PROVED |
| Theorems 6.1 and 6.2 together | `capture_runs` | PROVED |
-/

namespace MobilityMatters.Survey.MapConstruction.Capture

open MergeTree

variable {n k : ℕ} {G : MapGraph n} {home : Fin k → Fin n} {a : ACfg n k}

/-! ## The number of phases -/

/-- The agents that have begun the phase `r`. -/
def reach (a : ACfg n k) (r : ℕ) : Finset (Fin k) := Finset.univ.filter fun j => r ≤ a.ph j

/-- **At most half of the agents reach the next phase** ([Das2007Map] Lemma 6.2 (b)). -/
theorem half (h : Inv G home a) {r : ℕ} (hr : 1 ≤ r) :
    2 * (reach a (r + 1)).card ≤ (reach a r).card := by
  classical
  have hb : ∀ j, j ∈ reach a (r + 1) → ∃ i, ∃ d, a.br i r = some d ∧ In a j r (opp G d).1 := by
    intro j hj
    have hj : r + 1 ≤ a.ph j := by simpa [reach] using hj
    exact ((h.own j).past r hr hj).2
  choose! f hf using hb
  have h1 : (reach a (r + 1)).card ≤ (reach a r \ reach a (r + 1)).card := by
    refine Finset.card_le_card_of_injOn f (fun j hj => ?_) fun j hj j' hj' he => ?_
    · obtain ⟨d, h2, -⟩ := hf j hj
      have := ((h.own _).bridge r d h2).1
      simp only [reach, Finset.coe_sdiff, Finset.coe_filter, Finset.mem_univ, true_and,
        Set.mem_sdiff, Set.mem_ofPred_eq]
      omega
    · obtain ⟨d, h2, h3⟩ := hf j hj
      obtain ⟨d', h4, h5⟩ := hf j' hj'
      rw [← he, h2] at h4
      cases h4
      exact h.glob.disj r _ j j' h3 h5
  have h2 : reach a (r + 1) ⊆ reach a r := by
    intro j hj
    simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    omega
  rw [Finset.card_sdiff_of_subset h2] at h1
  have := Finset.card_le_card h2
  omega

theorem reach_card (h : Inv G home a) (r : ℕ) : 2 ^ r * (reach a (r + 1)).card ≤ k := by
  induction r with
  | zero => simpa using Finset.card_le_univ (reach a 1)
  | succ r ih =>
    have := half h (r := r + 1) (by omega)
    calc 2 ^ (r + 1) * (reach a (r + 1 + 1)).card = 2 ^ r * (2 * (reach a (r + 1 + 1)).card) := by
          rw [Nat.pow_succ, Nat.mul_assoc]
      _ ≤ 2 ^ r * (reach a (r + 1)).card := Nat.mul_le_mul_left _ this
      _ ≤ k := ih

/-- **At most `log2 k + 1` phases** ([Das2007Map] Theorem 6.1). -/
theorem ph_le (h : Inv G home a) (j : Fin k) : a.ph j ≤ Nat.log2 k + 1 := by
  have h1 := (h.own j).one
  have h2 := reach_card h (a.ph j - 1)
  have h3 : 0 < (reach a (a.ph j - 1 + 1)).card :=
    Finset.card_pos.2 ⟨j, by simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and]; omega⟩
  have hk : k ≠ 0 := by have := j.isLt; omega
  have h4 : 2 ^ (a.ph j - 1) ≤ k := (Nat.le_mul_of_pos_right _ h3).trans h2
  have := (Nat.le_log2 hk).2 h4
  omega

/-! ## At rest, nobody waits in STEP 3 -/

/-- An agent at rest before COMPLETE-MAP waits at the far end of an edge. -/
theorem rest_state {i : Fin k} (hr : astep G home a i = a) (hn : ∀ P, a.st i ≠ .post P) :
    ∃ r L pre p q l w, a.st i = .far r L pre p q l w ∧
      ((∃ x, CSym.tok r x.1 x.2 ∈ (a.bd (a.loc i)).sy ∧ ltTok x (cntI L) ∧
          CSym.df r ∉ (a.bd (a.loc i)).sy) ∨
        ((∀ x : ℕ × ℕ, CSym.tok r x.1 x.2 ∉ (a.bd (a.loc i)).sy) ∧
          (a.bd (a.loc i)).mark ≤ r)) := by
  classical
  have h1 : (cact n (a.st i) (G.deg (a.loc i)) (a.bd (a.loc i)) (a.ent i)).1 = a.st i := by
    have := congrFun (congrArg ACfg.st hr) i
    simpa [astep] using this
  generalize a.st i = s at *
  generalize a.bd (a.loc i) = b at *
  cases s with
  | post P => exact absurd rfl (hn P)
  | start r => simp only [cact] at h1; split_ifs at h1
  | look r st c acc =>
    exfalso
    by_cases hc : c < G.deg (a.loc i)
    · simp only [cact, hc, ite_true] at h1
      split_ifs at h1
      simp at h1
    · cases st with
      | nil =>
        simp only [cact, hc, ite_false] at h1
        split_ifs at h1
      | cons x st =>
        simp only [cact, hc, ite_false, St.look.injEq] at h1
        exact absurd h1.2.1.symm (List.cons_ne_self _ _)
  | «try» r st c acc => simp only [cact] at h1; split_ifs at h1
  | tokw r L l => cases l <;> simp [cact] at h1
  | cmp r L pre l w =>
    exfalso
    cases l with
    | nil => simp only [cact] at h1; split_ifs at h1
    | cons x l => cases x <;> simp [cact] at h1
  | ret r L pre p q l w => simp [cact] at h1
  | dfw r t l => cases t <;> simp [cact] at h1
  | home l => cases l <;> simp [cact] at h1
  | far r L pre p q l w =>
    refine ⟨r, L, pre, p, q, l, w, rfl, ?_⟩
    simp only [cact] at h1
    split_ifs at h1 with h2 h3 h4 h5
    · exact Or.inl ⟨_, getT_mem h2, h4.1, h4.2⟩
    · exact Or.inr ⟨fun x hx => h2 ⟨x, hx⟩, not_lt.1 h5⟩

/-- An agent at rest has written its Token on its territories, unless it is the leader. -/
theorem written (h : Inv G home a) (hr : ∀ i, astep G home a i = a) {j : Fin k} {p : ℕ}
    {v : Fin n} (hv : In a j p v) : Mid G home a j p ∨ (p = a.ph j ∧
      Expl G home (home j) (a.gh j (a.ph j)) ∧ (nodesOf (a.gh j (a.ph j))).length = n) := by
  obtain ⟨h1, h2, -⟩ := h.glob.pos j p v hv
  rcases h2.lt_or_eq with h3 | rfl
  · exact Or.inl ((h.own j).past p h1 h3).1.mid
  · have hS := h.st j
    by_cases hP : ∃ P, a.st j = .post P
    · obtain ⟨P, hP⟩ := hP
      rw [hP] at hS
      exact hS.imp (fun h => h.mid) fun h => ⟨rfl, h⟩
    · obtain ⟨r, L, pre, p, q, l, w, h4, -⟩ := rest_state (hr j) fun P h => hP ⟨P, h⟩
      rw [h4] at hS
      exact Or.inl hS.2.2.1

theorem Pr.tok_eq (h : Inv G home a) {j : Fin k} {r : ℕ} {v : Fin n} {x : ℕ × ℕ}
    (hx : Tk a v r x) (hv : In a j r v) : x = cnt (a.gh j r) := by
  obtain ⟨j', h1, -, h2⟩ := h.glob.tok v r x hx
  rw [h2, h.glob.disj r v j' j h1 hv]

/-- **No circular wait**: at rest every agent has left the phases. -/
theorem no_wait (h : Inv G home a) (hr : ∀ i, astep G home a i = a) (j : Fin k) :
    ∃ P, a.st j = .post P := by
  by_contra hj
  obtain ⟨i, hi, hmin⟩ := (InvImage.wf (fun j : Fin k => (toLex (cnt (a.gh j (a.ph j))) : ℕ ×ₗ ℕ))
    wellFounded_lt).has_min {j | ¬ ∃ P, a.st j = .post P} ⟨j, hj⟩
  obtain ⟨r, L, pre, p, q, l, w, hs, hw⟩ := rest_state (hr i) fun P h => hi ⟨P, h⟩
  have hS := h.st i
  rw [hs] at hS
  obtain ⟨rfl, hb, hmid, hL, -, g₁, d, g₂, hg, -, -, -, -, hv, -, -, -⟩ := hS
  have hdg : (false, Key.dart d) ∈ a.gh i (a.ph i) := by rw [hg]; simp
  obtain ⟨hdi, hval⟩ := hmid.expl.reg.src_in hdg
  have hcL : cntI L = cnt (a.gh i (a.ph i)) := by rw [hL, cntI_proj]
  -- the owner of the far end is not the leader, unless it is `i`
  have lead : ∀ C, In a C (a.ph i) (a.loc i) → (a.ph i = a.ph C ∧
      Expl G home (home C) (a.gh C (a.ph C)) ∧ (nodesOf (a.gh C (a.ph C))).length = n) →
      False := by
    rintro C - ⟨h1, h2, h3⟩
    have h4 := h.glob.disj (a.ph i) (home i) C i (by
      unfold In; rw [h1]; exact h2.all_in h3 _) hmid.expl.reg.base
    subst h4
    exact hmid.ne h3
  rcases hw with ⟨x, hx, hlt, hdf⟩ | ⟨hno, hmk⟩
  · -- it waits for DEFEATED
    obtain ⟨C, hC, hfull, hxC⟩ := h.glob.tok _ _ _ hx
    rw [hcL, hxC] at hlt
    have hCi : C ≠ i := by rintro rfl; exact ltTok_irrefl _ hlt
    have hold : Old G home a C (a.ph i) True := by
      obtain ⟨h1, h2, -⟩ := h.glob.pos C _ _ hC
      rcases h2.lt_or_eq with h3 | h3
      · exact ((h.own C).past _ h1 h3).1
      · by_cases hP : ∃ P, a.st C = .post P
        · obtain ⟨P, hP⟩ := hP
          have hS := h.st C
          rw [hP] at hS
          rcases hS with h4 | h4
          · rw [h3]; exact h4.mono (Ext.of_eq rfl rfl rfl) rfl fun _ => Or.inl trivial
          · exact (lead C hC ⟨h3, h4⟩).elim
        · refine absurd ?_ (hmin C hP)
          have hlt' : ltTok (cnt (a.gh C (a.ph C))) (cnt (a.gh i (a.ph i))) := by
            rw [← h3]; exact hlt
          exact Prod.Lex.toLex_lt_toLex.2 hlt'
    rcases hold.res with h1 | h1
    · exact hdf (h1 _ hC)
    · -- `C` has compared the same edge
      have hval' := opp_valid G hval
      rw [hv] at hC
      obtain ⟨⟨f, κ⟩, h2, h3⟩ := List.mem_map.1 (hfull (opp G d) hval' hC)
      simp only at h3
      subst h3
      cases f with
      | true =>
        have h4 : In a C (a.ph i) d.1 := by
          rcases tour_next G home hold.mid.expl.reg.tour h2 with h5 | ⟨y, h5, h6⟩
          · simp only [tgt, opp_opp G hval] at h5
            rw [h5]; exact hold.mid.expl.reg.base
          · simp only [tgt, opp_opp G hval] at h6
            rw [← h6]; exact (hold.mid.expl.reg.src_in h5).1
        exact hCi (h.glob.disj _ _ _ _ h4 hdi)
      | false =>
        obtain ⟨y, h4, h5, -⟩ := h1 _ h2
        rw [opp_opp G hval] at h4
        rw [Pr.tok_eq h h4 hdi] at h5
        exact h5 hlt
  · -- it waits for a Token
    have h1 := h.glob.bdry i _ d (List.mem_map_of_mem hdg)
    rw [← hv] at h1
    have h2 : (a.bd (a.loc i)).mark = a.ph i := le_antisymm hmk h1
    obtain ⟨C, hC⟩ := h.glob.own (a.loc i) (by rw [h2]; exact (h.own i).one)
    rw [h2] at hC
    rcases written h hr hC with h3 | h3
    · exact hno _ (h3.tok _ hC)
    · exact lead C hC h3

/-! ## A leader appears -/

/-- **Lemma 6.2 (a) and the end of Theorem 6.1** ([Das2007Map] pp.46-47): if `gcd(n, k) = 1`, the
agents cannot all be passive. -/
theorem leader_exists (h : Inv G home a) (hk : 0 < k) (hg : Nat.gcd n k = 1)
    (hall : ∀ j, ∃ P, a.st j = .post P) (hne : ∀ j, (nodesOf (a.gh j (a.ph j))).length ≠ n) :
    False := by
  classical
  -- the last phase
  obtain ⟨j₀, -, hj₀⟩ := Finset.exists_max_image Finset.univ a.ph ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  set R := a.ph j₀ with hR
  have hR1 : 1 ≤ R := (h.own j₀).one
  have hmark : ∀ v, (a.bd v).mark ≤ R := by
    intro v
    by_cases h1 : 1 ≤ (a.bd v).mark
    · obtain ⟨j, hj⟩ := h.glob.own v h1
      exact (h.glob.pos _ _ _ hj).2.1.trans (hj₀ j (Finset.mem_univ _))
    · omega
  have hnhi : ¬ Hi a R := fun ⟨w, hw⟩ => absurd (hmark w) (not_le.2 hw)
  have hold : ∀ j, a.ph j = R → Old G home a j R (Hi a R) := by
    intro j hj
    obtain ⟨P, hP⟩ := hall j
    have hS := h.st j
    rw [hP] at hS
    rcases hS with h1 | h1
    · rw [← hj]; exact h1
    · exact absurd h1.2 (hne j)
  have hph : ∀ j v, In a j R v → a.ph j = R := fun j v hv =>
    le_antisymm (hj₀ j (Finset.mem_univ _)) (h.glob.pos _ _ _ hv).2.1
  -- the territories of the last phase cover the graph
  have hcov : ∀ v, ∃ j, In a j R v := by
    intro v
    induction G.connected (home j₀) v with
    | refl => exact ⟨j₀, (hold j₀ rfl).mid.expl.reg.base⟩
    | @tail u v _ he ih =>
      obtain ⟨j, hj⟩ := ih
      obtain ⟨p, q, he⟩ := he
      have hd : p < G.deg u := (G.exists_port _ _).1 (by rw [he]; rfl)
      have h1 := h.glob.bdry j R (u, p) ((hold j (hph j u hj)).mid.expl.full (u, p) hd hj)
      rw [opp_of_port G (d := (u, p)) he] at h1
      have h2 : (a.bd v).mark = R := le_antisymm (hmark v) h1
      obtain ⟨j', hj'⟩ := h.glob.own v (by rw [h2]; exact hR1)
      rw [h2] at hj'
      exact ⟨j', hj'⟩
  choose own hown using hcov
  have huniq : ∀ j v, In a j R v → own v = j := fun j v hv => h.glob.disj R v _ _ (hown v) hv
  let F : Forest n k := ⟨own, fun j => a.gh j R⟩
  have hact : ∀ j, Act home F j → a.ph j = R := by
    intro j hj
    have := hown (home j)
    rw [show own (home j) = j from hj] at this
    exact hph _ _ this
  have hF : Good G home F := by
    refine ⟨fun v => huniq _ _ (hold _ (hph _ _ (hown v))).mid.expl.reg.base,
      fun i hi => (hold i (hact i hi)).mid.expl.reg.tour,
      fun i hi => (hold i (hact i hi)).mid.expl.reg.nodup, fun i hi κ => ?_⟩
    have hx := (hold i (hact i hi)).mid.expl
    constructor
    · intro hκ
      obtain ⟨x, h1, rfl⟩ := List.mem_map.1 hκ
      obtain ⟨h2, h3⟩ := hx.reg.src_in h1
      exact ⟨h3, huniq _ _ h2⟩
    · rintro ⟨h1, h2⟩
      have h3 := hown (src home κ)
      rw [show own (src home κ) = i from h2] at h3
      cases κ with
      | node v => exact h3
      | hom j => exact (hx.reg.hom j).2 h3
      | dart d => exact hx.full d h1 h3
  -- two agents are in the last phase
  have h2 : 2 ≤ (actives home F).card := by
    by_contra hlt
    have hj : ∀ v, F.own v = F.own (home j₀) := fun v =>
      Finset.card_le_one.1 (by omega) _ (mem_actives.2 (hF.own_act v)) _
        (mem_actives.2 (hF.own_act _))
    have h3 := hF.nodes_card (hF.own_act (home j₀))
    rw [Finset.filter_true_of_mem (fun v _ => hj v), Finset.card_univ, Fintype.card_fin] at h3
    refine hne (F.own (home j₀)) ?_
    rw [hact _ (hF.own_act _)]
    exact h3
  have hT : ∀ i j, Act home F i → Act home F j →
      (ltTok (cnt (a.gh j R)) (cnt (a.gh i R)) ↔ T F j < T F i) := fun i j hi hj =>
    ltTok_iff hF hi hj
  -- an agent that wrote DEFEATED has a bridge
  have hbr : ∀ j, Act home F j → (∀ v, In a j R v → Df a v R) → ∃ d, a.br j R = some d := by
    intro j hj h3
    have hb := (hold j (hact j hj)).mid.expl.reg.base
    obtain ⟨j', h4, h5⟩ := h.glob.df _ _ (h3 _ hb)
    rw [h.glob.disj R _ _ _ h4 hb] at h5
    exact h5.resolve_right hnhi
  -- some agent is defeated
  obtain ⟨i, hi, hs⟩ := hF.some_defeated hg h2
  obtain ⟨⟨g₁, x, g₂⟩, hs⟩ := Option.ne_none_iff_exists'.1 hs
  obtain ⟨d, -, hd, hlt⟩ := spl_some hs
  have hdi : (false, Key.dart d) ∈ a.gh i R := by
    show _ ∈ F.L i
    rw [hd]; simp
  have hiS : ∃ d, a.br i R = some d := by
    rcases (hold i (hact i hi)).res with h3 | h3
    · exact hbr i hi h3
    · obtain ⟨x, h4, h5, -⟩ := h3 d hdi
      rw [Pr.tok_eq h h4 (hown _)] at h5
      exact absurd ((hT _ _ (hF.own_act _) hi).2 hlt) h5
  -- the defeated agent with the largest Token is defeated by an agent that wins
  obtain ⟨B, hB, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun j => Act home F j ∧ ∃ d, a.br j R = some d) (T F)
    ⟨i, by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hi, hiS⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB hmax
  obtain ⟨hBa, d, hBd⟩ := hB
  obtain ⟨-, h3, ⟨x, h4, h5⟩, -⟩ := (h.own B).bridge R d hBd
  obtain ⟨hBd1, hval⟩ := (hold B (hact B hBa)).mid.expl.reg.src_in h3
  have hAa := hF.own_act (opp G d).1
  have hA := hown (opp G d).1
  set A := own (opp G d).1 with hAdef
  rw [Pr.tok_eq h h4 hA] at h5
  have hBA : T F B < T F A := (hT _ _ hAa hBa).1 h5
  have hAn : ¬ ∃ d, a.br A R = some d := fun h6 => absurd (hmax A ⟨hAa, h6⟩) (not_le.2 hBA)
  have hval' := opp_valid G hval
  have hAx := hold A (hact A hAa)
  rcases hAx.res with h6 | h6
  · exact hAn (hbr A hAa h6)
  · obtain ⟨⟨f, κ⟩, h7, h8⟩ := List.mem_map.1 (hAx.mid.expl.full (opp G d) hval' hA)
    simp only at h8
    subst h8
    cases f with
    | true =>
      have h9 := hF.tree_in hAa (d := opp G d) h7
      rw [opp_opp G hval] at h9
      have h10 : F.own d.1 = B := huniq _ _ hBd1
      rw [h10] at h9
      rw [h9] at hBA
      exact lt_irrefl _ hBA
    | false =>
      obtain ⟨y, h8, -, h9⟩ := h6 _ h7
      rw [opp_opp G hval] at h8 h9
      rw [Pr.tok_eq h h8 hBd1] at h9
      rcases (h9 h5).2 with h10 | h10 | ⟨j, d', h10, h11, h12⟩
      · exact hnhi h10
      · exact hnhi h10
      · rw [h.glob.disj R _ _ _ h10 hBd1, hBd] at h11
        cases h11
        exact h12 rfl

/-! ## COMPLETE-MAP ends -/

/-- At rest, with a leader, every agent has stopped with a right output. -/
theorem all_stopped {l : Fin k} (hp : PY G home a l) (hr : ∀ i, astep G home a i = a)
    (hall : ∀ j, ∃ P, a.st j = .post P) (j : Fin k) :
    ∃ m, a.st j = .post (.stop m) ∧ (sys G home (solo l (a.gh l (a.ph l)))).Q j m := by
  classical
  set S := sys G home (solo l (a.gh l (a.ph l))) with hS
  have hset : ∀ j, (∃ m, a.st j = .post (.stop m) ∧ S.Q j m ∧ ∀ ρ f, S.Due j ρ f → f ∈ bf a) ∨
      ∃ ρ f j' ρ', ρ' < ρ ∧ S.Due j' ρ' f ∧ (∀ ρ'' < ρ, ∀ f, S.Due j ρ'' f → f ∈ bf a) ∧
        f ∉ bf a := by
    intro j
    obtain ⟨P, hP⟩ := hall j
    obtain ⟨K, μ, hK, hs, -⟩ := hp.safe j P hP
    have hst : (cact n (a.st j) (G.deg (a.loc j)) (a.bd (a.loc j)) (a.ent j)).1 = a.st j := by
      have := congrFun (congrArg ACfg.st (hr j)) j
      simpa [astep] using this
    rw [hP] at hst
    have hx : ∀ s, s ∈ (a.bd (a.loc j)).fin ↔ (a.loc j, s) ∈ bf a := fun s => Iff.rfl
    have hsub : ∀ {Q}, PSub Q P → Q ≠ P := fun h e => by
      subst e; exact PSub.wf.irrefl.irrefl _ h
    cases hs with
    | stop hQ hD => exact Or.inl ⟨_, hP, hQ, fun ρ f h => hK (hD ρ f h)⟩
    | go hp1 h' => exact absurd (by simpa [cact] using hst) (hsub (.go _ _))
    | put hT hC h' => exact absurd (by simpa [cact] using hst) (hsub (.put _ _))
    | test hrd h' =>
      obtain ⟨h5, -⟩ := hrd _ _ hp.okb hK hx
      exact absurd (by simpa [cact, h5] using hst) (hsub (.read _ _ _))
    | read s ρ j' ρ' hρ hj hD hrd h' =>
      obtain ⟨h5, -⟩ := hrd _ _ hp.okb hK hx
      refine Or.inr ⟨ρ, _, j', ρ', hρ, hj, fun ρ'' h1 f h2 => hK (hD ρ'' h1 f h2), fun h6 => ?_⟩
      have h7 := h5.2 h6
      exact absurd (by simpa [cact, h7] using hst) (hsub (.read _ _ _))
  have none_waits : ∀ ρ : Rank, ∀ i f j ρ', ρ' < ρ → S.Due j ρ' f →
      (∀ ρ'' < ρ, ∀ f, S.Due i ρ'' f → f ∈ bf a) → f ∉ bf a → False := by
    intro ρ
    induction ρ using WellFoundedLT.induction with
    | _ ρ ih =>
      intro i f j ρ' hρ hj hD hf
      rcases hset j with ⟨m, -, -, h2⟩ | ⟨ρj, f', j', ρ'', h2, h3, h4, h5⟩
      · exact hf (h2 _ _ hj)
      · by_cases hlt : ρ' < ρj
        · exact hf (h4 _ hlt _ hj)
        · exact ih ρj (lt_of_le_of_lt (not_lt.1 hlt) hρ) j f' j' ρ'' h2 h3 h4 h5
  rcases hset j with ⟨m, h1, h2, -⟩ | ⟨ρ, f, j', ρ', h2, h3, h4, h5⟩
  · exact ⟨m, h1, h2⟩
  · exact (none_waits ρ j f j' ρ' h2 h3 h4 h5).elim

/-! ## The moves -/

/-- **The moves of one phase** ([Das2007Map] Theorem 6.2): the territories of a phase together have
at most as many ports as the graph. -/
theorem phase_ports (h : Inv G home a) (hx : ∀ j r, (keys (a.gh j r)).Nodup ∧
    ∀ d, Key.dart d ∈ keys (a.gh j r) → d.2 < G.deg d.1 ∧ In a j r d.1) (r : ℕ) :
    ∑ j, dl (a.gh j r) ≤ Fintype.card (Darts G) := by
  classical
  have h1 : ∀ j, dl (a.gh j r) ≤
      ((Finset.univ : Finset (Darts G)).filter fun d => In a j r d.1).card := fun j =>
    dl_le G (hx j r).1 (fun v => In a j r v) (hx j r).2
  refine (Finset.sum_le_sum fun j _ => h1 j).trans ?_
  rw [← Finset.card_biUnion]
  · exact Finset.card_le_univ _
  · intro i _ j _ hij
    refine Finset.disjoint_left.2 ?_
    intro d hi hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    exact hij (h.glob.disj r _ _ _ hi hj)

theorem total_moves (h : Inv G home a) (hm : ∀ j, a.mv j ≤ 7 * bud a j (a.ph j + 1))
    (hx : ∀ j, Expl G home (home j) (a.gh j (a.ph j))) :
    ∑ j, a.mv j ≤ 7 * ((Nat.log2 k + 1) * Fintype.card (Darts G)) := by
  have hreg : ∀ j r, (keys (a.gh j r)).Nodup ∧
      ∀ d, Key.dart d ∈ keys (a.gh j r) → d.2 < G.deg d.1 ∧ In a j r d.1 := by
    intro j r
    by_cases h1 : r = 0 ∨ a.ph j < r
    · rw [(h.own j).nil r h1]
      exact ⟨by simp [keys], fun d hd => by simp [keys] at hd⟩
    · push Not at h1
      have h2 : Expl G home (home j) (a.gh j r) := by
        rcases h1.2.lt_or_eq with h3 | h3
        · exact ((h.own j).past r (by omega) h3).1.mid.expl
        · rw [h3]; exact hx j
      exact ⟨h2.reg.nodup, h2.reg.valid⟩
  have h1 : ∀ j, bud a j (a.ph j + 1) ≤ ∑ r ∈ Finset.Ico 1 (Nat.log2 k + 2), dl (a.gh j r) := by
    intro j
    unfold bud
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega),
      (h.own j).nil 0 (Or.inl rfl), dl_nil, Nat.zero_add]
    refine Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico le_rfl ?_)
    have := ph_le h j
    omega
  calc ∑ j, a.mv j ≤ ∑ j, 7 * ∑ r ∈ Finset.Ico 1 (Nat.log2 k + 2), dl (a.gh j r) :=
        Finset.sum_le_sum fun j _ => (hm j).trans (Nat.mul_le_mul_left _ (h1 j))
    _ = 7 * ∑ r ∈ Finset.Ico 1 (Nat.log2 k + 2), ∑ j, dl (a.gh j r) := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ 7 * ((Nat.log2 k + 1) * Fintype.card (Darts G)) := by
        refine Nat.mul_le_mul_left _ ((Finset.sum_le_card_nsmul _ _ _
          fun r _ => phase_ports h hreg r).trans ?_)
        rw [Nat.card_Ico, smul_eq_mul]
        exact Nat.mul_le_mul_right _ (by omega)

/-! ## Every execution -/

variable {σ : ℕ → Fin k}

/-- The invariant holds in every execution. -/
theorem inv_run (hinj : Function.Injective home) (σ : ℕ → Fin k) (t : ℕ) :
    Inv G home (arun G home σ t) ∧ PostInv G home (arun G home σ t) := by
  induction t with
  | zero =>
    refine ⟨inv_init hinj, Or.inl ⟨?_, fun j P hP => by cases hP⟩⟩
    ext ⟨v, s⟩
    simp only [bf, arun, ainit, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    split_ifs <;> simp
  | succ t ih =>
    rw [arun, anext]
    split_ifs
    · exact ih
    · obtain ⟨h1, h2, -⟩ := inv_step hinj ih.1 ih.2 (σ t) _ (ph_le ih.1 _)
      exact ⟨h1, h2⟩

/-- **[Das2007Map] Theorem 6.1, the number of phases**: no agent begins a phase after
`log2 k + 1`, in any execution. -/
theorem phases_le (hinj : Function.Injective home) (σ : ℕ → Fin k) (t : ℕ) (i : Fin k) :
    (arun G home σ t).ph i ≤ Nat.log2 k + 1 := ph_le (inv_run hinj σ t).1 i

/-- **Explore-and-Capture** ([Das2007Map] Theorems 6.1 and 6.2), with the repair of `St.start`: if
`gcd(n, k) = 1`, in every fair execution all agents terminate with maps that solve LMC, after at
most `7 (log2 k + 1)` moves for every port of the graph. -/
theorem capture_runs (hinj : Function.Injective home) (hk : 0 < k) (hg : Nat.gcd n k = 1)
    (hσ : Fair σ) : ∃ T, Finished G home (run G home (proto n) σ T) ∧
      movesBefore G home (proto n) σ T ≤
        7 * ((Nat.log2 k + 1) * Fintype.card (Darts G)) := by
  obtain ⟨T, hT, hr⟩ := freeze G home hσ Rk.wf
    (rk (Nat.log2 k + 1) (Fintype.card (Darts G))) fun t i =>
      (inv_step hinj (inv_run hinj σ t).1 (inv_run hinj σ t).2 i _
        (ph_le (inv_run hinj σ t).1 i)).2.2
  obtain ⟨h, hp⟩ := inv_run (G := G) hinj σ T
  have hall := no_wait h hr
  rcases hp with hp | ⟨l, hp⟩
  · refine (leader_exists h hk hg hall fun j => ?_).elim
    obtain ⟨P, hP⟩ := hall j
    exact (hp.pas j P hP).2.2.1
  · choose m hm hQ using all_stopped hp hr hall
    obtain ⟨T', hT', hd⟩ := all_done G home hσ T m fun i t ht => by rw [hT t ht]; exact hm i
    obtain ⟨hF, hl, -, hF'⟩ := solo_good hp.expl hp.all
    refine ⟨T', ⟨m, hd, _, lblE_inj hF hl, fun i => ?_⟩, ?_⟩
    · have := (hQ i).1 ⟨l, by rw [hF']; exact hl⟩
      rw [hF'] at this
      exact this
    · rw [moves_eq, hT T' hT']
      refine total_moves h (fun j => ?_) fun j => ?_
      · obtain ⟨P, hP⟩ := hall j
        obtain ⟨K, μ, -, -, h1⟩ := hp.safe j P hP
        omega
      · obtain ⟨P, hP⟩ := hall j
        have hS := h.st j
        rw [hP] at hS
        exact hS.elim (fun h => h.mid.expl) fun h => h.1

end MobilityMatters.Survey.MapConstruction.Capture

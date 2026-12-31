module

public import MobilityMatters.Survey.BlackHoleSearch.Lemmas.TokensLargeStepSec

@[expose] public section

/-!
# Black hole search, `tokens`, large graphs: the steps of the workers, tokens and moves

A lemma file of the family (hub task 6155): it proves no generated row. The invariant is kept by a step of a worker, so it always holds; the token budget and the move counts of both phases follow.

The protocol is **not** the one of [Balamohan2016Tokens] Thm 4 (p. 179), whose agents know `m`; it is
our own, with `d + 2` agents (a secretary at the home node and `d + 1` workers). Nothing here says that
`d + 1` agents are insufficient.

| source | Lean name | status |
|---|---|---|
| (own) a step of a worker keeps the invariant | `teamInv_step_wrk` | PROVED |
| (own) the invariant always holds | `teamInv_all` | PROVED |
| (own) token budget | `team_budget` | PROVED |
| (own) moves of Phase 1 | `team_p1Moves_le` | PROVED |
| (own) moves of Phase 2 | `team_p2Moves_le` | PROVED |
-/

namespace MobilityMatters.Survey.BlackHoleSearch.TokensLargeGraphs

open MobilityMatters.Assemble.BlackHole MobilityMatters.Survey.BlackHoleSearch.Models
open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel

section TeamProof
open Classical

/-- Helper to build `TeamInv (t + 1)` when only worker `j₀` changes. -/
lemma teamInv_wrk_mk {V : Type*} [Fintype V] {d D : ℕ} {G : PortGraph V D} {h b : V}
    {σ : ℕ → Fin (d + 2) × Bool} {t : ℕ}
    (hinv : TeamInvData G h b σ t) (j₀ : Fin (d + 1)) (wst' : WrkState D)
    (hsec_st' : (run (net G) b h (teamProto (Fintype.card V) d D) σ (t + 1)).state 0 = .sec hinv.secSt)
    (hsec_pos' : (run (net G) b h (teamProto (Fintype.card V) d D) σ (t + 1)).pos 0 = h)
    (hsec_stat' : (run (net G) b h (teamProto (Fintype.card V) d D) σ (t + 1)).status 0 =
      (run (net G) b h (teamProto (Fintype.card V) d D) σ t).status 0)
    (hsec_bd' : ∀ x, (run (net G) b h (teamProto (Fintype.card V) d D) σ (t + 1)).board x 0 =
      (run (net G) b h (teamProto (Fintype.card V) d D) σ t).board x 0)
    (hj₀_st' : (run (net G) b h (teamProto (Fintype.card V) d D) σ (t + 1)).state j₀.succ = .wrk j₀ wst')
    (hother_st : ∀ j ≠ j₀, (run (net G) b h (teamProto (Fintype.card V) d D) σ (t + 1)).state j.succ = .wrk j (hinv.wst j))
    (hother_stat : ∀ j ≠ j₀, (run (net G) b h (teamProto (Fintype.card V) d D) σ (t + 1)).status j.succ =
      (run (net G) b h (teamProto (Fintype.card V) d D) σ t).status j.succ)
    (hother_pos : ∀ j ≠ j₀, (run (net G) b h (teamProto (Fintype.card V) d D) σ (t + 1)).pos j.succ =
      (run (net G) b h (teamProto (Fintype.card V) d D) σ t).pos j.succ)
    (hother_ent : ∀ j ≠ j₀, (run (net G) b h (teamProto (Fintype.card V) d D) σ (t + 1)).entry j.succ =
      (run (net G) b h (teamProto (Fintype.card V) d D) σ t).entry j.succ)
    (hother_bd : ∀ j ≠ j₀, ∀ x, (run (net G) b h (teamProto (Fintype.card V) d D) σ (t + 1)).board x j.succ =
      (run (net G) b h (teamProto (Fintype.card V) d D) σ t).board x j.succ)
    (hbd_j₀_lt : ∀ x, (run (net G) b h (teamProto (Fintype.card V) d D) σ (t + 1)).board x j₀.succ < teamRadix d)
    (hch_j₀_off : ∀ x, x ≠ h →
      getWDat ((run (net G) b h (teamProto (Fintype.card V) d D) σ (t + 1)).board x j₀.succ) = 0 ∧
      getWAck ((run (net G) b h (teamProto (Fintype.card V) d D) σ (t + 1)).board x j₀.succ) = 0)
    (htok_j₀ : (Finset.univ.filter (fun x : V =>
      getTok ((run (net G) b h (teamProto (Fintype.card V) d D) σ (t + 1)).board x j₀.succ) ≠ 0)).card ≤ 1)
    (hlab_j₀ : isPhase2 wst' = false →
      ∀ x, getLab ((run (net G) b h (teamProto (Fintype.card V) d D) σ (t + 1)).board x j₀.succ) = 0)
    (hp2_j₀ : isPhase2 wst' = true →
      ∃ t₀ ≤ t + 1,
        (run (net G) b h (teamProto (Fintype.card V) d D) σ t₀).pos j₀.succ = h ∧
        (run (net G) b h (teamProto (Fintype.card V) d D) σ t₀).status j₀.succ = .here ∧
        (run (net G) b h (teamProto (Fintype.card V) d D) σ t₀).state j₀.succ = .wrk j₀ (.phase2 .init) ∧
        (∀ x, getLab ((run (net G) b h (teamProto (Fintype.card V) d D) σ t₀).board x j₀.succ) = 0))
    (hwalk_j₀ : WrkWalkInv G h b (secMap (G.degree h) hinv.secSt) hinv.emb j₀
      (run (net G) b h (teamProto (Fintype.card V) d D) σ (t + 1)) wst' (hinv.assigned j₀) (secLock hinv.secSt))
    (hhs_j₀ : getOver ((run (net G) b h (teamProto (Fintype.card V) d D) σ t).board h 0) = false →
      WrkHsInv G h b (secMap (G.degree h) hinv.secSt) hinv.emb (Fintype.card V) hinv.secSt j₀
        (run (net G) b h (teamProto (Fintype.card V) d D) σ (t + 1)) wst' (hinv.assigned j₀))
    (hcr_j₀ : p1MovesBefore (net G) b h (Fintype.card V) σ (t + 1) +
        effCredit (Fintype.card V) ((run (net G) b h (teamProto (Fintype.card V) d D) σ (t + 1)).status j₀.succ)
          wst' (hinv.assigned j₀).isSome ≤
      p1MovesBefore (net G) b h (Fintype.card V) σ t +
        effCredit (Fintype.card V) ((run (net G) b h (teamProto (Fintype.card V) d D) σ t).status j₀.succ)
          (hinv.wst j₀) (hinv.assigned j₀).isSome) :
    TeamInv G h b σ (t + 1) := by
  exact Nonempty.intro
    { secSt := hinv.secSt
      wst := Function.update hinv.wst j₀ wst'
      emb := hinv.emb
      assigned := hinv.assigned
      reported := hinv.reported
      hsec_st := hsec_st'
      hwrk_st := fun j => by
        by_cases hj : j = j₀
        · subst hj; rw [Function.update_self]; exact hj₀_st'
        · rw [Function.update_of_ne hj]; exact hother_st j hj
      hsec_pos := hsec_pos'
      hsec_stat := by rw [hsec_bd' h, hsec_stat']; exact hinv.hsec_stat
      hbd_lt := fun x i => by
        cases i using Fin.cases with
        | zero => rw [hsec_bd' x]; exact hinv.hbd_lt x 0
        | succ j =>
          by_cases hj : j = j₀
          · subst hj; exact hbd_j₀_lt x
          · rw [hother_bd j hj x]; exact hinv.hbd_lt x j.succ
      hsec_off := fun x hx => by rw [hsec_bd' x]; exact hinv.hsec_off x hx
      hwrk_ch_off := fun j x hx => by
        by_cases hj : j = j₀
        · subst hj; exact hch_j₀_off x hx
        · rw [hother_bd j hj x]; exact hinv.hwrk_ch_off j x hx
      hwrk_tok_card := fun j => by
        by_cases hj : j = j₀
        · subst hj; exact htok_j₀
        · simp only [hother_bd j hj]; exact hinv.hwrk_tok_card j
      hwrk_lab_zero := fun j hp x => by
        by_cases hj : j = j₀
        · subst hj; rw [Function.update_self] at hp; exact hlab_j₀ hp x
        · rw [Function.update_of_ne hj] at hp; rw [hother_bd j hj x]; exact hinv.hwrk_lab_zero j hp x
      hwrk_p2 := fun j hp => by
        by_cases hj : j = j₀
        · subst hj; rw [Function.update_self] at hp; exact hp2_j₀ hp
        · rw [Function.update_of_ne hj] at hp
          obtain ⟨t₀, ht₀, h1, h2, h3, h4⟩ := hinv.hwrk_p2 j hp
          exact ⟨t₀, Nat.le_succ_of_le ht₀, h1, h2, h3, h4⟩
      hmap := hinv.hmap
      hout_nodup := hinv.hout_nodup
      hout_valid := hinv.hout_valid
      hrep_sub := hinv.hrep_sub
      hasgn_in := hinv.hasgn_in
      hout_cov := hinv.hout_cov
      hasgn_inj := hinv.hasgn_inj
      hwalk := fun j => by
        by_cases hj : j = j₀
        · subst hj; rw [Function.update_self]; exact hwalk_j₀
        · rw [Function.update_of_ne hj]
          exact wrkWalkInv_board_congr (hother_stat j hj) (hother_pos j hj) (hother_ent j hj)
            (fun x => by rw [hother_bd j hj x]) (hinv.hwalk j)
      hhs := fun hover j => by
        rw [hsec_bd' h] at hover
        by_cases hj : j = j₀
        · subst hj; rw [Function.update_self]; exact hhs_j₀ hover
        · rw [Function.update_of_ne hj]
          exact wrkHsInv_mono (hinv.hhs hover j) (hother_stat j hj)
            (by rw [hother_bd j hj h]) (by rw [hother_bd j hj h])
            (by rw [hsec_bd' h]) (by rw [hsec_bd' h])
            rfl rfl rfl (Or.inl ⟨rfl, rfl, rfl⟩)
      hcredit := by
        have hcr := hinv.hcredit
        have hsum_eq :
            ∑ j ∈ Finset.univ.erase j₀,
              effCredit (Fintype.card V)
                ((run (net G) b h (teamProto (Fintype.card V) d D) σ (t + 1)).status j.succ)
                (Function.update hinv.wst j₀ wst' j) (hinv.assigned j).isSome =
            ∑ j ∈ Finset.univ.erase j₀,
              effCredit (Fintype.card V)
                ((run (net G) b h (teamProto (Fintype.card V) d D) σ t).status j.succ)
                (hinv.wst j) (hinv.assigned j).isSome := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hne := Finset.ne_of_mem_erase hj
          rw [hother_stat j hne, Function.update_of_ne hne]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)] at hcr ⊢
        rw [Function.update_self, hsum_eq]
        clear * - hcr hcr_j₀; omega }

/-- If `f` is `1` at `y` and `0` at every other `x`, then the support of `f` — the set of `x` with `f x ≠ 0` — has cardinality at most `1`. -/
lemma tok_card_le_one_of_eq_ite {V : Type*} [Fintype V] {f : V → ℕ} {y : V}
    (hf : ∀ x, f x = if x = y then 1 else 0) :
    (Finset.univ.filter (fun x : V => f x ≠ 0)).card ≤ 1 := by
  have hsub : Finset.univ.filter (fun x : V => f x ≠ 0) ⊆ {y} := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hf] at hx
    by_cases hxy : x = y
    · exact Finset.mem_singleton.mpr hxy
    · simp [hxy] at hx
  exact (Finset.card_le_card hsub).trans (by simp)

/-- If `f x = 0` for every `x`, then the support of `f` — the set of `x` with `f x ≠ 0` — is empty, so its cardinality is at most `1`. -/
lemma tok_card_le_one_of_zero {V : Type*} [Fintype V] {f : V → ℕ} (hf : ∀ x, f x = 0) :
    (Finset.univ.filter (fun x : V => f x ≠ 0)).card ≤ 1 := by
  simp [hf]

/-- If `HsPhase bs dat ack none r` holds, the sender is absent, so the only applicable constructor is `closing`: the receiver state `r` is `some (.closing bs)`. -/
lemma hsPhase_none_snd {bs : List Bool} {dat ack : ℕ} {r : Option RcvState}
    (h : HsPhase bs dat ack none r) : r = some (.closing bs) := by
  cases h; rfl

/-- If `f` and `g` agree at every `x` and the support of `g` has cardinality at most `1`, then the support of `f` also has cardinality at most `1`, since the two supports are the same set. -/
lemma tok_card_congr {V : Type*} [Fintype V] {f g : V → ℕ} (hfg : ∀ x, f x = g x)
    (hg : (Finset.univ.filter (fun x : V => g x ≠ 0)).card ≤ 1) :
    (Finset.univ.filter (fun x : V => f x ≠ 0)).card ≤ 1 := by
  rwa [show f = g from funext hfg]

/-- Worker step (`(σ t) = (j₀.succ, true)`) preserves `TeamInv`. -/
lemma teamInv_step_wrk {V : Type*} [Fintype V] {d D : ℕ} {G : PortGraph V D} {h b : V}
    {σ : ℕ → Fin (d + 2) × Bool} {t : ℕ}
    (hinv : TeamInv G h b σ t) (j₀ : Fin (d + 1)) (hσ : σ t = (j₀.succ, true)) :
    TeamInv G h b σ (t + 1) := by
  rcases hinv with ⟨hinv⟩
  set n := Fintype.card V
  set P := teamProto n d D
  set c := run (net G) b h P σ t
  set M := secMap (G.degree h) hinv.secSt
  have hc' : run (net G) b h P σ (t + 1) = step (net G) b P c (j₀.succ, true) := by
    change step (net G) b P c (σ t) = _; rw [hσ]
  cases hstat_j₀ : c.status j₀.succ with
  | dead =>
    exact teamInv_noop ⟨hinv⟩ (by rw [hc']; simp [step, hstat_j₀]; rfl)
  | done out =>
    exact teamInv_noop ⟨hinv⟩ (by rw [hc']; simp [step, hstat_j₀]; rfl)
  | transit q =>
    -- `arriveStep` for worker `j₀`
    have hstep_eq : run (net G) b h P σ (t + 1) = arriveStep (net G) b c j₀.succ q := by
      rw [hc']; simp [step, hstat_j₀]
    have hnot_p1 : ¬ IsP1Move c (run (net G) b h P σ (t + 1)) (σ t).1 := by
      rw [hσ]; dsimp only; rintro ⟨⟨hh, -⟩, _⟩; rw [hstat_j₀] at hh; cases hh
    have hp1_eq : p1MovesBefore (net G) b h n σ (t + 1) = p1MovesBefore (net G) b h n σ t :=
      p1MovesBefore_succ_eq_self _ _ _ _ _ _ hnot_p1
    have hbd_eq : (run (net G) b h P σ (t + 1)).board = c.board := by
      rw [hstep_eq]; unfold arriveStep; split_ifs <;> rfl
    have hst_eq : (run (net G) b h P σ (t + 1)).state = c.state := by
      rw [hstep_eq]; unfold arriveStep; split_ifs <;> rfl
    have hsec_pos' : (run (net G) b h P σ (t + 1)).pos 0 = h := by
      rw [hstep_eq]; unfold arriveStep; split_ifs
      · exact hinv.hsec_pos
      · simp [Function.update_of_ne (Fin.succ_ne_zero j₀).symm]; exact hinv.hsec_pos
    have hsec_stat' : (run (net G) b h P σ (t + 1)).status 0 = c.status 0 := by
      rw [hstep_eq]; unfold arriveStep; split_ifs <;> simp [Function.update_of_ne (Fin.succ_ne_zero j₀).symm]
    have hother_stat : ∀ j ≠ j₀, (run (net G) b h P σ (t + 1)).status j.succ = c.status j.succ := by
      intro j hj; rw [hstep_eq]; unfold arriveStep
      have hne : j.succ ≠ j₀.succ := fun he => hj (Fin.succ_inj.mp he)
      split_ifs <;> simp [Function.update_of_ne hne]
    have hother_pos : ∀ j ≠ j₀, (run (net G) b h P σ (t + 1)).pos j.succ = c.pos j.succ := by
      intro j hj; rw [hstep_eq]; unfold arriveStep
      have hne : j.succ ≠ j₀.succ := fun he => hj (Fin.succ_inj.mp he)
      split_ifs
      · rfl
      · simp [Function.update_of_ne hne]
    have hother_ent : ∀ j ≠ j₀, (run (net G) b h P σ (t + 1)).entry j.succ = c.entry j.succ := by
      intro j hj; rw [hstep_eq]; unfold arriveStep
      have hne : j.succ ≠ j₀.succ := fun he => hj (Fin.succ_inj.mp he)
      split_ifs
      · rfl
      · simp [Function.update_of_ne hne]
    have hwalk0 : WrkWalkInv G h b M hinv.emb j₀ c (hinv.wst j₀) (hinv.assigned j₀)
        (secLock hinv.secSt) := hinv.hwalk j₀
    unfold WrkWalkInv at hwalk0
    rw [hstat_j₀] at hwalk0
    dsimp only at hwalk0
    refine teamInv_wrk_mk hinv j₀ (hinv.wst j₀) (by rw [hst_eq]; exact hinv.hsec_st) hsec_pos'
      hsec_stat' (fun x => by rw [hbd_eq]) (by rw [hst_eq]; exact hinv.hwrk_st j₀)
      (fun j _ => by rw [hst_eq]; exact hinv.hwrk_st j) hother_stat hother_pos hother_ent
      (fun j _ x => by rw [hbd_eq]) (fun x => by rw [hbd_eq]; exact hinv.hbd_lt x j₀.succ)
      (fun x hx => by rw [hbd_eq]; exact hinv.hwrk_ch_off j₀ x hx)
      (by change (Finset.univ.filter (fun x : V => getTok ((run (net G) b h P σ (t + 1)).board x j₀.succ) ≠ 0)).card ≤ 1; rw [hbd_eq]; exact hinv.hwrk_tok_card j₀)
      (fun hp x => by rw [hbd_eq]; exact hinv.hwrk_lab_zero j₀ hp x)
      (fun hp => let ⟨t₀, ht₀, h1, h2, h3, h4⟩ := hinv.hwrk_p2 j₀ hp
        ⟨t₀, Nat.le_succ_of_le ht₀, h1, h2, h3, h4⟩) ?_ ?_ ?_
    · -- `hwalk_j₀`
      by_cases hnb : G.nbr (c.pos j₀.succ) q = b
      · have hst' : (run (net G) b h P σ (t + 1)).status j₀.succ = .dead := by
          rw [hstep_eq]; simp [arriveStep, net, hnb]
        change WrkWalkInv G h b M hinv.emb j₀ (run (net G) b h P σ (t + 1)) (hinv.wst j₀)
          (hinv.assigned j₀) (secLock hinv.secSt)
        simp only [WrkWalkInv, hst', hbd_eq]
        rcases hwalk0 with hp2 | ⟨-, -, -, ⟨-, hrest⟩ | ⟨hnb', -⟩⟩
        · exact Or.inl hp2
        · exact Or.inr hrest
        · exact absurd hnb hnb'
      · have hst' : (run (net G) b h P σ (t + 1)).status j₀.succ = .here := by
          rw [hstep_eq]; simp [arriveStep, net, hnb]
        have hpos' : (run (net G) b h P σ (t + 1)).pos j₀.succ = G.nbr (c.pos j₀.succ) q := by
          rw [hstep_eq]; simp [arriveStep, net, hnb]
        have hent' : (run (net G) b h P σ (t + 1)).entry j₀.succ = some (G.rev (c.pos j₀.succ) q) := by
          rw [hstep_eq]; simp [arriveStep, net, hnb]
        change WrkWalkInv G h b M hinv.emb j₀ (run (net G) b h P σ (t + 1)) (hinv.wst j₀)
          (hinv.assigned j₀) (secLock hinv.secSt)
        simp only [WrkWalkInv, hst', hpos', hent', hbd_eq]
        rcases hwalk0 with hp2 | ⟨-, -, -, ⟨hnb', -⟩ | ⟨-, hwh⟩⟩
        · revert hp2; cases hinv.wst j₀ <;> intro hp2 <;> trivial
        · exact absurd hnb' hnb
        · exact hwh
    · -- `hhs_j₀`
      intro hover
      have hh0 := hinv.hhs hover j₀
      rcases hwalk0 with hp2 | ⟨-, hns, hnr, -⟩
      · exact absurd hp2 (by rw [hh0.1]; decide)
      · rcases hh0.2 with h1 | h2 | h3 | h4
        · rw [hstat_j₀] at h1; cases h1.1
        · rw [hstat_j₀] at h2; cases h2.1
        · rw [hstat_j₀] at h3; cases h3.1
        · refine ⟨hh0.1, Or.inr (Or.inr (Or.inr ?_))⟩
          rw [hbd_eq]
          exact ⟨h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, h4.2.2.2.2.1, h4.2.2.2.2.2.1, h4.2.2.2.2.2.2.1,
            Or.inr ⟨hns, hnr⟩⟩
    · -- `hcr_j₀`
      change p1MovesBefore (net G) b h n σ (t + 1) +
        effCredit n ((run (net G) b h P σ (t + 1)).status j₀.succ) (hinv.wst j₀) (hinv.assigned j₀).isSome ≤
        p1MovesBefore (net G) b h n σ t +
        effCredit n (c.status j₀.succ) (hinv.wst j₀) (hinv.assigned j₀).isSome
      rw [hp1_eq, hstat_j₀]
      by_cases hnb : G.nbr (c.pos j₀.succ) q = b
      · have hst' : (run (net G) b h P σ (t + 1)).status j₀.succ = .dead := by
          rw [hstep_eq]; simp [arriveStep, net, hnb]
        rw [hst']; simp [effCredit]
      · have hst' : (run (net G) b h P σ (t + 1)).status j₀.succ = .here := by
          rw [hstep_eq]; simp [arriveStep, net, hnb]
        rw [hst']; simp [effCredit]
  | here =>
    -- `actStep` for worker `j₀`
    have hstep_eq : run (net G) b h P σ (t + 1) = actStep (net G) P c j₀.succ := by
      rw [hc']; simp [step, hstat_j₀]
    have hact_eq : P.act (c.state j₀.succ) (viewOf (net G) c j₀.succ) =
        let r := wrkAct n d D j₀ (hinv.wst j₀) (viewOf (net G) c j₀.succ)
        (.wrk j₀ r.1, r.2.1, r.2.2) := by
      rw [hinv.hwrk_st j₀]; rfl
    have hbd_own := teamProto_own_board n d D (c.state j₀.succ) (viewOf (net G) c j₀.succ)
    have hown_j₀ : teamOwner (c.state j₀.succ) = j₀.succ := by rw [hinv.hwrk_st j₀]; rfl
    rw [hown_j₀] at hbd_own
    have hsec_st' : (run (net G) b h P σ (t + 1)).state 0 = .sec hinv.secSt := by
      rw [hstep_eq]; simp [actStep, Function.update_of_ne (Fin.succ_ne_zero j₀).symm]; exact hinv.hsec_st
    have hsec_pos' : (run (net G) b h P σ (t + 1)).pos 0 = h := by rw [hstep_eq]; exact hinv.hsec_pos
    have hsec_stat' : (run (net G) b h P σ (t + 1)).status 0 = c.status 0 := by
      rw [hstep_eq]; simp [actStep, Function.update_of_ne (Fin.succ_ne_zero j₀).symm]
    have hsec_bd' : ∀ x, (run (net G) b h P σ (t + 1)).board x 0 = c.board x 0 := by
      intro x; rw [hstep_eq]; simp only [actStep]
      by_cases hx : x = c.pos j₀.succ
      · rw [hx, Function.update_self]
        exact hbd_own.1 0 (Fin.succ_ne_zero j₀).symm
      · rw [Function.update_of_ne hx _ c.board]
    have hother_st : ∀ j ≠ j₀, (run (net G) b h P σ (t + 1)).state j.succ = .wrk j (hinv.wst j) := by
      intro j hj; rw [hstep_eq]
      have hne : j.succ ≠ j₀.succ := fun he => hj (Fin.succ_inj.mp he)
      simp [actStep, Function.update_of_ne hne]; exact hinv.hwrk_st j
    have hother_stat : ∀ j ≠ j₀, (run (net G) b h P σ (t + 1)).status j.succ = c.status j.succ := by
      intro j hj; rw [hstep_eq]
      have hne : j.succ ≠ j₀.succ := fun he => hj (Fin.succ_inj.mp he)
      simp [actStep, Function.update_of_ne hne]
    have hother_pos : ∀ j ≠ j₀, (run (net G) b h P σ (t + 1)).pos j.succ = c.pos j.succ := fun _ _ => by
      rw [hstep_eq]; rfl
    have hother_ent : ∀ j ≠ j₀, (run (net G) b h P σ (t + 1)).entry j.succ = c.entry j.succ := fun _ _ => by
      rw [hstep_eq]; rfl
    have hother_bd : ∀ j ≠ j₀, ∀ x, (run (net G) b h P σ (t + 1)).board x j.succ = c.board x j.succ := by
      intro j hj x; rw [hstep_eq]; simp only [actStep]
      have hne : j.succ ≠ j₀.succ := fun he => hj (Fin.succ_inj.mp he)
      by_cases hx : x = c.pos j₀.succ
      · rw [hx, Function.update_self]; exact hbd_own.1 j.succ hne
      · rw [Function.update_of_ne hx _ c.board]
    have hbd_j₀_lt : ∀ x, (run (net G) b h P σ (t + 1)).board x j₀.succ < teamRadix d := by
      intro x; rw [hstep_eq]; simp only [actStep]
      by_cases hx : x = c.pos j₀.succ
      · rw [hx, Function.update_self]; exact hbd_own.2
      · rw [Function.update_of_ne hx _ c.board]; exact hinv.hbd_lt x j₀.succ
    have hpos_j₀_eq : (run (net G) b h P σ (t + 1)).pos j₀.succ = c.pos j₀.succ := by rw [hstep_eq]; rfl
    have hent_j₀_eq : (run (net G) b h P σ (t + 1)).entry j₀.succ = c.entry j₀.succ := by rw [hstep_eq]; rfl
    have hbd_j₀_off : ∀ x, x ≠ c.pos j₀.succ →
        (run (net G) b h P σ (t + 1)).board x j₀.succ = c.board x j₀.succ := by
      intro x hx; rw [hstep_eq]; simp only [actStep]; rw [Function.update_of_ne hx _ c.board]
    have hst_j₀_eq : (run (net G) b h P σ (t + 1)).state j₀.succ =
        .wrk j₀ (wrkAct n d D j₀ (hinv.wst j₀) (viewOf (net G) c j₀.succ)).1 := by
      rw [hstep_eq]; simp [actStep, hact_eq]
    have hbd_j₀_at : (run (net G) b h P σ (t + 1)).board (c.pos j₀.succ) j₀.succ =
        (wrkAct n d D j₀ (hinv.wst j₀) (viewOf (net G) c j₀.succ)).2.1 j₀.succ := by
      rw [hstep_eq]; simp [actStep, hact_eq]
    have hbd_at_h : c.pos j₀.succ = h → (run (net G) b h P σ (t + 1)).board h j₀.succ =
        (wrkAct n d D j₀ (hinv.wst j₀) (viewOf (net G) c j₀.succ)).2.1 j₀.succ := fun e => by
      rw [← hbd_j₀_at, e]
    have hstat_j₀_eq : (run (net G) b h P σ (t + 1)).status j₀.succ =
        afterAct (net G) (c.pos j₀.succ) (wrkAct n d D j₀ (hinv.wst j₀) (viewOf (net G) c j₀.succ)).2.2 := by
      rw [hstep_eq]; simp [actStep, hact_eq]
    have hwalk0 : WrkWalkInv G h b M hinv.emb j₀ c (hinv.wst j₀) (hinv.assigned j₀)
        (secLock hinv.secSt) := hinv.hwalk j₀
    unfold WrkWalkInv at hwalk0
    rw [hstat_j₀] at hwalk0
    dsimp only at hwalk0
    -- Helper: `packWrk` getters when `lab ≤ 2 * (d + 1)`
    have hkeep_eq : ∀ x, packWrk (getWDat x) (getWAck x) (getTok x) (min (getLab x) (2 * (d + 1))) =
        packWrk (getWDat x) (getWAck x) (getTok x) (min (getLab x) (2 * (d + 1))) := fun _ => rfl
    have hwd_pack : ∀ w a tk lb, w < 7 → a < 3 → tk < 2 → getWDat (packWrk w a tk lb) = w :=
      fun w a tk lb hw ha ht => by unfold getWDat packWrk; omega
    have hwa_pack : ∀ w a tk lb, w < 7 → a < 3 → tk < 2 → getWAck (packWrk w a tk lb) = a :=
      fun w a tk lb hw ha ht => by unfold getWAck packWrk; omega
    have htk_pack : ∀ w a tk lb, w < 7 → a < 3 → tk < 2 → getTok (packWrk w a tk lb) = tk :=
      fun w a tk lb hw ha ht => by unfold getTok packWrk; omega
    have hlb_pack : ∀ w a tk lb, w < 7 → a < 3 → tk < 2 → getLab (packWrk w a tk lb) = lb :=
      fun w a tk lb hw ha ht => by unfold getLab packWrk; omega
    -- Case split on `hinv.wst j₀`
    cases hwst : hinv.wst j₀ with
    | phase2 lst =>
      set r := loneAct n (d + 1) D lst ⟨G.degree (c.pos j₀.succ), getLab (c.board (c.pos j₀.succ) j₀.succ), c.entry j₀.succ⟩
      have hnot_p1 : ¬ IsP1Move c (run (net G) b h P σ (t + 1)) (σ t).1 := by
        rw [hσ]; dsimp only; rintro ⟨-, hp⟩; rw [hinv.hwrk_st j₀, hwst] at hp; exact hp
      have hp1_eq := p1MovesBefore_succ_eq_self _ _ _ _ _ _ hnot_p1
      have hst' : (run (net G) b h P σ (t + 1)).state j₀.succ = .wrk j₀ (.phase2 r.1) := by
        rw [hst_j₀_eq, hwst]; rfl
      have hbd_at' : (run (net G) b h P σ (t + 1)).board (c.pos j₀.succ) j₀.succ =
          packWrk (getWDat (c.board (c.pos j₀.succ) j₀.succ)) (getWAck (c.board (c.pos j₀.succ) j₀.succ))
            (getTok (c.board (c.pos j₀.succ) j₀.succ)) (min r.2.1 (2 * (d + 1))) := by
        rw [hbd_j₀_at, hwst]; simp [wrkAct, viewOf, net, r]
      have hwd_same : ∀ x, getWDat ((run (net G) b h P σ (t + 1)).board x j₀.succ) = getWDat (c.board x j₀.succ) := by
        intro x; by_cases hx : x = c.pos j₀.succ
        · rw [hx, hbd_at', hwd_pack _ _ _ _ (getWDat_lt _) (getWAck_lt _) (getTok_lt _)]
        · rw [hbd_j₀_off x hx]
      have hwa_same : ∀ x, getWAck ((run (net G) b h P σ (t + 1)).board x j₀.succ) = getWAck (c.board x j₀.succ) := by
        intro x; by_cases hx : x = c.pos j₀.succ
        · rw [hx, hbd_at', hwa_pack _ _ _ _ (getWDat_lt _) (getWAck_lt _) (getTok_lt _)]
        · rw [hbd_j₀_off x hx]
      have htk_same : ∀ x, getTok ((run (net G) b h P σ (t + 1)).board x j₀.succ) = getTok (c.board x j₀.succ) := by
        intro x; by_cases hx : x = c.pos j₀.succ
        · rw [hx, hbd_at', htk_pack _ _ _ _ (getWDat_lt _) (getWAck_lt _) (getTok_lt _)]
        · rw [hbd_j₀_off x hx]
      refine teamInv_wrk_mk hinv j₀ (.phase2 r.1) hsec_st' hsec_pos' hsec_stat' hsec_bd'
        hst' hother_st hother_stat hother_pos hother_ent hother_bd hbd_j₀_lt
        (fun x hx => by rw [hwd_same x, hwa_same x]; exact hinv.hwrk_ch_off j₀ x hx)
        (tok_card_congr htk_same (hinv.hwrk_tok_card j₀))
        (fun hp => by cases hp)
        (fun _ => let ⟨t₀, ht₀, h1, h2, h3, h4⟩ := hinv.hwrk_p2 j₀ (by rw [hwst]; rfl)
          ⟨t₀, Nat.le_succ_of_le ht₀, h1, h2, h3, h4⟩) ?_ ?_ ?_
      · change WrkWalkInv G h b M hinv.emb j₀ (run (net G) b h P σ (t + 1)) (.phase2 r.1) _ _
        unfold WrkWalkInv; cases (run (net G) b h P σ (t + 1)).status j₀.succ
        · trivial
        · exact Or.inl rfl
        · exact Or.inl rfl
        · rfl
      · intro hover; have hh := (hinv.hhs hover j₀).1; rw [hwst] at hh; cases hh
      · change p1MovesBefore (net G) b h n σ (t + 1) + effCredit n _ (.phase2 r.1) _ ≤
          p1MovesBefore (net G) b h n σ t + effCredit n (c.status j₀.succ) (hinv.wst j₀) _
        rw [hp1_eq, hwst]; cases (run (net G) b h P σ (t + 1)).status j₀.succ <;> simp [effCredit, wrkCredit]
    | sendReq snd after =>
      have hpos_h : c.pos j₀.succ = h := by
        rw [hwst] at hwalk0; cases after <;> exact hwalk0.1
      have hlab0 : ∀ x, getLab (c.board x j₀.succ) = 0 := hinv.hwrk_lab_zero j₀ (by rw [hwst]; rfl)
      by_cases hover : getOver (c.board h 0) = true
      · -- Transition to `.phase2 .init` at `h`!
        have hst' : (run (net G) b h P σ (t + 1)).state j₀.succ = .wrk j₀ (.phase2 .init) := by
          rw [hst_j₀_eq, hwst]; simp [wrkAct, viewOf, hpos_h, hover]
        have hstat' : (run (net G) b h P σ (t + 1)).status j₀.succ = .here := by
          rw [hstat_j₀_eq, hwst]; simp [wrkAct, viewOf, hpos_h, hover, afterAct]
        have hbd_at' : (run (net G) b h P σ (t + 1)).board h j₀.succ =
            packWrk 0 0 (getTok (c.board h j₀.succ)) 0 := by
          rw [hbd_at_h hpos_h, hwst]; simp [wrkAct, viewOf, hpos_h, hover]
        have hnot_p1 : ¬ IsP1Move c (run (net G) b h P σ (t + 1)) (σ t).1 := by
          rw [hσ]; dsimp only; rintro ⟨⟨-, p, hp⟩, _⟩; rw [hstat'] at hp; cases hp
        have hp1_eq := p1MovesBefore_succ_eq_self _ _ _ _ _ _ hnot_p1
        have htk_same : ∀ x, getTok ((run (net G) b h P σ (t + 1)).board x j₀.succ) = getTok (c.board x j₀.succ) := by
          intro x; by_cases hx : x = h
          · rw [hx, hbd_at', htk_pack _ _ _ _ (by decide) (by decide) (getTok_lt _)]
          · rw [hbd_j₀_off x (by rw [hpos_h]; exact hx)]
        have hlb_zero' : ∀ x, getLab ((run (net G) b h P σ (t + 1)).board x j₀.succ) = 0 := by
          intro x; by_cases hx : x = h
          · rw [hx, hbd_at', hlb_pack _ _ _ _ (by decide) (by decide) (getTok_lt _)]
          · rw [hbd_j₀_off x (by rw [hpos_h]; exact hx)]; exact hlab0 x
        refine teamInv_wrk_mk hinv j₀ (.phase2 .init) hsec_st' hsec_pos' hsec_stat' hsec_bd'
          hst' hother_st hother_stat hother_pos hother_ent hother_bd hbd_j₀_lt
          (fun x hx => by rw [hbd_j₀_off x (by rw [hpos_h]; exact hx)]; exact hinv.hwrk_ch_off j₀ x hx)
          (tok_card_congr htk_same (hinv.hwrk_tok_card j₀))
          (fun hp => by cases hp)
          (fun _ => ⟨t + 1, le_refl _, by rw [hpos_j₀_eq, hpos_h], hstat', hst', hlb_zero'⟩)
          (by change WrkWalkInv G h b M hinv.emb j₀ (run (net G) b h P σ (t + 1)) (.phase2 .init) _ _; simp [WrkWalkInv, WrkWalkInvHere, hstat'])
          (fun hf => by rw [hover] at hf; cases hf)
          (by change p1MovesBefore (net G) b h n σ (t + 1) + effCredit n _ (.phase2 .init) _ ≤ p1MovesBefore (net G) b h n σ t + effCredit n (c.status j₀.succ) (hinv.wst j₀) (hinv.assigned j₀).isSome; rw [hp1_eq, hstat']; simp [effCredit, wrkCredit])
      · -- `getOver = false`: advance `sndStep` on `(wdat, sack)`
        have hoverf : getOver (c.board h 0) = false := Bool.eq_false_iff.mpr hover
        have hh0 := hinv.hhs hoverf j₀
        have hj₀_c1 : ∃ req,
            HsPhase (encReqBits D req) (getWDat (c.board h j₀.succ)) (getSAck (c.board h 0) j₀)
              (some snd) (secRcvOf j₀ hinv.secSt) ∧
            getSDat (c.board h 0) j₀ = 0 ∧ getWAck (c.board h j₀.succ) = 0 ∧
            secSndOf j₀ hinv.secSt = none ∧ secPend hinv.secSt j₀ = none ∧
            ReqCompat G b M hinv.emb (secLock hinv.secSt) j₀ (hinv.assigned j₀) req after := by
          rcases hh0.2 with h1 | h2 | h3 | h4
          · rcases h1 with ⟨_, req, after', sndOpt, hopt, hph, hsd, hwa, hsn, hpe, hrc⟩
            rcases hopt with ⟨snd', hw1, hs1⟩ | ⟨hw1, -⟩
            · rw [hwst] at hw1; cases hw1; subst hs1
              exact ⟨req, hph, hsd, hwa, hsn, hpe, hrc⟩
            · rw [hwst] at hw1; cases hw1
          · rcases h2 with ⟨_, _, _, hw1, _⟩; rw [hwst] at hw1; cases hw1
          · rcases h3 with ⟨_, _, _, _, hw1, _⟩; rw [hwst] at hw1; cases hw1
          · rcases h4 with ⟨_, _, _, _, _, _, _, hst_ne | ⟨hns, _⟩⟩
            · exact absurd hstat_j₀ hst_ne
            · exact absurd hwst (hns snd after)
        rcases hj₀_c1 with ⟨req, hph, hsd, hwa, hsn, hpe, hrc⟩
        have hstep_hs := hsPhase_snd_step hph
        rcases hsn_step : sndStep snd (getSAck (c.board h 0) j₀) with ⟨w', res⟩
        rw [hsn_step] at hstep_hs
        have hw'_lt : w' < 7 := by have := sndStep_lt snd (getSAck (c.board h 0) j₀); rw [hsn_step] at this; exact this
        have hbd_at' : (run (net G) b h P σ (t + 1)).board h j₀.succ =
            packWrk w' (getWAck (c.board h j₀.succ)) (getTok (c.board h j₀.succ)) 0 := by
          rw [hbd_at_h hpos_h, hwst]; simp only [wrkAct, viewOf, hpos_h, hoverf, Bool.false_eq_true, ↓reduceIte, hsn_step]
          cases res <;> simp
        have hstat' : (run (net G) b h P σ (t + 1)).status j₀.succ = .here := by
          rw [hstat_j₀_eq, hwst]; simp only [wrkAct, viewOf, hpos_h, hoverf, Bool.false_eq_true, ↓reduceIte, hsn_step]
          cases res <;> rfl
        have hnot_p1 : ¬ IsP1Move c (run (net G) b h P σ (t + 1)) (σ t).1 := by
          rw [hσ]; dsimp only; rintro ⟨⟨-, p, hp⟩, _⟩; rw [hstat'] at hp; cases hp
        have hp1_eq := p1MovesBefore_succ_eq_self _ _ _ _ _ _ hnot_p1
        have htk_same : ∀ x, getTok ((run (net G) b h P σ (t + 1)).board x j₀.succ) = getTok (c.board x j₀.succ) := by
          intro x; by_cases hx : x = h
          · rw [hx, hbd_at', htk_pack _ _ _ _ hw'_lt (getWAck_lt _) (getTok_lt _)]
          · rw [hbd_j₀_off x (by rw [hpos_h]; exact hx)]
        have hlb_zero' : ∀ x, getLab ((run (net G) b h P σ (t + 1)).board x j₀.succ) = 0 := by
          intro x; by_cases hx : x = h
          · rw [hx, hbd_at', hlb_pack _ _ _ _ hw'_lt (getWAck_lt _) (getTok_lt _)]
          · rw [hbd_j₀_off x (by rw [hpos_h]; exact hx)]; exact hlab0 x
        have hwd_at' : getWDat ((run (net G) b h P σ (t + 1)).board h j₀.succ) = w' := by
          rw [hbd_at', hwd_pack _ _ _ _ hw'_lt (getWAck_lt _) (getTok_lt _)]
        have hwa_at' : getWAck ((run (net G) b h P σ (t + 1)).board h j₀.succ) = 0 := by
          rw [hbd_at', hwa_pack _ _ _ _ hw'_lt (getWAck_lt _) (getTok_lt _), hwa]
        cases res with
        | inl snd' =>
          have hst' : (run (net G) b h P σ (t + 1)).state j₀.succ = .wrk j₀ (.sendReq snd' after) := by
            rw [hst_j₀_eq, hwst]; simp [wrkAct, viewOf, hpos_h, hoverf, hsn_step]
          refine teamInv_wrk_mk hinv j₀ (.sendReq snd' after) hsec_st' hsec_pos' hsec_stat' hsec_bd'
            hst' hother_st hother_stat hother_pos hother_ent hother_bd hbd_j₀_lt
            (fun x hx => by rw [hbd_j₀_off x (by rw [hpos_h]; exact hx)]; exact hinv.hwrk_ch_off j₀ x hx)
            (tok_card_congr htk_same (hinv.hwrk_tok_card j₀)) (fun _ => hlb_zero')
            (fun hp => by cases hp) ?_ ?_ ?_
          · change WrkWalkInv G h b M hinv.emb j₀ (run (net G) b h P σ (t + 1)) (.sendReq snd' after) _ _
            simp only [WrkWalkInv, hstat', hpos_j₀_eq]
            have hw' := wrkWalkInvHere_board_congr htk_same hwalk0
            rw [hwst] at hw'; cases after <;> exact hw'
          · intro _
            refine ⟨rfl, Or.inl ⟨hstat', req, after, some snd', Or.inl ⟨snd', rfl, rfl⟩, ?_,
              by rw [hsec_bd' h]; exact hsd, hwa_at', hsn, hpe, hrc⟩⟩
            rw [hwd_at', hsec_bd' h]; exact hstep_hs
          · change p1MovesBefore (net G) b h n σ (t + 1) + effCredit n _ (.sendReq snd' after) _ ≤ p1MovesBefore (net G) b h n σ t + effCredit n (c.status j₀.succ) (hinv.wst j₀) (hinv.assigned j₀).isSome
            rw [hp1_eq, hstat', hstat_j₀, hwst]; cases after <;> simp [effCredit, wrkCredit]
        | inr u0 =>
          rcases hstep_hs with ⟨hw'0, hph'⟩
          subst hw'0
          have hsec_cl : secRcvOf j₀ hinv.secSt = some (.closing (encReqBits D req)) :=
            hsPhase_none_snd hph'
          have hst' : (run (net G) b h P σ (t + 1)).state j₀.succ =
              .wrk j₀ (.recvRep (.recving [] false) after) := by
            rw [hst_j₀_eq, hwst]; simp [wrkAct, viewOf, hpos_h, hoverf, hsn_step]
          refine teamInv_wrk_mk hinv j₀ (.recvRep (.recving [] false) after) hsec_st' hsec_pos' hsec_stat' hsec_bd'
            hst' hother_st hother_stat hother_pos hother_ent hother_bd hbd_j₀_lt
            (fun x hx => by rw [hbd_j₀_off x (by rw [hpos_h]; exact hx)]; exact hinv.hwrk_ch_off j₀ x hx)
            (tok_card_congr htk_same (hinv.hwrk_tok_card j₀)) (fun _ => hlb_zero')
            (fun hp => by cases hp) ?_ ?_ ?_
          · change WrkWalkInv G h b M hinv.emb j₀ (run (net G) b h P σ (t + 1)) (.recvRep (.recving [] false) after) _ _
            simp only [WrkWalkInv, hstat', hpos_j₀_eq]
            have hw' := wrkWalkInvHere_board_congr htk_same hwalk0
            rw [hwst] at hw'
            cases after with
            | wantTry => exact ⟨hw'.1, hw'.2.2.1, hw'.2.2.2⟩
            | wantLock u p q dg pa ba => exact ⟨hw'.1, hw'.2.1, hw'.2.2.2⟩
            | wantAck => exact hw'
          · intro _
            refine ⟨rfl, Or.inl ⟨hstat', req, after, none, Or.inr ⟨rfl, rfl, hsec_cl⟩, ?_,
              by rw [hsec_bd' h]; exact hsd, hwa_at', hsn, hpe, hrc⟩⟩
            rw [hwd_at', hsec_bd' h]; exact hph'
          · change p1MovesBefore (net G) b h n σ (t + 1) + effCredit n _ (.recvRep (.recving [] false) after) _ ≤ p1MovesBefore (net G) b h n σ t + effCredit n (c.status j₀.succ) (hinv.wst j₀) (hinv.assigned j₀).isSome
            rw [hp1_eq, hstat', hstat_j₀, hwst]
            cases after with
            | wantTry =>
              have has0 : hinv.assigned j₀ = none := by rw [hwst] at hwalk0; exact hwalk0.2.1
              simp [effCredit, wrkCredit, has0]
            | wantLock _ _ _ _ _ _ => simp [effCredit, wrkCredit]
            | wantAck => simp [effCredit, wrkCredit]
    | recvRep rcv after =>
      have hpos_h : c.pos j₀.succ = h := by
        rw [hwst] at hwalk0; cases after <;> exact hwalk0.1
      have hlab0 : ∀ x, getLab (c.board x j₀.succ) = 0 := hinv.hwrk_lab_zero j₀ (by rw [hwst]; rfl)
      by_cases hover : getOver (c.board h 0) = true
      · -- Transition to `.phase2 .init` at `h`!
        have hst' : (run (net G) b h P σ (t + 1)).state j₀.succ = .wrk j₀ (.phase2 .init) := by
          rw [hst_j₀_eq, hwst]; simp [wrkAct, viewOf, hpos_h, hover]
        have hstat' : (run (net G) b h P σ (t + 1)).status j₀.succ = .here := by
          rw [hstat_j₀_eq, hwst]; simp [wrkAct, viewOf, hpos_h, hover, afterAct]
        have hbd_at' : (run (net G) b h P σ (t + 1)).board h j₀.succ =
            packWrk 0 0 (getTok (c.board h j₀.succ)) 0 := by
          rw [hbd_at_h hpos_h, hwst]; simp [wrkAct, viewOf, hpos_h, hover]
        have hnot_p1 : ¬ IsP1Move c (run (net G) b h P σ (t + 1)) (σ t).1 := by
          rw [hσ]; dsimp only; rintro ⟨⟨-, p, hp⟩, _⟩; rw [hstat'] at hp; cases hp
        have hp1_eq := p1MovesBefore_succ_eq_self _ _ _ _ _ _ hnot_p1
        have htk_same : ∀ x, getTok ((run (net G) b h P σ (t + 1)).board x j₀.succ) = getTok (c.board x j₀.succ) := by
          intro x; by_cases hx : x = h
          · rw [hx, hbd_at', htk_pack _ _ _ _ (by decide) (by decide) (getTok_lt _)]
          · rw [hbd_j₀_off x (by rw [hpos_h]; exact hx)]
        have hlb_zero' : ∀ x, getLab ((run (net G) b h P σ (t + 1)).board x j₀.succ) = 0 := by
          intro x; by_cases hx : x = h
          · rw [hx, hbd_at', hlb_pack _ _ _ _ (by decide) (by decide) (getTok_lt _)]
          · rw [hbd_j₀_off x (by rw [hpos_h]; exact hx)]; exact hlab0 x
        refine teamInv_wrk_mk hinv j₀ (.phase2 .init) hsec_st' hsec_pos' hsec_stat' hsec_bd'
          hst' hother_st hother_stat hother_pos hother_ent hother_bd hbd_j₀_lt
          (fun x hx => by rw [hbd_j₀_off x (by rw [hpos_h]; exact hx)]; exact hinv.hwrk_ch_off j₀ x hx)
          (tok_card_congr htk_same (hinv.hwrk_tok_card j₀))
          (fun hp => by cases hp)
          (fun _ => ⟨t + 1, le_refl _, by rw [hpos_j₀_eq, hpos_h], hstat', hst', hlb_zero'⟩)
          (by change WrkWalkInv G h b M hinv.emb j₀ (run (net G) b h P σ (t + 1)) (.phase2 .init) _ _; simp [WrkWalkInv, WrkWalkInvHere, hstat'])
          (fun hf => by rw [hover] at hf; cases hf)
          (by change p1MovesBefore (net G) b h n σ (t + 1) + effCredit n _ (.phase2 .init) _ ≤ p1MovesBefore (net G) b h n σ t + effCredit n (c.status j₀.succ) (hinv.wst j₀) (hinv.assigned j₀).isSome; rw [hp1_eq, hstat']; simp [effCredit, wrkCredit])
      · -- `getOver = false`: either waiting (Case 1 / Case 2: `rcvStep (.recving [] false) 0 = (0, .inl ...)`) or receiving reply (Case 3)
        have hoverf : getOver (c.board h 0) = false := Bool.eq_false_iff.mpr hover
        have hh0 := hinv.hhs hoverf j₀
        rcases hh0.2 with h1 | h2 | h3 | h4
        · -- Case 1 (sender finished, secretary still closing): `rcv = .recving [] false`, `sdat = 0`, `wack = 0` -> no-op on state & channel values!
          rcases h1 with ⟨_, req, after', sndOpt, hopt, hph, hsd, hwa, hsn, hpe, hrc⟩
          have hrcv_eq : rcv = .recving [] false ∧ after = after' ∧ sndOpt = none ∧
              secRcvOf j₀ hinv.secSt = some (.closing (encReqBits D req)) := by
            rcases hopt with ⟨_, hw1, _⟩ | ⟨hw1, hs1, hcl⟩
            · rw [hwst] at hw1; cases hw1
            · rw [hwst] at hw1; cases hw1; exact ⟨rfl, rfl, hs1, hcl⟩
          rcases hrcv_eq with ⟨rfl, haf, rfl, hcl⟩
          subst haf
          have hstep0 : rcvStep (.recving [] false) (getSDat (c.board h 0) j₀) = (0, .inl (.recving [] false)) := by
            rw [hsd]; rfl
          have hst' : (run (net G) b h P σ (t + 1)).state j₀.succ = .wrk j₀ (.recvRep (.recving [] false) after) := by
            rw [hst_j₀_eq, hwst]; simp [wrkAct, viewOf, hpos_h, hoverf, hstep0]
          have hstat' : (run (net G) b h P σ (t + 1)).status j₀.succ = .here := by
            rw [hstat_j₀_eq, hwst]; simp [wrkAct, viewOf, hpos_h, hoverf, hstep0, afterAct]
          have hbd_at' : (run (net G) b h P σ (t + 1)).board h j₀.succ =
              packWrk (getWDat (c.board h j₀.succ)) 0 (getTok (c.board h j₀.succ)) 0 := by
            rw [hbd_at_h hpos_h, hwst]; simp [wrkAct, viewOf, hpos_h, hoverf, hstep0]
          have hnot_p1 : ¬ IsP1Move c (run (net G) b h P σ (t + 1)) (σ t).1 := by
            rw [hσ]; dsimp only; rintro ⟨⟨-, p, hp⟩, _⟩; rw [hstat'] at hp; cases hp
          have hp1_eq := p1MovesBefore_succ_eq_self _ _ _ _ _ _ hnot_p1
          have htk_same : ∀ x, getTok ((run (net G) b h P σ (t + 1)).board x j₀.succ) = getTok (c.board x j₀.succ) := by
            intro x; by_cases hx : x = h
            · rw [hx, hbd_at', htk_pack _ _ _ _ (getWDat_lt _) (by decide) (getTok_lt _)]
            · rw [hbd_j₀_off x (by rw [hpos_h]; exact hx)]
          have hlb_zero' : ∀ x, getLab ((run (net G) b h P σ (t + 1)).board x j₀.succ) = 0 := by
            intro x; by_cases hx : x = h
            · rw [hx, hbd_at', hlb_pack _ _ _ _ (getWDat_lt _) (by decide) (getTok_lt _)]
            · rw [hbd_j₀_off x (by rw [hpos_h]; exact hx)]; exact hlab0 x
          refine teamInv_wrk_mk hinv j₀ (.recvRep (.recving [] false) after) hsec_st' hsec_pos' hsec_stat' hsec_bd'
            hst' hother_st hother_stat hother_pos hother_ent hother_bd hbd_j₀_lt
            (fun x hx => by rw [hbd_j₀_off x (by rw [hpos_h]; exact hx)]; exact hinv.hwrk_ch_off j₀ x hx)
            (tok_card_congr htk_same (hinv.hwrk_tok_card j₀)) (fun _ => hlb_zero')
            (fun hp => by cases hp)
            (by
              change WrkWalkInv G h b M hinv.emb j₀ (run (net G) b h P σ (t + 1)) (.recvRep (.recving [] false) after) _ _
              simp only [WrkWalkInv, hstat', hpos_j₀_eq, hent_j₀_eq]; rw [← hwst]
              exact wrkWalkInvHere_board_congr htk_same hwalk0)
            (fun _ => by
              refine ⟨rfl, Or.inl ⟨hstat', req, after, none, Or.inr ⟨rfl, rfl, hcl⟩, ?_,
                by rw [hsec_bd' h]; exact hsd,
                by rw [hbd_at', hwa_pack _ _ _ _ (getWDat_lt _) (by decide) (getTok_lt _)], hsn, hpe, hrc⟩⟩
              rw [hbd_at', hwd_pack _ _ _ _ (getWDat_lt _) (by decide) (getTok_lt _), hsec_bd' h]; exact hph)
            (by change p1MovesBefore (net G) b h n σ (t + 1) + effCredit n _ _ _ ≤ p1MovesBefore (net G) b h n σ t + effCredit n (c.status j₀.succ) (hinv.wst j₀) (hinv.assigned j₀).isSome; rw [hp1_eq, hstat', hstat_j₀, hwst])
        · -- Case 2 (pending in `pend`): `rcv = .recving [] false`, `sdat = 0`, `wack = 0` -> no-op!
          rcases h2 with ⟨_, req, after', hw1, hpe, hrc, hsn, hwd, hsa, hsd, hwa, hcomp⟩
          rw [hwst] at hw1; cases hw1
          have hstep0 : rcvStep (.recving [] false) (getSDat (c.board h 0) j₀) = (0, .inl (.recving [] false)) := by
            rw [hsd]; rfl
          have hst' : (run (net G) b h P σ (t + 1)).state j₀.succ = .wrk j₀ (.recvRep (.recving [] false) after) := by
            rw [hst_j₀_eq, hwst]; simp [wrkAct, viewOf, hpos_h, hoverf, hstep0]
          have hstat' : (run (net G) b h P σ (t + 1)).status j₀.succ = .here := by
            rw [hstat_j₀_eq, hwst]; simp [wrkAct, viewOf, hpos_h, hoverf, hstep0, afterAct]
          have hbd_at' : (run (net G) b h P σ (t + 1)).board h j₀.succ =
              packWrk (getWDat (c.board h j₀.succ)) 0 (getTok (c.board h j₀.succ)) 0 := by
            rw [hbd_at_h hpos_h, hwst]; simp [wrkAct, viewOf, hpos_h, hoverf, hstep0]
          have hnot_p1 : ¬ IsP1Move c (run (net G) b h P σ (t + 1)) (σ t).1 := by
            rw [hσ]; dsimp only; rintro ⟨⟨-, p, hp⟩, _⟩; rw [hstat'] at hp; cases hp
          have hp1_eq := p1MovesBefore_succ_eq_self _ _ _ _ _ _ hnot_p1
          have htk_same : ∀ x, getTok ((run (net G) b h P σ (t + 1)).board x j₀.succ) = getTok (c.board x j₀.succ) := by
            intro x; by_cases hx : x = h
            · rw [hx, hbd_at', htk_pack _ _ _ _ (getWDat_lt _) (by decide) (getTok_lt _)]
            · rw [hbd_j₀_off x (by rw [hpos_h]; exact hx)]
          have hlb_zero' : ∀ x, getLab ((run (net G) b h P σ (t + 1)).board x j₀.succ) = 0 := by
            intro x; by_cases hx : x = h
            · rw [hx, hbd_at', hlb_pack _ _ _ _ (getWDat_lt _) (by decide) (getTok_lt _)]
            · rw [hbd_j₀_off x (by rw [hpos_h]; exact hx)]; exact hlab0 x
          refine teamInv_wrk_mk hinv j₀ (.recvRep (.recving [] false) after) hsec_st' hsec_pos' hsec_stat' hsec_bd'
            hst' hother_st hother_stat hother_pos hother_ent hother_bd hbd_j₀_lt
            (fun x hx => by rw [hbd_j₀_off x (by rw [hpos_h]; exact hx)]; exact hinv.hwrk_ch_off j₀ x hx)
            (tok_card_congr htk_same (hinv.hwrk_tok_card j₀)) (fun _ => hlb_zero')
            (fun hp => by cases hp)
            (by
              change WrkWalkInv G h b M hinv.emb j₀ (run (net G) b h P σ (t + 1)) (.recvRep (.recving [] false) after) _ _
              simp only [WrkWalkInv, hstat', hpos_j₀_eq, hent_j₀_eq]; rw [← hwst]
              exact wrkWalkInvHere_board_congr htk_same hwalk0)
            (fun _ => ⟨rfl, Or.inr (Or.inl ⟨hstat', req, after, rfl, hpe, hrc, hsn,
              by rw [hbd_at', hwd_pack _ _ _ _ (getWDat_lt _) (by decide) (getTok_lt _)]; exact hwd,
              by rw [hsec_bd' h]; exact hsa, by rw [hsec_bd' h]; exact hsd,
              by rw [hbd_at', hwa_pack _ _ _ _ (getWDat_lt _) (by decide) (getTok_lt _)], hcomp⟩)⟩)
            (by change p1MovesBefore (net G) b h n σ (t + 1) + effCredit n _ _ _ ≤ p1MovesBefore (net G) b h n σ t + effCredit n (c.status j₀.succ) (hinv.wst j₀) (hinv.assigned j₀).isSome; rw [hp1_eq, hstat', hstat_j₀, hwst])
        · -- Case 3 (receiving reply): advance `rcvStep` via `hsPhase_rcv_step`!
          rcases h3 with ⟨_, rep, after', rcv', hw1, hpe, hrc, hwd, hsa, hph, hcomp⟩
          rw [hwst] at hw1; cases hw1
          have hstep_hs := hsPhase_rcv_step hph
          rcases hrc_step : rcvStep rcv (getSDat (c.board h 0) j₀) with ⟨a', res⟩
          rw [hrc_step] at hstep_hs
          have ha'_lt : a' < 3 := by have := rcvStep_lt rcv (getSDat (c.board h 0) j₀); rw [hrc_step] at this; exact this
          have hbd_at' : (run (net G) b h P σ (t + 1)).board h j₀.succ =
              packWrk (getWDat (c.board h j₀.succ)) a' (getTok (c.board h j₀.succ)) 0 := by
            rw [hbd_at_h hpos_h, hwst]; simp only [wrkAct, viewOf, hpos_h, hoverf, Bool.false_eq_true, ↓reduceIte, hrc_step]
            cases res with
            | inl _ => simp
            | inr bs => dsimp only; generalize decRepBits D bs = rr; cases after <;> cases rr <;> simp
          have hstat' : (run (net G) b h P σ (t + 1)).status j₀.succ = .here := by
            rw [hstat_j₀_eq, hwst]; simp only [wrkAct, viewOf, hpos_h, hoverf, Bool.false_eq_true, ↓reduceIte, hrc_step]
            cases res with
            | inl _ => rfl
            | inr bs => dsimp only; generalize decRepBits D bs = rr; cases after <;> cases rr <;> rfl
          have hnot_p1 : ¬ IsP1Move c (run (net G) b h P σ (t + 1)) (σ t).1 := by
            rw [hσ]; dsimp only; rintro ⟨⟨-, p, hp⟩, _⟩; rw [hstat'] at hp; cases hp
          have hp1_eq := p1MovesBefore_succ_eq_self _ _ _ _ _ _ hnot_p1
          have htk_same : ∀ x, getTok ((run (net G) b h P σ (t + 1)).board x j₀.succ) = getTok (c.board x j₀.succ) := by
            intro x; by_cases hx : x = h
            · rw [hx, hbd_at', htk_pack _ _ _ _ (getWDat_lt _) ha'_lt (getTok_lt _)]
            · rw [hbd_j₀_off x (by rw [hpos_h]; exact hx)]
          have hlb_zero' : ∀ x, getLab ((run (net G) b h P σ (t + 1)).board x j₀.succ) = 0 := by
            intro x; by_cases hx : x = h
            · rw [hx, hbd_at', hlb_pack _ _ _ _ (getWDat_lt _) ha'_lt (getTok_lt _)]
            · rw [hbd_j₀_off x (by rw [hpos_h]; exact hx)]; exact hlab0 x
          have hwd_at' : getWDat ((run (net G) b h P σ (t + 1)).board h j₀.succ) = 0 := by
            rw [hbd_at', hwd_pack _ _ _ _ (getWDat_lt _) ha'_lt (getTok_lt _), hwd]
          have hwa_at' : getWAck ((run (net G) b h P σ (t + 1)).board h j₀.succ) = a' := by
            rw [hbd_at', hwa_pack _ _ _ _ (getWDat_lt _) ha'_lt (getTok_lt _)]
          cases res with
          | inl rcv'' =>
            have hst' : (run (net G) b h P σ (t + 1)).state j₀.succ = .wrk j₀ (.recvRep rcv'' after) := by
              rw [hst_j₀_eq, hwst]; simp [wrkAct, viewOf, hpos_h, hoverf, hrc_step]
            refine teamInv_wrk_mk hinv j₀ (.recvRep rcv'' after) hsec_st' hsec_pos' hsec_stat' hsec_bd'
              hst' hother_st hother_stat hother_pos hother_ent hother_bd hbd_j₀_lt
              (fun x hx => by rw [hbd_j₀_off x (by rw [hpos_h]; exact hx)]; exact hinv.hwrk_ch_off j₀ x hx)
              (tok_card_congr htk_same (hinv.hwrk_tok_card j₀)) (fun _ => hlb_zero')
              (fun hp => by cases hp)
              (by
                change WrkWalkInv G h b M hinv.emb j₀ (run (net G) b h P σ (t + 1)) (.recvRep rcv'' after) _ _
                simp only [WrkWalkInv, hstat', hpos_j₀_eq]
                have hw' := wrkWalkInvHere_board_congr htk_same hwalk0
                rw [hwst] at hw'; cases after <;> exact hw')
              (fun _ => ⟨rfl, Or.inr (Or.inr (Or.inl ⟨hstat', rep, after, rcv'', rfl, hpe, hrc, hwd_at',
                by rw [hsec_bd' h]; exact hsa, by rw [hsec_bd' h, hwa_at']; exact hstep_hs, hcomp⟩))⟩)
              (by change p1MovesBefore (net G) b h n σ (t + 1) + effCredit n _ _ _ ≤ p1MovesBefore (net G) b h n σ t + effCredit n (c.status j₀.succ) (hinv.wst j₀) (hinv.assigned j₀).isSome; rw [hp1_eq, hstat', hstat_j₀, hwst]; cases after <;> simp [effCredit, wrkCredit])
          | inr bs =>
            rcases hstep_hs with ⟨ha'0, hsd0, hsn0, hbs_eq⟩
            subst ha'0; subst hbs_eq
            have hdec : decRepBits D (encRepBits D rep) = rep := decRepBits_encRepBits D rep
            rcases hcomp with ⟨u, p, pa, ba, rfl, rfl, hasgn, hlk_ne, htv⟩ |
                ⟨u, p, q, dg, pa, ba, tour, rfl, rfl, hasgn, hlk_eq, htv_tour, hlen_tour, Hvis⟩ |
                ⟨rfl, rfl, hasgn, hlk_ne⟩
            · -- `tryPort u p pa ba` → `goOut u p pa ba pa`
              have hst' : (run (net G) b h P σ (t + 1)).state j₀.succ = .wrk j₀ (.goOut u p pa ba pa) := by
                rw [hst_j₀_eq, hwst]; simp [wrkAct, viewOf, hpos_h, hoverf, hrc_step, hdec]
              refine teamInv_wrk_mk hinv j₀ (.goOut u p pa ba pa) hsec_st' hsec_pos' hsec_stat' hsec_bd'
                hst' hother_st hother_stat hother_pos hother_ent hother_bd hbd_j₀_lt
                (fun x hx => by rw [hbd_j₀_off x (by rw [hpos_h]; exact hx)]; exact hinv.hwrk_ch_off j₀ x hx)
                (tok_card_congr htk_same (hinv.hwrk_tok_card j₀)) (fun _ => hlb_zero')
                (fun hp => by cases hp) ?_ ?_ ?_
              · change WrkWalkInv G h b M hinv.emb j₀ (run (net G) b h P σ (t + 1)) (.goOut u p pa ba pa) _ _
                simp only [WrkWalkInv, WrkWalkInvHere, hstat', hpos_j₀_eq, hpos_h]
                rw [hwst] at hwalk0
                exact ⟨hasgn, hlk_ne, htv, htv.2.2.2.2.1, fun x => by rw [htk_same x]; exact hwalk0.2.2 x⟩
              · intro _
                exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨hrc, hsn0, hpe, hwd_at', by rw [hsec_bd' h]; exact hsa,
                  by rw [hsec_bd' h]; exact hsd0, hwa_at', Or.inr ⟨fun _ _ hc => (by cases hc), fun _ _ hc => (by cases hc)⟩⟩))⟩
              · change p1MovesBefore (net G) b h n σ (t + 1) + effCredit n _ (.goOut u p pa ba pa) _ ≤ p1MovesBefore (net G) b h n σ t + effCredit n (c.status j₀.succ) (hinv.wst j₀) (hinv.assigned j₀).isSome
                rw [hp1_eq, hstat', hstat_j₀, hwst, hasgn]
                simp only [effCredit, wrkCredit, Option.isSome_some, ↓reduceIte]
                have hsz_le := mapCorrect_sz_le hinv.hmap
                have hu := htv.1; have hpa := htv.2.2.1; have hba := htv.2.2.2.1
                clear * - hsz_le hu hpa hba; omega
            · -- `tourMap tour` → `doTour u p q dg pa ba 0 tour none`
              have hst' : (run (net G) b h P σ (t + 1)).state j₀.succ =
                  .wrk j₀ (.doTour u p q dg pa ba 0 tour none) := by
                rw [hst_j₀_eq, hwst]; simp [wrkAct, viewOf, hpos_h, hoverf, hrc_step, hdec]
              refine teamInv_wrk_mk hinv j₀ (.doTour u p q dg pa ba 0 tour none) hsec_st' hsec_pos' hsec_stat' hsec_bd'
                hst' hother_st hother_stat hother_pos hother_ent hother_bd hbd_j₀_lt
                (fun x hx => by rw [hbd_j₀_off x (by rw [hpos_h]; exact hx)]; exact hinv.hwrk_ch_off j₀ x hx)
                (tok_card_congr htk_same (hinv.hwrk_tok_card j₀)) (fun _ => hlb_zero')
                (fun hp => by cases hp) ?_ ?_ ?_
              · change WrkWalkInv G h b M hinv.emb j₀ (run (net G) b h P σ (t + 1)) (.doTour u p q dg pa ba 0 tour none) _ _
                simp only [WrkWalkInv, WrkWalkInvHere, hstat', hpos_j₀_eq, hpos_h]
                rw [hwst] at hwalk0
                rcases hwalk0 with ⟨-, -, htv, hnb, hq, hdg, htok⟩
                exact ⟨hasgn, hlk_eq, htv, hnb, hq, hdg, hinv.hmap.sz_pos, hinv.hmap.emb_zero.symm, htv_tour,
                  fun w hw _ => Or.inr (Hvis w hw), fun _ hc => (by cases hc), fun x => by rw [htk_same x]; exact htok x⟩
              · intro _
                exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨hrc, hsn0, hpe, hwd_at', by rw [hsec_bd' h]; exact hsa,
                  by rw [hsec_bd' h]; exact hsd0, hwa_at', Or.inr ⟨fun _ _ hc => (by cases hc), fun _ _ hc => (by cases hc)⟩⟩))⟩
              · change p1MovesBefore (net G) b h n σ (t + 1) + effCredit n _ (.doTour u p q dg pa ba 0 tour none) _ ≤ p1MovesBefore (net G) b h n σ t + effCredit n (c.status j₀.succ) (hinv.wst j₀) (hinv.assigned j₀).isSome
                rw [hp1_eq, hstat', hstat_j₀, hwst]
                simp only [effCredit, wrkCredit]
                clear * - hlen_tour; omega
            · -- `ack` → `sendReq ⟨encReqBits D .idle, false⟩ .wantTry`
              have hst' : (run (net G) b h P σ (t + 1)).state j₀.succ =
                  .wrk j₀ (.sendReq ⟨encReqBits D .idle, false⟩ .wantTry) := by
                rw [hst_j₀_eq, hwst]; simp [wrkAct, viewOf, hpos_h, hoverf, hrc_step, hdec]
              refine teamInv_wrk_mk hinv j₀ (.sendReq ⟨encReqBits D .idle, false⟩ .wantTry) hsec_st' hsec_pos' hsec_stat' hsec_bd'
                hst' hother_st hother_stat hother_pos hother_ent hother_bd hbd_j₀_lt
                (fun x hx => by rw [hbd_j₀_off x (by rw [hpos_h]; exact hx)]; exact hinv.hwrk_ch_off j₀ x hx)
                (tok_card_congr htk_same (hinv.hwrk_tok_card j₀)) (fun _ => hlb_zero')
                (fun hp => by cases hp) ?_ ?_ ?_
              · change WrkWalkInv G h b M hinv.emb j₀ (run (net G) b h P σ (t + 1)) (.sendReq _ .wantTry) _ _
                simp only [WrkWalkInv, WrkWalkInvHere, hstat', hpos_j₀_eq, hpos_h]
                rw [hwst] at hwalk0
                exact ⟨trivial, hasgn, hlk_ne, fun x => by rw [htk_same x]; exact hwalk0.2 x⟩
              · intro _
                refine ⟨rfl, Or.inl ⟨hstat', .idle, .wantTry, some ⟨encReqBits D .idle, false⟩,
                  Or.inl ⟨_, rfl, rfl⟩, ?_, by rw [hsec_bd' h]; exact hsd0, hwa_at', hsn0, hpe,
                  Or.inl ⟨rfl, rfl, hasgn, hlk_ne⟩⟩⟩
                rw [hwd_at', hsec_bd' h, hsa, hrc]; exact HsPhase.idle
              · change p1MovesBefore (net G) b h n σ (t + 1) + effCredit n _ (.sendReq _ .wantTry) _ ≤ p1MovesBefore (net G) b h n σ t + effCredit n (c.status j₀.succ) (hinv.wst j₀) (hinv.assigned j₀).isSome
                rw [hp1_eq, hstat', hstat_j₀, hwst]; simp [effCredit, wrkCredit]
        · -- Case 4 impossible for `recvRep`
          rcases h4 with ⟨_, _, _, _, _, _, _, hne | ⟨_, hnr⟩⟩
          · exact absurd hstat_j₀ hne
          · exact absurd hwst (hnr rcv after)
    | goOut u p pa ba rem =>
      rw [hwst] at hwalk0
      rcases hwalk0 with ⟨hasgn, hlk_ne, htv, hwv, htok⟩
      have hlab0 : ∀ x, getLab (c.board x j₀.succ) = 0 := hinv.hwrk_lab_zero j₀ (by rw [hwst]; rfl)
      have hbd_at' : (run (net G) b h P σ (t + 1)).board (c.pos j₀.succ) j₀.succ =
          packWrk (getWDat (c.board (c.pos j₀.succ) j₀.succ)) (getWAck (c.board (c.pos j₀.succ) j₀.succ))
            (getTok (c.board (c.pos j₀.succ) j₀.succ)) 0 := by
        rw [hbd_j₀_at, hwst]; cases rem <;> simp [wrkAct, viewOf, hlab0]
      have hwd_same : ∀ x, getWDat ((run (net G) b h P σ (t + 1)).board x j₀.succ) = getWDat (c.board x j₀.succ) := by
        intro x; by_cases hx : x = c.pos j₀.succ
        · rw [hx, hbd_at', hwd_pack _ _ _ _ (getWDat_lt _) (getWAck_lt _) (getTok_lt _)]
        · rw [hbd_j₀_off x hx]
      have hwa_same : ∀ x, getWAck ((run (net G) b h P σ (t + 1)).board x j₀.succ) = getWAck (c.board x j₀.succ) := by
        intro x; by_cases hx : x = c.pos j₀.succ
        · rw [hx, hbd_at', hwa_pack _ _ _ _ (getWDat_lt _) (getWAck_lt _) (getTok_lt _)]
        · rw [hbd_j₀_off x hx]
      have htk_same : ∀ x, getTok ((run (net G) b h P σ (t + 1)).board x j₀.succ) = getTok (c.board x j₀.succ) := by
        intro x; by_cases hx : x = c.pos j₀.succ
        · rw [hx, hbd_at', htk_pack _ _ _ _ (getWDat_lt _) (getWAck_lt _) (getTok_lt _)]
        · rw [hbd_j₀_off x hx]
      have hlb_zero' : ∀ x, getLab ((run (net G) b h P σ (t + 1)).board x j₀.succ) = 0 := by
        intro x; by_cases hx : x = c.pos j₀.succ
        · rw [hx, hbd_at', hlb_pack _ _ _ _ (getWDat_lt _) (getWAck_lt _) (getTok_lt _)]
        · rw [hbd_j₀_off x hx]; exact hlab0 x
      cases rem with
      | cons r rs =>
        rcases hwv with ⟨-, hr_lt, hwv_rest⟩
        have hst' : (run (net G) b h P σ (t + 1)).state j₀.succ = .wrk j₀ (.goOut u p pa ba rs) := by
          rw [hst_j₀_eq, hwst]; rfl
        have hstat' : (run (net G) b h P σ (t + 1)).status j₀.succ = .transit r := by
          rw [hstat_j₀_eq, hwst]; simp [wrkAct, afterAct, net, hr_lt]
        have hp1_eq : p1MovesBefore (net G) b h n σ (t + 1) = p1MovesBefore (net G) b h n σ t + 1 :=
          p1MovesBefore_succ_eq_add_one _ _ _ _ _ _ ⟨⟨by rw [hσ]; exact hstat_j₀, r, by rw [hσ]; exact hstat'⟩, by rw [hσ]; dsimp only; rw [hinv.hwrk_st j₀, hwst]; trivial⟩
        refine teamInv_wrk_mk hinv j₀ (.goOut u p pa ba rs) hsec_st' hsec_pos' hsec_stat' hsec_bd'
          hst' hother_st hother_stat hother_pos hother_ent hother_bd hbd_j₀_lt
          (fun x hx => by rw [hwd_same x, hwa_same x]; exact hinv.hwrk_ch_off j₀ x hx)
          (tok_card_congr htk_same (hinv.hwrk_tok_card j₀)) (fun _ => hlb_zero')
          (fun hp => by cases hp) ?_ ?_ ?_
        · change WrkWalkInv G h b M hinv.emb j₀ (run (net G) b h P σ (t + 1)) (.goOut u p pa ba rs) _ _
          simp only [WrkWalkInv, hstat', hpos_j₀_eq]
          have hnb : G.nbr (c.pos j₀.succ) r ≠ b := by cases rs with | nil => exact hwv_rest.2 | cons _ _ => exact hwv_rest.1
          exact Or.inr ⟨hr_lt, fun _ _ hc => (by cases hc), fun _ _ hc => (by cases hc),
            Or.inr ⟨hnb, hasgn, hlk_ne, htv, hwv_rest, fun x => by rw [htk_same x]; exact htok x⟩⟩
        · intro hover; have hh0 := hinv.hhs hover j₀
          rcases hh0.2 with h1 | h2 | h3 | h4
          · rcases h1 with ⟨_, _, _, _, ⟨_, hw1, _⟩ | ⟨hw1, _⟩, _⟩ <;> rw [hwst] at hw1 <;> cases hw1
          · rcases h2 with ⟨_, _, _, hw1, _⟩; rw [hwst] at hw1; cases hw1
          · rcases h3 with ⟨_, _, _, _, hw1, _⟩; rw [hwst] at hw1; cases hw1
          · exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨h4.1, h4.2.1, h4.2.2.1, by rw [hwd_same h]; exact h4.2.2.2.1,
              by rw [hsec_bd' h]; exact h4.2.2.2.2.1, by rw [hsec_bd' h]; exact h4.2.2.2.2.2.1,
              by rw [hwa_same h]; exact h4.2.2.2.2.2.2.1, Or.inr ⟨fun _ _ hc => (by cases hc), fun _ _ hc => (by cases hc)⟩⟩))⟩
        · change p1MovesBefore (net G) b h n σ (t + 1) + effCredit n _ (.goOut u p pa ba rs) _ ≤ p1MovesBefore (net G) b h n σ t + effCredit n (c.status j₀.succ) (hinv.wst j₀) (hinv.assigned j₀).isSome
          rw [hp1_eq, hstat', hstat_j₀, hwst]; simp [effCredit, wrkCredit]; omega
      | nil =>
        rcases hwv with ⟨hpos_u, -⟩
        have hp_lt : p.val < G.degree (c.pos j₀.succ) := by rw [hpos_u]; exact htv.2.1
        have hst' : (run (net G) b h P σ (t + 1)).state j₀.succ = .wrk j₀ (.atTarget u p pa ba) := by
          rw [hst_j₀_eq, hwst]; rfl
        have hstat' : (run (net G) b h P σ (t + 1)).status j₀.succ = .transit p := by
          rw [hstat_j₀_eq, hwst]; simp [wrkAct, afterAct, net, hp_lt]
        have hp1_eq : p1MovesBefore (net G) b h n σ (t + 1) = p1MovesBefore (net G) b h n σ t + 1 :=
          p1MovesBefore_succ_eq_add_one _ _ _ _ _ _ ⟨⟨by rw [hσ]; exact hstat_j₀, p, by rw [hσ]; exact hstat'⟩, by rw [hσ]; dsimp only; rw [hinv.hwrk_st j₀, hwst]; trivial⟩
        refine teamInv_wrk_mk hinv j₀ (.atTarget u p pa ba) hsec_st' hsec_pos' hsec_stat' hsec_bd'
          hst' hother_st hother_stat hother_pos hother_ent hother_bd hbd_j₀_lt
          (fun x hx => by rw [hwd_same x, hwa_same x]; exact hinv.hwrk_ch_off j₀ x hx)
          (tok_card_congr htk_same (hinv.hwrk_tok_card j₀)) (fun _ => hlb_zero')
          (fun hp => by cases hp) ?_ ?_ ?_
        · change WrkWalkInv G h b M hinv.emb j₀ (run (net G) b h P σ (t + 1)) (.atTarget u p pa ba) _ _
          simp only [WrkWalkInv, hstat', hpos_j₀_eq]
          refine Or.inr ⟨hp_lt, fun _ _ hc => (by cases hc), fun _ _ hc => (by cases hc), ?_⟩
          by_cases hnb : G.nbr (c.pos j₀.succ) p = b
          · exact Or.inl ⟨hnb, u, p, hasgn, hlk_ne, htv.1, htv.2.1, by rw [← hpos_u]; exact hnb,
              fun x => by rw [htk_same x]; exact htok x⟩
          · exact Or.inr ⟨hnb, hasgn, hlk_ne, htv, by rw [hpos_u], hnb, by rw [hpos_u],
              fun x => by rw [htk_same x]; exact htok x⟩
        · intro hover; have hh0 := hinv.hhs hover j₀
          rcases hh0.2 with h1 | h2 | h3 | h4
          · rcases h1 with ⟨_, _, _, _, ⟨_, hw1, _⟩ | ⟨hw1, _⟩, _⟩ <;> rw [hwst] at hw1 <;> cases hw1
          · rcases h2 with ⟨_, _, _, hw1, _⟩; rw [hwst] at hw1; cases hw1
          · rcases h3 with ⟨_, _, _, _, hw1, _⟩; rw [hwst] at hw1; cases hw1
          · exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨h4.1, h4.2.1, h4.2.2.1, by rw [hwd_same h]; exact h4.2.2.2.1,
              by rw [hsec_bd' h]; exact h4.2.2.2.2.1, by rw [hsec_bd' h]; exact h4.2.2.2.2.2.1,
              by rw [hwa_same h]; exact h4.2.2.2.2.2.2.1, Or.inr ⟨fun _ _ hc => (by cases hc), fun _ _ hc => (by cases hc)⟩⟩))⟩
        · change p1MovesBefore (net G) b h n σ (t + 1) + effCredit n _ (.atTarget u p pa ba) _ ≤ p1MovesBefore (net G) b h n σ t + effCredit n (c.status j₀.succ) (hinv.wst j₀) (hinv.assigned j₀).isSome
          rw [hp1_eq, hstat', hstat_j₀, hwst]; simp [effCredit, wrkCredit]; omega
    | atTarget u p pa ba =>
      rw [hwst] at hwalk0
      rcases hwalk0 with ⟨hasgn, hlk_ne, htv, hpos_y, hy_nb, hent_y, htok0⟩
      have hlab0 : ∀ x, getLab (c.board x j₀.succ) = 0 := hinv.hwrk_lab_zero j₀ (by rw [hwst]; rfl)
      set q := G.rev (hinv.emb u) p
      have hq_lt : q.val < G.degree (c.pos j₀.succ) := by rw [hpos_y]; exact G.rev_valid _ _ htv.2.1
      have hq_nbr : G.nbr (c.pos j₀.succ) q = hinv.emb u := by rw [hpos_y]; exact G.rev_spec _ _ htv.2.1
      have hst' : (run (net G) b h P σ (t + 1)).state j₀.succ =
          .wrk j₀ (.goBack u p q (G.degree (G.nbr (hinv.emb u) p)) pa ba ba) := by
        rw [hst_j₀_eq, hwst]; simp [wrkAct, viewOf, net, hent_y, hpos_y, q]
      have hstat' : (run (net G) b h P σ (t + 1)).status j₀.succ = .transit q := by
        rw [hstat_j₀_eq, hwst]; simp [wrkAct, viewOf, hent_y, afterAct, net, q, hq_lt]
      have hbd_at' : (run (net G) b h P σ (t + 1)).board (c.pos j₀.succ) j₀.succ =
          packWrk (getWDat (c.board (c.pos j₀.succ) j₀.succ)) (getWAck (c.board (c.pos j₀.succ) j₀.succ)) 1 0 := by
        rw [hbd_j₀_at, hwst]; simp [wrkAct, viewOf, hlab0]
      have hwd_same : ∀ x, getWDat ((run (net G) b h P σ (t + 1)).board x j₀.succ) = getWDat (c.board x j₀.succ) := by
        intro x; by_cases hx : x = c.pos j₀.succ
        · rw [hx, hbd_at', hwd_pack _ _ _ _ (getWDat_lt _) (getWAck_lt _) (by decide)]
        · rw [hbd_j₀_off x hx]
      have hwa_same : ∀ x, getWAck ((run (net G) b h P σ (t + 1)).board x j₀.succ) = getWAck (c.board x j₀.succ) := by
        intro x; by_cases hx : x = c.pos j₀.succ
        · rw [hx, hbd_at', hwa_pack _ _ _ _ (getWDat_lt _) (getWAck_lt _) (by decide)]
        · rw [hbd_j₀_off x hx]
      have htk_eq' : ∀ x, getTok ((run (net G) b h P σ (t + 1)).board x j₀.succ) =
          if x = G.nbr (hinv.emb u) p then 1 else 0 := by
        intro x; by_cases hx : x = G.nbr (hinv.emb u) p
        · rw [ite_eq_left hx, hx, ← hpos_y, hbd_at', htk_pack _ _ _ _ (getWDat_lt _) (getWAck_lt _) (by decide)]
        · rw [ite_eq_right hx, hbd_j₀_off x (by rw [hpos_y]; exact hx)]; exact htok0 x
      have hlb_zero' : ∀ x, getLab ((run (net G) b h P σ (t + 1)).board x j₀.succ) = 0 := by
        intro x; by_cases hx : x = c.pos j₀.succ
        · rw [hx, hbd_at', hlb_pack _ _ _ _ (getWDat_lt _) (getWAck_lt _) (by decide)]
        · rw [hbd_j₀_off x hx]; exact hlab0 x
      have hp1_eq : p1MovesBefore (net G) b h n σ (t + 1) = p1MovesBefore (net G) b h n σ t + 1 :=
        p1MovesBefore_succ_eq_add_one _ _ _ _ _ _ ⟨⟨by rw [hσ]; exact hstat_j₀, q, by rw [hσ]; exact hstat'⟩, by rw [hσ]; dsimp only; rw [hinv.hwrk_st j₀, hwst]; trivial⟩
      refine teamInv_wrk_mk hinv j₀ (.goBack u p q (G.degree (G.nbr (hinv.emb u) p)) pa ba ba)
        hsec_st' hsec_pos' hsec_stat' hsec_bd'
        hst' hother_st hother_stat hother_pos hother_ent hother_bd hbd_j₀_lt
        (fun x hx => by rw [hwd_same x, hwa_same x]; exact hinv.hwrk_ch_off j₀ x hx)
        (tok_card_le_one_of_eq_ite htk_eq') (fun _ => hlb_zero')
        (fun hp => by cases hp) ?_ ?_ ?_
      · change WrkWalkInv G h b M hinv.emb j₀ (run (net G) b h P σ (t + 1)) (.goBack u p q _ pa ba ba) _ _
        simp only [WrkWalkInv, hstat', hpos_j₀_eq]
        have hu_nb : G.nbr (c.pos j₀.succ) q ≠ b := by rw [hq_nbr]; exact hinv.hmap.emb_ne_b u htv.1
        exact Or.inr ⟨hq_lt, fun _ _ hc => (by cases hc), fun _ _ hc => (by cases hc),
          Or.inr ⟨hu_nb, hasgn, hlk_ne, htv, by rw [← hpos_y]; exact hy_nb, rfl, rfl,
            by rw [hq_nbr]; exact htv.2.2.2.2.2, htk_eq'⟩⟩
      · intro hover; have hh0 := hinv.hhs hover j₀
        rcases hh0.2 with h1 | h2 | h3 | h4
        · rcases h1 with ⟨_, _, _, _, ⟨_, hw1, _⟩ | ⟨hw1, _⟩, _⟩ <;> rw [hwst] at hw1 <;> cases hw1
        · rcases h2 with ⟨_, _, _, hw1, _⟩; rw [hwst] at hw1; cases hw1
        · rcases h3 with ⟨_, _, _, _, hw1, _⟩; rw [hwst] at hw1; cases hw1
        · exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨h4.1, h4.2.1, h4.2.2.1, by rw [hwd_same h]; exact h4.2.2.2.1,
            by rw [hsec_bd' h]; exact h4.2.2.2.2.1, by rw [hsec_bd' h]; exact h4.2.2.2.2.2.1,
            by rw [hwa_same h]; exact h4.2.2.2.2.2.2.1, Or.inr ⟨fun _ _ hc => (by cases hc), fun _ _ hc => (by cases hc)⟩⟩))⟩
      · change p1MovesBefore (net G) b h n σ (t + 1) + effCredit n _ (.goBack u p q _ pa ba ba) _ ≤ p1MovesBefore (net G) b h n σ t + effCredit n (c.status j₀.succ) (hinv.wst j₀) (hinv.assigned j₀).isSome
        rw [hp1_eq, hstat', hstat_j₀, hwst]; simp [effCredit, wrkCredit]; omega
    | goBack u p q dg pa ba rem =>
      rw [hwst] at hwalk0
      rcases hwalk0 with ⟨hasgn, hlk_ne, htv, hnb, hq, hdg, hwv, htok⟩
      have hlab0 : ∀ x, getLab (c.board x j₀.succ) = 0 := hinv.hwrk_lab_zero j₀ (by rw [hwst]; rfl)
      have hbd_at' : (run (net G) b h P σ (t + 1)).board (c.pos j₀.succ) j₀.succ =
          packWrk (getWDat (c.board (c.pos j₀.succ) j₀.succ)) (getWAck (c.board (c.pos j₀.succ) j₀.succ))
            (getTok (c.board (c.pos j₀.succ) j₀.succ)) 0 := by
        rw [hbd_j₀_at, hwst]; cases rem <;> simp [wrkAct, viewOf, hlab0]
      have hwd_same : ∀ x, getWDat ((run (net G) b h P σ (t + 1)).board x j₀.succ) = getWDat (c.board x j₀.succ) := by
        intro x; by_cases hx : x = c.pos j₀.succ
        · rw [hx, hbd_at', hwd_pack _ _ _ _ (getWDat_lt _) (getWAck_lt _) (getTok_lt _)]
        · rw [hbd_j₀_off x hx]
      have hwa_same : ∀ x, getWAck ((run (net G) b h P σ (t + 1)).board x j₀.succ) = getWAck (c.board x j₀.succ) := by
        intro x; by_cases hx : x = c.pos j₀.succ
        · rw [hx, hbd_at', hwa_pack _ _ _ _ (getWDat_lt _) (getWAck_lt _) (getTok_lt _)]
        · rw [hbd_j₀_off x hx]
      have htk_same : ∀ x, getTok ((run (net G) b h P σ (t + 1)).board x j₀.succ) = getTok (c.board x j₀.succ) := by
        intro x; by_cases hx : x = c.pos j₀.succ
        · rw [hx, hbd_at', htk_pack _ _ _ _ (getWDat_lt _) (getWAck_lt _) (getTok_lt _)]
        · rw [hbd_j₀_off x hx]
      have hlb_zero' : ∀ x, getLab ((run (net G) b h P σ (t + 1)).board x j₀.succ) = 0 := by
        intro x; by_cases hx : x = c.pos j₀.succ
        · rw [hx, hbd_at', hlb_pack _ _ _ _ (getWDat_lt _) (getWAck_lt _) (getTok_lt _)]
        · rw [hbd_j₀_off x hx]; exact hlab0 x
      cases rem with
      | cons r rs =>
        rcases hwv with ⟨-, hr_lt, hwv_rest⟩
        have hst' : (run (net G) b h P σ (t + 1)).state j₀.succ = .wrk j₀ (.goBack u p q dg pa ba rs) := by
          rw [hst_j₀_eq, hwst]; rfl
        have hstat' : (run (net G) b h P σ (t + 1)).status j₀.succ = .transit r := by
          rw [hstat_j₀_eq, hwst]; simp [wrkAct, afterAct, net, hr_lt]
        have hp1_eq : p1MovesBefore (net G) b h n σ (t + 1) = p1MovesBefore (net G) b h n σ t + 1 :=
          p1MovesBefore_succ_eq_add_one _ _ _ _ _ _ ⟨⟨by rw [hσ]; exact hstat_j₀, r, by rw [hσ]; exact hstat'⟩, by rw [hσ]; dsimp only; rw [hinv.hwrk_st j₀, hwst]; trivial⟩
        refine teamInv_wrk_mk hinv j₀ (.goBack u p q dg pa ba rs) hsec_st' hsec_pos' hsec_stat' hsec_bd'
          hst' hother_st hother_stat hother_pos hother_ent hother_bd hbd_j₀_lt
          (fun x hx => by rw [hwd_same x, hwa_same x]; exact hinv.hwrk_ch_off j₀ x hx)
          (tok_card_congr htk_same (hinv.hwrk_tok_card j₀)) (fun _ => hlb_zero')
          (fun hp => by cases hp) ?_ ?_ ?_
        · change WrkWalkInv G h b M hinv.emb j₀ (run (net G) b h P σ (t + 1)) (.goBack u p q dg pa ba rs) _ _
          simp only [WrkWalkInv, hstat', hpos_j₀_eq]
          have hnb' : G.nbr (c.pos j₀.succ) r ≠ b := by cases rs with | nil => exact hwv_rest.2 | cons _ _ => exact hwv_rest.1
          exact Or.inr ⟨hr_lt, fun _ _ hc => (by cases hc), fun _ _ hc => (by cases hc),
            Or.inr ⟨hnb', hasgn, hlk_ne, htv, hnb, hq, hdg, hwv_rest, fun x => by rw [htk_same x]; exact htok x⟩⟩
        · intro hover; have hh0 := hinv.hhs hover j₀
          rcases hh0.2 with h1 | h2 | h3 | h4
          · rcases h1 with ⟨_, _, _, _, ⟨_, hw1, _⟩ | ⟨hw1, _⟩, _⟩ <;> rw [hwst] at hw1 <;> cases hw1
          · rcases h2 with ⟨_, _, _, hw1, _⟩; rw [hwst] at hw1; cases hw1
          · rcases h3 with ⟨_, _, _, _, hw1, _⟩; rw [hwst] at hw1; cases hw1
          · exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨h4.1, h4.2.1, h4.2.2.1, by rw [hwd_same h]; exact h4.2.2.2.1,
              by rw [hsec_bd' h]; exact h4.2.2.2.2.1, by rw [hsec_bd' h]; exact h4.2.2.2.2.2.1,
              by rw [hwa_same h]; exact h4.2.2.2.2.2.2.1, Or.inr ⟨fun _ _ hc => (by cases hc), fun _ _ hc => (by cases hc)⟩⟩))⟩
        · change p1MovesBefore (net G) b h n σ (t + 1) + effCredit n _ (.goBack u p q dg pa ba rs) _ ≤ p1MovesBefore (net G) b h n σ t + effCredit n (c.status j₀.succ) (hinv.wst j₀) (hinv.assigned j₀).isSome
          rw [hp1_eq, hstat', hstat_j₀, hwst]; simp [effCredit, wrkCredit]; omega
      | nil =>
        rcases hwv with ⟨hpos_h, -⟩
        have hst' : (run (net G) b h P σ (t + 1)).state j₀.succ =
            .wrk j₀ (.sendReq ⟨encReqBits D .lock, false⟩ (.wantLock u p q dg pa ba)) := by
          rw [hst_j₀_eq, hwst]; rfl
        have hstat' : (run (net G) b h P σ (t + 1)).status j₀.succ = .here := by
          rw [hstat_j₀_eq, hwst]; rfl
        have hnot_p1 : ¬ IsP1Move c (run (net G) b h P σ (t + 1)) (σ t).1 := by
          rw [hσ]; dsimp only; rintro ⟨⟨-, p, hp⟩, _⟩; rw [hstat'] at hp; cases hp
        have hp1_eq := p1MovesBefore_succ_eq_self _ _ _ _ _ _ hnot_p1
        refine teamInv_wrk_mk hinv j₀ (.sendReq ⟨encReqBits D .lock, false⟩ (.wantLock u p q dg pa ba))
          hsec_st' hsec_pos' hsec_stat' hsec_bd'
          hst' hother_st hother_stat hother_pos hother_ent hother_bd hbd_j₀_lt
          (fun x hx => by rw [hwd_same x, hwa_same x]; exact hinv.hwrk_ch_off j₀ x hx)
          (tok_card_congr htk_same (hinv.hwrk_tok_card j₀)) (fun _ => hlb_zero')
          (fun hp => by cases hp) ?_ ?_ ?_
        · change WrkWalkInv G h b M hinv.emb j₀ (run (net G) b h P σ (t + 1)) (.sendReq _ (.wantLock u p q dg pa ba)) _ _
          simp only [WrkWalkInv, WrkWalkInvHere, hstat', hpos_j₀_eq]
          exact ⟨hpos_h, hasgn, hlk_ne, htv, hnb, hq, hdg, fun x => by rw [htk_same x]; exact htok x⟩
        · intro hover; have hh0 := hinv.hhs hover j₀
          rcases hh0.2 with h1 | h2 | h3 | h4
          · rcases h1 with ⟨_, _, _, _, ⟨_, hw1, _⟩ | ⟨hw1, _⟩, _⟩ <;> rw [hwst] at hw1 <;> cases hw1
          · rcases h2 with ⟨_, _, _, hw1, _⟩; rw [hwst] at hw1; cases hw1
          · rcases h3 with ⟨_, _, _, _, hw1, _⟩; rw [hwst] at hw1; cases hw1
          · refine ⟨rfl, Or.inl ⟨hstat', .lock, .wantLock u p q dg pa ba, some ⟨encReqBits D .lock, false⟩,
              Or.inl ⟨_, rfl, rfl⟩, ?_, by rw [hsec_bd' h]; exact h4.2.2.2.2.2.1,
              by rw [hwa_same h]; exact h4.2.2.2.2.2.2.1, h4.2.1, h4.2.2.1,
              Or.inr (Or.inl ⟨u, p, q, dg, pa, ba, rfl, rfl, hasgn, hlk_ne⟩)⟩⟩
            rw [hwd_same h, hsec_bd' h, h4.2.2.2.1, h4.2.2.2.2.1, h4.1]; exact HsPhase.idle
        · change p1MovesBefore (net G) b h n σ (t + 1) + effCredit n _ (.sendReq _ (.wantLock u p q dg pa ba)) _ ≤ p1MovesBefore (net G) b h n σ t + effCredit n (c.status j₀.succ) (hinv.wst j₀) (hinv.assigned j₀).isSome
          rw [hp1_eq, hstat', hstat_j₀, hwst]; simp [effCredit, wrkCredit]
    | doTour u p q dg pa ba curU remTour fd =>
      rw [hwst] at hwalk0
      rcases hwalk0 with ⟨hasgn, hlk_eq, htv, hnb, hq, hdg, hcurU, hpos_cur, htv_tour, hcov_y, hfd_ok, htok⟩
      have hlab0 : ∀ x, getLab (c.board x j₀.succ) = 0 := hinv.hwrk_lab_zero j₀ (by rw [hwst]; rfl)
      have hbd_at' : (run (net G) b h P σ (t + 1)).board (c.pos j₀.succ) j₀.succ =
          packWrk (getWDat (c.board (c.pos j₀.succ) j₀.succ)) (getWAck (c.board (c.pos j₀.succ) j₀.succ))
            (getTok (c.board (c.pos j₀.succ) j₀.succ)) 0 := by
        rw [hbd_j₀_at, hwst]; cases remTour <;> simp [wrkAct, viewOf, hlab0]
      have hwd_same : ∀ x, getWDat ((run (net G) b h P σ (t + 1)).board x j₀.succ) = getWDat (c.board x j₀.succ) := by
        intro x; by_cases hx : x = c.pos j₀.succ
        · rw [hx, hbd_at', hwd_pack _ _ _ _ (getWDat_lt _) (getWAck_lt _) (getTok_lt _)]
        · rw [hbd_j₀_off x hx]
      have hwa_same : ∀ x, getWAck ((run (net G) b h P σ (t + 1)).board x j₀.succ) = getWAck (c.board x j₀.succ) := by
        intro x; by_cases hx : x = c.pos j₀.succ
        · rw [hx, hbd_at', hwa_pack _ _ _ _ (getWDat_lt _) (getWAck_lt _) (getTok_lt _)]
        · rw [hbd_j₀_off x hx]
      have htk_same : ∀ x, getTok ((run (net G) b h P σ (t + 1)).board x j₀.succ) = getTok (c.board x j₀.succ) := by
        intro x; by_cases hx : x = c.pos j₀.succ
        · rw [hx, hbd_at', htk_pack _ _ _ _ (getWDat_lt _) (getWAck_lt _) (getTok_lt _)]
        · rw [hbd_j₀_off x hx]
      have hlb_zero' : ∀ x, getLab ((run (net G) b h P σ (t + 1)).board x j₀.succ) = 0 := by
        intro x; by_cases hx : x = c.pos j₀.succ
        · rw [hx, hbd_at', hlb_pack _ _ _ _ (getWDat_lt _) (getWAck_lt _) (getTok_lt _)]
        · rw [hbd_j₀_off x hx]; exact hlab0 x
      let fd' : Option ℕ := if getTok (c.board (c.pos j₀.succ) j₀.succ) = 1 then some curU else fd
      have hfd'_ok : ∀ vIdx, fd' = some vIdx → vIdx < M.sz ∧ hinv.emb vIdx = G.nbr (hinv.emb u) p := by
        intro vIdx hv
        dsimp only [fd'] at hv
        split_ifs at hv with htk1
        · cases hv
          rw [htok (c.pos j₀.succ)] at htk1
          have heq : c.pos j₀.succ = G.nbr (hinv.emb u) p := by
            by_contra hne; simp [hne] at htk1
          exact ⟨hcurU, by rw [← hpos_cur, heq]⟩
        · exact hfd_ok vIdx hv
      have hcur_check : hinv.emb curU = G.nbr (hinv.emb u) p → fd' = some curU := by
        intro heq; dsimp only [fd']
        rw [htok (c.pos j₀.succ), hpos_cur, heq]; simp
      cases remTour with
      | cons step1 rest =>
        rcases step1 with ⟨r, u'⟩
        rcases htv_tour with ⟨-, hu', hr_lt, hnbr_r, htv_rest⟩
        have hr_lt' : r.val < G.degree (c.pos j₀.succ) := by rw [hpos_cur]; exact hr_lt
        have hst' : (run (net G) b h P σ (t + 1)).state j₀.succ =
            .wrk j₀ (.doTour u p q dg pa ba u' rest fd') := by
          rw [hst_j₀_eq, hwst]; rfl
        have hstat' : (run (net G) b h P σ (t + 1)).status j₀.succ = .transit r := by
          rw [hstat_j₀_eq, hwst]; simp [wrkAct, afterAct, net, hr_lt']
        have hp1_eq : p1MovesBefore (net G) b h n σ (t + 1) = p1MovesBefore (net G) b h n σ t + 1 :=
          p1MovesBefore_succ_eq_add_one _ _ _ _ _ _ ⟨⟨by rw [hσ]; exact hstat_j₀, r, by rw [hσ]; exact hstat'⟩, by rw [hσ]; dsimp only; rw [hinv.hwrk_st j₀, hwst]; trivial⟩
        refine teamInv_wrk_mk hinv j₀ (.doTour u p q dg pa ba u' rest fd') hsec_st' hsec_pos' hsec_stat' hsec_bd'
          hst' hother_st hother_stat hother_pos hother_ent hother_bd hbd_j₀_lt
          (fun x hx => by rw [hwd_same x, hwa_same x]; exact hinv.hwrk_ch_off j₀ x hx)
          (tok_card_congr htk_same (hinv.hwrk_tok_card j₀)) (fun _ => hlb_zero')
          (fun hp => by cases hp) ?_ ?_ ?_
        · change WrkWalkInv G h b M hinv.emb j₀ (run (net G) b h P σ (t + 1)) (.doTour u p q dg pa ba u' rest fd') _ _
          simp only [WrkWalkInv, hstat', hpos_j₀_eq]
          have hpos_u' : G.nbr (c.pos j₀.succ) r = hinv.emb u' := by rw [hpos_cur]; exact hnbr_r
          have hu'_nb : G.nbr (c.pos j₀.succ) r ≠ b := by rw [hpos_u']; exact hinv.hmap.emb_ne_b u' hu'
          refine Or.inr ⟨hr_lt', fun _ _ hc => (by cases hc), fun _ _ hc => (by cases hc),
            Or.inr ⟨hu'_nb, hasgn, hlk_eq, htv, hnb, hq, hdg, hu', hpos_u', htv_rest, ?_, hfd'_ok,
              fun x => by rw [htk_same x]; exact htok x⟩⟩
          intro w hw hemb_w
          rcases hcov_y w hw hemb_w with hfdw | rfl | ⟨r', hr'⟩
          · by_cases htk1 : getTok (c.board (c.pos j₀.succ) j₀.succ) = 1
            · rw [htok (c.pos j₀.succ)] at htk1
              have hcur_eq : hinv.emb curU = G.nbr (hinv.emb u) p := by
                rw [← hpos_cur]; by_contra hne; simp [hne] at htk1
              have hw_eq : w = curU := hinv.hmap.emb_inj w hw curU hcurU (by rw [hemb_w, hcur_eq])
              exact Or.inl (by rw [hw_eq]; exact hcur_check hcur_eq)
            · exact Or.inl (by dsimp only [fd']; rw [ite_eq_right htk1]; exact hfdw)
          · exact Or.inl (hcur_check hemb_w)
          · rcases List.mem_cons.mp hr' with heq | hmem
            · cases heq; exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr ⟨r', hmem⟩)
        · intro hover; have hh0 := hinv.hhs hover j₀
          rcases hh0.2 with h1 | h2 | h3 | h4
          · rcases h1 with ⟨_, _, _, _, ⟨_, hw1, _⟩ | ⟨hw1, _⟩, _⟩ <;> rw [hwst] at hw1 <;> cases hw1
          · rcases h2 with ⟨_, _, _, hw1, _⟩; rw [hwst] at hw1; cases hw1
          · rcases h3 with ⟨_, _, _, _, hw1, _⟩; rw [hwst] at hw1; cases hw1
          · exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨h4.1, h4.2.1, h4.2.2.1, by rw [hwd_same h]; exact h4.2.2.2.1,
              by rw [hsec_bd' h]; exact h4.2.2.2.2.1, by rw [hsec_bd' h]; exact h4.2.2.2.2.2.1,
              by rw [hwa_same h]; exact h4.2.2.2.2.2.2.1, Or.inr ⟨fun _ _ hc => (by cases hc), fun _ _ hc => (by cases hc)⟩⟩))⟩
        · change p1MovesBefore (net G) b h n σ (t + 1) + effCredit n _ (.doTour u p q dg pa ba u' rest fd') _ ≤ p1MovesBefore (net G) b h n σ t + effCredit n (c.status j₀.succ) (hinv.wst j₀) (hinv.assigned j₀).isSome
          rw [hp1_eq, hstat', hstat_j₀, hwst]; simp [effCredit, wrkCredit]; omega
      | nil =>
        have hcur0 : curU = 0 := htv_tour
        have hpos_h : c.pos j₀.succ = h := by rw [hpos_cur, hcur0, hinv.hmap.emb_zero]
        have hst' : (run (net G) b h P σ (t + 1)).state j₀.succ =
            .wrk j₀ (.clearOut u p q dg pa ba fd' pa) := by
          rw [hst_j₀_eq, hwst]; rfl
        have hstat' : (run (net G) b h P σ (t + 1)).status j₀.succ = .here := by
          rw [hstat_j₀_eq, hwst]; rfl
        have hnot_p1 : ¬ IsP1Move c (run (net G) b h P σ (t + 1)) (σ t).1 := by
          rw [hσ]; dsimp only; rintro ⟨⟨-, p, hp⟩, _⟩; rw [hstat'] at hp; cases hp
        have hp1_eq := p1MovesBefore_succ_eq_self _ _ _ _ _ _ hnot_p1
        have hresv : ResValid G b M hinv.emb u p q dg fd' := by
          refine ⟨htv.1, htv.2.1, hnb, hq, hdg, hfd'_ok, ?_⟩
          intro hnone w hw hemb_w
          rcases hcov_y w hw hemb_w with hfdw | rfl | ⟨_, hr'⟩
          · by_cases htk1 : getTok (c.board (c.pos j₀.succ) j₀.succ) = 1
            · dsimp only [fd'] at hnone; rw [ite_eq_left htk1] at hnone; cases hnone
            · dsimp only [fd'] at hnone; rw [ite_eq_right htk1, hfdw] at hnone; cases hnone
          · have := hcur_check hemb_w; rw [hnone] at this; cases this
          · cases hr'
        refine teamInv_wrk_mk hinv j₀ (.clearOut u p q dg pa ba fd' pa) hsec_st' hsec_pos' hsec_stat' hsec_bd'
          hst' hother_st hother_stat hother_pos hother_ent hother_bd hbd_j₀_lt
          (fun x hx => by rw [hwd_same x, hwa_same x]; exact hinv.hwrk_ch_off j₀ x hx)
          (tok_card_congr htk_same (hinv.hwrk_tok_card j₀)) (fun _ => hlb_zero')
          (fun hp => by cases hp) ?_ ?_ ?_
        · change WrkWalkInv G h b M hinv.emb j₀ (run (net G) b h P σ (t + 1)) (.clearOut u p q dg pa ba fd' pa) _ _
          simp only [WrkWalkInv, WrkWalkInvHere, hstat', hpos_j₀_eq, hpos_h]
          exact ⟨hasgn, hlk_eq, htv, hresv, htv.2.2.2.2.1, fun x => by rw [htk_same x]; exact htok x⟩
        · intro hover; have hh0 := hinv.hhs hover j₀
          rcases hh0.2 with h1 | h2 | h3 | h4
          · rcases h1 with ⟨_, _, _, _, ⟨_, hw1, _⟩ | ⟨hw1, _⟩, _⟩ <;> rw [hwst] at hw1 <;> cases hw1
          · rcases h2 with ⟨_, _, _, hw1, _⟩; rw [hwst] at hw1; cases hw1
          · rcases h3 with ⟨_, _, _, _, hw1, _⟩; rw [hwst] at hw1; cases hw1
          · exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨h4.1, h4.2.1, h4.2.2.1, by rw [hwd_same h]; exact h4.2.2.2.1,
              by rw [hsec_bd' h]; exact h4.2.2.2.2.1, by rw [hsec_bd' h]; exact h4.2.2.2.2.2.1,
              by rw [hwa_same h]; exact h4.2.2.2.2.2.2.1, Or.inr ⟨fun _ _ hc => (by cases hc), fun _ _ hc => (by cases hc)⟩⟩))⟩
        · change p1MovesBefore (net G) b h n σ (t + 1) + effCredit n _ (.clearOut u p q dg pa ba fd' pa) _ ≤ p1MovesBefore (net G) b h n σ t + effCredit n (c.status j₀.succ) (hinv.wst j₀) (hinv.assigned j₀).isSome
          rw [hp1_eq, hstat', hstat_j₀, hwst]; simp [effCredit, wrkCredit]
    | clearOut u p q dg pa ba fd rem =>
      rw [hwst] at hwalk0
      rcases hwalk0 with ⟨hasgn, hlk_eq, htv, hresv, hwv, htok⟩
      have hlab0 : ∀ x, getLab (c.board x j₀.succ) = 0 := hinv.hwrk_lab_zero j₀ (by rw [hwst]; rfl)
      have hbd_at' : (run (net G) b h P σ (t + 1)).board (c.pos j₀.succ) j₀.succ =
          packWrk (getWDat (c.board (c.pos j₀.succ) j₀.succ)) (getWAck (c.board (c.pos j₀.succ) j₀.succ))
            (getTok (c.board (c.pos j₀.succ) j₀.succ)) 0 := by
        rw [hbd_j₀_at, hwst]; cases rem <;> simp [wrkAct, viewOf, hlab0]
      have hwd_same : ∀ x, getWDat ((run (net G) b h P σ (t + 1)).board x j₀.succ) = getWDat (c.board x j₀.succ) := by
        intro x; by_cases hx : x = c.pos j₀.succ
        · rw [hx, hbd_at', hwd_pack _ _ _ _ (getWDat_lt _) (getWAck_lt _) (getTok_lt _)]
        · rw [hbd_j₀_off x hx]
      have hwa_same : ∀ x, getWAck ((run (net G) b h P σ (t + 1)).board x j₀.succ) = getWAck (c.board x j₀.succ) := by
        intro x; by_cases hx : x = c.pos j₀.succ
        · rw [hx, hbd_at', hwa_pack _ _ _ _ (getWDat_lt _) (getWAck_lt _) (getTok_lt _)]
        · rw [hbd_j₀_off x hx]
      have htk_same : ∀ x, getTok ((run (net G) b h P σ (t + 1)).board x j₀.succ) = getTok (c.board x j₀.succ) := by
        intro x; by_cases hx : x = c.pos j₀.succ
        · rw [hx, hbd_at', htk_pack _ _ _ _ (getWDat_lt _) (getWAck_lt _) (getTok_lt _)]
        · rw [hbd_j₀_off x hx]
      have hlb_zero' : ∀ x, getLab ((run (net G) b h P σ (t + 1)).board x j₀.succ) = 0 := by
        intro x; by_cases hx : x = c.pos j₀.succ
        · rw [hx, hbd_at', hlb_pack _ _ _ _ (getWDat_lt _) (getWAck_lt _) (getTok_lt _)]
        · rw [hbd_j₀_off x hx]; exact hlab0 x
      cases rem with
      | cons r rs =>
        rcases hwv with ⟨-, hr_lt, hwv_rest⟩
        have hst' : (run (net G) b h P σ (t + 1)).state j₀.succ = .wrk j₀ (.clearOut u p q dg pa ba fd rs) := by
          rw [hst_j₀_eq, hwst]; rfl
        have hstat' : (run (net G) b h P σ (t + 1)).status j₀.succ = .transit r := by
          rw [hstat_j₀_eq, hwst]; simp [wrkAct, afterAct, net, hr_lt]
        have hp1_eq : p1MovesBefore (net G) b h n σ (t + 1) = p1MovesBefore (net G) b h n σ t + 1 :=
          p1MovesBefore_succ_eq_add_one _ _ _ _ _ _ ⟨⟨by rw [hσ]; exact hstat_j₀, r, by rw [hσ]; exact hstat'⟩, by rw [hσ]; dsimp only; rw [hinv.hwrk_st j₀, hwst]; trivial⟩
        refine teamInv_wrk_mk hinv j₀ (.clearOut u p q dg pa ba fd rs) hsec_st' hsec_pos' hsec_stat' hsec_bd'
          hst' hother_st hother_stat hother_pos hother_ent hother_bd hbd_j₀_lt
          (fun x hx => by rw [hwd_same x, hwa_same x]; exact hinv.hwrk_ch_off j₀ x hx)
          (tok_card_congr htk_same (hinv.hwrk_tok_card j₀)) (fun _ => hlb_zero')
          (fun hp => by cases hp) ?_ ?_ ?_
        · change WrkWalkInv G h b M hinv.emb j₀ (run (net G) b h P σ (t + 1)) (.clearOut u p q dg pa ba fd rs) _ _
          simp only [WrkWalkInv, hstat', hpos_j₀_eq]
          have hnb' : G.nbr (c.pos j₀.succ) r ≠ b := by cases rs with | nil => exact hwv_rest.2 | cons _ _ => exact hwv_rest.1
          exact Or.inr ⟨hr_lt, fun _ _ hc => (by cases hc), fun _ _ hc => (by cases hc),
            Or.inr ⟨hnb', hasgn, hlk_eq, htv, hresv, hwv_rest, fun x => by rw [htk_same x]; exact htok x⟩⟩
        · intro hover; have hh0 := hinv.hhs hover j₀
          rcases hh0.2 with h1 | h2 | h3 | h4
          · rcases h1 with ⟨_, _, _, _, ⟨_, hw1, _⟩ | ⟨hw1, _⟩, _⟩ <;> rw [hwst] at hw1 <;> cases hw1
          · rcases h2 with ⟨_, _, _, hw1, _⟩; rw [hwst] at hw1; cases hw1
          · rcases h3 with ⟨_, _, _, _, hw1, _⟩; rw [hwst] at hw1; cases hw1
          · exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨h4.1, h4.2.1, h4.2.2.1, by rw [hwd_same h]; exact h4.2.2.2.1,
              by rw [hsec_bd' h]; exact h4.2.2.2.2.1, by rw [hsec_bd' h]; exact h4.2.2.2.2.2.1,
              by rw [hwa_same h]; exact h4.2.2.2.2.2.2.1, Or.inr ⟨fun _ _ hc => (by cases hc), fun _ _ hc => (by cases hc)⟩⟩))⟩
        · change p1MovesBefore (net G) b h n σ (t + 1) + effCredit n _ (.clearOut u p q dg pa ba fd rs) _ ≤ p1MovesBefore (net G) b h n σ t + effCredit n (c.status j₀.succ) (hinv.wst j₀) (hinv.assigned j₀).isSome
          rw [hp1_eq, hstat', hstat_j₀, hwst]; simp [effCredit, wrkCredit]; omega
      | nil =>
        rcases hwv with ⟨hpos_u, -⟩
        have hp_lt : p.val < G.degree (c.pos j₀.succ) := by rw [hpos_u]; exact htv.2.1
        have hst' : (run (net G) b h P σ (t + 1)).state j₀.succ = .wrk j₀ (.clearAt u p q dg pa ba fd) := by
          rw [hst_j₀_eq, hwst]; rfl
        have hstat' : (run (net G) b h P σ (t + 1)).status j₀.succ = .transit p := by
          rw [hstat_j₀_eq, hwst]; simp [wrkAct, afterAct, net, hp_lt]
        have hp1_eq : p1MovesBefore (net G) b h n σ (t + 1) = p1MovesBefore (net G) b h n σ t + 1 :=
          p1MovesBefore_succ_eq_add_one _ _ _ _ _ _ ⟨⟨by rw [hσ]; exact hstat_j₀, p, by rw [hσ]; exact hstat'⟩, by rw [hσ]; dsimp only; rw [hinv.hwrk_st j₀, hwst]; trivial⟩
        refine teamInv_wrk_mk hinv j₀ (.clearAt u p q dg pa ba fd) hsec_st' hsec_pos' hsec_stat' hsec_bd'
          hst' hother_st hother_stat hother_pos hother_ent hother_bd hbd_j₀_lt
          (fun x hx => by rw [hwd_same x, hwa_same x]; exact hinv.hwrk_ch_off j₀ x hx)
          (tok_card_congr htk_same (hinv.hwrk_tok_card j₀)) (fun _ => hlb_zero')
          (fun hp => by cases hp) ?_ ?_ ?_
        · change WrkWalkInv G h b M hinv.emb j₀ (run (net G) b h P σ (t + 1)) (.clearAt u p q dg pa ba fd) _ _
          simp only [WrkWalkInv, hstat', hpos_j₀_eq]
          have hnb' : G.nbr (c.pos j₀.succ) p ≠ b := by rw [hpos_u]; exact hresv.2.2.1
          exact Or.inr ⟨hp_lt, fun _ _ hc => (by cases hc), fun _ _ hc => (by cases hc),
            Or.inr ⟨hnb', hasgn, hlk_eq, htv, hresv, by rw [hpos_u], by rw [hpos_u],
              fun x => by rw [htk_same x]; exact htok x⟩⟩
        · intro hover; have hh0 := hinv.hhs hover j₀
          rcases hh0.2 with h1 | h2 | h3 | h4
          · rcases h1 with ⟨_, _, _, _, ⟨_, hw1, _⟩ | ⟨hw1, _⟩, _⟩ <;> rw [hwst] at hw1 <;> cases hw1
          · rcases h2 with ⟨_, _, _, hw1, _⟩; rw [hwst] at hw1; cases hw1
          · rcases h3 with ⟨_, _, _, _, hw1, _⟩; rw [hwst] at hw1; cases hw1
          · exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨h4.1, h4.2.1, h4.2.2.1, by rw [hwd_same h]; exact h4.2.2.2.1,
              by rw [hsec_bd' h]; exact h4.2.2.2.2.1, by rw [hsec_bd' h]; exact h4.2.2.2.2.2.1,
              by rw [hwa_same h]; exact h4.2.2.2.2.2.2.1, Or.inr ⟨fun _ _ hc => (by cases hc), fun _ _ hc => (by cases hc)⟩⟩))⟩
        · change p1MovesBefore (net G) b h n σ (t + 1) + effCredit n _ (.clearAt u p q dg pa ba fd) _ ≤ p1MovesBefore (net G) b h n σ t + effCredit n (c.status j₀.succ) (hinv.wst j₀) (hinv.assigned j₀).isSome
          rw [hp1_eq, hstat', hstat_j₀, hwst]; simp [effCredit, wrkCredit]; omega
    | clearAt u p q dg pa ba fd =>
      rw [hwst] at hwalk0
      rcases hwalk0 with ⟨hasgn, hlk_eq, htv, hresv, hpos_y, hent_y, htok⟩
      have hlab0 : ∀ x, getLab (c.board x j₀.succ) = 0 := hinv.hwrk_lab_zero j₀ (by rw [hwst]; rfl)
      set q' := G.rev (hinv.emb u) p
      have hq'_lt : q'.val < G.degree (c.pos j₀.succ) := by rw [hpos_y]; exact G.rev_valid _ _ htv.2.1
      have hq'_nbr : G.nbr (c.pos j₀.succ) q' = hinv.emb u := by rw [hpos_y]; exact G.rev_spec _ _ htv.2.1
      have hst' : (run (net G) b h P σ (t + 1)).state j₀.succ = .wrk j₀ (.clearBack u p q dg fd ba) := by
        rw [hst_j₀_eq, hwst]; rfl
      have hstat' : (run (net G) b h P σ (t + 1)).status j₀.succ = .transit q' := by
        rw [hstat_j₀_eq, hwst]; simp [wrkAct, viewOf, hent_y, afterAct, net, q', hq'_lt]
      have hbd_at' : (run (net G) b h P σ (t + 1)).board (c.pos j₀.succ) j₀.succ =
          packWrk (getWDat (c.board (c.pos j₀.succ) j₀.succ)) (getWAck (c.board (c.pos j₀.succ) j₀.succ)) 0 0 := by
        rw [hbd_j₀_at, hwst]; simp [wrkAct, viewOf, hlab0]
      have hwd_same : ∀ x, getWDat ((run (net G) b h P σ (t + 1)).board x j₀.succ) = getWDat (c.board x j₀.succ) := by
        intro x; by_cases hx : x = c.pos j₀.succ
        · rw [hx, hbd_at', hwd_pack _ _ _ _ (getWDat_lt _) (getWAck_lt _) (by decide)]
        · rw [hbd_j₀_off x hx]
      have hwa_same : ∀ x, getWAck ((run (net G) b h P σ (t + 1)).board x j₀.succ) = getWAck (c.board x j₀.succ) := by
        intro x; by_cases hx : x = c.pos j₀.succ
        · rw [hx, hbd_at', hwa_pack _ _ _ _ (getWDat_lt _) (getWAck_lt _) (by decide)]
        · rw [hbd_j₀_off x hx]
      have htk_zero' : ∀ x, getTok ((run (net G) b h P σ (t + 1)).board x j₀.succ) = 0 := by
        intro x; by_cases hx : x = G.nbr (hinv.emb u) p
        · rw [hx, ← hpos_y, hbd_at', htk_pack _ _ _ _ (getWDat_lt _) (getWAck_lt _) (by decide)]
        · rw [hbd_j₀_off x (by rw [hpos_y]; exact hx), htok x, ite_eq_right hx]
      have hlb_zero' : ∀ x, getLab ((run (net G) b h P σ (t + 1)).board x j₀.succ) = 0 := by
        intro x; by_cases hx : x = c.pos j₀.succ
        · rw [hx, hbd_at', hlb_pack _ _ _ _ (getWDat_lt _) (getWAck_lt _) (by decide)]
        · rw [hbd_j₀_off x hx]; exact hlab0 x
      have hp1_eq : p1MovesBefore (net G) b h n σ (t + 1) = p1MovesBefore (net G) b h n σ t + 1 :=
        p1MovesBefore_succ_eq_add_one _ _ _ _ _ _ ⟨⟨by rw [hσ]; exact hstat_j₀, q', by rw [hσ]; exact hstat'⟩, by rw [hσ]; dsimp only; rw [hinv.hwrk_st j₀, hwst]; trivial⟩
      refine teamInv_wrk_mk hinv j₀ (.clearBack u p q dg fd ba) hsec_st' hsec_pos' hsec_stat' hsec_bd'
        hst' hother_st hother_stat hother_pos hother_ent hother_bd hbd_j₀_lt
        (fun x hx => by rw [hwd_same x, hwa_same x]; exact hinv.hwrk_ch_off j₀ x hx)
        (tok_card_le_one_of_zero htk_zero') (fun _ => hlb_zero')
        (fun hp => by cases hp) ?_ ?_ ?_
      · change WrkWalkInv G h b M hinv.emb j₀ (run (net G) b h P σ (t + 1)) (.clearBack u p q dg fd ba) _ _
        simp only [WrkWalkInv, hstat', hpos_j₀_eq]
        have hu_nb : G.nbr (c.pos j₀.succ) q' ≠ b := by rw [hq'_nbr]; exact hinv.hmap.emb_ne_b u htv.1
        exact Or.inr ⟨hq'_lt, fun _ _ hc => (by cases hc), fun _ _ hc => (by cases hc),
          Or.inr ⟨hu_nb, hasgn, hlk_eq, hresv, by rw [hq'_nbr]; exact htv.2.2.2.2.2, htk_zero'⟩⟩
      · intro hover; have hh0 := hinv.hhs hover j₀
        rcases hh0.2 with h1 | h2 | h3 | h4
        · rcases h1 with ⟨_, _, _, _, ⟨_, hw1, _⟩ | ⟨hw1, _⟩, _⟩ <;> rw [hwst] at hw1 <;> cases hw1
        · rcases h2 with ⟨_, _, _, hw1, _⟩; rw [hwst] at hw1; cases hw1
        · rcases h3 with ⟨_, _, _, _, hw1, _⟩; rw [hwst] at hw1; cases hw1
        · exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨h4.1, h4.2.1, h4.2.2.1, by rw [hwd_same h]; exact h4.2.2.2.1,
            by rw [hsec_bd' h]; exact h4.2.2.2.2.1, by rw [hsec_bd' h]; exact h4.2.2.2.2.2.1,
            by rw [hwa_same h]; exact h4.2.2.2.2.2.2.1, Or.inr ⟨fun _ _ hc => (by cases hc), fun _ _ hc => (by cases hc)⟩⟩))⟩
      · change p1MovesBefore (net G) b h n σ (t + 1) + effCredit n _ (.clearBack u p q dg fd ba) _ ≤ p1MovesBefore (net G) b h n σ t + effCredit n (c.status j₀.succ) (hinv.wst j₀) (hinv.assigned j₀).isSome
        rw [hp1_eq, hstat', hstat_j₀, hwst]; simp [effCredit, wrkCredit]; omega
    | clearBack u p q dg fd rem =>
      rw [hwst] at hwalk0
      rcases hwalk0 with ⟨hasgn, hlk_eq, hresv, hwv, htok0⟩
      have hlab0 : ∀ x, getLab (c.board x j₀.succ) = 0 := hinv.hwrk_lab_zero j₀ (by rw [hwst]; rfl)
      have hbd_at' : (run (net G) b h P σ (t + 1)).board (c.pos j₀.succ) j₀.succ =
          packWrk (getWDat (c.board (c.pos j₀.succ) j₀.succ)) (getWAck (c.board (c.pos j₀.succ) j₀.succ))
            (getTok (c.board (c.pos j₀.succ) j₀.succ)) 0 := by
        rw [hbd_j₀_at, hwst]; cases rem <;> simp [wrkAct, viewOf, hlab0]
      have hwd_same : ∀ x, getWDat ((run (net G) b h P σ (t + 1)).board x j₀.succ) = getWDat (c.board x j₀.succ) := by
        intro x; by_cases hx : x = c.pos j₀.succ
        · rw [hx, hbd_at', hwd_pack _ _ _ _ (getWDat_lt _) (getWAck_lt _) (getTok_lt _)]
        · rw [hbd_j₀_off x hx]
      have hwa_same : ∀ x, getWAck ((run (net G) b h P σ (t + 1)).board x j₀.succ) = getWAck (c.board x j₀.succ) := by
        intro x; by_cases hx : x = c.pos j₀.succ
        · rw [hx, hbd_at', hwa_pack _ _ _ _ (getWDat_lt _) (getWAck_lt _) (getTok_lt _)]
        · rw [hbd_j₀_off x hx]
      have htk_same : ∀ x, getTok ((run (net G) b h P σ (t + 1)).board x j₀.succ) = getTok (c.board x j₀.succ) := by
        intro x; by_cases hx : x = c.pos j₀.succ
        · rw [hx, hbd_at', htk_pack _ _ _ _ (getWDat_lt _) (getWAck_lt _) (getTok_lt _)]
        · rw [hbd_j₀_off x hx]
      have hlb_zero' : ∀ x, getLab ((run (net G) b h P σ (t + 1)).board x j₀.succ) = 0 := by
        intro x; by_cases hx : x = c.pos j₀.succ
        · rw [hx, hbd_at', hlb_pack _ _ _ _ (getWDat_lt _) (getWAck_lt _) (getTok_lt _)]
        · rw [hbd_j₀_off x hx]; exact hlab0 x
      cases rem with
      | cons r rs =>
        rcases hwv with ⟨-, hr_lt, hwv_rest⟩
        have hst' : (run (net G) b h P σ (t + 1)).state j₀.succ = .wrk j₀ (.clearBack u p q dg fd rs) := by
          rw [hst_j₀_eq, hwst]; rfl
        have hstat' : (run (net G) b h P σ (t + 1)).status j₀.succ = .transit r := by
          rw [hstat_j₀_eq, hwst]; simp [wrkAct, afterAct, net, hr_lt]
        have hp1_eq : p1MovesBefore (net G) b h n σ (t + 1) = p1MovesBefore (net G) b h n σ t + 1 :=
          p1MovesBefore_succ_eq_add_one _ _ _ _ _ _ ⟨⟨by rw [hσ]; exact hstat_j₀, r, by rw [hσ]; exact hstat'⟩, by rw [hσ]; dsimp only; rw [hinv.hwrk_st j₀, hwst]; trivial⟩
        refine teamInv_wrk_mk hinv j₀ (.clearBack u p q dg fd rs) hsec_st' hsec_pos' hsec_stat' hsec_bd'
          hst' hother_st hother_stat hother_pos hother_ent hother_bd hbd_j₀_lt
          (fun x hx => by rw [hwd_same x, hwa_same x]; exact hinv.hwrk_ch_off j₀ x hx)
          (tok_card_congr htk_same (hinv.hwrk_tok_card j₀)) (fun _ => hlb_zero')
          (fun hp => by cases hp) ?_ ?_ ?_
        · change WrkWalkInv G h b M hinv.emb j₀ (run (net G) b h P σ (t + 1)) (.clearBack u p q dg fd rs) _ _
          simp only [WrkWalkInv, hstat', hpos_j₀_eq]
          have hnb' : G.nbr (c.pos j₀.succ) r ≠ b := by cases rs with | nil => exact hwv_rest.2 | cons _ _ => exact hwv_rest.1
          exact Or.inr ⟨hr_lt, fun _ _ hc => (by cases hc), fun _ _ hc => (by cases hc),
            Or.inr ⟨hnb', hasgn, hlk_eq, hresv, hwv_rest, fun x => by rw [htk_same x]; exact htok0 x⟩⟩
        · intro hover; have hh0 := hinv.hhs hover j₀
          rcases hh0.2 with h1 | h2 | h3 | h4
          · rcases h1 with ⟨_, _, _, _, ⟨_, hw1, _⟩ | ⟨hw1, _⟩, _⟩ <;> rw [hwst] at hw1 <;> cases hw1
          · rcases h2 with ⟨_, _, _, hw1, _⟩; rw [hwst] at hw1; cases hw1
          · rcases h3 with ⟨_, _, _, _, hw1, _⟩; rw [hwst] at hw1; cases hw1
          · exact ⟨rfl, Or.inr (Or.inr (Or.inr ⟨h4.1, h4.2.1, h4.2.2.1, by rw [hwd_same h]; exact h4.2.2.2.1,
              by rw [hsec_bd' h]; exact h4.2.2.2.2.1, by rw [hsec_bd' h]; exact h4.2.2.2.2.2.1,
              by rw [hwa_same h]; exact h4.2.2.2.2.2.2.1, Or.inr ⟨fun _ _ hc => (by cases hc), fun _ _ hc => (by cases hc)⟩⟩))⟩
        · change p1MovesBefore (net G) b h n σ (t + 1) + effCredit n _ (.clearBack u p q dg fd rs) _ ≤ p1MovesBefore (net G) b h n σ t + effCredit n (c.status j₀.succ) (hinv.wst j₀) (hinv.assigned j₀).isSome
          rw [hp1_eq, hstat', hstat_j₀, hwst]; simp [effCredit, wrkCredit]; omega
      | nil =>
        rcases hwv with ⟨hpos_h, -⟩
        have hst' : (run (net G) b h P σ (t + 1)).state j₀.succ =
            .wrk j₀ (.sendReq ⟨encReqBits D (.res u p q dg fd), false⟩ .wantAck) := by
          rw [hst_j₀_eq, hwst]; rfl
        have hstat' : (run (net G) b h P σ (t + 1)).status j₀.succ = .here := by
          rw [hstat_j₀_eq, hwst]; rfl
        have hnot_p1 : ¬ IsP1Move c (run (net G) b h P σ (t + 1)) (σ t).1 := by
          rw [hσ]; dsimp only; rintro ⟨⟨-, p, hp⟩, _⟩; rw [hstat'] at hp; cases hp
        have hp1_eq := p1MovesBefore_succ_eq_self _ _ _ _ _ _ hnot_p1
        refine teamInv_wrk_mk hinv j₀ (.sendReq ⟨encReqBits D (.res u p q dg fd), false⟩ .wantAck)
          hsec_st' hsec_pos' hsec_stat' hsec_bd'
          hst' hother_st hother_stat hother_pos hother_ent hother_bd hbd_j₀_lt
          (fun x hx => by rw [hwd_same x, hwa_same x]; exact hinv.hwrk_ch_off j₀ x hx)
          (tok_card_congr htk_same (hinv.hwrk_tok_card j₀)) (fun _ => hlb_zero')
          (fun hp => by cases hp) ?_ ?_ ?_
        · change WrkWalkInv G h b M hinv.emb j₀ (run (net G) b h P σ (t + 1)) (.sendReq _ .wantAck) _ _
          simp only [WrkWalkInv, WrkWalkInvHere, hstat', hpos_j₀_eq]
          exact ⟨hpos_h, fun x => by rw [htk_same x]; exact htok0 x⟩
        · intro hover; have hh0 := hinv.hhs hover j₀
          rcases hh0.2 with h1 | h2 | h3 | h4
          · rcases h1 with ⟨_, _, _, _, ⟨_, hw1, _⟩ | ⟨hw1, _⟩, _⟩ <;> rw [hwst] at hw1 <;> cases hw1
          · rcases h2 with ⟨_, _, _, hw1, _⟩; rw [hwst] at hw1; cases hw1
          · rcases h3 with ⟨_, _, _, _, hw1, _⟩; rw [hwst] at hw1; cases hw1
          · refine ⟨rfl, Or.inl ⟨hstat', .res u p q dg fd, .wantAck, some ⟨encReqBits D (.res u p q dg fd), false⟩,
              Or.inl ⟨_, rfl, rfl⟩, ?_, by rw [hsec_bd' h]; exact h4.2.2.2.2.2.1,
              by rw [hwa_same h]; exact h4.2.2.2.2.2.2.1, h4.2.1, h4.2.2.1,
              Or.inr (Or.inr ⟨u, p, q, dg, fd, rfl, rfl, hasgn, hlk_eq, hresv⟩)⟩⟩
            rw [hwd_same h, hsec_bd' h, h4.2.2.2.1, h4.2.2.2.2.1, h4.1]; exact HsPhase.idle
        · change p1MovesBefore (net G) b h n σ (t + 1) + effCredit n _ (.sendReq _ .wantAck) _ ≤ p1MovesBefore (net G) b h n σ t + effCredit n (c.status j₀.succ) (hinv.wst j₀) (hinv.assigned j₀).isSome
          rw [hp1_eq, hstat', hstat_j₀, hwst]; simp [effCredit, wrkCredit]

/-- `TeamInv` holds at every step `t` of any execution of `teamProto`. -/
lemma teamInv_all {V : Type*} [Fintype V] {d D : ℕ} (G : PortGraph V D) (h b : V)
    (hhb : h ≠ b) (σ : ℕ → Fin (d + 2) × Bool) :
    ∀ t, TeamInv G h b σ t
  | 0 => teamInv_init G h b hhb σ
  | t + 1 => by
    have ih := teamInv_all G h b hhb σ t
    rcases hσ : σ t with ⟨i, fl⟩
    cases fl with
    | false =>
      exact teamInv_noop ih (by change step (net G) b _ _ (σ t) = _; rw [hσ]; rfl)
    | true =>
      cases i using Fin.cases with
      | zero => exact teamInv_step_sec ih hσ
      | succ j₀ => exact teamInv_step_wrk ih j₀ hσ

/-- For `h ≠ b` and every schedule `σ`, at every step `t` and for every agent `i`, the state of `i` in the `teamProto` run is owned by `i`: `teamOwner` of that state is `i` itself. -/
lemma team_own_all {V : Type*} [Fintype V] {d D : ℕ} (G : PortGraph V D) (h b : V)
    (hhb : h ≠ b) (σ : ℕ → Fin (d + 2) × Bool) (t : ℕ) (i : Fin (d + 2)) :
    teamOwner ((run (net G) b h (teamProto (Fintype.card V) d D) σ t).state i) = i := by
  rcases teamInv_all G h b hhb σ t with ⟨hinv⟩
  cases i using Fin.cases with
  | zero => rw [hinv.hsec_st]; rfl
  | succ j => rw [hinv.hwrk_st j]; rfl

/-- The first instant at which worker `j` runs Phase 2: it is at home, in the initial Phase 2 state,
and its labels are all zero. -/
lemma phase2_start {V : Type*} [Fintype V] {d D : ℕ} (G : PortGraph V D) (h b : V)
    (hhb : h ≠ b) (σ : ℕ → Fin (d + 2) × Bool) (j : Fin (d + 1)) {t₁ : ℕ} {lst₁ : LoneState D}
    (hst₁ : (run (net G) b h (teamProto (Fintype.card V) d D) σ t₁).state j.succ = .wrk j (.phase2 lst₁)) :
    ∃ t₀ ≤ t₁,
      (run (net G) b h (teamProto (Fintype.card V) d D) σ t₀).pos j.succ = h ∧
      (run (net G) b h (teamProto (Fintype.card V) d D) σ t₀).status j.succ = .here ∧
      (run (net G) b h (teamProto (Fintype.card V) d D) σ t₀).state j.succ = .wrk j (.phase2 .init) ∧
      (∀ x, getLab ((run (net G) b h (teamProto (Fintype.card V) d D) σ t₀).board x j.succ) = 0) ∧
      ∀ t lst, (run (net G) b h (teamProto (Fintype.card V) d D) σ t).state j.succ =
        .wrk j (.phase2 lst) → t₀ ≤ t := by
  have hex : ∃ t, ∃ lst, (run (net G) b h (teamProto (Fintype.card V) d D) σ t).state j.succ =
      .wrk j (.phase2 lst) := ⟨t₁, lst₁, hst₁⟩
  obtain ⟨lst, hl⟩ := Nat.find_spec hex
  rcases teamInv_all G h b hhb σ (Nat.find hex) with ⟨hinv⟩
  have hw : hinv.wst j = .phase2 lst := by
    have h1 := hinv.hwrk_st j; rw [hl] at h1; injection h1 with _ h1; exact h1.symm
  obtain ⟨t₀, ht₀, h1, h2, h3, h4⟩ := hinv.hwrk_p2 j (by rw [hw]; rfl)
  refine ⟨t₀, ht₀.trans (Nat.find_min' hex ⟨lst₁, hst₁⟩), h1, h2, h3, h4, fun t lst' ht => ?_⟩
  exact ht₀.trans (Nat.find_min' hex ⟨lst', ht⟩)

/-- Token budget holds at every step `t` and for every agent `i`. -/
lemma team_budget {V : Type*} [Fintype V] {d D : ℕ} (G : PortGraph V D) (h b : V)
    (h2 : TwoConnected G) (hhb : h ≠ b) (hdn : d + 1 ≤ Fintype.card V)
    (σ : ℕ → Fin (d + 2) × Bool) (t : ℕ) (i : Fin (d + 2)) :
    ∑ x : V, (run (net G) b h (teamProto (Fintype.card V) d D) σ t).board x i * (teamRadix d) ^ i.val ≤
      teamTau0 d := by
  rcases teamInv_all G h b hhb σ t with ⟨hinv⟩
  refine budget_of_shape h _ hinv.hbd_lt hinv.hsec_off hinv.hwrk_ch_off hinv.hwrk_tok_card ?_ i
  intro j
  by_cases hp2 : isPhase2 (hinv.wst j) = true
  · obtain ⟨t₀, ht₀, hpos₀, hst₀, hstate₀, hlab₀⟩ := hinv.hwrk_p2 j hp2
    have hproj := phase2_proj h2 hhb hdn j σ t₀ hpos₀ hst₀ hstate₀ hlab₀ (team_own_all G h b hhb σ) (t - t₀)
    have htsum : t₀ + (t - t₀) = t := Nat.add_sub_of_le ht₀
    rw [htsum] at hproj
    have hspec := ((loneProto_spec h2 hhb (Nat.succ_pos d) hdn).1 (projSched j t₀ σ) (t - t₀)).1
    have hbd_eq : (fun x => getLab ((run (net G) b h (teamProto (Fintype.card V) d D) σ t).board x j.succ)) =
        (run (net G) b h (loneProto (Fintype.card V) (d + 1) D) (projSched j t₀ σ) (t - t₀)).board :=
      funext hproj.2.2.2.2.2
    rw [← hbd_eq] at hspec
    exact hspec.2
  · have hlab0 := hinv.hwrk_lab_zero j (Bool.eq_false_iff.mpr hp2)
    simp [hlab0]

/-- Phase 1 total move bound: `p1MovesBefore ≤ 6 * n * ∑ deg`. -/
lemma team_p1Moves_le {V : Type*} [Fintype V] {d D : ℕ} (G : PortGraph V D) (h b : V)
    (hhb : h ≠ b) (σ : ℕ → Fin (d + 2) × Bool) (T : ℕ) :
    p1MovesBefore (net G) b h (Fintype.card V) σ T ≤ 6 * Fintype.card V * ∑ x : V, G.degree x := by
  rcases teamInv_all G h b hhb σ T with ⟨hinv⟩
  have hout_le := out_length_le_deg_sum hinv.hmap _ hinv.hout_nodup hinv.hout_valid
  have hcr := hinv.hcredit
  calc p1MovesBefore (net G) b h (Fintype.card V) σ T
      ≤ 6 * Fintype.card V * (secOut hinv.secSt).length := Nat.le_trans (Nat.le_add_right _ _) hcr
    _ ≤ 6 * Fintype.card V * ∑ x : V, G.degree x := Nat.mul_le_mul_left _ hout_le

/-- Phase 2 total move bound across all `d + 1` workers. -/
lemma team_p2Moves_le {V : Type*} [Fintype V] {d D : ℕ} (G : PortGraph V D) (h b : V)
    (h2 : TwoConnected G) (hhb : h ≠ b) (hdn : d + 1 ≤ Fintype.card V)
    (σ : ℕ → Fin (d + 2) × Bool) (T : ℕ) :
    ∑ j : Fin (d + 1), p2MovesBefore (net G) b h (Fintype.card V) σ j T ≤
      6 * Fintype.card V * ((∑ x : V, G.degree x) + Fintype.card V) +
        2 * (d + 1) * (∑ x : V, G.degree x) + 8 * (d + 1) * Fintype.card V := by
  set n := Fintype.card V
  set E := ∑ x : V, G.degree x
  have hper : ∀ j : Fin (d + 1),
      (d + 1) * p2MovesBefore (net G) b h n σ j T ≤
        6 * n * (E + n) + 2 * (d + 1) * E + 8 * (d + 1) * n := by
    intro j
    by_cases hex : ∃ t < T, (σ t).1 = j.succ ∧
        IsP2Move (run (net G) b h (teamProto n d D) σ t)
          (run (net G) b h (teamProto n d D) σ (t + 1)) j
    · obtain ⟨t₁, ht₁T, -, -, lst₁, hst₁⟩ := hex
      obtain ⟨t₀, ht₀t₁, hpos₀, hst₀, hstate₀, hlab₀, hmin⟩ := phase2_start G h b hhb σ j hst₁
      have hproj := phase2_proj h2 hhb hdn j σ t₀ hpos₀ hst₀ hstate₀ hlab₀ (team_own_all G h b hhb σ)
      have hspec := ((loneProto_spec h2 hhb (Nat.succ_pos d) hdn).1 (projSched j t₀ σ) (T - t₀)).2
      -- Every Phase 2 move of `j` before `T` happens at some `t ≥ t₀`, and is a move of the lone run
      have hcard_le : p2MovesBefore (net G) b h n σ j T ≤
          movesBefore (net G) b h (loneProto n (d + 1) D) (projSched j t₀ σ) (T - t₀) := by
        unfold p2MovesBefore movesBefore
        refine Finset.card_le_card_of_injOn (fun t => t - t₀) ?_ ?_
        · intro t ht
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ht ⊢
          obtain ⟨htT, hσt, ⟨hsh, p, hst'⟩, lst, hstj⟩ := ht
          have hle := hmin t lst hstj
          have e1 : t₀ + (t - t₀) = t := Nat.add_sub_of_le hle
          have e2 : t₀ + (t - t₀ + 1) = t + 1 := by omega
          have p1 := (hproj (t - t₀)).2.1
          have p2 := (hproj (t - t₀ + 1)).2.1
          rw [e1] at p1; rw [e2] at p2
          exact ⟨by omega, p1.symm.trans hsh, p, p2.symm.trans hst'⟩
        · intro x hx y hy hxy
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hx hy hxy
          obtain ⟨-, -, -, lx, hlx⟩ := hx
          obtain ⟨-, -, -, ly, hly⟩ := hy
          have := hmin x lx hlx; have := hmin y ly hly; omega
      exact (Nat.mul_le_mul_left (d + 1) hcard_le).trans hspec
    · have hzero : p2MovesBefore (net G) b h n σ j T = 0 := by
        unfold p2MovesBefore
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro t ht ⟨h1, h2⟩
        exact hex ⟨t, Finset.mem_range.mp ht, h1, h2⟩
      rw [hzero]; simp
  have hsum : (d + 1) * ∑ j : Fin (d + 1), p2MovesBefore (net G) b h n σ j T ≤
      (d + 1) * (6 * n * (E + n) + 2 * (d + 1) * E + 8 * (d + 1) * n) := by
    rw [Finset.mul_sum]
    calc ∑ j : Fin (d + 1), (d + 1) * p2MovesBefore (net G) b h n σ j T
        ≤ ∑ _j : Fin (d + 1), (6 * n * (E + n) + 2 * (d + 1) * E + 8 * (d + 1) * n) :=
          Finset.sum_le_sum fun j _ => hper j
      _ = (d + 1) * (6 * n * (E + n) + 2 * (d + 1) * E + 8 * (d + 1) * n) := by simp
  exact Nat.le_of_mul_le_mul_left hsum (Nat.succ_pos d)

end TeamProof

end MobilityMatters.Survey.BlackHoleSearch.TokensLargeGraphs

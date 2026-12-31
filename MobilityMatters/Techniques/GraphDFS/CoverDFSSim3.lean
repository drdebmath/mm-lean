module

public import MobilityMatters.Techniques.GraphDFS.CoverDFSSim2

@[expose] public section

/-!
# The covering DFS, simulation (3): the rounds `≡ 1, 2` and the first round
-/

namespace MobilityMatters.Survey.Dispersion.CoverSim

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Dispersion.CoverDFS
open MobilityMatters.Survey.Dispersion.CoverAbs

variable {n D k : ℕ}

section rounds
variable (C : Ctx n D k) (σ : LS n D k)

/-- For a round index `r < 4`, the record `recR C σ r a` of every agent `a` carries the clock value `r`. -/
theorem clk_recR (r : ℕ) (hr : r < 4) (a : Fin k) : (recR C σ r a).clk = r := by
  rcases h : σ.home a with _ | x
  · rw [recR_free C σ h]
    by_cases h0 : r = 0
    · subst h0; rfl
    · rw [if_neg h0]
      rcases probePort C σ a with _ | p
      · dsimp only; split_ifs with h3
        · subst h3; rfl
        · rfl
      · rfl
  · rw [recR_set C σ h]
    split_ifs <;> simp only [setRec] <;> omega

/-- In a round `r ≠ 2`, agent `i` observes a settled (`set = true`) record exactly when some other agent `b ≠ i` has home at the node where `i` stands (`posR C σ r i`). -/
theorem exists_set_obs (r : ℕ) (hr : r ≠ 2) (i : Fin k) :
    (∃ a ∈ obs C (posR C σ r) (recR C σ r) i, a.2.set = true) ↔
      ∃ b, b ≠ i ∧ σ.home b = some (posR C σ r i) := by
  rw [exists_obs]; exact settled_at C σ r hr i _

/-- In round 2, agent `i` observes a settled record exactly when some other agent `b ≠ i` has a home `y` whose settled-agent position `setPos2 C σ y` equals the node where `i` stands. -/
theorem exists_set_obs2 (i : Fin k) :
    (∃ a ∈ obs C (posR C σ 2) (recR C σ 2) i, a.2.set = true) ↔
      ∃ b y, b ≠ i ∧ σ.home b = some y ∧ setPos2 C σ y = posR C σ 2 i := by
  rw [exists_obs]; exact settled_at2 C σ i _

/-- If the node `x` has a covering port `q` (`cov = some q`) and its `stp` flag is `false`, then `setPos2 C σ x` is the neighbour of `x` through port `q`. -/
theorem setPos2_of_cov {x : Fin n} {q : Fin D} (hc : (σ.sd x).cov = some q)
    (hs : (σ.sd x).stp = false) : setPos2 C σ x = C.G.nbr x q := by
  unfold setPos2; rw [hc]; simp [hs]

/-- If every covering port at node `x` comes with `stp = true` (in particular when there is none), then `setPos2 C σ x = x`: the settled agent stays at `x`. -/
theorem setPos2_of_not {x : Fin n} (h : ∀ q, (σ.sd x).cov = some q → (σ.sd x).stp = true) :
    setPos2 C σ x = x := by
  unfold setPos2
  rcases hc : (σ.sd x).cov with _ | q
  · rfl
  · simp [h q hc]

/-- The parent port read off the unique visiting coverer. -/
theorem actPu_eq (hI : SInv C σ) {y : Fin n} {q : Fin D} (hy : Act σ y q)
    (hyq : C.G.nbr y q = σ.head) : actPu C σ = some (C.G.rev y q).val := by
  have key : ∀ (y0 : Fin n) (q0 : Fin D), Act σ y0 q0 → C.G.nbr y0 q0 = σ.head →
      (C.G.rev y0 q0).val = (C.G.rev y q).val := by
    intro y0 q0 h h'
    obtain ⟨rfl, rfl⟩ := cov_unique hI h.1 h.2.1 hy.1 hy.2.1 (h'.trans hyq.symm)
    rfl
  have hex : ∃ x q, Act σ x q ∧ C.G.nbr x q = σ.head := ⟨y, q, hy, hyq⟩
  unfold actPu
  rw [dif_pos hex]
  have h2 := Classical.choose_spec (Classical.choose_spec hex)
  exact congrArg some (key _ _ h2.1 h2.2)

/-! ## The round `≡ 1` -/

/-- The round `≡ 1` is a correct simulation step: `RoundOK` holds from the round-1 positions and records to the round-2 positions and records. The proof splits on whether agent `i` is free (probing a port, or idle) or settled at a home node. -/
theorem round1 :
    RoundOK C (posR C σ 1) (recR C σ 1) (posR C σ 2) (recR C σ 2) := by
  intro i
  unfold out
  rcases hh : σ.home i with _ | x
  · rw [rule_free (set_recR_free C σ hh 1) 1 (clk_recR C σ 1 (by omega) i)]
    simp only [one_ne_zero, ↓reduceIte]
    have hp1 := posR_free C σ hh 1
    have hp2 := posR_free C σ hh 2
    have hr1 := recR_free C σ hh 1
    have hr2 := recR_free C σ hh 2
    simp only [↓reduceIte, Nat.reduceEqDiff, true_or, or_true] at hp1 hp2 hr1 hr2
    rcases hp : probePort C σ i with _ | p
    · rw [hp] at hp1 hp2 hr1 hr2
      dsimp only at hp1 hp2 hr1 hr2
      rw [hp1, hp2, hr1, hr2]
      unfold free1
      simp [grpRec, tick, toAct, moveTo]
    · rw [hp] at hp1 hp2 hr1 hr2
      dsimp only at hp1 hp2 hr1 hr2
      have hset := exists_set_obs C σ 1 (by omega) i
      rw [hp1] at hset
      rw [hp1, hp2, hr1, hr2]
      unfold free1
      simp only [Option.isSome_some, ↓reduceIte]
      refine ⟨by simp [toAct, moveTo], ?_⟩
      have : decide (∃ a ∈ obs C (posR C σ 1) (recR C σ 1) i, a.2.set = true) =
          decide (σ.occ (C.G.nbr σ.head p)) := by
        apply decide_eq_decide.2
        rw [hset]
        constructor
        · rintro ⟨b, -, hb⟩; exact ⟨b, hb⟩
        · rintro ⟨b, hb⟩
          refine ⟨b, ?_, hb⟩
          rintro rfl; rw [hh] at hb; cases hb
      rw [this]
      rfl
  · rw [rule_set (set_recR_set C σ hh 1)]
    rw [recR_set C σ hh 1, recR_set C σ hh 2]
    simp only [one_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
    rw [setRule_clk _ 1 rfl]
    simp only [one_ne_zero, ↓reduceIte]
    rw [posR_set C σ hh, posR_set C σ hh]
    simp only [↓reduceIte, Nat.reduceEqDiff]
    refine ⟨?_, rfl⟩
    rcases hc : (σ.sd x).cov with _ | q
    · rw [setPos2_of_not C σ (by intro q hq; rw [hc] at hq; cases hq)]
      simp [setRec, oN, hc, toAct, moveTo]
    · rcases hs : (σ.sd x).stp with _ | _
      · rw [setPos2_of_cov C σ hc hs]
        simp only [setRec, oN, hc, hs, Option.map_some, Option.isSome_some, Option.getD_some,
          and_self, ↓reduceIte]
        rw [toAct_leave]; rfl
      · rw [setPos2_of_not C σ (by intro q' _; exact hs)]
        simp [setRec, oN, hc, hs, toAct, moveTo]

/-! ## The round `≡ 2` -/

/-- Under the invariant `SInv C σ`, the round `≡ 2` is a correct simulation step: `RoundOK` holds from the round-2 positions and records to the round-3 ones. A free agent on the head reads the parent port of the unique visiting coverer (`actPu`), and a prober returns while testing whether the probed node is seen; settled agents follow the cov/stp case analysis. -/
theorem round2 (hI : SInv C σ) :
    RoundOK C (posR C σ 2) (recR C σ 2) (posR C σ 3) (recR C σ 3) := by
  intro i
  unfold out
  rcases hh : σ.home i with _ | x
  · rw [rule_free (set_recR_free C σ hh 2) 2 (clk_recR C σ 2 (by omega) i)]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
    have hp2 := posR_free C σ hh 2
    have hp3 := posR_free C σ hh 3
    have hr2 := recR_free C σ hh 2
    have hr3 := recR_free C σ hh 3
    simp only [↓reduceIte, Nat.reduceEqDiff, or_true, or_false] at hp2 hp3 hr2 hr3
    rcases hp : probePort C σ i with _ | p
    · -- a free agent on the head reads the visiting coverer
      rw [hp] at hp2 hr2 hr3
      dsimp only at hp2 hr2 hr3
      have hv : (vOf (obs C (posR C σ 2) (recR C σ 2) i)).bind St.pu = actPu C σ := by
        by_cases hex : ∃ y q, Act σ y q ∧ C.G.nbr y q = σ.head
        · obtain ⟨y, q, ⟨hy, hq, hs⟩, hyq⟩ := hex
          obtain ⟨b, hb⟩ := hy
          have hvis : vOf (obs C (posR C σ 2) (recR C σ 2) i) =
              some (setRec C σ y 2 (σ.sd y).lcu (σ.sd y).stp) := by
            apply vOf_some
            · rw [exists_obs]
              refine ⟨b, ?_, ?_, ?_⟩
              · rintro rfl; rw [hh] at hb; cases hb
              · rw [posR_set C σ hb, hp2, if_pos rfl, setPos2_of_cov C σ hq hs, hyq]
              · rw [recR_set C σ hb]; simp [setRec, oN, hq, hs]
            · rw [forall_obs]
              intro a _ hpa hset hcov hstp
              rcases ha : σ.home a with _ | y'
              · rw [set_recR_free C σ ha] at hset; cases hset
              · rw [recR_set C σ ha] at hcov hstp ⊢
                simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff] at hcov hstp ⊢
                simp only [setRec, oN] at hcov hstp
                obtain ⟨q', hq'⟩ := Option.isSome_iff_exists.1 (by simpa using hcov)
                rw [posR_set C σ ha, hp2, if_pos rfl, setPos2_of_cov C σ hq' hstp] at hpa
                have := cov_unique hI ⟨a, ha⟩ hq' ⟨b, hb⟩ hq (hpa.trans hyq.symm)
                obtain ⟨rfl, rfl⟩ := this
                rfl
          rw [hvis, actPu_eq C σ hI ⟨⟨b, hb⟩, hq, hs⟩ hyq]
          simp only [Option.bind_some, setRec, hq, Option.map_some]
        · rw [vOf_none]
          · unfold actPu; rw [dif_neg hex]; rfl
          · rintro ⟨a, ha, hset, hcov, hstp⟩
            apply hex
            obtain ⟨b, -, hpb, rfl⟩ := (mem_obs C _ _ i a).1 ha
            rcases hb : σ.home b with _ | y
            · rw [set_recR_free C σ hb] at hset; cases hset
            · simp only [recR_set C σ hb, OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff,
                setRec, oN] at hcov hstp
              obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 (by simpa using hcov)
              rw [posR_set C σ hb, hp2, if_pos rfl, setPos2_of_cov C σ hq hstp] at hpb
              exact ⟨y, q, ⟨⟨b, hb⟩, hq, hstp⟩, hpb⟩
      rw [hp2, hp3, hr2, hr3]
      unfold free2
      simp only [grpRec, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by simp [toAct, moveTo], ?_⟩
      rw [hv]
      rfl
    · -- a prober comes back
      rw [hp] at hp2 hr2 hr3
      dsimp only at hp2 hr2 hr3
      obtain ⟨-, -, -, hplt⟩ := probePort_spec C σ hp
      have hset := exists_set_obs2 C σ i
      rw [hp2, hp3, hr2, hr3]
      rw [hp2] at hset
      unfold free2
      simp only [Option.isSome_some, ↓reduceIte]
      refine ⟨?_, ?_⟩
      · rw [toAct_leave]; exact nbr_rev C.G hplt
      · have : decide (∃ a ∈ obs C (posR C σ 2) (recR C σ 2) i, a.2.set = true) =
            decide (Seen2 C σ (C.G.nbr σ.head p)) := by
          apply decide_eq_decide.2
          rw [hset]
          constructor
          · rintro ⟨b, y, -, hb, hy⟩; exact ⟨y, ⟨b, hb⟩, hy⟩
          · rintro ⟨y, ⟨b, hb⟩, hy⟩
            refine ⟨b, y, ?_, hb, hy⟩
            rintro rfl; rw [hh] at hb; cases hb
        rw [this]
        rfl
  · rw [rule_set (set_recR_set C σ hh 2)]
    rw [recR_set C σ hh 2, recR_set C σ hh 3]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
    rw [setRule_clk _ 2 rfl]
    simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.reduceEqDiff]
    rw [posR_set C σ hh, posR_set C σ hh]
    simp only [↓reduceIte, Nat.reduceEqDiff]
    have hpre := pre_stp (C := C) (σ := σ) x
    rcases hc : (σ.sd x).cov with _ | q
    · rw [hc] at hpre
      rw [setPos2_of_not C σ (by intro q hq; rw [hc] at hq; cases hq)]
      simp only [setRec, oN, hc, Option.map_none, Option.isSome_none, Bool.false_eq_true,
        false_and, ↓reduceIte, hpre, Bool.or_false]
      exact ⟨rfl, rfl⟩
    · rw [hc] at hpre
      rcases hs : (σ.sd x).stp with _ | _
      · rw [hs] at hpre
        have hox : σ.occ x := ⟨i, hh⟩
        obtain ⟨hqd, -, -⟩ := hI.cov x q hox hc
        have hw := setPos2_of_cov C σ hc hs
        have hset := exists_set_obs2 C σ i
        rw [posR_set C σ hh, if_pos rfl, hw] at hset
        rw [hw]
        simp only [setRec, oN, hc, hs, Option.map_some, Option.isSome_some, Option.getD_some,
          and_self, ↓reduceIte]
        refine ⟨?_, ?_⟩
        · rw [toAct_leave]; exact nbr_rev C.G hqd
        · have : decide (∃ a ∈ obs C (posR C σ 2) (recR C σ 2) i, a.2.set = true) =
              decide (σ.occ (C.G.nbr x q)) := by
            apply decide_eq_decide.2
            rw [hset]
            constructor
            · rintro ⟨b, y, hbi, hb, hy⟩
              by_cases hyy : (∀ q', (σ.sd y).cov = some q' → (σ.sd y).stp = true)
              · rw [setPos2_of_not C σ hyy] at hy
                exact ⟨b, hy ▸ hb⟩
              · push_neg at hyy
                obtain ⟨q', hq', hs'⟩ := hyy
                have hs'' : (σ.sd y).stp = false := by simpa using hs'
                rw [setPos2_of_cov C σ hq' hs''] at hy
                obtain ⟨rfl, -⟩ := cov_unique hI ⟨b, hb⟩ hq' hox hc hy
                exact absurd (hI.inj b i y hb hh) hbi
            · rintro ⟨b, hb⟩
              refine ⟨b, C.G.nbr x q, ?_, hb, ?_⟩
              · rintro rfl
                rw [hh] at hb
                exact C.hloop x q hqd (Option.some.inj hb).symm
              · apply setPos2_of_not
                intro q' hq'
                rw [hI.covF x q hox hc ⟨b, hb⟩] at hq'; cases hq'
          rw [this, hpre]
          rfl
      · rw [hs] at hpre
        rw [setPos2_of_not C σ (by intro q' _; exact hs)]
        simp only [setRec, oN, hc, hs, Option.map_some, Option.isSome_some, Bool.true_eq_false,
          and_false, ↓reduceIte, hpre, Bool.true_or]
        exact ⟨rfl, rfl⟩

end rounds

/-! ## The first round -/

/-- In the initial state `init C`, the home of agent `a` is the root if `a` is the minimal-label agent `a0 C`, and none otherwise. -/
theorem init_home {C : Ctx n D k} (a : Fin k) :
    (init C).home a = if a = a0 C then some C.root else none := rfl

/-- The agent `a0 C` has a label at most that of every agent `b`. -/
theorem a0_min (C : Ctx n D k) (b : Fin k) : C.lab (a0 C) ≤ C.lab b :=
  (Classical.choose_spec ((Finset.univ : Finset (Fin k)).exists_min_image C.lab
    ⟨⟨0, C.hk⟩, Finset.mem_univ _⟩)).2 b (Finset.mem_univ _)

/-- The first round is a correct simulation step: from all agents at the root with empty records, `RoundOK` holds to the round-1 positions and records of the initial state `init C`. The minimal-label agent settles at the root; the others take ranks and probe ports in order of label, or stay idle if no port remains. -/
theorem round_init (C : Ctx n D k) :
    RoundOK C (fun _ => C.root) (fun _ => ({} : St)) (posR C (init C) 1) (recR C (init C) 1) := by
  intro i
  unfold out
  rw [rule_free (me := (C.lab i, ({} : St))) rfl 0 rfl, if_pos rfl]
  have hrk := rk_eq C (fun _ => C.root) (fun _ => ({} : St)) i
  simp only [true_and] at hrk
  unfold free0
  rw [hrk]
  simp only [↓reduceIte]
  have hall : ∀ b, b ∈ (Finset.univ : Finset (Fin k)) → C.lab (a0 C) ≤ C.lab b :=
    fun b _ => a0_min C b
  by_cases hi : i = a0 C
  · subst hi
    have h0 : (Finset.univ.filter (fun a : Fin k => C.lab a < C.lab (a0 C))).card = 0 :=
      (rank_zero_iff C Finset.univ (Finset.mem_univ (a0 C)) (Finset.mem_univ _) hall).2 rfl
    rw [if_pos h0]
    have hh : (init C).home (a0 C) = some C.root := by rw [init_home, if_pos rfl]
    rw [posR_set C _ hh, recR_set C _ hh]
    simp only [↓reduceIte, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, one_ne_zero]
    refine ⟨by simp [toAct, moveTo], rfl⟩
  · have hne : (Finset.univ.filter (fun a : Fin k => C.lab a < C.lab i)).card ≠ 0 := fun h =>
      hi ((rank_zero_iff C Finset.univ (Finset.mem_univ i) (Finset.mem_univ _) hall).1 h)
    rw [if_neg hne]
    have hh : (init C).home i = none := by rw [init_home, if_neg hi]
    have hk1 : k ≠ 1 := by
      intro hk; subst hk; exact hi (Subsingleton.elim _ _)
    have hmode : (init C).mode = .scan := by
      show (if k = 1 then Mode.tdown else Mode.scan) = .scan; rw [if_neg hk1]
    have hocc : (init C).occ C.root := ⟨a0 C, by rw [init_home, if_pos rfl]⟩
    have he : (init C).e = 0 := by
      show (if (init C).occ C.root then 0 else 1) = 0; rw [if_pos hocc]
    have hrank : rank C (init C) i + 1 =
        (Finset.univ.filter (fun a : Fin k => C.lab a < C.lab i)).card := by
      unfold rank LS.freeS
      have hl : C.lab (a0 C) < C.lab i := lt_of_le_of_ne (a0_min C i)
        (fun h => hi (C.hlab h).symm)
      have : Finset.univ.filter (fun a : Fin k => C.lab a < C.lab i) =
          insert (a0 C) ((Finset.univ.filter (fun a => (init C).home a = none)).filter
            (fun b => C.lab b < C.lab i)) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, init_home]
        by_cases ha : a = a0 C
        · subst ha; simp [hl]
        · simp [ha]
      rw [this, Finset.card_insert_of_notMem (by simp [init_home])]
    have hp1 := posR_free C (init C) hh 1
    have hr1 := recR_free C (init C) hh 1
    simp only [↓reduceIte, Nat.reduceEqDiff, true_or, one_ne_zero] at hp1 hr1
    rw [hp1, hr1]
    have hb : (init C).base = 0 := rfl
    have hhead : (init C).head = C.root := rfl
    have hsub : (Finset.univ.filter (fun a : Fin k => C.lab a < C.lab i)).card
        - 1 = rank C (init C) i := by omega
    rw [hsub]
    unfold probe
    by_cases hlt : rank C (init C) i < deg C C.root
    · have hpp : probePort C (init C) i =
          some ⟨rank C (init C) i, lt_of_lt_of_le hlt (C.G.degree_le _)⟩ := by
        unfold probePort
        rw [dif_pos ⟨hmode, by omega, by rw [hb, he, hhead]; simpa using hlt⟩]
        congr 2; rw [hb, he]; simp
      rw [hpp, if_pos hlt]
      refine ⟨?_, ?_⟩
      · rw [hhead]
        exact congrArg (moveTo C.G C.root)
          (toAct_leave ⟨rank C (init C) i, lt_of_lt_of_le hlt (C.G.degree_le _)⟩)
      · rw [arrN_of_lt (C.G.rev C.root) (lt_of_lt_of_le hlt (C.G.degree_le _)), hhead]
        simp [grpRec, tick, hmode, modeCode, hb]
        exact ⟨rfl, rfl, rfl⟩
    · have hpp : probePort C (init C) i = none := by
        rw [probePort_none_iff]
        rintro ⟨-, -, h⟩
        rw [hb, he, hhead] at h
        exact hlt (by simpa using h)
      rw [hpp, if_neg hlt]
      refine ⟨by rw [hhead]; simp [toAct, moveTo], ?_⟩
      simp [idle, grpRec, tick, hmode, modeCode, hb]
      exact ⟨rfl, rfl, rfl⟩

end MobilityMatters.Survey.Dispersion.CoverSim

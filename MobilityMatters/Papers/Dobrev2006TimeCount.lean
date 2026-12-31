module

public import MobilityMatters.Papers.Dobrev2006TimeSim

@[expose] public section

/-!
# When the game ends: no solution before its end, and the count of the moves

(`proof/bhs-time-lower-bound.md`, §4, Case 2.)
-/

namespace MobilityMatters.Papers.Dobrev2006TimeLower

open MobilityMatters.Graphs.AgentsRound MobilityMatters.Papers.BlackHoleModel

variable {M d : ℕ}

section Early

variable (hcF : (cF M d).Ok) {S W : Type*} {k : ℕ} (P : Protocol S W d) (F : ℕ) (hk : 0 < k)
  (hF : F + 4 ≤ 2 * M) (hF1 : 1 ≤ F)
include hF hF1

/-- The reads of an agent in transit, during the game, are those of the final graph. -/
lemma nbr_dinf' (t : ℕ) (hnE : ¬ Ended F (vrun hcF P F hk t).ph) (i : Fin k) (p : Fin d)
    (hp : (vrun hcF P F hk t).cfg.status i = .transit p) :
    (vnet hcF (dinf hcF P F hk)).nbr ((vrun hcF P F hk t).cfg.pos i) p =
      (vnet hcF (vrun hcF P F hk t).dec).nbr ((vrun hcF P F hk t).cfg.pos i) p := by
  have hg := (inv_vrun hcF P F hk hF hF1 t).game hnE
  apply vnet_nbr_congr
  set x := (vrun hcF P F hk t).cfg.pos i
  by_cases hxc : ChordP x
  · by_cases hdx : (vrun hcF P F hk t).dec x = none
    · right
      have hxo : openP (vrun hcF P F hk t).ph x := by
        rcases hg.pos i with h1 | h1
        · exact absurd hdx (hg.decK x hxc h1)
        · exact h1
      by_contra hp0
      exact hg.lab0 i p hp hxo hxc hp0 hdx
    · left; intro; exact hubOf_dinf hcF P F hk t x hdx
  · left; intro h; exact absurd h hxc

/-- **During the game the goal is not met**: the far right hub is never reached, so a solved
configuration with the black hole at `bh` would give a wrong output with the black hole there. -/
theorem not_solved_early
    (hsolve : ∀ b : Nd M d, b ≠ .home →
      SolvesCover (ring (cF M d) (hubOf (dinf hcF P F hk)) hcF) .home b P k)
    (T : ℕ) (hT : ¬ Ended F (vrun hcF P F hk T).ph) :
    ¬ SolvedCover (vnet hcF (dinf hcF P F hk)) .bh
      (run (vnet hcF (dinf hcF P F hk)) .bh .home P (σF hcF P F hk) T) := by
  have hM := hcF.hM; have hd := hcF.hd
  intro hsol
  set NF := vnet hcF (dinf hcF P F hk) with hNF
  set u : Nd M d := (cF M d).gu with hu
  have hu1 : u ≠ .home := by rw [hu, cF_gu hM hd]; simp
  have hu2 : (Nd.bh : Nd M d) ≠ u := by rw [hu, cF_gu hM hd]; simp
  obtain ⟨σ', hσ', hno⟩ := transfer_by NF NF .bh .home u .home P (CoversSafe NF) (CoversSafe NF)
    id id rfl (σF hcF P F hk) T (fun t _ _ _ => ⟨fun y h => h, rfl, rfl⟩) (by
      intro t ht p hb hp hne
      rw [agree hcF P F hk hF hF1 t] at hp hne ⊢
      have hnE : ¬ Ended F (vrun hcF P F hk t).ph := fun h => hT (ended_mono hcF P F hk (by omega) h)
      have hg := (inv_vrun hcF P F hk hF hF1 t).game hnE
      have hbd := bounds_of F _ (inv_vrun hcF P F hk hF hF1 t).shape hnE hF
      have hnb : ¬ Blocked F (vrun hcF P F hk t).ph (vrun hcF P F hk t).dec (vrun hcF P F hk t).cfg
          (σF hcF P F hk t).1 := by
        have := hb; simp only [σF, ev, decide_eq_true_eq] at this; exact this
      obtain ⟨-, hdr⟩ := hg.tr _ p hp
      have hz : KO (vrun hcF P F hk t).ph
          ((vnet hcF (vrun hcF P F hk t).dec).nbr ((vrun hcF P F hk t).cfg.pos (σF hcF P F hk t).1) p) := by
        rcases hdr with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | h3
        · exact absurd ⟨hnE, Or.inl ⟨p, hp, h1, by rw [yLab_eq]; exact h2⟩⟩ hnb
        · exact absurd ⟨hnE, Or.inr ⟨p, hp, h1, h2⟩⟩ hnb
        · exact h3.1
      refine ⟨rfl, rfl, ?_⟩
      show NF.nbr ((vrun hcF P F hk t).cfg.pos (σF hcF P F hk t).1) p ≠ u
      rw [hNF, nbr_dinf' hcF P F hk hF hF1 t hnE _ p hp]
      exact (KO_ne hM hd _ hbd hz).2.2.2.1) hsol (by
      obtain ⟨⟨i, hi⟩, hall⟩ := hsol
      obtain ⟨out, hdn, hcov⟩ := hall i hi
      exact ⟨i, out, hdn, fun h => hu2 (coversSafe_decodes NF _ _ _ _ hcov h)⟩)
  obtain ⟨-, hs'⟩ := hsolve u hu1
  obtain ⟨T', hT'⟩ := hs' σ' hσ'
  exact hno T' hT'

end Early

/-! ## The cell index moves by at most one per departure -/

/-- The cell index of a cell node. -/
def idxC (s : Bool) (j : ℕ) : ℤ := if s then -((j : ℤ) + 1) else (j : ℤ) + 1

section Idx

variable (hM : 1 ≤ M) (hd : 4 ≤ d)
include hM hd

omit hd in
lemma idx_nd (s : Bool) {j o : ℕ} (hj : j < M) (ho : o < d) : idx (nd s j o : Nd M d) = idxC s j := by
  rw [nd_eq s hj ho]; cases s <;> simp [idx, idxC]

lemma idx_inN (s : Bool) {j o : ℕ} (hj : j < M) (ho : o < d) :
    |idx (inN s j o : Nd M d) - idxC s j| ≤ 1 := by
  unfold inN
  split_ifs with h1 h2
  · rw [idx_nd hM s hj (by omega)]; simp
  · rw [idx_nd hM s (by omega) (by omega)]; unfold idxC
    cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> push_cast [Nat.cast_sub (show 1 ≤ j by omega)] <;>
      rw [abs_le] <;> constructor <;> linarith
  · have : j = 0 := by omega
    subst this; unfold idxC; cases s <;> simp [idx]

lemma idx_outN (s : Bool) {j o : ℕ} (hj : j + 1 < M) (ho : o < d) :
    |idx (outN s j o : Nd M d) - idxC s j| ≤ 1 := by
  unfold outN
  by_cases h1 : o + 1 < d
  · rw [if_pos h1, idx_nd hM s (by omega) h1]; simp
  · rw [if_neg h1, if_pos hj, idx_nd hM s hj (by omega)]; unfold idxC
    cases s <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;> push_cast <;>
      rw [abs_le] <;> constructor <;> linarith

/-- **A link of a node whose cell is not the last moves the cell index by at most one.** -/
lemma idx_nb (hub : Nd M d → Bool) (x : Nd M d)
    (hx : x = .home ∨ ∃ s j o, x = .cell s j o ∧ j.val + 1 < M) (z : Nd M d)
    (hz : z ∈ nb (cF M d) hub x) : |idx z - idx x| ≤ 1 := by
  rcases hx with rfl | ⟨s, j, o, rfl, hj⟩
  · rw [nb_home hM hd] at hz
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl <;> rw [idx_nd hM _ (by omega) (by omega)] <;> simp [idxC, idx]
  · have hx : idx (Nd.cell s j o : Nd M d) = idxC s j.val := by cases s <;> simp [idx, idxC]
    rw [hx]
    have hin := idx_inN hM hd s j.isLt o.isLt
    have hout := idx_outN hM hd s hj o.isLt
    by_cases h1 : o.val + 2 < d
    · rw [nb_chord hM hd hub s j o h1] at hz
      simp only [List.mem_cons] at hz
      split_ifs at hz <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hz <;>
        rcases hz with rfl | rfl | rfl <;>
        first | exact hin | exact hout | (rw [idx_nd hM s j.isLt (by omega)]; simp)
    · by_cases h2 : o.val + 2 = d
      · rw [nb_ps hM hd hub s j o h2] at hz
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with rfl | rfl
        · exact hin
        · exact hout
      · rw [nb_hub hM hd hub s j o (by omega)] at hz
        simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_range,
          List.not_mem_nil, or_false] at hz
        rcases hz with rfl | ⟨o', ho', rfl⟩ | rfl
        · exact hin
        · rw [idx_nd hM s j.isLt (by omega)]; simp
        · exact hout

/-- The nodes of `KO` are not in the last cells. -/
lemma KO_cellbound (ph : Ph) (hb : ph.a + 1 < M ∧ ph.c + 1 < M) {x : Nd M d} (hx : KO ph x) :
    x = .home ∨ ∃ s j o, x = .cell s j o ∧ j.val + 1 < M := by
  have hside : ∀ s, ph.side s + 1 < M := by intro s; unfold Ph.side; split_ifs <;> omega
  have hjo := jo_lt hM hd ph hb
  cases x with
  | home => exact Or.inl rfl
  | bh => rcases hx with h | h <;> cases h
  | cell s j o =>
    right; refine ⟨s, j, o, rfl, ?_⟩
    rcases hx with h | h
    · have := hside s; simp only [inK] at h; omega
    · obtain ⟨-, h1, -⟩ := h; omega

end Idx

/-! ## Where an agent is headed -/

/-- A move: the agent leaves its node (as `Assemble.BlackHole.IsMove`). -/
def IsMv {S W : Type*} {k : ℕ} (c c' : Config (Nd M d) S W d k) (i : Fin k) : Prop :=
  c.status i = .here ∧ ∃ p, c'.status i = .transit p

/-- The node an agent is at, or the end of the link it travels on. -/
noncomputable def vp {S W : Type*} {k : ℕ} (N : Net (Nd M d) d) (c : Config (Nd M d) S W d k)
    (i : Fin k) : Nd M d :=
  match c.status i with
  | .transit p => N.nbr (c.pos i) p
  | _ => c.pos i

section Headed

variable (hcF : (cF M d).Ok) {S W : Type*} {k : ℕ} (P : Protocol S W d) (F : ℕ) (hk : 0 < k)
  (hF : F + 4 ≤ 2 * M) (hF1 : 1 ≤ F)
include hF hF1

/-- The execution on the final graph. -/
noncomputable abbrev R (t : ℕ) : Config (Nd M d) S W d k :=
  run (vnet hcF (dinf hcF P F hk)) .bh .home P (σF hcF P F hk) t

/-- The moves of the agent `a` in `[t, t')`. -/
noncomputable def movesIn (a : Fin k) (t t' : ℕ) : ℕ := by
  classical
  exact ((Finset.Ico t t').filter (fun s => (σF hcF P F hk s).1 = a ∧
    IsMv (R hcF P F hk s) (R hcF P F hk (s + 1)) a)).card

omit hF hF1 in
lemma vp_of_not_transit (N : Net (Nd M d) d) (c : Config (Nd M d) S W d k) (i : Fin k)
    (h : ∀ p, c.status i ≠ .transit p) : vp N c i = c.pos i := by
  unfold vp; split
  · rename_i p hp; exact absurd hp (h p)
  · rfl

/-- **One step moves the target cell of an agent by at most one, and only by a departure.** -/
lemma vp_step (t : ℕ) (hnE : ¬ Ended F (vrun hcF P F hk t).ph) (a : Fin k) :
    |idx (vp (vnet hcF (dinf hcF P F hk)) (R hcF P F hk (t + 1)) a) -
        idx (vp (vnet hcF (dinf hcF P F hk)) (R hcF P F hk t) a)| ≤ 1 ∧
      (idx (vp (vnet hcF (dinf hcF P F hk)) (R hcF P F hk (t + 1)) a) ≠
        idx (vp (vnet hcF (dinf hcF P F hk)) (R hcF P F hk t) a) →
        (σF hcF P F hk t).1 = a ∧ IsMv (R hcF P F hk t) (R hcF P F hk (t + 1)) a) := by
  have hM := hcF.hM; have hd := hcF.hd
  set NF := vnet hcF (dinf hcF P F hk) with hNF
  have hR : R hcF P F hk t = (vrun hcF P F hk t).cfg := agree hcF P F hk hF hF1 t
  have hg := (inv_vrun hcF P F hk hF hF1 t).game hnE
  have hbd := bounds_of F _ (inv_vrun hcF P F hk hF hF1 t).shape hnE hF
  have hstep : R hcF P F hk (t + 1) = step NF .bh P (R hcF P F hk t) (σF hcF P F hk t) := rfl
  have hnb : (σF hcF P F hk t).2 = true → ¬ Blocked F (vrun hcF P F hk t).ph (vrun hcF P F hk t).dec
      (vrun hcF P F hk t).cfg (σF hcF P F hk t).1 := by
    intro h; simp only [σF, ev, decide_eq_true_eq] at h; exact h
  rw [hstep]
  generalize hc : R hcF P F hk t = c at *
  generalize he : σF hcF P F hk t = e at *
  subst hR
  obtain ⟨i, b⟩ := e
  by_cases hai : a = i
  · subst hai
    cases b with
    | false => simp only [step_false, sub_self, abs_zero, ne_eq, not_true_eq_false,
        IsEmpty.forall_iff, and_true]; norm_num
    | true =>
      cases hs : (vrun hcF P F hk t).cfg.status a with
      | here =>
        rw [step_here _ _ _ _ a hs]
        have hx := KO_cellbound hM hd _ hbd (hg.pos a)
        by_cases ht : ∃ q, (actStep NF P (vrun hcF P F hk t).cfg a).status a = .transit q
        · obtain ⟨q, hq⟩ := ht
          have hmv : IsMv (vrun hcF P F hk t).cfg (actStep NF P (vrun hcF P F hk t).cfg a) a :=
            ⟨hs, q, hq⟩
          refine ⟨?_, fun _ => ⟨rfl, hmv⟩⟩
          have hq' : (actStep NF P (vrun hcF P F hk t).cfg a).status a =
              afterAct NF ((vrun hcF P F hk t).cfg.pos a)
                (P.act ((vrun hcF P F hk t).cfg.state a) (viewOf NF (vrun hcF P F hk t).cfg a)).2.2 := by
            simp [actStep]
          rw [hq'] at hq
          obtain ⟨-, hql⟩ := afterAct_transit _ _ _ q hq
          have hv1 : vp NF (actStep NF P (vrun hcF P F hk t).cfg a) a =
              NF.nbr ((vrun hcF P F hk t).cfg.pos a) q := by
            unfold vp; rw [hq', hq]; rfl
          have hv0 : vp NF (vrun hcF P F hk t).cfg a = (vrun hcF P F hk t).cfg.pos a :=
            vp_of_not_transit _ _ _ (by intro p h; rw [hs] at h; cases h)
          rw [hv1, hv0]
          apply idx_nb hM hd _ _ hx
          rw [hNF, vnet_nbr hcF _ _ q hql]
          exact List.getElem_mem hql
        · push Not at ht
          have hv1 : vp NF (actStep NF P (vrun hcF P F hk t).cfg a) a =
              (vrun hcF P F hk t).cfg.pos a := by
            rw [vp_of_not_transit _ _ _ ht]; rfl
          have hv0 : vp NF (vrun hcF P F hk t).cfg a = (vrun hcF P F hk t).cfg.pos a :=
            vp_of_not_transit _ _ _ (by intro p h; rw [hs] at h; cases h)
          rw [hv1, hv0]; exact ⟨by simp, fun h => absurd rfl h⟩
      | transit q =>
        rw [step_transit _ _ _ _ a q hs]
        have hnot := hnb rfl
        obtain ⟨-, hdr⟩ := hg.tr a q hs
        have hz : KO (vrun hcF P F hk t).ph
            ((vnet hcF (vrun hcF P F hk t).dec).nbr ((vrun hcF P F hk t).cfg.pos a) q) := by
          rcases hdr with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩ | h3
          · exact absurd ⟨hnE, Or.inl ⟨q, hs, h1, by rw [yLab_eq]; exact h2⟩⟩ hnot
          · exact absurd ⟨hnE, Or.inr ⟨q, hs, h1, h2⟩⟩ hnot
          · exact h3.1
        have hzN : NF.nbr ((vrun hcF P F hk t).cfg.pos a) q =
            (vnet hcF (vrun hcF P F hk t).dec).nbr ((vrun hcF P F hk t).cfg.pos a) q :=
          nbr_dinf' hcF P F hk hF hF1 t hnE a q hs
        have hzb : NF.nbr ((vrun hcF P F hk t).cfg.pos a) q ≠ .bh := by
          rw [hzN]; exact (KO_ne hM hd _ hbd hz).1
        unfold arriveStep
        rw [if_neg hzb]
        have hv0 : vp NF (vrun hcF P F hk t).cfg a = NF.nbr ((vrun hcF P F hk t).cfg.pos a) q := by
          unfold vp; rw [hs]
        have hv1 : vp NF { (vrun hcF P F hk t).cfg with
            pos := Function.update (vrun hcF P F hk t).cfg.pos a (NF.nbr ((vrun hcF P F hk t).cfg.pos a) q)
            entry := Function.update (vrun hcF P F hk t).cfg.entry a
              (some (NF.rev ((vrun hcF P F hk t).cfg.pos a) q))
            status := Function.update (vrun hcF P F hk t).cfg.status a .here } a =
            NF.nbr ((vrun hcF P F hk t).cfg.pos a) q := by
          rw [vp_of_not_transit _ _ _ (by intro p h; simp at h)]; simp
        rw [hv1, hv0]; exact ⟨by simp, fun h => absurd rfl h⟩
      | dead => rw [step_dead _ _ _ _ a hs]; exact ⟨by simp, fun h => absurd rfl h⟩
      | done o => rw [step_done _ _ _ _ a o hs]; exact ⟨by simp, fun h => absurd rfl h⟩
  · have h1 := step_other NF .bh P (vrun hcF P F hk t).cfg (i, b) a hai
    have hv : vp NF (step NF .bh P (vrun hcF P F hk t).cfg (i, b)) a = vp NF (vrun hcF P F hk t).cfg a := by
      unfold vp; rw [h1.2.1, h1.1]
    rw [hv]; exact ⟨by simp, fun h => absurd rfl h⟩

omit hF hF1 in
open Classical in
lemma movesIn_succ (a : Fin k) {t t' : ℕ} (htt : t ≤ t') :
    movesIn hcF P F hk a t (t' + 1) = movesIn hcF P F hk a t t' +
      (if (σF hcF P F hk t').1 = a ∧ IsMv (R hcF P F hk t') (R hcF P F hk (t' + 1)) a then 1 else 0) := by
  unfold movesIn
  rw [Nat.Ico_succ_right_eq_insert_Ico htt, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

/-- **Over an interval of the game, the target cell of an agent moves by at most its number of
moves.** -/
lemma vp_interval (a : Fin k) (t : ℕ) : ∀ t', t ≤ t' →
    (∀ s, s < t' → ¬ Ended F (vrun hcF P F hk s).ph) →
    |idx (vp (vnet hcF (dinf hcF P F hk)) (R hcF P F hk t') a) -
      idx (vp (vnet hcF (dinf hcF P F hk)) (R hcF P F hk t) a)| ≤ (movesIn hcF P F hk a t t' : ℤ) := by
  classical
  intro t' htt
  induction t', htt using Nat.le_induction with
  | base => intro _; simp [movesIn]
  | succ t' htt ih =>
    intro hnE
    have ih' := ih (fun s hs => hnE s (by omega))
    obtain ⟨h1, h2⟩ := vp_step hcF P F hk hF hF1 t' (hnE t' (by omega)) a
    rw [movesIn_succ hcF P F hk a htt]
    have tri := abs_sub_le (idx (vp (vnet hcF (dinf hcF P F hk)) (R hcF P F hk (t' + 1)) a))
      (idx (vp (vnet hcF (dinf hcF P F hk)) (R hcF P F hk t') a))
      (idx (vp (vnet hcF (dinf hcF P F hk)) (R hcF P F hk t) a))
    split_ifs with hc
    · push_cast; linarith
    · have : idx (vp (vnet hcF (dinf hcF P F hk)) (R hcF P F hk (t' + 1)) a) =
          idx (vp (vnet hcF (dinf hcF P F hk)) (R hcF P F hk t') a) := by
        by_contra hne; exact hc (h2 hne)
      rw [this]; push_cast; linarith

end Headed

/-! ## The flips -/

/-- The distance between the open hubs of two consecutive phases. -/
lemma openHub_dist (hM : 1 ≤ M) (hd : 4 ≤ d) (ph : Ph) (hsh : ph.Shape)
    (hb : ph.a + 1 < M ∧ ph.c + 1 < M) :
    |idx (openHub ph.flip : Nd M d) - idx (openHub ph : Nd M d)| = (nflips ph : ℤ) + 2 := by
  obtain ⟨h1, h2⟩ := hsh
  unfold openHub nflips
  cases hl : ph.lft
  · have e := h2 hl
    have hf : ph.flip = ⟨ph.a, ph.c + 1, true⟩ := by unfold Ph.flip; rw [hl]; rfl
    rw [hf]
    simp only [Ph.jo, hl, Bool.false_eq_true, ite_false, ite_true]
    rw [idx_nd hM true (by omega) (by omega), idx_nd hM false (by omega) (by omega)]
    simp only [idxC, ite_true, Bool.false_eq_true, ite_false]
    rw [abs_of_nonpos (by push_cast; omega)]; push_cast; omega
  · have e := h1 hl
    have hf : ph.flip = ⟨ph.a + 1, ph.c, false⟩ := by unfold Ph.flip; rw [hl]; rfl
    rw [hf]
    simp only [Ph.jo, hl, Bool.false_eq_true, ite_false, ite_true]
    rw [idx_nd hM false (by omega) (by omega), idx_nd hM true (by omega) (by omega)]
    simp only [idxC, ite_true, Bool.false_eq_true, ite_false]
    rw [abs_of_nonneg (by push_cast; omega)]; push_cast; omega

section Flips

variable (hcF : (cF M d).Ok) {S W : Type*} {k : ℕ} (P : Protocol S W d) (F : ℕ) (hk : 0 < k)
  (hF : F + 4 ≤ 2 * M) (hF1 : 1 ≤ F)
include hF hF1

/-- The first time with at least `n` flips (capped at `F`), once the game ends. -/
lemma ex_flips (hend : ∃ τ, Ended F (vrun hcF P F hk τ).ph) (n : ℕ) :
    ∃ t, min n F ≤ nflips (vrun hcF P F hk t).ph := by
  obtain ⟨τ, hτ⟩ := hend
  exact ⟨τ, le_trans (min_le_right _ _) hτ⟩

/-- The first time with at least `min n F` flips. -/
noncomputable def ftime (hend : ∃ τ, Ended F (vrun hcF P F hk τ).ph) (n : ℕ) : ℕ :=
  Nat.find (ex_flips hcF P F hk hF hF1 hend n)

/-- **The facts at a flip**: the `n`-th flip happens at the step `t - 1`, `t ≥ 1`, out of the
phase with `n - 1` flips, with at least `d - 1` agents blocked at its open hub. -/
lemma flip_facts (hend : ∃ τ, Ended F (vrun hcF P F hk τ).ph) (n : ℕ) (hn1 : 1 ≤ n) (hnF : n ≤ F) :
    let t := ftime hcF P F hk hF hF1 hend n
    1 ≤ t ∧ nflips (vrun hcF P F hk t).ph = n ∧ nflips (vrun hcF P F hk (t - 1)).ph = n - 1 ∧
    (vrun hcF P F hk t).ph = (vrun hcF P F hk (t - 1)).ph.flip ∧
    d - 1 ≤ openCount (vrun hcF P F hk (t - 1)).ph
      (departDec hcF P F (vrun hcF P F hk (t - 1)).ph (vrun hcF P F hk (t - 1)).dec
        (vrun hcF P F hk (t - 1)).cfg (ev F hk (t - 1) (vrun hcF P F hk (t - 1))))
      (vrun hcF P F hk t).cfg := by
  intro t
  have hmin : min n F = n := min_eq_left hnF
  have hspec : n ≤ nflips (vrun hcF P F hk t).ph := by
    have h := Nat.find_spec (ex_flips hcF P F hk hF hF1 hend n)
    change min n F ≤ nflips (vrun hcF P F hk t).ph at h
    omega
  have ht1 : 1 ≤ t := by
    by_contra h0
    have : t = 0 := by omega
    rw [this] at hspec; simp [vrun, nflips] at hspec; omega
  have hprev : nflips (vrun hcF P F hk (t - 1)).ph < n := by
    have h := Nat.find_min (ex_flips hcF P F hk hF hF1 hend n) (show t - 1 < t by omega)
    change ¬ min n F ≤ nflips (vrun hcF P F hk (t - 1)).ph at h
    omega
  have hsucc := nflips_succ hcF P F hk (t - 1)
  rw [show t - 1 + 1 = t by omega] at hsucc
  have heq : nflips (vrun hcF P F hk t).ph = n := by omega
  refine ⟨ht1, heq, by omega, ?_⟩
  have e : (vrun hcF P F hk t).ph = (vstep hcF P F hk (t - 1) (vrun hcF P F hk (t - 1))).ph := by
    rw [show t = t - 1 + 1 by omega]; rfl
  have ec : (vrun hcF P F hk t).cfg = (vstep hcF P F hk (t - 1) (vrun hcF P F hk (t - 1))).cfg := by
    rw [show t = t - 1 + 1 by omega]; rfl
  rcases vstep_ph hcF P F hk (t - 1) (vrun hcF P F hk (t - 1)) with h | ⟨h, -, hc⟩
  · rw [← e] at h; rw [h] at heq; omega
  · rw [← e] at h; rw [← ec] at hc; exact ⟨h, hc⟩

/-- **At a flip, an agent blocked at the open hub is headed for it** (in the final graph). -/
lemma vp_at_flip (s : ℕ) (hnE : ¬ Ended F (vrun hcF P F hk s).ph) (a : Fin k)
    (ha : BlockedY (vrun hcF P F hk s).ph
      (departDec hcF P F (vrun hcF P F hk s).ph (vrun hcF P F hk s).dec (vrun hcF P F hk s).cfg
        (ev F hk s (vrun hcF P F hk s))) (vrun hcF P F hk (s + 1)).cfg a) :
    vp (vnet hcF (dinf hcF P F hk)) (R hcF P F hk (s + 1)) a = openHub (vrun hcF P F hk s).ph := by
  have hM := hcF.hM; have hd := hcF.hd
  set st := vrun hcF P F hk s with hst
  set dec1 := departDec hcF P F st.ph st.dec st.cfg (ev F hk s st) with hdec1
  have hcfg : (vrun hcF P F hk (s + 1)).cfg = step (vnet hcF dec1) .bh P st.cfg (ev F hk s st) := by
    show (vstep hcF P F hk s st).cfg = _
    unfold vstep; simp only; split_ifs <;> rfl
  have hb := bounds_of F _ (inv_vrun hcF P F hk hF hF1 s).shape hnE hF
  have hg1 : GameInv hcF st.ph dec1 (vrun hcF P F hk (s + 1)).cfg := by
    rw [hcfg]
    exact gameInv_step hcF P F _ hb hnE _ _ ((inv_vrun hcF P F hk hF hF1 s).game hnE) _ (by
      intro he; simp only [ev, decide_eq_true_eq] at he; exact he)
  have hRa : R hcF P F hk (s + 1) = (vrun hcF P F hk (s + 1)).cfg := agree hcF P F hk hF hF1 (s + 1)
  rw [hRa]
  obtain ⟨p, hp, hio, hpl⟩ := ha
  unfold vp; rw [hp]; simp only
  set x := (vrun hcF P F hk (s + 1)).cfg.pos a
  obtain ⟨j, o, hxe, hj, ho⟩ := openP_cell hio
  replace hxe : x = _ := hxe
  by_cases hoc : o.val + 2 < d
  · have hxc : ChordP x := by rw [hxe]; exact hoc
    have hp0 : p.val ≠ 0 := by
      rw [hpl, hxe]; simp only [yLab]; split_ifs <;> omega
    have hd1 : dec1 x ≠ none := hg1.lab0 a p hp hio hxc hp0
    have hds : (vrun hcF P F hk (s + 1)).dec x = dec1 x := by
      show (vstep hcF P F hk s st).dec x = _
      rcases vstep_dec hcF P F hk s st with h | h | h <;> rw [h]
      · obtain ⟨b, hb'⟩ := Option.ne_none_iff_exists'.mp hd1
        show some ((dec1 x).getD false) = dec1 x
        rw [hb']; rfl
      · exact finalizeCell_mono _ _ _ _ hd1
    have hdi : hubOf (dinf hcF P F hk) x = hubOf dec1 x := by
      rw [hubOf_dinf hcF P F hk (s + 1) x (by rw [hds]; exact hd1)]
      simp only [hubOf, hds]
    rw [vnet_nbr_congr hcF _ dec1 x p (Or.inl (fun _ => hdi))]
    have hpl' : p.val < (nb (cF M d) (hubOf dec1) x).length := by
      have := (hg1.tr a p hp).1; exact this
    rw [vnet_nbr hcF dec1 x p hpl']
    have hpy : p.val = yLabH (hubOf dec1) x := by rw [hpl, yLab_eq]
    simp only [hpy]
    rw [chord_at_yLab' hM hd _ _ _ _ _ hxe hoc]
    unfold openHub; rw [hj]
  · have ho2 : o.val + 2 = d := by omega
    have hp1 : p.val = 1 := by rw [hpl, hxe]; simp only [yLab, if_neg hoc]
    have hpl' : p.val < (nb (cF M d) (hubOf (dinf hcF P F hk)) x).length := by
      rw [nb_length_hub _ _ (hubOf dec1)]; exact (hg1.tr a p hp).1
    rw [vnet_nbr hcF _ x p hpl']
    simp only [hp1]
    have hl := nb_ps hM hd (hubOf (dinf hcF P F hk)) st.ph.lft j o ho2
    rw [← hxe] at hl
    simp only [List.getElem_of_eq hl, List.getElem_cons_succ, List.getElem_cons_zero, outN]
    rw [if_pos (by omega)]
    unfold openHub; rw [← hj]; congr 1; omega

open Classical in
/-- **The count**: once the game ends, at least `Σ_{n=1}^{F-1} (n + 1)` moves are made before the
last flip — between two consecutive flips some agent blocked at both crosses the explored
cells.  At least `d - 1` agents are blocked at every flip, so a team of fewer than `2 (d - 1)`
agents has a common one (the count of [Balamohan2016Tokens], Theorem 3). -/
theorem count_wide (hend : ∃ τ, Ended F (vrun hcF P F hk τ).ph) (hk1 : k + 3 ≤ 2 * d) :
    ∑ n ∈ Finset.Ico 1 F, (n + 1) ≤
      ((Finset.range (ftime hcF P F hk hF hF1 hend F)).filter
        (fun s => IsMv (R hcF P F hk s) (R hcF P F hk (s + 1)) (σF hcF P F hk s).1)).card := by
  classical
  have hM := hcF.hM; have hd := hcF.hd
  have hfacts := fun n hn1 hnF => flip_facts hcF P F hk hF hF1 hend n hn1 hnF
  have hspec' : ∀ n, min n F ≤ nflips (vrun hcF P F hk (ftime hcF P F hk hF hF1 hend n)).ph :=
    fun n => Nat.find_spec (ex_flips hcF P F hk hF hF1 hend n)
  have hmin' : ∀ n s, s < ftime hcF P F hk hF hF1 hend n →
      ¬ (min n F ≤ nflips (vrun hcF P F hk s).ph) :=
    fun n s hs => Nat.find_min (ex_flips hcF P F hk hF hF1 hend n) hs
  have hmin'' : ∀ n s, min n F ≤ nflips (vrun hcF P F hk s).ph →
      ftime hcF P F hk hF hF1 hend n ≤ s :=
    fun n s h => Nat.find_min' (ex_flips hcF P F hk hF hF1 hend n) h
  generalize hg : ftime hcF P F hk hF hF1 hend = g at hfacts hspec' hmin' hmin'' ⊢
  -- strictly increasing flip times
  have hlt : ∀ n, 1 ≤ n → n + 1 ≤ F → g n < g (n + 1) := by
    intro n hn1 hnF
    obtain ⟨h1, -, h3, -⟩ := hfacts (n + 1) (by omega) hnF
    have := hmin'' n (g (n + 1) - 1) (by rw [h3]; omega)
    omega
  have hmono : ∀ n n', n ≤ n' → g n ≤ g n' := by
    intro n n' h
    exact hmin'' n _ (le_trans (min_le_min_right _ h) (hspec' n'))
  -- no end before the last flip
  have hnE : ∀ s, s < g F → ¬ Ended F (vrun hcF P F hk s).ph := by
    intro s hs he
    have := hmin' F s hs
    unfold Ended at he; unfold nflips at this; simp only [min_self] at this; omega
  -- the agents blocked at the `n`-th flip
  let B : ℕ → Finset (Fin k) := fun n => Finset.univ.filter (fun a =>
    BlockedY (vrun hcF P F hk (g n - 1)).ph
      (departDec hcF P F (vrun hcF P F hk (g n - 1)).ph (vrun hcF P F hk (g n - 1)).dec
        (vrun hcF P F hk (g n - 1)).cfg (ev F hk (g n - 1) (vrun hcF P F hk (g n - 1))))
      (vrun hcF P F hk (g n)).cfg a)
  have hB : ∀ n, 1 ≤ n → n ≤ F → d - 1 ≤ (B n).card := by
    intro n hn1 hnF
    obtain ⟨-, -, -, -, h5⟩ := hfacts n hn1 hnF
    unfold openCount at h5; convert h5
  have hvpB : ∀ n, 1 ≤ n → n ≤ F → ∀ a ∈ B n,
      vp (vnet hcF (dinf hcF P F hk)) (R hcF P F hk (g n)) a = openHub (vrun hcF P F hk (g n - 1)).ph := by
    intro n hn1 hnF a ha
    obtain ⟨h1, -, -, -, -⟩ := hfacts n hn1 hnF
    have e : g n = g n - 1 + 1 := by omega
    have ha' := (Finset.mem_filter.mp ha).2
    have hnE' : ¬ Ended F (vrun hcF P F hk (g n - 1)).ph :=
      hnE _ (lt_of_lt_of_le (by omega) (hmono n F hnF))
    have := vp_at_flip hcF P F hk hF hF1 (g n - 1) hnE' a (by rw [← e]; exact ha')
    rwa [← e] at this
  -- an agent blocked at two consecutive flips
  have hcommon : ∀ n, 1 ≤ n → n + 1 ≤ F → ∃ a, a ∈ B n ∧ a ∈ B (n + 1) := by
    intro n hn1 hnF
    have h1 := hB n hn1 (by omega)
    have h2 := hB (n + 1) (by omega) hnF
    have hu := Finset.card_union_add_card_inter (B n) (B (n + 1))
    have hle : (B n ∪ B (n + 1)).card ≤ k := by
      have := Finset.card_le_univ (B n ∪ B (n + 1)); simpa using this
    obtain ⟨a, ha⟩ : (B n ∩ B (n + 1)).Nonempty := by
      rw [← Finset.card_pos]; omega
    exact ⟨a, (Finset.mem_inter.mp ha).1, (Finset.mem_inter.mp ha).2⟩
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  choose! aa haa using hcommon
  -- its moves between the two flips
  have hmoves : ∀ n, 1 ≤ n → n + 1 ≤ F → n + 1 ≤ movesIn hcF P F hk (aa n) (g n) (g (n + 1)) := by
    intro n hn1 hnF
    obtain ⟨ha1, ha2⟩ := haa n hn1 hnF
    have v1 := hvpB n hn1 (by omega) _ ha1
    have v2 := hvpB (n + 1) (by omega) hnF _ ha2
    obtain ⟨f1, f2, f3, f4, -⟩ := hfacts n hn1 (by omega)
    obtain ⟨g1, g2, g3, -, -⟩ := hfacts (n + 1) (by omega) hnF
    -- the phase before the next flip is the phase after this one
    have hph : (vrun hcF P F hk (g (n + 1) - 1)).ph = (vrun hcF P F hk (g n - 1)).ph.flip := by
      rw [← f4]
      exact ph_eq_of_nflips (inv_vrun hcF P F hk hF hF1 _).shape (inv_vrun hcF P F hk hF hF1 _).shape
        (by rw [g3, f2]; omega)
    have hsh := (inv_vrun hcF P F hk hF hF1 (g n - 1)).shape
    have hnE' : ¬ Ended F (vrun hcF P F hk (g n - 1)).ph :=
      hnE _ (lt_of_lt_of_le (by omega) (hmono n F (by omega)))
    have hbd := bounds_of F _ hsh hnE' hF
    have hdist := openHub_dist hM hd _ hsh hbd
    rw [f3] at hdist
    have hint := vp_interval hcF P F hk hF hF1 (aa n) (g n) (g (n + 1)) (le_of_lt (hlt n hn1 hnF))
      (fun s hs => hnE s (lt_of_lt_of_le hs (hmono (n + 1) F hnF)))
    rw [v1, v2, hph] at hint
    rw [hdist] at hint
    have : ((n - 1 : ℕ) : ℤ) + 2 = (n : ℤ) + 1 := by push_cast [Nat.cast_sub hn1]; ring
    rw [this] at hint
    exact_mod_cast hint
  -- the disjoint union of the moves
  let Sm : ℕ → Finset ℕ := fun n => (Finset.Ico (g n) (g (n + 1))).filter
    (fun s => (σF hcF P F hk s).1 = aa n ∧ IsMv (R hcF P F hk s) (R hcF P F hk (s + 1)) (aa n))
  have hcard : ∀ n, (Sm n).card = movesIn hcF P F hk (aa n) (g n) (g (n + 1)) := by
    intro n; simp only [Sm, movesIn]
  have hdisj : (↑(Finset.Ico 1 F) : Set ℕ).PairwiseDisjoint Sm := by
    intro n hn n' hn' hne
    simp only [Finset.coe_Ico, Set.mem_Ico] at hn hn'
    rw [Function.onFun, Finset.disjoint_left]
    intro s hs hs'
    simp only [Sm, Finset.mem_filter, Finset.mem_Ico] at hs hs'
    rcases lt_or_gt_of_ne hne with h | h
    · have := hmono (n + 1) n' (by omega); omega
    · have := hmono (n' + 1) n (by omega); omega
  have hsub : (Finset.Ico 1 F).biUnion Sm ⊆ (Finset.range (g F)).filter
      (fun s => IsMv (R hcF P F hk s) (R hcF P F hk (s + 1)) (σF hcF P F hk s).1) := by
    intro s hs
    simp only [Finset.mem_biUnion, Finset.mem_Ico, Sm, Finset.mem_filter] at hs
    obtain ⟨n, ⟨hn1, hnF⟩, ⟨-, hs2⟩, he, hmv⟩ := hs
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨lt_of_lt_of_le hs2 (hmono (n + 1) F (by omega)), ?_⟩
    rw [he]; exact hmv
  calc ∑ n ∈ Finset.Ico 1 F, (n + 1)
      ≤ ∑ n ∈ Finset.Ico 1 F, (Sm n).card := by
        apply Finset.sum_le_sum
        intro n hn
        simp only [Finset.mem_Ico] at hn
        rw [hcard]; exact hmoves n hn.1 (by omega)
    _ = ((Finset.Ico 1 F).biUnion Sm).card := (Finset.card_biUnion hdisj).symm
    _ ≤ _ := Finset.card_le_card hsub

open Classical in
/-- **The count for `d + 1` agents** ([Dobrev2006Searching] Theorem 3.6): `count_wide` with
`k ≤ d + 1`, which is below `2 (d - 1)` as `d ≥ 4`. -/
theorem count (hend : ∃ τ, Ended F (vrun hcF P F hk τ).ph) (hk1 : k ≤ d + 1) :
    ∑ n ∈ Finset.Ico 1 F, (n + 1) ≤
      ((Finset.range (ftime hcF P F hk hF hF1 hend F)).filter
        (fun s => IsMv (R hcF P F hk s) (R hcF P F hk (s + 1)) (σF hcF P F hk s).1)).card :=
  count_wide hcF P F hk hF hF1 hend (by have := hcF.hd; omega)

end Flips

end MobilityMatters.Papers.Dobrev2006TimeLower

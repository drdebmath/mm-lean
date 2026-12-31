module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.MacroInv
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.ProbePhase

@[expose] public section

/-!
# Runs of `rootedRule`: probe jobs are distinct and in range at every Returned round, given a DFS-barrier history (hub task 3458 split)

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Thm 2 p. 19, Lemma 8, Alg. 2/4/5, for `rootedRule` | `returned_jobs_of_history` | PROVED (CONDITIONAL: `hsource` and the other hypotheses named below) |

Model: fair SSYNC atomic LCM (finding A1), co-located lights only.

Restubbed 12 Dec 2026 per the coordinator ruling on #3531 (12 Dec 12:3x): at an arbitrary `Returned` round
the jobs need history coverage. The statement takes `hsource`: the first round of every `Returned`
interval is preceded by a DFS barrier (members in mode 0) with no `Returned` round in between. `hsource` is
owed by the joint `Good` on #3453 (simulation check_jobs.py: a barrier for 7,747/7,747 interval starts).
Route: ownscratch/lane2/3531/Jobs.lean (first-return and consecutive-return cases compile).
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-! Status after the proof (hub task 3531): `returned_jobs_of_history` is PROVED (CONDITIONAL: `hsource`,
the barrier history owed by the joint `Good` on #3453), standard axioms only. Helpers: `returned_jobs_of_barrier`
(first `Returned` round after a DFS barrier, P25 Alg. 4, Lemma 6 p.17), `jobsValid_consecutive`
(consecutive `Returned` rounds), `probePhase_with_jobs` (timing consumer of #3446, needs no `hsource`). -/

/-- The owner fields consulted by probe assignment. -/
def jobsFields (r : Reg) : ℕ × ℕ × ℕ × ℕ := (r.ptr, r.loop0, r.par, r.pPort)

theorem jobsOrder_congr {deg : ℕ} {revN : ℕ → ℕ} {r s : Reg}
    (h : jobsFields r = jobsFields s) : probeOrder deg revN r = probeOrder deg revN s := by
  have hloop := congrArg (fun v : ℕ × ℕ × ℕ × ℕ => v.2.1) h
  have hpar := congrArg (fun v : ℕ × ℕ × ℕ × ℕ => v.2.2.1) h
  have hport := congrArg (fun v : ℕ × ℕ × ℕ × ℕ => v.2.2.2) h
  change r.loop0 = s.loop0 at hloop
  change r.par = s.par at hpar
  change r.pPort = s.pPort at hport
  simp [probeOrder, hloop, hpar, hport]

theorem jobsUniq_nodup (l acc : List ℕ) (h : acc.Nodup) :
    (l.foldl (fun xs a => if xs.contains a then xs else xs ++ [a]) acc).Nodup := by
  induction l generalizing acc with
  | nil => exact h
  | cons a l ih =>
    simp only [List.foldl_cons]
    split
    · exact ih acc h
    · rename_i ha
      apply ih
      simp only [List.nodup_append, h, List.nodup_singleton, true_and, List.mem_singleton]
      intro x hx y hy he
      exact ha (List.contains_iff_mem.mpr (by rwa [← hy, ← he]))

theorem jobsOrder_length_le (deg : ℕ) (revN : ℕ → ℕ) (r : Reg) :
    (probeOrder deg revN r).length ≤ deg := by
  have hnd : (probeOrder deg revN r).Nodup := by
    unfold probeOrder uniq
    exact (jobsUniq_nodup _ [] List.nodup_nil).filter _
  calc
    (probeOrder deg revN r).length ≤ (List.range deg).length :=
      hnd.length_le_of_subset (fun _ hp => List.mem_range.mpr (PP.mem_probeOrder hp))
    _ = deg := List.length_range

/-- A positive job is a one-based index in the owner's probe order. -/
def numberedJob (deg : ℕ) (revN : ℕ → ℕ) (o : Reg) (rank : ℕ) : ℕ :=
  if o.ptr + rank < (probeOrder deg revN o).length then o.ptr + rank + 1 else 0

theorem numberedJob_le (deg : ℕ) (revN : ℕ → ℕ) (o : Reg) (rank : ℕ) :
    numberedJob deg revN o rank ≤ (probeOrder deg revN o).length := by
  unfold numberedJob
  split <;> omega

theorem numberedJob_inj {deg : ℕ} {revN : ℕ → ℕ} {o : Reg} {a b : ℕ}
    (ha : 0 < numberedJob deg revN o a)
    (he : numberedJob deg revN o a = numberedJob deg revN o b) : a = b := by
  unfold numberedJob at ha he
  split_ifs at ha he <;> omega

theorem numberedJob_congr {deg : ℕ} {revN : ℕ → ℕ} {r s : Reg}
    (h : jobsFields r = jobsFields s) (rank : ℕ) :
    numberedJob deg revN r rank = numberedJob deg revN s rank := by
  have hptr : r.ptr = s.ptr := congrArg Prod.fst h
  simp [numberedJob, jobsOrder_congr h, hptr]

theorem jobsPush (r : Reg) (q : ℕ) :
    jobsFields (push r q) = jobsFields r ∧ (push r q).job = r.job := by
  unfold push setS
  split <;> exact ⟨rfl, rfl⟩

theorem jobsWalk (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) :
    jobsFields (walk deg revN me os).reg = jobsFields me.r ∧
      (walk deg revN me os).reg.job = me.r.job := by
  unfold walk
  simp only []
  repeat' (first | split_ifs | split)
  all_goals first | exact ⟨rfl, rfl⟩ | (unfold push setS; split <;> exact ⟨rfl, rfl⟩)

theorem jobsStepArr (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (owner : View)
    (hs : me.r.stage = 0) (hm : me.r.mode = 0)
    (hf : (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) =
      some owner)
    (hc : (((me :: os).filter isMem).filter (fun v => [0, 1].contains v.r.stage)).length =
      me.r.gsz) :
    jobsFields (stepMember deg revN me os).reg = jobsFields me.r ∧
      (stepMember deg revN me os).reg.job = numberedJob deg revN owner.r
        ((((me :: os).filter isMem).map (·.lab)).filter (fun l => decide (l < me.lab))).length := by
  simp only [stepMember, hs, hm, hf, hc, numberedJob]
  simp only [show ((0 : ℕ) == 2) = false from rfl, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  split_ifs <;> exact ⟨rfl, rfl⟩

theorem jobsStepRdy (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View)
    (hs : me.r.stage = 1) (hm : me.r.mode = 0) :
    jobsFields (stepMember deg revN me os).reg = jobsFields me.r ∧
      (stepMember deg revN me os).reg.job = me.r.job := by
  by_cases hA : ∃ v ∈ os, isMem v = true ∧ v.r.stage = 0
  · rw [PP.stepMember_B_wait _ _ _ _ hs hm hA]
    exact ⟨rfl, rfl⟩
  · have hn : ∀ v ∈ os, isMem v = true → v.r.stage ≠ 0 := by
      intro v hv hm h0
      exact hA ⟨v, hv, hm, h0⟩
    rcases PP.stepMember_B_go _ _ _ _ hs hm hn with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h]; exact jobsPush _ _
    · rw [h]; exact ⟨rfl, rfl⟩

theorem jobsFinish_fields (D k : ℕ) (r s : Reg)
    (he : jobsFields s = jobsFields r) (hb : ∀ a ∈ r.toList, a ≤ k + D + 8) :
    jobsFields (finish D k s) = jobsFields r := by
  have hptr := hb r.ptr (by simp [Reg.toList])
  have hloop := hb r.loop0 (by simp [Reg.toList])
  have hpar := hb r.par (by simp [Reg.toList])
  have hport := hb r.pPort (by simp [Reg.toList])
  have e : jobsFields (finish D k s) =
      (fun v : ℕ × ℕ × ℕ × ℕ => (min v.1 (k + D + 8), min v.2.1 (k + D + 8),
        min v.2.2.1 (k + D + 8), min v.2.2.2 (k + D + 8))) (jobsFields s) := by
    simp [jobsFields, finish, Reg.clamp, Reg.ofList, Reg.toList]
  rw [e, he]
  simp [jobsFields, min_eq_left hptr, min_eq_left hloop, min_eq_left hpar, min_eq_left hport]

theorem jobsFinish_job (D k : ℕ) (r : Reg) (hb : r.job ≤ k + D + 8) :
    (finish D k r).job = r.job := by
  exact ((PP.clamp_f (k + D + 8) { r with kk := k }).2.2.2.2.1).trans (min_eq_left hb)

theorem jobsBound_after_init {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t0 : ℕ} (hinit : InitState R t0) :
    ∀ u, t0 ≤ u → ∀ i a, a ∈ (decode (R.lt u i).reg).toList → a ≤ k + D + 8 := by
  intro u hu
  induction u, hu using Nat.le_induction with
  | base =>
    intro i a ha
    have hr := congrArg View.r (hinit.2 i)
    change decode (R.lt t0 i).reg = (tgtView k (R.lab i)).r at hr
    rw [hr] at ha
    unfold tgtView at ha
    split at ha <;> simp [Reg.toList] at ha <;> omega
  | succ u hu ih =>
    intro i a ha
    by_cases hai : i ∈ R.act u
    · obtain ⟨hk, hr1, hr3⟩ := basic_run R hinit u hu i
      have hr := step_role (R.G.degree (R.pos u i)) (PP.revN R u i) (viewOf (R.lt u i))
        (PP.os R u i) hr1 hr3
      have hlt : (PP.out R u i).role < rootedDs := by
        change _ < 4
        change 1 ≤ (PP.out R u i).role ∧ (PP.out R u i).role ≤ 3 at hr
        omega
      rw [(PP.act_eq R hai (by omega) hlt).2.1, hk] at ha
      exact Reg.toList_clamp_le _ _ a ha
    · rw [(R.hidle u i hai).2] at ha
      exact ih i a ha

open Classical in
noncomputable def jobsRank {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (b : ℕ) (i : Fin k) :
    ℕ :=
  (Finset.univ.filter (fun j => IsMember R b j ∧ R.lab j < R.lab i)).card

open Classical in
theorem jobsRank_lt {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {b : ℕ} {i j : Fin k} (hi : IsMember R b i) (hij : R.lab i < R.lab j) :
    jobsRank R b i < jobsRank R b j := by
  apply Finset.card_lt_card
  have hsub : Finset.univ.filter (fun a => IsMember R b a ∧ R.lab a < R.lab i) ⊆
      Finset.univ.filter (fun a => IsMember R b a ∧ R.lab a < R.lab j) := by
    simp only [Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun a ha => ⟨ha.1, ha.2.trans hij⟩
  apply (Finset.ssubset_iff_of_subset hsub).2
  exact ⟨i, by simp [hi, hij], by simp⟩

theorem jobsRank_inj {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {b : ℕ} {i j : Fin k} (hi : IsMember R b i) (hj : IsMember R b j)
    (he : jobsRank R b i = jobsRank R b j) : i = j := by
  rcases lt_trichotomy (R.lab i) (R.lab j) with hl | hl | hl
  · have := jobsRank_lt R hi hl; omega
  · exact R.hlab hl
  · have := jobsRank_lt R hj hl; omega

open Classical in
/-- The rank calculated from a full co-located view is the barrier rank. -/
theorem jobsRank_view {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {b u : ℕ} {i : Fin k}
    (hm : ∀ j, IsMember R u j ↔ IsMember R b j)
    (hp : ∀ j, IsMember R b j → R.pos u j = R.pos u i) :
    ((((viewOf (R.lt u i) :: PP.os R u i).filter isMem).map (·.lab)).filter
      (fun l => decide (l < (viewOf (R.lt u i)).lab))).length = jobsRank R b i := by
  unfold jobsRank
  rw [List.filter_map, List.length_map, List.filter_filter, PP.count' R u i]
  intro j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
    Bool.and_eq_true, decide_eq_true_eq, PP.isMem_iff]
  have hl (j : Fin k) : (viewOf (R.lt u j)).lab = R.lab j := by rw [PP.viewOf_eq]
  rw [hl, hl, hm]
  exact ⟨fun h => ⟨hp j h.1, h.2, h.1⟩, fun h => ⟨h.2.2, h.2.1⟩⟩

theorem jobsView_find {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {u : ℕ} {i o : Fin k} (hp : R.pos u o = R.pos u i)
    (hl : R.lab o = (viewOf (R.lt u i)).r.head)
    (hr : (R.lt u o).mem.data.val = 1 ∨ IsMember R u o) :
    (viewOf (R.lt u i) :: PP.os R u i).find?
      (fun v => v.lab == (viewOf (R.lt u i)).r.head && (v.role == 1 || isMem v)) =
      some (viewOf (R.lt u o)) := by
  set p : View → Bool := fun v =>
    v.lab == (viewOf (R.lt u i)).r.head && (v.role == 1 || isMem v)
  have hmem : viewOf (R.lt u o) ∈ viewOf (R.lt u i) :: PP.os R u i := by
    by_cases h : o = i
    · subst o; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (PP.os_of R h hp)
  have hlabel (j : Fin k) : (viewOf (R.lt u j)).lab = R.lab j := by rw [PP.viewOf_eq]
  have hok : p (viewOf (R.lt u o)) = true := by
    change (_ == _) && (_ == 1 || isMem (viewOf (R.lt u o))) = true
    rw [hlabel, hl]
    rcases hr with h | h
    · simp [viewOf, h]
    · simp [(PP.isMem_iff R u o).2 h]
  have hfind : ((viewOf (R.lt u i) :: PP.os R u i).find? p).isSome := by
    rw [List.find?_isSome]
    exact ⟨_, hmem, hok⟩
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hfind
  have hvMem := List.mem_of_find?_eq_some hv
  have hvLab := List.find?_some hv
  have hvl : v.lab = (viewOf (R.lt u i)).r.head := by
    change (_ == _) && (_ || _) = true at hvLab
    simpa only [Bool.and_eq_true, beq_iff_eq] using
      (show (v.lab == (viewOf (R.lt u i)).r.head) = true from by
        simp only [Bool.and_eq_true] at hvLab
        exact hvLab.1)
  obtain ⟨j, rfl⟩ : ∃ j, viewOf (R.lt u j) = v := by
    rcases List.mem_cons.mp hvMem with h | h
    · exact ⟨i, h.symm⟩
    · obtain ⟨j, -, -, hj⟩ := PP.mem_os' R h
      exact ⟨j, hj⟩
  rw [hlabel, ← hl] at hvl
  rw [R.hlab hvl] at hv
  exact hv

open Classical in
theorem jobsCountArr {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {b u : ℕ} {x : Fin n} {G h : ℕ} {i : Fin k}
    (hph : PP.Ph R b x G h u) (hi : IsMember R b i)
    (hs : (decode (R.lt u i).reg).stage = 0)
    (hGc : (Finset.univ.filter (fun j => IsMember R b j)).card = G) :
    (((viewOf (R.lt u i) :: PP.os R u i).filter isMem).filter
      (fun v => [0, 1].contains v.r.stage)).length = (viewOf (R.lt u i)).r.gsz := by
  have hmem (j : Fin k) : IsMember R u j ↔ IsMember R b j := by
    unfold IsMember; rw [hph.1 j]
  have low (j : Fin k) (hj : IsMember R b j) :=
    PP.StR_low (hph.2.2.1 j hj) (hph.2.2.2 ⟨i, hi, hs⟩ j hj)
  have hgs : (viewOf (R.lt u i)).r.gsz = G := (hph.2.2.1 i hi).1
  rw [List.filter_filter, PP.count' R u i _ (Finset.univ.filter (fun j => IsMember R b j)),
    hGc, hgs]
  intro j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, PP.isMem_iff, hmem]
  constructor
  · intro hj
    have hsj : [0, 1].contains (viewOf (R.lt u j)).r.stage = true := by
      change [0, 1].contains (decode (R.lt u j).reg).stage = true
      rcases (low j hj).2 with he | he <;> rw [he] <;> rfl
    exact ⟨(low j hj).1.trans (low i hi).1.symm, hsj, hj⟩
  · exact fun hj => hj.2.2

open Classical in
theorem jobsCountRet {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {b u : ℕ} {x : Fin n} {G h : ℕ} {i : Fin k}
    (hph : PP.Ph R b x G h u) (hi : IsMember R b i)
    (hp : R.pos u i = x) (hnd : ¬ PP.AllDn R b x u)
    (hGc : (Finset.univ.filter (fun j => IsMember R b j)).card = G) :
    (((viewOf (R.lt u i) :: PP.os R u i).filter isMem).filter
      (fun v => [3, 4].contains v.r.stage)).length ≠ (viewOf (R.lt u i)).r.gsz := by
  have hmem (j : Fin k) : IsMember R u j ↔ IsMember R b j := by
    unfold IsMember; rw [hph.1 j]
  have hgs : (viewOf (R.lt u i)).r.gsz = G := (hph.2.2.1 i hi).1
  let S := Finset.univ.filter (fun j => IsMember R b j)
  let T := S.filter (fun j => R.pos u j = x ∧ (decode (R.lt u j).reg).stage = 3)
  have hsub : T ⊆ S := Finset.filter_subset _ _
  have hlt : T.card < S.card := by
    apply Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).2 ?_)
    by_contra hn
    apply hnd
    intro j hj
    have hS : j ∈ S := by simp [S, hj]
    have hT : j ∈ T := by
      by_contra ht
      exact hn ⟨j, hS, ht⟩
    exact (Finset.mem_filter.mp hT).2
  rw [List.filter_filter, PP.count' R u i _ T, hgs, ← hGc]
  · exact hlt.ne
  · intro j
    simp only [T, S, Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true,
      PP.isMem_iff, hmem, hp]
    constructor
    · rintro ⟨hj, hpos, hst⟩
      exact ⟨hpos, by change [3, 4].contains (decode (R.lt u j).reg).stage = true; rw [hst]; rfl, hj⟩
    · rintro ⟨hpos, hst, hj⟩
      have hst' : (decode (R.lt u j).reg).stage = 3 ∨ (decode (R.lt u j).reg).stage = 4 := by
        change [3, 4].contains (decode (R.lt u j).reg).stage = true at hst
        simpa using hst
      have hle := PP.StR_stage (hph.2.2.1 j hj)
      exact ⟨hj, hpos, by omega⟩

/-- Probe assignment at a fixed node using the barrier's owner register and member set. -/
noncomputable def barrierJob {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (b : ℕ) (x : Fin n) (o i : Fin k) : ℕ :=
  numberedJob (R.G.degree x) (fun q => if h : q < D then (R.G.rev x ⟨q, h⟩).val else 0)
    (decode (R.lt b o).reg) (jobsRank R b i)

theorem barrierJob_le {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (b : ℕ) (x : Fin n) (o i : Fin k) : barrierJob R b x o i ≤ D :=
  (numberedJob_le _ _ _ _).trans ((jobsOrder_length_le _ _ _).trans (R.G.degree_le x))

open Classical in
theorem jobsRaw_step {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {b u : ℕ} {x : Fin n} {G h : ℕ} {o i : Fin k}
    (hb : ∀ j, (decode (R.lt u j).reg).kk = k ∧ 1 ≤ (R.lt u j).mem.data.val ∧
      (R.lt u j).mem.data.val ≤ 3)
    (hGc : (Finset.univ.filter (fun j => IsMember R b j)).card = G) (hlo : R.lab o = h)
    (hown : ((R.lt b o).mem.data.val = 1 ∧ R.pos b o = x) ∨ IsMember R b o)
    (hph : PP.Ph R b x G h u) (hnd : ¬ PP.AllDn R b x u)
    (hfields : jobsFields (decode (R.lt u o).reg) = jobsFields (decode (R.lt b o).reg)) :
    jobsFields (PP.out R u i).reg = jobsFields (decode (R.lt u i).reg) ∧
    (IsMember R b i → (PP.out R u i).reg.job =
      if (decode (R.lt u i).reg).stage = 0 then barrierJob R b x o i
      else (decode (R.lt u i).reg).job) := by
  have hmem (j : Fin k) : IsMember R u j ↔ IsMember R b j := by
    unfold IsMember; rw [hph.1 j]
  by_cases hi : IsMember R b i
  · have hout : PP.out R u i = stepMember (R.G.degree (R.pos u i)) (PP.revN R u i)
        (viewOf (R.lt u i)) (PP.os R u i) :=
      PP.step_member _ _ _ _ ((hmem i).2 hi)
    have hSt := hph.2.2.1 i hi
    have hhd : (viewOf (R.lt u i)).r.head = h := hSt.2.1
    have hm : (viewOf (R.lt u i)).r.mode = 0 := hSt.2.2.1
    rw [hout]
    rcases hSt.2.2.2 with ⟨hp, hs⟩ | ⟨hp, hs, -⟩ | ⟨hw, -⟩ | ⟨hp, hs⟩
    · have low (j : Fin k) (hj : IsMember R b j) :=
        PP.StR_low (hph.2.2.1 j hj) (hph.2.2.2 ⟨i, hi, hs⟩ j hj)
      have ho : R.pos u o = x ∧ ((R.lt u o).mem.data.val = 1 ∨ IsMember R u o) := by
        rcases hown with ⟨hr, hp'⟩ | hj
        · have hn : ¬ IsMember R b o := by unfold IsMember; omega
          exact ⟨(hph.2.1 o hn).trans hp', Or.inl ((hph.1 o).trans hr)⟩
        · exact ⟨(low o hj).1, Or.inr ((hmem o).2 hj)⟩
      have hf := jobsView_find R (ho.1.trans hp.symm) (hlo.trans hhd.symm) ho.2
      have hc := jobsCountArr R hph hi hs hGc
      obtain ⟨hf', hj⟩ := jobsStepArr (R.G.degree (R.pos u i)) (PP.revN R u i)
        (viewOf (R.lt u i)) (PP.os R u i) (viewOf (R.lt u o)) hs hm hf hc
      refine ⟨hf', fun _ => ?_⟩
      rw [ite_eq_left hs, hj, jobsRank_view R hmem (fun j hj => (low j hj).1.trans hp.symm)]
      change numberedJob (R.G.degree (R.pos u i)) (PP.revN R u i)
        (decode (R.lt u o).reg) (jobsRank R b i) = barrierJob R b x o i
      unfold PP.revN barrierJob
      rw [hp]
      exact numberedJob_congr hfields _
    · obtain ⟨hf, hj⟩ := jobsStepRdy (R.G.degree (R.pos u i)) (PP.revN R u i)
        (viewOf (R.lt u i)) (PP.os R u i) hs hm
      have hn : (decode (R.lt u i).reg).stage ≠ 0 := by omega
      exact ⟨hf, fun _ => (ite_eq_right hn).symm ▸ hj⟩
    · have hs : (viewOf (R.lt u i)).r.stage = 2 := hw.1
      have hn : (decode (R.lt u i).reg).stage ≠ 0 := by
        change (viewOf (R.lt u i)).r.stage ≠ 0
        omega
      rw [PP.stepMember_C (R.G.degree (R.pos u i)) (PP.revN R u i)
        (viewOf (R.lt u i)) (PP.os R u i) hs]
      obtain ⟨hf, hj⟩ := jobsWalk (R.G.degree (R.pos u i)) (PP.revN R u i)
        (viewOf (R.lt u i)) (PP.os R u i)
      exact ⟨hf, fun _ => (ite_eq_right hn).symm ▸ hj⟩
    · have hn : (decode (R.lt u i).reg).stage ≠ 0 := by omega
      rw [PP.stepMember_D (R.G.degree (R.pos u i)) (PP.revN R u i)
        (viewOf (R.lt u i)) (PP.os R u i) hs hm (jobsCountRet R hph hi hp hnd hGc)]
      exact ⟨rfl, fun _ => (ite_eq_right hn).symm⟩
  · have hr : (R.lt u i).mem.data.val = 1 := by
      obtain ⟨-, h1, h3⟩ := hb i
      have hn : ¬ IsMember R u i := fun hm => hi ((hmem i).1 hm)
      unfold IsMember at hn
      omega
    have hno : ∀ v ∈ PP.os R u i, isMem v = true → v.r.stage ≠ 4 := by
      intro v hv hm
      obtain ⟨j, -, -, rfl⟩ := PP.mem_os' R hv
      have hSt := PP.StR_stage (hph.2.2.1 j ((hmem j).1 ((PP.isMem_iff R u j).1 hm)))
      show (decode (R.lt u j).reg).stage ≠ 4
      omega
    unfold PP.out
    rw [PP.step_settled _ _ _ _ hr, PP.stepSettled_idle _ _ _ _ hno]
    exact ⟨rfl, fun hn => (hi hn).elim⟩

/-- The owner fields are frozen during probing, and assigned jobs reflect barrier ranks. -/
def JobsPhase {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (b : ℕ) (x : Fin n) (o : Fin k) (u : ℕ) : Prop :=
  jobsFields (decode (R.lt u o).reg) = jobsFields (decode (R.lt b o).reg) ∧
  ∀ i, IsMember R b i → (decode (R.lt u i).reg).stage ≠ 0 →
    (decode (R.lt u i).reg).job = barrierJob R b x o i

open Classical in
theorem jobsPhase_step {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {b u : ℕ} {x : Fin n} {G h : ℕ} {o : Fin k}
    (hb : ∀ j, (decode (R.lt u j).reg).kk = k ∧ 1 ≤ (R.lt u j).mem.data.val ∧
      (R.lt u j).mem.data.val ≤ 3)
    (hbound : ∀ j a, a ∈ (decode (R.lt u j).reg).toList → a ≤ k + D + 8)
    (hGc : (Finset.univ.filter (fun j => IsMember R b j)).card = G) (hlo : R.lab o = h)
    (hown : ((R.lt b o).mem.data.val = 1 ∧ R.pos b o = x) ∨ IsMember R b o)
    (hph : PP.Ph R b x G h u) (hnd : ¬ PP.AllDn R b x u)
    (hj : JobsPhase R b x o u) : JobsPhase R b x o (u + 1) := by
  have hraw (i : Fin k) := jobsRaw_step (i := i) R hb hGc hlo hown hph hnd hj.1
  have hfinish (i : Fin k) (ha : i ∈ R.act u) :
      decode (R.lt (u + 1) i).reg = finish D k (PP.out R u i).reg := by
    obtain ⟨hk, h1, h3⟩ := hb i
    have hlt : (PP.out R u i).role < rootedDs := by
      have hr : 1 ≤ (PP.out R u i).role ∧ (PP.out R u i).role ≤ 3 :=
        step_role _ _ _ _ h1 h3
      change _ < 4
      omega
    rw [(PP.act_eq R ha (by omega) hlt).2.1, hk]
  refine ⟨?_, fun i hi hs => ?_⟩
  · by_cases ha : o ∈ R.act u
    · rw [hfinish o ha]
      exact (jobsFinish_fields D k _ _ (hraw o).1 (hbound o)).trans hj.1
    · rw [(R.hidle u o ha).2]
      exact hj.1
  · by_cases ha : i ∈ R.act u
    · rw [hfinish i ha]
      have hjob := (hraw i).2 hi
      have hle : (PP.out R u i).reg.job ≤ k + D + 8 := by
        rw [hjob]
        split
        · have := barrierJob_le R b x o i; omega
        · exact hbound i _ (by simp [Reg.toList])
      rw [jobsFinish_job _ _ _ hle, hjob]
      split
      · rfl
      · exact hj.2 i hi (by assumption)
    · rw [(R.hidle u i ha).2] at hs ⊢
      exact hj.2 i hi hs

def JobsValid {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) (t : ℕ) : Prop :=
  (∀ i j, IsMember R t i → IsMember R t j → 0 < (decode (R.lt t i).reg).job →
    (decode (R.lt t i).reg).job = (decode (R.lt t j).reg).job → i = j) ∧
  (∀ i o, IsMember R t i → R.lab o = (decode (R.lt t i).reg).head →
    0 < (decode (R.lt t i).reg).job →
    (decode (R.lt t i).reg).job ≤ (probeOrder (R.G.degree (R.pos t i))
      (PP.revN R t i) (decode (R.lt t o).reg)).length)

theorem jobsValid_of_phase {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {b t : ℕ} {x : Fin n} {G h : ℕ} {o : Fin k}
    (hlo : R.lab o = h) (hph : PP.Ph R b x G h t) (hj : JobsPhase R b x o t)
    (hret : Returned R t) : JobsValid R t := by
  obtain ⟨G', h', -, -, -, hstage, -⟩ := hret
  have hm (i : Fin k) : IsMember R t i ↔ IsMember R b i := by
    unfold IsMember; rw [hph.1 i]
  have hs (i : Fin k) (hi : IsMember R t i) :
      (decode (R.lt t i).reg).job = barrierJob R b x o i :=
    hj.2 i ((hm i).1 hi) (by have := (hstage i hi).1; omega)
  refine ⟨fun i j hi hj' hpos he => ?_, fun i a hi ha _ => ?_⟩
  · rw [hs i hi] at hpos he
    rw [hs j hj'] at he
    exact jobsRank_inj R ((hm i).1 hi) ((hm j).1 hj') (numberedJob_inj hpos he)
  · have hSt := hph.2.2.1 i ((hm i).1 hi)
    have hap : a = o := R.hlab (ha.trans (hSt.2.1.trans hlo.symm))
    subst a
    have hp : R.pos t i = x :=
      (PP.mu_zero hSt (by simp [PP.mu, (hstage i hi).1])).1
    have horder : probeOrder (R.G.degree (R.pos t i)) (PP.revN R t i)
          (decode (R.lt t o).reg) =
        probeOrder (R.G.degree x)
          (fun q => if h : q < D then (R.G.rev x ⟨q, h⟩).val else 0)
          (decode (R.lt b o).reg) := by
      rw [jobsOrder_congr hj.1]
      unfold PP.revN
      rw [hp]
    change (decode (R.lt t i).reg).job ≤ (probeOrder (R.G.degree (R.pos t i)) (PP.revN R t i)
      (decode (R.lt t o).reg)).length
    rw [hs i hi, horder]
    exact numberedJob_le _ _ _ _

open Classical in
/-- At the first Returned round following a DFS barrier, the probe jobs are valid. -/
theorem returned_jobs_of_barrier {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t0 b t : ℕ} (hinit : InitState R t0) (ht0 : t0 ≤ b) (hbt : b ≤ t)
    (hinv : MacroInv R b) (hbar : Barrier R b)
    (hmode : ∀ i, IsMember R b i → (decode (R.lt b i).reg).mode = 0)
    (hfirst : ∀ u, b ≤ u → u < t → ¬ Returned R u) (hret : Returned R t) :
    JobsValid R t := by
  obtain ⟨⟨i, hi⟩, hloc⟩ := hbar
  obtain ⟨G, m, hGc, -, hctx⟩ := hinv.2.2.1 ⟨⟨i, hi⟩, hloc⟩
  obtain ⟨o, hlo, hpo, hro⟩ := hinv.2.2.2.1 ⟨⟨i, hi⟩, hloc⟩ i hi (hmode i hi)
  let x := R.pos b i
  let h := (decode (R.lt b i).reg).head
  have hh : h < k := by change R.lab o = h at hlo; rw [← hlo]; exact R.hlabk o
  have hm : m = 0 := (hctx i i hi hi).2.1.symm.trans (hmode i hi)
  have ho : ((R.lt b o).mem.data.val = 1 ∧ R.pos b o = x) ∨ IsMember R b o := by
    exact hro.imp (fun hr => ⟨hr, hpo⟩) id
  have hown : ∃ o, R.lab o = h ∧
      (((R.lt b o).mem.data.val = 1 ∧ R.pos b o = x) ∨ IsMember R b o) :=
    ⟨o, hlo, ho⟩
  have hG : 0 < G := by rw [← hGc]; exact Finset.card_pos.mpr ⟨i, by simp [hi]⟩
  have hrun : ∀ u, b ≤ u → u ≤ t → PP.Ph R b x G h u ∧ JobsPhase R b x o u := by
    intro u hu
    induction u, hu using Nat.le_induction with
    | base =>
      intro _
      refine ⟨⟨fun _ => rfl, fun _ _ => rfl, fun j hj => ?_, fun _ j hj => ?_⟩,
        ⟨rfl, fun j hj hs => (hs (hloc j i hj hi).2).elim⟩⟩
      · have hc := hctx j i hj hi
        exact ⟨hc.1, hc.2.2.1 hm, hc.2.1.trans hm, Or.inl (hloc j i hj hi)⟩
      · rw [(hloc j i hj hi).2]
        exact Nat.zero_le _
    | succ u hu ih =>
      intro hut
      obtain ⟨hph, hj⟩ := ih (by omega)
      have hnd : ¬ PP.AllDn R b x u := fun hdn =>
        hfirst u hu (by omega) (PP.returned R hGc hG hown hph hdn)
      have hb := basic_run R hinit u (ht0.trans hu)
      have hbound := jobsBound_after_init R hinit u (ht0.trans hu)
      exact ⟨(PP.ph_step R hb hGc hh hown hph hnd).1,
        jobsPhase_step R hb hbound hGc hlo ho hph hnd hj⟩
  obtain ⟨hph, hj⟩ := hrun t hbt le_rfl
  exact jobsValid_of_phase R hlo hph hj hret

/-- Two ARR views with different member sets can assign the same positive job. -/
theorem jobs_duplicate_without_cohort :
    let o : View := ⟨0, 1, {}⟩
    let i : View := ⟨1, 2, { gsz := 1 }⟩
    let j : View := ⟨2, 2, { gsz := 1 }⟩
    (stepMember 1 id i [o]).reg.job = 1 ∧ (stepMember 1 id j [o]).reg.job = 1 := by
  decide

/-- An activated member of a fully returned group records a decision. -/
theorem jobsRecord_ret (deg : ℕ) (revN : ℕ → ℕ) (me : View) (os : List View) (owner : View)
    (hs : me.r.stage = 3) (hm : me.r.mode = 0)
    (hf : (me :: os).find? (fun v => v.lab == me.r.head && (v.role == 1 || isMem v)) =
      some owner)
    (hc : (((me :: os).filter isMem).filter (fun v => [3, 4].contains v.r.stage)).length =
      me.r.gsz) :
    (stepMember deg revN me os).role = me.role ∧ (stepMember deg revN me os).reg.stage = 4 := by
  simp only [stepMember, hs, hm, hf, hc, show ((3 : ℕ) == 2) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, beq_self_eq_true]
  split <;> exact ⟨rfl, rfl⟩

theorem jobsFinish_eq (D k : ℕ) (r : Reg) (hk : r.kk = k)
    (hb : ∀ a ∈ r.toList, a ≤ k + D + 8) : finish D k r = r := by
  unfold finish
  have he : { r with kk := k } = r := by cases r; simp_all
  rw [he]
  unfold Reg.clamp
  have hmap : r.toList.map (fun a => min a (k + D + 8)) = r.toList := by
    calc
      _ = r.toList.map id := by
        apply List.map_congr_left
        intro a ha
        exact min_eq_left (hb a ha)
      _ = _ := List.map_id _
  rw [hmap, Reg.ofList_toList]

open Classical in
theorem jobsStable_consecutive {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t0 u : ℕ} (hinit : InitState R t0) (hu : t0 ≤ u)
    (hret : Returned R u) (hnext : Returned R (u + 1)) :
    ∀ i, R.pos (u + 1) i = R.pos u i ∧
      (R.lt (u + 1) i).mem.data.val = (R.lt u i).mem.data.val ∧
      decode (R.lt (u + 1) i).reg = decode (R.lt u i).reg := by
  obtain ⟨G, h, hGc, -, hcol, hst, hown⟩ := hret
  obtain ⟨G', h', -, -, -, hst', -⟩ := hnext
  intro i
  by_cases ha : i ∈ R.act u
  · obtain ⟨hk, h1, h3⟩ := basic_run R hinit u hu i
    by_cases hi : IsMember R u i
    · obtain ⟨o, hlo, hp, ho⟩ := hown i hi
      obtain ⟨hstage, hgs, hhd, hmode⟩ := hst i hi
      have hf := jobsView_find R hp (hlo.trans hhd.symm) ho
      have hc : (((viewOf (R.lt u i) :: PP.os R u i).filter isMem).filter
          (fun v => [3, 4].contains v.r.stage)).length = (viewOf (R.lt u i)).r.gsz := by
        have hgs' : (viewOf (R.lt u i)).r.gsz = G := hgs
        rw [List.filter_filter, PP.count' R u i _ (Finset.univ.filter (fun j => IsMember R u j)),
          hGc, hgs']
        intro j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.and_eq_true, PP.isMem_iff]
        refine ⟨fun hj => ⟨hcol j i hj hi, ?_, hj⟩, fun hj => hj.2.2⟩
        change [3, 4].contains (decode (R.lt u j).reg).stage = true
        rw [(hst j hj).1]
        rfl
      have hs : PP.out R u i = stepMember (R.G.degree (R.pos u i)) (PP.revN R u i)
          (viewOf (R.lt u i)) (PP.os R u i) := PP.step_member _ _ _ _ hi
      obtain ⟨hr, hs4⟩ := jobsRecord_ret (R.G.degree (R.pos u i)) (PP.revN R u i)
        (viewOf (R.lt u i)) (PP.os R u i) (viewOf (R.lt u o)) hstage hmode hf hc
      rw [← hs] at hr hs4
      have hor : (PP.out R u i).role = (R.lt u i).mem.data.val := hr
      have hlt : (PP.out R u i).role < rootedDs := by rw [hor]; change _ < 4; omega
      obtain ⟨e1, e2, -⟩ := PP.act_eq R ha (by omega) hlt
      have hmem : IsMember R (u + 1) i := by unfold IsMember at hi ⊢; rwa [e1, hor]
      have hstage' := (hst' i hmem).1
      rw [e2, hk] at hstage'
      have hfin : (finish D k (PP.out R u i).reg).stage = min (PP.out R u i).reg.stage (k + D + 8) :=
        (PP.clamp_f _ _).1
      rw [hfin, hs4, min_eq_left (by omega)] at hstage'
      omega
    · have hr : (R.lt u i).mem.data.val = 1 := by unfold IsMember at hi; omega
      have hno : ∀ v ∈ PP.os R u i, isMem v = true → v.r.stage ≠ 4 := by
        intro v hv hm
        obtain ⟨j, -, -, rfl⟩ := PP.mem_os' R hv
        have hh := (hst j ((PP.isMem_iff R u j).1 hm)).1
        change (decode (R.lt u j).reg).stage ≠ 4
        omega
      have hout : PP.out R u i = ⟨1, (viewOf (R.lt u i)).r, none⟩ := by
        unfold PP.out
        rw [PP.step_settled _ _ _ _ hr, PP.stepSettled_idle _ _ _ _ hno]
      have hlt : (PP.out R u i).role < rootedDs := by rw [hout]; exact (by decide : 1 < 4)
      obtain ⟨e1, e2, e3⟩ := PP.act_eq R ha (by omega) hlt
      rw [hout, hk] at e2
      change decode (R.lt (u + 1) i).reg = finish D k (decode (R.lt u i).reg) at e2
      rw [jobsFinish_eq _ _ _ hk (jobsBound_after_init R hinit u hu i)] at e2
      rw [hout] at e1 e3
      exact ⟨e3, e1.trans hr.symm, e2⟩
  · obtain ⟨hp, he⟩ := R.hidle u i ha
    rw [he]
    exact ⟨hp, rfl, rfl⟩

theorem jobsValid_consecutive {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t0 u : ℕ} (hinit : InitState R t0) (hu : t0 ≤ u)
    (hret : Returned R u) (hnext : Returned R (u + 1)) (hj : JobsValid R u) :
    JobsValid R (u + 1) := by
  have he := jobsStable_consecutive R hinit hu hret hnext
  have hm (i : Fin k) : IsMember R (u + 1) i ↔ IsMember R u i := by
    unfold IsMember; rw [(he i).2.1]
  refine ⟨fun i j hi hj' => ?_, fun i o hi => ?_⟩
  · rw [(he i).2.2, (he j).2.2]
    exact hj.1 i j ((hm i).1 hi) ((hm j).1 hj')
  · unfold PP.revN
    rw [(he i).1, (he i).2.2, (he o).2.2]
    exact hj.2 i o ((hm i).1 hi)

/-- It suffices to locate a preceding DFS barrier for the first round of each Returned interval. -/
theorem jobsValid_of_history {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t0 : ℕ} (hinit : InitState R t0)
    (hinv : ∀ u, t0 ≤ u → MacroInv R u)
    (hsource : ∀ t, t0 ≤ t → Returned R t → (∀ u, t = u + 1 → t0 ≤ u → ¬ Returned R u) →
      ∃ b, t0 ≤ b ∧ b ≤ t ∧ Barrier R b ∧
        (∀ i, IsMember R b i → (decode (R.lt b i).reg).mode = 0) ∧
        (∀ u, b ≤ u → u < t → ¬ Returned R u)) :
    ∀ t, t0 ≤ t → Returned R t → JobsValid R t := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base =>
    intro hr
    obtain ⟨b, h0b, hbt, hbar, hm, hfirst⟩ := hsource t0 le_rfl hr (by
      intro u hu htu; omega)
    exact returned_jobs_of_barrier R hinit h0b hbt (hinv b h0b) hbar hm hfirst hr
  | succ u hu ih =>
    intro hr
    by_cases hprev : Returned R u
    · exact jobsValid_consecutive R hinit hu hprev hr (ih hprev)
    · obtain ⟨b, h0b, hbt, hbar, hm, hfirst⟩ := hsource (u + 1) (by omega) hr (by
        intro v hv _
        have h : v = u := by omega
        rwa [h])
      exact returned_jobs_of_barrier R hinit h0b hbt (hinv b h0b) hbar hm hfirst hr


open Classical in
/-- The first Returned round selected by the probe-phase timing bound has valid jobs. -/
theorem probePhase_with_jobs : ∃ E : ℕ, ∀ (n D k : ℕ)
    (R : ARun rootedDs rootedRule rootedInit n D k),
    (∀ i j, R.pos 0 i = R.pos 0 j) → ∀ t0, InitState R t0 →
    (∀ u, t0 ≤ u → MacroInv R u) → ∀ b, t0 ≤ b → Barrier R b →
    (∀ i, IsMember R b i → (decode (R.lt b i).reg).mode = 0) →
    ∀ r, EpochsBy (fun u => R.act (b + u)) E r →
      ∃ t, b < t ∧ t ≤ b + r ∧ Returned R t ∧ JobsValid R t := by
  obtain ⟨E, hE⟩ := rootedRule_probePhase
  refine ⟨E, fun n D k R hroot t0 hinit hinv b h0b hbar hm r hr => ?_⟩
  obtain ⟨t, hb, ht, hret⟩ := hE n D k R hroot t0 hinit hinv b h0b hbar hm r hr
  let P (u : ℕ) := b < u ∧ u ≤ b + r ∧ Returned R u
  have he : ∃ u, P u := ⟨t, hb, ht, hret⟩
  obtain ⟨hb', ht', hr'⟩ := Nat.find_spec he
  refine ⟨Nat.find he, hb', ht', hr', returned_jobs_of_barrier R hinit h0b (by omega)
    (hinv b h0b) hbar hm ?_ hr'⟩
  intro u hbu huf hlu
  rcases hbu.eq_or_lt with heq | hlt
  · subst u
    obtain ⟨⟨i, hi⟩, hstage⟩ := hbar
    obtain ⟨G, h, -, -, -, hs, -⟩ := hlu
    have h0 := (hstage i i hi hi).2
    have h3 := (hs i hi).1
    omega
  · exact (Nat.not_lt_of_ge (Nat.find_min' he (show P u from ⟨hlt, by omega, hlu⟩))) huf


/-- **Probe jobs** at every `Returned` round after `t0`, given a barrier history `hsource`: the positive jobs
of the members are pairwise distinct (job = `ptr + rank + 1`, ranks distinct) and index the probe order of the
owner's register. -/
theorem returned_jobs_of_history {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    {t0 : ℕ} (hinit : InitState R t0)
    (hinv : ∀ u, t0 ≤ u → MacroInv R u)
    (hsource : ∀ t, t0 ≤ t → Returned R t → (∀ u, t = u + 1 → t0 ≤ u → ¬ Returned R u) →
      ∃ b, t0 ≤ b ∧ b ≤ t ∧ Barrier R b ∧
        (∀ i, IsMember R b i → (decode (R.lt b i).reg).mode = 0) ∧
        (∀ u, b ≤ u → u < t → ¬ Returned R u)) :
    ∀ t, t0 ≤ t → Returned R t →
    (∀ i j, IsMember R t i → IsMember R t j → 0 < (decode (R.lt t i).reg).job →
      (decode (R.lt t i).reg).job = (decode (R.lt t j).reg).job → i = j) ∧
    (∀ i o, IsMember R t i → R.lab o = (decode (R.lt t i).reg).head →
      0 < (decode (R.lt t i).reg).job →
      (decode (R.lt t i).reg).job ≤ (probeOrder (R.G.degree (R.pos t i))
        (fun q => if h : q < D then (R.G.rev (R.pos t i) ⟨q, h⟩).val else 0)
        (decode (R.lt t o).reg)).length) := by
  exact jobsValid_of_history R hinit hinv hsource

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

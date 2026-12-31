module

public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.SafetyHistFwdFreshDefs
public import MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run.TraversalCertificate

@[expose] public section

/-!
# Runs of `rootedRule`: the group at a full DFS barrier (hub task 3549 split)

Piece of `fwd_fresh` (hub task 3549, `Run/SafetyHistFwdFresh.lean`): a fresh forward decision targets an
unvisited node (P25 Lemma 8, probe soundness).  `fwd_fresh` is assembled (compiled) from
`FF.fwd_fresh_source`, `FF.dfs_fresh_target` and the four fact lemmas `FF.locFacts`, `FF.anchorFacts`,
`FF.groupFacts`, `FF.scoutFacts`; definitions in `Run/SafetyHistFwdFreshDefs.lean`.

| source | Lean name | status |
|---|---|---|
| [Pattanayak2025OptimalAsync] Alg. 5 (one group, barrier stages), for `rootedRule`: at a full DFS barrier every member stands at the head in stage `3`/`4`, and the round settles nobody on an unvisited node | `FF.groupFacts` | PROVED (start phase: no member is in stage `3` (`Inv`); after it, from the traversal certificate `TC.Cert` (#3722) at round `t`, `FF.gf_cert`: I9 by counting (`GroupOk`, `GrpNode`/`DecCountOk` via `TC.st_count`, `RetGrpOk`) or, for a DFS stop record, by `StopOk` and the common owner of the head (`OwnMode`); I6 by `TC.tree_keep`, `HomesOk`, and `TC.us_exec_run` against `TC.rm_notAcked` (`DecSyncOk`, `StopOk`): no member executes while `w` is in stage `3`) |

Checked before the split by a scratch simulator of `rootedRule` (1590 runs, graphs up to 12 nodes
with self-loops, synchronous / random-subset / one-at-a-time schedules, rooted starts;
`ownscratch/lane3/3549/SimG.lean`): the facts were never violated (201k full barriers, 465k scout
records, 44k depth-2 anchor chains).  Model: fair SSYNC atomic LCM (finding A1).
-/

namespace MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.Dispersion.AsyncLinearTimeSpec
open MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Rule

/-- I9 from the certificate: at a full barrier every member stands at `w`'s node in stage `3`/`4`. -/
theorem FF.gf_members {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k) {t : ℕ}
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (w : Fin k)
    (hw : FF.FullBarrier R t w) :
    ∀ b, IsMember R t b → b ∈ Finset.univ.filter (fun j => R.pos t j = R.pos t w ∧
      ((R.lt t j).mem.data.val = 2 ∨ (R.lt t j).mem.data.val = 3) ∧
      ((decode (R.lt t j).reg).stage = 3 ∨ (decode (R.lt t j).reg).stage = 4)) := by
  obtain ⟨hwm, hw3, hw0, -, hcard⟩ := hw
  have hS : ∀ b ∈ Finset.univ.filter (fun j => R.pos t j = R.pos t w ∧
      ((R.lt t j).mem.data.val = 2 ∨ (R.lt t j).mem.data.val = 3) ∧
      ((decode (R.lt t j).reg).stage = 3 ∨ (decode (R.lt t j).reg).stage = 4)), IsMember R t b := by
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact hb.2.1
  by_cases hex : ∃ g, IsMember R t g ∧ (decode (R.lt t g).reg).stage = 4
  · obtain ⟨g, hg, hg4⟩ := hex
    by_cases hgm : (decode (R.lt t g).reg).mode = 0
    · have hcm := TC.st_count R h w hwm (by omega) (by omega) g hg hg4 hgm
      by_cases hk6 : (decode (R.lt t g).reg).dkind = 6
      · intro b hb
        obtain ⟨hbs, hbm, hbh, -⟩ := h.stop g hg hg4 hgm hk6 b hb
        have hwh := (h.stop g hg hg4 hgm hk6 w hwm).2.2.1
        obtain ⟨o, hlo, -, hho⟩ := h.mode.1 b hb hbm
        obtain ⟨o', hlo', -, hho'⟩ := h.mode.1 w hwm hw0
        have hoo : o = o' := R.hlab (by rw [hlo, hlo', hbh, hwh])
        subst hoo
        have hbb : TC.baseOf R t b = R.pos t b := by
          unfold TC.baseOf; rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
        have hbw : TC.baseOf R t w = R.pos t w := by
          unfold TC.baseOf; rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, hb, hbs⟩
        rw [← hbb, ← hbw, ← hho, ← hho']
      · have hgw : (decode (R.lt t w).reg).gsz = (decode (R.lt t g).reg).gsz := by
          rcases h.group.2.2.1 g w hg hwm hg4 (by omega) hk6 with e | e
          · exact e.1
          · omega
        exact TC.st_sub_all R t _ hS (by rw [hcm, hcard, hgw])
    · exfalso
      have hk := (h.deck g hg hg4).2.1 hgm
      rcases (h.retg g hg hg4 hgm hk).2.1 w hwm (by omega) with e | e <;> omega
  · have hc := h.group.2.2.2 (fun i hi h4 => hex ⟨i, hi, h4⟩) w hwm
    exact TC.st_sub_all R t _ hS (by rw [hc, hcard])

/-- I6 from the certificate: round `t` settles nobody on a node unvisited at `t`. -/
theorem FF.gf_visited {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (w : Fin k)
    (hw : FF.FullBarrier R t w) :
    ∀ x, FF.Visited R (t + 1) x → FF.Visited R t x := by
  obtain ⟨hwm, hw3, -, -, -⟩ := hw
  intro x ⟨s, hs, j, hj1, hjp⟩
  rcases Nat.lt_or_ge s (t + 1) with hlt | hge
  · exact ⟨s, by omega, j, hj1, hjp⟩
  obtain rfl : s = t + 1 := by omega
  have hne := h.basic.2.1 j
  have hlt4 : (R.lt t j).mem.data.val < 4 := (R.lt t j).mem.data.isLt
  have hnh : TC.nextHome R (t + 1) home j = R.pos (t + 1) j := by
    simp [TC.nextHome, hj1]
  by_cases h2 : (R.lt t j).mem.data.val = 2
  · exfalso
    obtain ⟨hdr, -, -, hA⟩ := TC.us_exec_run R h j h2 (by omega)
    exact TC.rm_notAcked R h w j hwm hw3 hdr.1 hdr.2.1 hdr.2.2.1 hA
  have hr : (R.lt t j).mem.data.val = 1 ∨ (R.lt t j).mem.data.val = 3 := by omega
  have hT : TC.TreeAg R t j := by
    rcases hr with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inl e)
  have hkeep : TC.nextHome R (t + 1) home j = home j :=
    (TC.tree_keep R hroot hinit ht h j hT).2.2.2.2.2.2.1
  have hpx : home j = x := by rw [← hkeep, hnh, hjp]
  obtain ⟨s', hs', j', hj'1, hj'p⟩ := h.homes.2.1 j hr
  exact ⟨s', hs', j', hj'1, hj'p.trans hpx⟩

/-- Both facts from the certificate at round `t`. -/
theorem FF.gf_cert {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) {t0 t : ℕ} (hinit : InitState R t0) (ht : t0 ≤ t)
    {home : Fin k → Fin n} {disc : Fin k → ℕ} (h : TC.Cert R t home disc) (w : Fin k)
    (hw : FF.FullBarrier R t w) : FF.GroupFacts R t w := by
  refine ⟨fun j hj => ?_, FF.gf_visited R hroot hinit ht h w hw⟩
  have hm := FF.gf_members R h w hw j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
  exact ⟨hm.1, hm.2.2⟩

/-- **The group at a full barrier** (I9, I6). -/
theorem FF.groupFacts {n D k : ℕ} (R : ARun rootedDs rootedRule rootedInit n D k)
    (hroot : ∀ i j, R.pos 0 i = R.pos 0 j) (t : ℕ) (w : Fin k) (hgood : ∀ s ≤ t, Good R s)
    (hw : FF.FullBarrier R t w) : FF.GroupFacts R t w := by
  classical
  clear hgood
  obtain ⟨t1, h1, -⟩ := rootedRule_init R hroot
  have hex : ∃ t, ∀ i, (R.lt t i).mem.data.val ≠ 0 := by
    refine ⟨t1, fun i h0 => ?_⟩
    have hr := congrArg View.role (h1.2 i)
    have hv : (viewOf (R.lt t1 i)).role = (R.lt t1 i).mem.data.val := rfl
    rw [hv, h0] at hr
    split_ifs at hr
  have hbefore : ∀ s < Nat.find hex, ∃ j, (R.lt s j).mem.data.val = 0 := by
    intro s hs
    have := Nat.find_min hex hs
    push Not at this
    exact this
  have hpre : ∀ s ≤ Nat.find hex, Inv R s := fun s hs =>
    (inv_run R hroot s (fun u hu => hbefore u (by omega))).1
  have hinit : InitState R (Nat.find hex) := by
    refine ⟨(hpre _ le_rfl).1, fun i => ?_⟩
    rcases (hpre _ le_rfl).2 i with h | h
    · exact absurd (congrArg View.role h) (Nat.find_spec hex i)
    · rw [h]; rfl
  by_cases htt : Nat.find hex ≤ t
  · obtain ⟨home, disc, h, -⟩ := FF.lf_after R hroot hpre hinit t htt
    exact FF.gf_cert R hroot hinit htt h w hw
  · exfalso
    obtain ⟨hwm, hw3, -⟩ := hw
    have hv : (R.lt t w).mem.data.val = (viewOf (R.lt t w)).role := rfl
    have hs : (decode (R.lt t w).reg).stage = (viewOf (R.lt t w)).r.stage := rfl
    rcases (hpre t (by omega)).2 w with e | e
    · rw [e] at hv
      have h0 : (R.lt t w).mem.data.val = 0 := hv
      rcases hwm with e' | e' <;> omega
    · rw [e, tgtView_stage] at hs
      omega

end MobilityMatters.Survey.Dispersion.AsyncRootedLinear.Run

module

public import MobilityMatters.Survey.Exploration.TreePolylog.CallSem

@[expose] public section

/-!
# The call lemma: the push decision

At a descent node `w` with parent port `a` and a unique FAIL port `h` (the heavy port), the
frame asks for the value of the parent side and pushes the entry `(d, a)` exactly when `a` is
not the strict unique maximum of the ports `≠ h` (`pushEnt`).

* `recover_ok`: when it does not push, the recovery scan at `w` (ports `≠ h`) chooses `a`.
* `push_mem`: the bookkeeping of the entry bound (the doubling).
-/

namespace MobilityMatters.Survey.Exploration.TreePolylog

open MobilityMatters.Graphs.AgentsRound

variable {V : Type*} {D : ℕ} {G : PortGraph V D}

/-- The FAIL ports of the scan excluding `e`. -/
def failSet (G : PortGraph V D) (j : ℕ) (w : V) (e : ℕ) : Finset ℕ :=
  (Ls G w e).filter (fun q => valN G j w q = none)

section push

variable (j : ℕ) (w : V) (aF hF : Fin D) (hav : aF.val < G.degree w) (hhv : hF.val < G.degree w)
  (hfail : failSet G j w aF.val = {hF.val})

include hfail in
theorem hF_ne_aF : hF ≠ aF := by
  intro h
  have : hF.val ∈ failSet G j w aF.val := by rw [hfail]; simp
  rw [failSet, Finset.mem_filter, mem_Ls, h] at this
  exact this.1.2 rfl

include hfail in
/-- The FAIL ports of the recovery scan (ports `≠ h`) are among `{a}`. -/
theorem failSet_rec_sub : failSet G j w hF.val ⊆ {aF.val} := by
  intro q hq
  rw [failSet, Finset.mem_filter, mem_Ls] at hq
  by_contra hqa
  have : q ∈ failSet G j w aF.val := by
    rw [failSet, Finset.mem_filter, mem_Ls]
    exact ⟨⟨hq.1.1, by simpa using hqa⟩, hq.2⟩
  rw [hfail, Finset.mem_singleton] at this
  exact hq.1.2 this

include hfail hav in
/-- **The recovery is right when nothing was pushed.** -/
theorem recover_ok (A : Frame) (hA : A = accAll (zacc (newFrame 0 0)) (valN G j w)
      (scanList (G.degree w) aF.val 0))
    (hnp : ∀ v, val (G := G) j w aF = some v → A.mx < v) :
    recPortN G j w hF.val = aF.val := by
  set B := accAll (zacc (newFrame 0 0)) (valN G j w) (scanList (G.degree w) hF.val 0) with hB
  have haL : aF.val ∈ Ls G w hF.val := mem_Ls.2 ⟨hav, fun h => hF_ne_aF j w aF hF hfail (Fin.ext h).symm⟩
  unfold recPortN recPort
  rw [← hB]
  rcases hva : val (G := G) j w aF with _ | v
  · -- the parent side FAILs: it is the unique FAIL
    have hfs : failSet G j w hF.val = {aF.val} := by
      apply Finset.Subset.antisymm (failSet_rec_sub j w aF hF hfail)
      rw [Finset.singleton_subset_iff, failSet, Finset.mem_filter]
      exact ⟨haL, by rw [valN_pt j w _ hav, pt_val, hva]⟩
    have hF1 : B.F = 1 := by
      rw [hB, accAll_F_zero j w _ _ rfl]
      exact (congrArg Finset.card hfs).trans (Finset.card_singleton _)
    have hfp : B.fp = aF.val := accAll_fp_zero j w _ _ _ hfs
    rw [if_pos (by omega), hfp]
  · -- the parent side is OK and the strict maximum
    have hlt := hnp v hva
    have hfs : failSet G j w hF.val = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro q hq
      have := failSet_rec_sub j w aF hF hfail hq
      rw [Finset.mem_singleton] at this
      subst this
      rw [failSet, Finset.mem_filter, valN_pt j w _ hav, pt_val, hva] at hq
      exact absurd hq.2 (by simp)
    have hF0 : B.F = 0 := by
      rw [hB, accAll_F_zero j w _ _ rfl]
      exact (congrArg Finset.card hfs).trans (Finset.card_empty)
    rw [if_neg (by omega)]
    have hv1 : 1 ≤ v := by
      have h1 := (val_some_iff.1 hva).1
      have h2 := one_le_sz (G := G) w aF
      rw [h1] at h2
      exact_mod_cast h2
    have hmxA := (accAll_mx_ge (zacc (newFrame 0 0)) (valN G j w) (scanList (G.degree w) aF.val 0)).2
    apply accAll_mp_strict _ _ _ aF.val v (List.mem_toFinset.1 haL)
      (by rw [valN_pt j w _ hav, pt_val, hva]) (by simp [zacc, newFrame]; omega)
    intro q hq hqa
    rcases hvq : valN G j w q with _ | v'
    · -- no other FAIL
      exfalso
      have hqL : q ∈ failSet G j w hF.val := by
        rw [failSet, Finset.mem_filter]; exact ⟨List.mem_toFinset.2 hq, hvq⟩
      rw [hfs] at hqL
      exact absurd hqL (Finset.notMem_empty _)
    · have hq' := mem_scanList.1 hq
      have : v' ≤ A.mx := by
        rw [hA]
        exact hmxA q (mem_scanList.2 ⟨Nat.zero_le _, hq'.2.1, hqa⟩) v' hvq
      simp only [Option.getD_some]
      omega

include hfail hav hhv in
/-- **The doubling**: the next parent side has at least `1 + 2v` walks when the parent side has
`v` walks and some light child has at least `v`. -/
theorem push_double (A : Frame) (hA : A = accAll (zacc (newFrame 0 0)) (valN G j w)
      (scanList (G.degree w) aF.val 0)) (v : ℕ) (hva : val (G := G) j w aF = some v)
    (hle : v ≤ A.mx) :
    ((1 + 2 * v : ℕ) : ℕ∞) ≤ sz (G := G) (G.nbr w hF) (G.rev w hF) := by
  have hv1 : 1 ≤ v := by
    have h1 := (val_some_iff.1 hva).1
    have h2 := one_le_sz (G := G) w aF
    rw [h1] at h2
    exact_mod_cast h2
  -- a light child has the maximum value
  rcases accAll_mx_mem (zacc (newFrame 0 0)) (valN G j w) (scanList (G.degree w) aF.val 0) with
    h0 | ⟨q, hq, hqv⟩
  · rw [← hA, show (zacc (newFrame 0 0)).mx = 0 from rfl] at h0; omega
  · rw [← hA] at hqv
    have hq' := mem_scanList.1 hq
    have hqh : q ≠ hF.val := by
      intro h
      have : hF.val ∈ failSet G j w aF.val := by rw [hfail]; simp
      rw [failSet, Finset.mem_filter, ← h, hqv] at this
      exact absurd this.2 (by simp)
    rw [sz_back w hF hhv]
    have hsub : ({aF, pt G w q hq'.2.1} : Finset (Fin D)) ⊆ oports G w hF := by
      intro c hc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc
      simp only [oports, Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hc with rfl | rfl
      · exact ⟨hav, (hF_ne_aF j w _ hF hfail).symm⟩
      · exact ⟨hq'.2.1, fun h => hqh (congrArg Fin.val h)⟩
    have hne : aF ≠ pt G w q hq'.2.1 := fun h => hq'.2.2 (congrArg Fin.val h).symm
    have h1 := Finset.sum_le_sum_of_subset (f := fun c => sz (G := G) w c) hsub
    rw [Finset.sum_pair hne] at h1
    have h2 : sz (G := G) w aF = v := (val_some_iff.1 hva).1
    have h3 : sz (G := G) w (pt G w q hq'.2.1) = A.mx := by
      rw [← szN_pt w q hq'.2.1]; exact szN_of_some hqv
    rw [h2, h3] at h1
    calc ((1 + 2 * v : ℕ) : ℕ∞) ≤ 1 + ((v : ℕ∞) + (A.mx : ℕ∞)) := by
          push_cast
          have : (v : ℕ∞) ≤ A.mx := by exact_mod_cast hle
          calc (1 : ℕ∞) + 2 * v = 1 + (v + v) := by ring
            _ ≤ 1 + (v + A.mx) := by gcongr
      _ ≤ _ := by gcongr

end push

end MobilityMatters.Survey.Exploration.TreePolylog

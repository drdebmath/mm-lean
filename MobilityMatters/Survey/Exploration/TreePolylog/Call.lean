module

public import MobilityMatters.Survey.Exploration.TreePolylog.CallDesc

@[expose] public section

/-!
# The call lemma (`call_spec`)

**On every port graph, for every level `j`:** from the base `x`, the call `Explore_j(x, p)`
returns to `x` with the value `val j x p` (the size of the branch through `p` if it is below
`2^j`, FAIL otherwise), delivered to the frame below; on the way the frames it adds above the
stack hold at most `Bm j ob` entries, where `ob` is any lower bound on the walks of its outside;
and when the value is OK it has visited every node of the branch.

The proof is by induction on `j`: the start, the descent loop (`descent`), the return phase
(`ret_run`), each sub-call being the induction hypothesis.
-/

namespace MobilityMatters.Survey.Exploration.TreePolylog

open MobilityMatters.Graphs.AgentsRound

variable {V : Type*} {D : ℕ} {G : PortGraph V D}

theorem val_zero (x : V) (p : Fin D) : val (G := G) 0 x p = none := by
  rw [val_none_iff]; simpa using one_le_sz (G := G) x p

/-- **The call lemma.** -/
theorem call_spec : ∀ j, CallSpec G j := by
  intro j
  induction j with
  | zero =>
    intro x p hp ob hob o K
    have h1 := Fs_start0 (G := G) x o (newFrame 0 p.val) K p.val rfl rfl
    rw [val_zero]
    refine (Seg.step (CallP.top (by simp [newFrame])) h1).mono_set ?_
    simp
  | succ j ih =>
    intro x p hp ob hob o K
    have hP0 : CallP (j + 1) ob o K (x, (o, newFrame (j + 1) p.val :: K)) :=
      CallP.top (by simp [newFrame])
    have h1 := Fs_start (G := G) x o (newFrame (j + 1) p.val) K p.val rfl (by simp [newFrame]) hp
    rw [pt_val] at h1
    set y := G.nbr x p with hy
    set f1 : Frame :=
      { newFrame (j + 1) p.val with ctl := .arrive, d := 1, a := (G.rev x p).val, N := 0 } with hf1
    have hav1 : f1.a < G.degree y := G.rev_valid x p hp
    have hpt1 : pt G y f1.a hav1 = G.rev x p := Fin.ext rfl
    have hn1 : G.nbr y (G.rev x p) = x := G.rev_spec x p hp
    have hr1 : G.rev y (G.rev x p) = p := ChooseNextTree.rev_rev G hp
    have hD : DInv (G := G) j x p ob y f1 := by
      refine ⟨rfl, rfl, le_rfl, hav1, ?_, ?_, ?_, ?_, ob, ?_, ?_, ?_⟩
      · rw [hpt1]; exact ⟨G.rev_valid x p hp, hn1, rfl⟩
      · intro e he; simp [hf1, newFrame] at he
      · rw [hpt1, hn1, hr1]; simp [hf1]
      · simp [hf1]
      · rw [hpt1]; exact hob
      · simp [hf1, newFrame]
      · intro h; simp [hf1, newFrame] at h
    obtain ⟨w', f', T, hseg, ⟨hc', hl', hres', hav', hR', hm'⟩, hcov⟩ :=
      descent ih o K _ y f1 rfl hD
    have hret := ret_run ih x ob o K f'.d w' (pt G w' f'.a hav') f'.ent f' hc' hl' rfl rfl rfl hm' hR'
    rw [hres'] at hret
    refine (((Seg.step hP0 h1).trans hseg).trans hret).mono_set ?_
    intro v hv
    split_ifs at hv with hs
    · left; right
      have := hcov hs hav1
      rw [hpt1, hn1, hr1] at this
      exact this hv
    · exact absurd hv (Set.notMem_empty v)

end MobilityMatters.Survey.Exploration.TreePolylog

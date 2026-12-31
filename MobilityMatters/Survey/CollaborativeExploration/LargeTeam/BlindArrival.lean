module

public import MobilityMatters.Survey.CollaborativeExploration.LargeTeam.HardTreeAdversary

@[expose] public section

/-! Hard trees: uniqueness of a blind first arrival. [Dereniowski2015Fast] Thm 4.1 (ii), pp. 47–48. -/

namespace MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree

/-- A robot first enters the heavy node at level j before a visit could inform its parent. -/
def HCtx.BlindFirst (H : HCtx) (q : ℕ → Fin H.Δ) (j : ℕ)
    (a : Fin (H.u.runProgram H.k).agents) (t : ℕ) : Prop :=
  H.pos q t a = nodeAt H.Δ j (q j).val ∧
  (∀ r < t, H.pos q r a ≠ nodeAt H.Δ j (q j).val) ∧
  (∀ r, r + 1 < t → ∀ a', H.pos q r a' ≠ nodeAt H.Δ j (q j).val)

/-- If no robot stood on the heavy node at level `j` (`nodeAt H.Δ j (q j)`) at any round `r < s`, then at round `s` every robot is at level at most `j`. Induction on `s`: a robot climbs past level `j` only by sitting on that node (`H.lv_step`). Used by `HCtx.blindFirst_unique`. -/
private theorem HCtx.level_le_before_heavy (H : HCtx) (q : ℕ → Fin H.Δ)
    {j : ℕ} (hj : 1 ≤ j) : ∀ s,
    (∀ r < s, ∀ a, H.pos q r a ≠ nodeAt H.Δ j (q j).val) →
      ∀ a, H.lv q s a ≤ j := by
  intro s
  induction s with
  | zero =>
    intro _ a
    rw [H.lv_zero]
    exact Nat.zero_le j
  | succ s ih =>
    intro h a
    have hprev := ih (fun r hr => h r (by omega)) a
    have hstep := H.lv_step q s a
    by_contra hle
    have heq : H.lv q s a = j := by omega
    have hhit := hstep.2.1 (by omega) (by omega)
    rw [heq] at hhit
    exact h s (by omega) a hhit

/-- One-round agreement at a light node of level `j`. If `q` and `q'` agree up to level `j`, the runs agree at round `s`, and robot `a` is at level `j` on a node that is neither the heavy node of `q` nor that of `q'`, then its state at round `s+1` is the same under both. The node is light in both trees, so its parent, degree, neighbour and reverse-port data coincide and `round_congr` applies. Used by `HCtx.blindFirst_unique`. -/
private theorem HCtx.run_succ_light (H : HCtx) {q q' : ℕ → Fin H.Δ} {j s : ℕ}
    (hj : 1 ≤ j) (hq : Agree q q' j) (he : H.run q s = H.run q' s)
    (a : Fin (H.u.runProgram H.k).agents) (hl : H.lv q s a = j)
    (hn : H.pos q s a ≠ nodeAt H.Δ j (q j).val)
    (hn' : H.pos q s a ≠ nodeAt H.Δ j (q' j).val) :
    H.run q (s + 1) a = H.run q' (s + 1) a := by
  let x := H.pos q s a
  change hLev H.D H.Δ x = j at hl
  have hx : 1 ≤ x ∧ x ≤ H.D * H.Δ := by
    by_contra hm
    rw [hLev, if_neg hm] at hl
    omega
  obtain ⟨m, c, hc, hxc⟩ := htr_decomp H.hΔ hx.1
  have hbound := hx.2
  rw [hxc] at hbound
  have hmd : m < H.D := (htr_le_iff hc).mp hbound
  have hjm : m + 1 = j := by
    rw [hLev, if_pos hx, hxc, htr_lvOf hc] at hl
    exact hl
  have hlight (p : ℕ → Fin H.Δ) (hp : x ≠ nodeAt H.Δ j (p j).val) :
      isHeavy H.D H.Δ p x = false := by
    rw [hxc, htr_isHeavy p hc hmd, hjm]
    apply decide_eq_false
    intro hh
    apply hp
    rw [← hjm, htr_nodeAt, hxc]
    exact congrArg (fun b : ℕ => 1 + m * H.Δ + b) (by rw [hjm]; exact hh.2)
  have hh : isHeavy H.D H.Δ q x = isHeavy H.D H.Δ q' x :=
    (hlight q hn).trans (hlight q' hn').symm
  have hpar : hPar H.D H.Δ q x = hPar H.D H.Δ q' x := by
    rw [hxc, htr_hPar q hc hmd, htr_hPar q' hc hmd, hq m (by omega)]
  have hdeg : hDeg H.D H.Δ H.κ q x = hDeg H.D H.Δ H.κ q' x := by
    unfold hDeg
    rw [hh]
  have hnbr (r : ℕ) : hNbr H.D H.Δ H.κ q x r = hNbr H.D H.Δ H.κ q' x r := by
    unfold hNbr
    rw [hh, hpar]
  have hrev (r : ℕ) : hRev H.D H.Δ H.κ q x r = hRev H.D H.Δ H.κ q' x r := by
    unfold hRev
    rw [hdeg]
  show MobilityMatters.Assemble.GraphAgents.graphAgentRound (H.inst q) _ (H.run q s) a =
    MobilityMatters.Assemble.GraphAgents.graphAgentRound (H.inst q') _ (H.run q' s) a
  rw [← he]
  exact round_congr H.D H.Δ H.κ H.k H.hD H.hΔ H.hk _ q q' _ a hdeg hnbr hrev

/-- Blind first arrivals determine the heavy child. If `q` and `q'` agree up to level `j` (`1 ≤ j < H.D`) and the same robot `a` is a blind first arrival (`HCtx.BlindFirst`) at round `t` under both, then `q j = q' j`. Before round `t` the two runs coincide, by `HCtx.level_le_before_heavy` and `HCtx.run_succ_light`, so `a` makes the same move and reaches the same node. Used in `LargeLocal/TreeLower.lean` (line 136). -/
theorem HCtx.blindFirst_unique (H : HCtx) (hX : H.XOk)
    {q q' : ℕ → Fin H.Δ} {j t : ℕ} (hj : 1 ≤ j) (hjD : j < H.D)
    (hq : Agree q q' j) (a : Fin (H.u.runProgram H.k).agents)
    (h : H.BlindFirst q j a t) (h' : H.BlindFirst q' j a t) : q j = q' j := by
  cases t with
  | zero =>
    have hhit := h.1
    rw [H.pos_zero] at hhit
    unfold nodeAt at hhit
    omega
  | succ s =>
    have havoid (p : ℕ → Fin H.Δ) (hp : H.BlindFirst p j a (s + 1)) :
        ∀ r < s, ∀ b, H.pos p r b ≠ nodeAt H.Δ j (p j).val :=
      fun r hr => hp.2.2 r (by omega)
    have hlevel : ∀ r ≤ s, ∀ b, H.lv q r b ≤ j := by
      intro r hr
      exact H.level_le_before_heavy q hj r
        (fun v hv => havoid q h v (by omega))
    have he : ∀ r ≤ s, H.run q r = H.run q' r := by
      intro r
      induction r with
      | zero =>
        intro _
        exact H.run_eq hX hq 0 (fun v hv => by omega)
      | succ r ih =>
        intro hr
        have heq := ih (by omega)
        funext b
        have hl := hlevel r (by omega) b
        by_cases hlt : H.lv q r b < j
        · exact H.run_succ_agent hq heq b hlt
        · have hp : H.pos q r b = H.pos q' r b := by
            unfold HCtx.pos
            rw [heq]
          have hn' := havoid q' h' r (by omega) b
          rw [← hp] at hn'
          exact H.run_succ_light hj hq heq b (by omega) (havoid q h r (by omega) b) hn'
    have harrival : H.lv q (s + 1) a = j := by
      unfold HCtx.lv
      rw [h.1]
      exact hLev_nodeAt H.hΔ hj (by omega) (q j).isLt
    have hprev : H.lv q s a < j := by
      have hl := hlevel s le_rfl a
      by_contra hlt
      have hstay := (H.lv_step q s a).2.2 (by omega) (by omega)
      exact h.2.1 s (by omega) (hstay.symm.trans h.1)
    have hstep := H.run_succ_agent hq (he s le_rfl) a hprev
    have hp : H.pos q (s + 1) a = H.pos q' (s + 1) a :=
      congrArg (fun c => c.1.1.val) hstep
    exact Fin.ext (nodeAt_inj (h.1.symm.trans (hp.trans h'.1)))

end MobilityMatters.Survey.CollaborativeExploration.LargeTeamHardTree

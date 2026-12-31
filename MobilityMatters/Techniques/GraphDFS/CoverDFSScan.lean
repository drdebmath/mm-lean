module

public import MobilityMatters.Techniques.GraphDFS.CoverDFSInv

@[expose] public section

/-!
# The covering DFS: the scan phase (6 Nov 2026)

`DInv` (the DFS invariant) holds at the start and is kept by every scan cycle
(`DInv.step_scan`); the cycle that ends the scan establishes the tour invariant `TInv`
(`DInv.step_tour`).  A scan cycle is never stuck (`DInv.not_stuck`: the DFS cannot finish with
fewer than `k ≤ n` visited nodes), and the scan takes at most `10 k` cycles (`DInv.M_fb_le`:
the walk has at most `2 k` moves, and the batches whose probes all meet visited nodes are fewer
than `8 k`, because the free agents outnumber the empty nodes and the depth of the DFS tree is
at most twice their number).
-/

namespace MobilityMatters.Survey.Dispersion.CoverAbs

open Classical
open MobilityMatters.Graphs.AgentsRound

variable {n D k : ℕ} {C : Ctx n D k} {σ : LS n D k}

/-! ## Basic facts during the scan -/

/-- During the scan, the stops change nothing. -/
theorem DInv.pre_eq (hI : DInv C σ) : pre C σ = σ := by
  have h := pre_sd_of (C := C) (σ := σ) (fun x q hc ho => by
    by_cases hx : σ.occ x
    · exact hI.s.empOcc _ (hI.covEmp x q hx hc) ho
    · rw [hI.s.sd0 x hx] at hc; cases hc)
  cases σ
  simp only [pre] at h ⊢
  rw [h]

/-- The parent of a node with parent port `b`. -/
theorem nbr_lpar_of_cov (hS : SInv C σ) {x : Fin n} {q : Fin D} (hx : σ.occ x)
    (hc : (σ.sd x).cov = some q) :
    σ.lpar (C.G.nbr x q) = some (C.G.rev x q) ∧
      C.G.nbr (C.G.nbr x q) (C.G.rev x q) = x := by
  obtain ⟨hq, -, hl⟩ := hS.cov x q hx hc
  exact ⟨hl, nbr_rev C.G hq⟩

/-- **The coverer of a node is unique.** -/
theorem SInv.cov_unique (hS : SInv C σ) {x y : Fin n} {q r : Fin D} (hx : σ.occ x)
    (hy : σ.occ y) (hcx : (σ.sd x).cov = some q) (hcy : (σ.sd y).cov = some r)
    (h : C.G.nbr x q = C.G.nbr y r) : x = y := by
  obtain ⟨h1, h2⟩ := nbr_lpar_of_cov hS hx hcx
  obtain ⟨h3, h4⟩ := nbr_lpar_of_cov hS hy hcy
  rw [h] at h1 h2
  have h5 : C.G.rev x q = C.G.rev y r := Option.some.inj (h1.symm.trans h3)
  rw [h5, h4] at h2
  exact h2.symm

/-- An empty node is covered by its parent. -/
theorem SInv.emp_parent (hS : SInv C σ) {v : Fin n} (hv : v ∈ σ.emp) :
    ∃ x q, σ.occ x ∧ (σ.sd x).cov = some q ∧ C.G.nbr x q = v ∧ (σ.sd x).stp = false ∧
      q.val < deg C x ∧ σ.lpar v = some (C.G.rev x q) ∧ C.G.nbr v (C.G.rev x q) = x := by
  obtain ⟨x, q, hx, hc, hn, hs⟩ := hS.covE v hv
  obtain ⟨hq, -, hl⟩ := hS.cov x q hx hc
  refine ⟨x, q, hx, hc, hn, hs, hq, hn ▸ hl, ?_⟩
  rw [← hn]; exact nbr_rev C.G hq

/-- The root is visited. -/
theorem SInv.root_vis (hS : SInv C σ) : σ.vis C.root := Or.inl hS.rootOcc.1

/-- **A visited neighbour of the head is an ancestor or a descendant of it.** -/
theorem DInv.nbrRel (hI : DInv C σ) {p : Fin D} (hp : p.val < deg C σ.head)
    (hv : σ.vis (C.G.nbr σ.head p)) :
    C.G.nbr σ.head p ∈ σ.anc σ.head ∨ σ.head ∈ σ.anc (C.G.nbr σ.head p) := by
  set w := C.G.nbr σ.head p
  by_cases hw : w ∈ σ.anc σ.head
  · exact Or.inl hw
  · have hne : w ≠ σ.head := C.hloop σ.head p hp
    have hsc := hI.fin w hv hne hw
    have hr : (C.G.rev σ.head p).val < deg C w := rev_lt C.G hp
    have := hI.dfs w hv (C.G.rev σ.head p) (by rw [hsc]; exact hr)
    rw [nbr_rev C.G hp] at this
    rcases this.2.2 with h | h
    · exact Or.inr h
    · exact absurd h hw

/-- The head is the last node of the walk. -/
theorem DInv.head_vis (hI : DInv C σ) : σ.vis σ.head := hI.s.headVis

/-! ## The batch -/

/-- Membership in the batch `U C σ`: a port `q` is in `U` exactly when it lies in the current
batch window `[σ.base, σ.base + σ.W)`, is a valid port of the head (`q.val < deg C σ.head`),
and leads from the head to an unvisited node. This unfolds the definition of `U`. -/
theorem mem_U {q : Fin D} : q ∈ U C σ ↔ σ.base ≤ q.val ∧ q.val < σ.base + σ.W ∧
    q.val < deg C σ.head ∧ ¬ σ.vis (C.G.nbr σ.head q) := by
  simp [U]

/-- If `minU C σ` returns `some q`, then `q` is a member of the batch `U C σ` and is its
least element: every other member `p` of `U C σ` satisfies `q ≤ p`. Here `minU` is the
minimum (in `Fin D` order) of the nonempty finset `U C σ`. -/
theorem minU_spec {q : Fin D} (h : minU C σ = some q) :
    q ∈ U C σ ∧ ∀ p ∈ U C σ, q ≤ p := by
  unfold minU at h
  split_ifs at h with hne
  cases h
  exact ⟨Finset.min'_mem _ _, fun p hp => Finset.min'_le _ _ hp⟩

/-- If `minU C σ` returns `none`, then the batch `U C σ` is empty: `minU` returns `none`
precisely when `U C σ` has no member. So no port in the batch window leads to an
unvisited node. -/
theorem minU_none (h : minU C σ = none) : U C σ = ∅ := by
  unfold minU at h
  split_ifs at h with hne
  exact Finset.not_nonempty_iff_eq_empty.1 hne

/-- A port of the batch that is not in `U` leads to a visited node. -/
theorem vis_of_not_U {p : Fin D} (h1 : σ.base ≤ p.val) (h2 : p.val < σ.base + σ.W)
    (h3 : p.val < deg C σ.head) (h4 : p ∉ U C σ) : σ.vis (C.G.nbr σ.head p) := by
  by_contra hv
  exact h4 (mem_U.2 ⟨h1, h2, h3, hv⟩)

/-- During the scan the batch has at least half the free agents. -/
theorem DInv.F_le_two_W (hI : DInv C σ) : σ.F ≤ 2 * σ.W := by
  unfold LS.W LS.e
  split_ifs with h
  · omega
  · have hemp : σ.head ∈ σ.emp := by
      rcases hI.s.headVis with h' | h'
      · exact absurd h' h
      · exact h'
    have : 1 ≤ σ.cnt := by
      rw [hI.cntE]; exact Finset.card_pos.2 ⟨_, hemp⟩
    have := hI.Fgt
    omega

/-! ## The scan goes on -/

/-- Raising the value of `f` at the single node `v` to `x`, with the hypothesis `h : f v ≤ x`,
never decreases the sum over all nodes: the updated function `Function.update f v x`
agrees with `f` elsewhere and is at least as large at `v`. -/
theorem sum_update_le (f : Fin n → ℕ) (v : Fin n) (x : ℕ) (h : f v ≤ x) :
    ∑ w, f w ≤ ∑ w, Function.update f v x w := by
  apply Finset.sum_le_sum
  intro w _
  by_cases hw : w = v
  · subst hw; simp [h]
  · simp [hw]

/-- Exact form of the change of the total sum when `f` is updated at `v` to `x`: the sum of
the updated function, plus the old value `f v`, equals the old sum plus `x`. The values
at all nodes other than `v` are unchanged. -/
theorem sum_update_eq (f : Fin n → ℕ) (v : Fin n) (x : ℕ) :
    ∑ w, Function.update f v x w + f v = ∑ w, f w + x := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]
  have : ∑ w ∈ Finset.univ.erase v, Function.update f v x w =
      ∑ w ∈ Finset.univ.erase v, f w := by
    apply Finset.sum_congr rfl
    intro w hw
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hw)]
  rw [this]
  simp
  omega

/-- **The scan goes on**: every probe of the batch met a visited node. -/
theorem DInv.cont (hI : DInv C σ) (hU : minU C σ = none)
    (hd : ¬ deg C σ.head ≤ σ.base + σ.W) : DInv C (doCont C σ) := by
  have e : doCont C σ = { σ with
      base := σ.base + σ.W, depP := false,
      sc := Function.update σ.sc σ.head (σ.base + σ.W), fb := σ.fb + 1,
      wsum := σ.wsum + σ.W } := by
    unfold doCont; rw [hI.pre_eq]
  rw [e]
  have hU0 := minU_none hU
  have hS := hI.s
  have hhv := hI.head_vis
  have hbase := hI.headSc.1
  -- the new scan count of the head
  have hdfsH : ∀ p : Fin D, p.val < σ.base + σ.W → p.val < deg C σ.head ∧
      σ.vis (C.G.nbr σ.head p) ∧ (C.G.nbr σ.head p ∈ σ.anc σ.head ∨
        σ.head ∈ σ.anc (C.G.nbr σ.head p)) := by
    intro p hp
    by_cases hpb : p.val < σ.base
    · exact hI.dfs _ hhv p (by rw [← hbase]; exact hpb)
    · have h3 : p.val < deg C σ.head := by omega
      have hv := vis_of_not_U (le_of_not_gt hpb) hp h3 (by rw [hU0]; simp)
      exact ⟨h3, hv, hI.nbrRel h3 hv⟩
  have hnh : ∀ v ∈ σ.anc σ.head, v ≠ σ.head := fun v hv h => hI.ancIrr _ hhv (h ▸ hv)
  refine
    { s := ?_, mode := hI.mode, stp0 := hI.stp0, covEmp := hI.covEmp, cntE := hI.cntE,
      Fgt := hI.Fgt, card := hI.card, root := hI.root, tree := hI.tree, ancVis := hI.ancVis,
      ancIrr := hI.ancIrr, ancTr := hI.ancTr, stack := ?_, headSc := ?_, fin := ?_,
      dfs := ?_, sc0 := ?_, depth := hI.depth, leaf := hI.leaf, llc0 := hI.llc0,
      lcS := hI.lcS, llcV := hI.llcV, lcuF := hI.lcuF, lcuN := hI.lcuN,
      walk := hI.walk.congr rfl rfl (fun _ h => h) (fun _ _ _ => rfl) (fun _ _ _ => rfl),
      wposH := hI.wposH, encH := hI.encH, fwdAll := hI.fwdAll, fwdVis := hI.fwdVis,
      bwdFin := hI.bwdFin, cntM := hI.cntM, count := ?_ }
  · exact { hS with
      dep := fun h => by cases h
      baseLe := ⟨σ.head, by dsimp only; omega⟩ }
  · intro v hv
    obtain ⟨q, h1, h2, h3, h4, h5, h6⟩ := hI.stack v hv
    refine ⟨q, h1, h2, ?_, h4, h5, h6⟩
    simp only [Function.update_of_ne (hnh v hv)]; exact h3
  · dsimp only
    rw [Function.update_self]
    exact ⟨rfl, by omega, hI.headSc.2.2⟩
  · intro v hv hne hna
    simp only [Function.update_of_ne hne]; exact hI.fin v hv hne hna
  · intro v hv p hp
    by_cases hvh : v = σ.head
    · subst hvh
      simp only [Function.update_self] at hp
      exact hdfsH p hp
    · simp only [Function.update_of_ne hvh] at hp
      exact hI.dfs v hv p hp
  · intro v hv
    have : v ≠ σ.head := fun h => hv (h ▸ hhv)
    simp only [Function.update_of_ne this]; exact hI.sc0 v hv
  · have h1 := hI.count
    have h2 := hI.F_le_two_W
    have h3 := sum_update_eq σ.sc σ.head (σ.base + σ.W)
    refine ⟨?_, ?_⟩
    · show (σ.fb + 1) * σ.F ≤ 2 * (σ.wsum + σ.W)
      nlinarith [h1.1]
    · show σ.wsum + σ.W ≤ ∑ w, Function.update σ.sc σ.head (σ.base + σ.W) w
      omega

/-! ## The scan is never stuck -/

/-- During the scan, the parent port of a node other than the root is known. -/
theorem DInv.upPort_some (hI : DInv C σ) (hr : σ.head ≠ C.root) :
    ∃ b, upPort σ = some b ∧ σ.lpar σ.head = some b := by
  obtain ⟨b, hb, -, -, -⟩ := hI.tree _ hI.head_vis hr
  refine ⟨b, ?_, hb⟩
  unfold upPort
  split_ifs with ho
  · rw [hI.s.parS _ ho (fun h => by have := h.1; rw [hI.stp0] at this; cases this), hb]
  · exact hb

/-- **The scan is never stuck**: when the ports of the head are exhausted, the head has a
parent port (the DFS cannot finish with fewer than `k ≤ n` visited nodes). -/
theorem DInv.not_stuck (hI : DInv C σ) (hU : minU C σ = none)
    (hd : deg C σ.head ≤ σ.base + σ.W) : ∃ b, upPort σ = some b ∧ σ.lpar σ.head = some b := by
  by_cases hr : σ.head = C.root
  · exfalso
    have hU0 := minU_none hU
    have hanc : σ.anc σ.head = ∅ := by rw [hr]; exact hI.root
    -- every port of a visited node leads to a visited node
    have hclosed : ∀ v, σ.vis v → ∀ p : Fin D, p.val < deg C v → σ.vis (C.G.nbr v p) := by
      intro v hv p hp
      by_cases hvh : v = σ.head
      · subst hvh
        by_cases hpb : p.val < σ.base
        · exact (hI.dfs _ hv p (by rw [← hI.headSc.1]; exact hpb)).2.1
        · exact vis_of_not_U (le_of_not_gt hpb) (by omega) hp (by rw [hU0]; simp)
      · have hsc := hI.fin v hv hvh (by rw [hanc]; simp)
        exact (hI.dfs v hv p (by rw [hsc]; exact hp)).2.1
    have hall : ∀ w, σ.vis w := by
      intro w
      induction C.hconn C.root w with
      | refl => exact hI.s.root_vis
      | tail _ hab ih =>
        obtain ⟨q, hq, rfl⟩ := hab
        exact hclosed _ ih q hq
    have h1 : visN σ = n := by
      unfold visN
      rw [Finset.filter_true_of_mem (fun v _ => hall v)]
      simp
    have h2 := visN_eq hI.s.empOcc
    have h3 := hI.card
    have h4 := hI.Fgt
    have h5 := hI.cntE
    have h6 := C.hkn
    omega
  · exact hI.upPort_some hr

/-! ## Appending a move to the walk -/

/-- At index `0`, `Enc C σ o 0 x` forces the pointer `o` to be `none`: by definition of
`Enc`, `o = none` exactly when `i = 0` or the move `i - 1` was forward, and `i = 0`
satisfies the first alternative. No hypothesis on `x` or on the move history is needed. -/
theorem Enc_none_zero {σ : LS n D k} {o : Option (Fin D)} {x : Fin n} (h : Enc C σ o 0 x) :
    o = none := h.1.2 (Or.inl rfl)

/-- `Enc` only reads the move `i - 1`, and nothing when `i = 0`. -/
theorem Enc_congr' {σ σ' : LS n D k} {i : ℕ} (h : 0 < i → σ'.mvf (i - 1) = σ.mvf (i - 1))
    (o : Option (Fin D)) (x : Fin n) : Enc C σ' o i x ↔ Enc C σ o i x := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · constructor
    · intro h'
      have := Enc_none_zero h'
      subst this
      exact ⟨by simp, by simp⟩
    · intro h'
      have := Enc_none_zero h'
      subst this
      exact ⟨by simp, by simp⟩
  · unfold Enc; rw [h hi]

/-- The walk position `wpos C σ i` depends only on the moves `σ.mvf` before index `i`.
If `σ'` and `σ` agree on `mvf` at every index below `lim`, then for every `i ≤ lim`
their walk positions at `i` agree (for `i = 0` both are the root, and for `i > 0` both
are the destination of move `i - 1`). -/
theorem wpos_congr' {σ σ' : LS n D k} {lim : ℕ} (h : ∀ i < lim, σ'.mvf i = σ.mvf i) {i : ℕ}
    (hi : i ≤ lim) : wpos C σ' i = wpos C σ i := by
  unfold wpos
  split_ifs with h0
  · rfl
  · rw [h (i - 1) (by omega)]

/-- One step after the `i`-th move, the walk is at that move's destination: by definition
`wpos C σ (i + 1)` is `(σ.mvf ((i + 1) - 1)).dst`, i.e. `(σ.mvf i).dst`. -/
theorem wpos_succ {σ : LS n D k} (i : ℕ) : wpos C σ (i + 1) = (σ.mvf i).dst := by
  simp [wpos]

/-- **The walk facts after appending the move `lim`.** -/
theorem WInv.extend {σ σ' : LS n D k} {lim : ℕ} (h : WInv C σ lim)
    (hmv : ∀ i < lim, σ'.mvf i = σ.mvf i) (hlpar : ∀ v, σ.vis v → σ'.lpar v = σ.lpar v)
    (hvis : ∀ v, σ.vis v → σ'.vis v)
    (hup : ∀ i < lim, (σ.mvf i).fwd = true → upPtr σ' (σ.mvf i).dst = upPtr σ (σ.mvf i).dst)
    (hdown : ∀ i < lim, (σ.mvf i).fwd = false →
      downPtr C σ' (σ.mvf i).src = downPtr C σ (σ.mvf i).src)
    (hsrc : (σ'.mvf lim).src = wpos C σ lim) (hvisN : σ'.vis (σ'.mvf lim).dst)
    (hfwdN : (σ'.mvf lim).fwd = true →
      (∃ b, σ'.lpar (σ'.mvf lim).dst = some b ∧ b.val < deg C (σ'.mvf lim).dst ∧
        C.G.nbr (σ'.mvf lim).dst b = (σ'.mvf lim).src) ∧
      Enc C σ' (upPtr σ' (σ'.mvf lim).dst) lim (σ'.mvf lim).src ∧
      (∀ i < lim, (σ.mvf i).fwd = true → (σ.mvf i).dst ≠ (σ'.mvf lim).dst) ∧
      (σ'.mvf lim).dst ≠ C.root)
    (hbwdN : (σ'.mvf lim).fwd = false →
      (∃ b, σ'.lpar (σ'.mvf lim).src = some b ∧ b.val < deg C (σ'.mvf lim).src ∧
        C.G.nbr (σ'.mvf lim).src b = (σ'.mvf lim).dst) ∧
      Enc C σ' (downPtr C σ' (σ'.mvf lim).src) lim (σ'.mvf lim).src ∧
      ∃ j < lim, (σ.mvf j).fwd = true ∧ (σ.mvf j).dst = (σ'.mvf lim).src) :
    WInv C σ' (lim + 1) := by
  have hwp : ∀ i ≤ lim, wpos C σ' i = wpos C σ i := fun i hi => wpos_congr' hmv hi
  have hEnc : ∀ i ≤ lim, ∀ o x, Enc C σ' o i x ↔ Enc C σ o i x :=
    fun i hi o x => Enc_congr' (fun h0 => hmv _ (by omega)) o x
  have hsrcV : σ.vis (σ'.mvf lim).src := by rw [hsrc]; exact h.visW lim le_rfl
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi hf => ?_, fun i hi hf => ?_,
    fun i j hi hj hfi hfj hd => ?_, fun i hi hf => ?_, fun i hi hf => ?_⟩
  · rcases Nat.lt_or_ge i (lim + 1) with hlt | hge
    · rw [hwp i (by omega)]; exact hvis _ (h.visW i (by omega))
    · have : i = lim + 1 := by omega
      subst this; rw [wpos_succ]; exact hvisN
  · rcases Nat.lt_or_ge i lim with hlt | hge
    · rw [hmv i hlt, hwp i hlt.le]; exact h.src i hlt
    · have : i = lim := by omega
      subst this; rw [hsrc, hwp i le_rfl]
  · rcases Nat.lt_or_ge i lim with hlt | hge
    · rw [hmv i hlt] at hf ⊢
      obtain ⟨⟨b, h1, h2, h3⟩, h4, h5⟩ := h.fwdF i hlt hf
      refine ⟨⟨b, by rw [hlpar _ h4]; exact h1, h2, h3⟩, hvis _ h4, ?_⟩
      rw [hEnc i hlt.le, hup i hlt hf]; exact h5
    · have : i = lim := by omega
      subst this
      obtain ⟨h1, h2, -, -⟩ := hfwdN hf
      exact ⟨h1, hvisN, h2⟩
  · rcases Nat.lt_or_ge i lim with hlt | hge
    · rw [hmv i hlt] at hf ⊢
      obtain ⟨⟨b, h1, h2, h3⟩, h4, h5⟩ := h.bwdF i hlt hf
      refine ⟨⟨b, by rw [hlpar _ h4]; exact h1, h2, h3⟩, hvis _ h4, ?_⟩
      rw [hEnc i hlt.le, hdown i hlt hf]; exact h5
    · have : i = lim := by omega
      subst this
      obtain ⟨h1, h2, -⟩ := hbwdN hf
      exact ⟨h1, hvis _ hsrcV, h2⟩
  · rcases Nat.lt_or_ge i lim with hilt | hige <;> rcases Nat.lt_or_ge j lim with hjlt | hjge
    · rw [hmv i hilt] at hfi hd; rw [hmv j hjlt] at hfj hd
      exact h.fwdInj i j hilt hjlt hfi hfj hd
    · have : j = lim := by omega
      subst this
      rw [hmv i hilt] at hfi hd
      exact absurd hd ((hfwdN hfj).2.2.1 i hilt hfi)
    · have : i = lim := by omega
      subst this
      rw [hmv j hjlt] at hfj hd
      exact absurd hd.symm ((hfwdN hfi).2.2.1 j hjlt hfj)
    · omega
  · rcases Nat.lt_or_ge i lim with hlt | hge
    · rw [hmv i hlt] at hf ⊢
      obtain ⟨j, hj, h1, h2⟩ := h.bwdPrev i hlt hf
      exact ⟨j, hj, by rw [hmv j (by omega)]; exact h1, by rw [hmv j (by omega)]; exact h2⟩
    · have : i = lim := by omega
      subst this
      obtain ⟨-, -, j, hj, h1, h2⟩ := hbwdN hf
      exact ⟨j, hj, by rw [hmv j hj]; exact h1, by rw [hmv j hj]; exact h2⟩
  · rcases Nat.lt_or_ge i lim with hlt | hge
    · rw [hmv i hlt] at hf ⊢; exact h.fwdRoot i hlt hf
    · have : i = lim := by omega
      subst this
      exact (hfwdN hf).2.2.2

/-! ## The backward move -/

/-- During the scan, no node is `Filled`: `Filled σ x` would require `(σ.sd x).stp = true`,
but the scan invariant `hI` includes `hI.stp0`, that every node's `stp` field is `false`
(and the `cov = none` half of `Filled` is not needed). -/
theorem DInv.not_filled (hI : DInv C σ) (x : Fin n) : ¬ Filled σ x := fun h => by
  have := h.1; rw [hI.stp0] at this; cases this

/-- No ancestor of the head is the head itself: `hv : v ∈ σ.anc σ.head` together with
`v = σ.head` would give `σ.head ∈ σ.anc σ.head`, contradicting the irreflexivity part
`hI.ancIrr` of the scan invariant applied to the visited head. -/
theorem DInv.anc_head_ne (hI : DInv C σ) {v : Fin n} (hv : v ∈ σ.anc σ.head) : v ≠ σ.head :=
  fun h => hI.ancIrr _ hI.head_vis (h ▸ hv)

/-- The covering settled nodes only depend on the settled agents and the covered ports. -/
theorem covering_congr {σ σ' : LS n D k} (ho : ∀ x, σ'.occ x ↔ σ.occ x)
    (hc : ∀ x, (σ'.sd x).cov = (σ.sd x).cov) (s : Finset (Fin n)) :
    covering σ' s = covering σ s := by
  unfold covering
  apply Finset.filter_congr
  intro x _
  rw [ho x, hc x]

/-- **The backward move keeps the DFS invariant.** -/
theorem DInv.bwd (hI : DInv C σ) (hU : minU C σ = none) (hd : deg C σ.head ≤ σ.base + σ.W)
    {b : Fin D} (hb : upPort σ = some b) : DInv C (doBwd C σ b) := by
  have hS := hI.s
  have hhv := hI.head_vis
  have hhr : σ.head ≠ C.root := by
    intro hr
    unfold upPort at hb
    have h1 : σ.occ σ.head := hr ▸ hS.rootOcc.1
    rw [if_pos h1, hr, hS.rootOcc.2.1] at hb
    cases hb
  obtain ⟨b', hb', hlb⟩ := hI.upPort_some hhr
  rw [hb] at hb'; cases hb'
  obtain ⟨b'', hlb', hbd, hxv0, hanc0⟩ := hI.tree _ hhv hhr
  rw [hlb] at hlb'; cases hlb'
  obtain ⟨x, hx⟩ : ∃ x, x = C.G.nbr σ.head b := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r, r = C.G.rev σ.head b := ⟨_, rfl⟩
  rw [← hx] at hxv0 hanc0
  have hxv : σ.vis x := hxv0
  have hanc : σ.anc σ.head = insert x (σ.anc x) := hanc0
  have hxr : C.G.nbr x r = σ.head := by rw [hx, hr]; exact nbr_rev C.G hbd
  have hrd : r.val < deg C x := by rw [hx, hr]; exact rev_lt C.G hbd
  have hxanc : x ∈ σ.anc σ.head := by rw [hanc]; exact Finset.mem_insert_self _ _
  have hxh : x ≠ σ.head := by rw [hx]; exact C.hloop _ b hbd
  have hxx : x ∉ σ.anc x := hI.ancIrr x hxv
  have hancx : σ.anc x ⊆ σ.anc σ.head := hI.ancTr _ hhv x hxanc
  have hhx : σ.head ∉ σ.anc x := fun hm => hI.ancIrr _ hhv (hancx hm)
  -- the stack entry of `x` points to the head
  obtain ⟨qx, hlx, hqx, hscx, hnx, hxin, -⟩ := hI.stack x hxanc
  have hnxh : C.G.nbr x qx = σ.head := by
    rcases hnx with h1 | h1
    · exact h1
    · exfalso
      rw [hanc] at h1
      rcases Finset.mem_insert.1 h1 with h2 | h2
      · exact C.hloop x qx hqx h2
      · exact hxx (hI.ancTr x hxv _ h2 hxin)
  have hqr : qx = r := port_inj C.G hqx hrd (hnxh.trans hxr.symm)
  rw [hqr] at hlx hscx hnxh
  -- an empty head is covered by `x`
  have hcovx : ¬ σ.occ σ.head → σ.occ x ∧ (σ.sd x).cov = some r := by
    intro ho
    have hemp : σ.head ∈ σ.emp := hhv.resolve_left ho
    obtain ⟨y, q, hy, hcy, hny, -, hq, hly, hnyy⟩ := hS.emp_parent hemp
    rw [hlb] at hly; cases hly
    have hyx : y = x := by rw [hx]; exact hnyy.symm
    subst hyx
    have : q = r := port_inj C.G hq hrd (hny.trans hnxh.symm)
    subst this
    exact ⟨hy, hcy⟩
  -- the new data of the nodes
  obtain ⟨sd', hsd'⟩ : ∃ f : Fin n → SD D, f = if σ.occ σ.head then σ.sd else
      Function.update σ.sd x { σ.sd x with lcu := σ.lcH } := ⟨_, rfl⟩
  have hsdf : ∀ z, (sd' z).par = (σ.sd z).par ∧ (sd' z).ps = (σ.sd z).ps ∧
      (sd' z).lc = (σ.sd z).lc ∧ (sd' z).cov = (σ.sd z).cov ∧ (sd' z).stp = (σ.sd z).stp := by
    intro z
    rw [hsd']
    split_ifs
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · by_cases hz : z = x
      · subst hz; simp
      · simp [Function.update_of_ne hz]
  have hsdl : ∀ z, (sd' z).lcu = if ¬ σ.occ σ.head ∧ z = x then σ.lcH else (σ.sd z).lcu := by
    intro z
    rw [hsd']
    split_ifs with h1 h2 h2
    · exact absurd h1 h2.1
    · rfl
    · rw [h2.2]; simp
    · rw [Function.update_of_ne (fun hz => h2 ⟨h1, hz⟩)]
  have hlcu_ne : ∀ y, ¬ (¬ σ.occ σ.head ∧ y = x) → (sd' y).lcu = (σ.sd y).lcu := by
    intro y hy; rw [hsdl, if_neg hy]
  have e : doBwd C σ b = { σ with
      head := x, base := r.val + 1, lcH := some r, sd := sd', depP := decide (¬ σ.occ σ.head),
      sc := Function.update σ.sc σ.head (deg C σ.head),
      mvf := Function.update σ.mvf σ.M ⟨σ.head, x, false⟩, M := σ.M + 1,
      nb := σ.nb + 1 } := by
    unfold doBwd; rw [hI.pre_eq, hsd', hx, hr]
  rw [e]
  set σ' : LS n D k := { σ with
      head := x, base := r.val + 1, lcH := some r, sd := sd', depP := decide (¬ σ.occ σ.head),
      sc := Function.update σ.sc σ.head (deg C σ.head),
      mvf := Function.update σ.mvf σ.M ⟨σ.head, x, false⟩, M := σ.M + 1,
      nb := σ.nb + 1 } with hσ'
  have hmvo : ∀ i < σ.M, σ'.mvf i = σ.mvf i := fun i hi => Function.update_of_ne (by omega) _ _
  have hmvM : σ'.mvf σ.M = ⟨σ.head, x, false⟩ := Function.update_self _ _ _
  -- the ports of the head are all scanned
  have hdfsH : ∀ p : Fin D, p.val < deg C σ.head → p.val < deg C σ.head ∧
      σ.vis (C.G.nbr σ.head p) ∧
      (C.G.nbr σ.head p ∈ σ.anc σ.head ∨ σ.head ∈ σ.anc (C.G.nbr σ.head p)) := by
    intro p hp
    by_cases hpb : p.val < σ.base
    · exact hI.dfs _ hhv p (by rw [← hI.headSc.1]; exact hpb)
    · have hv := vis_of_not_U (le_of_not_gt hpb) (by omega) hp (by rw [minU_none hU]; simp)
      exact ⟨hp, hv, hI.nbrRel hp hv⟩
  have hcovsd : ∀ z, (σ'.sd z).cov = (σ.sd z).cov := fun z => (hsdf z).2.2.2.1
  have hcovering : ∀ s, covering σ' s = covering σ s :=
    covering_congr (fun _ => Iff.rfl) hcovsd
  have hFilled : ∀ z, Filled σ' z ↔ Filled σ z := by
    intro z; unfold Filled; rw [(hsdf z).2.2.2.2, (hsdf z).2.2.2.1]
  refine
    { s := ?_, mode := hI.mode, stp0 := fun z => (hsdf z).2.2.2.2.trans (hI.stp0 z),
      covEmp := fun y q hy hc => hI.covEmp y q hy ((hcovsd y).symm.trans hc),
      cntE := hI.cntE, Fgt := hI.Fgt, card := hI.card, root := hI.root, tree := hI.tree,
      ancVis := hI.ancVis, ancIrr := hI.ancIrr, ancTr := hI.ancTr, stack := ?_, headSc := ?_,
      fin := ?_, dfs := ?_, sc0 := ?_, depth := ?_, leaf := ?_, llc0 := hI.llc0,
      lcS := fun z hz => (hsdf z).2.2.1.trans (hI.lcS z hz), llcV := hI.llcV,
      lcuF := ?_, lcuN := ?_, walk := ?_, wposH := ?_, encH := ?_, fwdAll := ?_,
      fwdVis := ?_, bwdFin := ?_, cntM := ?_, count := ?_ }
  · -- the structural invariant
    refine
      { inj := hS.inj, sd0 := ?_, empOcc := hS.empOcc, covE := ?_, cov := ?_, covF := ?_,
        headVis := hxv, dep := ?_, lcuH := ?_, parS := ?_, rootOcc := ?_, pv := ?_,
        pvG := ?_, baseLe := ⟨x, by show r.val + 1 ≤ deg C x; omega⟩, cntLe := hS.cntLe }
    · intro z hz
      show sd' z = {}
      rw [hsd']
      split_ifs with hoh
      · exact hS.sd0 z hz
      · by_cases hzx : z = x
        · subst hzx; exact absurd (hcovx hoh).1 hz
        · rw [Function.update_of_ne hzx]; exact hS.sd0 z hz
    · intro v hv
      obtain ⟨y, q, hy, hc, hn, hs⟩ := hS.covE v hv
      exact ⟨y, q, hy, (hcovsd y).trans hc, hn, (hsdf y).2.2.2.2.trans hs⟩
    · intro y q hy hc
      exact hS.cov y q hy ((hcovsd y).symm.trans hc)
    · intro y q hy hc ho
      rw [hcovsd]; exact hS.covF y q hy ((hcovsd y).symm.trans hc) ho
    · intro hdp
      have hdp' : decide (¬ σ.occ σ.head) = true := hdp
      have hno : ¬ σ.occ σ.head := by simpa using hdp'
      exact ⟨(hcovx hno).1, hI.mode, by have := hI.Fgt; show 0 < σ.F; omega⟩
    · intro _ y q hy hc hn
      have hc' : (σ.sd y).cov = some q := (hcovsd y).symm.trans hc
      have hn' : C.G.nbr y q = x := hn
      have hyx : ¬ (¬ σ.occ σ.head ∧ y = x) := by
        rintro ⟨-, hyx⟩
        exact C.hloop y q (hS.cov y q hy hc').1 (hn'.trans hyx.symm)
      show (sd' y).lcu = none
      rw [hlcu_ne y hyx]
      exact hI.lcuN y q hy hc' (Or.inr (by rw [hn']; exact hxanc))
    · intro z hz hf
      show (sd' z).par = σ.lpar z
      rw [(hsdf z).1]; exact hS.parS z hz ((hFilled z).not.1 hf)
    · exact ⟨hS.rootOcc.1, (hsdf _).1.trans hS.rootOcc.2.1, hS.rootOcc.2.2⟩
    · intro z
      obtain ⟨h1, h2, h3, h4, h5⟩ := hS.pv z
      refine ⟨by show PVo C (sd' z).par; rw [(hsdf z).1]; exact h1,
        by show PVo C (sd' z).ps; rw [(hsdf z).2.1]; exact h2,
        by show PVo C (sd' z).lc; rw [(hsdf z).2.2.1]; exact h3,
        by show PVo C (sd' z).cov; rw [(hsdf z).2.2.2.1]; exact h4, ?_⟩
      show PVo C (sd' z).lcu
      rw [hsdl]
      split_ifs
      · exact hS.pvG.1
      · exact h5
    · refine ⟨?_, hS.pvG.2⟩
      intro q hq; cases hq; exact ⟨x, hrd⟩
  · -- the stack
    intro v hv
    have hvh : v ∈ σ.anc σ.head := hancx hv
    have hvne : v ≠ σ.head := hI.anc_head_ne hvh
    obtain ⟨q, h1, h2, h3, h4, h5, h6⟩ := hI.stack v hvh
    refine ⟨q, h1, h2, ?_, ?_, h5, h6⟩
    · show Function.update σ.sc σ.head (deg C σ.head) v = q.val + 1
      rw [Function.update_of_ne hvne]; exact h3
    · show C.G.nbr v q = x ∨ C.G.nbr v q ∈ σ.anc x
      rcases h4 with h4 | h4
      · exfalso
        rw [h4, hlb] at h6
        have hbq : b = C.G.rev v q := Option.some.inj h6
        have hvx : v = x := by
          rw [hx, hbq]
          have := nbr_rev C.G h2
          rw [h4] at this
          exact this.symm
        rw [hvx] at hv
        exact hxx hv
      · rw [hanc] at h4
        rcases Finset.mem_insert.1 h4 with h7 | h7
        · exact Or.inl h7
        · exact Or.inr h7
  · show r.val + 1 = Function.update σ.sc σ.head (deg C σ.head) x ∧
      Function.update σ.sc σ.head (deg C σ.head) x ≤ deg C x ∧ σ.llc x = some r
    rw [Function.update_of_ne hxh]
    exact ⟨hscx.symm, by omega, hlx⟩
  · intro v hv hne hna
    show Function.update σ.sc σ.head (deg C σ.head) v = deg C v
    by_cases hvh : v = σ.head
    · rw [hvh]; simp
    · rw [Function.update_of_ne hvh]
      refine hI.fin v hv hvh ?_
      rw [hanc]
      intro hm
      rcases Finset.mem_insert.1 hm with h1 | h1
      · exact hne h1
      · exact hna h1
  · intro v hv p hp
    change p.val < Function.update σ.sc σ.head (deg C σ.head) v at hp
    by_cases hvh : v = σ.head
    · rw [hvh] at hp ⊢
      rw [Function.update_self] at hp
      exact hdfsH p hp
    · rw [Function.update_of_ne hvh] at hp
      exact hI.dfs v hv p hp
  · intro v hv
    have : v ≠ σ.head := fun hvh => hv (hvh ▸ hhv)
    show Function.update σ.sc σ.head (deg C σ.head) v = 0
    rw [Function.update_of_ne this]; exact hI.sc0 v hv
  · intro v hv
    rw [hcovering]; exact hI.depth v hv
  · intro y hy hc
    have hc' : (σ.sd y).cov = none := (hcovsd y).symm.trans hc
    obtain ⟨h1, h2, h3⟩ := hI.leaf y hy hc'
    refine ⟨h1, ?_, h3⟩
    show (sd' y).lcu = none
    rw [hlcu_ne y ?_]
    · exact h2
    · rintro ⟨hno, hyx⟩
      rw [hyx, (hcovx hno).2] at hc'; cases hc'
  · intro y q hy hc hcx hca
    have hc' : (σ.sd y).cov = some q := (hcovsd y).symm.trans hc
    show (sd' y).lcu = σ.llc (C.G.nbr y q)
    by_cases hch : C.G.nbr y q = σ.head
    · -- the head was empty, covered by `x`
      have hemp : σ.head ∈ σ.emp := hch ▸ hI.covEmp y q hy hc'
      have hno : ¬ σ.occ σ.head := hS.empOcc _ hemp
      obtain ⟨hxo, hxc⟩ := hcovx hno
      have hyx : y = x := hS.cov_unique hy hxo hc' hxc (hch.trans hnxh.symm)
      rw [hsdl, if_pos ⟨hno, hyx⟩, hch, hI.headSc.2.2]
    · have hna : C.G.nbr y q ∉ σ.anc σ.head := by
        rw [hanc]
        intro hm
        rcases Finset.mem_insert.1 hm with h1 | h1
        · exact hcx h1
        · exact hca h1
      rw [hlcu_ne y ?_]
      · exact hI.lcuF y q hy hc' hch hna
      · rintro ⟨hno, hyx⟩
        obtain ⟨-, hxc⟩ := hcovx hno
        rw [hyx, hxc] at hc'; cases hc'
        rw [hyx] at hch
        exact hch hnxh
  · intro y q hy hc hcx
    have hc' : (σ.sd y).cov = some q := (hcovsd y).symm.trans hc
    have hin : C.G.nbr y q ∈ σ.anc σ.head := by
      rcases hcx with h1 | h1
      · rw [show C.G.nbr y q = x from h1]; exact hxanc
      · exact hancx h1
    show (sd' y).lcu = none
    rw [hlcu_ne y ?_]
    · exact hI.lcuN y q hy hc' (Or.inr hin)
    · rintro ⟨hno, hyx⟩
      obtain ⟨-, hxc⟩ := hcovx hno
      rw [hyx, hxc] at hc'; cases hc'
      rw [hyx, hnxh] at hin
      exact hI.ancIrr _ hhv hin
  · -- the walk
    refine hI.walk.extend hmvo (fun _ _ => rfl) (fun _ h => h) ?_ ?_ ?_ ?_ ?_ ?_
    · intro i _ _
      unfold upPtr
      show (if σ.occ _ then (sd' _).ps else none) = _
      rw [(hsdf _).2.1]
    · intro i hi hf
      obtain ⟨hne, -⟩ := hI.bwdFin i hi hf
      have hsv : σ.vis (σ.mvf i).src := (hI.walk.bwdF i hi hf).2.1
      unfold downPtr
      show (if σ.occ _ then (sd' _).lc else
        match σ.lpar (σ.mvf i).src with
        | some b => (sd' (C.G.nbr (σ.mvf i).src b)).lcu
        | none => none) = _
      rw [(hsdf _).2.2.1]
      split_ifs with hso
      · rfl
      · rcases hlp : σ.lpar (σ.mvf i).src with _ | b0
        · rfl
        · dsimp only
          rw [hlcu_ne _ ?_]
          rintro ⟨hno, hpx⟩
          -- the source would be the child `x` covers, the head
          have hsemp : (σ.mvf i).src ∈ σ.emp := hsv.resolve_left hso
          obtain ⟨y, q, hy, hcy, hny, -, hq, hly, hnyy⟩ := hS.emp_parent hsemp
          rw [hlp] at hly; cases hly
          rw [hnyy] at hpx
          obtain ⟨-, hxc⟩ := hcovx hno
          rw [hpx, hxc] at hcy; cases hcy
          rw [hpx] at hny
          exact hne (hny.symm.trans hnxh)
    · rw [hmvM]; exact hI.wposH.symm
    · rw [hmvM]; exact hxv
    · intro hf; rw [hmvM] at hf; cases hf
    · intro _
      rw [hmvM]
      refine ⟨⟨b, hlb, hbd, hx.symm⟩, ?_, ?_⟩
      · rw [Enc_congr' (fun h0 => hmvo _ (by omega))]
        unfold downPtr
        show Enc C σ (if σ.occ σ.head then (sd' σ.head).lc else
          match σ.lpar σ.head with
          | some b => (sd' (C.G.nbr σ.head b)).lcu
          | none => none) σ.M σ.head
        split_ifs with ho
        · rw [(hsdf _).2.2.1, hI.lcS _ ho, hI.headSc.2.2]; exact hI.encH
        · rw [hlb]
          dsimp only
          rw [← hx, hsdl, if_pos ⟨ho, rfl⟩]; exact hI.encH
      · obtain ⟨j, hj, h1, h2⟩ := hI.fwdAll _ hhv hhr
        exact ⟨j, hj, h1, h2⟩
  · show wpos C σ' (σ.M + 1) = x
    rw [wpos_succ, hmvM]
  · refine ⟨⟨fun h' => (by cases h'), fun h' => ?_⟩, fun q hq => ?_⟩
    · rcases h' with h' | h'
      · exact absurd h' (by show ¬ (σ.M + 1 = 0); omega)
      · rw [show σ.M + 1 - 1 = σ.M by omega, hmvM] at h'; cases h'
    · cases hq
      rw [show σ.M + 1 - 1 = σ.M by omega, hmvM]
      exact ⟨hrd, hxr⟩
  · intro v hv hvr
    obtain ⟨i, hi, h1, h2⟩ := hI.fwdAll v hv hvr
    exact ⟨i, by show i < σ.M + 1; omega, by rw [hmvo i hi]; exact h1,
      by rw [hmvo i hi]; exact h2⟩
  · intro i hi hf
    change i < σ.M + 1 at hi
    rcases Nat.lt_or_ge i σ.M with hlt | hge
    · rw [hmvo i hlt] at hf ⊢; exact hI.fwdVis i hlt hf
    · have : i = σ.M := by omega
      subst this; rw [hmvM] at hf; cases hf
  · intro i hi hf
    change i < σ.M + 1 at hi
    show (σ'.mvf i).src ≠ x ∧ (σ'.mvf i).src ∉ σ.anc x
    rcases Nat.lt_or_ge i σ.M with hlt | hge
    · rw [hmvo i hlt] at hf ⊢
      obtain ⟨h1, h2⟩ := hI.bwdFin i hlt hf
      rw [hanc] at h2
      exact ⟨fun h3 => h2 (h3 ▸ Finset.mem_insert_self _ _),
        fun h3 => h2 (Finset.mem_insert_of_mem h3)⟩
    · have : i = σ.M := by omega
      subst this; rw [hmvM]
      exact ⟨hxh.symm, hhx⟩
  · have h1 := hI.cntM
    have hcard : (σ.anc σ.head).card = (σ.anc x).card + 1 := by
      rw [hanc, Finset.card_insert_of_notMem hxx]
    show σ.M + 1 = σ.nb + 1 + (visN σ' - 1) ∧ σ.nb + 1 + (σ.anc x).card + 1 = visN σ'
    have : visN σ' = visN σ := rfl
    rw [this]
    omega
  · have h1 := hI.count
    refine ⟨h1.1, h1.2.trans (sum_update_le _ _ _ ?_)⟩
    exact hI.headSc.2.1

/-! ## The forward move -/

/-- The number of free agents `σ.F` (the cardinality of `σ.freeS`, the agents with
`home = none`) is at most `k`, the total number of agents: `freeS` is a filter of
`Finset.univ : Finset (Fin k)`. This holds for every state, with no invariant assumed. -/
theorem F_le_k (σ : LS n D k) : σ.F ≤ k := by
  unfold LS.F LS.freeS
  exact (Finset.card_filter_le _ _).trans (by simp)

/-- The node the forward move goes to. -/
def fu (C : Ctx n D k) (σ : LS n D k) (q : Fin D) : Fin n := C.G.nbr σ.head q

/-- The data of the nodes after a forward move through `q` to `u`, `r` the port of `u` back. -/
noncomputable def fwdSd (σ : LS n D k) (q : Fin D) (u : Fin n) (r : Fin D) : Fin n → SD D :=
  if First σ then
    (if σ.occ σ.head then Function.update σ.sd σ.head (sdFwd (σ.sd σ.head) q) else σ.sd)
  else Function.update
    (if σ.occ σ.head then Function.update σ.sd σ.head (sdFwd (σ.sd σ.head) q) else σ.sd)
    u { par := some r, ps := σ.lcH }

section fwdSd
variable {q : Fin D} {u : Fin n} {r : Fin D} (huh : u ≠ σ.head) (z : Fin n)
include huh

/-- The `par` field after a forward move through port `q` to the new node `u` (with `r`
the return port of `u`): it becomes `some r` exactly when the move is not the first one
(`¬ First σ`) and `z` is the new node `u`; at every other node `z` (in particular at
the head, whose data is updated by `sdFwd`) it is the old `(σ.sd z).par`. The hypothesis
`huh : u ≠ σ.head` from the section keeps the two updated nodes distinct. -/
theorem fwdSd_par : (fwdSd σ q u r z).par =
    if ¬ First σ ∧ z = u then some r else (σ.sd z).par := by
  unfold fwdSd
  by_cases hF : First σ <;> by_cases ho : σ.occ σ.head <;> by_cases hzu : z = u <;>
    by_cases hzh : z = σ.head <;> simp_all [Function.update_of_ne, sdFwd] <;> split_ifs <;> rfl

/-- The `ps` field after a forward move through port `q` to the new node `u`: it becomes
`σ.lcH` (the head's last-child pointer) exactly when the move is not the first one
(`¬ First σ`) and `z` is the new node `u`; at every other node `z` it is the old
`(σ.sd z).ps`. The hypothesis `huh : u ≠ σ.head` from the section keeps the two
updated nodes distinct. -/
theorem fwdSd_ps : (fwdSd σ q u r z).ps =
    if ¬ First σ ∧ z = u then σ.lcH else (σ.sd z).ps := by
  unfold fwdSd
  by_cases hF : First σ <;> by_cases ho : σ.occ σ.head <;> by_cases hzu : z = u <;>
    by_cases hzh : z = σ.head <;> simp_all [Function.update_of_ne, sdFwd] <;> split_ifs <;> rfl

/-- The `lcu` field is unchanged by a forward move through port `q` to the new node `u`,
provided `hsdu : σ.sd u = {}` (the new node starts from the empty `SD` data, whose
fields are all default). The hypothesis `huh : u ≠ σ.head` from the section keeps the
two updated nodes distinct. -/
theorem fwdSd_lcu (hsdu : σ.sd u = {}) : (fwdSd σ q u r z).lcu = (σ.sd z).lcu := by
  unfold fwdSd
  by_cases hF : First σ <;> by_cases ho : σ.occ σ.head <;> by_cases hzu : z = u <;>
    by_cases hzh : z = σ.head <;> simp_all [Function.update_of_ne, sdFwd] <;> split_ifs <;> rfl

/-- The `stp` field is unchanged by a forward move through port `q` to the new node `u`,
provided `hsdu : σ.sd u = {}` (the new node starts from the empty `SD` data, whose
`stp` is `false` by default). The hypothesis `huh : u ≠ σ.head` from the section keeps
the two updated nodes distinct. -/
theorem fwdSd_stp (hsdu : σ.sd u = {}) : (fwdSd σ q u r z).stp = (σ.sd z).stp := by
  unfold fwdSd
  by_cases hF : First σ <;> by_cases ho : σ.occ σ.head <;> by_cases hzu : z = u <;>
    by_cases hzh : z = σ.head <;> simp_all [Function.update_of_ne, sdFwd] <;> split_ifs <;> rfl

/-- The `lc` field after a forward move through port `q` to the new node `u`: it becomes `some q` exactly when `z` is the head and the head is occupied, since then `sdFwd` is applied to the head's data; at every other node `z` it is the old `(σ.sd z).lc`. The hypothesis `hsdu : σ.sd u = {}` supplies the default `lc` of the new node `u` in the non-first case, and `huh : u ≠ σ.head` from the section keeps the two updated nodes distinct. -/
theorem fwdSd_lc (hsdu : σ.sd u = {}) : (fwdSd σ q u r z).lc =
    if z = σ.head ∧ σ.occ σ.head then some q else (σ.sd z).lc := by
  unfold fwdSd
  by_cases hF : First σ <;> by_cases ho : σ.occ σ.head <;> by_cases hzu : z = u <;>
    by_cases hzh : z = σ.head <;> simp_all [Function.update_of_ne, sdFwd] <;> split_ifs <;> rfl

/-- The `cov` field after a forward move through port `q` to the new node `u`: it becomes `some q` exactly when `z` is the head and `First σ` holds (the head is occupied and covers nothing yet, so `sdFwd` sets its cover to `q`); at every other node `z` it is the old `(σ.sd z).cov`. The hypothesis `hsdu : σ.sd u = {}` supplies the default `cov` of the new node `u` in the non-first case, and `huh : u ≠ σ.head` from the section keeps the two updated nodes distinct. -/
theorem fwdSd_cov (hsdu : σ.sd u = {}) : (fwdSd σ q u r z).cov =
    if z = σ.head ∧ First σ then some q else (σ.sd z).cov := by
  unfold fwdSd
  by_cases hF : First σ
  · have ho : σ.occ σ.head := hF.1
    have hc : (σ.sd σ.head).cov = none := hF.2
    by_cases hzh : z = σ.head
    · subst hzh; simp [hF, ho, sdFwd, hc]
    · simp [hF, ho, hzh, Function.update_of_ne hzh]
  · by_cases hzu : z = u
    · subst hzu; simp [hF, hsdu]
    · by_cases ho : σ.occ σ.head
      · have hc : (σ.sd σ.head).cov ≠ none := fun h => hF ⟨ho, h⟩
        by_cases hzh : z = σ.head
        · subst hzh; simp [hF, ho, hzu, sdFwd, hc, Function.update_of_ne hzu]
        · simp [hF, ho, hzu, hzh, Function.update_of_ne hzu, Function.update_of_ne hzh]
      · simp [hF, ho, hzu, Function.update_of_ne hzu]

end fwdSd

/-- **The state after a forward move through `q`**, `a0` the free agent of smallest label. -/
noncomputable def fwdState (C : Ctx n D k) (σ : LS n D k) (q : Fin D) (a0 : Fin k) :
    LS n D k :=
  { σ with
    home := if First σ then σ.home else Function.update σ.home a0 (some (fu C σ q)),
    sd := fwdSd σ q (fu C σ q) (C.G.rev σ.head q),
    emp := if First σ then insert (fu C σ q) σ.emp else σ.emp,
    cnt := if First σ then σ.cnt + 1 else σ.cnt,
    head := fu C σ q, base := 0, lcH := none, depP := false, ptr := none,
    mode := if σ.F = σ.cnt + 1 then .tdown else .scan,
    lpar := Function.update σ.lpar (fu C σ q) (some (C.G.rev σ.head q)),
    llc := Function.update σ.llc σ.head (some q),
    anc := Function.update σ.anc (fu C σ q) (insert σ.head (σ.anc σ.head)),
    sc := Function.update σ.sc σ.head (q.val + 1),
    mvf := Function.update σ.mvf σ.M ⟨σ.head, fu C σ q, true⟩, M := σ.M + 1, ti := σ.M + 1 }

/-- The forward move `doFwd` through port `q` is the state `fwdState` built with the free agent `a0`, provided the preliminary stop update does nothing (`hpre : pre C σ = σ`) and `minFree` selects that agent (`ha0 : minFree C σ = some a0`). In the `First σ` case `a0` is not used; otherwise it is the agent settled on the new node `fu C σ q`. -/
theorem doFwd_eq {q : Fin D} {a0 : Fin k} (hpre : pre C σ = σ) (ha0 : minFree C σ = some a0) :
    doFwd C σ q = fwdState C σ q a0 := by
  unfold doFwd fwdState fwdSd fu; rw [hpre, ha0]

/-- The hypotheses of a forward move. -/
structure FwdH (C : Ctx n D k) (σ : LS n D k) (q : Fin D) (a0 : Fin k) : Prop where
  I : DInv C σ
  hq : minU C σ = some q
  ha0 : minFree C σ = some a0

namespace FwdH

set_option linter.unusedSectionVars false

variable {q : Fin D} {a0 : Fin k} (H : FwdH C σ q a0)
include H

/-- Under the forward-move hypotheses `H`, the chosen port `q` lies in the batch `U C σ`: this is the membership half of `minU_spec` applied to `H.hq : minU C σ = some q`, so `q` is in the current batch window, is a valid port of the head, and leads to an unvisited node. -/
theorem qU : q ∈ U C σ := (minU_spec H.hq).1
/-- Under the forward-move hypotheses `H`, the chosen port `q` is the least member of the batch `U C σ`: every `p ∈ U C σ` satisfies `q ≤ p`. This is the minimality half of `minU_spec` applied to `H.hq : minU C σ = some q`. -/
theorem qmin : ∀ p ∈ U C σ, q ≤ p := (minU_spec H.hq).2
/-- Under the forward-move hypotheses `H`, the chosen port `q` is at or after the start of the current batch window: `σ.base ≤ q.val`. This is the first component of `mem_U` applied to `H.qU`. -/
theorem qb : σ.base ≤ q.val := (mem_U.1 H.qU).1
/-- Under the forward-move hypotheses `H`, the chosen port `q` is a valid port of the head: `q.val < deg C σ.head`. This is the degree component of `mem_U` applied to `H.qU`. -/
theorem qd : q.val < deg C σ.head := (mem_U.1 H.qU).2.2.1
/-- Under the forward-move hypotheses `H`, the destination of the forward move, `fu C σ q` (the neighbour of the head through `q`), is unvisited in `σ`. This is the unvisited-destination component of `mem_U` applied to `H.qU`. -/
theorem un : ¬ σ.vis (fu C σ q) := (mem_U.1 H.qU).2.2.2
/-- Under the forward-move hypotheses `H`, no agent occupies the destination `fu C σ q`: occupancy would make the node visited, contradicting `H.un`. -/
theorem uo : ¬ σ.occ (fu C σ q) := fun h => H.un (Or.inl h)
/-- Under the forward-move hypotheses `H`, the destination `fu C σ q` is not in the empty-node set `σ.emp`: membership in `emp` would make the node visited, contradicting `H.un`. -/
theorem ue : fu C σ q ∉ σ.emp := fun h => H.un (Or.inr h)
/-- Under the forward-move hypotheses `H`, every visited node `v` differs from the destination `fu C σ q`, since the destination is unvisited (`H.un`). -/
theorem vu {v : Fin n} (hv : σ.vis v) : v ≠ fu C σ q := fun h => H.un (h ▸ hv)
/-- Under the forward-move hypotheses `H`, the destination `fu C σ q` differs from the current head `σ.head`: the head is visited (`H.I.head_vis`), so `H.vu` separates it from the unvisited destination. -/
theorem uh : fu C σ q ≠ σ.head := (H.vu H.I.head_vis).symm
/-- Under the forward-move hypotheses `H`, the destination `fu C σ q` differs from the root `C.root`: the root is visited (`H.I.s.root_vis`), so `H.vu` separates it from the unvisited destination. -/
theorem ur : fu C σ q ≠ C.root := (H.vu H.I.s.root_vis).symm
/-- Under the forward-move hypotheses `H`, the destination `fu C σ q` carries the default (empty) node data `{}`: the structural invariant `H.I.s` gives empty data at every unoccupied node (`sd0`), and the destination is unoccupied by `H.uo`. -/
theorem sdu : σ.sd (fu C σ q) = {} := H.I.s.sd0 _ H.uo
/-- Under the forward-move hypotheses `H`, the agent `a0` selected by `minFree` is free in `σ`: `σ.home a0 = none`. This is the freeness half of `minFree_spec` applied to `H.ha0 : minFree C σ = some a0`. -/
theorem a0n : σ.home a0 = none := (minFree_spec H.ha0).1
/-- Under the forward-move hypotheses `H` (in particular `H.qd : q.val < deg C σ.head`, so `q` is a valid port of the head), going from the destination `fu C σ q` — the neighbour of the head through `q` — back through the reverse port `C.G.rev σ.head q` returns to `σ.head`. This is the graph symmetry `nbr_rev` at the valid port `q`. -/
theorem rev_nbr : C.G.nbr (fu C σ q) (C.G.rev σ.head q) = σ.head := nbr_rev C.G H.qd
/-- Under the forward-move hypotheses `H`, the return port `C.G.rev σ.head q` is a valid port of the destination `fu C σ q`: its value is below `deg C (fu C σ q)`. This is `rev_lt` at the valid port `H.qd : q.val < deg C σ.head`. -/
theorem rev_d : (C.G.rev σ.head q).val < deg C (fu C σ q) := rev_lt C.G H.qd
/-- Under the forward-move hypotheses `H`, there is at least one free agent in `σ`: `H.I.Fgt` gives `σ.cnt < σ.F`, and `σ.cnt` is a natural number, so `0 < σ.F`. Only the invariant `H.I` is used. -/
theorem Fpos : 0 < σ.F := by have := H.I.Fgt; omega

/-- Occupancy after the forward move `fwdState C σ q a0`: a node `v` is occupied in the new state exactly when it was occupied in `σ`, or when the move is not a `First` move (`¬ First σ`, i.e. the head is not settled or already covers a port) and `v` is the destination `fu C σ q`. In the `First` case no agent settles (`home` is unchanged); otherwise the free agent `a0` selected by `minFree` (`H.ha0`, free by `H.a0n`) settles on the destination. -/
theorem occ' (v : Fin n) : (fwdState C σ q a0).occ v ↔
    σ.occ v ∨ (¬ First σ ∧ v = fu C σ q) := by
  show (∃ a, (if First σ then σ.home else Function.update σ.home a0 (some (fu C σ q))) a =
    some v) ↔ _
  by_cases hF : First σ
  · simp only [hF, if_true, not_true_eq_false, false_and, or_false]; rfl
  · simp only [hF, if_false, not_false_eq_true, true_and]
    exact occ_update_of (σ := σ) a0 H.a0n

/-- The empty-node set after the forward move `fwdState C σ q a0`: `v ∈ (fwdState C σ q a0).emp` exactly when `v ∈ σ.emp`, or when the move is a `First` move (`First σ`: the head is occupied and covers nothing) and `v` is the destination `fu C σ q`. In the `First` case the destination is left empty; otherwise `emp` is unchanged. -/
theorem emp' (v : Fin n) : v ∈ (fwdState C σ q a0).emp ↔
    v ∈ σ.emp ∨ (First σ ∧ v = fu C σ q) := by
  show v ∈ (if First σ then insert (fu C σ q) σ.emp else σ.emp) ↔ _
  by_cases hF : First σ <;> simp [hF, or_comm]

/-- Visitedness after the forward move `fwdState C σ q a0`: `v` is visited in the new state exactly when it was visited in `σ` or `v` is the destination `fu C σ q`. This combines `H.occ'` and `H.emp'` with `vis` being occupancy or membership in `emp`: in the `First` case the destination becomes visited through `emp`, otherwise through occupancy. The destination was unvisited in `σ` (`H.un`), so it is the one newly visited node. -/
theorem vis' (v : Fin n) : (fwdState C σ q a0).vis v ↔ σ.vis v ∨ v = fu C σ q := by
  unfold LS.vis
  rw [H.occ', H.emp']
  by_cases hF : First σ <;> simp only [hF, true_and, false_and, not_true_eq_false,
    not_false_eq_true, or_false] <;> tauto

/-- The number of free agents after the forward move `fwdState C σ q a0`: it is unchanged (`σ.F`) in the `First` case, where no agent settles, and drops by one (`σ.F - 1`) otherwise, where the previously free agent `a0` (`H.a0n`) settles on the destination. -/
theorem F' : (fwdState C σ q a0).F = if First σ then σ.F else σ.F - 1 := by
  by_cases hF : First σ
  · simp only [hF, if_true]
    unfold LS.F LS.freeS
    simp only [fwdState, hF, if_true]
  · simp only [hF, if_false]
    have := F_update (σ := σ) a0 H.a0n (fu C σ q)
    have e : (fwdState C σ q a0).F =
        ({ σ with home := Function.update σ.home a0 (some (fu C σ q)) } : LS n D k).F := by
      unfold LS.F LS.freeS
      simp only [fwdState, hF, if_false]
    omega

/-- The number of occupied nodes after the forward move `fwdState C σ q a0`, counted by `occN`: it is unchanged (`occN σ`) in the `First` case, where no agent settles, and increases by one (`occN σ + 1`) otherwise, where the free agent `a0` settles on the destination, which was previously unoccupied (`H.uo`). -/
theorem occN' : occN (fwdState C σ q a0) = if First σ then occN σ else occN σ + 1 := by
  by_cases hF : First σ
  · simp only [hF, if_true]
    unfold occN LS.occ
    simp only [fwdState, hF, if_true]
    convert rfl
  · simp only [hF, if_false]
    rw [← occN_update (σ := σ) a0 H.a0n H.uo]
    unfold occN LS.occ
    simp only [fwdState, hF, if_false]

/-- The number of visited nodes after the forward move `fwdState C σ q a0`, counted by `visN`: it increases by exactly one (`visN σ + 1`). By `H.vis'` the visited set gains only the destination `fu C σ q`, which was unvisited in `σ` (`H.un`). -/
theorem visN' : visN (fwdState C σ q a0) = visN σ + 1 := by
  unfold visN
  have : Finset.univ.filter (fwdState C σ q a0).vis =
      insert (fu C σ q) (Finset.univ.filter σ.vis) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [H.vis']; tauto
  rw [this, Finset.card_insert_of_notMem (by simpa using H.un)]

/-- The `par` field of the node data in `fwdState C σ q a0` at a node `z`: it becomes `some (C.G.rev σ.head q)` — the port back to the head — exactly when the move is not a `First` move (`¬ First σ`) and `z` is the destination `fu C σ q`; at every other node, including the head, it is the old `(σ.sd z).par`. This is `fwdSd_par`, using `H.uh : fu C σ q ≠ σ.head` to keep the two updated nodes distinct. -/
theorem sd'_par (z : Fin n) : ((fwdState C σ q a0).sd z).par =
    if ¬ First σ ∧ z = fu C σ q then some (C.G.rev σ.head q) else (σ.sd z).par :=
  fwdSd_par H.uh z
/-- The `ps` field of the node data in `fwdState C σ q a0` at a node `z`: it becomes `σ.lcH` exactly when the move is not a `First` move (`¬ First σ`) and `z` is the destination `fu C σ q`; at every other node it is the old `(σ.sd z).ps`. This is `fwdSd_ps`, using `H.uh : fu C σ q ≠ σ.head` to keep the two updated nodes distinct. -/
theorem sd'_ps (z : Fin n) : ((fwdState C σ q a0).sd z).ps =
    if ¬ First σ ∧ z = fu C σ q then σ.lcH else (σ.sd z).ps :=
  fwdSd_ps H.uh z
/-- The `lcu` field of the node data is unchanged by the forward move `fwdState C σ q a0`: for every node `z`, `((fwdState C σ q a0).sd z).lcu = (σ.sd z).lcu`. This is `fwdSd_lcu`, using `H.uh : fu C σ q ≠ σ.head` and `H.sdu : σ.sd (fu C σ q) = {}`, so the destination's `lcu` starts at its default value. -/
theorem sd'_lcu (z : Fin n) : ((fwdState C σ q a0).sd z).lcu = (σ.sd z).lcu :=
  fwdSd_lcu H.uh z H.sdu
/-- The `stp` field of the node data in `fwdState C σ q a0` at a node `z` is unchanged from `(σ.sd z).stp`. This is `fwdSd_stp`, using `H.uh : fu C σ q ≠ σ.head` to keep the head and the destination distinct and `H.sdu : σ.sd (fu C σ q) = {}`, so the destination starts from the default node data. -/
theorem sd'_stp (z : Fin n) : ((fwdState C σ q a0).sd z).stp = (σ.sd z).stp :=
  fwdSd_stp H.uh z H.sdu
/-- The `lc` field of the node data in `fwdState C σ q a0` at a node `z`: it becomes `some q` exactly when `z` is the head and the head is occupied (then `sdFwd` is applied to the head's data); at every other node `z` it is the old `(σ.sd z).lc`. This is `fwdSd_lc`, using `H.uh : fu C σ q ≠ σ.head` and `H.sdu : σ.sd (fu C σ q) = {}`, so the destination starts from the default node data. -/
theorem sd'_lc (z : Fin n) : ((fwdState C σ q a0).sd z).lc =
    if z = σ.head ∧ σ.occ σ.head then some q else (σ.sd z).lc :=
  fwdSd_lc H.uh z H.sdu
/-- The `cov` field of the node data in `fwdState C σ q a0` at a node `z`: it becomes `some q` exactly when `z` is the head and `First σ` holds (the head is occupied and covers nothing yet, so `sdFwd` sets its cover to `q`); at every other node `z` it is the old `(σ.sd z).cov`. This is `fwdSd_cov`, using `H.uh : fu C σ q ≠ σ.head` and `H.sdu : σ.sd (fu C σ q) = {}`, so the destination starts from the default node data. -/
theorem sd'_cov (z : Fin n) : ((fwdState C σ q a0).sd z).cov =
    if z = σ.head ∧ First σ then some q else (σ.sd z).cov :=
  fwdSd_cov H.uh z H.sdu

/-- Occupancy is preserved by the forward move `fwdState C σ q a0`: a node `x` occupied in `σ` is still occupied in the new state. This is the `Or.inl` case of `H.occ'`; the other case of `H.occ'` is the destination, which may newly become occupied when an agent settles there. -/
theorem occ_of (hx : σ.occ x) : (fwdState C σ q a0).occ x := (H.occ' x).2 (Or.inl hx)

/-- Occupancy in the new state implies occupancy in the old state away from the destination: if `x` is occupied in `fwdState C σ q a0` and `hxu : x ≠ fu C σ q`, then `x` was already occupied in `σ`. The hypothesis `hxu` excludes the one node that can newly become occupied, the destination `fu C σ q`, where the free agent `a0` settles when the move is not a `First` move. This uses `H.occ'`. -/
theorem occ_old {x : Fin n} (hx : (fwdState C σ q a0).occ x) (hxu : x ≠ fu C σ q) :
    σ.occ x := by
  rcases (H.occ' x).1 hx with h | h
  · exact h
  · exact absurd h.2 hxu

/-- An old cover, seen in the new state. -/
theorem cov_old {x : Fin n} {q' : Fin D} (hx : (fwdState C σ q a0).occ x)
    (hc : ((fwdState C σ q a0).sd x).cov = some q') :
    (x = σ.head ∧ First σ ∧ q = q') ∨ (σ.occ x ∧ (σ.sd x).cov = some q' ∧
      ¬ (x = σ.head ∧ First σ)) := by
  rw [H.sd'_cov] at hc
  split_ifs at hc with hxh
  · cases hc; exact Or.inl ⟨hxh.1, hxh.2, rfl⟩
  · right
    by_cases hxu : x = fu C σ q
    · rw [hxu, H.sdu] at hc; cases hc
    · exact ⟨H.occ_old hx hxu, hc, hxh⟩

/-- A covered node of an occupied node is empty in the new state: if `x` is occupied in `fwdState C σ q a0` and its cover there is `some q'`, then the neighbour `C.G.nbr x q'` is in `(fwdState C σ q a0).emp`. By `H.cov_old`, either the cover is the new one set by a `First` move at the head (whose neighbour is the destination, inserted into `emp`), or it is an old cover, in which case `H.I.covEmp` gives membership in `σ.emp` and `H.emp'` carries it over. -/
theorem covEmp' (x : Fin n) (q' : Fin D) (hx : (fwdState C σ q a0).occ x)
    (hc : ((fwdState C σ q a0).sd x).cov = some q') :
    C.G.nbr x q' ∈ (fwdState C σ q a0).emp := by
  rcases H.cov_old hx hc with ⟨rfl, hF, hqq⟩ | ⟨ho, hc', -⟩
  · rw [← hqq, H.emp']; exact Or.inr ⟨hF, rfl⟩
  · rw [H.emp']; exact Or.inl (H.I.covEmp x q' ho hc')

/-- An empty node in the new state is unoccupied there: if `v ∈ (fwdState C σ q a0).emp` then `¬ (fwdState C σ q a0).occ v`. This follows from `H.emp'` and `H.occ'` together with the old invariant `H.I.s.empOcc` for nodes empty in `σ` and `H.uo` (the destination is unoccupied in `σ`) for the destination inserted in a `First` move. -/
theorem empOcc' (v : Fin n) (hv : v ∈ (fwdState C σ q a0).emp) :
    ¬ (fwdState C σ q a0).occ v := by
  rw [H.emp'] at hv
  rw [H.occ']
  rcases hv with hv | ⟨hF, hvu⟩
  · have h1 := H.I.s.empOcc v hv
    have h2 := H.vu (Or.inr hv)
    rintro (h | h)
    · exact h1 h
    · exact h2 h.2
  · rintro (h | h)
    · exact H.uo (hvu ▸ h)
    · exact h.1 hF

/-- Every node has `stp = false` after the forward move `fwdState C σ q a0`: the `stp` field is unchanged by the move (`H.sd'_stp`) and was `false` at every node in `σ` by the scan invariant `H.I.stp0`. -/
theorem stp0' (z : Fin n) : ((fwdState C σ q a0).sd z).stp = false := by
  rw [H.sd'_stp]; exact H.I.stp0 z

/-- **The structural invariant after a forward move.** -/
theorem sinv : SInv C (fwdState C σ q a0) := by
  have hS := H.I.s
  have hI := H.I
  refine
    { inj := ?_, sd0 := ?_, empOcc := ?_, covE := ?_, cov := ?_, covF := ?_,
      headVis := (H.vis' _).2 (Or.inr rfl), dep := (fun h => by cases h), lcuH := ?_,
      parS := ?_, rootOcc := ?_, pv := ?_,
      pvG := ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩,
      baseLe := ⟨σ.head, Nat.zero_le _⟩, cntLe := ?_ }
  · intro a b v ha hb
    change (if First σ then σ.home else Function.update σ.home a0 (some (fu C σ q))) a =
      some v at ha
    change (if First σ then σ.home else Function.update σ.home a0 (some (fu C σ q))) b =
      some v at hb
    by_cases hF : First σ
    · rw [if_pos hF] at ha hb; exact hS.inj a b v ha hb
    · rw [if_neg hF] at ha hb
      by_cases hab : a = a0 <;> by_cases hbb : b = a0
      · rw [hab, hbb]
      · rw [hab, Function.update_self] at ha
        rw [Function.update_of_ne hbb] at hb
        cases ha; exact absurd ⟨b, hb⟩ H.uo
      · rw [hbb, Function.update_self] at hb
        rw [Function.update_of_ne hab] at ha
        cases hb; exact absurd ⟨a, ha⟩ H.uo
      · rw [Function.update_of_ne hab] at ha
        rw [Function.update_of_ne hbb] at hb
        exact hS.inj a b v ha hb
  · intro z hz
    have hz' : ¬ σ.occ z ∧ ¬ (¬ First σ ∧ z = fu C σ q) := by
      rw [H.occ'] at hz; tauto
    show fwdSd σ q (fu C σ q) (C.G.rev σ.head q) z = {}
    unfold fwdSd
    have hzh : z ≠ σ.head ∨ ¬ σ.occ σ.head := by
      by_cases h : z = σ.head
      · exact Or.inr (h ▸ hz'.1)
      · exact Or.inl h
    by_cases hF : First σ
    · rw [if_pos hF, if_pos hF.1]
      rcases hzh with h | h
      · rw [Function.update_of_ne h]; exact hS.sd0 z hz'.1
      · exact absurd hF.1 h
    · rw [if_neg hF]
      have hzu : z ≠ fu C σ q := fun h => hz'.2 ⟨hF, h⟩
      rw [Function.update_of_ne hzu]
      split_ifs with ho
      · rcases hzh with h | h
        · rw [Function.update_of_ne h]; exact hS.sd0 z hz'.1
        · exact absurd ho h
      · exact hS.sd0 z hz'.1
  · exact H.empOcc'
  · intro v hv
    rw [H.emp'] at hv
    rcases hv with hv | ⟨hF, rfl⟩
    · obtain ⟨x, q', hx, hc, hn, hs⟩ := hS.covE v hv
      refine ⟨x, q', H.occ_of hx, ?_, hn, by rw [H.sd'_stp]; exact hs⟩
      rw [H.sd'_cov, if_neg]; exact hc
      rintro ⟨rfl, hF⟩
      rw [hF.2] at hc; cases hc
    · refine ⟨σ.head, q, H.occ_of hF.1, ?_, rfl, by rw [H.sd'_stp]; exact hI.stp0 _⟩
      rw [H.sd'_cov, if_pos ⟨rfl, hF⟩]
  · intro x q' hx hc
    rcases H.cov_old hx hc with ⟨rfl, hF, hqq⟩ | ⟨ho, hc', -⟩
    · rw [← hqq]
      refine ⟨H.qd, Or.inl ((H.emp' _).2 (Or.inr ⟨hF, rfl⟩)), ?_⟩
      show Function.update σ.lpar (fu C σ q) (some (C.G.rev σ.head q)) (fu C σ q) = _
      rw [Function.update_self]
    · obtain ⟨h1, h2, h3⟩ := hS.cov x q' ho hc'
      have hcv : σ.vis (C.G.nbr x q') := by rcases h2 with h | h; exact Or.inr h; exact Or.inl h
      refine ⟨h1, ?_, ?_⟩
      · rcases h2 with h | h
        · exact Or.inl ((H.emp' _).2 (Or.inl h))
        · exact Or.inr (H.occ_of h)
      · show Function.update σ.lpar (fu C σ q) (some (C.G.rev σ.head q)) _ = _
        rw [Function.update_of_ne (H.vu hcv)]; exact h3
  · intro x q' hx hc ho
    exact absurd ho (H.empOcc' _ (H.covEmp' x q' hx hc))
  · intro _ x q' hx hc hn
    rw [H.sd'_lcu]
    rcases H.cov_old hx hc with ⟨rfl, hF, -⟩ | ⟨ho, hc', hnot⟩
    · exact (hI.leaf _ hF.1 hF.2).2.1
    · exfalso
      have h1 := hI.covEmp x q' ho hc'
      have h2 : C.G.nbr x q' = fu C σ q := hn
      rw [h2] at h1
      exact H.ue h1
  · intro x hx _
    show ((fwdState C σ q a0).sd x).par =
      Function.update σ.lpar (fu C σ q) (some (C.G.rev σ.head q)) x
    rw [H.sd'_par]
    by_cases hxu : x = fu C σ q
    · subst hxu
      have hF : ¬ First σ := by
        intro hF; rcases (H.occ' _).1 hx with h | h
        · exact H.uo h
        · exact h.1 hF
      rw [if_pos ⟨hF, rfl⟩, Function.update_self]
    · rw [if_neg (fun h => hxu h.2), Function.update_of_ne hxu]
      exact hS.parS x (H.occ_old hx hxu) (H.I.not_filled x)
  · refine ⟨H.occ_of hS.rootOcc.1, ?_, ?_⟩
    · rw [H.sd'_par, if_neg (fun h => H.ur h.2.symm)]; exact hS.rootOcc.2.1
    · show Function.update σ.lpar (fu C σ q) (some (C.G.rev σ.head q)) C.root = none
      rw [Function.update_of_ne (H.ur).symm]; exact hS.rootOcc.2.2
  · intro z
    obtain ⟨h1, h2, h3, h4, h5⟩ := hS.pv z
    refine ⟨?_, ?_, ?_, ?_, by rw [H.sd'_lcu]; exact h5⟩
    · rw [H.sd'_par]; split_ifs
      · intro r hr; cases hr; exact ⟨_, H.rev_d⟩
      · exact h1
    · rw [H.sd'_ps]; split_ifs
      · exact hS.pvG.1
      · exact h2
    · rw [H.sd'_lc]; split_ifs
      · intro r hr; cases hr; exact ⟨_, H.qd⟩
      · exact h3
    · rw [H.sd'_cov]; split_ifs
      · intro r hr; cases hr; exact ⟨_, H.qd⟩
      · exact h4
  · show (if First σ then σ.cnt + 1 else σ.cnt) ≤ k
    have := hI.Fgt; have := F_le_k σ
    split_ifs <;> omega

/-! ### The ghost data after a forward move -/

/-- The ancestors of the destination `fu C σ q` in the new state are the head together with the head's old ancestors: `(fwdState C σ q a0).anc (fu C σ q) = insert σ.head (σ.anc σ.head)`. This is `Function.update_self` on the `anc` update in `fwdState`, recording that the destination is a child of the head. -/
theorem anc_u : (fwdState C σ q a0).anc (fu C σ q) = insert σ.head (σ.anc σ.head) :=
  Function.update_self _ _ _
/-- The ancestor set of a node `v` other than the destination is unchanged by the forward move: if `hv : v ≠ fu C σ q` then `(fwdState C σ q a0).anc v = σ.anc v`. This is `Function.update_of_ne` on the `anc` update in `fwdState`, which touches only the destination. -/
theorem anc_of {v : Fin n} (hv : v ≠ fu C σ q) : (fwdState C σ q a0).anc v = σ.anc v :=
  Function.update_of_ne hv _ _
/-- The parent port of the destination `fu C σ q` in the new state is the reverse port `some (C.G.rev σ.head q)`, the port from the destination back to the head through which the forward move arrived. This is `Function.update_self` on the `lpar` update in `fwdState`. -/
theorem lpar_u : (fwdState C σ q a0).lpar (fu C σ q) = some (C.G.rev σ.head q) :=
  Function.update_self _ _ _
/-- The parent port of a node `v` other than the destination is unchanged by the forward move: if `hv : v ≠ fu C σ q` then `(fwdState C σ q a0).lpar v = σ.lpar v`. This is `Function.update_of_ne` on the `lpar` update in `fwdState`, which touches only the destination. -/
theorem lpar_of {v : Fin n} (hv : v ≠ fu C σ q) : (fwdState C σ q a0).lpar v = σ.lpar v :=
  Function.update_of_ne hv _ _
/-- The scan count `sc` at the head after the forward move `fwdState C σ q a0` is `q.val + 1`: one past the port `q` just used, recording that the head's scan has passed `q`. This is `Function.update_self` on the `sc` update in `fwdState`, which touches only the head. -/
theorem sc_h : (fwdState C σ q a0).sc σ.head = q.val + 1 := Function.update_self _ _ _
/-- The scan count `sc` at a node `v` other than the head is unchanged by the forward move: if `hv : v ≠ σ.head` then `(fwdState C σ q a0).sc v = σ.sc v`. This is `Function.update_of_ne` on the `sc` update in `fwdState`, which touches only the head. -/
theorem sc_of {v : Fin n} (hv : v ≠ σ.head) : (fwdState C σ q a0).sc v = σ.sc v :=
  Function.update_of_ne hv _ _
/-- The last-child pointer `llc` at the head after the forward move `fwdState C σ q a0` is `some q`, the port just used to reach the new child `fu C σ q`. This is `Function.update_self` on the `llc` update in `fwdState`, which touches only the head. -/
theorem llc_h : (fwdState C σ q a0).llc σ.head = some q := Function.update_self _ _ _
/-- The last-child pointer `llc` at a node `v` other than the head is unchanged by the forward move: if `hv : v ≠ σ.head` then `(fwdState C σ q a0).llc v = σ.llc v`. This is `Function.update_of_ne` on the `llc` update in `fwdState`, which touches only the head. -/
theorem llc_of {v : Fin n} (hv : v ≠ σ.head) : (fwdState C σ q a0).llc v = σ.llc v :=
  Function.update_of_ne hv _ _
/-- The move log `mvf` at the first unused index `σ.M` after the forward move `fwdState C σ q a0` is the record `⟨σ.head, fu C σ q, true⟩`: a forward move from the old head to the destination `fu C σ q`, flagged `true`. This is `Function.update_self` on the `mvf` update in `fwdState`; `M` is then incremented to `σ.M + 1`. -/
theorem mvf_M : (fwdState C σ q a0).mvf σ.M = ⟨σ.head, fu C σ q, true⟩ :=
  Function.update_self _ _ _
/-- The move log `mvf` at an index `i` below `σ.M` is unchanged by the forward move: if `hi : i < σ.M` then `i ≠ σ.M`, so `(fwdState C σ q a0).mvf i = σ.mvf i`. This is `Function.update_of_ne` on the `mvf` update in `fwdState`, which touches only index `σ.M`. -/
theorem mvf_of {i : ℕ} (hi : i < σ.M) : (fwdState C σ q a0).mvf i = σ.mvf i :=
  Function.update_of_ne (by omega) _ _

/-- The head is not among its own ancestors in the old state: `σ.head ∉ σ.anc σ.head`. This is the irreflexivity field `ancIrr` of the old DFS invariant `H.I`, applied to the visited head `H.I.head_vis`. -/
theorem hh_anc : σ.head ∉ σ.anc σ.head := H.I.ancIrr _ H.I.head_vis

/-- An ancestor `w` of a visited node `v` in the old state is not the destination `fu C σ q`: if `hv : σ.vis v` and `hw : w ∈ σ.anc v`, then `w ≠ fu C σ q`. Ancestors of visited nodes are visited by `H.I.ancVis`, while the destination is unvisited (`H.un`), so `H.vu` separates `w` from it. -/
theorem anc_vis_ne {v w : Fin n} (hv : σ.vis v) (hw : w ∈ σ.anc v) : w ≠ fu C σ q :=
  H.vu (H.I.ancVis v hv w hw)

/-! ### The tree -/

/-- The DFS tree property is preserved by the forward move: for a node `v` visited in `fwdState C σ q a0` with `hr : v ≠ C.root`, there is a parent port `b` with `(fwdState C σ q a0).lpar v = some b`, `b.val < deg C v`, the neighbour `C.G.nbr v b` visited in the new state, and `(fwdState C σ q a0).anc v = insert (C.G.nbr v b) ((fwdState C σ q a0).anc (C.G.nbr v b))`. At the destination the parent is the old head via the reverse port; at every other node this is the old `H.I.tree` carried over by `H.lpar_of`, `H.anc_of` and `H.vis'`. -/
theorem tree' (v : Fin n) (hv : (fwdState C σ q a0).vis v) (hr : v ≠ C.root) :
    ∃ b, (fwdState C σ q a0).lpar v = some b ∧ b.val < deg C v ∧
      (fwdState C σ q a0).vis (C.G.nbr v b) ∧
      (fwdState C σ q a0).anc v = insert (C.G.nbr v b) ((fwdState C σ q a0).anc (C.G.nbr v b)) := by
  by_cases hvu : v = fu C σ q
  · subst hvu
    refine ⟨C.G.rev σ.head q, H.lpar_u, H.rev_d, ?_, ?_⟩
    · rw [H.rev_nbr]; exact (H.vis' _).2 (Or.inl H.I.head_vis)
    · rw [H.rev_nbr, H.anc_u, H.anc_of H.uh.symm]
  · have hv' : σ.vis v := ((H.vis' v).1 hv).resolve_right hvu
    obtain ⟨b, h1, h2, h3, h4⟩ := H.I.tree v hv' hr
    refine ⟨b, by rw [H.lpar_of hvu]; exact h1, h2, (H.vis' _).2 (Or.inl h3), ?_⟩
    rw [H.anc_of hvu, H.anc_of (H.vu h3)]; exact h4

/-- Ancestors of visited nodes remain visited after the forward move: if `v` is visited in `fwdState C σ q a0` and `hw : w ∈ (fwdState C σ q a0).anc v`, then `w` is visited in the new state. At the destination the ancestors are the old head together with its old ancestors, visited by `H.I.head_vis` and `H.I.ancVis`; at every other node this is `H.I.ancVis` carried over by `H.anc_of` and `H.vis'`. -/
theorem ancVis' (v : Fin n) (hv : (fwdState C σ q a0).vis v) (w : Fin n)
    (hw : w ∈ (fwdState C σ q a0).anc v) : (fwdState C σ q a0).vis w := by
  rw [H.vis']
  by_cases hvu : v = fu C σ q
  · subst hvu
    rw [H.anc_u] at hw
    rcases Finset.mem_insert.1 hw with h | h
    · exact Or.inl (h ▸ H.I.head_vis)
    · exact Or.inl (H.I.ancVis _ H.I.head_vis w h)
  · have hv' : σ.vis v := ((H.vis' v).1 hv).resolve_right hvu
    rw [H.anc_of hvu] at hw
    exact Or.inl (H.I.ancVis v hv' w hw)

/-- No node is among its own ancestors after the forward move: if `v` is visited in `fwdState C σ q a0`, then `v ∉ (fwdState C σ q a0).anc v`. At the destination this uses `H.uh` (the destination differs from the head) and `H.anc_vis_ne` (an ancestor of the head differs from the destination); at every other node it is `H.I.ancIrr` carried over by `H.anc_of`. -/
theorem ancIrr' (v : Fin n) (hv : (fwdState C σ q a0).vis v) :
    v ∉ (fwdState C σ q a0).anc v := by
  by_cases hvu : v = fu C σ q
  · subst hvu
    rw [H.anc_u]
    intro hm
    rcases Finset.mem_insert.1 hm with h | h
    · exact H.uh h
    · exact H.anc_vis_ne H.I.head_vis h rfl
  · have hv' : σ.vis v := ((H.vis' v).1 hv).resolve_right hvu
    rw [H.anc_of hvu]; exact H.I.ancIrr v hv'

/-- The ancestor relation remains transitive after the forward move: if `v` is visited in `fwdState C σ q a0` and `hw : w ∈ (fwdState C σ q a0).anc v`, then `(fwdState C σ q a0).anc w ⊆ (fwdState C σ q a0).anc v`. At the destination this follows from `H.I.ancTr` at the head and the fact that the new ancestor set is the head inserted into the head's old ancestors; at every other node it is `H.I.ancTr` carried over by `H.anc_of`. -/
theorem ancTr' (v : Fin n) (hv : (fwdState C σ q a0).vis v) (w : Fin n)
    (hw : w ∈ (fwdState C σ q a0).anc v) :
    (fwdState C σ q a0).anc w ⊆ (fwdState C σ q a0).anc v := by
  by_cases hvu : v = fu C σ q
  · subst hvu
    rw [H.anc_u] at hw ⊢
    rcases Finset.mem_insert.1 hw with h | h
    · subst h; rw [H.anc_of H.uh.symm]; exact Finset.subset_insert _ _
    · rw [H.anc_of (H.anc_vis_ne H.I.head_vis h)]
      exact (H.I.ancTr _ H.I.head_vis w h).trans (Finset.subset_insert _ _)
  · have hv' : σ.vis v := ((H.vis' v).1 hv).resolve_right hvu
    rw [H.anc_of hvu] at hw ⊢
    rw [H.anc_of (H.anc_vis_ne hv' hw)]
    exact H.I.ancTr v hv' w hw

/-! ### The stack and the scan counts -/

/-- The stack property after a forward move: for `v` in the ancestors of the new head `(fwdState C σ q a0).head`, there is a port `q'` with `(fwdState C σ q a0).llc v = some q'`, `q'.val < deg C v`, `(fwdState C σ q a0).sc v = q'.val + 1`, the neighbour `C.G.nbr v q'` is the new head or lies in its ancestor set, `v ∈ (fwdState C σ q a0).anc (C.G.nbr v q')`, and `(fwdState C σ q a0).lpar (C.G.nbr v q') = some (C.G.rev v q')`. At the old head this is the port `q` just used; at every other ancestor it is `H.I.stack` carried over by `H.llc_of`, `H.sc_of`, `H.anc_of` and `H.lpar_of`. -/
theorem stack' (v : Fin n) (hv : v ∈ (fwdState C σ q a0).anc (fwdState C σ q a0).head) :
    ∃ q', (fwdState C σ q a0).llc v = some q' ∧ q'.val < deg C v ∧
      (fwdState C σ q a0).sc v = q'.val + 1 ∧
      (C.G.nbr v q' = (fwdState C σ q a0).head ∨
        C.G.nbr v q' ∈ (fwdState C σ q a0).anc (fwdState C σ q a0).head) ∧
      v ∈ (fwdState C σ q a0).anc (C.G.nbr v q') ∧
      (fwdState C σ q a0).lpar (C.G.nbr v q') = some (C.G.rev v q') := by
  change v ∈ (fwdState C σ q a0).anc (fu C σ q) at hv
  change ∃ q', _ ∧ _ ∧ _ ∧ (C.G.nbr v q' = fu C σ q ∨
    C.G.nbr v q' ∈ (fwdState C σ q a0).anc (fu C σ q)) ∧ _ ∧ _
  rw [H.anc_u] at hv ⊢
  rcases Finset.mem_insert.1 hv with h | h
  · subst h
    refine ⟨q, H.llc_h, H.qd, H.sc_h, Or.inl rfl, ?_, ?_⟩
    · show σ.head ∈ (fwdState C σ q a0).anc (fu C σ q)
      rw [H.anc_u]; exact Finset.mem_insert_self _ _
    · exact H.lpar_u
  · have hvne : v ≠ σ.head := H.I.anc_head_ne h
    obtain ⟨q', h1, h2, h3, h4, h5, h6⟩ := H.I.stack v h
    have hcv : σ.vis (C.G.nbr v q') := by
      rcases h4 with h4 | h4
      · rw [h4]; exact H.I.head_vis
      · exact H.I.ancVis _ H.I.head_vis _ h4
    refine ⟨q', by rw [H.llc_of hvne]; exact h1, h2, by rw [H.sc_of hvne]; exact h3, ?_, ?_, ?_⟩
    · right
      rcases h4 with h4 | h4
      · rw [h4]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem h4
    · rw [H.anc_of (H.vu hcv)]; exact h5
    · rw [H.lpar_of (H.vu hcv)]; exact h6

/-- The head scan invariants after a forward move: `(fwdState C σ q a0).base = (fwdState C σ q a0).sc (fwdState C σ q a0).head`, `(fwdState C σ q a0).sc (fwdState C σ q a0).head ≤ deg C (fwdState C σ q a0).head`, and `(fwdState C σ q a0).llc (fwdState C σ q a0).head = (fwdState C σ q a0).lcH`. The new head `fu C σ q` is unvisited in `σ`, so its `sc` and `llc` are the initial `0` and `none` given by `H.I.sc0` and `H.I.llc0`. -/
theorem headSc' : (fwdState C σ q a0).base = (fwdState C σ q a0).sc (fwdState C σ q a0).head ∧
    (fwdState C σ q a0).sc (fwdState C σ q a0).head ≤ deg C (fwdState C σ q a0).head ∧
    (fwdState C σ q a0).llc (fwdState C σ q a0).head = (fwdState C σ q a0).lcH := by
  change 0 = (fwdState C σ q a0).sc (fu C σ q) ∧ (fwdState C σ q a0).sc (fu C σ q) ≤ _ ∧
    (fwdState C σ q a0).llc (fu C σ q) = none
  rw [H.sc_of H.uh, H.llc_of H.uh, H.I.sc0 _ H.un, H.I.llc0 _ H.un]
  exact ⟨rfl, Nat.zero_le _, rfl⟩

/-- A finished node has its scan count at the degree after a forward move: if `hv : (fwdState C σ q a0).vis v`, `hne : v ≠ (fwdState C σ q a0).head` and `hna : v ∉ (fwdState C σ q a0).anc (fwdState C σ q a0).head`, then `(fwdState C σ q a0).sc v = deg C v`. The destination and the old head are excluded by the hypotheses, so this is `H.I.fin` carried over by `H.sc_of`. -/
theorem fin' (v : Fin n) (hv : (fwdState C σ q a0).vis v) (hne : v ≠ (fwdState C σ q a0).head)
    (hna : v ∉ (fwdState C σ q a0).anc (fwdState C σ q a0).head) :
    (fwdState C σ q a0).sc v = deg C v := by
  change v ≠ fu C σ q at hne
  change v ∉ (fwdState C σ q a0).anc (fu C σ q) at hna
  rw [H.anc_u] at hna
  have hv' : σ.vis v := ((H.vis' v).1 hv).resolve_right hne
  have hvh : v ≠ σ.head := fun h => hna (h ▸ Finset.mem_insert_self _ _)
  rw [H.sc_of hvh]
  exact H.I.fin v hv' hvh (fun h => hna (Finset.mem_insert_of_mem h))

/-- The DFS relation for scanned ports after a forward move: if `hv : (fwdState C σ q a0).vis v` and `hp : p.val < (fwdState C σ q a0).sc v`, then `p.val < deg C v`, `(fwdState C σ q a0).vis (C.G.nbr v p)`, and `C.G.nbr v p ∈ (fwdState C σ q a0).anc v ∨ v ∈ (fwdState C σ q a0).anc (C.G.nbr v p)`. At the old head, ports before `q` use `H.I.dfs` or `vis_of_not_U` for ports not in `U C σ`; the port `q` itself leads to the destination `fu C σ q`; at the destination the scan count is `0`, so no port qualifies; at every other node this is `H.I.dfs` carried over by `H.sc_of`. -/
theorem dfs' (v : Fin n) (hv : (fwdState C σ q a0).vis v) (p : Fin D)
    (hp : p.val < (fwdState C σ q a0).sc v) :
    p.val < deg C v ∧ (fwdState C σ q a0).vis (C.G.nbr v p) ∧
      (C.G.nbr v p ∈ (fwdState C σ q a0).anc v ∨ v ∈ (fwdState C σ q a0).anc (C.G.nbr v p)) := by
  by_cases hvu : v = fu C σ q
  · subst hvu
    rw [H.sc_of H.uh, H.I.sc0 _ H.un] at hp
    exact absurd hp (Nat.not_lt_zero _)
  have hv' : σ.vis v := ((H.vis' v).1 hv).resolve_right hvu
  by_cases hvh : v = σ.head
  · subst hvh
    rw [H.sc_h] at hp
    rcases Nat.lt_or_ge p.val q.val with hpq | hpq
    · -- a port before `q`: visited
      obtain ⟨h1, h2, h3⟩ : p.val < deg C σ.head ∧ σ.vis (C.G.nbr σ.head p) ∧
          (C.G.nbr σ.head p ∈ σ.anc σ.head ∨ σ.head ∈ σ.anc (C.G.nbr σ.head p)) := by
        by_cases hpb : p.val < σ.base
        · exact H.I.dfs _ hv' p (by rw [← H.I.headSc.1]; exact hpb)
        · have hpd : p.val < deg C σ.head := lt_trans hpq H.qd
          have hpU : p ∉ U C σ := fun hm => absurd (H.qmin p hm) (by
            rw [Fin.le_def]; omega)
          have hvis := vis_of_not_U (le_of_not_gt hpb) (by have := (mem_U.1 H.qU).2.1; omega)
            hpd hpU
          exact ⟨hpd, hvis, H.I.nbrRel hpd hvis⟩
      refine ⟨h1, (H.vis' _).2 (Or.inl h2), ?_⟩
      rw [H.anc_of H.uh.symm, H.anc_of (H.vu h2)]; exact h3
    · have hpq' : p = q := Fin.ext (by omega)
      rw [hpq']
      refine ⟨H.qd, (H.vis' _).2 (Or.inr rfl), Or.inr ?_⟩
      show σ.head ∈ (fwdState C σ q a0).anc (fu C σ q)
      rw [H.anc_u]; exact Finset.mem_insert_self _ _
  · rw [H.sc_of hvh] at hp
    obtain ⟨h1, h2, h3⟩ := H.I.dfs v hv' p hp
    refine ⟨h1, (H.vis' _).2 (Or.inl h2), ?_⟩
    rw [H.anc_of hvu, H.anc_of (H.vu h2)]; exact h3

/-- An unvisited node has scan count `0` after a forward move: if `hv : ¬ (fwdState C σ q a0).vis v`, then `(fwdState C σ q a0).sc v = 0`. The node is not the old head, so this is `H.I.sc0` carried over by `H.sc_of`. -/
theorem sc0' (v : Fin n) (hv : ¬ (fwdState C σ q a0).vis v) : (fwdState C σ q a0).sc v = 0 := by
  rw [H.vis'] at hv
  have hvh : v ≠ σ.head := fun h => hv (Or.inl (h ▸ H.I.head_vis))
  rw [H.sc_of hvh]; exact H.I.sc0 v (fun h => hv (Or.inl h))

/-- An unvisited node has no last-child pointer after a forward move: if `hv : ¬ (fwdState C σ q a0).vis v`, then `(fwdState C σ q a0).llc v = none`. The node is not the old head, so this is `H.I.llc0` carried over by `H.llc_of`. -/
theorem llc0' (v : Fin n) (hv : ¬ (fwdState C σ q a0).vis v) : (fwdState C σ q a0).llc v = none := by
  rw [H.vis'] at hv
  have hvh : v ≠ σ.head := fun h => hv (Or.inl (h ▸ H.I.head_vis))
  rw [H.llc_of hvh]; exact H.I.llc0 v (fun h => hv (Or.inl h))

/-! ### Depth, leaves and pointers -/

/-- Covering is monotone under a forward move: for every `S : Finset (Fin n)`, `covering σ S ⊆ covering (fwdState C σ q a0) S`. Occupied nodes stay occupied by `H.occ_of`, and their covering port is preserved by `H.sd'_cov`, except at the head on a first move, where the new `cov` field is `some q`. -/
theorem covering_sub (S : Finset (Fin n)) : covering σ S ⊆ covering (fwdState C σ q a0) S := by
  intro x hx
  unfold covering at hx ⊢
  rw [Finset.mem_filter] at hx ⊢
  refine ⟨hx.1, H.occ_of hx.2.1, ?_⟩
  rw [H.sd'_cov]
  split_ifs
  · simp
  · exact hx.2.2

/-- The old head is a covering node of the new state when it is occupied in `σ`: if `ho : σ.occ σ.head`, then `σ.head ∈ covering (fwdState C σ q a0) {σ.head}`, that is, it is occupied and its `cov` field is not `none`. Occupation is carried over by `H.occ_of`. By `H.sd'_cov`, the `cov` field at the head becomes `some q` if `First σ` holds; otherwise it is the old one, which is not `none` because the head is occupied and `First σ` fails. -/
theorem h_covering (ho : σ.occ σ.head) : σ.head ∈ covering (fwdState C σ q a0) {σ.head} := by
  unfold covering
  rw [Finset.mem_filter]
  refine ⟨Finset.mem_singleton_self _, H.occ_of ho, ?_⟩
  rw [H.sd'_cov]
  split_ifs with h
  · simp
  · intro hc; exact h ⟨rfl, ho, hc⟩

/-- The depth bound after a forward move: for `hv : (fwdState C σ q a0).vis v`, `((fwdState C σ q a0).anc v).card + (if v ∈ (fwdState C σ q a0).emp then 1 else 0) ≤ 2 * (covering (fwdState C σ q a0) ((fwdState C σ q a0).anc v)).card`. At the destination this follows from `H.I.depth` at the old head together with `H.h_covering` and `H.covering_sub`; at every other node it is `H.I.depth` carried over by `H.anc_of`, `H.emp'` and `H.covering_sub`. -/
theorem depth' (v : Fin n) (hv : (fwdState C σ q a0).vis v) :
    ((fwdState C σ q a0).anc v).card + (if v ∈ (fwdState C σ q a0).emp then 1 else 0) ≤
      2 * (covering (fwdState C σ q a0) ((fwdState C σ q a0).anc v)).card := by
  by_cases hvu : v = fu C σ q
  · subst hvu
    rw [H.anc_u, Finset.card_insert_of_notMem H.hh_anc]
    have hold := H.I.depth _ H.I.head_vis
    by_cases ho : σ.occ σ.head
    · have he : σ.head ∉ σ.emp := fun h => H.I.s.empOcc _ h ho
      rw [if_neg he] at hold
      have hsub : insert σ.head (covering σ (σ.anc σ.head)) ⊆
          covering (fwdState C σ q a0) (insert σ.head (σ.anc σ.head)) := by
        intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · have := H.h_covering ho
          unfold covering at this ⊢
          rw [Finset.mem_filter] at this ⊢
          exact ⟨Finset.mem_insert_self _ _, this.2⟩
        · have := H.covering_sub _ hx
          unfold covering at this ⊢
          rw [Finset.mem_filter] at this ⊢
          exact ⟨Finset.mem_insert_of_mem this.1, this.2⟩
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (s := covering σ (σ.anc σ.head))
        (fun h => H.hh_anc (by unfold covering at h; exact (Finset.mem_filter.1 h).1))] at h1
      have h2 : (if fu C σ q ∈ (fwdState C σ q a0).emp then 1 else 0) ≤ 1 := by split_ifs <;> omega
      omega
    · have he : σ.head ∈ σ.emp := H.I.head_vis.resolve_left ho
      rw [if_pos he] at hold
      have hF : ¬ First σ := fun h => ho h.1
      have hue : fu C σ q ∉ (fwdState C σ q a0).emp := by
        rw [H.emp']; rintro (h | h)
        · exact H.ue h
        · exact hF h.1
      rw [if_neg hue]
      have hsub : covering σ (σ.anc σ.head) ⊆
          covering (fwdState C σ q a0) (insert σ.head (σ.anc σ.head)) := by
        intro x hx
        have := H.covering_sub _ hx
        unfold covering at this ⊢
        rw [Finset.mem_filter] at this ⊢
        exact ⟨Finset.mem_insert_of_mem this.1, this.2⟩
      have h1 := Finset.card_le_card hsub
      omega
  · have hv' : σ.vis v := ((H.vis' v).1 hv).resolve_right hvu
    rw [H.anc_of hvu]
    have hold := H.I.depth v hv'
    have hev : v ∈ (fwdState C σ q a0).emp ↔ v ∈ σ.emp := by
      rw [H.emp']; constructor
      · rintro (h | h)
        · exact h
        · exact absurd h.2 hvu
      · exact Or.inl
    have h1 := Finset.card_le_card (H.covering_sub (σ.anc v))
    by_cases he : v ∈ σ.emp
    · rw [if_pos (hev.2 he)]; rw [if_pos he] at hold; omega
    · rw [if_neg (fun h => he (hev.1 h))]; rw [if_neg he] at hold; omega

/-- A leaf in the new state: if `hx : (fwdState C σ q a0).occ x` and `hc : ((fwdState C σ q a0).sd x).cov = none`, then `(fwdState C σ q a0).llc x = none`, `((fwdState C σ q a0).sd x).lcu = none`, and for every visited `v`, `x ∉ (fwdState C σ q a0).anc v`. The head with `First σ` is excluded by `hc` and `H.sd'_cov`; at the destination this uses `H.I.llc0`, `H.sdu` and `H.ancIrr'`; at every other node it is `H.I.leaf` carried over by `H.llc_of` and `H.sd'_lcu`. -/
theorem leaf' (x : Fin n) (hx : (fwdState C σ q a0).occ x)
    (hc : ((fwdState C σ q a0).sd x).cov = none) :
    (fwdState C σ q a0).llc x = none ∧ ((fwdState C σ q a0).sd x).lcu = none ∧
      ∀ v, (fwdState C σ q a0).vis v → x ∉ (fwdState C σ q a0).anc v := by
  rw [H.sd'_cov] at hc
  have hxh : ¬ (x = σ.head ∧ First σ) := by intro h; rw [if_pos h] at hc; cases hc
  rw [if_neg hxh] at hc
  by_cases hxh' : x = σ.head
  · subst hxh'
    exfalso
    have ho : σ.occ σ.head := H.occ_old hx H.uh.symm
    exact hxh ⟨rfl, ho, hc⟩
  rw [H.llc_of hxh', H.sd'_lcu]
  by_cases hxu : x = fu C σ q
  · subst hxu
    refine ⟨H.I.llc0 _ H.un, by rw [H.sdu], fun v hv => ?_⟩
    by_cases hvu : v = fu C σ q
    · rw [hvu]; exact H.ancIrr' _ ((H.vis' _).2 (Or.inr rfl))
    · have hv' : σ.vis v := ((H.vis' v).1 hv).resolve_right hvu
      rw [H.anc_of hvu]
      exact fun h => H.anc_vis_ne hv' h rfl
  · have ho := H.occ_old hx hxu
    obtain ⟨h1, h2, h3⟩ := H.I.leaf x ho hc
    refine ⟨h1, h2, fun v hv => ?_⟩
    by_cases hvu : v = fu C σ q
    · subst hvu
      rw [H.anc_u]
      intro hm
      rcases Finset.mem_insert.1 hm with h | h
      · exact hxh' h
      · exact h3 _ H.I.head_vis h
    · have hv' : σ.vis v := ((H.vis' v).1 hv).resolve_right hvu
      rw [H.anc_of hvu]; exact h3 v hv'

/-- The `lc` field agrees with the `llc` field after a forward move: if `hx : (fwdState C σ q a0).occ x`, then `((fwdState C σ q a0).sd x).lc = (fwdState C σ q a0).llc x`. At the old head this uses `H.sd'_lc` and `H.llc_h`; at the destination it uses `H.sdu` and `H.I.llc0`; at every other node it is `H.I.lcS` carried over by `H.llc_of`. -/
theorem lcS' (x : Fin n) (hx : (fwdState C σ q a0).occ x) :
    ((fwdState C σ q a0).sd x).lc = (fwdState C σ q a0).llc x := by
  rw [H.sd'_lc]
  by_cases hxh : x = σ.head
  · subst hxh
    rw [if_pos ⟨rfl, H.occ_old hx H.uh.symm⟩, H.llc_h]
  · rw [if_neg (fun h => hxh h.1), H.llc_of hxh]
    by_cases hxu : x = fu C σ q
    · subst hxu; rw [H.sdu, H.I.llc0 _ H.un]
    · exact H.I.lcS x (H.occ_old hx hxu)

/-- A last-child port is in range after a forward move: if `h : (fwdState C σ q a0).llc x = some q'`, then `q'.val < deg C x`. At the old head the port is `q` and the bound is `H.qd`; at every other node this is `H.I.llcV` carried over by `H.llc_of`. -/
theorem llcV' (x : Fin n) (q' : Fin D) (h : (fwdState C σ q a0).llc x = some q') :
    q'.val < deg C x := by
  by_cases hxh : x = σ.head
  · subst hxh; rw [H.llc_h] at h; cases h; exact H.qd
  · rw [H.llc_of hxh] at h; exact H.I.llcV x q' h

/-- The `lcu` field after a forward move, for an occupied covering node whose covered neighbour is neither the new head nor in the new head's ancestor set: if `hx : (fwdState C σ q a0).occ x`, `hc : ((fwdState C σ q a0).sd x).cov = some q'`, `hcu : C.G.nbr x q' ≠ (fwdState C σ q a0).head` and `hca : C.G.nbr x q' ∉ (fwdState C σ q a0).anc (fwdState C σ q a0).head`, then `((fwdState C σ q a0).sd x).lcu = (fwdState C σ q a0).llc (C.G.nbr x q')`. This is the `DInv.lcuF` field of `H.I` carried over to `fwdState C σ q a0`, whose head is `fu C σ q`. -/
theorem lcuF' (x : Fin n) (q' : Fin D) (hx : (fwdState C σ q a0).occ x)
    (hc : ((fwdState C σ q a0).sd x).cov = some q')
    (hcu : C.G.nbr x q' ≠ (fwdState C σ q a0).head)
    (hca : C.G.nbr x q' ∉ (fwdState C σ q a0).anc (fwdState C σ q a0).head) :
    ((fwdState C σ q a0).sd x).lcu = (fwdState C σ q a0).llc (C.G.nbr x q') := by
  change C.G.nbr x q' ≠ fu C σ q at hcu
  change C.G.nbr x q' ∉ (fwdState C σ q a0).anc (fu C σ q) at hca
  rw [H.anc_u] at hca
  rcases H.cov_old hx hc with ⟨rfl, hF, hqq⟩ | ⟨ho, hc', -⟩
  · exact absurd (by rw [← hqq]; rfl) hcu
  · have hch : C.G.nbr x q' ≠ σ.head := fun h => hca (h ▸ Finset.mem_insert_self _ _)
    rw [H.sd'_lcu, H.llc_of hch]
    exact H.I.lcuF x q' ho hc' hch (fun h => hca (Finset.mem_insert_of_mem h))

/-- The `lcu` field after a forward move, for an occupied covering node whose covered neighbour is the new head or lies in the new head's ancestor set: if `hx : (fwdState C σ q a0).occ x`, `hc : ((fwdState C σ q a0).sd x).cov = some q'` and `hcx : C.G.nbr x q' = (fwdState C σ q a0).head ∨ C.G.nbr x q' ∈ (fwdState C σ q a0).anc (fwdState C σ q a0).head`, then `((fwdState C σ q a0).sd x).lcu = none`. This is the `DInv.lcuN` field for `fwdState C σ q a0`, whose head is `fu C σ q`: it comes from `H.I.lcuN`, or from `H.I.leaf` when `x` is the old head, which starts to cover in the `First σ` case. -/
theorem lcuN' (x : Fin n) (q' : Fin D) (hx : (fwdState C σ q a0).occ x)
    (hc : ((fwdState C σ q a0).sd x).cov = some q')
    (hcx : C.G.nbr x q' = (fwdState C σ q a0).head ∨
      C.G.nbr x q' ∈ (fwdState C σ q a0).anc (fwdState C σ q a0).head) :
    ((fwdState C σ q a0).sd x).lcu = none := by
  rw [H.sd'_lcu]
  rcases H.cov_old hx hc with ⟨rfl, hF, -⟩ | ⟨ho, hc', -⟩
  · exact (H.I.leaf _ hF.1 hF.2).2.1
  · have hce := H.I.covEmp x q' ho hc'
    have hcu : C.G.nbr x q' ≠ fu C σ q := H.vu (Or.inr hce)
    change C.G.nbr x q' = fu C σ q ∨ C.G.nbr x q' ∈ (fwdState C σ q a0).anc (fu C σ q) at hcx
    rw [H.anc_u] at hcx
    rcases hcx with h | h
    · exact absurd h hcu
    · rcases Finset.mem_insert.1 h with h | h
      · exact H.I.lcuN x q' ho hc' (Or.inl h)
      · exact H.I.lcuN x q' ho hc' (Or.inr h)

/-! ### The walk and the counters -/

/-- The walk invariant after a forward move: under `H : FwdH C σ q a0`, the extended move list of `fwdState C σ q a0` satisfies `WInv C (fwdState C σ q a0) (σ.M + 1)`. The first `σ.M` moves are those of `σ`, and the move at index `σ.M` is the forward move from `σ.head` to `fu C σ q`. -/
theorem walk' : WInv C (fwdState C σ q a0) (σ.M + 1) := by
  have hI := H.I
  refine hI.walk.extend (fun i hi => H.mvf_of hi) (fun v hv => H.lpar_of (H.vu hv))
    (fun v hv => (H.vis' v).2 (Or.inl hv)) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i hi hf
    have hdv : σ.vis (σ.mvf i).dst := (hI.walk.fwdF i hi hf).2.1
    have hdu := H.vu hdv
    unfold upPtr
    have hoc : (fwdState C σ q a0).occ (σ.mvf i).dst ↔ σ.occ (σ.mvf i).dst := by
      rw [H.occ']; constructor
      · rintro (h | h)
        · exact h
        · exact absurd h.2 hdu
      · exact Or.inl
    by_cases ho : σ.occ (σ.mvf i).dst
    · rw [if_pos (hoc.2 ho), if_pos ho, H.sd'_ps, if_neg (fun h => hdu h.2)]
    · rw [if_neg (fun h => ho (hoc.1 h)), if_neg ho]
  · intro i hi hf
    obtain ⟨hne, -⟩ := hI.bwdFin i hi hf
    have hsv : σ.vis (σ.mvf i).src := (hI.walk.bwdF i hi hf).2.1
    have hsu := H.vu hsv
    unfold downPtr
    have hoc : (fwdState C σ q a0).occ (σ.mvf i).src ↔ σ.occ (σ.mvf i).src := by
      rw [H.occ']; constructor
      · rintro (h | h)
        · exact h
        · exact absurd h.2 hsu
      · exact Or.inl
    by_cases ho : σ.occ (σ.mvf i).src
    · rw [if_pos (hoc.2 ho), if_pos ho, H.sd'_lc, if_neg (fun h => hne h.1)]
    · rw [if_neg (fun h => ho (hoc.1 h)), if_neg ho, H.lpar_of hsu]
      rcases σ.lpar (σ.mvf i).src with _ | b
      · rfl
      · exact H.sd'_lcu _
  · rw [H.mvf_M]; exact hI.wposH.symm
  · rw [H.mvf_M]; exact (H.vis' _).2 (Or.inr rfl)
  · intro _
    rw [H.mvf_M]
    refine ⟨⟨_, H.lpar_u, H.rev_d, H.rev_nbr⟩, ?_, ?_, H.ur⟩
    · rw [Enc_congr' (fun h0 => H.mvf_of (by omega))]
      unfold upPtr
      by_cases hF : First σ
      · rw [if_neg]
        · have h1 := hI.encH
          rw [← hI.headSc.2.2, (hI.leaf _ hF.1 hF.2).1] at h1
          exact h1
        · rw [H.occ']; rintro (h | h)
          · exact H.uo h
          · exact h.1 hF
      · rw [if_pos ((H.occ' _).2 (Or.inr ⟨hF, rfl⟩)), H.sd'_ps, if_pos ⟨hF, rfl⟩]
        exact hI.encH
    · intro i hi hf
      exact H.vu (hI.fwdVis i hi hf)
  · intro hf; rw [H.mvf_M] at hf; cases hf

/-- The walk position after a forward move: at index `(fwdState C σ q a0).M` (that is, `σ.M + 1`), the walk `wpos C (fwdState C σ q a0)` is at the new head `(fwdState C σ q a0).head`, namely `fu C σ q`, the destination of the move appended at index `σ.M`. -/
theorem wposH' : wpos C (fwdState C σ q a0) (fwdState C σ q a0).M = (fwdState C σ q a0).head := by
  show wpos C (fwdState C σ q a0) (σ.M + 1) = fu C σ q
  rw [wpos_succ, H.mvf_M]

/-- The encoding of the new head after a forward move: `Enc C (fwdState C σ q a0) none (σ.M + 1) (fu C σ q)` holds, with pointer `none` at index `σ.M + 1`, since the move at index `σ.M` is the forward move to `fu C σ q`. This is the `DInv.encH` field for `fwdState C σ q a0`. -/
theorem encH' : Enc C (fwdState C σ q a0) none (σ.M + 1) (fu C σ q) := by
  refine ⟨⟨fun _ => Or.inr ?_, fun _ => rfl⟩, fun q' hq' => by cases hq'⟩
  rw [show σ.M + 1 - 1 = σ.M by omega, H.mvf_M]

/-- Every visited node other than the root is reached by a forward move after a forward move: if `hv : (fwdState C σ q a0).vis v` and `hr : v ≠ C.root`, then there is an index `i < (fwdState C σ q a0).M` with `((fwdState C σ q a0).mvf i).fwd = true` and `((fwdState C σ q a0).mvf i).dst = v`. This is the `DInv.fwdAll` field for `fwdState C σ q a0`. -/
theorem fwdAll' (v : Fin n) (hv : (fwdState C σ q a0).vis v) (hr : v ≠ C.root) :
    ∃ i < (fwdState C σ q a0).M, ((fwdState C σ q a0).mvf i).fwd = true ∧
      ((fwdState C σ q a0).mvf i).dst = v := by
  by_cases hvu : v = fu C σ q
  · exact ⟨σ.M, by show σ.M < σ.M + 1; omega, by rw [H.mvf_M], by rw [H.mvf_M, hvu]⟩
  · have hv' : σ.vis v := ((H.vis' v).1 hv).resolve_right hvu
    obtain ⟨i, hi, h1, h2⟩ := H.I.fwdAll v hv' hr
    exact ⟨i, by show i < σ.M + 1; omega, by rw [H.mvf_of hi]; exact h1,
      by rw [H.mvf_of hi]; exact h2⟩

/-- Every forward move after a forward move ends at a visited node: if `hi : i < (fwdState C σ q a0).M` and `hf : ((fwdState C σ q a0).mvf i).fwd = true`, then `(fwdState C σ q a0).vis ((fwdState C σ q a0).mvf i).dst`. This is the `DInv.fwdVis` field for `fwdState C σ q a0`. -/
theorem fwdVis' (i : ℕ) (hi : i < (fwdState C σ q a0).M)
    (hf : ((fwdState C σ q a0).mvf i).fwd = true) :
    (fwdState C σ q a0).vis ((fwdState C σ q a0).mvf i).dst := by
  change i < σ.M + 1 at hi
  rcases Nat.lt_or_ge i σ.M with hlt | hge
  · rw [H.mvf_of hlt] at hf ⊢; exact (H.vis' _).2 (Or.inl (H.I.fwdVis i hlt hf))
  · have : i = σ.M := by omega
    subst this; rw [H.mvf_M]; exact (H.vis' _).2 (Or.inr rfl)

/-- Every backward move after a forward move starts away from the new head and outside the new head's ancestor set: if `hi : i < (fwdState C σ q a0).M` and `hf : ((fwdState C σ q a0).mvf i).fwd = false`, then `((fwdState C σ q a0).mvf i).src ≠ (fwdState C σ q a0).head` and `((fwdState C σ q a0).mvf i).src ∉ (fwdState C σ q a0).anc (fwdState C σ q a0).head`. This is the `DInv.bwdFin` field for `fwdState C σ q a0`. -/
theorem bwdFin' (i : ℕ) (hi : i < (fwdState C σ q a0).M)
    (hf : ((fwdState C σ q a0).mvf i).fwd = false) :
    ((fwdState C σ q a0).mvf i).src ≠ (fwdState C σ q a0).head ∧
      ((fwdState C σ q a0).mvf i).src ∉ (fwdState C σ q a0).anc (fwdState C σ q a0).head := by
  change i < σ.M + 1 at hi
  rcases Nat.lt_or_ge i σ.M with hlt | hge
  · rw [H.mvf_of hlt] at hf ⊢
    obtain ⟨h1, h2⟩ := H.I.bwdFin i hlt hf
    have hsv : σ.vis (σ.mvf i).src := (H.I.walk.bwdF i hlt hf).2.1
    show (σ.mvf i).src ≠ fu C σ q ∧ (σ.mvf i).src ∉ (fwdState C σ q a0).anc (fu C σ q)
    rw [H.anc_u]
    refine ⟨H.vu hsv, fun hm => ?_⟩
    rcases Finset.mem_insert.1 hm with h | h
    · exact h1 h
    · exact h2 h
  · have : i = σ.M := by omega
    subst this; rw [H.mvf_M] at hf; cases hf

/-- The move and backward-move counters after a forward move: `(fwdState C σ q a0).M = (fwdState C σ q a0).nb + (visN (fwdState C σ q a0) - 1)` and `(fwdState C σ q a0).nb + ((fwdState C σ q a0).anc (fwdState C σ q a0).head).card + 1 = visN (fwdState C σ q a0)`. The forward move adds one move and one visited node, so both equalities follow from `H.I.cntM` and the growth of the ancestor set of the new head `fu C σ q`. -/
theorem cntM' : (fwdState C σ q a0).M = (fwdState C σ q a0).nb + (visN (fwdState C σ q a0) - 1) ∧
    (fwdState C σ q a0).nb + ((fwdState C σ q a0).anc (fwdState C σ q a0).head).card + 1 =
      visN (fwdState C σ q a0) := by
  have h1 := H.I.cntM
  have h2 := H.visN'
  change σ.M + 1 = σ.nb + (visN (fwdState C σ q a0) - 1) ∧
    σ.nb + ((fwdState C σ q a0).anc (fu C σ q)).card + 1 = visN (fwdState C σ q a0)
  rw [H.anc_u, Finset.card_insert_of_notMem H.hh_anc, h2]
  omega

/-- The scan-budget bounds after a forward move: `(fwdState C σ q a0).fb * (fwdState C σ q a0).F ≤ 2 * (fwdState C σ q a0).wsum` and `(fwdState C σ q a0).wsum ≤ ∑ v, (fwdState C σ q a0).sc v`. The forward move leaves `fb` and `wsum` unchanged and does not increase `F`, and it only raises the scan count at the old head, so both bounds follow from `H.I.count`. -/
theorem count' : (fwdState C σ q a0).fb * (fwdState C σ q a0).F ≤ 2 * (fwdState C σ q a0).wsum ∧
    (fwdState C σ q a0).wsum ≤ ∑ v, (fwdState C σ q a0).sc v := by
  have h1 := H.I.count
  have hF : (fwdState C σ q a0).F ≤ σ.F := by rw [H.F']; split_ifs <;> omega
  refine ⟨(Nat.mul_le_mul_left _ hF).trans h1.1, h1.2.trans ?_⟩
  show ∑ v, σ.sc v ≤ ∑ v, Function.update σ.sc σ.head (q.val + 1) v
  apply sum_update_le
  have := H.I.headSc.1; have := H.qb; omega

/-! ### The invariants after a forward move -/

/-- The empty-node count after a forward move: `(fwdState C σ q a0).cnt = (fwdState C σ q a0).emp.card`. When `First σ` holds (the old head is occupied and covers nothing yet, so the new node stays empty), both sides gain one, `cnt` by the increment in `fwdState` and `emp.card` by inserting the unvisited destination `fu C σ q`; otherwise both are unchanged from `H.I.cntE`. -/
theorem cntE' : (fwdState C σ q a0).cnt = (fwdState C σ q a0).emp.card := by
  show (if First σ then σ.cnt + 1 else σ.cnt) =
    (if First σ then insert (fu C σ q) σ.emp else σ.emp).card
  have := H.I.cntE
  split_ifs
  · rw [Finset.card_insert_of_notMem H.ue]; omega
  · exact this

/-- The occupied-plus-free count after a forward move: `occN (fwdState C σ q a0) + (fwdState C σ q a0).F = k`. If `First σ` holds, `occN` and `F` are both unchanged; otherwise `a0` settles on `fu C σ q`, so `occN` grows by one and `F` drops by one (`H.Fpos` gives `0 < σ.F`). Either way the sum is preserved from `H.I.card`. -/
theorem card' : occN (fwdState C σ q a0) + (fwdState C σ q a0).F = k := by
  have := H.I.card
  have := H.Fpos
  rw [H.occN', H.F']
  split_ifs <;> omega

/-- **The forward move keeps the DFS invariant** when the scan goes on. -/
theorem dinv (hne : σ.F ≠ σ.cnt + 1) : DInv C (fwdState C σ q a0) where
  s := H.sinv
  mode := by show (if σ.F = σ.cnt + 1 then Mode.tdown else Mode.scan) = .scan; rw [if_neg hne]
  stp0 := H.stp0'
  covEmp := H.covEmp'
  cntE := H.cntE'
  Fgt := by
    have := H.I.Fgt
    rw [H.F']
    show (if First σ then σ.cnt + 1 else σ.cnt) < _
    split_ifs <;> omega
  card := H.card'
  root := by rw [H.anc_of (H.ur).symm]; exact H.I.root
  tree := H.tree'
  ancVis := H.ancVis'
  ancIrr := H.ancIrr'
  ancTr := H.ancTr'
  stack := H.stack'
  headSc := H.headSc'
  fin := H.fin'
  dfs := H.dfs'
  sc0 := H.sc0'
  depth := H.depth'
  leaf := H.leaf'
  llc0 := H.llc0'
  lcS := H.lcS'
  llcV := H.llcV'
  lcuF := H.lcuF'
  lcuN := H.lcuN'
  walk := H.walk'
  wposH := H.wposH'
  encH := H.encH'
  fwdAll := H.fwdAll'
  fwdVis := H.fwdVis'
  bwdFin := H.bwdFin'
  cntM := H.cntM'
  count := H.count'

/-- **The forward move that ends the scan starts the tour.** -/
theorem tinv (heq : σ.F = σ.cnt + 1) : TInv C (fwdState C σ q a0) where
  s := H.sinv
  mode := by
    show (if σ.F = σ.cnt + 1 then Mode.tdown else Mode.scan) ≠ .scan
    rw [if_pos heq]; exact fun h => by cases h
  card := H.card'
  Femp := by
    rw [H.F', ← H.cntE']
    show _ = (if First σ then σ.cnt + 1 else σ.cnt)
    split_ifs <;> omega
  tiLe := by
    have h1 := H.cntM'
    have h2 := visN_eq H.sinv.empOcc
    have h3 := H.card'
    have h4 : (fwdState C σ q a0).F = (fwdState C σ q a0).emp.card := by
      rw [H.F', ← H.cntE']
      show _ = (if First σ then σ.cnt + 1 else σ.cnt)
      split_ifs <;> omega
    show σ.M + 1 ≤ 2 * k
    change σ.M + 1 = _ ∧ _ at h1
    omega
  walk := H.walk'
  pos := H.wposH'
  enc := by
    have he : eff (fwdState C σ q a0) = none := by
      unfold eff
      split_ifs
      · show ((fwdState C σ q a0).sd (fu C σ q)).lc = none
        rw [H.sd'_lc, if_neg (fun h => H.uh h.1), H.sdu]
      · rfl
      · rfl
    rw [he]; exact H.encH'
  empMv := by
    intro v hv
    have hvv : (fwdState C σ q a0).vis v := Or.inr hv
    have hr : v ≠ C.root := fun h => H.empOcc' v hv (h ▸ H.occ_of H.I.s.rootOcc.1)
    exact H.fwdAll' v hvv hr
  fillMv := by
    intro v _ hf
    have := hf.1
    rw [H.stp0'] at this
    cases this

end FwdH

/-- **The forward move**: it keeps the DFS invariant, or (when the free agents are as many as
the empty nodes) it starts the tour. -/
theorem DInv.fwd (hI : DInv C σ) {q : Fin D} (hq : minU C σ = some q) :
    (σ.F ≠ σ.cnt + 1 → DInv C (doFwd C σ q)) ∧ (σ.F = σ.cnt + 1 → TInv C (doFwd C σ q)) := by
  have hFpos : 0 < σ.F := by have := hI.Fgt; omega
  obtain ⟨a0, ha0⟩ := minFree_some (C := C) hFpos
  have H : FwdH C σ q a0 := ⟨hI, hq, ha0⟩
  rw [doFwd_eq hI.pre_eq ha0]
  exact ⟨H.dinv, H.tinv⟩

/-! ## One scan cycle -/

/-- **One scan cycle**: the DFS invariant holds again and the walk or the count of full
batches grew by one, or the tour starts. -/
theorem DInv.next (hI : DInv C σ) :
    (DInv C (step C σ) ∧ (step C σ).M + (step C σ).fb = σ.M + σ.fb + 1) ∨
      TInv C (step C σ) := by
  have hst : step C σ = stepScan C σ := by unfold step; rw [hI.mode]
  rw [hst]
  unfold stepScan
  rcases hq : minU C σ with _ | q
  · dsimp only
    by_cases hd : deg C σ.head ≤ σ.base + σ.W
    · rw [if_pos hd]
      obtain ⟨b, hb, -⟩ := hI.not_stuck hq hd
      rw [hb]
      dsimp only
      refine Or.inl ⟨hI.bwd hq hd hb, ?_⟩
      show σ.M + 1 + σ.fb = σ.M + σ.fb + 1
      omega
    · rw [if_neg hd]
      exact Or.inl ⟨hI.cont hq hd, by show σ.M + (σ.fb + 1) = σ.M + σ.fb + 1; omega⟩
  · dsimp only
    by_cases hF : σ.F = σ.cnt + 1
    · exact Or.inr ((hI.fwd hq).2 hF)
    · refine Or.inl ⟨(hI.fwd hq).1 hF, ?_⟩
      have hFpos : 0 < σ.F := by have := hI.Fgt; omega
      obtain ⟨a0, ha0⟩ := minFree_some (C := C) hFpos
      rw [doFwd_eq hI.pre_eq ha0]
      show σ.M + 1 + σ.fb = σ.M + σ.fb + 1
      omega

/-! ## The number of scan cycles -/

theorem DInv.sc_le_deg (hI : DInv C σ) {v : Fin n} (hv : σ.vis v) : σ.sc v ≤ deg C v := by
  by_cases hvh : v = σ.head
  · rw [hvh]; exact hI.headSc.2.1
  · by_cases hva : v ∈ σ.anc σ.head
    · obtain ⟨q, -, hq, hsc, -⟩ := hI.stack v hva; omega
    · rw [hI.fin v hv hvh hva]

/-- The visited nodes related to `v`: its ancestors and its descendants. -/
noncomputable def rel (σ : LS n D k) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun w => σ.vis w ∧ (w ∈ σ.anc v ∨ v ∈ σ.anc w))

/-- The visited descendants of `v`. -/
noncomputable def desc (σ : LS n D k) (v : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun w => σ.vis w ∧ v ∈ σ.anc w)

/-- **The scanned ports of `v` lead to distinct related nodes.** -/
theorem DInv.sc_le_rel (hI : DInv C σ) {v : Fin n} (hv : σ.vis v) : σ.sc v ≤ (rel σ v).card := by
  have hle := hI.sc_le_deg hv
  have hD : σ.sc v ≤ D := hle.trans (C.G.degree_le v)
  let f : ℕ → Fin n := fun j => if h : j < D then C.G.nbr v ⟨j, h⟩ else v
  have key := Finset.card_le_card_of_injOn (s := Finset.range (σ.sc v)) (t := rel σ v) f ?_ ?_
  · simpa using key
  · intro j hj
    simp only [Finset.coe_range, Set.mem_Iio] at hj
    have hjD : j < D := by omega
    simp only [f, dif_pos hjD]
    obtain ⟨-, h2, h3⟩ := hI.dfs v hv ⟨j, hjD⟩ hj
    simp only [rel, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq]
    exact ⟨h2, h3⟩
  · intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    have hiD : i < D := by omega
    have hjD : j < D := by omega
    simp only [f, dif_pos hiD, dif_pos hjD] at hij
    have := port_inj C.G (p := ⟨i, hiD⟩) (q := ⟨j, hjD⟩) (lt_of_lt_of_le hi hle)
      (lt_of_lt_of_le hj hle) hij
    exact congrArg Fin.val this

theorem rel_le (σ : LS n D k) (v : Fin n) : (rel σ v).card ≤ (σ.anc v).card + (desc σ v).card := by
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro w hw
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  rcases hw.2 with h | h
  · exact Finset.mem_union_left _ h
  · exact Finset.mem_union_right _ (by simp [desc, hw.1, h])

theorem sum_desc (σ : LS n D k) :
    ∑ v, (desc σ v).card = ∑ w, (if σ.vis w then (σ.anc w).card else 0) := by
  have h1 : ∀ v, (desc σ v).card = ∑ w, (if σ.vis w ∧ v ∈ σ.anc w then 1 else 0) := by
    intro v; unfold desc; rw [Finset.card_filter]
  have h2 : ∀ w, (if σ.vis w then (σ.anc w).card else 0) =
      ∑ v, (if σ.vis w ∧ v ∈ σ.anc w then 1 else 0) := by
    intro w
    by_cases hw : σ.vis w
    · simp only [hw, if_true, true_and]
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    · simp [hw]
  simp only [h1, h2]
  exact Finset.sum_comm

/-- The coverers are at most as many as the empty nodes. -/
theorem DInv.coverers_le (hI : DInv C σ) :
    (Finset.univ.filter (fun x => σ.occ x ∧ (σ.sd x).cov ≠ none)).card ≤ σ.emp.card := by
  let f : Fin n → Fin n := fun x => (((σ.sd x).cov).map (C.G.nbr x)).getD x
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx
    obtain ⟨hxo, hxc⟩ := hx
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 hxc
    simp only [f, hq, Option.map_some, Option.getD_some, Finset.mem_coe]
    exact hI.covEmp x q hxo hq
  · intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx hy
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 hx.2
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 hy.2
    simp only [f, hq, hr, Option.map_some, Option.getD_some] at hxy
    exact hI.s.cov_unique hx.1 hy.1 hq hr hxy

theorem DInv.anc_le (hI : DInv C σ) {v : Fin n} (hv : σ.vis v) : (σ.anc v).card ≤ 2 * σ.cnt := by
  have h1 := hI.depth v hv
  have h2 : (covering σ (σ.anc v)).card ≤
      (Finset.univ.filter (fun x => σ.occ x ∧ (σ.sd x).cov ≠ none)).card := by
    apply Finset.card_le_card
    intro x hx
    unfold covering at hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact hx.2
  have h3 := hI.coverers_le
  have h4 := hI.cntE
  omega

/-- **The total scan count is at most `4 k cnt`.** -/
theorem DInv.sum_sc_le (hI : DInv C σ) : ∑ v, σ.sc v ≤ 4 * k * σ.cnt := by
  have h1 : ∑ v, σ.sc v ≤ ∑ v, (if σ.vis v then (σ.anc v).card + (desc σ v).card else 0) := by
    apply Finset.sum_le_sum
    intro v _
    by_cases hv : σ.vis v
    · rw [if_pos hv]; exact (hI.sc_le_rel hv).trans (rel_le σ v)
    · rw [if_neg hv, hI.sc0 v hv]
  have h2 : ∑ v, (if σ.vis v then (σ.anc v).card + (desc σ v).card else 0) ≤
      ∑ v, (if σ.vis v then (σ.anc v).card else 0) + ∑ v, (desc σ v).card := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro v _
    split_ifs <;> omega
  have h3 : ∑ v, (if σ.vis v then (σ.anc v).card else 0) ≤
      ∑ v, (if σ.vis v then 2 * σ.cnt else 0) := by
    apply Finset.sum_le_sum
    intro v _
    split_ifs with hv
    · exact hI.anc_le hv
    · exact le_rfl
  have h4 : ∑ v, (if σ.vis v then 2 * σ.cnt else 0) = visN σ * (2 * σ.cnt) := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; rfl
  have h5 : visN σ ≤ k := by
    have := visN_eq hI.s.empOcc
    have := hI.card
    have := hI.cntE
    have := hI.Fgt
    omega
  rw [sum_desc] at h2
  have h6 : visN σ * (2 * σ.cnt) ≤ k * (2 * σ.cnt) := Nat.mul_le_mul_right _ h5
  nlinarith

/-- **The scan has taken at most `10 k` cycles**: the walk has fewer than `2 k` moves, and
fewer than `8 k` batches met only visited nodes. -/
theorem DInv.M_fb_le (hI : DInv C σ) : σ.M + σ.fb ≤ 10 * k := by
  have hM : σ.M ≤ 2 * k := by
    have h1 := hI.cntM
    have h2 := visN_eq hI.s.empOcc
    have h3 := hI.card
    have h4 := hI.cntE
    have h5 := hI.Fgt
    omega
  have hfb : σ.fb ≤ 8 * k := by
    have h1 := hI.count
    have h2 := hI.sum_sc_le
    have h3 := hI.Fgt
    -- fb * F ≤ 8 k cnt < 8 k F
    by_contra hc
    push_neg at hc
    have : 8 * k * σ.F < σ.fb * σ.F := Nat.mul_lt_mul_of_pos_right hc (by omega)
    nlinarith
  omega

/-! ## The start -/

section init

theorem init_occ (v : Fin n) : (init C).occ v ↔ v = C.root := by
  constructor
  · rintro ⟨a, ha⟩
    change (if a = a0 C then some C.root else none) = some v at ha
    split_ifs at ha
    · cases ha; rfl
  · rintro rfl
    exact ⟨a0 C, by show (if a0 C = a0 C then some C.root else none) = _; simp⟩

theorem init_vis (v : Fin n) : (init C).vis v ↔ v = C.root := by
  unfold LS.vis; rw [init_occ]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h (Finset.notMem_empty _)
  · exact Or.inl

theorem init_F : (init C).F = k - 1 := by
  unfold LS.F LS.freeS
  have : Finset.univ.filter (fun a => (init C).home a = none) = Finset.univ.erase (a0 C) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    change (if a = a0 C then some C.root else none) = none ↔ _
    split_ifs with h <;> simp [h]
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp

theorem init_occN : occN (init C) = 1 := by
  unfold occN
  have : Finset.univ.filter (init C).occ = {C.root} := by
    ext v; simp [init_occ]
  rw [this]; rfl

theorem init_visN : visN (init C) = 1 := by
  unfold visN
  have : Finset.univ.filter (init C).vis = {C.root} := by
    ext v; simp [init_vis]
  rw [this]; rfl

theorem init_sinv : SInv C (init C) where
  inj := by
    intro a b v ha hb
    change (if a = a0 C then some C.root else none) = some v at ha
    change (if b = a0 C then some C.root else none) = some v at hb
    split_ifs at ha hb with h1 h2
    · rw [h1, h2]
  sd0 := fun _ _ => rfl
  empOcc := fun v hv => absurd hv (Finset.notMem_empty _)
  covE := fun v hv => absurd hv (Finset.notMem_empty _)
  cov := fun x q _ hc => by cases hc
  covF := fun x q _ hc => by cases hc
  headVis := Or.inl ((init_occ _).2 rfl)
  dep := fun h => by cases h
  lcuH := fun _ x q _ hc => by cases hc
  parS := fun _ _ _ => rfl
  rootOcc := ⟨(init_occ _).2 rfl, rfl, rfl⟩
  pv := fun _ => ⟨(fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h),
    (fun _ h => by cases h), (fun _ h => by cases h)⟩
  pvG := ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
  baseLe := ⟨C.root, Nat.zero_le _⟩
  cntLe := Nat.zero_le _

theorem init_walk : WInv C (init C) 0 where
  visW := fun i hi => by
    have : i = 0 := by omega
    subst this
    exact (init_vis _).2 (by simp [wpos])
  src := fun i hi => absurd hi (Nat.not_lt_zero _)
  fwdF := fun i hi => absurd hi (Nat.not_lt_zero _)
  bwdF := fun i hi => absurd hi (Nat.not_lt_zero _)
  fwdInj := fun i _ hi => absurd hi (Nat.not_lt_zero _)
  bwdPrev := fun i hi => absurd hi (Nat.not_lt_zero _)
  fwdRoot := fun i hi => absurd hi (Nat.not_lt_zero _)

theorem init_enc : Enc C (init C) none 0 C.root :=
  ⟨⟨fun _ => Or.inl rfl, fun _ => rfl⟩, fun q hq => by cases hq⟩

/-- **The DFS invariant at the start** (at least two agents). -/
theorem init_dinv (hk : 2 ≤ k) : DInv C (init C) where
  s := init_sinv
  mode := by show (if k = 1 then Mode.tdown else Mode.scan) = _; rw [if_neg (by omega)]
  stp0 := fun _ => rfl
  covEmp := fun x q _ hc => by cases hc
  cntE := rfl
  Fgt := by rw [init_F]; show 0 < k - 1; omega
  card := by rw [init_occN, init_F]; omega
  root := rfl
  tree := fun v hv hr => absurd ((init_vis v).1 hv) hr
  ancVis := fun v _ w hw => absurd hw (Finset.notMem_empty _)
  ancIrr := fun v _ => Finset.notMem_empty _
  ancTr := fun v _ w hw => absurd hw (Finset.notMem_empty _)
  stack := fun v hv => absurd hv (Finset.notMem_empty _)
  headSc := ⟨rfl, Nat.zero_le _, rfl⟩
  fin := fun v hv hne _ => absurd ((init_vis v).1 hv) hne
  dfs := fun v _ p hp => absurd hp (Nat.not_lt_zero _)
  sc0 := fun _ _ => rfl
  depth := fun v _ => by simp [init, covering]
  leaf := fun x _ _ => ⟨rfl, rfl, fun v _ => Finset.notMem_empty _⟩
  llc0 := fun _ _ => rfl
  lcS := fun _ _ => rfl
  llcV := fun x q h => by cases h
  lcuF := fun x q _ hc => by cases hc
  lcuN := fun x q _ hc => by cases hc
  walk := init_walk
  wposH := by simp [wpos, init]
  encH := init_enc
  fwdAll := fun v hv hr => absurd ((init_vis v).1 hv) hr
  fwdVis := fun i hi => absurd hi (Nat.not_lt_zero _)
  bwdFin := fun i hi => absurd hi (Nat.not_lt_zero _)
  cntM := by rw [init_visN]; exact ⟨rfl, rfl⟩
  count := ⟨by simp [init], by simp [init]⟩

/-- **The tour invariant at the start** of a lone agent. -/
theorem init_tinv (hk : k = 1) : TInv C (init C) where
  s := init_sinv
  mode := by show (if k = 1 then Mode.tdown else Mode.scan) ≠ _; rw [if_pos hk]; simp
  card := by rw [init_occN, init_F]; omega
  Femp := by rw [init_F]; show k - 1 = 0; omega
  tiLe := Nat.zero_le _
  walk := init_walk
  pos := by simp [wpos, init]
  enc := by
    have : eff (init C) = none := by
      unfold eff
      split_ifs <;> rfl
    rw [this]; exact init_enc
  empMv := fun v hv => absurd hv (Finset.notMem_empty _)
  fillMv := fun v _ hf => by have := hf.1; cases this

end init

end MobilityMatters.Survey.Dispersion.CoverAbs

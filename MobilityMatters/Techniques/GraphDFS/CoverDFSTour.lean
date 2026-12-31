module

public import MobilityMatters.Techniques.GraphDFS.CoverDFSInv

@[expose] public section

/-!
# The covering DFS: the tour (6 Nov 2026)

The tour retraces the DFS walk backwards: `TInv` is preserved by every tour cycle
(`TInv.step`), the walk index `ti` drops by one in every cycle while it is positive
(`TInv.ti_step`), at `ti = 0` every agent is settled (`TInv.F_zero`), one more cycle stops every
coverer (`TInv.final_of`), and the final state is stable (`Final.step`).  Together:
`TInv.reach`.
-/

namespace MobilityMatters.Survey.Dispersion.CoverAbs

open Classical
open MobilityMatters.Graphs.AgentsRound

variable {n D k : ℕ} {C : Ctx n D k}

/-! ## Congruences -/

section congr

/-- Two local states with the same `home` assignment have the same occupied-node predicate. -/
theorem occ_of_home {a b : LS n D k} (h : a.home = b.home) : a.occ = b.occ := by
  funext v; unfold LS.occ; rw [h]

/-- Two local states with the same `home` assignment have the same number of free agents `F`. -/
theorem F_of_home {a b : LS n D k} (h : a.home = b.home) : a.F = b.F := by
  unfold LS.F LS.freeS; rw [h]

/-- Two local states with the same `home` assignment have the same number of occupied nodes `occN`. -/
theorem occN_of_home {a b : LS n D k} (h : a.home = b.home) : occN a = occN b := by
  unfold occN; rw [occ_of_home h]

/-- Two local states with the same `home` and the same set `emp` of empty visited nodes have the same visited-node predicate `vis`. -/
theorem vis_of {a b : LS n D k} (h : a.home = b.home) (he : a.emp = b.emp) : a.vis = b.vis := by
  funext v; unfold LS.vis; rw [occ_of_home h, he]

/-- At a node `x` with no coverer (`cov = none`), the stop flag of `pre C σ` equals that of `σ`. -/
theorem pre_stp_none {σ : LS n D k} {x : Fin n} (hc : (σ.sd x).cov = none) :
    ((pre C σ).sd x).stp = (σ.sd x).stp := by
  rw [pre_stp, hc]; simp

/-- If the node data of `x` in `σ` is empty (`{}`), it is still empty in `pre C σ`. -/
theorem pre_eq_empty {σ : LS n D k} {x : Fin n} (h0 : σ.sd x = {}) : (pre C σ).sd x = {} := by
  ext <;> simp [pre_stp, h0]

/-- If `τ` carries at `x` the node data of `pre C σ`, then `x` is `Filled` in `τ` exactly when it is `Filled` in `σ`. -/
theorem filled_pre_iff {σ : LS n D k} {τ : LS n D k} {x : Fin n}
    (hsd : τ.sd x = (pre C σ).sd x) : Filled τ x ↔ Filled σ x := by
  unfold Filled
  rw [hsd, pre_cov]
  constructor
  · rintro ⟨h1, h2⟩
    rw [pre_stp_none h2] at h1
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    rw [pre_stp_none h2]
    exact ⟨h1, h2⟩

/-- In any mode other than `scan`, a cycle `step C σ` is the tour cycle `stepTour C σ`. -/
theorem step_tour {σ : LS n D k} (h : σ.mode ≠ .scan) : step C σ = stepTour C σ := by
  unfold step
  cases hm : σ.mode with
  | scan => exact absurd hm h
  | tdown => rfl
  | tup => rfl

end congr

/-! ## The structural invariant under the tour -/

section sinv

variable {σ τ : LS n D k}

/-- An empty visited node's parent (through `lpar`) is occupied: it is its coverer. -/
theorem SInv.parent_occ (h : SInv C σ) {c : Fin n} (hc : c ∈ σ.emp) {b : Fin D}
    (hb : σ.lpar c = some b) :
    ∃ q, σ.occ (C.G.nbr c b) ∧ (σ.sd (C.G.nbr c b)).cov = some q ∧
      C.G.nbr (C.G.nbr c b) q = c ∧ q.val < deg C (C.G.nbr c b) := by
  obtain ⟨x, q, hx, hcov, hn, -⟩ := h.covE c hc
  obtain ⟨hq, -, hl⟩ := h.cov x q hx hcov
  rw [hn, hb] at hl
  cases hl
  have : C.G.nbr c (C.G.rev x q) = x := by rw [← hn]; exact nbr_rev C.G hq
  rw [this]
  exact ⟨q, hx, hcov, hn, hq⟩

/-- **A tour cycle that settles nobody keeps the structural invariant.** -/
theorem SInv.frame (h : SInv C σ) (hhome : τ.home = σ.home) (hsd : τ.sd = (pre C σ).sd)
    (hemp : τ.emp = σ.emp) (hlpar : τ.lpar = σ.lpar) (hdep : τ.depP = false)
    (hmode : τ.mode ≠ .scan) (hhead : σ.vis τ.head) (hlcH : τ.lcH = σ.lcH)
    (hptr : PVo C τ.ptr) (hbase : τ.base = σ.base) (hcnt : τ.cnt = σ.cnt) : SInv C τ := by
  have ho := occ_of_home hhome
  have hv := vis_of hhome hemp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hhome]; exact h.inj
  · intro x hx; rw [ho] at hx; rw [hsd]; exact pre_eq_empty (h.sd0 x hx)
  · rw [hemp, ho]; exact h.empOcc
  · intro v hv'; rw [hemp] at hv'
    obtain ⟨x, q, hx, hc, hn, hs⟩ := h.covE v hv'
    refine ⟨x, q, by rw [ho]; exact hx, by rw [hsd, pre_cov]; exact hc, hn, ?_⟩
    rw [hsd, pre_stp, hc, hs]
    simp [hn, h.empOcc v hv']
  · intro x q hx hc
    rw [ho] at hx; rw [hsd, pre_cov] at hc
    rw [hemp, ho, hlpar]; exact h.cov x q hx hc
  · intro x q hx hc hn
    rw [ho] at hx hn; rw [hsd, pre_cov] at hc ⊢
    exact h.covF x q hx hc hn
  · rw [hv]; exact hhead
  · intro hd; rw [hdep] at hd; cases hd
  · intro hm; exact absurd hm hmode
  · intro x hx hf
    rw [ho] at hx
    have := (filled_pre_iff (C := C) (σ := σ) (τ := τ) (x := x) (by rw [hsd])).not.1 hf
    rw [hsd, pre_par, hlpar]; exact h.parS x hx this
  · obtain ⟨h1, h2, h3⟩ := h.rootOcc
    exact ⟨by rw [ho]; exact h1, by rw [hsd, pre_par]; exact h2, by rw [hlpar]; exact h3⟩
  · intro x; rw [hsd]; simpa using h.pv x
  · exact ⟨by rw [hlcH]; exact h.pvG.1, hptr⟩
  · rw [hbase]; exact h.baseLe
  · rw [hcnt]; exact h.cntLe

/-- **A tour cycle that fills the empty head keeps the structural invariant.** -/
theorem SInv.fill (h : SInv C σ) (a0 : Fin k) (ha0 : σ.home a0 = none)
    (hh : ¬ σ.occ σ.head)
    (hhome : τ.home = Function.update σ.home a0 (some σ.head))
    (hsd : τ.sd = Function.update (pre C σ).sd σ.head ({ stp := true } : SD D))
    (hemp : τ.emp = σ.emp.erase σ.head) (hlpar : τ.lpar = σ.lpar) (hdep : τ.depP = false)
    (hmode : τ.mode ≠ .scan) (hhead : σ.vis τ.head) (hlcH : τ.lcH = σ.lcH)
    (hptr : PVo C τ.ptr) (hbase : τ.base = σ.base) (hcnt : τ.cnt = σ.cnt) : SInv C τ := by
  have ho : ∀ v, τ.occ v ↔ σ.occ v ∨ v = σ.head := by
    intro v
    rw [occ_of_home (b := { σ with home := Function.update σ.home a0 (some σ.head) }) hhome]
    exact occ_update_of a0 ha0
  have hsdne : ∀ x, x ≠ σ.head → τ.sd x = (pre C σ).sd x := by
    intro x hx; rw [hsd, Function.update_of_ne hx]
  have hsdh : τ.sd σ.head = ({ stp := true } : SD D) := by rw [hsd]; simp
  have hocc_ne : ∀ x, σ.occ x → x ≠ σ.head := fun x hx hxe => hh (hxe ▸ hx)
  have hvis : ∀ v, σ.vis v → τ.vis v := by
    intro v hv
    rcases hv with hv | hv
    · exact Or.inl ((ho v).2 (Or.inl hv))
    · by_cases hvh : v = σ.head
      · exact Or.inl ((ho v).2 (Or.inr hvh))
      · exact Or.inr (by rw [hemp]; exact Finset.mem_erase.2 ⟨hvh, hv⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b v ha hb
    rw [hhome] at ha hb
    by_cases ha0' : a = a0
    · by_cases hb0 : b = a0
      · rw [ha0', hb0]
      · subst ha0'
        rw [Function.update_self] at ha
        rw [Function.update_of_ne hb0] at hb
        cases ha
        exact absurd ⟨b, hb⟩ hh
    · rw [Function.update_of_ne ha0'] at ha
      by_cases hb0 : b = a0
      · subst hb0
        rw [Function.update_self] at hb
        cases hb
        exact absurd ⟨a, ha⟩ hh
      · rw [Function.update_of_ne hb0] at hb
        exact h.inj a b v ha hb
  · intro x hx
    rw [ho] at hx
    simp only [not_or] at hx
    rw [hsdne x hx.2]; exact pre_eq_empty (h.sd0 x hx.1)
  · intro v hv hocc
    rw [hemp] at hv
    obtain ⟨hvh, hv⟩ := Finset.mem_erase.1 hv
    rcases (ho v).1 hocc with h1 | h1
    · exact h.empOcc v hv h1
    · exact hvh h1
  · intro v hv
    rw [hemp] at hv
    obtain ⟨hvh, hv⟩ := Finset.mem_erase.1 hv
    obtain ⟨x, q, hx, hc, hn, hs⟩ := h.covE v hv
    have hxh := hocc_ne x hx
    refine ⟨x, q, (ho x).2 (Or.inl hx), by rw [hsdne x hxh, pre_cov]; exact hc, hn, ?_⟩
    rw [hsdne x hxh, pre_stp, hc, hs]
    simp [hn, h.empOcc v hv]
  · intro x q hx hc
    by_cases hxh : x = σ.head
    · rw [hxh, hsdh] at hc; cases hc
    · rw [hsdne x hxh, pre_cov] at hc
      have hx' : σ.occ x := ((ho x).1 hx).resolve_right hxh
      obtain ⟨h1, h2, h3⟩ := h.cov x q hx' hc
      refine ⟨h1, ?_, by rw [hlpar]; exact h3⟩
      by_cases hnh : C.G.nbr x q = σ.head
      · exact Or.inr ((ho _).2 (Or.inr hnh))
      · rcases h2 with h2 | h2
        · exact Or.inl (by rw [hemp]; exact Finset.mem_erase.2 ⟨hnh, h2⟩)
        · exact Or.inr ((ho _).2 (Or.inl h2))
  · intro x q hx hc hn
    by_cases hxh : x = σ.head
    · rw [hxh, hsdh] at hc; cases hc
    · rw [hsdne x hxh, pre_cov] at hc
      have hx' : σ.occ x := ((ho x).1 hx).resolve_right hxh
      by_cases hnh : C.G.nbr x q = σ.head
      · rw [hnh, hsdh]
      · rw [hsdne _ hnh, pre_cov]
        exact h.covF x q hx' hc (((ho _).1 hn).resolve_right hnh)
  · exact hvis _ hhead
  · intro hd; rw [hdep] at hd; cases hd
  · intro hm; exact absurd hm hmode
  · intro x hx hf
    by_cases hxh : x = σ.head
    · exfalso; apply hf; rw [hxh]; unfold Filled; rw [hsdh]; exact ⟨rfl, rfl⟩
    · have hx' : σ.occ x := ((ho x).1 hx).resolve_right hxh
      have := (filled_pre_iff (C := C) (σ := σ) (τ := τ) (x := x) (hsdne x hxh)).not.1 hf
      rw [hsdne x hxh, pre_par, hlpar]; exact h.parS x hx' this
  · obtain ⟨h1, h2, h3⟩ := h.rootOcc
    refine ⟨(ho _).2 (Or.inl h1), ?_, by rw [hlpar]; exact h3⟩
    rw [hsdne _ (hocc_ne _ h1), pre_par]; exact h2
  · intro x
    by_cases hxh : x = σ.head
    · rw [hxh, hsdh]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> intro q hq <;> cases hq
    · rw [hsdne x hxh]; simpa using h.pv x
  · exact ⟨by rw [hlcH]; exact h.pvG.1, hptr⟩
  · rw [hbase]; exact h.baseLe
  · rw [hcnt]; exact h.cntLe

end sinv

/-! ## The tour cycles -/

section tour

variable {σ τ : LS n D k}

/-- If `τ` has the same `home` as `σ` and the node data of `pre C σ`, then `upPtr τ = upPtr σ`. -/
theorem upPtr_of_pre (hh : τ.home = σ.home) (hsd : τ.sd = (pre C σ).sd) :
    upPtr τ = upPtr σ := by
  funext c; unfold upPtr; rw [occ_of_home hh, hsd, pre_ps]

/-- If `τ` has the same `home` and `lpar` as `σ` and the node data of `pre C σ`, then `downPtr C τ = downPtr C σ`. -/
theorem downPtr_of_pre (hh : τ.home = σ.home) (hsd : τ.sd = (pre C σ).sd)
    (hl : τ.lpar = σ.lpar) : downPtr C τ = downPtr C σ := by
  funext c; unfold downPtr; rw [occ_of_home hh, hsd, hl]; simp only [pre_lc, pre_lcu]

/-- Under `TInv`, if the effective port `eff σ` is `some q`, then the walk index is positive, the move `ti - 1` is a backward move, `q` is a valid port of the head, and the neighbour of the head through `q` is the source of that move. -/
theorem TInv.eff_some (h : TInv C σ) {q : Fin D} (hq : eff σ = some q) :
    0 < σ.ti ∧ (σ.mvf (σ.ti - 1)).fwd = false ∧ q.val < deg C σ.head ∧
      C.G.nbr σ.head q = (σ.mvf (σ.ti - 1)).src := by
  obtain ⟨h1, h2⟩ := h.enc
  rw [hq] at h1 h2
  have hn : ¬ (σ.ti = 0 ∨ (σ.mvf (σ.ti - 1)).fwd = true) := fun hc => by
    have := h1.2 hc; cases this
  simp only [not_or, Bool.not_eq_true] at hn
  obtain ⟨hq1, hq2⟩ := h2 q rfl
  exact ⟨Nat.pos_of_ne_zero hn.1, hn.2, hq1, hq2⟩

/-- Under `TInv`, if `eff σ = none` and `ti > 0`, then the move `ti - 1` is a forward move. -/
theorem TInv.eff_none (h : TInv C σ) (hq : eff σ = none) (hti : 0 < σ.ti) :
    (σ.mvf (σ.ti - 1)).fwd = true := by
  obtain ⟨h1, -⟩ := h.enc
  rw [hq] at h1
  rcases h1.1 rfl with h | h
  · omega
  · exact h

/-- Under `TInv`, if `ti > 0`, the destination of the move `ti - 1` is the head. -/
theorem TInv.head_eq (h : TInv C σ) (hti : 0 < σ.ti) : (σ.mvf (σ.ti - 1)).dst = σ.head := by
  have := h.pos
  unfold wpos at this
  rw [if_neg (by omega)] at this
  exact this

/-- **Going down** reverses the backward move `ti - 1`. -/
theorem TInv.down (h : TInv C σ) {q : Fin D} (hq : eff σ = some q) :
    TInv C (doDown C σ q) := by
  obtain ⟨hti, hbwd, hql, hqn⟩ := h.eff_some hq
  have hi : σ.ti - 1 < σ.ti := by omega
  obtain ⟨⟨b, hb, hbl, hbn⟩, hvs, hencd⟩ := h.walk.bwdF (σ.ti - 1) hi hbwd
  have hsrc := h.walk.src (σ.ti - 1) hi
  have hdst := h.head_eq hti
  have hmode : (doDown C σ q).mode = .tdown := rfl
  have heff : eff (doDown C σ q) = downPtr C σ (C.G.nbr σ.head q) := by
    have e1 : eff (doDown C σ q) = if σ.occ (C.G.nbr σ.head q) then
        (σ.sd (C.G.nbr σ.head q)).lc
        else (if σ.occ σ.head ∧ (σ.sd σ.head).cov = some q then (σ.sd σ.head).lcu else none) := by
      unfold eff; rw [hmode, if_pos rfl]; rfl
    rw [e1]
    unfold downPtr
    by_cases hc : σ.occ (C.G.nbr σ.head q)
    · rw [if_pos hc, if_pos hc]
    · rw [if_neg hc, if_neg hc]
      rw [hqn] at hc ⊢
      rw [hb]
      dsimp only
      rw [hbn, hdst]
      have hce : (σ.mvf (σ.ti - 1)).src ∈ σ.emp := hvs.resolve_left hc
      obtain ⟨q', ho, hcv, hn', hq'⟩ := h.s.parent_occ hce hb
      rw [hbn, hdst] at ho hcv hn' hq'
      have : q' = q := port_inj C.G hq' hql (by rw [hn', hqn])
      subst this
      rw [if_pos ⟨ho, hcv⟩]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine h.s.frame rfl rfl rfl rfl rfl (by rw [hmode]; decide) ?_ rfl ?_ rfl rfl
    · show σ.vis (C.G.nbr σ.head q); rw [hqn]; exact hvs
    · show PVo C (if σ.occ σ.head ∧ (σ.sd σ.head).cov = some q then (σ.sd σ.head).lcu else none)
      split_ifs
      · exact (h.s.pv _).2.2.2.2
      · intro q hq; cases hq
  · rw [hmode]; decide
  · rw [occN_of_home (a := doDown C σ q) (b := σ) rfl, F_of_home (a := doDown C σ q) (b := σ) rfl]
    exact h.card
  · rw [F_of_home (a := doDown C σ q) (b := σ) rfl]; exact h.Femp
  · show σ.ti - 1 ≤ 2 * k; have := h.tiLe; omega
  · show WInv C (doDown C σ q) (σ.ti - 1)
    refine (h.walk.mono (by omega)).congr rfl rfl ?_ ?_ ?_
    · intro v hv; rw [vis_of (a := doDown C σ q) (b := σ) rfl rfl]; exact hv
    · intro j _ _; rw [upPtr_of_pre (C := C) (τ := doDown C σ q) (σ := σ) rfl rfl]
    · intro j _ _; rw [downPtr_of_pre (C := C) (τ := doDown C σ q) (σ := σ) rfl rfl rfl]
  · show wpos C (doDown C σ q) (σ.ti - 1) = C.G.nbr σ.head q
    rw [wpos_congr (C := C) (σ' := doDown C σ q) (σ := σ) rfl, ← hsrc, hqn]
  · show Enc C (doDown C σ q) (eff (doDown C σ q)) (σ.ti - 1) (C.G.nbr σ.head q)
    rw [heff, Enc_congr (C := C) (σ' := doDown C σ q) (σ := σ) rfl, hqn]
    exact hencd
  · intro v hv
    obtain ⟨j, hj, hf, hd⟩ := h.empMv v hv
    refine ⟨j, ?_, hf, hd⟩
    show j < σ.ti - 1
    have : j ≠ σ.ti - 1 := fun e => by rw [e, hbwd] at hf; cases hf
    omega
  · intro v hv hfl j hj hf
    have hv' : σ.occ v := by rwa [occ_of_home (a := doDown C σ q) (b := σ) rfl] at hv
    have hfl' : Filled σ v := (filled_pre_iff (C := C) (τ := doDown C σ q) rfl).1 hfl
    exact h.fillMv v hv' hfl' j (by change j < σ.ti - 1 at hj; omega) hf


/-- **Going up**, the common part: the cycle reverses the forward move `ti - 1` into the
head. -/
theorem TInv.up_core (h : TInv C σ) (hti : 0 < σ.ti) (hfw : (σ.mvf (σ.ti - 1)).fwd = true)
    (hs : SInv C τ) (hmode : τ.mode = .tup) (hmvf : τ.mvf = σ.mvf) (hlpar : τ.lpar = σ.lpar)
    (htiE : τ.ti = σ.ti - 1) (hhead : τ.head = (σ.mvf (σ.ti - 1)).src)
    (hptr : τ.ptr = upPtr σ σ.head)
    (hocc : ∀ v, v ≠ σ.head → (τ.occ v ↔ σ.occ v))
    (hsd : ∀ v, v ≠ σ.head → τ.sd v = (pre C σ).sd v)
    (hsdh : σ.occ σ.head → τ.sd σ.head = (pre C σ).sd σ.head)
    (hvis : ∀ v, σ.vis v → τ.vis v)
    (hemp : ∀ v ∈ τ.emp, v ∈ σ.emp ∧ v ≠ σ.head)
    (hcard : occN τ + τ.F = k) (hFemp : τ.F = τ.emp.card) : TInv C τ := by
  have hi : σ.ti - 1 < σ.ti := by omega
  have hdst := h.head_eq hti
  obtain ⟨-, -, hencu⟩ := h.walk.fwdF (σ.ti - 1) hi hfw
  have hsrc := h.walk.src (σ.ti - 1) hi
  have hne : ∀ j < σ.ti - 1, (σ.mvf j).fwd = true → (σ.mvf j).dst ≠ σ.head := by
    intro j hj hf he
    have := h.walk.fwdInj j (σ.ti - 1) (by omega) hi hf hfw (by rw [he, hdst])
    omega
  refine ⟨hs, by rw [hmode]; decide, hcard, hFemp, by rw [htiE]; have := h.tiLe; omega,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [htiE]
    refine (h.walk.mono (by omega)).congr hmvf hlpar hvis ?_ ?_
    · intro j hj hf
      have hn := hne j hj hf
      unfold upPtr
      rw [propext (hocc _ hn), hsd _ hn, pre_ps]
    · intro j hj hf
      obtain ⟨j', hj', hf', hd'⟩ := h.walk.bwdPrev j (by omega) hf
      have hn : (σ.mvf j).src ≠ σ.head := by rw [← hd']; exact hne j' (by omega) hf'
      obtain ⟨-, hvc, -⟩ := h.walk.bwdF j (by omega) hf
      unfold downPtr
      rw [propext (hocc _ hn), hlpar]
      by_cases hc : σ.occ (σ.mvf j).src
      · rw [if_pos hc, if_pos hc, hsd _ hn, pre_lc]
      · rw [if_neg hc, if_neg hc]
        rcases hb : σ.lpar (σ.mvf j).src with _ | b
        · rfl
        · dsimp only
          obtain ⟨q', ho, -, -, -⟩ := h.s.parent_occ (hvc.resolve_left hc) hb
          by_cases hx : C.G.nbr (σ.mvf j).src b = σ.head
          · rw [hx] at ho ⊢; rw [hsdh ho, pre_lcu]
          · rw [hsd _ hx, pre_lcu]
  · rw [htiE, wpos_congr hmvf, hhead]; exact hsrc.symm
  · have : eff τ = upPtr σ σ.head := by
      unfold eff; rw [hmode, if_neg (by decide), hptr]
    rw [this, htiE, hhead, Enc_congr hmvf, ← hdst]; exact hencu
  · intro v hv
    obtain ⟨hv1, hv2⟩ := hemp v hv
    obtain ⟨j, hj, hf, hd⟩ := h.empMv v hv1
    refine ⟨j, ?_, by rw [hmvf]; exact hf, by rw [hmvf]; exact hd⟩
    rw [htiE]
    have : j ≠ σ.ti - 1 := fun e => by rw [e, hdst] at hd; exact hv2 hd.symm
    omega
  · intro v hv hfl j hj hf
    rw [hmvf] at hf ⊢
    rw [htiE] at hj
    by_cases hvh : v = σ.head
    · rw [hvh]; exact hne j hj hf
    · have hv' := (hocc v hvh).1 hv
      have hfl' : Filled σ v := (filled_pre_iff (hsd v hvh)).1 hfl
      exact h.fillMv v hv' hfl' j (by omega) hf

/-- With `ti > 0` and `eff = none`, the parent port of the head is known. -/
theorem TInv.upPort_pos (h : TInv C σ) (hq : eff σ = none) (hti : 0 < σ.ti) :
    (σ.mvf (σ.ti - 1)).fwd = true ∧ ∃ b, upPort σ = some b ∧
      C.G.nbr σ.head b = (σ.mvf (σ.ti - 1)).src := by
  have hfw := h.eff_none hq hti
  have hi : σ.ti - 1 < σ.ti := by omega
  have hdst := h.head_eq hti
  obtain ⟨⟨b, hb, -, hbn⟩, -, -⟩ := h.walk.fwdF (σ.ti - 1) hi hfw
  rw [hdst] at hb hbn
  refine ⟨hfw, b, ?_, hbn⟩
  unfold upPort
  by_cases ho : σ.occ σ.head
  · rw [if_pos ho, h.s.parS _ ho (fun hf => h.fillMv _ ho hf (σ.ti - 1) hi hfw hdst), hb]
  · rw [if_neg ho, hb]

/-- If `σ` does not fill, `doUp C σ` keeps the `home` assignment. -/
theorem doUp_home_of (hnf : ¬ Fills σ) : (doUp C σ).home = σ.home := by
  show (if Fills σ then _ else σ.home) = σ.home; rw [if_neg hnf]

/-- If `σ` does not fill, the node data after `doUp C σ` is that of `pre C σ`. -/
theorem doUp_sd_of (hnf : ¬ Fills σ) : (doUp C σ).sd = (pre C σ).sd := by
  show (if Fills σ then _ else (pre C σ).sd) = _; rw [if_neg hnf]

/-- If `σ` does not fill, `doUp C σ` keeps the set `emp` of empty visited nodes. -/
theorem doUp_emp_of (hnf : ¬ Fills σ) : (doUp C σ).emp = σ.emp := by
  show (if Fills σ then _ else σ.emp) = σ.emp; rw [if_neg hnf]

/-- A head that is not filled is occupied. -/
theorem TInv.occ_of_not_fills (h : TInv C σ) (hnf : ¬ Fills σ) : σ.occ σ.head := by
  by_contra ho
  apply hnf
  refine ⟨ho, Finset.card_pos.1 ?_⟩
  have hm : σ.head ∈ σ.emp := h.s.headVis.resolve_left ho
  have := Finset.card_pos.2 ⟨_, hm⟩
  change 0 < σ.F
  rw [h.Femp]; exact this

/-- **Going up.** -/
theorem TInv.up (h : TInv C σ) (hq : eff σ = none) : TInv C (doUp C σ) := by
  by_cases hti : σ.ti = 0
  · have hroot : σ.head = C.root := by
      have := h.pos; rw [hti] at this; unfold wpos at this; simpa using this.symm
    have hocch : σ.occ σ.head := hroot ▸ h.s.rootOcc.1
    have hup : upPort σ = none := by
      unfold upPort; rw [if_pos hocch, hroot]; exact h.s.rootOcc.2.1
    have hnf : ¬ Fills σ := fun hf => hf.1 hocch
    have hhome := doUp_home_of (C := C) hnf
    have hsd := doUp_sd_of (C := C) hnf
    have hemp := doUp_emp_of (C := C) hnf
    have hhead : (doUp C σ).head = σ.head := by
      show (match upPort σ with | some b => C.G.nbr σ.head b | none => σ.head) = _; rw [hup]
    have hmode : (doUp C σ).mode = σ.mode := by
      show (match upPort σ with | some _ => Mode.tup | none => σ.mode) = _; rw [hup]
    have hptr : (doUp C σ).ptr = σ.ptr := by
      show (match upPort σ with
        | some _ => if σ.occ σ.head then (σ.sd σ.head).ps else none
        | none => σ.ptr) = _
      rw [hup]
    have hti' : (doUp C σ).ti = σ.ti := by
      show (match upPort σ with | some _ => σ.ti - 1 | none => σ.ti) = _; rw [hup]
    have hfill : ∀ v, Filled (doUp C σ) v ↔ Filled σ v :=
      fun v => filled_pre_iff (by rw [hsd])
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine h.s.frame hhome hsd hemp rfl rfl (by rw [hmode]; exact h.mode)
        (by rw [hhead]; exact h.s.headVis) rfl (by rw [hptr]; exact h.s.pvG.2) rfl rfl
    · rw [hmode]; exact h.mode
    · rw [occN_of_home hhome, F_of_home hhome]; exact h.card
    · rw [F_of_home hhome, hemp]; exact h.Femp
    · rw [hti']; exact h.tiLe
    · rw [hti']
      refine h.walk.congr rfl rfl (fun v hv => by rw [vis_of hhome hemp]; exact hv) ?_ ?_
      · intro j _ _; rw [upPtr_of_pre hhome hsd]
      · intro j _ _; rw [downPtr_of_pre hhome hsd rfl]
    · rw [hti', wpos_congr (C := C) (σ' := doUp C σ) (σ := σ) rfl, hhead]; exact h.pos
    · have : eff (doUp C σ) = eff σ := by
        unfold eff; rw [hmode, hhead, hptr, occ_of_home hhome, hsd]; simp only [pre_lc]
      rw [this, hti', hhead, Enc_congr (C := C) (σ' := doUp C σ) (σ := σ) rfl]; exact h.enc
    · rw [hemp, hti']; exact h.empMv
    · intro v hv hfl j hj hf
      rw [occ_of_home hhome] at hv; rw [hti'] at hj
      exact h.fillMv v hv ((hfill v).1 hfl) j hj hf
  · have hti0 : 0 < σ.ti := Nat.pos_of_ne_zero hti
    obtain ⟨hfw, b, hup, hbn⟩ := h.upPort_pos hq hti0
    have hi : σ.ti - 1 < σ.ti := by omega
    have hmode : (doUp C σ).mode = .tup := by
      show (match upPort σ with | some _ => Mode.tup | none => σ.mode) = _; rw [hup]
    have hhead : (doUp C σ).head = (σ.mvf (σ.ti - 1)).src := by
      show (match upPort σ with | some b => C.G.nbr σ.head b | none => σ.head) = _; rw [hup]
      exact hbn
    have hptr : (doUp C σ).ptr = upPtr σ σ.head := by
      show (match upPort σ with
        | some _ => if σ.occ σ.head then (σ.sd σ.head).ps else none
        | none => σ.ptr) = _
      rw [hup]; rfl
    have hti' : (doUp C σ).ti = σ.ti - 1 := by
      show (match upPort σ with | some _ => σ.ti - 1 | none => σ.ti) = _; rw [hup]
    have hvisH : σ.vis (doUp C σ).head := by rw [hhead, h.walk.src _ hi]; exact h.walk.visW _ hi.le
    have hptrV : PVo C (doUp C σ).ptr := by
      rw [hptr]; unfold upPtr; split_ifs
      · exact (h.s.pv _).2.1
      · intro q hq; cases hq
    by_cases hf : Fills σ
    · obtain ⟨a0, hmf⟩ := minFree_some (C := C) (σ := σ) (Finset.card_pos.2 hf.2)
      have ha0 := (minFree_spec hmf).1
      have hhome : (doUp C σ).home = Function.update σ.home a0 (some σ.head) := by
        show (if Fills σ then (match minFree C σ with
          | some a0 => Function.update σ.home a0 (some σ.head)
          | none => σ.home) else σ.home) = _
        rw [if_pos hf, hmf]
      have hsd : (doUp C σ).sd = Function.update (pre C σ).sd σ.head ({ stp := true } : SD D) := by
        show (if Fills σ then _ else (pre C σ).sd) = _; rw [if_pos hf]
      have hemp : (doUp C σ).emp = σ.emp.erase σ.head := by
        show (if Fills σ then σ.emp.erase σ.head else σ.emp) = _; rw [if_pos hf]
      have hs : SInv C (doUp C σ) := h.s.fill a0 ha0 hf.1 hhome hsd hemp rfl rfl
        (by rw [hmode]; decide) hvisH rfl hptrV rfl rfl
      have ho : ∀ v, (doUp C σ).occ v ↔ σ.occ v ∨ v = σ.head := by
        intro v
        rw [occ_of_home (b := { σ with home := Function.update σ.home a0 (some σ.head) }) hhome]
        exact occ_update_of a0 ha0
      have hm : σ.head ∈ σ.emp := h.s.headVis.resolve_left hf.1
      refine h.up_core hti0 hfw hs hmode rfl rfl hti' hhead hptr ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro v hv; rw [ho v]; simp [hv]
      · intro v hv; rw [hsd, Function.update_of_ne hv]
      · intro ho'; exact absurd ho' hf.1
      · intro v hv
        rcases hv with hv | hv
        · exact Or.inl ((ho v).2 (Or.inl hv))
        · by_cases hvh : v = σ.head
          · exact Or.inl ((ho v).2 (Or.inr hvh))
          · exact Or.inr (by rw [hemp]; exact Finset.mem_erase.2 ⟨hvh, hv⟩)
      · intro v hv; rw [hemp] at hv
        exact ⟨Finset.mem_of_mem_erase hv, Finset.ne_of_mem_erase hv⟩
      · rw [occN_of_home (b := { σ with home := Function.update σ.home a0 (some σ.head) }) hhome,
          F_of_home (b := { σ with home := Function.update σ.home a0 (some σ.head) }) hhome,
          occN_update a0 ha0 hf.1]
        have := F_update (σ := σ) a0 ha0 σ.head
        have := h.card
        omega
      · rw [F_of_home (b := { σ with home := Function.update σ.home a0 (some σ.head) }) hhome,
          hemp, Finset.card_erase_of_mem hm]
        have := F_update (σ := σ) a0 ha0 σ.head
        have := h.Femp
        omega
    · have hocch := h.occ_of_not_fills hf
      have hhome := doUp_home_of (C := C) hf
      have hsd := doUp_sd_of (C := C) hf
      have hemp := doUp_emp_of (C := C) hf
      have hs : SInv C (doUp C σ) := h.s.frame hhome hsd hemp rfl rfl (by rw [hmode]; decide)
        hvisH rfl hptrV rfl rfl
      refine h.up_core hti0 hfw hs hmode rfl rfl hti' hhead hptr ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · intro v _; rw [occ_of_home hhome]
      · intro v _; rw [hsd]
      · intro _; rw [hsd]
      · intro v hv; rw [vis_of hhome hemp]; exact hv
      · intro v hv; rw [hemp] at hv
        exact ⟨hv, fun e => h.s.empOcc v hv (e ▸ hocch)⟩
      · rw [occN_of_home hhome, F_of_home hhome]; exact h.card
      · rw [F_of_home hhome, hemp]; exact h.Femp

/-! ## The results -/

/-- **A tour cycle keeps the tour invariant.** -/
theorem TInv.step (h : TInv C σ) : TInv C (CoverAbs.step C σ) := by
  rw [step_tour h.mode]
  unfold stepTour
  rcases hq : eff σ with _ | q
  · exact h.up hq
  · exact h.down hq

/-- **While `ti > 0`, every tour cycle retraces one move.** -/
theorem TInv.ti_step (h : TInv C σ) (hti : 0 < σ.ti) : (CoverAbs.step C σ).ti = σ.ti - 1 := by
  rw [step_tour h.mode]
  unfold stepTour
  rcases hq : eff σ with _ | q
  · obtain ⟨-, b, hup, -⟩ := h.upPort_pos hq hti
    show (match upPort σ with | some _ => σ.ti - 1 | none => σ.ti) = _; rw [hup]
  · rfl

/-- **At the end of the walk every agent is settled.** -/
theorem TInv.F_zero (h : TInv C σ) (h0 : σ.ti = 0) : σ.F = 0 := by
  rw [h.Femp, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v hv
  obtain ⟨i, hi, -⟩ := h.empMv v hv
  omega

/-- With no free agent, a tour cycle settles nobody and only stops coverers. -/
theorem TInv.step_of_F0 (h : TInv C σ) (hF : σ.F = 0) :
    (CoverAbs.step C σ).home = σ.home ∧ (CoverAbs.step C σ).sd = (pre C σ).sd := by
  have hnf : ¬ Fills σ := fun hf => by
    have := Finset.card_pos.2 hf.2; change 0 < σ.F at this; omega
  rw [step_tour h.mode]
  unfold stepTour
  rcases hq : eff σ with _ | q
  · exact ⟨doUp_home_of hnf, doUp_sd_of hnf⟩
  · exact ⟨rfl, rfl⟩

/-- **One more cycle stops every coverer.** -/
theorem TInv.final_of (h : TInv C σ) (hF : σ.F = 0) : Final C (CoverAbs.step C σ) := by
  obtain ⟨hhome, hsd⟩ := h.step_of_F0 hF
  have hemp : σ.emp = ∅ := by
    rw [← Finset.card_eq_zero, ← h.Femp, hF]
  refine ⟨h.step, by rw [F_of_home hhome, hF], ?_⟩
  intro x hx hc
  rw [occ_of_home hhome] at hx
  rw [hsd, pre_cov] at hc
  rw [hsd, pre_stp]
  rcases hcv : (σ.sd x).cov with _ | q
  · exact absurd hcv hc
  · obtain ⟨-, h2, -⟩ := h.s.cov x q hx hcv
    have : σ.occ (C.G.nbr x q) := h2.resolve_left (by rw [hemp]; simp)
    simp [this]

/-- **The final state is stable.** -/
theorem Final.step (h : Final C σ) : Final C (CoverAbs.step C σ) ∧ (CoverAbs.step C σ).home = σ.home := by
  obtain ⟨hhome, hsd⟩ := h.t.step_of_F0 h.F0
  refine ⟨⟨h.t.step, by rw [F_of_home hhome, h.F0], ?_⟩, hhome⟩
  intro x hx hc
  rw [occ_of_home hhome] at hx
  rw [hsd, pre_cov] at hc
  rw [hsd, pre_stp, h.stp x hx hc]
  rfl

/-- The tour retraces the walk, one move a cycle. -/
theorem TInv.iter (h : TInv C σ) :
    ∀ m ≤ σ.ti, TInv C ((CoverAbs.step C)^[m] σ) ∧ ((CoverAbs.step C)^[m] σ).ti = σ.ti - m := by
  intro m
  induction m with
  | zero => intro _; exact ⟨h, by simp⟩
  | succ m ih =>
    intro hm
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    refine ⟨h1.step, ?_⟩
    rw [h1.ti_step (by omega), h2]
    omega

/-- **The tour ends in the final state within `ti + 1` cycles, and stays there.** -/
theorem TInv.reach (h : TInv C σ) :
    ∀ j, σ.ti + 1 ≤ j → Final C ((CoverAbs.step C)^[j] σ) ∧
      ((CoverAbs.step C)^[j] σ).home = ((CoverAbs.step C)^[σ.ti + 1] σ).home := by
  obtain ⟨h1, h2⟩ := h.iter σ.ti le_rfl
  have hF := h1.final_of (h1.F_zero (by rw [h2]; simp))
  rw [← Function.iterate_succ_apply' (CoverAbs.step C)] at hF
  have key : ∀ d, Final C ((CoverAbs.step C)^[σ.ti + 1 + d] σ) ∧
      ((CoverAbs.step C)^[σ.ti + 1 + d] σ).home = ((CoverAbs.step C)^[σ.ti + 1] σ).home := by
    intro d
    induction d with
    | zero => exact ⟨hF, rfl⟩
    | succ d ih =>
      rw [← Nat.add_assoc, Function.iterate_succ_apply']
      obtain ⟨h3, h4⟩ := ih.1.step
      exact ⟨h3, h4.trans ih.2⟩
  intro j hj
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  exact key d

end tour

end MobilityMatters.Survey.Dispersion.CoverAbs

module

public import MobilityMatters.Techniques.GraphDFS.CoverDFSSim7

@[expose] public section

/-!
# The covering DFS, simulation (8): the round `≡ 3` is the abstract step, case by case
-/

namespace MobilityMatters.Survey.Dispersion.CoverSim

open Classical
open MobilityMatters.Graphs.AgentsRound
open MobilityMatters.Survey.Dispersion.CoverDFS
open MobilityMatters.Survey.Dispersion.CoverAbs

variable {n D k : ℕ}

section r3
variable (C : Ctx n D k) (σ : LS n D k)

/-- The free record `grp0` built from the mode, base, count, `lcH` and `ptr` of a state `τ`, with `dep` value `d`, is `grpRec τ 0` with its `dep` field set to `d`. Holds by `rfl`. -/
theorem grp0_eq (τ : LS n D k) (d : Option (Option ℕ)) :
    grp0 (modeCode τ.mode) τ.base τ.cnt (oN τ.lcH) (oN τ.ptr) d = { grpRec τ 0 with dep := d } :=
  rfl

/-- What the round `≡ 3` must produce for a settled agent. -/
theorem settled_goal (hI : SInv C σ) {i : Fin k} {x : Fin n} (hh : σ.home i = some x)
    (hsd : { (step C σ).sd x with
        lcu := if (step C σ).depP = true ∧ x = (step C σ).head then none
          else ((step C σ).sd x).lcu } =
      (match (if x = σ.head ∧ 0 < σ.F ∧ σ.mode = .scan then CoverAbs.minU C σ else none) with
        | some q => sdFwd ((pre C σ).sd x) q
        | none => (pre C σ).sd x)) :
    moveTo C.G (posR C σ 3 i) (toAct D (out C (posR C σ 3) (recR C σ 3) i).2) =
      posR C (step C σ) 0 i ∧
    (out C (posR C σ 3) (recR C σ 3) i).1 = recR C (step C σ) 0 i := by
  obtain ⟨h1, h2⟩ := out_set C σ hI hh
  have hh' := step_home_some C σ hh
  rw [h1, h2, posR3_set C σ hh, posR_set C _ hh', recR_set C _ hh']
  simp only [↓reduceIte, Nat.reduceEqDiff, OfNat.ofNat_ne_zero]
  refine ⟨rfl, ?_⟩
  have e1 := congrArg SD.par hsd
  have e2 := congrArg SD.ps hsd
  have e3 := congrArg SD.lc hsd
  have e4 := congrArg SD.cov hsd
  have e5 := congrArg SD.lcu hsd
  have e6 := congrArg SD.stp hsd
  simp only at e1 e2 e3 e4 e5 e6
  simp only [setRec, recOf, e1, e2, e3, e4, e5, e6]
  rfl

/-- The node of the coverer of an empty head is the end of its parent port. -/
theorem coverer_of_empty_head (hI : SInv C σ) (ho : ¬ σ.occ σ.head) {b : Fin D}
    (hb : σ.lpar σ.head = some b) :
    ∃ q, σ.occ (C.G.nbr σ.head b) ∧ (σ.sd (C.G.nbr σ.head b)).cov = some q ∧
      C.G.nbr (C.G.nbr σ.head b) q = σ.head := by
  have hemp : σ.head ∈ σ.emp := by
    rcases hI.headVis with h | h
    · exact absurd h ho
    · exact h
  obtain ⟨x, q, hx, hq, hw, -⟩ := hI.covE _ hemp
  obtain ⟨hql, -, hl⟩ := hI.cov x q hx hq
  rw [hw, hb] at hl
  have hbe : b = C.G.rev x q := Option.some.inj hl
  have : C.G.nbr σ.head b = x := by rw [hbe, ← hw]; exact nbr_rev C.G hql
  rw [this]
  exact ⟨q, hx, hq, hw⟩

/-! ## The fields of the steps -/

section fields
variable {C σ}

/-- After a forward move `doFwd` through port `q`, the home map is unchanged if `First σ` holds (the head is occupied and its `cov` is `none`; the reached node is then left empty). If `First σ` fails, the free agent `a0` of smallest label settles at the node reached through `q`; if there is no free agent, the home map is unchanged. -/
@[simp] theorem doFwd_home (q : Fin D) : (doFwd C σ q).home = if First σ then σ.home else
    (match minFree C σ with
      | some a0 => Function.update σ.home a0 (some (C.G.nbr σ.head q))
      | none => σ.home) := rfl
/-- The node data after `doFwd` through `q`: the head's record is advanced by `sdFwd` when the head is occupied, and unless `First σ` the reached node gets a fresh record with parent port the reverse of `q` and `ps := σ.lcH`. -/
theorem doFwd_sd (q : Fin D) : (doFwd C σ q).sd =
    let sdH : Fin n → SD D := if σ.occ σ.head then
      Function.update (pre C σ).sd σ.head (sdFwd ((pre C σ).sd σ.head) q) else (pre C σ).sd
    if First σ then sdH else
      Function.update sdH (C.G.nbr σ.head q) { par := some (C.G.rev σ.head q), ps := σ.lcH } := rfl
/-- After `doFwd` through `q`, the head is the neighbour of the old head through port `q`. -/
@[simp] theorem doFwd_head (q : Fin D) : (doFwd C σ q).head = C.G.nbr σ.head q := rfl
/-- After a forward move `doFwd` through any port `q`, the mode is `.tdown` when `σ.F = σ.cnt + 1` and `.scan` otherwise. Unconditional, by `rfl`. -/
@[simp] theorem doFwd_mode (q : Fin D) :
    (doFwd C σ q).mode = if σ.F = σ.cnt + 1 then .tdown else .scan := rfl
/-- After `doFwd`, the scan base is reset to `0`. -/
@[simp] theorem doFwd_base (q : Fin D) : (doFwd C σ q).base = 0 := rfl
/-- After a forward move `doFwd` through any port `q`, the count is `σ.cnt + 1` when `First σ` holds and `σ.cnt` otherwise. Unconditional, by `rfl`. -/
@[simp] theorem doFwd_cnt (q : Fin D) :
    (doFwd C σ q).cnt = if First σ then σ.cnt + 1 else σ.cnt := rfl
/-- After `doFwd`, the port field `lcH` is `none`. -/
@[simp] theorem doFwd_lcH (q : Fin D) : (doFwd C σ q).lcH = none := rfl
/-- After a forward move `doFwd` through any port `q`, the pointer field `ptr` is `none`. Unconditional, by `rfl`. -/
@[simp] theorem doFwd_ptr (q : Fin D) : (doFwd C σ q).ptr = none := rfl
/-- After a forward move `doFwd` through any port `q`, the flag `depP` is `false`. Unconditional, by `rfl`. -/
@[simp] theorem doFwd_depP (q : Fin D) : (doFwd C σ q).depP = false := rfl

/-- A backward move `doBwd` through port `b` leaves the home map unchanged. -/
@[simp] theorem doBwd_home (b : Fin D) : (doBwd C σ b).home = σ.home := rfl
/-- The node data after a backward move `doBwd` through port `b`: if the head is occupied, it is `(pre C σ).sd`; otherwise it is `(pre C σ).sd` updated at the neighbour of the head through `b`, with only the `lcu` field replaced by `σ.lcH`. Unconditional, by `rfl`. -/
theorem doBwd_sd (b : Fin D) : (doBwd C σ b).sd = if σ.occ σ.head then (pre C σ).sd else
    Function.update (pre C σ).sd (C.G.nbr σ.head b)
      { (pre C σ).sd (C.G.nbr σ.head b) with lcu := σ.lcH } := rfl
/-- After `doBwd` through `b`, the head is the neighbour of the old head through port `b`. -/
@[simp] theorem doBwd_head (b : Fin D) : (doBwd C σ b).head = C.G.nbr σ.head b := rfl
/-- A backward move `doBwd` through any port `b` leaves the mode unchanged. Unconditional, by `rfl`. -/
@[simp] theorem doBwd_mode (b : Fin D) : (doBwd C σ b).mode = σ.mode := rfl
/-- After a backward move `doBwd` through port `b`, the scan base is `(C.G.rev σ.head b).val + 1`, i.e. one past the reverse of `b` at the old head. Unconditional, by `rfl`. -/
@[simp] theorem doBwd_base (b : Fin D) : (doBwd C σ b).base = (C.G.rev σ.head b).val + 1 := rfl
/-- A backward move `doBwd` through any port `b` leaves the count unchanged. Unconditional, by `rfl`. -/
@[simp] theorem doBwd_cnt (b : Fin D) : (doBwd C σ b).cnt = σ.cnt := rfl
/-- After a backward move `doBwd` through port `b`, the port field `lcH` is `some (C.G.rev σ.head b)`, the reverse of `b` at the old head. Unconditional, by `rfl`. -/
@[simp] theorem doBwd_lcH (b : Fin D) : (doBwd C σ b).lcH = some (C.G.rev σ.head b) := rfl
/-- A backward move `doBwd` through any port `b` leaves the pointer field `ptr` unchanged. Unconditional, by `rfl`. -/
@[simp] theorem doBwd_ptr (b : Fin D) : (doBwd C σ b).ptr = σ.ptr := rfl
/-- After a backward move `doBwd` through any port `b`, the flag `depP` is `decide (¬ σ.occ σ.head)`: `true` exactly when the old head is unoccupied, and `false` when it is occupied. Unconditional, by `rfl`. -/
@[simp] theorem doBwd_depP (b : Fin D) : (doBwd C σ b).depP = decide (¬ σ.occ σ.head) := rfl

/-- The scan-continuation step `doCont` leaves the home map unchanged. -/
@[simp] theorem doCont_home : (doCont C σ).home = σ.home := rfl
/-- The scan-continuation step `doCont` leaves the node data as `(pre C σ).sd`, the data after the stops. Unconditional, by `rfl`. -/
@[simp] theorem doCont_sd : (doCont C σ).sd = (pre C σ).sd := rfl
/-- The scan-continuation step `doCont` leaves the head unchanged. Unconditional, by `rfl`. -/
@[simp] theorem doCont_head : (doCont C σ).head = σ.head := rfl
/-- The scan-continuation step `doCont` leaves the mode unchanged. Unconditional, by `rfl`. -/
@[simp] theorem doCont_mode : (doCont C σ).mode = σ.mode := rfl
/-- The scan-continuation step `doCont` advances the scan base by `σ.W`, from `σ.base` to `σ.base + σ.W`. Unconditional, by `rfl`. -/
@[simp] theorem doCont_base : (doCont C σ).base = σ.base + σ.W := rfl
/-- The scan-continuation step `doCont` leaves the count unchanged. Unconditional, by `rfl`. -/
@[simp] theorem doCont_cnt : (doCont C σ).cnt = σ.cnt := rfl
/-- The scan-continuation step `doCont` leaves the port field `lcH` unchanged. Unconditional, by `rfl`. -/
@[simp] theorem doCont_lcH : (doCont C σ).lcH = σ.lcH := rfl
/-- The scan-continuation step `doCont` leaves the pointer field `ptr` unchanged. Unconditional, by `rfl`. -/
@[simp] theorem doCont_ptr : (doCont C σ).ptr = σ.ptr := rfl
/-- After the scan-continuation step `doCont`, the flag `depP` is `false`. Unconditional, by `rfl`. -/
@[simp] theorem doCont_depP : (doCont C σ).depP = false := rfl

/-- A downward tour step `doDown` through `q` leaves the home map unchanged. -/
@[simp] theorem doDown_home (q : Fin D) : (doDown C σ q).home = σ.home := rfl
/-- The node data after a downward tour step `doDown` through `q` is `(pre C σ).sd`, the data after the stops. Unconditional, by `rfl`. -/
@[simp] theorem doDown_sd (q : Fin D) : (doDown C σ q).sd = (pre C σ).sd := rfl
/-- After a downward tour step `doDown` through port `q`, the head is the neighbour of the old head through port `q`. -/
@[simp] theorem doDown_head (q : Fin D) : (doDown C σ q).head = C.G.nbr σ.head q := rfl
/-- After a downward tour step `doDown` through any port `q`, the mode is `.tdown`. Unconditional, by `rfl`. -/
@[simp] theorem doDown_mode (q : Fin D) : (doDown C σ q).mode = .tdown := rfl
/-- A downward tour step `doDown` through any port `q` leaves the scan base unchanged. Unconditional, by `rfl`. -/
@[simp] theorem doDown_base (q : Fin D) : (doDown C σ q).base = σ.base := rfl
/-- A downward tour step `doDown` through any port `q` leaves the count unchanged. Unconditional, by `rfl`. -/
@[simp] theorem doDown_cnt (q : Fin D) : (doDown C σ q).cnt = σ.cnt := rfl
/-- A downward tour step `doDown` through any port `q` leaves the port field `lcH` unchanged. Unconditional, by `rfl`. -/
@[simp] theorem doDown_lcH (q : Fin D) : (doDown C σ q).lcH = σ.lcH := rfl
/-- After a downward tour step `doDown` through `q`, the pointer field `ptr` is `(σ.sd σ.head).lcu` when the old head is occupied and its `cov` is `some q`, and `none` otherwise. Unconditional, by `rfl`. -/
@[simp] theorem doDown_ptr (q : Fin D) : (doDown C σ q).ptr =
    if σ.occ σ.head ∧ (σ.sd σ.head).cov = some q then (σ.sd σ.head).lcu else none := rfl
/-- After `doDown`, the flag `depP` is `false`. -/
@[simp] theorem doDown_depP (q : Fin D) : (doDown C σ q).depP = false := rfl

/-- After `doUp`, the home map is unchanged unless `Fills σ` holds, in which case the minimum free agent `a0` (if any) settles at the current head. -/
@[simp] theorem doUp_home : (doUp C σ).home = if Fills σ then
    (match minFree C σ with
      | some a0 => Function.update σ.home a0 (some σ.head)
      | none => σ.home) else σ.home := rfl
/-- The node data after `doUp`: if `Fills σ`, the head's record is replaced by the fresh record `{ stp := true }`; otherwise it is `(pre C σ).sd`, the data after the stops. -/
theorem doUp_sd : (doUp C σ).sd = if Fills σ then
    Function.update (pre C σ).sd σ.head ({ stp := true } : SD D) else (pre C σ).sd := rfl
/-- After `doUp`, the head moves to the neighbour through the upward port `b` if `upPort σ = some b`, and stays put if there is none. -/
@[simp] theorem doUp_head : (doUp C σ).head = (match upPort σ with
    | some b => C.G.nbr σ.head b
    | none => σ.head) := rfl
/-- After `doUp`, the mode becomes `.tup` when an upward port exists, and is otherwise unchanged. -/
@[simp] theorem doUp_mode : (doUp C σ).mode = (match upPort σ with
    | some _ => .tup
    | none => σ.mode) := rfl
/-- `doUp` leaves the scan base unchanged. -/
@[simp] theorem doUp_base : (doUp C σ).base = σ.base := rfl
/-- `doUp` leaves the count unchanged. Unconditional, by `rfl`. -/
@[simp] theorem doUp_cnt : (doUp C σ).cnt = σ.cnt := rfl
/-- `doUp` leaves the port field `lcH` unchanged. Unconditional, by `rfl`. -/
@[simp] theorem doUp_lcH : (doUp C σ).lcH = σ.lcH := rfl
/-- After `doUp`, the pointer field `ptr` is `(σ.sd σ.head).ps` when an upward port exists and the head is occupied, `none` when an upward port exists but the head is unoccupied, and `σ.ptr` when there is no upward port. Unconditional, by `rfl`. -/
@[simp] theorem doUp_ptr : (doUp C σ).ptr = (match upPort σ with
    | some _ => if σ.occ σ.head then (σ.sd σ.head).ps else none
    | none => σ.ptr) := rfl
/-- After `doUp`, the flag `depP` is `false`. -/
@[simp] theorem doUp_depP : (doUp C σ).depP = false := rfl

end fields

/-! ## The scan -/

/-- Scan case where `CoverAbs.minU C σ = some q`, i.e. port `q` leads to an unvisited node in the current scan window: under the invariant `SInv` and mode `.scan`, the abstract step is a forward move through `q`, and round `≡ 3` satisfies `RoundOK` between the positions and records at round `3` and after the step. -/
theorem round3_fwd (hI : SInv C σ) (hm : σ.mode = .scan) {q : Fin D}
    (hq : CoverAbs.minU C σ = some q) :
    RoundOK C (posR C σ 3) (recR C σ 3) (posR C (step C σ) 0) (recR C (step C σ) 0) := by
  have hstep : step C σ = doFwd C σ q := by
    unfold step stepScan; rw [hm]; simp only [hq]
  have hU := minU_mem C σ hq
  simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hU
  obtain ⟨hU1, hU2, hU3, hU4⟩ := hU
  have hF : 0 < σ.F := by unfold LS.W at hU2; omega
  have huh : C.G.nbr σ.head q ≠ σ.head := C.hloop _ _ hU3
  have hnu : ¬ σ.occ (C.G.nbr σ.head q) := fun h => hU4 (Or.inl h)
  intro i
  rcases hh : σ.home i with _ | x
  · -- a free agent
    rw [out_free_fwd C σ hI hm hh hq, posR3_free C σ hh, hstep]
    obtain ⟨a0, ha0⟩ := minFree_some (C := C) hF
    by_cases hc : ¬ First σ ∧ rank C σ i = 0
    · rw [if_pos hc]
      have hi0 : a0 = i := by
        rw [(rank_zero_iff_minFree C σ hh).1 hc.2] at ha0; exact (Option.some.inj ha0).symm
      subst hi0
      have hh' : (doFwd C σ q).home a0 = some (C.G.nbr σ.head q) := by
        rw [doFwd_home, if_neg hc.1, ha0]; simp
      have hsd : (doFwd C σ q).sd (C.G.nbr σ.head q) =
          { par := some (C.G.rev σ.head q), ps := σ.lcH } := by
        rw [doFwd_sd]; dsimp only; rw [if_neg hc.1]; simp
      rw [posR_set C _ hh', recR_set C _ hh']
      simp only [↓reduceIte, Nat.reduceEqDiff]
      refine ⟨by rw [toAct_leave]; rfl, ?_⟩
      rw [hsd]
      simp [setRec, mkSet, oN, hsd]
    · rw [if_neg hc]
      have hh' : (doFwd C σ q).home i = none := by
        rw [doFwd_home]
        split_ifs with hfi
        · exact hh
        · rw [ha0]
          have : a0 ≠ i := by
            intro h; subst h
            exact hc ⟨hfi, (rank_zero_iff_minFree C σ hh).2 ha0⟩
          dsimp only
          rw [Function.update_of_ne (Ne.symm this)]; exact hh
      rw [posR_free C _ hh', recR_free C _ hh']
      simp only [↓reduceIte, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, or_self]
      refine ⟨by rw [toAct_leave]; rfl, ?_⟩
      rw [← grp0_eq]
      simp only [doFwd_depP, Bool.false_eq_true, ↓reduceIte, doFwd_mode, doFwd_base, doFwd_cnt,
        doFwd_lcH, doFwd_ptr]
      congr 1
      split_ifs <;> rfl
  · -- a settled agent
    apply settled_goal C σ hI hh
    have hox : σ.occ x := ⟨i, hh⟩
    have hxu : x ≠ C.G.nbr σ.head q := by rintro rfl; exact hnu hox
    rw [hstep]
    simp only [doFwd_depP, Bool.false_eq_true, false_and, ↓reduceIte]
    have hsd : (doFwd C σ q).sd x = if x = σ.head then sdFwd ((pre C σ).sd x) q
        else (pre C σ).sd x := by
      rw [doFwd_sd]; dsimp only
      have : (if σ.occ σ.head then Function.update (pre C σ).sd σ.head
          (sdFwd ((pre C σ).sd σ.head) q) else (pre C σ).sd) x =
          if x = σ.head then sdFwd ((pre C σ).sd x) q else (pre C σ).sd x := by
        by_cases hxh : x = σ.head
        · subst hxh; rw [if_pos hox, if_pos rfl]; simp
        · rw [if_neg hxh]; split_ifs
          · rw [Function.update_of_ne hxh]
          · rfl
      by_cases hfi : First σ
      · rw [if_pos hfi]; exact this
      · rw [if_neg hfi, Function.update_of_ne hxu]; exact this
    rw [hsd]
    by_cases hxh : x = σ.head
    · rw [if_pos hxh, if_pos ⟨hxh, hF, hm⟩, hq]
    · rw [if_neg hxh, if_neg (fun h => hxh h.1)]

/-- Scan case with no port of the batch leading to an unvisited node (`minU = none`), degree within the scan window (`deg ≤ base + W`) and an upward port `b`: the step is `doBwd C σ b`, and round `≡ 3` satisfies `RoundOK`, matching the abstract step for free and settled agents (given the invariant `SInv`). -/
theorem round3_bwd (hI : SInv C σ) (hm : σ.mode = .scan) (hq : CoverAbs.minU C σ = none)
    (hle : deg C σ.head ≤ σ.base + σ.W) {b : Fin D} (hb : upPort σ = some b) :
    RoundOK C (posR C σ 3) (recR C σ 3) (posR C (step C σ) 0) (recR C (step C σ) 0) := by
  have hstep : step C σ = doBwd C σ b := by
    unfold step stepScan; rw [hm]; simp only [hq, hle, ↓reduceIte, hb]
  intro i
  rcases hh : σ.home i with _ | x
  · rw [out_free_bwd C σ hI hm hh hq hle hb, posR3_free C σ hh, hstep]
    have hh' : (doBwd C σ b).home i = none := hh
    rw [posR_free C _ hh', recR_free C _ hh']
    simp only [↓reduceIte, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, or_self]
    refine ⟨by rw [toAct_leave]; rfl, ?_⟩
    rw [← grp0_eq]
    by_cases ho : σ.occ σ.head
    · simp [ho, grp0, oN, hm, modeCode]
    · have : (doBwd C σ b).sd (C.G.nbr σ.head b) =
          { (pre C σ).sd (C.G.nbr σ.head b) with lcu := σ.lcH } := by
        rw [doBwd_sd, if_neg ho]; simp
      simp [ho, grp0, oN, this, hm, modeCode]
  · apply settled_goal C σ hI hh
    have hox : σ.occ x := ⟨i, hh⟩
    rw [hstep]
    simp only [hq, ite_self]
    by_cases ho : σ.occ σ.head
    · have hsd : (doBwd C σ b).sd x = (pre C σ).sd x := by
        rw [doBwd_sd, if_pos ho]
      have hdep : (doBwd C σ b).depP = false := by
        rw [doBwd_depP]; simp [ho]
      simp only [hsd, hdep, Bool.false_eq_true, false_and, ↓reduceIte]
    · have hdep : (doBwd C σ b).depP = true := by
        rw [doBwd_depP]; simp [ho]
      have hhd : (doBwd C σ b).head = C.G.nbr σ.head b := rfl
      by_cases hxb : x = C.G.nbr σ.head b
      · have hsd : (doBwd C σ b).sd x = { (pre C σ).sd x with lcu := σ.lcH } := by
          rw [doBwd_sd, if_neg ho, hxb]; simp
        have hlp : σ.lpar σ.head = some b := by
          unfold upPort at hb; rwa [if_neg ho] at hb
        obtain ⟨q, -, hqc, hqh⟩ := coverer_of_empty_head C σ hI ho hlp
        have hl0 : (σ.sd x).lcu = none := by
          rw [hxb]; exact hI.lcuH hm _ q (hxb ▸ hox) hqc hqh
        simp only [hsd, hdep, hhd, hxb, and_self, ↓reduceIte]
        rw [← hxb]
        simp [hsd, hl0]
        apply SD.ext <;> simp [hl0]
      · have hsd : (doBwd C σ b).sd x = (pre C σ).sd x := by
          rw [doBwd_sd, if_neg ho]; simp [Function.update_of_ne hxb]
        simp only [hsd, hdep, hhd, hxb, and_false, ↓reduceIte]

/-- Scan case with `minU = none`, degree within the scan window and no upward port: the abstract step is `pre C σ` with `depP` set to `false`, and round `≡ 3` satisfies `RoundOK` (given `SInv`). -/
theorem round3_stuck (hI : SInv C σ) (hm : σ.mode = .scan) (hq : CoverAbs.minU C σ = none)
    (hle : deg C σ.head ≤ σ.base + σ.W) (hb : upPort σ = none) :
    RoundOK C (posR C σ 3) (recR C σ 3) (posR C (step C σ) 0) (recR C (step C σ) 0) := by
  have hstep : step C σ = { pre C σ with depP := false } := by
    unfold step stepScan; rw [hm]; simp only [hq, hle, ↓reduceIte, hb]
  intro i
  rcases hh : σ.home i with _ | x
  · rw [out_free_stuck C σ hI hm hh hq hle hb, posR3_free C σ hh, hstep]
    have hh' : ({ pre C σ with depP := false } : LS n D k).home i = none := hh
    rw [posR_free C _ hh', recR_free C _ hh']
    simp only [↓reduceIte, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, or_self]
    refine ⟨rfl, ?_⟩
    rw [← grp0_eq]
    show _ = grp0 (modeCode σ.mode) _ _ _ _ _
    rw [hm]; rfl
  · apply settled_goal C σ hI hh
    rw [hstep]
    simp only [hq, ite_self, Bool.false_eq_true, false_and, ↓reduceIte, doCont_sd, doCont_depP]

/-- Scan case with `minU = none` and degree beyond the scan window: the step is `doCont C σ`, and round `≡ 3` satisfies `RoundOK` (given `SInv`). -/
theorem round3_cont (hI : SInv C σ) (hm : σ.mode = .scan) (hq : CoverAbs.minU C σ = none)
    (hle : ¬ deg C σ.head ≤ σ.base + σ.W) :
    RoundOK C (posR C σ 3) (recR C σ 3) (posR C (step C σ) 0) (recR C (step C σ) 0) := by
  have hstep : step C σ = doCont C σ := by
    unfold step stepScan; rw [hm]; simp only [hq, hle, ↓reduceIte]
  intro i
  rcases hh : σ.home i with _ | x
  · rw [out_free_cont C σ hI hm hh hq hle, posR3_free C σ hh, hstep]
    have hh' : (doCont C σ).home i = none := hh
    rw [posR_free C _ hh', recR_free C _ hh']
    simp only [↓reduceIte, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, or_self]
    refine ⟨rfl, ?_⟩
    rw [← grp0_eq]
    show _ = grp0 (modeCode σ.mode) _ _ _ _ _
    rw [hm]; rfl
  · apply settled_goal C σ hI hh
    rw [hstep]
    simp only [hq, ite_self, Bool.false_eq_true, false_and, ↓reduceIte, doCont_sd, doCont_depP]

/-! ## The tour -/

theorem round3_down (hI : SInv C σ) (hm : σ.mode ≠ .scan) {q : Fin D} (he : eff σ = some q) :
    RoundOK C (posR C σ 3) (recR C σ 3) (posR C (step C σ) 0) (recR C (step C σ) 0) := by
  have hstep : step C σ = doDown C σ q := by
    unfold step
    rcases hmm : σ.mode with _ | _ | _
    · exact absurd hmm hm
    all_goals (unfold stepTour; rw [he])
  intro i
  rcases hh : σ.home i with _ | x
  · rw [out_free_down C σ hI hm hh he, posR3_free C σ hh, hstep]
    have hh' : (doDown C σ q).home i = none := hh
    rw [posR_free C _ hh', recR_free C _ hh']
    simp only [↓reduceIte, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, or_self]
    refine ⟨by rw [toAct_leave]; rfl, ?_⟩
    rw [← grp0_eq]
    rfl
  · apply settled_goal C σ hI hh
    rw [hstep]
    simp only [hm, and_false, ↓reduceIte, doDown_sd, doDown_depP, Bool.false_eq_true, false_and]

/-- Tour case (mode not `.scan`) with no effective port (`eff σ = none`): the step is `doUp C σ`, and round `≡ 3` satisfies `RoundOK` (given `SInv`). -/
theorem round3_up (hI : SInv C σ) (hm : σ.mode ≠ .scan) (he : eff σ = none) :
    RoundOK C (posR C σ 3) (recR C σ 3) (posR C (step C σ) 0) (recR C (step C σ) 0) := by
  have hstep : step C σ = doUp C σ := by
    unfold step
    rcases hmm : σ.mode with _ | _ | _
    · exact absurd hmm hm
    all_goals (unfold stepTour; rw [he])
  intro i
  rcases hh : σ.home i with _ | x
  · rw [out_free_up C σ hI hm hh he, posR3_free C σ hh, hstep]
    have hF : 0 < σ.F := Finset.card_pos.2 ⟨i, by simp [LS.freeS, hh]⟩
    obtain ⟨a0, ha0⟩ := minFree_some (C := C) hF
    have hfs : σ.freeS.Nonempty := Finset.card_pos.1 hF
    by_cases hc : ¬ σ.occ σ.head ∧ rank C σ i = 0
    · rw [if_pos hc]
      have hi0 : a0 = i := by
        rw [(rank_zero_iff_minFree C σ hh).1 hc.2] at ha0; exact (Option.some.inj ha0).symm
      subst hi0
      have hh' : (doUp C σ).home a0 = some σ.head := by
        rw [doUp_home, if_pos ⟨hc.1, hfs⟩, ha0]; simp
      have hsd : (doUp C σ).sd σ.head = ({ stp := true } : SD D) := by
        rw [doUp_sd, if_pos ⟨hc.1, hfs⟩]; simp
      rw [posR_set C _ hh', recR_set C _ hh']
      simp only [↓reduceIte, Nat.reduceEqDiff]
      refine ⟨rfl, ?_⟩
      rw [hsd]
      simp [setRec, mkSet, oN, hsd]
    · rw [if_neg hc]
      have hh' : (doUp C σ).home i = none := by
        rw [doUp_home]
        split_ifs with hfi
        · rw [ha0]
          have : a0 ≠ i := by
            intro h; subst h
            exact hc ⟨hfi.1, (rank_zero_iff_minFree C σ hh).2 ha0⟩
          dsimp only
          rw [Function.update_of_ne (Ne.symm this)]; exact hh
        · exact hh
      rw [posR_free C _ hh', recR_free C _ hh']
      simp only [↓reduceIte, Nat.reduceEqDiff, OfNat.ofNat_ne_zero, or_self]
      rw [← grp0_eq]
      simp only [doUp_depP, Bool.false_eq_true, ↓reduceIte, doUp_head, doUp_mode, doUp_base,
        doUp_cnt, doUp_lcH, doUp_ptr]
      rcases hu : upPort σ with _ | b
      · exact ⟨rfl, rfl⟩
      · refine ⟨by rw [toAct_leave]; rfl, ?_⟩
        rfl
  · apply settled_goal C σ hI hh
    have hox : σ.occ x := ⟨i, hh⟩
    rw [hstep]
    simp only [hm, and_false, ↓reduceIte]
    have hsd : (doUp C σ).sd x = (pre C σ).sd x := by
      rw [doUp_sd]
      split_ifs with hfi
      · rw [Function.update_of_ne]; rintro rfl; exact hfi.1 hox
      · rfl
    simp only [hsd, doUp_depP, Bool.false_eq_true, false_and, ↓reduceIte]

/-- **The round `≡ 3` is the abstract step.** -/
theorem round3 (hI : SInv C σ) :
    RoundOK C (posR C σ 3) (recR C σ 3) (posR C (step C σ) 0) (recR C (step C σ) 0) := by
  by_cases hm : σ.mode = .scan
  · rcases hq : CoverAbs.minU C σ with _ | q
    · by_cases hle : deg C σ.head ≤ σ.base + σ.W
      · rcases hb : upPort σ with _ | b
        · exact round3_stuck C σ hI hm hq hle hb
        · exact round3_bwd C σ hI hm hq hle hb
      · exact round3_cont C σ hI hm hq hle
    · exact round3_fwd C σ hI hm hq
  · rcases he : eff σ with _ | q
    · exact round3_up C σ hI hm he
    · exact round3_down C σ hI hm he

end r3

end MobilityMatters.Survey.Dispersion.CoverSim

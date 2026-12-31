module

public import MobilityMatters.Techniques.GraphDFS.CoverDFSAbs

@[expose] public section

/-!
# The covering DFS: the invariants of the abstract machine (6 Nov 2026)

* `SInv`: the **structural** invariant, in every cycle (the settled agents on distinct nodes,
  every empty node covered by a settled parent that has not stopped, the ports valid);
* `WInv`: the **walk** facts (the DFS walk, and the pointers the tour follows to retrace it);
* `DInv`: the **DFS** invariant, while the group scans (the tree, the stack, the scan counts,
  the ancestor property of the scanned ports, the depth bound, the counters);
* `TInv`: the **tour** invariant;
* `Final`: every agent settled, every coverer stopped.
-/

namespace MobilityMatters.Survey.Dispersion.CoverAbs

open Classical
open MobilityMatters.Graphs.AgentsRound

variable {n D k : ℕ}

/-! ## Ports -/

section ports
variable (G : PortGraph (Fin n) D)

/-- Following port `p` from `v` and then the reverse port `G.rev v p` returns to `v`, for a valid port `p` (`p < degree v`). -/
theorem nbr_rev {v : Fin n} {p : Fin D} (hp : p.val < G.degree v) :
    G.nbr (G.nbr v p) (G.rev v p) = v := G.rev_spec v p hp

/-- The reverse port of a valid port `p` at `v` is valid at the neighbour `G.nbr v p`. -/
theorem rev_lt {v : Fin n} {p : Fin D} (hp : p.val < G.degree v) :
    (G.rev v p).val < G.degree (G.nbr v p) := G.rev_valid v p hp

/-- Two valid ports at `v` that lead to the same neighbour are equal: `G.nbr v` is injective on valid ports. -/
theorem port_inj {v : Fin n} {p q : Fin D} (hp : p.val < G.degree v) (hq : q.val < G.degree v)
    (h : G.nbr v p = G.nbr v q) : p = q := by
  by_contra hne
  exact G.nbr_inj v p q hp hq hne h

/-- Taking the reverse port twice gives back the original port `p`, for a valid port `p` at `v`. -/
theorem rev_rev {v : Fin n} {p : Fin D} (hp : p.val < G.degree v) :
    G.rev (G.nbr v p) (G.rev v p) = p := by
  have h1 := rev_lt G hp
  have h2 := rev_lt G h1
  have h3 := G.rev_spec (G.nbr v p) (G.rev v p) h1
  rw [nbr_rev G hp] at h2 h3
  exact port_inj G h2 hp h3

end ports

/-! ## The stops -/

section pre
variable {C : Ctx n D k} {σ : LS n D k}

/-- The stops step `pre C σ` does not change the home of any agent. (The `pre_*` simp lemmas below say the same for the other fields; only `stp` changes, see `pre_stp`.) -/
@[simp] theorem pre_home : (pre C σ).home = σ.home := rfl
/-- The stops step `pre C σ` leaves the set `emp` of empty (unsettled but covered) nodes unchanged. -/
@[simp] theorem pre_emp : (pre C σ).emp = σ.emp := rfl
/-- The stops step `pre C σ` leaves the current head node `head` unchanged. -/
@[simp] theorem pre_head : (pre C σ).head = σ.head := rfl
/-- The stops step `pre C σ` leaves the group mode `mode` (`scan`, `tdown` or `tup`) unchanged. -/
@[simp] theorem pre_mode : (pre C σ).mode = σ.mode := rfl
/-- The stops step `pre C σ` leaves `base`, the first port index not yet probed at the head during the current scan batch, unchanged. -/
@[simp] theorem pre_base : (pre C σ).base = σ.base := rfl
/-- The stops step `pre C σ` leaves `cnt`, the count of empty nodes created so far, unchanged. -/
@[simp] theorem pre_cnt : (pre C σ).cnt = σ.cnt := rfl
/-- The stops step `pre C σ` leaves `lcH`, the last-child port recorded for the head, unchanged. -/
@[simp] theorem pre_lcH : (pre C σ).lcH = σ.lcH := rfl
/-- The stops step `pre C σ` leaves `depP`, the flag deferring the handover of a last child to a coverer, unchanged. -/
@[simp] theorem pre_depP : (pre C σ).depP = σ.depP := rfl
/-- The stops step `pre C σ` leaves `ptr`, the tour pointer read at the head, unchanged. -/
@[simp] theorem pre_ptr : (pre C σ).ptr = σ.ptr := rfl
/-- The stops step `pre C σ` leaves the ghost parent-port function `lpar` unchanged. -/
@[simp] theorem pre_lpar : (pre C σ).lpar = σ.lpar := rfl
/-- The stops step `pre C σ` leaves the ghost last-child function `llc` unchanged. -/
@[simp] theorem pre_llc : (pre C σ).llc = σ.llc := rfl
/-- The stops step `pre C σ` leaves the ghost ancestor function `anc` unchanged. -/
@[simp] theorem pre_anc : (pre C σ).anc = σ.anc := rfl
/-- The stops step `pre C σ` leaves the ghost scan-count function `sc` unchanged. -/
@[simp] theorem pre_sc : (pre C σ).sc = σ.sc := rfl
/-- The stops step `pre C σ` leaves the ghost move function `mvf` of the DFS walk unchanged. -/
@[simp] theorem pre_mvf : (pre C σ).mvf = σ.mvf := rfl
/-- The stops step `pre C σ` leaves `M`, the number of moves of the DFS walk recorded in `mvf`, unchanged. -/
@[simp] theorem pre_M : (pre C σ).M = σ.M := rfl
/-- The stops step `pre C σ` leaves `nb`, the number of backward moves recorded so far, unchanged. -/
@[simp] theorem pre_nb : (pre C σ).nb = σ.nb := rfl
/-- The stops step `pre C σ` leaves `ti`, the tour index — the position in the DFS walk `mvf` from which the tour retraces it, with `wpos C σ σ.ti = σ.head` in `TInv` — unchanged. -/
@[simp] theorem pre_ti : (pre C σ).ti = σ.ti := rfl
/-- The stops step `pre C σ` leaves `fb`, the number of continued scan cycles (`doCont`) so far, unchanged. -/
@[simp] theorem pre_fb : (pre C σ).fb = σ.fb := rfl
/-- The stops step `pre C σ` leaves `wsum`, the accumulated sum of the batch widths `W` over the continued scan cycles counted by `fb`, unchanged. -/
@[simp] theorem pre_wsum : (pre C σ).wsum = σ.wsum := rfl
/-- The stops step `pre C σ` leaves the occupancy predicate `occ` unchanged: a node still has a settled agent exactly when it did in `σ`. -/
@[simp] theorem pre_occ : (pre C σ).occ = σ.occ := rfl
/-- The stops step `pre C σ` leaves the visited predicate `vis` unchanged: a node is still visited (occupied, or in `emp`) exactly when it was in `σ`. -/
@[simp] theorem pre_vis : (pre C σ).vis = σ.vis := rfl
/-- The stops step `pre C σ` leaves `freeS`, the set of free agents (those with `home = none`), unchanged. -/
@[simp] theorem pre_freeS : (pre C σ).freeS = σ.freeS := rfl
/-- The stops step `pre C σ` leaves `F`, the number of free agents, the cardinality of `freeS`, unchanged. -/
@[simp] theorem pre_F : (pre C σ).F = σ.F := rfl
/-- The stops step `pre C σ` leaves `e`, the number of free agents staying on the head during the probes (one on an empty head, none on an occupied head), unchanged. -/
@[simp] theorem pre_e : (pre C σ).e = σ.e := rfl
/-- The stops step `pre C σ` leaves `W`, the width of a probe batch, `F - e`, unchanged. -/
@[simp] theorem pre_W : (pre C σ).W = σ.W := rfl
/-- For every node `x`, the stops step `pre C σ` leaves the parent port `(σ.sd x).par` in `x`'s settler data unchanged; only the stop flag `stp` changes, see `pre_stp`. -/
@[simp] theorem pre_par (x : Fin n) : ((pre C σ).sd x).par = (σ.sd x).par := rfl
/-- For every node `x`, the stops step `pre C σ` leaves the previous-sibling port `(σ.sd x).ps` in `x`'s settler data unchanged. -/
@[simp] theorem pre_ps (x : Fin n) : ((pre C σ).sd x).ps = (σ.sd x).ps := rfl
/-- For every node `x`, the stops step `pre C σ` leaves the last-child port `(σ.sd x).lc` in `x`'s settler data unchanged. -/
@[simp] theorem pre_lc (x : Fin n) : ((pre C σ).sd x).lc = (σ.sd x).lc := rfl
/-- For every node `x`, the stops step `pre C σ` leaves the covered-child port `(σ.sd x).cov` in `x`'s settler data unchanged; `pre` reads it, but does not modify it, when deciding the stop flag. -/
@[simp] theorem pre_cov (x : Fin n) : ((pre C σ).sd x).cov = (σ.sd x).cov := rfl
/-- For every node `x`, the stops step `pre C σ` leaves the last-child handover copy `(σ.sd x).lcu` kept by a coverer for its empty covered child, unchanged. -/
@[simp] theorem pre_lcu (x : Fin n) : ((pre C σ).sd x).lcu = (σ.sd x).lcu := rfl

/-- The stop flag at `x` after `pre C σ` is the old flag, or true when the coverer at `x` has a covered child (via its port `cov = some q`) with a settled agent. -/
theorem pre_stp (x : Fin n) :
    ((pre C σ).sd x).stp = ((σ.sd x).stp || (match (σ.sd x).cov with
      | some q => decide (σ.occ (C.G.nbr x q))
      | none => false)) := rfl

/-- The stops change nothing when no coverer has a settled covered child. -/
theorem pre_sd_of (h : ∀ x q, (σ.sd x).cov = some q → ¬ σ.occ (C.G.nbr x q)) :
    (pre C σ).sd = σ.sd := by
  funext x
  ext <;> try rfl
  rw [pre_stp]
  rcases hc : (σ.sd x).cov with _ | q
  · simp
  · simp [h x q hc]

end pre

/-! ## Counting the settled agents -/

section count
variable {σ : LS n D k}

/-- The number of nodes with a settled agent. -/
noncomputable def occN (σ : LS n D k) : ℕ := (Finset.univ.filter σ.occ).card

/-- The number of visited nodes. -/
noncomputable def visN (σ : LS n D k) : ℕ := (Finset.univ.filter σ.vis).card

/-- If no node of `σ.emp` has a settled agent, the number of visited nodes is the number of settled nodes plus the number of empty nodes. -/
theorem visN_eq (h : ∀ v ∈ σ.emp, ¬ σ.occ v) : visN σ = occN σ + σ.emp.card := by
  unfold visN occN
  have e : Finset.univ.filter σ.vis = Finset.univ.filter σ.occ ∪ σ.emp := by
    ext v; simp [LS.vis]
  rw [e, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]
  intro v h1 h2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
  exact h v h2 h1

/-- Settling a free agent `a0` (with `home a0 = none`) at a node `u` lowers the number of free agents by one: the new `F` plus one equals the old `F`. -/
theorem F_update (a0 : Fin k) (h0 : σ.home a0 = none) (u : Fin n) :
    ({ σ with home := Function.update σ.home a0 (some u) } : LS n D k).F + 1 = σ.F := by
  unfold LS.F LS.freeS
  have : (Finset.univ.filter (fun a => Function.update σ.home a0 (some u) a = none)) =
      (Finset.univ.filter (fun a => σ.home a = none)).erase a0 := by
    ext a
    by_cases ha : a = a0
    · subst ha; simp
    · simp [ha]
  rw [this, Finset.card_erase_of_mem (by simp [h0])]
  have : 0 < (Finset.univ.filter (fun a => σ.home a = none)).card :=
    Finset.card_pos.2 ⟨a0, by simp [h0]⟩
  omega

/-- After setting the home of `a0` to `u`, a node `v` is occupied iff some agent other than `a0` has home `v`, or `v = u`. -/
theorem occ_update {a0 : Fin k} {u v : Fin n} :
    ({ σ with home := Function.update σ.home a0 (some u) } : LS n D k).occ v ↔
      (∃ a, a ≠ a0 ∧ σ.home a = some v) ∨ v = u := by
  unfold LS.occ
  dsimp only
  constructor
  · rintro ⟨a, ha⟩
    by_cases h : a = a0
    · subst h; simp at ha; exact Or.inr ha.symm
    · rw [Function.update_of_ne h] at ha; exact Or.inl ⟨a, h, ha⟩
  · rintro (⟨a, h, ha⟩ | rfl)
    · exact ⟨a, by rw [Function.update_of_ne h]; exact ha⟩
    · exact ⟨a0, by simp⟩

/-- If `a0` was free (`home a0 = none`), then after setting its home to `u` a node `v` is occupied iff it was occupied before or `v = u`. -/
theorem occ_update_of (a0 : Fin k) (h0 : σ.home a0 = none) {u v : Fin n} :
    ({ σ with home := Function.update σ.home a0 (some u) } : LS n D k).occ v ↔
      σ.occ v ∨ v = u := by
  rw [occ_update]
  constructor
  · rintro (⟨a, -, ha⟩ | h)
    · exact Or.inl ⟨a, ha⟩
    · exact Or.inr h
  · rintro (⟨a, ha⟩ | h)
    · refine Or.inl ⟨a, ?_, ha⟩
      rintro rfl; rw [h0] at ha; cases ha
    · exact Or.inr h

/-- Settling a free agent `a0` at an unoccupied node `u` increases the number of settled nodes `occN` by one. -/
theorem occN_update (a0 : Fin k) (h0 : σ.home a0 = none) {u : Fin n} (hu : ¬ σ.occ u) :
    occN ({ σ with home := Function.update σ.home a0 (some u) } : LS n D k) = occN σ + 1 := by
  unfold occN
  have : Finset.univ.filter
      ({ σ with home := Function.update σ.home a0 (some u) } : LS n D k).occ =
      insert u (Finset.univ.filter σ.occ) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [occ_update_of a0 h0]
    tauto
  rw [this, Finset.card_insert_of_notMem (by simpa using hu)]

end count

/-! ## The free agent of smallest label -/

section minfree
variable {C : Ctx n D k} {σ : LS n D k}

/-- If `minFree C σ = some a0`, then `a0` is free (`home a0 = none`) and has the smallest label `C.lab` among all free agents. -/
theorem minFree_spec {a0 : Fin k} (h : minFree C σ = some a0) :
    σ.home a0 = none ∧ ∀ a, σ.home a = none → C.lab a0 ≤ C.lab a := by
  unfold minFree at h
  split_ifs at h with hne
  · cases h
    obtain ⟨h1, h2⟩ := Classical.choose_spec (σ.freeS.exists_min_image C.lab hne)
    refine ⟨by simpa [LS.freeS] using h1, fun a ha => h2 a (by simp [LS.freeS, ha])⟩

/-- If at least one agent is free (`0 < σ.F`), `minFree C σ` returns some agent. -/
theorem minFree_some (h : 0 < σ.F) : ∃ a0, minFree C σ = some a0 := by
  unfold minFree
  have hne : σ.freeS.Nonempty := Finset.card_pos.1 h
  rw [dite_eq_left_of_eq_true (eq_true hne)]
  exact ⟨_, rfl⟩

/-- If no agent is free (`σ.F = 0`), `minFree C σ` is `none`. -/
theorem minFree_none (h : σ.F = 0) : minFree C σ = none := by
  unfold minFree
  have : ¬ σ.freeS.Nonempty := by
    rw [Finset.not_nonempty_iff_eq_empty]; exact Finset.card_eq_zero.1 h
  rw [dite_eq_right_of_eq_false (eq_false this)]

end minfree

/-! ## The invariants -/

/-- A port, if any, is valid at some node. -/
def PVo (C : Ctx n D k) (o : Option (Fin D)) : Prop := ∀ q, o = some q → ∃ v, q.val < deg C v

/-- A **filler**: a settled agent placed by the tour (stopped, covering nothing). -/
def Filled (σ : LS n D k) (x : Fin n) : Prop := (σ.sd x).stp = true ∧ (σ.sd x).cov = none

/-- **The structural invariant.** -/
structure SInv (C : Ctx n D k) (σ : LS n D k) : Prop where
  inj : ∀ a b v, σ.home a = some v → σ.home b = some v → a = b
  sd0 : ∀ x, ¬ σ.occ x → σ.sd x = {}
  empOcc : ∀ v ∈ σ.emp, ¬ σ.occ v
  covE : ∀ v ∈ σ.emp, ∃ x q, σ.occ x ∧ (σ.sd x).cov = some q ∧ C.G.nbr x q = v ∧
    (σ.sd x).stp = false
  cov : ∀ x q, σ.occ x → (σ.sd x).cov = some q → q.val < deg C x ∧
    (C.G.nbr x q ∈ σ.emp ∨ σ.occ (C.G.nbr x q)) ∧ σ.lpar (C.G.nbr x q) = some (C.G.rev x q)
  covF : ∀ x q, σ.occ x → (σ.sd x).cov = some q → σ.occ (C.G.nbr x q) →
    (σ.sd (C.G.nbr x q)).cov = none
  headVis : σ.vis σ.head
  dep : σ.depP = true → σ.occ σ.head ∧ σ.mode = .scan ∧ 0 < σ.F
  lcuH : σ.mode = .scan → ∀ x q, σ.occ x → (σ.sd x).cov = some q → C.G.nbr x q = σ.head →
    (σ.sd x).lcu = none
  parS : ∀ x, σ.occ x → ¬ Filled σ x → (σ.sd x).par = σ.lpar x
  rootOcc : σ.occ C.root ∧ (σ.sd C.root).par = none ∧ σ.lpar C.root = none
  pv : ∀ x, PVo C (σ.sd x).par ∧ PVo C (σ.sd x).ps ∧ PVo C (σ.sd x).lc ∧
    PVo C (σ.sd x).cov ∧ PVo C (σ.sd x).lcu
  pvG : PVo C σ.lcH ∧ PVo C σ.ptr
  baseLe : ∃ v, σ.base ≤ deg C v
  cntLe : σ.cnt ≤ k

/-- The position of the DFS walk after `i` moves. -/
def wpos (C : Ctx n D k) (σ : LS n D k) (i : ℕ) : Fin n :=
  if i = 0 then C.root else (σ.mvf (i - 1)).dst

/-- The pointer `o` at the node `x` **encodes** the move `i - 1` (the move into `x`): `none`
when it was forward (or `i = 0`), `some q` when it was backward from `nbr x q`. -/
def Enc (C : Ctx n D k) (σ : LS n D k) (o : Option (Fin D)) (i : ℕ) (x : Fin n) : Prop :=
  (o = none ↔ (i = 0 ∨ (σ.mvf (i - 1)).fwd = true)) ∧
    ∀ q, o = some q → q.val < deg C x ∧ C.G.nbr x q = (σ.mvf (i - 1)).src

/-- The pointer the tour reads when it goes up from `c`: `c`'s previous sibling. -/
noncomputable def upPtr (σ : LS n D k) (c : Fin n) : Option (Fin D) :=
  if σ.occ c then (σ.sd c).ps else none

/-- The pointer the tour reads when it goes down into `c`: `c`'s last child (for an empty `c`,
the copy its coverer keeps). -/
noncomputable def downPtr (C : Ctx n D k) (σ : LS n D k) (c : Fin n) : Option (Fin D) :=
  if σ.occ c then (σ.sd c).lc else
    match σ.lpar c with
    | some b => (σ.sd (C.G.nbr c b)).lcu
    | none => none

/-- **The walk facts** for the moves below `lim`. -/
structure WInv (C : Ctx n D k) (σ : LS n D k) (lim : ℕ) : Prop where
  visW : ∀ i ≤ lim, σ.vis (wpos C σ i)
  src : ∀ i < lim, (σ.mvf i).src = wpos C σ i
  fwdF : ∀ i < lim, (σ.mvf i).fwd = true →
    (∃ b, σ.lpar (σ.mvf i).dst = some b ∧ b.val < deg C (σ.mvf i).dst ∧
      C.G.nbr (σ.mvf i).dst b = (σ.mvf i).src) ∧
    σ.vis (σ.mvf i).dst ∧ Enc C σ (upPtr σ (σ.mvf i).dst) i (σ.mvf i).src
  bwdF : ∀ i < lim, (σ.mvf i).fwd = false →
    (∃ b, σ.lpar (σ.mvf i).src = some b ∧ b.val < deg C (σ.mvf i).src ∧
      C.G.nbr (σ.mvf i).src b = (σ.mvf i).dst) ∧
    σ.vis (σ.mvf i).src ∧ Enc C σ (downPtr C σ (σ.mvf i).src) i (σ.mvf i).src
  fwdInj : ∀ i j, i < lim → j < lim → (σ.mvf i).fwd = true → (σ.mvf j).fwd = true →
    (σ.mvf i).dst = (σ.mvf j).dst → i = j
  bwdPrev : ∀ i < lim, (σ.mvf i).fwd = false →
    ∃ j < i, (σ.mvf j).fwd = true ∧ (σ.mvf j).dst = (σ.mvf i).src
  fwdRoot : ∀ i < lim, (σ.mvf i).fwd = true → (σ.mvf i).dst ≠ C.root

/-- The covering settled nodes among `s`. -/
noncomputable def covering (σ : LS n D k) (s : Finset (Fin n)) : Finset (Fin n) :=
  s.filter (fun x => σ.occ x ∧ (σ.sd x).cov ≠ none)

/-- **The DFS invariant.** -/
structure DInv (C : Ctx n D k) (σ : LS n D k) : Prop where
  s : SInv C σ
  mode : σ.mode = .scan
  stp0 : ∀ x, (σ.sd x).stp = false
  covEmp : ∀ x q, σ.occ x → (σ.sd x).cov = some q → C.G.nbr x q ∈ σ.emp
  cntE : σ.cnt = σ.emp.card
  Fgt : σ.cnt < σ.F
  card : occN σ + σ.F = k
  root : σ.anc C.root = ∅
  tree : ∀ v, σ.vis v → v ≠ C.root → ∃ b, σ.lpar v = some b ∧ b.val < deg C v ∧
    σ.vis (C.G.nbr v b) ∧ σ.anc v = insert (C.G.nbr v b) (σ.anc (C.G.nbr v b))
  ancVis : ∀ v, σ.vis v → ∀ w ∈ σ.anc v, σ.vis w
  ancIrr : ∀ v, σ.vis v → v ∉ σ.anc v
  ancTr : ∀ v, σ.vis v → ∀ w ∈ σ.anc v, σ.anc w ⊆ σ.anc v
  stack : ∀ v ∈ σ.anc σ.head, ∃ q, σ.llc v = some q ∧ q.val < deg C v ∧ σ.sc v = q.val + 1 ∧
    (C.G.nbr v q = σ.head ∨ C.G.nbr v q ∈ σ.anc σ.head) ∧ v ∈ σ.anc (C.G.nbr v q) ∧
    σ.lpar (C.G.nbr v q) = some (C.G.rev v q)
  headSc : σ.base = σ.sc σ.head ∧ σ.sc σ.head ≤ deg C σ.head ∧ σ.llc σ.head = σ.lcH
  fin : ∀ v, σ.vis v → v ≠ σ.head → v ∉ σ.anc σ.head → σ.sc v = deg C v
  dfs : ∀ v, σ.vis v → ∀ p : Fin D, p.val < σ.sc v → p.val < deg C v ∧
    σ.vis (C.G.nbr v p) ∧ (C.G.nbr v p ∈ σ.anc v ∨ v ∈ σ.anc (C.G.nbr v p))
  sc0 : ∀ v, ¬ σ.vis v → σ.sc v = 0
  depth : ∀ v, σ.vis v →
    (σ.anc v).card + (if v ∈ σ.emp then 1 else 0) ≤ 2 * (covering σ (σ.anc v)).card
  leaf : ∀ x, σ.occ x → (σ.sd x).cov = none → σ.llc x = none ∧ (σ.sd x).lcu = none ∧
    ∀ v, σ.vis v → x ∉ σ.anc v
  llc0 : ∀ v, ¬ σ.vis v → σ.llc v = none
  lcS : ∀ x, σ.occ x → (σ.sd x).lc = σ.llc x
  llcV : ∀ x q, σ.llc x = some q → q.val < deg C x
  lcuF : ∀ x q, σ.occ x → (σ.sd x).cov = some q → C.G.nbr x q ≠ σ.head →
    C.G.nbr x q ∉ σ.anc σ.head → (σ.sd x).lcu = σ.llc (C.G.nbr x q)
  lcuN : ∀ x q, σ.occ x → (σ.sd x).cov = some q →
    (C.G.nbr x q = σ.head ∨ C.G.nbr x q ∈ σ.anc σ.head) → (σ.sd x).lcu = none
  walk : WInv C σ σ.M
  wposH : wpos C σ σ.M = σ.head
  encH : Enc C σ σ.lcH σ.M σ.head
  fwdAll : ∀ v, σ.vis v → v ≠ C.root → ∃ i < σ.M, (σ.mvf i).fwd = true ∧ (σ.mvf i).dst = v
  fwdVis : ∀ i < σ.M, (σ.mvf i).fwd = true → σ.vis (σ.mvf i).dst
  bwdFin : ∀ i < σ.M, (σ.mvf i).fwd = false →
    (σ.mvf i).src ≠ σ.head ∧ (σ.mvf i).src ∉ σ.anc σ.head
  cntM : σ.M = σ.nb + (visN σ - 1) ∧ σ.nb + (σ.anc σ.head).card + 1 = visN σ
  count : σ.fb * σ.F ≤ 2 * σ.wsum ∧ σ.wsum ≤ ∑ v, σ.sc v

/-- **The tour invariant.** -/
structure TInv (C : Ctx n D k) (σ : LS n D k) : Prop where
  s : SInv C σ
  mode : σ.mode ≠ .scan
  card : occN σ + σ.F = k
  Femp : σ.F = σ.emp.card
  tiLe : σ.ti ≤ 2 * k
  walk : WInv C σ σ.ti
  pos : wpos C σ σ.ti = σ.head
  enc : Enc C σ (eff σ) σ.ti σ.head
  empMv : ∀ v ∈ σ.emp, ∃ i < σ.ti, (σ.mvf i).fwd = true ∧ (σ.mvf i).dst = v
  fillMv : ∀ v, σ.occ v → Filled σ v → ∀ i < σ.ti, (σ.mvf i).fwd = true → (σ.mvf i).dst ≠ v

/-- **The final state**: every agent settled, every coverer stopped. -/
structure Final (C : Ctx n D k) (σ : LS n D k) : Prop where
  t : TInv C σ
  F0 : σ.F = 0
  stp : ∀ x, σ.occ x → (σ.sd x).cov ≠ none → (σ.sd x).stp = true

/-! ## Congruence of the walk facts -/

/-- The walk facts for the moves below `lim` imply the walk facts below any smaller bound `lim' ≤ lim`. -/
theorem WInv.mono {C : Ctx n D k} {σ : LS n D k} {lim lim' : ℕ} (h : WInv C σ lim)
    (hl : lim' ≤ lim) : WInv C σ lim' :=
  ⟨fun i hi => h.visW i (hi.trans hl), fun i hi => h.src i (by omega),
    fun i hi => h.fwdF i (by omega), fun i hi => h.bwdF i (by omega),
    fun i j hi hj => h.fwdInj i j (by omega) (by omega), fun i hi => h.bwdPrev i (by omega),
    fun i hi => h.fwdRoot i (by omega)⟩

/-- The position of the DFS walk after `i` moves depends only on the move function `mvf`: states with equal `mvf` give equal `wpos`. -/
theorem wpos_congr {C : Ctx n D k} {σ σ' : LS n D k} (h : σ'.mvf = σ.mvf) (i : ℕ) :
    wpos C σ' i = wpos C σ i := by
  unfold wpos; rw [h]

/-- The encoding relation `Enc` depends on the state only through `mvf`: states with equal `mvf` encode the same pointers. -/
theorem Enc_congr {C : Ctx n D k} {σ σ' : LS n D k} (h : σ'.mvf = σ.mvf) (o : Option (Fin D))
    (i : ℕ) (x : Fin n) : Enc C σ' o i x ↔ Enc C σ o i x := by
  unfold Enc; rw [h]

/-- **The walk facts carry over** to a state with the same walk, parent ports and visited
nodes, and the same pointers at the moves. -/
theorem WInv.congr {C : Ctx n D k} {σ σ' : LS n D k} {lim : ℕ} (h : WInv C σ lim)
    (hmv : σ'.mvf = σ.mvf) (hlpar : σ'.lpar = σ.lpar) (hvis : ∀ v, σ.vis v → σ'.vis v)
    (hup : ∀ i < lim, (σ.mvf i).fwd = true → upPtr σ' (σ.mvf i).dst = upPtr σ (σ.mvf i).dst)
    (hdown : ∀ i < lim, (σ.mvf i).fwd = false →
      downPtr C σ' (σ.mvf i).src = downPtr C σ (σ.mvf i).src) :
    WInv C σ' lim := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi hf => ?_, fun i hi hf => ?_,
    fun i j hi hj => ?_, fun i hi hf => ?_, fun i hi hf => ?_⟩
  · rw [wpos_congr hmv]; exact hvis _ (h.visW i hi)
  · rw [wpos_congr hmv, hmv]; exact h.src i hi
  · rw [hmv] at hf ⊢; rw [hlpar, Enc_congr hmv, hup i hi hf]
    obtain ⟨h1, h2, h3⟩ := h.fwdF i hi hf
    exact ⟨h1, hvis _ h2, h3⟩
  · rw [hmv] at hf ⊢; rw [hlpar, Enc_congr hmv, hdown i hi hf]
    obtain ⟨h1, h2, h3⟩ := h.bwdF i hi hf
    exact ⟨h1, hvis _ h2, h3⟩
  · rw [hmv]; exact h.fwdInj i j hi hj
  · rw [hmv] at hf ⊢; exact h.bwdPrev i hi hf
  · rw [hmv] at hf ⊢; exact h.fwdRoot i hi hf

end MobilityMatters.Survey.Dispersion.CoverAbs

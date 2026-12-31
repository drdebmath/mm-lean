module

public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupPhases
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupWidth

@[expose] public section

/-!
# the tree report: a common ready round carrying the tree code (hub task #2196 split)

[Chand2026Triangle] §IV: the second half of the tree extraction from dispersed homes.  From a
dispersed configuration in which every agent holds its parent port and its number of children
(the stable state of `exists_treeWave`), one uniform local rule convergecasts the number of nodes
to the leader, broadcasts the absolute round in which the report is due, and in that one common
round every agent is back at its home and reports `treeCode` of its parent port and child count.
`ready` is silent before that round.

The register handed in holds `Nat.pair (0, or q + 1 for port q) nch`, exactly the value read
back as `treeCode`; the rule reads it and keeps it, adding at most `C·log₂` bits of its own.

| source | Lean name | status |
|---|---|---|
| [Chand2026Triangle] §IV | `exists_treeReport` | PROVED |

Proof. The rule wraps the width-phase rule of `TriangleSetupWidth.exists_widthCert` (the
convergecast of subtree sizes to the root, which learns `n`, and the timed broadcast of the
common activation round, `O(n)` rounds, `O(D log n)` bits).  In round `0` every agent stays and
replaces its entering register by the running register `pair (D + 1 + pair code x) 0` with
`code = treeCode` of its `splitState` and the inner start `x = code`; read by `splitState`, a
running register would say "root without children", which no entering register on `n ≥ 2` nodes
says (`root_child`), so the rule tells entering from running registers.  From round `1` the
inner rule runs on the inner lights, and the report is ready exactly when the inner rule is,
with the stored code.  The register has `O(D log n)` bits in every later round.
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleTreeReport

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupPhases

/-- The parent port (`none` at the root, `q + 1` for port `q`) and the number of children, read
off the register. -/
def splitState {D : ℕ} (l : TMem 1 D) : Option (Fin D) × ℕ :=
  let c := Nat.unpair l.reg
  ((if h : c.1 = 0 then none
    else if h2 : c.1 - 1 < D then some ⟨c.1 - 1, h2⟩ else none), c.2)

/-! ### The running registers -/

/-- A running register: `Nat.pair (D + 1 + Nat.pair code inner) 0`.  Read by `splitState` it
would say "root without children", which no entering register of a tree on `n ≥ 2` nodes says. -/
abbrev IsRun (D r : ℕ) : Prop := (Nat.unpair r).2 = 0 ∧ D + 1 ≤ (Nat.unpair r).1

/-- The running register holding the code and the inner (width-phase) register. -/
def wrapReg (D code x : ℕ) : ℕ := Nat.pair (D + 1 + Nat.pair code x) 0

/-- The code stored in a running register. -/
def codeOf (D r : ℕ) : ℕ := (Nat.unpair ((Nat.unpair r).1 - (D + 1))).1

/-- The inner register stored in a running register. -/
def innerOf (D r : ℕ) : ℕ := (Nat.unpair ((Nat.unpair r).1 - (D + 1))).2

/-- The inner light. -/
def inner {D : ℕ} (l : TMem 1 D) : TMem 1 D := { l with reg := innerOf D l.reg }

/-- Wrap an inner light with a code. -/
def wrap {D : ℕ} (code : ℕ) (l : TMem 1 D) : TMem 1 D := { l with reg := wrapReg D code l.reg }

/-- Unpairing a running register recovers its two components: the first is `D + 1 + Nat.pair c x` (code `c`, inner register `x`) and the second is `0`. -/
theorem unpair_wrapReg (D c x : ℕ) : Nat.unpair (wrapReg D c x) = (D + 1 + Nat.pair c x, 0) := by
  simp [wrapReg]

/-- Every register built by `wrapReg` is running (`IsRun`): its second component is `0` and its first is at least `D + 1`. -/
theorem isRun_wrapReg (D c x : ℕ) : IsRun D (wrapReg D c x) := by
  rw [IsRun, unpair_wrapReg]
  exact ⟨rfl, by simp⟩

/-- `codeOf` reads back the code `c` that `wrapReg D c x` stored, whatever the inner register `x` is. -/
theorem codeOf_wrapReg (D c x : ℕ) : codeOf D (wrapReg D c x) = c := by
  simp [codeOf, unpair_wrapReg]

/-- `innerOf` reads back the inner register `x` that `wrapReg D c x` stored, whatever the code `c` is. -/
theorem innerOf_wrapReg (D c x : ℕ) : innerOf D (wrapReg D c x) = x := by
  simp [innerOf, unpair_wrapReg]

/-- Wrapping a light with a code and then taking `inner` recovers the original light, up to the label: after replacing the label by `lab` on the wrapped light, `inner` gives the original light with label `lab`. -/
theorem inner_wrap_label {D : ℕ} (c : ℕ) (l : TMem 1 D) (lab : Option ℕ) :
    inner { wrap c l with label := lab } = { l with label := lab } := by
  cases l
  simp [inner, wrap, innerOf_wrapReg]

theorem splitState_run {D : ℕ} (l : TMem 1 D) (h : IsRun D l.reg) :
    splitState l = (none, 0) := by
  obtain ⟨h1, h2⟩ := h
  unfold splitState
  dsimp only
  rw [dite_eq_right (by omega), dite_eq_right (by omega), h1]

/-! ### The rule -/

/-- The report rule around an inner rule: an entering register (not running) is turned in one
stationary round into the running register holding `treeCode` of its parent port and child
count and the inner start register `treeCode`; afterwards the inner rule runs on the inner
lights. -/
def reportRule (wr : TRule 1) : TRule 1 := fun D deg rev l co =>
  if IsRun D l.reg then
    let res := wr D deg rev (inner l) (co.map inner)
    (wrap (codeOf D l.reg) res.1, res.2)
  else
    let s := splitState l
    (wrap (treeCode s.1 s.2) (phaseLight D (treeCode s.1 s.2) l.label), .stay)

/-- Ready once the inner rule is ready, with the stored code. -/
def reportReady (wready : ∀ D, TMem 1 D → Option ℕ) (D : ℕ) (l : TMem 1 D) : Option ℕ :=
  if IsRun D l.reg then (wready D (inner l)).map (fun _ => codeOf D l.reg) else none

/-! ### Tree facts -/

/-- On at least two agents the root has a child (and the degree bound is positive). -/
theorem root_child (w : GraphAgentInstance) {k : ℕ} (home : Fin k → Fin w.n)
    (par : Fin k → Option (Fin w.D)) (nch : Fin k → ℕ) (h : SpanTree w home par nch)
    (hk : 2 ≤ k) (i : Fin k) (hi : par i = none) : 0 < nch i ∧ 0 < w.D := by
  obtain ⟨⟨depth, hd⟩, ⟨r0, hr0, huniq⟩, hn⟩ := h
  have hir : i = r0 := huniq i hi
  have hex : ∃ d, ∃ j, par j ≠ none ∧ depth j = d := by
    by_cases h0 : i = ⟨0, by omega⟩
    · refine ⟨_, ⟨1, by omega⟩, fun hj => ?_, rfl⟩
      have := (huniq _ hj).trans hir.symm
      rw [h0] at this
      exact absurd (congrArg Fin.val this) (by simp)
    · refine ⟨_, ⟨0, by omega⟩, fun hj => h0 ?_, rfl⟩
      rw [hir]
      exact (huniq _ hj).symm
  classical
  obtain ⟨j0, hj0, hdj0⟩ := Nat.find_spec hex
  obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 hj0
  obtain ⟨-, j', hj', hdep⟩ := (hd j0).2 q hq
  have hj'none : par j' = none := by
    by_contra hne
    have := Nat.find_min' hex ⟨j', hne, rfl⟩
    omega
  have hj'i : j' = i := (huniq j' hj'none).trans hir.symm
  refine ⟨?_, lt_of_le_of_lt (Nat.zero_le _) q.isLt⟩
  rw [hn i]
  apply Finset.card_pos.2
  refine ⟨j0, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨q, hq, by rw [← hj', hj'i]⟩

theorem nch_le (w : GraphAgentInstance) {k : ℕ} (home : Fin k → Fin w.n)
    (par : Fin k → Option (Fin w.D)) (nch : Fin k → ℕ) (h : SpanTree w home par nch)
    (i : Fin k) : nch i ≤ k := by
  rw [h.2.2 i]
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem treeCode_lt {D : ℕ} (par : Option (Fin D)) (nch s : ℕ) (hD : D < 2 ^ s)
    (hn : nch < 2 ^ s) : treeCode par nch < 2 ^ (2 * s) := by
  unfold treeCode
  apply TriangleWidthGather.pair_lt _ hn
  cases par with
  | none => exact Nat.two_pow_pos s
  | some q => simp only; omega

/-! ### Runs -/

theorem label_run {rule : TRule 1} {w : GraphAgentInstance} {k : ℕ}
    (P : PhaseRun rule w k) (t : ℕ) (i : Fin k) : (P.lt t i).label = some (P.lab i) := by
  induction t with
  | zero => exact P.label0 i
  | succ t ih =>
    rw [(P.hstep t i).2]
    exact ih

theorem coLights_inner {n k D : ℕ} (pos : Fin k → Fin n) (lt : Fin k → TMem 1 D) (i : Fin k) :
    (tCoLights pos lt i).map inner = tCoLights pos (fun j => inner (lt j)) i := by
  simp [tCoLights, Multiset.map_map]

/-- The inner run, from round `1` of a report run. -/
def innerRun {wr : TRule 1} {w : GraphAgentInstance} {k : ℕ} (R : PhaseRun (reportRule wr) w k)
    (hrun : ∀ t i, IsRun w.D (R.lt (t + 1) i).reg) : PhaseRun wr w k where
  pos t := R.pos (t + 1)
  lt t i := inner (R.lt (t + 1) i)
  hstep t i := by
    have e : reportRule wr w.D (w.G.degree (R.pos (t + 1) i)) (w.G.rev (R.pos (t + 1) i))
        (R.lt (t + 1) i) (tCoLights (R.pos (t + 1)) (R.lt (t + 1)) i) =
        (wrap (codeOf w.D (R.lt (t + 1) i).reg)
          (wr w.D (w.G.degree (R.pos (t + 1) i)) (w.G.rev (R.pos (t + 1) i))
            (inner (R.lt (t + 1) i))
            (tCoLights (R.pos (t + 1)) (fun j => inner (R.lt (t + 1) j)) i)).1,
          (wr w.D (w.G.degree (R.pos (t + 1) i)) (w.G.rev (R.pos (t + 1) i))
            (inner (R.lt (t + 1) i))
            (tCoLights (R.pos (t + 1)) (fun j => inner (R.lt (t + 1) j)) i)).2) := by
      simp only [reportRule, ite_eq_left (hrun t i), coLights_inner]
    refine ⟨?_, ?_⟩
    · rw [(R.hstep (t + 1) i).1, e]
    · rw [(R.hstep (t + 1) i).2, e, inner_wrap_label]
      rfl
  lab := R.lab
  hlab := R.hlab
  hlabk := R.hlabk
  label0 i := by
    exact label_run R 1 i
  hkn := R.hkn
  hconn := R.hconn

theorem log2_pos {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Nat.log2 n :=
  (Nat.le_log2 (by omega)).2 (by simpa using hn)

/-- The report: from the stable tree state, one common ready round with `treeCode`, every agent
back at its home. -/
theorem exists_treeReport :
    ∃ (rule : TRule 1) (ready : ∀ D, TMem 1 D → Option ℕ) (C : ℕ),
      ∀ (w : GraphAgentInstance) (k : ℕ) (R : PhaseRun rule w k)
          (par : Fin k → Option (Fin w.D)) (nch : Fin k → ℕ), 2 ≤ w.n →
        Function.Bijective (R.pos 0) → SpanTree w (R.pos 0) par nch →
        (∀ i, splitState (R.lt 0 i) = (par i, nch i)) →
        (∀ t i, Nat.size (R.lt t i).reg ≤ Nat.size (R.lt 0 i).reg
          + C * (w.D * Nat.log2 w.n) + C) ∧
        ∃ r ≤ C * (w.n * Nat.log2 w.n ^ 2) + C,
          (∀ i, R.pos r i = R.pos 0 i) ∧
          (∀ t < r, ∀ i, ready w.D (R.lt t i) = none) ∧
          (∀ i, ready w.D (R.lt r i) = some (treeCode (par i) (nch i))) := by
  obtain ⟨wr, wready, Cw, hW⟩ := TriangleSetupWidth.exists_widthCert
  refine ⟨reportRule wr, reportReady wready, 8 * Cw + 20, ?_⟩
  intro w k R par nch hn hbij htree hsplit
  have hk : 2 ≤ k := R.hkn ▸ hn
  -- the root and the degree bound
  obtain ⟨i0, hi0⟩ := htree.2.1.exists
  have hD : 0 < w.D := (root_child w _ par nch htree hk i0 hi0).2
  -- the entering registers are not running
  have hfresh : ∀ i, ¬ IsRun w.D (R.lt 0 i).reg := by
    intro i hr
    have h := (splitState_run _ hr).symm.trans (hsplit i)
    simp only [Prod.mk.injEq] at h
    exact absurd (root_child w _ par nch htree hk i h.1.symm).1 (by omega)
  let cd : Fin k → ℕ := fun i => treeCode (par i) (nch i)
  have step0 : ∀ i, reportRule wr w.D (w.G.degree (R.pos 0 i)) (w.G.rev (R.pos 0 i))
      (R.lt 0 i) (tCoLights (R.pos 0) (R.lt 0) i) =
      (wrap (cd i) (phaseLight w.D (cd i) (R.lt 0 i).label), .stay) := by
    intro i
    simp only [reportRule, ite_eq_right (hfresh i), hsplit i, cd]
  -- every later register is running with the code
  have hinv : ∀ t i, ∃ x, (R.lt (t + 1) i).reg = wrapReg w.D (cd i) x := by
    intro t
    induction t with
    | zero =>
      intro i
      rw [(R.hstep 0 i).2, step0 i]
      exact ⟨_, rfl⟩
    | succ t ih =>
      intro i
      obtain ⟨x, hx⟩ := ih i
      have hr : IsRun w.D (R.lt (t + 1) i).reg := hx ▸ isRun_wrapReg _ _ _
      rw [(R.hstep (t + 1) i).2]
      simp only [reportRule, ite_eq_left hr]
      rw [hx, codeOf_wrapReg]
      exact ⟨_, rfl⟩
  have hrun : ∀ t i, IsRun w.D (R.lt (t + 1) i).reg := fun t i => by
    obtain ⟨x, hx⟩ := hinv t i
    exact hx ▸ isRun_wrapReg _ _ _
  have hcode : ∀ t i, codeOf w.D (R.lt (t + 1) i).reg = cd i := fun t i => by
    obtain ⟨x, hx⟩ := hinv t i
    rw [hx, codeOf_wrapReg]
  have hreg : ∀ t i, (R.lt (t + 1) i).reg = wrapReg w.D (cd i) (innerOf w.D (R.lt (t + 1) i).reg) :=
    fun t i => by
      obtain ⟨x, hx⟩ := hinv t i
      rw [hx, innerOf_wrapReg]
  let P := innerRun R hrun
  have hpos1 : R.pos 1 = R.pos 0 := by
    funext i
    rw [(R.hstep 0 i).1, step0 i]
    rfl
  have hP0pos : P.pos 0 = R.pos 0 := hpos1
  have hP0 : ∀ i, P.lt 0 i = phaseLight w.D (cd i) (some (P.lab i)) := by
    intro i
    change inner (R.lt (0 + 1) i) = _
    rw [(R.hstep 0 i).2, step0 i, inner_wrap_label, label_run R 0 i]
    rfl
  obtain ⟨hB, r', hr', B, -, hhome, hquiet, hready⟩ :=
    hW w k P par nch hn (hP0pos ▸ hbij) (hP0pos ▸ htree) hP0
  -- arithmetic
  have hl := log2_pos hn
  set L := w.D * Nat.log2 w.n with hL
  have hDL : w.D ≤ L := by
    rw [hL]; exact Nat.le_mul_of_pos_right _ hl
  have hlogL : Nat.log2 w.n ≤ L := by
    rw [hL]; exact Nat.le_mul_of_pos_left _ hD
  refine ⟨?_, r' + 1, ?_, ?_, ?_, ?_⟩
  · intro t i
    cases t with
    | zero => omega
    | succ s =>
      set S := Cw * L + Cw with hS
      set s0 := S + 2 * L + 2 with hs0
      have hx : innerOf w.D (R.lt (s + 1) i).reg < 2 ^ S := by
        have := hB s i
        exact Nat.size_le.1 this
      have hD2 : w.D < 2 ^ s0 :=
        lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hnch : nch i < 2 ^ s0 := by
        have h1 := nch_le w _ par nch htree i
        have h2 : w.n < 2 ^ (Nat.log2 w.n + 1) := Nat.lt_log2_self
        have h3 : 2 ^ (Nat.log2 w.n + 1) ≤ 2 ^ s0 :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have := R.hkn
        omega
      have hc : cd i < 2 ^ (2 * s0) := treeCode_lt _ _ _ hD2 hnch
      have hx' : innerOf w.D (R.lt (s + 1) i).reg < 2 ^ (2 * s0) :=
        TriangleWidthGather.lt_lift hx (by omega)
      have hp : Nat.pair (cd i) (innerOf w.D (R.lt (s + 1) i).reg) < 2 ^ (2 * (2 * s0)) :=
        TriangleWidthGather.pair_lt hc hx'
      have hD3 : w.D + 1 ≤ 2 ^ (2 * (2 * s0)) :=
        lt_of_lt_of_le (Nat.lt_two_pow_self) (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hsum : w.D + 1 + Nat.pair (cd i) (innerOf w.D (R.lt (s + 1) i).reg)
          < 2 ^ (2 * (2 * s0) + 1) := by
        rw [pow_succ]; omega
      have hz : (0 : ℕ) < 2 ^ (2 * (2 * s0) + 1) := Nat.two_pow_pos _
      have hfin := TriangleWidthGather.pair_lt hsum hz
      rw [hreg s i]
      have hsz : Nat.size (wrapReg w.D (cd i) (innerOf w.D (R.lt (s + 1) i).reg))
          ≤ 2 * (2 * (2 * s0) + 1) := Nat.size_le.2 hfin
      have expand : (8 * Cw + 20) * L + (8 * Cw + 20) = 8 * (Cw * L) + 20 * L + 8 * Cw + 20 := by
        ring
      omega
  · have h1 : r' ≤ Cw * w.n + Cw := hr'
    have h2 : w.n ≤ w.n * Nat.log2 w.n ^ 2 :=
      Nat.le_mul_of_pos_right _ (by positivity)
    have h3 := Nat.mul_le_mul_left Cw h2
    have h4 : (8 * Cw + 20) * (w.n * Nat.log2 w.n ^ 2) ≥ Cw * (w.n * Nat.log2 w.n ^ 2) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · intro i
    have := hhome i
    change R.pos (r' + 1) i = R.pos (0 + 1) i at this
    rw [this, hpos1]
  · intro t ht i
    cases t with
    | zero => simp only [reportReady, ite_eq_right (hfresh i)]
    | succ s =>
      have hq := hquiet s (by omega) i
      change wready w.D (inner (R.lt (s + 1) i)) = none at hq
      simp only [reportReady, ite_eq_left (hrun s i), hq, Option.map_none]
  · intro i
    have hq := hready i
    change wready w.D (inner (R.lt (r' + 1) i)) = some B at hq
    simp only [reportReady, ite_eq_left (hrun r' i), hq, Option.map_some, hcode r' i, cd]

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleTreeReport

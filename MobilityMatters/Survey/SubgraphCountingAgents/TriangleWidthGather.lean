module

public import MobilityMatters.Survey.SubgraphCountingAgents.Shared.Helpers19
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupPhases

@[expose] public section

/-!
# convergecast of label width, subtree size and child ports

[Chand2026Triangle] §IV (Theorem 2(1), hub PDF p. 10): on a dispersed rooted spanning tree, the
agents convergecast their subtree sizes and label bit-lengths to the root.  A child all of whose
own children have reported visits its parent for one round, advertising its subtree size, the
maximum label width of its subtree and the port at the parent leading back to it; the parent,
still at home, aggregates the simultaneous reports exactly once (counts, sums, maxima and a `D`-bit
mask of the reverse ports).  The visitor returns through the reverse port and turns dormant (an
odd register `2 * pair mask 0 + 1`); the root publishes `2 * pair mask (pair B n) + 1` once all
its children have reported.  Initialisation is recognised by `mem.entry = none`; the internal
gather registers are even and carry the marker entry port `0`.

The proof follows an explicit schedule: the node `i` leaves at round `τ i = 1 + h i`, where `h` is
the height of its subtree (`fixF`, a fuel fixpoint that stabilises below the depth bound).

| source | Lean name | status |
|---|---|---|
| [Chand2026Triangle] §IV | `exists_widthGather` | PROVED |
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleWidthGather

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSetupPhases


/-! ### Bit masks and register bounds -/

/-- The bitwise or of a multiset of numbers. -/
def orF (s : Multiset ℕ) : ℕ := s.fold (· ||| ·) 0

/-- Bit `p` of the bitwise OR `orF s` is set exactly when some element `x` of the multiset `s` has bit `p` set. This characterises membership in the aggregated mask used to record reported reverse ports. -/
theorem testBit_orF (s : Multiset ℕ) (p : ℕ) :
    (orF s).testBit p = true ↔ ∃ x ∈ s, x.testBit p = true := by
  induction s using Multiset.induction_on with
  | empty => simp [orF]
  | cons a s ih =>
    simp only [orF, Multiset.fold_cons_left, Nat.testBit_or, Bool.or_eq_true] at ih ⊢
    rw [ih]
    simp

/-- If every element of `s` is below `2 ^ D`, then their bitwise OR `orF s` is also below `2 ^ D`. The hypothesis `h` bounds each element, so no bit at or above position `D` can appear in the OR. -/
theorem orF_lt {D : ℕ} (s : Multiset ℕ) (h : ∀ x ∈ s, x < 2 ^ D) : orF s < 2 ^ D := by
  induction s using Multiset.induction_on with
  | empty => simp [orF]
  | cons a s ih =>
    simp only [orF, Multiset.fold_cons_left] at ih ⊢
    exact Nat.or_lt_two_pow (h a (by simp)) (ih fun x hx => h x (by simp [hx]))

/-- For a finset `s` and values `f j`, bit `p` of `orF (s.val.map f)` is set exactly when some `j ∈ s` has bit `p` set in `f j`. This is the finset-indexed form of `testBit_orF`. -/
theorem testBit_orFS {ι : Type*} (s : Finset ι) (f : ι → ℕ) (p : ℕ) :
    (orF (s.val.map f)).testBit p = true ↔ ∃ j ∈ s, (f j).testBit p = true := by
  rw [testBit_orF]
  simp

/-- The OR of the values of `f` over `s` and over `t` equals the OR of the values of `f` over the union `s ∪ t`, for any finsets `s t` and function `f`. It follows by checking every bit via `testBit_orFS`. -/
theorem orFS_union {ι : Type*} [DecidableEq ι] (s t : Finset ι) (f : ι → ℕ) :
    orF (s.val.map f) ||| orF (t.val.map f) = orF ((s ∪ t).val.map f) := by
  apply Nat.eq_of_testBit_eq
  intro p
  rw [Bool.eq_iff_iff, Nat.testBit_or, Bool.or_eq_true, testBit_orFS, testBit_orFS,
    testBit_orFS]
  simp only [Finset.mem_union, or_and_right, exists_or]

/-- If `f j < 2 ^ D` for every `j ∈ s`, then the OR of the values `f j` over `s` is below `2 ^ D`. This is the finset-indexed form of `orF_lt`, applied to the multiset image `s.val.map f`. -/
theorem orFS_lt {ι : Type*} {D : ℕ} (s : Finset ι) (f : ι → ℕ) (h : ∀ j ∈ s, f j < 2 ^ D) :
    orF (s.val.map f) < 2 ^ D :=
  orF_lt _ fun x hx => by
    obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 hx
    exact h j hj

/-- Old name of the shared `pair_lt_two_pow`, kept only for `TriangleTreeReport` (task #4639). -/
alias pair_lt := pair_lt_two_pow

/-- A bound `a < 2 ^ s` persists when the exponent is enlarged: if `s ≤ s'`, then `a < 2 ^ s'`. Used to lift paired-field bounds to a common exponent when bounding register encodings. -/
theorem lt_lift {a s s' : ℕ} (h : a < 2 ^ s) (hs : s ≤ s') : a < 2 ^ s' :=
  lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hs)

/-- Every number of the form `2 * x + 1` is odd, so its remainder modulo `2` is `1`. This is why registers written as `2 * (paired payload) + 1` (for example `dormReg` and `finReg`) are recognised as odd. -/
theorem mod_two_mul_add (x : ℕ) : (2 * x + 1) % 2 = 1 := by omega

/-! ### The rule -/

/-- The marker entry port `0` of the internal gather registers. -/
def marker (D : ℕ) : Option (Fin D) := if h : 0 < D then some ⟨0, h⟩ else none

/-- A light with the marker entry port and the register `r`. -/
def setReg {D : ℕ} (l : TMem 1 D) (r : ℕ) : TMem 1 D := ⟨⟨marker D, 0⟩, l.label, r⟩

/-- The (even) register of an agent at home gathering reports. -/
def homeReg (cnt sz wd mask nch pc : ℕ) : ℕ :=
  2 * Nat.pair 0 (Nat.pair cnt (Nat.pair sz (Nat.pair wd (Nat.pair mask (Nat.pair nch pc)))))

/-- The (even) register of a visitor at its parent. -/
def visReg (sz wd mask back : ℕ) : ℕ :=
  2 * Nat.pair 1 (Nat.pair sz (Nat.pair wd (Nat.pair mask back)))

/-- The odd dormant register of a non-root. -/
def dormReg (mask : ℕ) : ℕ := 2 * Nat.pair mask 0 + 1

/-- The odd register published by the root. -/
def finReg (mask B n : ℕ) : ℕ := 2 * Nat.pair mask (Nat.pair B n) + 1

/-- The payload of an even register. -/
def vPay {D : ℕ} (c : TMem 1 D) : ℕ := (Nat.unpair (c.reg / 2)).2
/-- The advertised subtree size of a visitor. -/
def vSz {D : ℕ} (c : TMem 1 D) : ℕ := (Nat.unpair (vPay c)).1
/-- The advertised label width of a visitor. -/
def vWd {D : ℕ} (c : TMem 1 D) : ℕ := (Nat.unpair (Nat.unpair (vPay c)).2).1
/-- The mask bit of the reverse port of a visitor. -/
def vBit {D : ℕ} (c : TMem 1 D) : ℕ := 2 ^ (Nat.unpair (Nat.unpair (Nat.unpair (vPay c)).2).2).2

/-- An agent at home: aggregate the co-located reports, then report or publish. -/
def homeAct (D : ℕ) (rev : Fin D → Fin D) (l : TMem 1 D) (co : Multiset (TMem 1 D))
    (cnt sz wd mask nch pc : ℕ) : TMem 1 D × MobilityMatters.Graphs.AgentsRound.AgentAct (Fin D) :=
  if cnt + Multiset.card co = nch then
    if pc = 0 then
      (setReg l (finReg (mask ||| orF (co.map vBit)) (max (max wd (co.map vWd).sup) 1)
        (sz + (co.map vSz).sum)), .stay)
    else if h : pc - 1 < D then
      (setReg l (visReg (sz + (co.map vSz).sum) (max wd (co.map vWd).sup)
        (mask ||| orF (co.map vBit)) (rev ⟨pc - 1, h⟩).val), .leave ⟨pc - 1, h⟩)
    else (l, .stay)
  else
    (setReg l (homeReg (cnt + Multiset.card co) (sz + (co.map vSz).sum)
      (max wd (co.map vWd).sup) (mask ||| orF (co.map vBit)) nch pc), .stay)

/-- A visitor: go back through the stored port and turn dormant. -/
def visAct (D : ℕ) (l : TMem 1 D) (mask back : ℕ) : TMem 1 D × MobilityMatters.Graphs.AgentsRound.AgentAct (Fin D) :=
  if h : back < D then (setReg l (dormReg mask), .leave ⟨back, h⟩) else (l, .stay)

/-- The gather step on non-dispatched lights. -/
def gatherStep (D : ℕ) (rev : Fin D → Fin D) (l : TMem 1 D) (co : Multiset (TMem 1 D)) :
    TMem 1 D × MobilityMatters.Graphs.AgentsRound.AgentAct (Fin D) :=
  match l.mem.entry with
  | none =>
    (setReg l (homeReg 0 1 (Nat.size (l.label.getD 0)) 0 (Nat.unpair l.reg).2
      (Nat.unpair l.reg).1), .stay)
  | some _ =>
    if (Nat.unpair (l.reg / 2)).1 = 0 then
      let p := (Nat.unpair (l.reg / 2)).2
      homeAct D rev l co (Nat.unpair p).1 (Nat.unpair (Nat.unpair p).2).1
        (Nat.unpair (Nat.unpair (Nat.unpair p).2).2).1
        (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair p).2).2).2).1
        (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair p).2).2).2).2).1
        (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair p).2).2).2).2).2
    else
      let p := (Nat.unpair (l.reg / 2)).2
      visAct D l (Nat.unpair (Nat.unpair (Nat.unpair p).2).2).1
        (Nat.unpair (Nat.unpair (Nat.unpair p).2).2).2

/-- The rule transformer: odd registers with an entry port go to the broadcast rule. -/
def gatherRule (bc : TRule 1) : TRule 1 := fun D deg rev l co =>
  if l.mem.entry.isSome = true ∧ l.reg % 2 = 1 then bc D deg rev l co
  else gatherStep D rev l co

/-- If the light has an entry port (`h1`) and an odd register (`h2`), then `gatherRule bc` delegates to the broadcast rule `bc` rather than taking a gather step. The hypotheses are exactly the two conditions tested in the definition of `gatherRule`. -/
theorem gather_odd (bc : TRule 1) {D deg : ℕ} {rev : Fin D → Fin D} {l : TMem 1 D} {co}
    (h1 : l.mem.entry.isSome = true) (h2 : l.reg % 2 = 1) :
    gatherRule bc D deg rev l co = bc D deg rev l co := by
  simp [gatherRule, h1, h2]

/-- A light with no entry port (`h : l.mem.entry = none`) is initialised by `gatherRule bc`: it stays put and adopts `setReg l (homeReg 0 1 (Nat.size (l.label.getD 0)) 0 …)`, starting an even home register with count `0`, subtree size `1`, the label's bit-length as width, mask `0`, and child count and port code decoded from the old register by `Nat.unpair`. The broadcast rule `bc` is not used. -/
theorem gather_none (bc : TRule 1) {D deg : ℕ} {rev : Fin D → Fin D} {l : TMem 1 D} {co}
    (h : l.mem.entry = none) :
    gatherRule bc D deg rev l co = (setReg l (homeReg 0 1 (Nat.size (l.label.getD 0)) 0
      (Nat.unpair l.reg).2 (Nat.unpair l.reg).1), .stay) := by
  simp [gatherRule, gatherStep, h]

/-- If the light has an entry port `e` and its register is the even home encoding `homeReg cnt sz wd mask nch pc`, then `gatherRule bc` performs `homeAct` with those decoded fields: the agent aggregates the co-located reports in `co` and either reports, publishes, or continues gathering. The broadcast rule `bc` is not used, since `homeReg` is even. -/
theorem gather_home (bc : TRule 1) {D deg : ℕ} {rev : Fin D → Fin D} {l : TMem 1 D} {co}
    {e : Fin D} {cnt sz wd mask nch pc : ℕ} (he : l.mem.entry = some e)
    (hr : l.reg = homeReg cnt sz wd mask nch pc) :
    gatherRule bc D deg rev l co = homeAct D rev l co cnt sz wd mask nch pc := by
  simp [gatherRule, gatherStep, he, hr, homeReg]

/-- If the light has an entry port `e` and its register is the even visitor encoding `visReg sz wd mask back`, then `gatherRule bc` performs `visAct D l mask back`: the visitor goes back through the stored port `back` and turns dormant. The broadcast rule `bc` is not used, since `visReg` is even. -/
theorem gather_vis (bc : TRule 1) {D deg : ℕ} {rev : Fin D → Fin D} {l : TMem 1 D} {co}
    {e : Fin D} {sz wd mask back : ℕ} (he : l.mem.entry = some e)
    (hr : l.reg = visReg sz wd mask back) :
    gatherRule bc D deg rev l co = visAct D l mask back := by
  simp [gatherRule, gatherStep, he, hr, visReg]

/-- If each home field `cnt`, `sz`, `wd`, `mask`, `nch` and `pc` is below `2 ^ S` (hypotheses `h1`–`h6`), then the even register `homeReg cnt sz wd mask nch pc` is below `2 ^ (64 * S + 1)`. The bound follows by repeatedly pairing the fields and lifting each bound to the running exponent. -/
theorem homeReg_lt {S cnt sz wd mask nch pc : ℕ} (h1 : cnt < 2 ^ S) (h2 : sz < 2 ^ S)
    (h3 : wd < 2 ^ S) (h4 : mask < 2 ^ S) (h5 : nch < 2 ^ S) (h6 : pc < 2 ^ S) :
    homeReg cnt sz wd mask nch pc < 2 ^ (64 * S + 1) := by
  have h0 : (0 : ℕ) < 2 ^ S := by positivity
  have e1 := pair_lt_two_pow h5 h6
  have e2 := pair_lt_two_pow (lt_lift h4 (by omega : S ≤ 2 * S)) e1
  have e3 := pair_lt_two_pow (lt_lift h3 (by omega : S ≤ 2 * (2 * S))) e2
  have e4 := pair_lt_two_pow (lt_lift h2 (by omega : S ≤ 2 * (2 * (2 * S)))) e3
  have e5 := pair_lt_two_pow (lt_lift h1 (by omega : S ≤ 2 * (2 * (2 * (2 * S))))) e4
  have e6 := pair_lt_two_pow (lt_lift h0 (by omega : S ≤ 2 * (2 * (2 * (2 * (2 * S)))))) e5
  have e7 := lt_lift e6 (by omega : 2 * (2 * (2 * (2 * (2 * (2 * S))))) ≤ 64 * S)
  unfold homeReg
  rw [pow_succ]
  omega

/-- If `1 < 2 ^ S` and each visitor field `sz`, `wd`, `mask` and `back` is below `2 ^ S`, then the even visitor register `visReg sz wd mask back` is below `2 ^ (64 * S + 1)`. The proof pairs the fields and lifts each bound to a common exponent, as for `homeReg_lt`. -/
theorem visReg_lt {S sz wd mask back : ℕ} (h0 : 1 < 2 ^ S) (h2 : sz < 2 ^ S)
    (h3 : wd < 2 ^ S) (h4 : mask < 2 ^ S) (h5 : back < 2 ^ S) :
    visReg sz wd mask back < 2 ^ (64 * S + 1) := by
  have e1 := pair_lt_two_pow h4 h5
  have e2 := pair_lt_two_pow (lt_lift h3 (by omega : S ≤ 2 * S)) e1
  have e3 := pair_lt_two_pow (lt_lift h2 (by omega : S ≤ 2 * (2 * S))) e2
  have e4 := pair_lt_two_pow (lt_lift h0 (by omega : S ≤ 2 * (2 * (2 * S)))) e3
  have e7 := lt_lift e4 (by omega : 2 * (2 * (2 * (2 * S))) ≤ 64 * S)
  unfold visReg
  rw [pow_succ]
  omega

/-- If `mask < 2 ^ S`, then the odd dormant register `dormReg mask` is below `2 ^ (64 * S + 1)`. The proof pairs `mask` with `0` and lifts the resulting bound to the common exponent `64 * S`. -/
theorem dormReg_lt {S mask : ℕ} (h4 : mask < 2 ^ S) : dormReg mask < 2 ^ (64 * S + 1) := by
  have h0 : (0 : ℕ) < 2 ^ S := by positivity
  have e1 := lt_lift (pair_lt_two_pow h4 h0) (by omega : 2 * S ≤ 64 * S)
  unfold dormReg
  rw [pow_succ]
  omega

/-- If `mask`, `B` and `n` are each below `2 ^ S`, then the odd root register `finReg mask B n` is below `2 ^ (64 * S + 1)`. The proof pairs `B` with `n`, then `mask` with that pair, and lifts the bound to the common exponent `64 * S`. -/
theorem finReg_lt {S mask B n : ℕ} (h4 : mask < 2 ^ S) (h5 : B < 2 ^ S) (h6 : n < 2 ^ S) :
    finReg mask B n < 2 ^ (64 * S + 1) := by
  have e1 := pair_lt_two_pow h5 h6
  have e2 := pair_lt_two_pow (lt_lift h4 (by omega : S ≤ 2 * S)) e1
  have e3 := lt_lift e2 (by omega : 2 * (2 * S) ≤ 64 * S)
  unfold finReg
  rw [pow_succ]
  omega


/-! ### The tree and the schedule -/

/-- The data of a convergecast run. -/
structure Ctx where
  w : GraphAgentInstance
  k : ℕ
  home : Fin k → Fin w.n
  par : Fin k → Option (Fin w.D)
  nch : Fin k → ℕ
  lab : Fin k → ℕ
  depth : Fin k → ℕ
  N : ℕ

/-- A fuel fixpoint over the tree. -/
def fixF {k : ℕ} (c : Fin k → (Fin k → ℕ) → ℕ) : ℕ → Fin k → ℕ
  | 0 => fun _ => 0
  | f + 1 => fun i => c i (fixF c f)



/-- The children of `i`. -/
def Ctx.ch (X : Ctx) (i : Fin X.k) : Finset (Fin X.k) :=
  Finset.univ.filter fun j => ∃ q, X.par j = some q ∧ X.w.G.nbr (X.home j) q = X.home i

/-- The spanning-tree hypotheses. -/
structure Ctx.Hyp (X : Ctx) : Prop where
  bij : Function.Bijective X.home
  root_iff : ∀ i, X.par i = none ↔ X.depth i = 0
  valid : ∀ i q, X.par i = some q → q.val < X.w.G.degree (X.home i)
  up : ∀ i q, X.par i = some q →
    ∃ j, X.home j = X.w.G.nbr (X.home i) q ∧ X.depth i = X.depth j + 1
  uniq : ∃! i, X.par i = none
  nch_eq : ∀ i, X.nch i = (X.ch i).card
  depth_lt : ∀ i, X.depth i < X.N


/-- Membership in the child finset `X.ch i` is exactly the parent-pointer description: `j` is a child of `i` iff some port `q` has `X.par j = some q` and moving from `j`'s home node along port `q` reaches `i`'s home node. -/
theorem Ctx.mem_ch {X : Ctx} {i j : Fin X.k} :
    j ∈ X.ch i ↔ ∃ q, X.par j = some q ∧ X.w.G.nbr (X.home j) q = X.home i := by
  simp [ch]

/-- Under the spanning-tree hypotheses `H`, a child `j` of `i` (hypothesis `hj`) is one level deeper: `X.depth j = X.depth i + 1`. This follows from `H.up` applied to `j`'s parent port and injectivity of `X.home`. -/
theorem Ctx.depth_ch {X : Ctx} (H : X.Hyp) {i j : Fin X.k} (hj : j ∈ X.ch i) :
    X.depth j = X.depth i + 1 := by
  obtain ⟨q, hq, hnb⟩ := mem_ch.1 hj
  obtain ⟨j', hj', hd⟩ := H.up j q hq
  have : j' = i := H.bij.1 (hj'.trans hnb)
  subst this
  exact hd

/-- Under `H`, for a local update `c` that depends on the current values only through the children of `i` (hypothesis `hc`), the `X.N`-fuel fixpoint has stabilised: `fixF c X.N i` is one unfolding of `c` at `i` applied to the whole `X.N`-fuel fixpoint. The fuel suffices because every depth is below `X.N` and a child's depth is one more than its parent's. -/
theorem Ctx.fix_eq {X : Ctx} (H : X.Hyp) (c : Fin X.k → (Fin X.k → ℕ) → ℕ)
    (hc : ∀ i g g', (∀ j ∈ X.ch i, g j = g' j) → c i g = c i g') (i : Fin X.k) :
    fixF c X.N i = c i (fixF c X.N) := by
  have key : ∀ f i, X.N ≤ f + X.depth i → fixF c f i = fixF c (f + 1) i := by
    intro f
    induction f with
    | zero => intro i hi; have := H.depth_lt i; omega
    | succ f ih =>
      intro i hi
      show c i (fixF c f) = c i (fixF c (f + 1))
      apply hc
      intro j hj
      apply ih
      have := depth_ch H hj
      omega
  exact (key X.N i (by omega)).trans rfl

/-- Induction over the spanning tree under `H`: if `step` proves `P i` from `P j` for every child `j` of `i`, then `P i` holds for every agent `i`. The proof inducts on the remaining fuel `X.N - X.depth i`. -/
theorem Ctx.tree_ind {X : Ctx} (H : X.Hyp) {P : Fin X.k → Prop} (step : ∀ i, (∀ j ∈ X.ch i, P j) → P i) :
    ∀ i, P i := by
  have : ∀ m i, X.N ≤ m + X.depth i → P i := by
    intro m
    induction m with
    | zero => intro i hi; have := H.depth_lt i; omega
    | succ m ih =>
      intro i hi
      apply step
      intro j hj
      apply ih
      have := depth_ch H hj
      omega
  intro i
  exact this X.N i (by omega)

/-- Under `H`, the root is unique: if both `i` and `j` have no parent port (`X.par i = none` and `X.par j = none`), then `i = j`. This is the uniqueness part of `H.uniq`. -/
theorem Ctx.root_unique {X : Ctx} (H : X.Hyp) {i j : Fin X.k} (hi : X.par i = none) (hj : X.par j = none) :
    i = j := H.uniq.unique hi hj

/-- Under `H`, every non-root agent has a parent in the tree: if `X.par j = some q`, then the neighbour reached from `j`'s home node along port `q` is the home node of some agent `i`, and `j` is a child of `i`. -/
theorem Ctx.parent_exists {X : Ctx} (H : X.Hyp) {j : Fin X.k} {q} (hq : X.par j = some q) :
    ∃ i, j ∈ X.ch i := by
  obtain ⟨i, hi⟩ := H.bij.2 (X.w.G.nbr (X.home j) q)
  exact ⟨i, mem_ch.2 ⟨q, hq, hi.symm⟩⟩

/-- If `f` is non-decreasing from child to parent (hypothesis `hf`: `f j ≤ f i` whenever `j` is a child of `i`), then every value `f j` is at most the value `f ρ` at a root `ρ` with `X.par ρ = none`. The proof inducts on `X.depth j`, climbing from `j` to its parent. -/
theorem Ctx.anc_le {X : Ctx} (H : X.Hyp) (f : Fin X.k → ℕ) (hf : ∀ i, ∀ j ∈ X.ch i, f j ≤ f i)
    {ρ : Fin X.k} (hρ : X.par ρ = none) : ∀ j, f j ≤ f ρ := by
  have : ∀ d j, X.depth j = d → f j ≤ f ρ := by
    intro d
    induction d with
    | zero => intro j hj; rw [root_unique H ((H.root_iff j).2 hj) hρ]
    | succ d ih =>
      intro j hj
      cases hq : X.par j with
      | none => have := (H.root_iff j).1 hq; omega
      | some q =>
        obtain ⟨i, hi⟩ := parent_exists H hq
        have := depth_ch H hi
        exact (hf i j hi).trans (ih i (by omega))
  intro j
  exact this _ j rfl

/-- For any function `f` on the agents and a root `ρ` with `X.par ρ = none`, summing `f` over the children of every agent and adding `f ρ` once counts every agent exactly once: `∑ i, ∑ j ∈ X.ch i, f j + f ρ = ∑ j, f j`. Each non-root is the child of exactly one parent, and the root is a child of none. -/
theorem Ctx.sum_ch {X : Ctx} (H : X.Hyp) (f : Fin X.k → ℕ) {ρ : Fin X.k} (hρ : X.par ρ = none) :
    ∑ i, ∑ j ∈ X.ch i, f j + f ρ = ∑ j, f j := by
  have h1 : ∀ i, ∑ j ∈ X.ch i, f j = ∑ j, if j ∈ X.ch i then f j else 0 := fun i => by
    rw [← Finset.sum_filter]
    congr 1
    ext j
    simp
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
  have h2 : ∀ j, ∑ i, (if j ∈ X.ch i then f j else 0) = if X.par j = none then 0 else f j := by
    intro j
    cases hq : X.par j with
    | none =>
      simp only [ite_true]
      apply Finset.sum_eq_zero
      intro i _
      rw [ite_eq_right]
      rw [mem_ch]
      rintro ⟨q, hq', _⟩
      rw [hq] at hq'
      cases hq'
    | some q =>
      obtain ⟨i0, hi0⟩ := H.bij.2 (X.w.G.nbr (X.home j) q)
      have hiff : ∀ i, j ∈ X.ch i ↔ i0 = i := fun i => by
        rw [mem_ch]
        constructor
        · rintro ⟨q', hq', h⟩
          rw [hq] at hq'
          cases hq'
          exact H.bij.1 (hi0.trans h)
        · rintro rfl
          exact ⟨q, hq, hi0.symm⟩
      simp only [hiff, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      simp
  rw [Finset.sum_congr rfl fun j _ => h2 j]
  have hs : Finset.univ.filter (fun j => X.par j = none) = {ρ} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h; exact root_unique H h hρ
    · rintro rfl; exact hρ
  rw [Finset.sum_ite, hs,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => X.par j = none) f, hs]
  simp only [Finset.sum_const_zero, Finset.sum_singleton]
  omega

/-! Subtree values. -/


/-- The height of the subtree of `i`. -/
def Ctx.hgt (X : Ctx) : Fin X.k → ℕ := fixF (fun i g => (X.ch i).sup fun j => g j + 1) X.N
/-- The size of the subtree of `i`. -/
def Ctx.sz (X : Ctx) : Fin X.k → ℕ := fixF (fun i g => 1 + ∑ j ∈ X.ch i, g j) X.N
/-- The maximal label width in the subtree of `i`. -/
def Ctx.wd (X : Ctx) : Fin X.k → ℕ := fixF (fun i g => max (Nat.size (X.lab i)) ((X.ch i).sup g)) X.N
/-- The round at which `i` reports. -/
def Ctx.tau (X : Ctx) (i : Fin X.k) : ℕ := 1 + X.hgt i
/-- The port at the parent that leads back to `i`. -/
def Ctx.back (X : Ctx) (i : Fin X.k) : ℕ :=
  match X.par i with
  | some q => (X.w.G.rev (X.home i) q).val
  | none => 0
/-- The parent code of `treeCode`. -/
def Ctx.pcode (X : Ctx) (i : Fin X.k) : ℕ :=
  match X.par i with
  | some q => q.val + 1
  | none => 0
/-- The mask of the reverse ports of the children of `i`. -/
def Ctx.maskOf (X : Ctx) (i : Fin X.k) : ℕ := orF ((X.ch i).val.map fun j => 2 ^ X.back j)
/-- The children that have reported before round `t`. -/
def Ctx.acc (X : Ctx) (i : Fin X.k) (t : ℕ) : Finset (Fin X.k) := (X.ch i).filter fun j => X.tau j + 2 ≤ t
/-- The children visiting at round `t`. -/
def Ctx.arr (X : Ctx) (i : Fin X.k) (t : ℕ) : Finset (Fin X.k) := (X.ch i).filter fun j => X.tau j + 1 = t

/-- A light with the marker entry port. -/
def Ctx.mkL (X : Ctx) (i : Fin X.k) (r : ℕ) : TMem 1 X.w.D := ⟨⟨marker X.w.D, 0⟩, some (X.lab i), r⟩

/-- The initial light of agent `i`, before any gather step: a `phaseLight` carrying `treeCode (X.par i) (X.nch i)` as its register and `some (X.lab i)` as its label. -/
def Ctx.lt0 (X : Ctx) (i : Fin X.k) : TMem 1 X.w.D :=
  phaseLight X.w.D (treeCode (X.par i) (X.nch i)) (some (X.lab i))

/-- The expected light of agent `i` at round `t` while it is still at home. It is `X.mkL i` applied to the even `homeReg` aggregating the children in `X.acc i t` (those with `X.tau j + 2 ≤ t`): the number of such children, `1 + ∑ j ∈ X.acc i t, X.sz j`, the maximum of `Nat.size (X.lab i)` and the `X.wd` values of those children, the `orF` mask of `2 ^ X.back j` over them, and the stored `X.nch i` and `X.pcode i`. -/
def Ctx.homeL (X : Ctx) (i : Fin X.k) (t : ℕ) : TMem 1 X.w.D :=
  X.mkL i (homeReg (X.acc i t).card (1 + ∑ j ∈ X.acc i t, X.sz j)
    (max (Nat.size (X.lab i)) ((X.acc i t).sup X.wd))
    (orF ((X.acc i t).val.map fun j => 2 ^ X.back j)) (X.nch i) (X.pcode i))

/-- The expected light of agent `i` when it visits its parent: `X.mkL i` applied to the even `visReg` carrying the whole subtree data of `i`, namely `X.sz i`, `X.wd i`, `X.maskOf i` (the mask of the reverse ports of all children of `i`) and `X.back i`, the port at the parent leading back to `i`. -/
def Ctx.visL (X : Ctx) (i : Fin X.k) : TMem 1 X.w.D :=
  X.mkL i (visReg (X.sz i) (X.wd i) (X.maskOf i) (X.back i))

/-- The expected dormant light of agent `i` after it has returned home from its parent: `X.mkL i` applied to the odd `dormReg` of `X.maskOf i`, the mask of the reverse ports of the children of `i`. -/
def Ctx.dormL (X : Ctx) (i : Fin X.k) : TMem 1 X.w.D := X.mkL i (dormReg (X.maskOf i))

/-- The expected light published by the root: `X.mkL i` applied to the odd `finReg` of `X.maskOf i`, `max (X.wd i) 1` and `X.sz i`, i.e. the child-port mask, the subtree width (at least `1`) and the subtree size of `i`. -/
def Ctx.finL (X : Ctx) (i : Fin X.k) : TMem 1 X.w.D :=
  X.mkL i (finReg (X.maskOf i) (max (X.wd i) 1) (X.sz i))

/-- The expected light. -/
def Ctx.eLt (X : Ctx) (t : ℕ) (i : Fin X.k) : TMem 1 X.w.D :=
  if t = 0 then X.lt0 i
  else if t ≤ X.tau i then X.homeL i t
  else if t = X.tau i + 1 then (if X.par i = none then X.finL i else X.visL i)
  else X.dormL i

/-- The expected position. -/
def Ctx.ePos (X : Ctx) (t : ℕ) (i : Fin X.k) : Fin X.w.n :=
  match X.par i with
  | some q => if t = X.tau i + 1 then X.w.G.nbr (X.home i) q else X.home i
  | none => X.home i


/-- Under the spanning-tree hypotheses `H`, the fixpoint definition of `X.hgt` unfolds at `i`: the height of the subtree of `i` is the supremum over its children `j ∈ X.ch i` of `X.hgt j + 1` (the empty supremum `0` when `i` has no children). -/
theorem Ctx.hgt_eq {X : Ctx} (H : X.Hyp) (i : Fin X.k) : X.hgt i = (X.ch i).sup fun j => X.hgt j + 1 :=
  fix_eq H (fun i g => (X.ch i).sup fun j => g j + 1)
    (fun i g g' h => Finset.sup_congr rfl fun j hj => by rw [h j hj]) i

/-- Under the spanning-tree hypotheses `H`, the fixpoint definition of `X.sz` unfolds at `i`: the size of the subtree of `i` is `1` (for `i` itself) plus the sum of `X.sz j` over its children `j ∈ X.ch i`. -/
theorem Ctx.sz_eq {X : Ctx} (H : X.Hyp) (i : Fin X.k) : X.sz i = 1 + ∑ j ∈ X.ch i, X.sz j :=
  fix_eq H (fun i g => 1 + ∑ j ∈ X.ch i, g j) (fun i g g' h => by rw [Finset.sum_congr rfl h]) i

/-- Under the spanning-tree hypotheses `H`, the fixpoint definition of `X.wd` unfolds at `i`: the maximal label width in the subtree of `i` is the maximum of `Nat.size (X.lab i)` and the supremum of `X.wd j` over its children `j ∈ X.ch i`. -/
theorem Ctx.wd_eq {X : Ctx} (H : X.Hyp) (i : Fin X.k) :
    X.wd i = max (Nat.size (X.lab i)) ((X.ch i).sup X.wd) :=
  fix_eq H (fun i g => max (Nat.size (X.lab i)) ((X.ch i).sup g))
    (fun i g g' h => by rw [Finset.sup_congr rfl h]) i

/-- Under the spanning-tree hypotheses `H`, a root `ρ` with `X.par ρ = none` has subtree size `X.k`: the whole tree, since every agent lies in the subtree of the unique root. -/
theorem Ctx.sz_root {X : Ctx} (H : X.Hyp) {ρ : Fin X.k} (hρ : X.par ρ = none) : X.sz ρ = X.k := by
  have h := sum_ch H X.sz hρ
  have h2 : ∑ i, X.sz i = X.k + ∑ i, ∑ j ∈ X.ch i, X.sz j := by
    rw [Finset.sum_congr rfl fun i _ => sz_eq H i, Finset.sum_add_distrib]
    simp
  omega

/-- Under the spanning-tree hypotheses `H`, a child `j ∈ X.ch i` reports strictly before its parent: `X.tau j + 1 ≤ X.tau i`, where `X.tau i = 1 + X.hgt i`. This follows from `X.hgt i` being at least `X.hgt j + 1`. -/
theorem Ctx.tau_ch {X : Ctx} (H : X.Hyp) {i j : Fin X.k} (hj : j ∈ X.ch i) : X.tau j + 1 ≤ X.tau i := by
  unfold tau
  rw [hgt_eq H i]
  have := Finset.le_sup (f := fun j => X.hgt j + 1) hj
  omega

/-- Under the spanning-tree hypotheses `H`, if `i` has at least one child, some child `j ∈ X.ch i` attains the reporting bound: `X.tau j + 1 = X.tau i`. This is the child whose `X.hgt j + 1` attains the supremum defining `X.hgt i`. -/
theorem Ctx.tau_max {X : Ctx} (H : X.Hyp) {i : Fin X.k} (hne : (X.ch i).Nonempty) :
    ∃ j ∈ X.ch i, X.tau j + 1 = X.tau i := by
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup _ hne (fun j => X.hgt j + 1)
  refine ⟨j, hj, ?_⟩
  unfold tau
  rw [hgt_eq H i, he]
  omega

/-- Under the spanning-tree hypotheses `H`, a leaf `i` with `X.ch i = ∅` reports at round `1`: its height is the empty supremum `0`, so `X.tau i = 1 + X.hgt i = 1`. -/
theorem Ctx.tau_leaf {X : Ctx} (H : X.Hyp) {i : Fin X.k} (he : X.ch i = ∅) : X.tau i = 1 := by
  unfold tau
  rw [hgt_eq H i, he]
  simp

/-- Under the spanning-tree hypotheses `H`, every agent `i` has height strictly below its subtree size, `X.hgt i < X.sz i`: each child's `X.hgt j + 1` is at most `X.sz j`, and the supremum over children is at most the sum of the child sizes, which is `X.sz i - 1` by `Ctx.sz_eq`. -/
theorem Ctx.hgt_lt_sz {X : Ctx} (H : X.Hyp) : ∀ i, X.hgt i < X.sz i :=
  tree_ind H fun i ih => by
    rw [hgt_eq H i, sz_eq H i]
    have : ((X.ch i).sup fun j => X.hgt j + 1) ≤ ∑ j ∈ X.ch i, X.sz j :=
      Finset.sup_le fun j hj =>
        (ih j hj).trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj)
    omega

theorem Ctx.ePos_home {X : Ctx} {t : ℕ} {i : Fin X.k} (h : t ≠ X.tau i + 1) : X.ePos t i = X.home i := by
  unfold ePos
  split <;> simp [h]

theorem Ctx.ePos_root {X : Ctx} {t : ℕ} {i : Fin X.k} (h : X.par i = none) : X.ePos t i = X.home i := by
  unfold ePos
  rw [h]

theorem Ctx.nbr_ne_self {X : Ctx} (H : X.Hyp) {i : Fin X.k} {q} (hq : X.par i = some q) :
    X.w.G.nbr (X.home i) q ≠ X.home i := by
  intro h
  obtain ⟨j, hj, hd⟩ := H.up i q hq
  have : j = i := H.bij.1 (hj.trans h)
  subst this
  omega

/-- The lights co-located with an agent at home. -/
theorem Ctx.co_home {X : Ctx} (H : X.Hyp) {t : ℕ} {i : Fin X.k} (hh : X.ePos t i = X.home i) :
    tCoLights (X.ePos t) (X.eLt t) i = (X.arr i t).val.map (X.eLt t) := by
  unfold tCoLights
  congr 2
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, arr, mem_ch, hh]
  unfold ePos
  cases hq : X.par a with
  | none =>
    simp only [reduceCtorEq, false_and, exists_false, false_and, iff_false, not_and]
    intro hne h
    exact hne (H.bij.1 h)
  | some q =>
    simp only [Option.some.injEq, exists_eq_left']
    split_ifs with ht
    · constructor
      · rintro ⟨_, h⟩; exact ⟨h, ht.symm⟩
      · rintro ⟨h, _⟩
        refine ⟨?_, h⟩
        rintro rfl
        exact nbr_ne_self H hq h
    · constructor
      · rintro ⟨hne, h⟩; exact absurd (H.bij.1 h) hne
      · rintro ⟨_, h⟩; exact absurd h.symm ht

theorem Ctx.eLt_arr {X : Ctx} (_H : X.Hyp) {t : ℕ} {i j : Fin X.k} (hj : j ∈ X.arr i t) :
    X.eLt t j = X.visL j := by
  simp only [arr, Finset.mem_filter] at hj
  obtain ⟨hc, rfl⟩ := hj
  obtain ⟨q, hq, _⟩ := mem_ch.1 hc
  unfold eLt
  simp [hq]

theorem Ctx.arr_empty {X : Ctx} (H : X.Hyp) {t : ℕ} {i : Fin X.k} (ht : X.tau i < t) : X.arr i t = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro j hj
  simp only [arr, Finset.mem_filter] at hj
  have := tau_ch H hj.1
  omega

theorem Ctx.vSz_visL {X : Ctx} (j : Fin X.k) : vSz (X.visL j) = X.sz j := by
  simp [vSz, vPay, visL, mkL, visReg]
theorem Ctx.vWd_visL {X : Ctx} (j : Fin X.k) : vWd (X.visL j) = X.wd j := by
  simp [vWd, vPay, visL, mkL, visReg]
theorem Ctx.vBit_visL {X : Ctx} (j : Fin X.k) : vBit (X.visL j) = 2 ^ X.back j := by
  simp [vBit, vPay, visL, mkL, visReg]

theorem Ctx.acc_succ {X : Ctx} {i : Fin X.k} {t : ℕ} : X.acc i (t + 1) = X.acc i t ∪ X.arr i t := by
  ext j
  simp only [acc, arr, Finset.mem_union, Finset.mem_filter]
  rcases em (j ∈ X.ch i) with hc | hc
  · simp only [hc, true_and]
    constructor <;> intro h <;> omega
  · simp [hc]

theorem Ctx.acc_arr_disj {X : Ctx} {i : Fin X.k} {t : ℕ} : Disjoint (X.acc i t) (X.arr i t) := by
  rw [Finset.disjoint_left]
  intro j h1 h2
  simp only [acc, arr, Finset.mem_filter] at h1 h2
  omega

theorem Ctx.acc_all {X : Ctx} (H : X.Hyp) {i : Fin X.k} : X.acc i (X.tau i + 1) = X.ch i := by
  apply Finset.filter_true_of_mem
  intro j hj
  have := tau_ch H hj
  omega

theorem marker_eq {D : ℕ} (hD : 0 < D) : marker D = some ⟨0, hD⟩ := dite_eq_left hD

theorem Ctx.treeCode_eq {X : Ctx} (i : Fin X.k) : treeCode (X.par i) (X.nch i) = Nat.pair (X.pcode i) (X.nch i) := by
  unfold treeCode pcode
  cases X.par i <;> rfl

/-- One synchronous round of the schedule. -/
theorem Ctx.step {X : Ctx} (H : X.Hyp) (hD : 0 < X.w.D) (bc : TRule 1)
    (hbc : ∀ D deg (rev : Fin D → Fin D) (q : Fin D) (lab : Option ℕ) (m : ℕ),
      bc D deg rev ⟨⟨some q, 0⟩, lab, 2 * Nat.pair m 0 + 1⟩ 0 =
        (⟨⟨some q, 0⟩, lab, 2 * Nat.pair m 0 + 1⟩, .stay))
    {ρ : Fin X.k} (hρ : X.par ρ = none) (t : ℕ) (ht : t < X.tau ρ + 1) (i : Fin X.k) :
    tStepTo X.w.G (X.ePos t i) (gatherRule bc X.w.D (X.w.G.degree (X.ePos t i))
      (X.w.G.rev (X.ePos t i)) (X.eLt t i) (tCoLights (X.ePos t) (X.eLt t) i)).2 =
        X.ePos (t + 1) i ∧
    { (gatherRule bc X.w.D (X.w.G.degree (X.ePos t i)) (X.w.G.rev (X.ePos t i)) (X.eLt t i)
        (tCoLights (X.ePos t) (X.eLt t) i)).1 with label := (X.eLt t i).label } =
        X.eLt (t + 1) i := by
  have hm := marker_eq hD
  have htau : 1 ≤ X.tau i := by unfold tau; omega
  rcases Nat.eq_zero_or_pos t with rfl | htpos
  · -- initialisation
    have hp0 : X.ePos 0 i = X.home i := ePos_home (by omega)
    have hp1 : X.ePos 1 i = X.home i := ePos_home (by omega)
    have hl : X.eLt 0 i = X.lt0 i := by simp [eLt]
    have hl1 : X.eLt 1 i = X.homeL i 1 := by simp [eLt, htau]
    have hacc : X.acc i 1 = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro j hj
      simp only [acc, Finset.mem_filter] at hj
      omega
    rw [hl, gather_none bc (by simp [lt0, phaseLight])]
    refine ⟨by simp [tStepTo, hp0, hp1], ?_⟩
    rw [hl1]
    simp [setReg, lt0, phaseLight, homeL, mkL, hacc, treeCode_eq, orF]
  by_cases hle : t ≤ X.tau i
  · -- at home, gathering
    have hp : X.ePos t i = X.home i := ePos_home (by omega)
    have hl : X.eLt t i = X.homeL i t := by simp [eLt, hle]; omega
    have hco : tCoLights (X.ePos t) (X.eLt t) i = (X.arr i t).val.map X.visL := by
      rw [co_home H hp]
      exact Multiset.map_congr rfl fun j hj => eLt_arr H (Finset.mem_def.2 hj)
    rw [hco, hl, gather_home bc (e := ⟨0, hD⟩) (by simp [homeL, mkL, hm]) rfl]
    have hcard : Multiset.card ((X.arr i t).val.map X.visL) = (X.arr i t).card := by simp
    have hsum : (((X.arr i t).val.map X.visL).map vSz).sum = ∑ j ∈ X.arr i t, X.sz j := by
      rw [Multiset.map_map, Finset.sum_eq_multiset_sum]
      congr 1
      exact Multiset.map_congr rfl fun j _ => vSz_visL j
    have hsup : (((X.arr i t).val.map X.visL).map vWd).sup = (X.arr i t).sup X.wd := by
      rw [Multiset.map_map, Finset.sup_def]
      congr 1
      exact Multiset.map_congr rfl fun j _ => vWd_visL j
    have hor : orF (((X.arr i t).val.map X.visL).map vBit) =
        orF ((X.arr i t).val.map fun j => 2 ^ X.back j) := by
      rw [Multiset.map_map]
      congr 1
      exact Multiset.map_congr rfl fun j _ => vBit_visL j
    have hc' : (X.acc i t).card + (X.arr i t).card = (X.acc i (t + 1)).card := by
      rw [acc_succ, Finset.card_union_of_disjoint acc_arr_disj]
    have hs' : 1 + ∑ j ∈ X.acc i t, X.sz j + ∑ j ∈ X.arr i t, X.sz j =
        1 + ∑ j ∈ X.acc i (t + 1), X.sz j := by
      rw [acc_succ, Finset.sum_union acc_arr_disj]
      ring
    have hw' : max (max (Nat.size (X.lab i)) ((X.acc i t).sup X.wd)) ((X.arr i t).sup X.wd) =
        max (Nat.size (X.lab i)) ((X.acc i (t + 1)).sup X.wd) := by
      rw [acc_succ, Finset.sup_union]
      simp [max_assoc]
    have hm' : orF ((X.acc i t).val.map fun j => 2 ^ X.back j) |||
        orF ((X.arr i t).val.map fun j => 2 ^ X.back j) =
        orF ((X.acc i (t + 1)).val.map fun j => 2 ^ X.back j) := by
      rw [acc_succ, orFS_union]
    unfold homeAct
    rw [hcard, hsum, hsup, hor, hc', hs', hw', hm']
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · -- not yet complete
      have hne : (X.acc i (t + 1)).card ≠ X.nch i := by
        rw [H.nch_eq]
        have hch : (X.ch i).Nonempty := by
          rw [Finset.nonempty_iff_ne_empty]
          intro he
          have := tau_leaf H he
          omega
        obtain ⟨j, hj, hj'⟩ := tau_max H hch
        apply ne_of_lt
        apply Finset.card_lt_card
        refine ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
        have := hsub hj
        simp only [acc, Finset.mem_filter] at this
        omega
      rw [ite_eq_right hne]
      have hp' : X.ePos (t + 1) i = X.home i := ePos_home (by omega)
      have hl' : X.eLt (t + 1) i = X.homeL i (t + 1) := by simp [eLt]; omega
      refine ⟨by simp [tStepTo, hp, hp'], ?_⟩
      rw [hl']
      simp [setReg, homeL, mkL]
    · -- complete: report or publish
      subst heq
      rw [acc_all H, ← H.nch_eq, ite_eq_left rfl, ← sz_eq H, ← wd_eq H]
      have hmask : orF ((X.ch i).val.map fun j => 2 ^ X.back j) = X.maskOf i := rfl
      rw [hmask]
      cases hq : X.par i with
      | none =>
        have hpc : X.pcode i = 0 := by simp [pcode, hq]
        rw [ite_eq_left hpc]
        have hl' : X.eLt (X.tau i + 1) i = X.finL i := by simp [eLt, hq]
        refine ⟨by simp [tStepTo, hp, ePos_root hq], ?_⟩
        rw [hl']
        simp [setReg, finL, mkL, homeL]
      | some q =>
        have hpc : X.pcode i = q.val + 1 := by simp [pcode, hq]
        have hq' : X.pcode i - 1 < X.w.D := by rw [hpc]; simp
        rw [ite_eq_right (by omega), dite_eq_left hq']
        have hfin : (⟨X.pcode i - 1, hq'⟩ : Fin X.w.D) = q := by
          ext; simp [hpc]
        rw [hfin]
        have hl' : X.eLt (X.tau i + 1) i = X.visL i := by simp [eLt, hq]
        have hp' : X.ePos (X.tau i + 1) i = X.w.G.nbr (X.home i) q := by simp [ePos, hq]
        refine ⟨by simp [tStepTo, hp, hp'], ?_⟩
        rw [hl', hp]
        simp [setReg, visL, mkL, homeL, back, hq]
  by_cases hv : t = X.tau i + 1
  · -- visiting the parent
    subst hv
    cases hq : X.par i with
    | none =>
      have := root_unique H hq hρ
      subst this
      omega
    | some q =>
      have hl : X.eLt (X.tau i + 1) i = X.visL i := by simp [eLt, hq]
      have hp : X.ePos (X.tau i + 1) i = X.w.G.nbr (X.home i) q := by simp [ePos, hq]
      have hp' : X.ePos (X.tau i + 1 + 1) i = X.home i := ePos_home (by omega)
      have hl' : X.eLt (X.tau i + 1 + 1) i = X.dormL i := by simp [eLt]
      rw [hl, gather_vis bc (e := ⟨0, hD⟩) (by simp [visL, mkL, hm]) rfl]
      have hb : X.back i < X.w.D := by simp [back, hq]
      have hbq : (⟨X.back i, hb⟩ : Fin X.w.D) = X.w.G.rev (X.home i) q := by
        ext; simp [back, hq]
      unfold visAct
      rw [dite_eq_left hb, hbq, hp, hp', hl']
      refine ⟨?_, by simp [setReg, visL, dormL, mkL]⟩
      simp only [tStepTo]
      exact X.w.G.rev_spec _ _ (H.valid i q hq)
  · -- dormant
    have hgt2 : X.tau i + 1 < t := by omega
    cases hq : X.par i with
    | none =>
      have := root_unique H hq hρ
      subst this
      omega
    | some q =>
      have hp : X.ePos t i = X.home i := ePos_home (by omega)
      have hp' : X.ePos (t + 1) i = X.home i := ePos_home (by omega)
      have hl : X.eLt t i = X.dormL i := by
        unfold eLt; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have hl' : X.eLt (t + 1) i = X.dormL i := by
        unfold eLt; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have hco : tCoLights (X.ePos t) (X.eLt t) i = 0 := by
        rw [co_home H hp, arr_empty H (by omega)]
        simp
      have hdl : X.dormL i = ⟨⟨some ⟨0, hD⟩, 0⟩, some (X.lab i), 2 * Nat.pair (X.maskOf i) 0 + 1⟩ := by
        simp [dormL, mkL, dormReg, hm]
      rw [hco, hl, hl', hp, hp', hdl,
        gather_odd bc (by simp) (mod_two_mul_add _), hbc]
      exact ⟨rfl, rfl⟩


theorem exists_widthGather :
    ∃ (gather : TRule 1 → TRule 1) (C : ℕ),
      ∀ (broadcast : TRule 1), (∀ D deg (rev : Fin D → Fin D) (q : Fin D) (lab : Option ℕ) (m : ℕ),
      broadcast D deg rev ⟨⟨some q, 0⟩, lab, 2 * Nat.pair m 0 + 1⟩ 0 =
        (⟨⟨some q, 0⟩, lab, 2 * Nat.pair m 0 + 1⟩, .stay)) →
      let rule := gather broadcast
      (∀ D deg (rev : Fin D → Fin D) (l : TMem 1 D) co,
      l.mem.entry.isSome = true → l.reg % 2 = 1 →
      rule D deg rev l co = broadcast D deg rev l co) ∧
      ∀ (w : GraphAgentInstance) (k : ℕ) (R : PhaseRun rule w k)
      (par : Fin k → Option (Fin w.D)) (nch : Fin k → ℕ), 2 ≤ w.n →
        Function.Bijective (R.pos 0) → SpanTree w (R.pos 0) par nch →
        (∀ i, R.lt 0 i = phaseLight w.D (treeCode (par i) (nch i)) (some (R.lab i))) →
        ∃ r ≤ C * w.n + C, ∃ (B : ℕ) (mask : Fin k → ℕ), WidthOk w.n B R.lab ∧
          (∀ t ≤ r, ∀ i, Nat.size (R.lt t i).reg ≤ C * (w.D * Nat.log2 w.n) + C) ∧
          (∀ i, R.pos r i = R.pos 0 i) ∧
          (∀ t < r, ∀ i, (R.lt t i).mem.entry.isSome = false ∨
            (R.lt t i).reg % 2 ≠ 1 ∨ ∃ m, (R.lt t i).reg = 2 * Nat.pair m 0 + 1) ∧
          (∀ i, mask i < 2 ^ w.D) ∧
          (∀ i (p : Fin w.D), (mask i).testBit p.val = true ↔
      ∃ j q, par j = some q ∧ w.G.nbr (R.pos r j) q = R.pos r i ∧
        w.G.rev (R.pos r j) q = p) ∧
          (∀ i, ∃ p : Fin w.D, R.lt r i =
      ⟨⟨some p, 0⟩, some (R.lab i),
        2 * Nat.pair (mask i) (if par i = none then Nat.pair B w.n else 0) + 1⟩) := by
  refine ⟨gatherRule, 500, fun bc hbc => ⟨fun D deg rev l co h1 h2 => gather_odd bc h1 h2, ?_⟩⟩
  intro w k R par nch hn hbij hspan h0
  obtain ⟨⟨depth, hdepth⟩, huniq, hnch⟩ := hspan
  let X : Ctx := ⟨w, k, R.pos 0, par, nch, R.lab, depth, Finset.univ.sup depth + 1⟩
  have H : X.Hyp :=
    { bij := hbij
      root_iff := fun i => (hdepth i).1
      valid := fun i q hq => ((hdepth i).2 q hq).1
      up := fun i q hq => ((hdepth i).2 q hq).2
      uniq := huniq
      nch_eq := hnch
      depth_lt := fun i => Nat.lt_succ_of_le (Finset.le_sup (f := depth) (Finset.mem_univ i)) }
  obtain ⟨ρ, hρ, -⟩ := huniq
  have hkn : k = w.n := R.hkn
  -- the degree bound is positive
  have hD : 0 < w.D := by
    have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp
    have : ∃ j : Fin k, j ≠ ρ := by
      by_cases h : (⟨0, by omega⟩ : Fin k) = ρ
      · exact ⟨⟨1, by omega⟩, fun h' => h01 (h.trans h'.symm)⟩
      · exact ⟨_, h⟩
    obtain ⟨j, hj⟩ := this
    cases hq : par j with
    | none => exact absurd (Ctx.root_unique H hq hρ) hj
    | some q => exact q.pos
  -- the run follows the schedule
  have hrun : ∀ t ≤ X.tau ρ + 1, R.pos t = X.ePos t ∧ R.lt t = X.eLt t := by
    intro t
    induction t with
    | zero =>
      intro _
      constructor
      · funext i
        exact (Ctx.ePos_home (X := X) (by omega)).symm
      · funext i
        rw [h0 i]
        simp [Ctx.eLt, Ctx.lt0, X]
    | succ t ih =>
      intro ht
      obtain ⟨hp, hl⟩ := ih (by omega)
      have hs := fun i => Ctx.step H hD bc hbc hρ t (by omega) i
      constructor
      · funext i
        rw [(R.hstep t i).1, hp, hl]
        exact (hs i).1
      · funext i
        rw [(R.hstep t i).2, hp, hl]
        exact (hs i).2
  obtain ⟨hpr, hlr⟩ := hrun _ le_rfl
  have hm := marker_eq hD
  -- tree facts
  have hszk : X.sz ρ = k := Ctx.sz_root H hρ
  have hhgt := Ctx.hgt_lt_sz H ρ
  have hsz_le : ∀ j, X.sz j ≤ k := fun j => hszk ▸ Ctx.anc_le H X.sz (fun i j hj => by
    rw [Ctx.sz_eq H i]
    have := Finset.single_le_sum (f := X.sz) (fun _ _ => Nat.zero_le _) hj
    omega) hρ j
  have htau_nr : ∀ j, X.par j ≠ none → X.tau j + 1 ≤ X.tau ρ := by
    intro j hj
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 hj
    obtain ⟨i, hi⟩ := Ctx.parent_exists H hq
    exact (Ctx.tau_ch H hi).trans (Ctx.anc_le H X.tau (fun i j hj => by
      have := Ctx.tau_ch H hj; omega) hρ i)
  have hposr : ∀ j, X.ePos (X.tau ρ + 1) j = X.home j := by
    intro j
    by_cases hj : X.par j = none
    · exact Ctx.ePos_root hj
    · exact Ctx.ePos_home (by have := htau_nr j hj; omega)
  have hnch : ∀ i, X.nch i ≤ k := fun i => by
    rw [H.nch_eq]
    exact (Finset.card_le_univ _).trans (by simp [X])
  have hback : ∀ j, X.back j < w.D := fun j => by
    unfold Ctx.back
    split
    · exact Fin.isLt _
    · exact hD
  have hpc : ∀ j, X.pcode j ≤ w.D := fun j => by
    unfold Ctx.pcode
    split
    · exact Fin.isLt _
    · exact Nat.zero_le _
  have hmask : ∀ i, X.maskOf i < 2 ^ w.D := fun i =>
    orFS_lt _ _ fun j _ => Nat.pow_lt_pow_right (by norm_num) (hback j)
  -- widths
  set L := Nat.log2 w.n with hLdef
  have hnL : w.n < 2 ^ (L + 1) := Nat.lt_log2_self
  have hL1 : 1 ≤ L := by
    by_contra h
    have : L = 0 := by omega
    rw [this] at hnL
    omega
  have hlab : ∀ i, Nat.size (X.lab i) ≤ 2 * L + 3 := by
    intro i
    rw [Nat.size_le]
    have h1 : X.lab i < k + k ^ 2 := R.hlabk i
    have h2 : k < 2 ^ (L + 1) := hkn ▸ hnL
    have h3 : 2 ^ (2 * L + 3) = 2 ^ (L + 1) * 2 ^ (L + 1) * 2 := by ring
    rw [h3]
    nlinarith
  have hwd : ∀ i, X.wd i ≤ 2 * L + 3 := Ctx.tree_ind H fun i ih => by
    rw [Ctx.wd_eq H i]
    exact max_le (hlab i) (Finset.sup_le ih)
  have hlab_wd : ∀ i, Nat.size (X.lab i) ≤ X.wd i := fun i => by
    rw [Ctx.wd_eq H i]
    exact le_max_left _ _
  have hwd_root : ∀ i, X.wd i ≤ X.wd ρ := Ctx.anc_le H X.wd (fun i j hj => by
    rw [Ctx.wd_eq H i]
    exact le_max_of_le_right (Finset.le_sup (f := X.wd) hj)) hρ
  -- register bounds
  set S := w.D + 2 * L + 4 with hSdef
  have hkS : ∀ x, x ≤ k → x < 2 ^ S := fun x hx =>
    lt_lift (lt_of_le_of_lt hx (hkn ▸ hnL)) (by omega)
  have hLS : ∀ x, x ≤ 2 * L + 3 → x < 2 ^ S := fun x hx =>
    lt_lift (lt_of_le_of_lt hx (show 2 * L + 3 < 2 ^ (2 * L + 3) from Nat.lt_two_pow_self))
      (by omega)
  have hDS : ∀ x, x ≤ w.D → x < 2 ^ S := fun x hx =>
    lt_lift (lt_of_le_of_lt hx (show w.D < 2 ^ w.D from Nat.lt_two_pow_self)) (by omega)
  have hMS : ∀ x, x < 2 ^ w.D → x < 2 ^ S := fun x hx => lt_lift hx (by omega)
  have h1S : 1 < 2 ^ S := Nat.one_lt_two_pow (by omega)
  have hreg : ∀ t i, (X.eLt t i).reg < 2 ^ (64 * S + 1) := by
    intro t i
    unfold Ctx.eLt
    split_ifs with h0 h1 h2 h3
    · simp only [Ctx.lt0, phaseLight, Ctx.treeCode_eq]
      exact lt_lift (pair_lt_two_pow (hDS _ (hpc i)) (hkS _ (hnch i))) (by omega)
    · simp only [Ctx.homeL, Ctx.mkL]
      have hsub : X.acc i t ⊆ X.ch i := Finset.filter_subset _ _
      apply homeReg_lt
      · exact hkS _ ((Finset.card_le_card hsub).trans (H.nch_eq i ▸ hnch i))
      · apply hkS
        have := Finset.sum_le_sum_of_subset (f := X.sz) hsub
        have := Ctx.sz_eq H i
        have := hsz_le i
        omega
      · exact hLS _ (max_le (hlab i) (Finset.sup_le fun j _ => hwd j))
      · exact hMS _ (orFS_lt _ _ fun j _ => Nat.pow_lt_pow_right (by norm_num) (hback j))
      · exact hkS _ (hnch i)
      · exact hDS _ (hpc i)
    · simp only [Ctx.finL, Ctx.mkL]
      exact finReg_lt (hMS _ (hmask i)) (hLS _ (max_le (hwd i) (by omega))) (hkS _ (hsz_le i))
    · simp only [Ctx.visL, Ctx.mkL]
      exact visReg_lt h1S (hkS _ (hsz_le i)) (hLS _ (hwd i)) (hMS _ (hmask i))
        (hDS _ (hback i).le)
    · simp only [Ctx.dormL, Ctx.mkL]
      exact dormReg_lt (hMS _ (hmask i))
  have hDL1 : w.D ≤ w.D * L := Nat.le_mul_of_pos_right _ hL1
  have hDL2 : L ≤ w.D * L := Nat.le_mul_of_pos_left _ hD
  refine ⟨X.tau ρ + 1, ?_, max (X.wd ρ) 1, X.maskOf, ?_, ?_, ?_, ?_, hmask, ?_, ?_⟩
  · have : X.tau ρ = 1 + X.hgt ρ := rfl
    omega
  · refine ⟨by omega, ?_, fun i => (hlab_wd i).trans ((hwd_root i).trans (le_max_left _ _))⟩
    have := hwd ρ
    omega
  · intro t _ i
    rw [(hrun t (by omega)).2]
    have := Nat.size_le.2 (hreg t i)
    omega
  · intro i
    rw [hpr]
    exact hposr i
  · intro t ht i
    rw [(hrun t ht.le).2]
    unfold Ctx.eLt
    split_ifs with h0 h1 h2 h3
    · left
      simp [Ctx.lt0, phaseLight]
    · right; left
      simp [Ctx.homeL, Ctx.mkL, homeReg]
    · exfalso
      have := Ctx.root_unique H h3 hρ
      subst this
      omega
    · right; left
      simp [Ctx.visL, Ctx.mkL, visReg]
    · right; right
      exact ⟨X.maskOf i, rfl⟩
  · intro i p
    rw [hpr]
    simp only [hposr]
    unfold Ctx.maskOf
    rw [testBit_orFS]
    simp only [Nat.testBit_two_pow, decide_eq_true_eq]
    constructor
    · rintro ⟨j, hj, hb⟩
      obtain ⟨q, hq, hn⟩ := Ctx.mem_ch.1 hj
      refine ⟨j, q, hq, hn, Fin.ext ?_⟩
      rw [← hb]
      unfold Ctx.back
      rw [hq]
    · rintro ⟨j, q, hq, hn, hr⟩
      refine ⟨j, Ctx.mem_ch.2 ⟨q, hq, hn⟩, ?_⟩
      have hq' : X.par j = some q := hq
      unfold Ctx.back
      rw [hq', ← hr]
  · intro i
    refine ⟨⟨0, hD⟩, ?_⟩
    rw [hlr]
    by_cases hq : par i = none
    · have := Ctx.root_unique H hq hρ
      subst this
      have hq' : X.par i = none := hq
      have he : X.eLt (X.tau i + 1) i = X.finL i := by simp [Ctx.eLt, hq']
      rw [he, ite_eq_left hq]
      show (⟨⟨marker w.D, 0⟩, some (R.lab i), finReg (X.maskOf i) (max (X.wd i) 1) (X.sz i)⟩ :
        TMem 1 w.D) = _
      rw [hm, hszk.trans hkn]
      rfl
    · have he : X.eLt (X.tau ρ + 1) i = X.dormL i := by
        have := htau_nr i hq
        unfold Ctx.eLt
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      rw [he, ite_eq_right hq]
      show (⟨⟨marker w.D, 0⟩, some (R.lab i), dormReg (X.maskOf i)⟩ : TMem 1 w.D) = _
      rw [hm]
      rfl

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleWidthGather

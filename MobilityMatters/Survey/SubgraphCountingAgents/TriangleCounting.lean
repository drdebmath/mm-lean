module

public import MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery

@[expose] public section

/-!
# count ordered common neighbours using a second sweep

| source | Lean name | status |
|---|---|---|
| [Chand2026Triangle] §V-B | `exists_counting` | PROVED |

The protocol (`cntRule`) reuses the slot schedule of `TriangleDiscovery`: slot `s` of rounds
`2s, 2s+1` is indexed by a port `p`, a bit `b < B` and a polarity, `s = p·2B + 2b + pol`. In
round `2s` an agent whose label has bit `b` equal to `pol` leaves through its valid port `p`;
the others stay home. In round `2s+1` the visitor reads the unique co-located agent whose bit `b`
differs from `pol` (the stationary home agent `u`), takes its label and its packed neighbour set,
and, only when `b` is the first bit at which the two labels differ (so each directed edge is
consumed once), adds the number of common neighbour labels `z` with `ID(u) < z`. It then returns.
After `4·D·B` rounds the registers freeze and `cntOut` exposes the sum, which is the number of
ordered pairs of adjacent neighbours (`orderedPairs`).
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleCounting

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases

/-! ## The protocol -/

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
/-- The register: counter, width, own packed set, return port (`0` at home) and count. -/
def enc5 (c B code ret acc : ℕ) : ℕ :=
  Nat.pair c (Nat.pair B (Nat.pair code (Nat.pair ret acc)))

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
/-- The state read off a light; a fresh light holds `pair B code` in its register. -/
def cst {D : ℕ} (l : TMem 1 D) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  match l.mem.entry with
  | none => (0, (Nat.unpair l.reg).1, (Nat.unpair l.reg).2, 0, 0)
  | some _ => ((Nat.unpair l.reg).1, (Nat.unpair (Nat.unpair l.reg).2).1,
      (Nat.unpair (Nat.unpair (Nat.unpair l.reg).2).2).1,
      (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair l.reg).2).2).2).1,
      (Nat.unpair (Nat.unpair (Nat.unpair (Nat.unpair l.reg).2).2).2).2)

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
/-- A started light. -/
def mkC {D : ℕ} (hD : 0 < D) (label : Option ℕ) (c B code ret acc : ℕ) : TMem 1 D :=
  ⟨⟨some ⟨0, hD⟩, 0⟩, label, enc5 c B code ret acc⟩

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
/-- One plus the pair (label, packed set) of a co-located agent whose bit differs from the
polarity (the home agent), or `0`. -/
def readHome {D : ℕ} (B s : ℕ) (m : Multiset (TMem 1 D)) : ℕ :=
  (m.map fun l => if (labOf l).testBit (bitAt B s) ≠ pol s then
    Nat.pair (labOf l) (cst l).2.2.1 + 1 else 0).sup

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
/-- `b` is the first bit at which `x` and `y` may differ. -/
abbrev firstC (b x y : ℕ) : Prop := ∀ b' < b, x.testBit b' = y.testBit b'

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
/-- Common neighbour labels above `x`. -/
def cntC (B mine x theirs : ℕ) : ℕ :=
  ((unpack B mine ∩ unpack B theirs).filter (x < ·)).card

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
/-- The count after reading `h` in slot `s`. -/
def addC (B s code acc : ℕ) (label : Option ℕ) (h : ℕ) : ℕ :=
  if h ≠ 0 ∧ firstC (bitAt B s) (Nat.unpair (h - 1)).1 (label.getD 0) then
    acc + cntC B code (Nat.unpair (h - 1)).1 (Nat.unpair (h - 1)).2
  else acc

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
/-- One unfrozen step from the state `(c, B, code, ret, acc)`. -/
def ccore (D : ℕ) (hD : 0 < D) (deg : ℕ) (rev : Fin D → Fin D) (label : Option ℕ)
    (others : Multiset (TMem 1 D)) (c B code ret acc : ℕ) :
    TMem 1 D × MobilityMatters.Graphs.AgentsRound.AgentAct (Fin D) :=
  if c % 2 = 0 then
    if portIdx D B (c / 2) < deg ∧ (label.getD 0).testBit (bitAt B (c / 2)) = pol (c / 2) then
      (mkC hD label (c + 1) B code ((rev ⟨portIdx D B (c / 2), Nat.mod_lt _ hD⟩).val + 1) acc,
        .leave ⟨portIdx D B (c / 2), Nat.mod_lt _ hD⟩)
    else (mkC hD label (c + 1) B code 0 acc, .stay)
  else if ret = 0 then (mkC hD label (c + 1) B code 0 acc, .stay)
  else
    (mkC hD label (c + 1) B code 0 (addC B (c / 2) code acc label (readHome B (c / 2) others)),
      .leave ⟨(ret - 1) % D, Nat.mod_lt _ hD⟩)

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
/-- The counting rule; it freezes after `4·D·B` rounds. -/
def cntRule : TRule 1 := fun D deg rev l others =>
  if hD : 0 < D then
    if 4 * (D * (cst l).2.1) ≤ (cst l).1 then (l, .stay)
    else ccore D hD deg rev l.label others (cst l).1 (cst l).2.1 (cst l).2.2.1
      (cst l).2.2.2.1 (cst l).2.2.2.2
  else (l, .stay)

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
/-- The output: the count, once the sweep is over. -/
def cntOut (D : ℕ) (l : TMem 1 D) : Option ℕ :=
  if (cst l).1 = 4 * (D * (cst l).2.1) then some (cst l).2.2.2.2 else none

/-! ## The run, explicitly -/

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
/-- The packed neighbour set of agent `i`. -/
def code (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ) (B : ℕ)
    (i : Fin k) : ℕ :=
  packLabels B (neighbourLabels w e lab i)

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
/-- Agent `i` reads the home agent in slot `s` at the first differing bit. -/
abbrev gotF (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ)
    (hD : 0 < w.D) (B : ℕ) (s : ℕ) (i : Fin k) : Prop :=
  got w e lab hD B s i ∧ firstC (bitAt B s) (lab (e.symm (tgt w e hD B s i))) (lab i)

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
/-- The contribution of neighbour `j` to the count of `i`. -/
def cntF (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ)
    (i j : Fin k) : ℕ :=
  ((neighbourLabels w e lab i ∩ neighbourLabels w e lab j).filter (lab j < ·)).card

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
/-- The count after slot `n - 1`. -/
def A (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ)
    (hD : 0 < w.D) (B : ℕ) (i : Fin k) (n : ℕ) : ℕ :=
  ∑ s ∈ (Finset.range n).filter (fun s => gotF w e lab hD B s i),
    cntF w e lab i (e.symm (tgt w e hD B s i))

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
/-- The light. -/
def CLF (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ)
    (hD : 0 < w.D) (B : ℕ) (t : ℕ) (i : Fin k) : TMem 1 w.D :=
  if t = 0 then phaseLight w.D (Nat.pair B (code w e lab B i)) (some (lab i))
  else mkC hD (some (lab i)) t B (code w e lab B i) (retF w e lab hD B t i)
    (A w e lab hD B i (t / 2))

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
/-- Reading `CLF w e lab hD B t i` with `cst` recovers exactly the five fields used to build it: the round `t`, the width `B`, the packed neighbour set `code w e lab B i`, the return port `retF w e lab hD B t i`, and the accumulated count `A w e lab hD B i (t / 2)`. The hypothesis `hD : 0 < w.D` is needed to form the started light in the positive-round case. -/
theorem cst_CLF (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ)
    (hD : 0 < w.D) (B : ℕ) (t : ℕ) (i : Fin k) :
    cst (CLF w e lab hD B t i) = (t, B, code w e lab B i, retF w e lab hD B t i,
      A w e lab hD B i (t / 2)) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [CLF, cst, phaseLight, retF, A]
  · simp [CLF, cst, mkC, enc5, ht.ne']

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
/-- The light `CLF w e lab hD B t i` carries the label of agent `i` as `some (lab i)`, at round `t = 0` via `phaseLight` and at positive rounds via `mkC`. The hypothesis `hD : 0 < w.D` is needed for the started-light case. -/
theorem label_CLF (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ)
    (hD : 0 < w.D) (B : ℕ) (t : ℕ) (i : Fin k) :
    (CLF w e lab hD B t i).label = some (lab i) := by
  unfold CLF; split_ifs <;> rfl

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
/-- The label read off `CLF w e lab hD B t i` by `labOf` is `lab i`; this follows from `label_CLF`. -/
theorem labOf_CLF (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ)
    (hD : 0 < w.D) (B : ℕ) (t : ℕ) (i : Fin k) : labOf (CLF w e lab hD B t i) = lab i := by
  simp [labOf, label_CLF]

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
/-- The third component of `cst (CLF w e lab hD B t i)`, namely the packed neighbour set, is `code w e lab B i`, as given by `cst_CLF`. -/
theorem code_CLF (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ)
    (hD : 0 < w.D) (B : ℕ) (t : ℕ) (i : Fin k) :
    (cst (CLF w e lab hD B t i)).2.2.1 = code w e lab B i := by
  rw [cst_CLF]

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
/-- Extending the accumulated count `A w e lab hD B i` from the first `s` slots to the first `s + 1` slots adds `cntF w e lab i (e.symm (tgt w e hD B s i))` when slot `s` is counted for `i`, that is, when `gotF w e lab hD B s i`; otherwise the count is unchanged. The hypothesis `hD : 0 < w.D` is used in `tgt` and `gotF`. -/
theorem A_succ (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ)
    (hD : 0 < w.D) (B : ℕ) (i : Fin k) (s : ℕ) :
    A w e lab hD B i (s + 1) =
      if gotF w e lab hD B s i then
        A w e lab hD B i s + cntF w e lab i (e.symm (tgt w e hD B s i))
      else A w e lab hD B i s := by
  unfold A
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.sum_insert (by simp), add_comm]
  · rfl

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
/-- Every label in `neighbourLabels w e lab i` is `< 2 ^ B`, provided every label satisfies `hlabB : ∀ j, lab j < 2 ^ B`, since `neighbourLabels` is the image of neighbour labels under `lab`. -/
theorem labN_lt (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ)
    (B : ℕ) (hlabB : ∀ j, lab j < 2 ^ B) (i : Fin k) :
    ∀ x ∈ neighbourLabels w e lab i, x < 2 ^ B := by
  intro x hx
  simp only [neighbourLabels, Finset.mem_image] at hx
  obtain ⟨j, -, rfl⟩ := hx
  exact hlabB j

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
/-- The neighbour label set `neighbourLabels w e lab i` has at most `w.D` elements. This uses `hD : 0 < w.D`, the width bound `hlabB : ∀ j, lab j < 2 ^ B`, and injectivity `hinj : Function.Injective lab`, via `S_full` and `S_card`. -/
theorem labN_card (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ)
    (hD : 0 < w.D) (B : ℕ) (hlabB : ∀ j, lab j < 2 ^ B) (hinj : Function.Injective lab)
    (i : Fin k) : (neighbourLabels w e lab i).card ≤ w.D := by
  rw [← S_full w e lab hD B hlabB hinj i]
  exact S_card w e lab hD B i _

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
/-- With the input to `addC` being `Nat.pair (lab (e.symm (tgt w e hD B s i))) (code w e lab B (e.symm (tgt w e hD B s i))) + 1` when `got w e lab hD B s i` and `0` otherwise, `addC` updates the accumulator `a` to `a + cntF w e lab i (e.symm (tgt w e hD B s i))` exactly when `gotF w e lab hD B s i`, and leaves `a` unchanged otherwise. The hypotheses `hB : 0 < B` and `hlabB : ∀ j, lab j < 2 ^ B` justify unpacking the packed neighbour sets. -/
theorem addC_eq (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ)
    (hD : 0 < w.D) (B : ℕ) (hB : 0 < B) (hlabB : ∀ j, lab j < 2 ^ B) (i : Fin k) (s a : ℕ) :
    addC B s (code w e lab B i) a (some (lab i))
      (if got w e lab hD B s i then
        Nat.pair (lab (e.symm (tgt w e hD B s i))) (code w e lab B (e.symm (tgt w e hD B s i)))
          + 1 else 0) =
      if gotF w e lab hD B s i then a + cntF w e lab i (e.symm (tgt w e hD B s i)) else a := by
  by_cases hgot : got w e lab hD B s i
  · rw [ite_eq_left hgot]
    unfold addC
    simp only [Nat.add_sub_cancel, Nat.unpair_pair, Option.getD_some]
    by_cases hf : firstC (bitAt B s) (lab (e.symm (tgt w e hD B s i))) (lab i)
    · rw [ite_eq_left ⟨Nat.succ_ne_zero _, hf⟩, ite_eq_left ⟨hgot, hf⟩]
      unfold cntC cntF code
      rw [unpack_pack hB _ (labN_lt w e lab B hlabB _),
        unpack_pack hB _ (labN_lt w e lab B hlabB _)]
    · rw [ite_eq_right (fun h => hf h.2), ite_eq_right (fun h => hf h.2)]
  · rw [ite_eq_right hgot]
    unfold addC
    rw [ite_eq_right (fun h => h.1 rfl), ite_eq_right (fun h => hgot h.1)]

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
/-- At an odd round `t` (`ht : t % 2 = 1`) in which `go w e lab B (t / 2) i`, reading the home agent with `readHome B (t / 2)` over the co-located lights at `posF w e lab hD B t i` gives `Nat.pair (lab (e.symm (tgt w e hD B (t / 2) i))) (code w e lab B (e.symm (tgt w e hD B (t / 2) i))) + 1` when `got w e lab hD B (t / 2) i`, and `0` otherwise. -/
theorem readHome_eq (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ)
    (hD : 0 < w.D) (B : ℕ) (t : ℕ) (ht : t % 2 = 1) (i : Fin k)
    (hg : go w e lab B (t / 2) i) :
    readHome B (t / 2) (tCoLights (posF w e lab hD B t) (CLF w e lab hD B t) i) =
      if got w e lab hD B (t / 2) i then
        Nat.pair (lab (e.symm (tgt w e hD B (t / 2) i)))
          (code w e lab B (e.symm (tgt w e hD B (t / 2) i))) + 1
      else 0 := by
  have hpi : posF w e lab hD B t i = tgt w e hD B (t / 2) i := by simp [posF, ht, hg]
  have hhome : ∀ a, (lab a).testBit (bitAt B (t / 2)) ≠ pol (t / 2) →
      posF w e lab hD B t a = e a := by
    intro a ha
    have hng : ¬ go w e lab B (t / 2) a := fun h => ha h.2
    simp [posF, hng]
  unfold readHome tCoLights
  rw [Multiset.map_map, ← Finset.sup_def]
  apply le_antisymm
  · apply Finset.sup_le
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [Function.comp_apply, labOf_CLF, code_CLF]
    split_ifs with hb hgot
    · have hpa := ha.2
      rw [hhome a hb, hpi] at hpa
      have : a = e.symm (tgt w e hD B (t / 2) i) := by rw [← hpa]; simp
      subst this; exact le_rfl
    · exfalso
      have hpa := ha.2
      rw [hhome a hb, hpi] at hpa
      have : a = e.symm (tgt w e hD B (t / 2) i) := by rw [← hpa]; simp
      subst this; exact hgot ⟨hg, hb⟩
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  · split_ifs with hgot
    · have hmem : e.symm (tgt w e hD B (t / 2) i) ∈ Finset.univ.filter fun a =>
          a ≠ i ∧ posF w e lab hD B t a = posF w e lab hD B t i := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · intro hai; apply hgot.2; rw [hai]; exact hg.2
        · rw [hhome _ hgot.2, hpi]; simp
      refine le_trans (le_of_eq ?_) (Finset.le_sup hmem)
      simp only [Function.comp_apply, labOf_CLF, code_CLF]
      rw [ite_eq_left hgot.2]
    · exact Nat.zero_le _

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
/-- One `ccore` step from the data of agent `i` at round `t` is correct: its action moves `posF w e lab hD B t i` to `posF w e lab hD B (t + 1) i`, and its resulting light, with the label reset to `some (lab i)`, is `CLF w e lab hD B (t + 1) i`. The hypotheses `hB : 0 < B` and `hlabB : ∀ j, lab j < 2 ^ B` are used in the return-round case via `addC_eq`. -/
theorem ccore_ok (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ)
    (hD : 0 < w.D) (B : ℕ) (hB : 0 < B) (hlabB : ∀ j, lab j < 2 ^ B) (t : ℕ) (i : Fin k) :
    tStepTo w.G (posF w e lab hD B t i)
        (ccore w.D hD (w.G.degree (posF w e lab hD B t i)) (w.G.rev (posF w e lab hD B t i))
          (some (lab i)) (tCoLights (posF w e lab hD B t) (CLF w e lab hD B t) i)
          t B (code w e lab B i) (retF w e lab hD B t i) (A w e lab hD B i (t / 2))).2
      = posF w e lab hD B (t + 1) i ∧
    { (ccore w.D hD (w.G.degree (posF w e lab hD B t i)) (w.G.rev (posF w e lab hD B t i))
          (some (lab i)) (tCoLights (posF w e lab hD B t) (CLF w e lab hD B t) i)
          t B (code w e lab B i) (retF w e lab hD B t i) (A w e lab hD B i (t / 2))).1 with
        label := some (lab i) } = CLF w e lab hD B (t + 1) i := by
  rcases Nat.mod_two_eq_zero_or_one t with ht | ht
  · have hpos : posF w e lab hD B t i = e i := by simp [posF, ht]
    have h1 : (t + 1) / 2 = t / 2 := by omega
    have h2 : (t + 1) % 2 = 1 := by omega
    rw [hpos, ccore, ite_eq_left ht]
    by_cases hg : go w e lab B (t / 2) i
    · have hc : portIdx w.D B (t / 2) < w.G.degree (e i) ∧
          ((some (lab i)).getD 0).testBit (bitAt B (t / 2)) = pol (t / 2) := hg
      rw [ite_eq_left hc]
      refine ⟨?_, ?_⟩
      · simp [tStepTo, posF, h1, h2, hg, tgt, portF]
      · simp [CLF, mkC, retF, h1, h2, portF]
        rw [ite_eq_left hg]
    · have hc : ¬ (portIdx w.D B (t / 2) < w.G.degree (e i) ∧
          ((some (lab i)).getD 0).testBit (bitAt B (t / 2)) = pol (t / 2)) := hg
      rw [ite_eq_right hc]
      refine ⟨?_, ?_⟩
      · simp [tStepTo, posF, h1, h2, hg]
      · simp [CLF, mkC, retF, h1, h2, hg]
  · have h1 : (t + 1) / 2 = t / 2 + 1 := by omega
    have h2 : (t + 1) % 2 = 0 := by omega
    have hpos1 : posF w e lab hD B (t + 1) i = e i := by simp [posF, h2]
    have hret1 : retF w e lab hD B (t + 1) i = 0 := by simp [retF, h2]
    have hLF1 : CLF w e lab hD B (t + 1) i = mkC hD (some (lab i)) (t + 1) B
        (code w e lab B i) 0 (A w e lab hD B i (t / 2 + 1)) := by
      rw [CLF, ite_eq_right (by omega), h1, hret1]
    rw [ccore, ite_eq_right (by omega), hpos1, hLF1]
    by_cases hg : go w e lab B (t / 2) i
    · have hpos : posF w e lab hD B t i = tgt w e hD B (t / 2) i := by simp [posF, ht, hg]
      have hret : retF w e lab hD B t i = (w.G.rev (e i) (portF w hD B (t / 2))).val + 1 := by
        simp [retF, ht, hg]
      have hport : (⟨(retF w e lab hD B t i - 1) % w.D, Nat.mod_lt _ hD⟩ : Fin w.D) =
          w.G.rev (e i) (portF w hD B (t / 2)) := by
        ext; simp only [hret, Nat.add_sub_cancel]; exact Nat.mod_eq_of_lt (Fin.isLt _)
      rw [ite_eq_right (by rw [hret]; omega), hport, readHome_eq w e lab hD B t ht i hg]
      refine ⟨?_, ?_⟩
      · simp only [tStepTo, hpos, tgt]; exact w.G.rev_spec _ _ hg.1
      · rw [A_succ, addC_eq w e lab hD B hB hlabB i (t / 2)]
        rfl
    · have hpos : posF w e lab hD B t i = e i := by simp [posF, hg]
      have hret : retF w e lab hD B t i = 0 := by simp [retF, hg]
      have hng : ¬ gotF w e lab hD B (t / 2) i := fun h => hg h.1.1
      rw [ite_eq_left hret, hpos, A_succ, ite_eq_right hng]
      exact ⟨rfl, rfl⟩

/-! ## Counting each neighbour once -/

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
/-- A slot `s < 2 * (D * B)` decomposes as `portIdx D B s * (2 * B) + 2 * bitAt B s + s % 2`: the port, then the bit within the port, then the polarity bit `s % 2`. The hypothesis `hB : 0 < B` makes the division by `2 * B` and by `B` well-behaved. -/
theorem slot_eq {D B s : ℕ} (hB : 0 < B) (hs : s < 2 * (D * B)) :
    s = portIdx D B s * (2 * B) + 2 * bitAt B s + s % 2 := by
  have h1 : s / (2 * B) < D := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    calc s < 2 * (D * B) := hs
      _ = D * (2 * B) := by ring
  unfold portIdx bitAt
  rw [Nat.mod_eq_of_lt h1, ← Nat.div_div_eq_div_mul]
  have h2 := Nat.div_add_mod s 2
  have h3 := Nat.div_add_mod (s / 2) B
  have h4 : s / 2 / B * (2 * B) = 2 * (B * (s / 2 / B)) := by ring
  omega

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
/-- Counting slots are determined by their target: if `s₁` and `s₂` are both `< 2 * (w.D * B)`, both satisfy `gotF w e lab hD B · i`, and `e.symm (tgt w e hD B s₁ i) = e.symm (tgt w e hD B s₂ i)`, then `s₁ = s₂`. The hypothesis `hB : 0 < B` is used via `slot_eq`. -/
theorem gotF_inj (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ)
    (hD : 0 < w.D) (B : ℕ) (hB : 0 < B) (i : Fin k) {s₁ s₂ : ℕ}
    (h1 : s₁ < 2 * (w.D * B)) (h2 : s₂ < 2 * (w.D * B))
    (g1 : gotF w e lab hD B s₁ i) (g2 : gotF w e lab hD B s₂ i)
    (heq : e.symm (tgt w e hD B s₁ i) = e.symm (tgt w e hD B s₂ i)) : s₁ = s₂ := by
  have ht : tgt w e hD B s₁ i = tgt w e hD B s₂ i := e.symm.injective heq
  have hp : portIdx w.D B s₁ = portIdx w.D B s₂ := by
    by_contra hne
    exact w.G.nbr_inj (e i) (portF w hD B s₁) (portF w hD B s₂) g1.1.1.1 g2.1.1.1
      (fun h => hne (congrArg Fin.val h)) ht
  obtain ⟨⟨⟨-, gi1⟩, gj1⟩, f1⟩ := g1
  obtain ⟨⟨⟨-, gi2⟩, gj2⟩, f2⟩ := g2
  rw [heq] at gj1 f1
  have d1 : (lab i).testBit (bitAt B s₁) ≠ (lab (e.symm (tgt w e hD B s₂ i))).testBit
      (bitAt B s₁) := by rw [gi1]; exact fun h => gj1 h.symm
  have d2 : (lab i).testBit (bitAt B s₂) ≠ (lab (e.symm (tgt w e hD B s₂ i))).testBit
      (bitAt B s₂) := by rw [gi2]; exact fun h => gj2 h.symm
  have hb : bitAt B s₁ = bitAt B s₂ := by
    rcases lt_trichotomy (bitAt B s₁) (bitAt B s₂) with h | h | h
    · exact absurd (f2 _ h).symm d1
    · exact h
    · exact absurd (f1 _ h).symm d2
  have hpol : pol s₁ = pol s₂ := by rw [← gi1, ← gi2, hb]
  have hmod : s₁ % 2 = s₂ % 2 := by
    simp only [pol, decide_eq_decide] at hpol
    omega
  calc s₁ = portIdx w.D B s₁ * (2 * B) + 2 * bitAt B s₁ + s₁ % 2 := slot_eq hB h1
    _ = portIdx w.D B s₂ * (2 * B) + 2 * bitAt B s₂ + s₂ % 2 := by rw [hp, hb, hmod]
    _ = s₂ := (slot_eq hB h2).symm

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
theorem gotF_surj (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ)
    (hD : 0 < w.D) (B : ℕ) (hlabB : ∀ j, lab j < 2 ^ B) (hinj : Function.Injective lab)
    (i j : Fin k) (hj : j ∈ homeNeighbours w e i) :
    ∃ s, s < 2 * (w.D * B) ∧ gotF w e lab hD B s i ∧ e.symm (tgt w e hD B s i) = j := by
  have hadj : w.H.Adj (e i) (e j) := by
    simpa [homeNeighbours] using hj
  obtain ⟨p, hp, hpj⟩ := (w.compat _ _).mp hadj
  have hij : i ≠ j := by rintro rfl; exact w.H.irrefl hadj
  have hex : ∃ b, b < B ∧ (lab i).testBit b ≠ (lab j).testBit b := by
    obtain ⟨b, hb, hbit⟩ := exists_bit_ne (hinj.ne hij) (hlabB i) (hlabB j)
    exact ⟨b, hb, hbit⟩
  classical
  obtain ⟨hb, hbit⟩ := Nat.find_spec hex
  have hmin : ∀ b' < Nat.find hex, (lab j).testBit b' = (lab i).testBit b' := by
    intro b' hb'
    have := Nat.find_min hex hb'
    by_contra hne
    exact this ⟨lt_trans hb' hb, fun h => hne h.symm⟩
  set b := Nat.find hex
  have hc2 : (if (lab i).testBit b then 1 else 0) < 2 := by split_ifs <;> norm_num
  obtain ⟨h1, h2, h3, h4⟩ := sched p.isLt hb hc2
  have hpol : pol (p.val * (2 * B) + 2 * b + if (lab i).testBit b then 1 else 0) =
      (lab i).testBit b := by
    rw [pol, h4]; cases (lab i).testBit b <;> simp
  have hpF : portF w hD B (p.val * (2 * B) + 2 * b + if (lab i).testBit b then 1 else 0) = p :=
    Fin.ext h2
  have htgt : tgt w e hD B (p.val * (2 * B) + 2 * b + if (lab i).testBit b then 1 else 0) i
      = e j := by rw [tgt, hpF, hpj]
  refine ⟨_, h1, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [h2]; exact hp
  · rw [h3, hpol]
  · rw [htgt, Equiv.symm_apply_apply, h3, hpol]; exact fun h => hbit h.symm
  · rw [htgt, Equiv.symm_apply_apply, h3]; exact hmin
  · rw [htgt, Equiv.symm_apply_apply]

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
theorem A_full (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ)
    (hD : 0 < w.D) (B : ℕ) (hB : 0 < B) (hlabB : ∀ j, lab j < 2 ^ B)
    (hinj : Function.Injective lab) (i : Fin k) :
    A w e lab hD B i (2 * (w.D * B)) = ∑ j ∈ homeNeighbours w e i, cntF w e lab i j := by
  unfold A
  apply Finset.sum_nbij (fun s => e.symm (tgt w e hD B s i))
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_range] at hs
    have : w.H.Adj (e i) (tgt w e hD B s i) :=
      (w.compat _ _).mpr ⟨portF w hD B s, hs.2.1.1.1, rfl⟩
    simpa [homeNeighbours] using this
  · intro s₁ hs₁ s₂ hs₂ heq
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hs₁ hs₂
    exact gotF_inj w e lab hD B hB i hs₁.1 hs₂.1 hs₁.2 hs₂.2 heq
  · intro j hj
    obtain ⟨s, hs, hg, rfl⟩ := gotF_surj w e lab hD B hlabB hinj i j hj
    exact ⟨s, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs, hg⟩), rfl⟩
  · intro s _; rfl

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
theorem pairs_eq (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ)
    (hinj : Function.Injective lab) (i : Fin k) :
    ∑ j ∈ homeNeighbours w e i, cntF w e lab i j = (orderedPairs w e lab i).card := by
  let _ : DecidableRel w.H.Adj := w.hAdj
  unfold orderedPairs
  rw [Finset.card_filter, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.card_filter]
  unfold cntF
  rw [← Finset.card_image_of_injective _ hinj]
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_inter, neighbourLabels, Finset.mem_image,
    homeNeighbours, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, hba⟩⟩, hlt⟩
    have := hinj hba; subst this
    exact ⟨b, ⟨ha, hlt, hb⟩, rfl⟩
  · rintro ⟨a, ⟨ha, hlt, hadj⟩, rfl⟩
    exact ⟨⟨⟨a, ha, rfl⟩, ⟨a, hadj, rfl⟩⟩, hlt⟩

/-! ## Register sizes -/

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
theorem code_lt (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ)
    (hD : 0 < w.D) (B : ℕ) (hB : 0 < B) (hlabB : ∀ j, lab j < 2 ^ B)
    (hinj : Function.Injective lab) (i : Fin k) :
    code w e lab B i < 2 ^ (2 * (w.D * B)) := by
  refine lt_of_lt_of_le (pack_lt hB _ (labN_lt w e lab B hlabB i))
    (Nat.pow_le_pow_right (by norm_num) ?_)
  have hc := labN_card w e lab hD B hlabB hinj i
  have : B * ((neighbourLabels w e lab i).card + 1) ≤ B * (w.D + 1) :=
    Nat.mul_le_mul_left _ (by omega)
  have : B * (w.D + 1) = w.D * B + B := by ring
  have : B ≤ w.D * B := Nat.le_mul_of_pos_left B hD
  omega

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
theorem A_le (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ)
    (hD : 0 < w.D) (B : ℕ) (hlabB : ∀ j, lab j < 2 ^ B)
    (hinj : Function.Injective lab) (i : Fin k) (n : ℕ) :
    A w e lab hD B i n ≤ n * w.D := by
  unfold A
  calc _ ≤ ∑ s ∈ (Finset.range n).filter (fun s => gotF w e lab hD B s i), w.D :=
        Finset.sum_le_sum fun s _ => (Finset.card_filter_le _ _).trans
          ((Finset.card_le_card Finset.inter_subset_left).trans
            (labN_card w e lab hD B hlabB hinj i))
    _ = ((Finset.range n).filter (fun s => gotF w e lab hD B s i)).card * w.D := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ n * w.D := Nat.mul_le_mul_right _
        ((Finset.card_filter_le _ _).trans (by simp))

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
theorem acc_lt (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ)
    (hD : 0 < w.D) (B : ℕ) (hB : 0 < B) (hlabB : ∀ j, lab j < 2 ^ B)
    (hinj : Function.Injective lab) (i : Fin k) (t : ℕ) (ht : t ≤ 4 * (w.D * B)) :
    A w e lab hD B i (t / 2) < 2 ^ (4 * (w.D * B)) := by
  have hx1 : 1 ≤ w.D * B := Nat.mul_pos hD hB
  have hD1 : w.D ≤ w.D * B := Nat.le_mul_of_pos_right _ hB
  have h2 : w.D * B < 2 ^ (w.D * B) := Nat.lt_two_pow_self
  have h3 : 2 ≤ 2 ^ (w.D * B) :=
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (w.D * B) := Nat.pow_le_pow_right (by norm_num) hx1
  have h5 : 2 ^ (w.D * B) * 2 ^ (w.D * B) * 2 ^ (w.D * B) = 2 ^ (3 * (w.D * B)) := by
    rw [← pow_add, ← pow_add]; ring_nf
  calc A w e lab hD B i (t / 2) ≤ t / 2 * w.D := A_le w e lab hD B hlabB hinj i _
    _ ≤ (2 * (w.D * B)) * (w.D * B) := Nat.mul_le_mul (by omega) hD1
    _ ≤ 2 ^ (w.D * B) * 2 ^ (w.D * B) * 2 ^ (w.D * B) :=
        Nat.mul_le_mul (Nat.mul_le_mul h3 h2.le) h2.le
    _ = 2 ^ (3 * (w.D * B)) := h5
    _ < 2 ^ (4 * (w.D * B)) := Nat.pow_lt_pow_right (by norm_num) (by omega)

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
theorem creg_bound (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ)
    (hD : 0 < w.D) (B : ℕ) (hB : 0 < B) (hlabB : ∀ j, lab j < 2 ^ B)
    (hinj : Function.Injective lab) (hB6 : B ≤ 6 * Nat.log2 w.n)
    (t : ℕ) (ht : t ≤ 4 * (w.D * B)) (i : Fin k) :
    Nat.size (CLF w e lab hD B t i).reg ≤ 384 * (w.D * Nat.log2 w.n) + 384 := by
  have hDB : w.D * B ≤ w.D * (6 * Nat.log2 w.n) := Nat.mul_le_mul_left _ hB6
  have hDB' : w.D * (6 * Nat.log2 w.n) = 6 * (w.D * Nat.log2 w.n) := by ring
  have hB1 : B ≤ w.D * B := Nat.le_mul_of_pos_left B hD
  have hup : ∀ {x m m' : ℕ}, x < 2 ^ m → m ≤ m' → x < 2 ^ m' :=
    fun hx hm => lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hm)
  have hlt : ∀ x, x ≤ 4 * (w.D * B) → x < 2 ^ (4 * (w.D * B)) :=
    fun x hx => lt_of_le_of_lt hx Nat.lt_two_pow_self
  have hcode : code w e lab B i < 2 ^ (4 * (w.D * B)) :=
    hup (code_lt w e lab hD B hB hlabB hinj i) (by omega)
  rcases Nat.eq_zero_or_pos t with rfl | htp
  · simp only [CLF, ite_true, phaseLight]
    have := Nat.size_le.mpr (pair_lt_pow (hlt B (by omega)) hcode)
    omega
  · have hret : retF w e lab hD B t i ≤ 4 * (w.D * B) := by
      unfold retF; split_ifs
      · have := (w.G.rev (e i) (portF w hD B (t / 2))).isLt
        have : w.D ≤ w.D * B := Nat.le_mul_of_pos_right _ hB
        omega
      · exact Nat.zero_le _
    have h1 := pair_lt_pow (hlt _ hret) (acc_lt w e lab hD B hB hlabB hinj i t ht)
    have h2 := pair_lt_pow (hup hcode (by omega : 4 * (w.D * B) ≤ 2 * (4 * (w.D * B)))) h1
    have h3 := pair_lt_pow (hup (hlt B (by omega))
      (by omega : 4 * (w.D * B) ≤ 2 * (2 * (4 * (w.D * B))))) h2
    have h4 := pair_lt_pow (hup (hlt t ht)
      (by omega : 4 * (w.D * B) ≤ 2 * (2 * (2 * (4 * (w.D * B)))))) h3
    simp only [CLF, htp.ne', ite_false, mkC]
    have := Nat.size_le.mpr h4
    unfold enc5
    omega

/-! ## The certificate -/

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery MobilityMatters.Assemble.GraphAgents in
theorem exists_counting_aux :
    ∃ (rule : TRule 1) (out : ∀ D, TMem 1 D → Option ℕ) (C : ℕ),
      CountingCert rule out C := by
  refine ⟨cntRule, cntOut, 384, ?_⟩
  intro w k R B hn hW hbij h0
  obtain ⟨hB, hB6, hsz⟩ := hW
  have hlabB : ∀ j, R.lab j < 2 ^ B := fun j => Nat.size_le.mp (hsz j)
  have hD : 0 < w.D := D_pos w R.hconn hn
  let e : Fin k ≃ Fin w.n := Equiv.ofBijective (R.pos 0) hbij
  have hDB : 0 < w.D * B := Nat.mul_pos hD hB
  have inv : ∀ t ≤ 4 * (w.D * B), (∀ i, R.pos t i = posF w e R.lab hD B t i) ∧
      (∀ i, R.lt t i = CLF w e R.lab hD B t i) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun i => ?_, fun i => ?_⟩
      · simp [posF]; rfl
      · rw [h0 i, CLF, ite_eq_left rfl]; rfl
    | succ t ih =>
      intro ht
      obtain ⟨hp, hl⟩ := ih (by omega)
      have hpf : R.pos t = posF w e R.lab hD B t := funext hp
      have hlf : R.lt t = CLF w e R.lab hD B t := funext hl
      have key : ∀ i, cntRule w.D (w.G.degree (R.pos t i)) (w.G.rev (R.pos t i)) (R.lt t i)
          (tCoLights (R.pos t) (R.lt t) i) =
          ccore w.D hD (w.G.degree (posF w e R.lab hD B t i))
            (w.G.rev (posF w e R.lab hD B t i))
            (some (R.lab i)) (tCoLights (posF w e R.lab hD B t) (CLF w e R.lab hD B t) i)
            t B (code w e R.lab B i) (retF w e R.lab hD B t i) (A w e R.lab hD B i (t / 2)) := by
        intro i
        rw [hpf, hlf]
        simp only [cntRule, hD, ↓reduceDIte, cst_CLF, label_CLF]
        rw [ite_eq_right (by omega)]
      have hok := ccore_ok w e R.lab hD B hB hlabB t
      refine ⟨fun i => ?_, fun i => ?_⟩
      · rw [(R.hstep t i).1, key, hp]; exact (hok i).1
      · rw [(R.hstep t i).2, key, hl, label_CLF]; exact (hok i).2
  have hTi := inv _ le_rfl
  have fr : ∀ m, 4 * (w.D * B) ≤ m → (∀ i, R.pos m i = R.pos (4 * (w.D * B)) i) ∧
      ∀ i, R.lt m i = R.lt (4 * (w.D * B)) i := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ m hm ih =>
      have hfz : ∀ i, cntRule w.D (w.G.degree (R.pos m i)) (w.G.rev (R.pos m i)) (R.lt m i)
          (tCoLights (R.pos m) (R.lt m) i) = (R.lt m i, .stay) := by
        intro i
        have hst : cst (R.lt m i) = cst (CLF w e R.lab hD B (4 * (w.D * B)) i) := by
          rw [ih.2 i, hTi.2 i]
        rw [cst_CLF] at hst
        simp only [cntRule, hD, ↓reduceDIte, hst, le_refl, ite_true]
      refine ⟨fun i => ?_, fun i => ?_⟩
      · rw [(R.hstep m i).1, hfz]; exact ih.1 i
      · rw [(R.hstep m i).2, hfz]; exact ih.2 i
  refine ⟨?_, 4 * (w.D * B), ?_, ?_⟩
  · intro t i
    rcases le_total t (4 * (w.D * B)) with h | h
    · rw [(inv t h).2 i]; exact creg_bound w e R.lab hD B hB hlabB R.hlab hB6 t h i
    · rw [(fr t h).2 i, hTi.2 i]
      exact creg_bound w e R.lab hD B hB hlabB R.hlab hB6 _ le_rfl i
  · have : w.D * B ≤ w.D * (6 * Nat.log2 w.n) := Nat.mul_le_mul_left _ hB6
    have : w.D * (6 * Nat.log2 w.n) = 6 * (w.D * Nat.log2 w.n) := by ring
    omega
  · intro t ht i
    refine ⟨?_, ?_⟩
    · rw [(fr t ht).1 i, hTi.1 i]
      have : 4 * (w.D * B) % 2 = 0 := by omega
      simp [posF, this]; rfl
    · rw [(fr t ht).2 i, hTi.2 i]
      simp only [cntOut, cst_CLF, ite_true]
      rw [show 4 * (w.D * B) / 2 = 2 * (w.D * B) by omega,
        A_full w e R.lab hD B hB hlabB R.hlab i, pairs_eq w e R.lab R.hlab i]
      rfl

theorem exists_counting :
    ∃ (rule : TRule 1) (out : ∀ D, TMem 1 D → Option ℕ) (C : ℕ),
      CountingCert rule out C := by
  exact exists_counting_aux

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleCounting

module

public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflyPhases
public import MobilityMatters.Survey.SubgraphCountingAgents.ButterflySides
public import MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery

@[expose] public section

/-!
# Neighbour labels once the sides are known (hub task #2393 split)

| source | Lean name | status |
|---|---|---|
| [Chand2025Butterfly] §4 Phase 1 p. 6 | `exists_bdiscovery` | PROVED |

The protocol (`bdiscRule`). Slot `s < 2·D` of rounds `2s, 2s+1` is indexed by a port `p = s / 2`
and a polarity `s % 2`. In round `2s` an agent whose side bit equals the polarity and whose home
has port `p` leaves through `p`; every other agent stays home. In round `2s+1` the visitor reads
the label of the co-located agent whose side differs from the polarity (on a bipartite graph the
resident of the neighbour, which stayed home, `ButterflySides.sideTree_side_ne`) and returns
through its arrival port. The labels read are kept as `nbrCode` (packed with their own width
`labWidth`). After `4·D` rounds the registers freeze and `bdiscReady` exposes
`Nat.pair (sideCode ..) (nbrCode N)`.
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.ButterflyDiscovery

open MobilityMatters.Assemble.GraphAgents
open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
open MobilityMatters.Survey.SubgraphCountingAgents.ButterflyPhases

/-! ## Codes -/

/-- Decode a neighbour code. -/
def decodeSet (code : ℕ) : Finset ℕ :=
  TriangleDiscovery.unpack (Nat.unpair code).1 (Nat.unpair code).2

/-- Decoding the neighbour code of a finite set of labels returns that set. -/
theorem decodeSet_nbrCode (s : Finset ℕ) : decodeSet (nbrCode s) = s := by
  rw [decodeSet, nbrCode_unpair]
  exact TriangleDiscovery.unpack_pack (labWidth_pos s) s (fun x hx => lt_two_pow_labWidth hx)

/-- The side bit of a side code. -/
def sideOf (sc : ℕ) : Bool := decide ((Nat.unpair sc).2 = 1)

/-- The side bit read off `sideCode par side` is the `side` that was packed in. -/
theorem sideOf_sideCode {D : ℕ} (par : Option (Fin D)) (side : Bool) :
    sideOf (sideCode par side) = side := by
  rw [sideOf, sideCode_unpair]; cases side <;> simp

/-- A side code for a parent port in `Fin D` (or none) and a side bit is below `2 ^ (2 * (D + 1))`. -/
theorem sideCode_lt {D : ℕ} (par : Option (Fin D)) (side : Bool) :
    sideCode par side < 2 ^ (2 * (D + 1)) := by
  have hD : D + 1 < 2 ^ (D + 1) := Nat.lt_two_pow_self
  unfold sideCode
  apply pair_lt_two_pow
  · rcases par with _ | q
    · show 0 < _; omega
    · show q.val + 1 < _; have := q.isLt; omega
  · split <;> omega

/-- A label below `n + n ^ 2` has binary size at most `2 * Nat.log2 n + 3`. -/
theorem size_lab {n x : ℕ} (hx : x < n + n ^ 2) : Nat.size x ≤ 2 * Nat.log2 n + 3 := by
  apply Nat.size_le.mpr
  have h1 : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
  have h2 : n * n < 2 ^ (Nat.log2 n + 1) * 2 ^ (Nat.log2 n + 1) := Nat.mul_lt_mul'' h1 h1
  have h3 : 2 ^ (Nat.log2 n + 1) * 2 ^ (Nat.log2 n + 1) * 2 = 2 ^ (2 * Nat.log2 n + 3) := by
    ring
  have h4 : n ≤ n * n := Nat.le_mul_self n
  rw [sq] at hx
  generalize 2 ^ (Nat.log2 n + 1) * 2 ^ (Nat.log2 n + 1) = Q at h2 h3
  generalize n * n = N at h2 h4 hx
  omega

/-! ## The protocol -/

/-- The register: counter, side code, neighbour code and return port (`0` at home). -/
def enc (c sc code ret : ℕ) : ℕ := Nat.pair c (Nat.pair sc (Nat.pair code ret))

/-- The state read off a light; a fresh light (no entry port) holds the side code. -/
def st {D : ℕ} (l : TMem 1 D) : ℕ × ℕ × ℕ × ℕ :=
  match l.mem.entry with
  | none => (0, l.reg, nbrCode ∅, 0)
  | some _ => ((Nat.unpair l.reg).1, (Nat.unpair (Nat.unpair l.reg).2).1,
      (Nat.unpair (Nat.unpair (Nat.unpair l.reg).2).2).1,
      (Nat.unpair (Nat.unpair (Nat.unpair l.reg).2).2).2)

/-- The label value of a light. -/
def labOf {D : ℕ} (l : TMem 1 D) : ℕ := l.label.getD 0

/-- The polarity (the travelling side) of slot `s`. -/
def pol (s : ℕ) : Bool := decide (s % 2 = 1)

/-- The port examined in slot `s`. -/
def portIdx (D s : ℕ) : ℕ := s / 2 % D

/-- One plus the label of a co-located agent whose side differs from the polarity, or `0`. -/
def readVal {D : ℕ} (s : ℕ) (m : Multiset (TMem 1 D)) : ℕ :=
  (m.map fun l => if sideOf (st l).2.1 ≠ pol s then labOf l + 1 else 0).sup

/-- A started light. -/
def mkL {D : ℕ} (hD : 0 < D) (label : Option ℕ) (c sc code ret : ℕ) : TMem 1 D :=
  ⟨⟨some ⟨0, hD⟩, 0⟩, label, enc c sc code ret⟩

/-- One unfrozen step from the state `(c, sc, code, ret)`. -/
def core (D : ℕ) (hD : 0 < D) (deg : ℕ) (rev : Fin D → Fin D) (label : Option ℕ)
    (others : Multiset (TMem 1 D)) (c sc code ret : ℕ) :
    TMem 1 D × MobilityMatters.Graphs.AgentsRound.AgentAct (Fin D) :=
  if c % 2 = 0 then
    if portIdx D (c / 2) < deg ∧ sideOf sc = pol (c / 2) then
      (mkL hD label (c + 1) sc code ((rev ⟨portIdx D (c / 2), Nat.mod_lt _ hD⟩).val + 1),
        .leave ⟨portIdx D (c / 2), Nat.mod_lt _ hD⟩)
    else (mkL hD label (c + 1) sc code 0, .stay)
  else if ret = 0 then (mkL hD label (c + 1) sc code 0, .stay)
  else
    (mkL hD label (c + 1) sc
      (if readVal (c / 2) others = 0 then code
        else nbrCode (insert (readVal (c / 2) others - 1) (decodeSet code))) 0,
      .leave ⟨(ret - 1) % D, Nat.mod_lt _ hD⟩)

/-- The discovery rule; it freezes after `4·D` rounds. -/
def bdiscRule : TRule 1 := fun D deg rev l others =>
  if hD : 0 < D then
    if 4 * D ≤ (st l).1 then (l, .stay)
    else core D hD deg rev l.label others (st l).1 (st l).2.1 (st l).2.2.1 (st l).2.2.2
  else (l, .stay)

/-- The handoff output: the side code paired with the neighbour code. -/
def bdiscReady (D : ℕ) (l : TMem 1 D) : Option ℕ :=
  if (st l).1 = 4 * D then some (Nat.pair (st l).2.1 (st l).2.2.1) else none

/-! ## The run, explicitly -/

/-- The port of slot `s`. -/
def portF (w : GraphAgentInstance) (hD : 0 < w.D) (s : ℕ) : Fin w.D :=
  ⟨portIdx w.D s, Nat.mod_lt _ hD⟩

/-- Agent `i` leaves in slot `s`. -/
abbrev go (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (sc : Fin k → ℕ) (s : ℕ)
    (i : Fin k) : Prop :=
  portIdx w.D s < w.G.degree (e i) ∧ sideOf (sc i) = pol s

/-- The node agent `i` visits in slot `s`. -/
def tgt (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (hD : 0 < w.D) (s : ℕ)
    (i : Fin k) : Fin w.n :=
  w.G.nbr (e i) (portF w hD s)

/-- Agent `i` reads a label in slot `s`. -/
abbrev got (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (sc : Fin k → ℕ)
    (hD : 0 < w.D) (s : ℕ) (i : Fin k) : Prop :=
  go w e sc s i ∧ sideOf (sc (e.symm (tgt w e hD s i))) ≠ pol s

/-- The labels read before slot `n`. -/
def S (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab sc : Fin k → ℕ)
    (hD : 0 < w.D) (i : Fin k) (n : ℕ) : Finset ℕ :=
  ((Finset.range n).filter fun s => got w e sc hD s i).image
    fun s => lab (e.symm (tgt w e hD s i))

/-- The stored return port. -/
def retF (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (sc : Fin k → ℕ)
    (hD : 0 < w.D) (t : ℕ) (i : Fin k) : ℕ :=
  if t % 2 = 1 ∧ go w e sc (t / 2) i then (w.G.rev (e i) (portF w hD (t / 2))).val + 1
  else 0

/-- The position. -/
def posF (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (sc : Fin k → ℕ)
    (hD : 0 < w.D) (t : ℕ) (i : Fin k) : Fin w.n :=
  if t % 2 = 1 ∧ go w e sc (t / 2) i then tgt w e hD (t / 2) i else e i

/-- The light. -/
def LF (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab sc : Fin k → ℕ)
    (hD : 0 < w.D) (t : ℕ) (i : Fin k) : TMem 1 w.D :=
  if t = 0 then phaseLight w.D (sc i) (some (lab i))
  else mkL hD (some (lab i)) t (sc i) (nbrCode (S w e lab sc hD i (t / 2))) (retF w e sc hD t i)

/-- The state read off the explicit light `LF` at round `t` is `(t, sc i, nbrCode` of the labels read before slot `t / 2`, the stored return port`)`. -/
theorem st_LF (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab sc : Fin k → ℕ)
    (hD : 0 < w.D) (t : ℕ) (i : Fin k) :
    st (LF w e lab sc hD t i) =
      (t, sc i, nbrCode (S w e lab sc hD i (t / 2)), retF w e sc hD t i) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [LF, st, phaseLight, S, retF]
  · simp [LF, st, mkL, enc, ht.ne']

/-- The explicit light `LF` always carries the label `some (lab i)` of agent `i`. -/
theorem label_LF (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab sc : Fin k → ℕ)
    (hD : 0 < w.D) (t : ℕ) (i : Fin k) : (LF w e lab sc hD t i).label = some (lab i) := by
  unfold LF; split_ifs <;> rfl

/-- The label read off the explicit light `LF` at round `t` is the label `lab i` of agent `i`. This uses that `LF` always carries the label `some (lab i)` (see `label_LF`), so the `getD 0` in `labOf` returns `lab i`. The hypothesis `hD : 0 < w.D` is the one needed by `LF` itself. -/
theorem labOf_LF (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab sc : Fin k → ℕ)
    (hD : 0 < w.D) (t : ℕ) (i : Fin k) : labOf (LF w e lab sc hD t i) = lab i := by
  simp [labOf, label_LF]

/-- Extending the horizon of the set of labels read by agent `i` from `s` slots to `s + 1` slots inserts `lab (e.symm (tgt w e hD s i))`, the label of the agent at the node visited in slot `s`, exactly when `got w e sc hD s i` holds (agent `i` went in slot `s` and the resident side differs from `pol s`); otherwise the set is unchanged. -/
theorem S_succ (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab sc : Fin k → ℕ)
    (hD : 0 < w.D) (i : Fin k) (s : ℕ) :
    S w e lab sc hD i (s + 1) =
      if got w e sc hD s i then insert (lab (e.symm (tgt w e hD s i))) (S w e lab sc hD i s)
      else S w e lab sc hD i s := by
  unfold S
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> simp [Finset.image_insert]

/-- Every label `x` in `S w e lab sc hD i n`, the labels read by agent `i` before slot `n`, is `lab j` for some agent `j`: it is the label of the agent occupying the node visited in the slot at which it was read. -/
theorem S_mem (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab sc : Fin k → ℕ)
    (hD : 0 < w.D) (i : Fin k) (n x : ℕ) (hx : x ∈ S w e lab sc hD i n) : ∃ j, x = lab j := by
  simp only [S, Finset.mem_image] at hx
  obtain ⟨s, -, rfl⟩ := hx
  exact ⟨_, rfl⟩

/-- The set `S w e lab sc hD i n` of labels read by agent `i` before slot `n` has at most `w.D` elements. Each read label comes through a port of `e i`, indexed by a `Fin w.D` via `portF`, so the set is contained in the image of the `w.D` ports. No bound on `n`, `lab` or `sc` is needed, only `hD : 0 < w.D`. -/
theorem S_card (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab sc : Fin k → ℕ)
    (hD : 0 < w.D) (i : Fin k) (n : ℕ) : (S w e lab sc hD i n).card ≤ w.D := by
  calc (S w e lab sc hD i n).card
      ≤ ((Finset.univ : Finset (Fin w.D)).image fun p => lab (e.symm (w.G.nbr (e i) p))).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [S, Finset.mem_image] at hx
        obtain ⟨s, -, rfl⟩ := hx
        exact Finset.mem_image.mpr ⟨portF w hD s, Finset.mem_univ _, rfl⟩
    _ ≤ (Finset.univ : Finset (Fin w.D)).card := Finset.card_image_le
    _ = w.D := by simp

/-- The slot `2 * p + c`, for a port `p < D` and a polarity `c < 2`, lies before slot `2 * D`, its port index `portIdx D (2 * p + c)` is `p`, and its parity `(2 * p + c) % 2` is `c`. -/
theorem sched {D p c : ℕ} (hp : p < D) (hc : c < 2) :
    2 * p + c < 2 * D ∧ portIdx D (2 * p + c) = p ∧ (2 * p + c) % 2 = c := by
  refine ⟨by omega, ?_, by omega⟩
  rw [portIdx, show (2 * p + c) / 2 = p by omega, Nat.mod_eq_of_lt hp]

/-- Under the hypothesis `hne` that adjacent agents have different side bits, i.e. `w.H.Adj (e i) (e j) → sideOf (sc i) ≠ sideOf (sc j)`, agent `i` reads every neighbour label by slot `2 * w.D`: `S w e lab sc hD i (2 * w.D)` equals `neighbourLabels w e lab i`. The proof visits each port `p` with the polarity matching `sideOf (sc i)`, using `sched` to find that slot. -/
theorem S_full (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab sc : Fin k → ℕ)
    (hD : 0 < w.D)
    (hne : ∀ i j, w.H.Adj (e i) (e j) → sideOf (sc i) ≠ sideOf (sc j)) (i : Fin k) :
    S w e lab sc hD i (2 * w.D) = neighbourLabels w e lab i := by
  ext x
  simp only [S, neighbourLabels, homeNeighbours, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, ⟨-, hg, -⟩, rfl⟩
    refine ⟨e.symm (tgt w e hD s i), ?_, rfl⟩
    rw [Equiv.apply_symm_apply]
    exact (w.compat _ _).mpr ⟨portF w hD s, hg.1, rfl⟩
  · rintro ⟨j, hadj, rfl⟩
    obtain ⟨p, hp, hpj⟩ := (w.compat _ _).mp hadj
    have hc2 : (if sideOf (sc i) then 1 else 0) < 2 := by split_ifs <;> norm_num
    obtain ⟨h1, h2, h4⟩ := sched p.isLt hc2
    have hpol : pol (2 * p.val + if sideOf (sc i) then 1 else 0) = sideOf (sc i) := by
      rw [pol, h4]; cases sideOf (sc i) <;> simp
    have hpF : portF w hD (2 * p.val + if sideOf (sc i) then 1 else 0) = p := Fin.ext h2
    have htgt : tgt w e hD (2 * p.val + if sideOf (sc i) then 1 else 0) i = e j := by
      rw [tgt, hpF, hpj]
    refine ⟨_, ⟨h1, ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [h2]; exact hp
    · rw [hpol]
    · rw [htgt, Equiv.symm_apply_apply, hpol]; exact fun h => hne i j hadj h.symm
    · rw [htgt, Equiv.symm_apply_apply]

/-- At an odd round `t` (hypothesis `ht : t % 2 = 1`) in which agent `i` went in slot `t / 2` (hypothesis `hg : go w e sc (t / 2) i`), the value read from the co-located lights is `lab (e.symm (tgt w e hD (t / 2) i)) + 1` when `got w e sc hD (t / 2) i` holds, i.e. the resident at the target has a side different from `pol (t / 2)`, and `0` otherwise. The `+ 1` distinguishes a read label `0` from no read. -/
theorem readVal_eq (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab sc : Fin k → ℕ)
    (hD : 0 < w.D) (t : ℕ) (ht : t % 2 = 1) (i : Fin k) (hg : go w e sc (t / 2) i) :
    readVal (t / 2) (tCoLights (posF w e sc hD t) (LF w e lab sc hD t) i) =
      if got w e sc hD (t / 2) i then lab (e.symm (tgt w e hD (t / 2) i)) + 1 else 0 := by
  have hpi : posF w e sc hD t i = tgt w e hD (t / 2) i := by simp [posF, ht, hg]
  -- an agent whose side differs from the polarity is at home
  have hhome : ∀ a, sideOf (sc a) ≠ pol (t / 2) → posF w e sc hD t a = e a := by
    intro a ha
    have hng : ¬ go w e sc (t / 2) a := fun h => ha h.2
    simp [posF, hng]
  have hsd : ∀ a, sideOf (st (LF w e lab sc hD t a)).2.1 = sideOf (sc a) := by
    intro a; rw [st_LF]
  unfold readVal tCoLights
  rw [Multiset.map_map, ← Finset.sup_def]
  apply le_antisymm
  · apply Finset.sup_le
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [Function.comp_apply, labOf_LF, hsd]
    split_ifs with hb hgot
    · have hpa := ha.2
      rw [hhome a hb, hpi] at hpa
      have : a = e.symm (tgt w e hD (t / 2) i) := by rw [← hpa]; simp
      subst this; exact le_rfl
    · exfalso
      have hpa := ha.2
      rw [hhome a hb, hpi] at hpa
      have : a = e.symm (tgt w e hD (t / 2) i) := by rw [← hpa]; simp
      subst this; exact hgot ⟨hg, hb⟩
    · exact Nat.zero_le _
    · exact Nat.zero_le _
  · split_ifs with hgot
    · have hmem : e.symm (tgt w e hD (t / 2) i) ∈ Finset.univ.filter fun a =>
          a ≠ i ∧ posF w e sc hD t a = posF w e sc hD t i := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · intro hai; apply hgot.2; rw [hai]; exact hg.2
        · rw [hhome _ hgot.2, hpi]; simp
      refine le_trans (le_of_eq ?_) (Finset.le_sup hmem)
      simp only [Function.comp_apply, labOf_LF, hsd]
      rw [ite_eq_left hgot.2]
    · exact Nat.zero_le _

/-- One step of `core` from the explicit state at round `t` — position `posF w e sc hD t i`, co-located lights `tCoLights (posF w e sc hD t) (LF w e lab sc hD t) i`, counter `t`, side code `sc i`, neighbour code `nbrCode (S w e lab sc hD i (t / 2))` and return port `retF w e sc hD t i` — matches the explicit run: its action moves the position to `posF w e sc hD (t + 1) i`, and its light, with the label field reset to `some (lab i)`, is `LF w e lab sc hD (t + 1) i`. -/
theorem core_ok (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab sc : Fin k → ℕ)
    (hD : 0 < w.D) (t : ℕ) (i : Fin k) :
    tStepTo w.G (posF w e sc hD t i)
        (core w.D hD (w.G.degree (posF w e sc hD t i)) (w.G.rev (posF w e sc hD t i))
          (some (lab i)) (tCoLights (posF w e sc hD t) (LF w e lab sc hD t) i)
          t (sc i) (nbrCode (S w e lab sc hD i (t / 2))) (retF w e sc hD t i)).2
      = posF w e sc hD (t + 1) i ∧
    { (core w.D hD (w.G.degree (posF w e sc hD t i)) (w.G.rev (posF w e sc hD t i))
          (some (lab i)) (tCoLights (posF w e sc hD t) (LF w e lab sc hD t) i)
          t (sc i) (nbrCode (S w e lab sc hD i (t / 2))) (retF w e sc hD t i)).1 with
        label := some (lab i) } = LF w e lab sc hD (t + 1) i := by
  rcases Nat.mod_two_eq_zero_or_one t with ht | ht
  · have hpos : posF w e sc hD t i = e i := by simp [posF, ht]
    have h1 : (t + 1) / 2 = t / 2 := by omega
    have h2 : (t + 1) % 2 = 1 := by omega
    rw [hpos, core, ite_eq_left ht]
    by_cases hg : go w e sc (t / 2) i
    · have hc : portIdx w.D (t / 2) < w.G.degree (e i) ∧ sideOf (sc i) = pol (t / 2) := hg
      rw [ite_eq_left hc]
      refine ⟨?_, ?_⟩
      · simp [tStepTo, posF, h1, h2, hg, tgt, portF]
      · simp [LF, mkL, retF, h1, h2, portF]
        rw [ite_eq_left hg]
    · have hc : ¬ (portIdx w.D (t / 2) < w.G.degree (e i) ∧ sideOf (sc i) = pol (t / 2)) := hg
      rw [ite_eq_right hc]
      refine ⟨?_, ?_⟩
      · simp [tStepTo, posF, h1, h2, hg]
      · simp [LF, mkL, retF, h1, h2, hg]
  · have h1 : (t + 1) / 2 = t / 2 + 1 := by omega
    have h2 : (t + 1) % 2 = 0 := by omega
    have hpos1 : posF w e sc hD (t + 1) i = e i := by simp [posF, h2]
    have hret1 : retF w e sc hD (t + 1) i = 0 := by simp [retF, h2]
    have hLF1 : LF w e lab sc hD (t + 1) i = mkL hD (some (lab i)) (t + 1) (sc i)
        (nbrCode (S w e lab sc hD i (t / 2 + 1))) 0 := by
      rw [LF, ite_eq_right (by omega), h1, hret1]
    rw [core, ite_eq_right (by omega), hpos1, hLF1]
    by_cases hg : go w e sc (t / 2) i
    · have hpos : posF w e sc hD t i = tgt w e hD (t / 2) i := by simp [posF, ht, hg]
      have hret : retF w e sc hD t i = (w.G.rev (e i) (portF w hD (t / 2))).val + 1 := by
        simp [retF, ht, hg]
      have hport : (⟨(retF w e sc hD t i - 1) % w.D, Nat.mod_lt _ hD⟩ : Fin w.D) =
          w.G.rev (e i) (portF w hD (t / 2)) := by
        ext; simp only [hret, Nat.add_sub_cancel]; exact Nat.mod_eq_of_lt (Fin.isLt _)
      rw [ite_eq_right (by rw [hret]; omega), hport, readVal_eq w e lab sc hD t ht i hg]
      refine ⟨?_, ?_⟩
      · simp only [tStepTo, hpos, tgt]; exact w.G.rev_spec _ _ hg.1
      · rw [S_succ]
        by_cases hgot : got w e sc hD (t / 2) i
        · rw [ite_eq_left hgot, ite_eq_left hgot, ite_eq_right (by omega), Nat.add_sub_cancel,
            decodeSet_nbrCode]
          rfl
        · rw [ite_eq_right hgot, ite_eq_right hgot, ite_eq_left rfl]
          rfl
    · have hpos : posF w e sc hD t i = e i := by simp [posF, hg]
      have hret : retF w e sc hD t i = 0 := by simp [retF, hg]
      have hng : ¬ got w e sc hD (t / 2) i := fun h => hg h.1
      rw [ite_eq_left hret, hpos, S_succ, ite_eq_right hng]
      exact ⟨rfl, rfl⟩

/-- The register of the explicit light `LF w e lab sc hD t i` at a round `t ≤ 4 * w.D` has binary size at most `128 * (w.D * Nat.log2 w.n) + 128`. The hypotheses bound the inputs: `hn : 2 ≤ w.n`, `hlabn : ∀ j, lab j < w.n + w.n ^ 2` and `hsc : ∀ j, sc j < 2 ^ (2 * (w.D + 1))`; the bound then follows from `S_mem`, `size_lab`, `S_card` and `retF ≤ w.D`. -/
theorem reg_bound (w : GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab sc : Fin k → ℕ)
    (hD : 0 < w.D) (hn : 2 ≤ w.n) (hlabn : ∀ j, lab j < w.n + w.n ^ 2)
    (hsc : ∀ j, sc j < 2 ^ (2 * (w.D + 1))) (t : ℕ) (ht : t ≤ 4 * w.D) (i : Fin k) :
    Nat.size (LF w e lab sc hD t i).reg ≤ 128 * (w.D * Nat.log2 w.n) + 128 := by
  have hlog : 1 ≤ Nat.log2 w.n := by
    have h := (Nat.lt_log2_self (n := w.n))
    rcases Nat.eq_zero_or_pos (Nat.log2 w.n) with h0 | h0
    · rw [h0] at h; omega
    · exact h0
  have hDL : w.D ≤ w.D * Nat.log2 w.n := Nat.le_mul_of_pos_right _ hlog
  have hLD : Nat.log2 w.n ≤ w.D * Nat.log2 w.n := Nat.le_mul_of_pos_left _ hD
  rcases Nat.eq_zero_or_pos t with rfl | htp
  · simp only [LF, ite_true, phaseLight]
    have := Nat.size_le.mpr (hsc i)
    omega
  · have hW : labWidth (S w e lab sc hD i (t / 2)) ≤ 2 * Nat.log2 w.n + 4 := by
      unfold labWidth
      apply Nat.succ_le_succ
      apply Finset.sup_le
      intro x hx
      obtain ⟨j, rfl⟩ := S_mem w e lab sc hD i _ x hx
      exact size_lab (hlabn j)
    have hcard := S_card w e lab sc hD i (t / 2)
    have hret : retF w e sc hD t i ≤ w.D := by
      unfold retF; split_ifs
      · have := (w.G.rev (e i) (portF w hD (t / 2))).isLt; omega
      · exact Nat.zero_le _
    simp only [LF, htp.ne', ite_false, mkL]
    unfold enc
    generalize S w e lab sc hD i (t / 2) = s at hW hcard
    generalize retF w e sc hD t i = ret at hret
    have hexp : (2 * Nat.log2 w.n + 4) * (w.D + 1) =
        2 * (w.D * Nat.log2 w.n) + 2 * Nat.log2 w.n + 4 * w.D + 4 := by ring
    generalize hWdef : 2 * Nat.log2 w.n + 4 = W at hW hexp
    have hW4 : 4 ≤ W := by omega
    have hup : ∀ {x m m' : ℕ}, x < 2 ^ m → m ≤ m' → x < 2 ^ m' :=
      fun hx hm => lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hm)
    have hWD : W ≤ W * (w.D + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have h4D : 4 * (w.D + 1) ≤ W * (w.D + 1) := Nat.mul_le_mul_right _ hW4
    have hpk : labWidth s * (s.card + 1) ≤ W * (w.D + 1) := Nat.mul_le_mul hW (by omega)
    have hpack : packLabels (labWidth s) s < 2 ^ (W * (w.D + 1)) :=
      hup (TriangleDiscovery.pack_lt (labWidth_pos s) s (fun x hx => lt_two_pow_labWidth hx))
        hpk
    have hwid : labWidth s < 2 ^ (W * (w.D + 1)) :=
      hup (lt_of_le_of_lt hW Nat.lt_two_pow_self) hWD
    have hcode : nbrCode s < 2 ^ (2 * (W * (w.D + 1))) := by
      unfold nbrCode; exact pair_lt_two_pow hwid hpack
    have hlt : ∀ x, x ≤ 2 * (W * (w.D + 1)) → x < 2 ^ (2 * (W * (w.D + 1))) :=
      fun x hx => lt_of_le_of_lt hx Nat.lt_two_pow_self
    have h1 := pair_lt_two_pow hcode (hlt ret (by omega))
    have h2 := pair_lt_two_pow
      (hup (hsc i) (by omega : 2 * (w.D + 1) ≤ 2 * (2 * (W * (w.D + 1))))) h1
    have h3 := pair_lt_two_pow
      (hup (hlt t (by omega)) (by omega : 2 * (W * (w.D + 1)) ≤ 2 * (2 * (2 * (W * (w.D + 1))))))
      h2
    have := Nat.size_le.mpr h3
    omega

/-- With sides known on a bipartite graph, every agent learns the labels at its neighbours in
`O(D)` (within `budget`) rounds, back home in one common ready round. -/
theorem exists_bdiscovery :
    ∃ (rule : TRule 1) (ready : ∀ D, TMem 1 D → Option ℕ) (C : ℕ),
      BDiscoveryCert rule ready C := by
  refine ⟨bdiscRule, bdiscReady, 128, ?_⟩
  intro w k R par side hn hbip hbij hst h0
  have hD : 0 < w.D := TriangleDiscovery.D_pos w R.hconn hn
  let e : Fin k ≃ Fin w.n := Equiv.ofBijective (R.pos 0) hbij
  let sc : Fin k → ℕ := fun i => sideCode (par i) (side i)
  have hne : ∀ i j, w.H.Adj (e i) (e j) → sideOf (sc i) ≠ sideOf (sc j) := by
    intro i j hadj
    simp only [sc, sideOf_sideCode]
    exact ButterflySides.sideTree_side_ne w (R.pos 0) par side hbip hbij hst i j hadj
  have hlabn : ∀ j, R.lab j < w.n + w.n ^ 2 := fun j =>
    calc R.lab j < k + k ^ 2 := R.hlabk j
      _ = w.n + w.n ^ 2 := by rw [R.hkn]
  have hsc : ∀ j, sc j < 2 ^ (2 * (w.D + 1)) := fun j => sideCode_lt _ _
  have inv : ∀ t ≤ 4 * w.D, (∀ i, R.pos t i = posF w e sc hD t i) ∧
      (∀ i, R.lt t i = LF w e R.lab sc hD t i) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun i => ?_, fun i => ?_⟩
      · simp [posF]; rfl
      · rw [h0 i]; simp [LF, sc]
    | succ t ih =>
      intro ht
      obtain ⟨hp, hl⟩ := ih (by omega)
      have hpf : R.pos t = posF w e sc hD t := funext hp
      have hlf : R.lt t = LF w e R.lab sc hD t := funext hl
      have key : ∀ i, bdiscRule w.D (w.G.degree (R.pos t i)) (w.G.rev (R.pos t i)) (R.lt t i)
          (tCoLights (R.pos t) (R.lt t) i) =
          core w.D hD (w.G.degree (posF w e sc hD t i)) (w.G.rev (posF w e sc hD t i))
            (some (R.lab i)) (tCoLights (posF w e sc hD t) (LF w e R.lab sc hD t) i)
            t (sc i) (nbrCode (S w e R.lab sc hD i (t / 2))) (retF w e sc hD t i) := by
        intro i
        rw [hpf, hlf]
        simp only [bdiscRule, hD, ↓reduceDIte, st_LF, label_LF]
        rw [ite_eq_right (by omega)]
      have hok := core_ok w e R.lab sc hD t
      refine ⟨fun i => ?_, fun i => ?_⟩
      · rw [(R.hstep t i).1, key, hp]; exact (hok i).1
      · rw [(R.hstep t i).2, key, hl, label_LF]; exact (hok i).2
  have hTi := inv _ le_rfl
  have fr : ∀ m, 4 * w.D ≤ m → (∀ i, R.pos m i = R.pos (4 * w.D) i) ∧
      ∀ i, R.lt m i = R.lt (4 * w.D) i := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ m hm ih =>
      have hfz : ∀ i, bdiscRule w.D (w.G.degree (R.pos m i)) (w.G.rev (R.pos m i)) (R.lt m i)
          (tCoLights (R.pos m) (R.lt m) i) = (R.lt m i, .stay) := by
        intro i
        have hst : st (R.lt m i) = st (LF w e R.lab sc hD (4 * w.D) i) := by
          rw [ih.2 i, hTi.2 i]
        rw [st_LF] at hst
        simp only [bdiscRule, hD, ↓reduceDIte, hst, le_refl, ite_true]
      refine ⟨fun i => ?_, fun i => ?_⟩
      · rw [(R.hstep m i).1, hfz]; exact ih.1 i
      · rw [(R.hstep m i).2, hfz]; exact ih.2 i
  refine ⟨?_, 4 * w.D, ?_, ?_, ?_, ?_⟩
  · unfold Bounded
    intro t i
    rcases le_total t (4 * w.D) with h | h
    · rw [(inv t h).2 i]; exact reg_bound w e R.lab sc hD hn hlabn hsc t h i
    · rw [(fr t h).2 i, hTi.2 i]; exact reg_bound w e R.lab sc hD hn hlabn hsc _ le_rfl i
  · unfold budget
    have h1 : w.D ≤ w.n * Nat.log2 w.n + w.D := Nat.le_add_left _ _
    have h2 := Nat.mul_le_mul_left 128 h1
    omega
  · intro i
    rw [hTi.1 i]
    have : 4 * w.D % 2 = 0 := by omega
    simp [posF, this]; rfl
  · intro t ht i
    rw [(inv t ht.le).2 i]
    simp only [bdiscReady, st_LF]
    rw [ite_eq_right (by omega)]
  · intro i
    rw [hTi.2 i]
    simp only [bdiscReady, st_LF, ite_true]
    rw [show 4 * w.D / 2 = 2 * w.D by omega, S_full w e R.lab sc hD hne i]
    rfl

end MobilityMatters.Survey.SubgraphCountingAgents.ButterflyDiscovery

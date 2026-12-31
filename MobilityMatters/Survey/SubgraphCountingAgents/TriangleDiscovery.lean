module

public import MobilityMatters.Survey.SubgraphCountingAgents.Shared.Helpers19
public import MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-!
# discover neighbour labels from dispersed homes

| source | Lean name | status |
|---|---|---|
| [Chand2026Triangle] §V-A, Protocol MYN and Lemmas 5–6 | `exists_discovery` | PROVED |

The protocol (`rule`). Slot `s` of rounds `2s, 2s+1` is indexed by a port `p`, a bit `b < B`
and a polarity: `s = p·2B + 2b + pol`. In round `2s` an agent whose label has bit `b` equal to
`pol` and whose home has a valid port `p` leaves through `p`; every other agent stays home. In
round `2s+1` the visitor reads the unique co-located agent whose bit `b` differs from `pol` (the
stationary home agent, if any) and returns through its arrival port. Distinct labels differ at
some bit below `B`, so every neighbour is read. After `4·D·B` rounds the registers freeze and
`ready` exposes `(B, packLabels B N)`.
-/

namespace MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery

open MobilityMatters.Survey.SubgraphCountingAgents.TriangleSpec
open MobilityMatters.Survey.SubgraphCountingAgents.TrianglePhases

/-! ## Packing -/

/-- Left fold `acc * b + x` over `L` from start value `a` equals `a * b ^ L.length` plus the base-`b` value of the digit list `L.reverse` (least significant digit first). -/
theorem foldl_digits (b : ℕ) (L : List ℕ) : ∀ a : ℕ,
    L.foldl (fun acc x => acc * b + x) a = a * b ^ L.length + Nat.ofDigits b L.reverse := by
  induction L with
  | nil => intro a; simp
  | cons x L ih =>
    intro a
    rw [List.foldl_cons, ih, List.reverse_cons, Nat.ofDigits_append, List.length_reverse,
      Nat.ofDigits_singleton, List.length_cons, pow_succ]
    ring

/-- `packLabels B s` is the base-`2 ^ B` number whose digits (least significant first) are the labels of `s` in decreasing order followed by a top sentinel digit `1`. -/
theorem pack_eq (B : ℕ) (s : Finset ℕ) :
    packLabels B s = Nat.ofDigits (2 ^ B) ((s.sort (· ≤ ·)).reverse ++ [1]) := by
  unfold packLabels
  rw [foldl_digits, Nat.ofDigits_append, List.length_reverse, Nat.ofDigits_singleton]
  ring

/-- Unpack a packed list. -/
def unpack (B code : ℕ) : Finset ℕ := ((Nat.digits (2 ^ B) code).dropLast).toFinset

/-- For `0 < B`, the base `2 ^ B` exceeds `1`. -/
theorem one_lt_two_pow_of_pos {B : ℕ} (hB : 0 < B) : 1 < 2 ^ B :=
  calc 1 < 2 ^ 1 := by norm_num
    _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) hB

/-- For `0 < B` and a set `s` of labels below `2 ^ B`, every digit of the packing list (the labels of `s` in decreasing order, then `1`) is below `2 ^ B`. -/
theorem pack_digits_lt {B : ℕ} (hB : 0 < B) (s : Finset ℕ) (hs : ∀ x ∈ s, x < 2 ^ B) :
    ∀ l ∈ (s.sort (· ≤ ·)).reverse ++ [1], l < 2 ^ B := by
  intro l hl
  simp only [List.mem_append, List.mem_reverse, Finset.mem_sort, List.mem_singleton] at hl
  rcases hl with hl | rfl
  · exact hs l hl
  · exact one_lt_two_pow_of_pos hB

/-- For `0 < B` and labels below `2 ^ B`, `unpack` inverts `packLabels`: `unpack B (packLabels B s) = s`. -/
theorem unpack_pack {B : ℕ} (hB : 0 < B) (s : Finset ℕ) (hs : ∀ x ∈ s, x < 2 ^ B) :
    unpack B (packLabels B s) = s := by
  rw [unpack, pack_eq, Nat.digits_ofDigits _ (one_lt_two_pow_of_pos hB) _
    (pack_digits_lt hB s hs) (by intro h; simp), List.dropLast_concat]
  ext x; simp

/-- For `0 < B` and labels below `2 ^ B`, the packed code of `s` is below `2 ^ (B * (s.card + 1))`. -/
theorem pack_lt {B : ℕ} (hB : 0 < B) (s : Finset ℕ) (hs : ∀ x ∈ s, x < 2 ^ B) :
    packLabels B s < 2 ^ (B * (s.card + 1)) := by
  rw [pack_eq, pow_mul]
  have := Nat.ofDigits_lt_base_pow_length (one_lt_two_pow_of_pos hB) (pack_digits_lt hB s hs)
  simpa [Finset.length_sort] using this

/-- Old name of the shared `pair_lt_two_pow`, kept only for `TriangleCounting` (task #4639). -/
alias pair_lt_pow := pair_lt_two_pow

theorem exists_bit_ne {x y B : ℕ} (hxy : x ≠ y) (hx : x < 2 ^ B) (hy : y < 2 ^ B) :
    ∃ b < B, x.testBit b ≠ y.testBit b := by
  by_contra h
  push Not at h
  apply hxy
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < B
  · exact h b hb
  · have h2 : 2 ^ B ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_eq_false_of_lt (by omega), Nat.testBit_eq_false_of_lt (by omega)]

/-! ## The protocol -/

/-- The register: counter, width, packed set and return port (`0` at home). -/
def enc (c B code ret : ℕ) : ℕ := Nat.pair c (Nat.pair B (Nat.pair code ret))

/-- The state read off a light; a fresh light (no entry port) holds the width in its register. -/
def st {D : ℕ} (l : TMem 1 D) : ℕ × ℕ × ℕ × ℕ :=
  match l.mem.entry with
  | none => (0, l.reg, 1, 0)
  | some _ => ((Nat.unpair l.reg).1, (Nat.unpair (Nat.unpair l.reg).2).1,
      (Nat.unpair (Nat.unpair (Nat.unpair l.reg).2).2).1,
      (Nat.unpair (Nat.unpair (Nat.unpair l.reg).2).2).2)

/-- The label value of a light. -/
def labOf {D : ℕ} (l : TMem 1 D) : ℕ := l.label.getD 0

/-- The bit examined in slot `s`. -/
def bitAt (B s : ℕ) : ℕ := s / 2 % B

/-- The polarity of slot `s`. -/
def pol (s : ℕ) : Bool := decide (s % 2 = 1)

/-- The port examined in slot `s`. -/
def portIdx (D B s : ℕ) : ℕ := s / (2 * B) % D

/-- One plus the label of a co-located agent whose bit differs from the polarity, or `0`. -/
def readVal {D : ℕ} (B s : ℕ) (m : Multiset (TMem 1 D)) : ℕ :=
  (m.map fun l => if (labOf l).testBit (bitAt B s) ≠ pol s then labOf l + 1 else 0).sup

/-- A started light. -/
def mkL {D : ℕ} (hD : 0 < D) (label : Option ℕ) (c B code ret : ℕ) : TMem 1 D :=
  ⟨⟨some ⟨0, hD⟩, 0⟩, label, enc c B code ret⟩

/-- One unfrozen step from the state `(c, B, code, ret)`. -/
def core (D : ℕ) (hD : 0 < D) (deg : ℕ) (rev : Fin D → Fin D) (label : Option ℕ)
    (others : Multiset (TMem 1 D)) (c B code ret : ℕ) : TMem 1 D × MobilityMatters.Graphs.AgentsRound.AgentAct (Fin D) :=
  if c % 2 = 0 then
    if portIdx D B (c / 2) < deg ∧ (label.getD 0).testBit (bitAt B (c / 2)) = pol (c / 2) then
      (mkL hD label (c + 1) B code ((rev ⟨portIdx D B (c / 2), Nat.mod_lt _ hD⟩).val + 1),
        .leave ⟨portIdx D B (c / 2), Nat.mod_lt _ hD⟩)
    else (mkL hD label (c + 1) B code 0, .stay)
  else if ret = 0 then (mkL hD label (c + 1) B code 0, .stay)
  else
    (mkL hD label (c + 1) B
      (if readVal B (c / 2) others = 0 then code
        else packLabels B (insert (readVal B (c / 2) others - 1) (unpack B code))) 0,
      .leave ⟨(ret - 1) % D, Nat.mod_lt _ hD⟩)

/-- The discovery rule; it freezes after `4·D·B` rounds. -/
def discRule : TRule 1 := fun D deg rev l others =>
  if hD : 0 < D then
    if 4 * (D * (st l).2.1) ≤ (st l).1 then (l, .stay)
    else core D hD deg rev l.label others (st l).1 (st l).2.1 (st l).2.2.1 (st l).2.2.2
  else (l, .stay)

/-- The handoff output. -/
def discReady (D : ℕ) (l : TMem 1 D) : Option (ℕ × ℕ) :=
  if (st l).1 = 4 * (D * (st l).2.1) then some ((st l).2.1, (st l).2.2.1) else none

/-! ## The run, explicitly -/

/-- The port of slot `s`. -/
def portF (w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance) (hD : 0 < w.D) (B : ℕ) (s : ℕ) : Fin w.D := ⟨portIdx w.D B s, Nat.mod_lt _ hD⟩

/-- Agent `i` leaves in slot `s`. -/
abbrev go (w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ) (B : ℕ) (s : ℕ) (i : Fin k) : Prop :=
  portIdx w.D B s < w.G.degree (e i) ∧ (lab i).testBit (bitAt B s) = pol s

/-- The node agent `i` visits in slot `s`. -/
def tgt (w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (hD : 0 < w.D) (B : ℕ) (s : ℕ) (i : Fin k) : Fin w.n := w.G.nbr (e i) (portF w hD B s)

/-- Agent `i` reads a label in slot `s`. -/
abbrev got (w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ) (hD : 0 < w.D) (B : ℕ) (s : ℕ) (i : Fin k) : Prop :=
  go w e lab B s i ∧ (lab (e.symm (tgt w e hD B s i))).testBit (bitAt B s) ≠ pol s

/-- The labels read before slot `n`. -/
def S (w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ) (hD : 0 < w.D) (B : ℕ) (i : Fin k) (n : ℕ) : Finset ℕ :=
  ((Finset.range n).filter fun s => got w e lab hD B s i).image
    fun s => lab (e.symm (tgt w e hD B s i))

/-- The stored return port. -/
def retF (w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ) (hD : 0 < w.D) (B : ℕ) (t : ℕ) (i : Fin k) : ℕ :=
  if t % 2 = 1 ∧ go w e lab B (t / 2) i then (w.G.rev (e i) (portF w hD B (t / 2))).val + 1
  else 0

/-- The position. -/
def posF (w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ) (hD : 0 < w.D) (B : ℕ) (t : ℕ) (i : Fin k) : Fin w.n :=
  if t % 2 = 1 ∧ go w e lab B (t / 2) i then tgt w e hD B (t / 2) i else e i

/-- The light. -/
def LF (w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ) (hD : 0 < w.D) (B : ℕ) (t : ℕ) (i : Fin k) : TMem 1 w.D :=
  if t = 0 then phaseLight w.D B (some (lab i))
  else mkL hD (some (lab i)) t B (packLabels B (S w e lab hD B i (t / 2))) (retF w e lab hD B t i)

theorem st_LF (w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ) (hD : 0 < w.D) (B : ℕ) (t : ℕ) (i : Fin k) :
    st (LF w e lab hD B t i) =
      (t, B, packLabels B (S w e lab hD B i (t / 2)), retF w e lab hD B t i) := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · simp [LF, st, phaseLight, S, retF, packLabels]
  · simp [LF, st, mkL, enc, ht.ne']

theorem label_LF (w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ) (hD : 0 < w.D) (B : ℕ) (t : ℕ) (i : Fin k) : (LF w e lab hD B t i).label = some (lab i) := by
  unfold LF; split_ifs <;> rfl

theorem labOf_LF (w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ) (hD : 0 < w.D) (B : ℕ) (t : ℕ) (i : Fin k) : labOf (LF w e lab hD B t i) = lab i := by
  simp [labOf, label_LF]

theorem S_succ (w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ) (hD : 0 < w.D) (B : ℕ) (i : Fin k) (s : ℕ) :
    S w e lab hD B i (s + 1) =
      if got w e lab hD B s i then insert (lab (e.symm (tgt w e hD B s i))) (S w e lab hD B i s)
      else S w e lab hD B i s := by
  unfold S
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> simp [Finset.image_insert]

theorem S_lt (w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ) (hD : 0 < w.D) (B : ℕ) (hlabB : ∀ j, lab j < 2 ^ B) (i : Fin k) (n : ℕ) :
    ∀ x ∈ S w e lab hD B i n, x < 2 ^ B := by
  intro x hx
  simp only [S, Finset.mem_image] at hx
  obtain ⟨s, -, rfl⟩ := hx
  exact hlabB _

theorem S_card (w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ) (hD : 0 < w.D) (B : ℕ) (i : Fin k) (n : ℕ) : (S w e lab hD B i n).card ≤ w.D := by
  calc (S w e lab hD B i n).card
      ≤ ((Finset.univ : Finset (Fin w.D)).image fun p => lab (e.symm (w.G.nbr (e i) p))).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [S, Finset.mem_image] at hx
        obtain ⟨s, -, rfl⟩ := hx
        exact Finset.mem_image.mpr ⟨portF w hD B s, Finset.mem_univ _, rfl⟩
    _ ≤ (Finset.univ : Finset (Fin w.D)).card := Finset.card_image_le
    _ = w.D := by simp

theorem sched {D B p b c : ℕ} (hp : p < D) (hb : b < B) (hc : c < 2) :
    p * (2 * B) + 2 * b + c < 2 * (D * B) ∧ portIdx D B (p * (2 * B) + 2 * b + c) = p ∧
      bitAt B (p * (2 * B) + 2 * b + c) = b ∧ (p * (2 * B) + 2 * b + c) % 2 = c := by
  have hs : p * (2 * B) + 2 * b + c = 2 * (p * B + b) + c := by ring
  have hdiv : (p * (2 * B) + 2 * b + c) / (2 * B) = p := by
    apply Nat.div_eq_of_lt_le
    · omega
    · have : (p + 1) * (2 * B) = p * (2 * B) + 2 * B := by ring
      omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : (p + 1) * (2 * B) ≤ D * (2 * B) := Nat.mul_le_mul_right _ hp
    have : (p + 1) * (2 * B) = p * (2 * B) + 2 * B := by ring
    have : D * (2 * B) = 2 * (D * B) := by ring
    omega
  · rw [portIdx, hdiv, Nat.mod_eq_of_lt hp]
  · rw [bitAt, hs, show (2 * (p * B + b) + c) / 2 = p * B + b by omega, Nat.add_comm,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]
  · rw [hs]; omega

theorem S_full (w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ) (hD : 0 < w.D) (B : ℕ) (hlabB : ∀ j, lab j < 2 ^ B) (hinj : Function.Injective lab)
    (i : Fin k) : S w e lab hD B i (2 * (w.D * B)) = neighbourLabels w e lab i := by
  ext x
  simp only [S, neighbourLabels, homeNeighbours, Finset.mem_image, Finset.mem_filter,
    Finset.mem_range, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, ⟨-, hg, -⟩, rfl⟩
    refine ⟨e.symm (tgt w e hD B s i), ?_, rfl⟩
    rw [Equiv.apply_symm_apply]
    exact (w.compat _ _).mpr ⟨portF w hD B s, hg.1, rfl⟩
  · rintro ⟨j, hadj, rfl⟩
    obtain ⟨p, hp, hpj⟩ := (w.compat _ _).mp hadj
    have hij : i ≠ j := by rintro rfl; exact w.H.irrefl hadj
    obtain ⟨b, hb, hbit⟩ := exists_bit_ne (hinj.ne hij) (hlabB i) (hlabB j)
    have hc2 : (if (lab i).testBit b then 1 else 0) < 2 := by split_ifs <;> norm_num
    obtain ⟨h1, h2, h3, h4⟩ := sched p.isLt hb hc2
    have hpol : pol (p.val * (2 * B) + 2 * b + if (lab i).testBit b then 1 else 0) =
        (lab i).testBit b := by
      rw [pol, h4]; cases (lab i).testBit b <;> simp
    have hpF : portF w hD B (p.val * (2 * B) + 2 * b + if (lab i).testBit b then 1 else 0) = p :=
      Fin.ext h2
    have htgt : tgt w e hD B (p.val * (2 * B) + 2 * b + if (lab i).testBit b then 1 else 0) i
        = e j := by rw [tgt, hpF, hpj]
    refine ⟨_, ⟨h1, ⟨?_, ?_⟩, ?_⟩, ?_⟩
    · rw [h2]; exact hp
    · rw [h3, hpol]
    · rw [htgt, Equiv.symm_apply_apply, h3, hpol]; exact fun h => hbit h.symm
    · rw [htgt, Equiv.symm_apply_apply]

theorem readVal_eq (w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ) (hD : 0 < w.D) (B : ℕ) (t : ℕ) (ht : t % 2 = 1) (i : Fin k) (hg : go w e lab B (t / 2) i) :
    readVal B (t / 2) (tCoLights (posF w e lab hD B t) (LF w e lab hD B t) i) =
      if got w e lab hD B (t / 2) i then lab (e.symm (tgt w e hD B (t / 2) i)) + 1 else 0 := by
  have hpi : posF w e lab hD B t i = tgt w e hD B (t / 2) i := by simp [posF, ht, hg]
  -- an agent whose bit differs from the polarity is at home
  have hhome : ∀ a, (lab a).testBit (bitAt B (t / 2)) ≠ pol (t / 2) →
      posF w e lab hD B t a = e a := by
    intro a ha
    have hng : ¬ go w e lab B (t / 2) a := fun h => ha h.2
    simp [posF, hng]
  unfold readVal tCoLights
  rw [Multiset.map_map, ← Finset.sup_def]
  apply le_antisymm
  · apply Finset.sup_le
    intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    simp only [Function.comp_apply, labOf_LF]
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
      simp only [Function.comp_apply, labOf_LF]
      rw [ite_eq_left hgot.2]
    · exact Nat.zero_le _

theorem core_ok (w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ) (hD : 0 < w.D) (B : ℕ) (hB : 0 < B) (hlabB : ∀ j, lab j < 2 ^ B) (t : ℕ) (i : Fin k) :
    tStepTo w.G (posF w e lab hD B t i)
        (core w.D hD (w.G.degree (posF w e lab hD B t i)) (w.G.rev (posF w e lab hD B t i))
          (some (lab i)) (tCoLights (posF w e lab hD B t) (LF w e lab hD B t) i)
          t B (packLabels B (S w e lab hD B i (t / 2))) (retF w e lab hD B t i)).2
      = posF w e lab hD B (t + 1) i ∧
    { (core w.D hD (w.G.degree (posF w e lab hD B t i)) (w.G.rev (posF w e lab hD B t i))
          (some (lab i)) (tCoLights (posF w e lab hD B t) (LF w e lab hD B t) i)
          t B (packLabels B (S w e lab hD B i (t / 2))) (retF w e lab hD B t i)).1 with
        label := some (lab i) } = LF w e lab hD B (t + 1) i := by
  rcases Nat.mod_two_eq_zero_or_one t with ht | ht
  · have hpos : posF w e lab hD B t i = e i := by simp [posF, ht]
    have h1 : (t + 1) / 2 = t / 2 := by omega
    have h2 : (t + 1) % 2 = 1 := by omega
    have hret0 : retF w e lab hD B t i = 0 := by simp [retF, ht]
    rw [hpos, core, ite_eq_left ht]
    by_cases hg : go w e lab B (t / 2) i
    · have hc : portIdx w.D B (t / 2) < w.G.degree (e i) ∧
          ((some (lab i)).getD 0).testBit (bitAt B (t / 2)) = pol (t / 2) := hg
      rw [ite_eq_left hc]
      refine ⟨?_, ?_⟩
      · simp [tStepTo, posF, h1, h2, hg, tgt, portF]
      · simp [LF, mkL, retF, h1, h2, portF]
        rw [ite_eq_left hg]
    · have hc : ¬ (portIdx w.D B (t / 2) < w.G.degree (e i) ∧
          ((some (lab i)).getD 0).testBit (bitAt B (t / 2)) = pol (t / 2)) := hg
      rw [ite_eq_right hc]
      refine ⟨?_, ?_⟩
      · simp [tStepTo, posF, h1, h2, hg]
      · simp [LF, mkL, retF, h1, h2, hg]
  · have h1 : (t + 1) / 2 = t / 2 + 1 := by omega
    have h2 : (t + 1) % 2 = 0 := by omega
    have hpos1 : posF w e lab hD B (t + 1) i = e i := by simp [posF, h2]
    have hret1 : retF w e lab hD B (t + 1) i = 0 := by simp [retF, h2]
    have hLF1 : LF w e lab hD B (t + 1) i = mkL hD (some (lab i)) (t + 1) B
        (packLabels B (S w e lab hD B i (t / 2 + 1))) 0 := by
      rw [LF, ite_eq_right (by omega), h1, hret1]
    rw [core, ite_eq_right (by omega), hpos1, hLF1]
    by_cases hg : go w e lab B (t / 2) i
    · have hpos : posF w e lab hD B t i = tgt w e hD B (t / 2) i := by simp [posF, ht, hg]
      have hret : retF w e lab hD B t i = (w.G.rev (e i) (portF w hD B (t / 2))).val + 1 := by
        simp [retF, ht, hg]
      have hport : (⟨(retF w e lab hD B t i - 1) % w.D, Nat.mod_lt _ hD⟩ : Fin w.D) =
          w.G.rev (e i) (portF w hD B (t / 2)) := by
        ext; simp only [hret, Nat.add_sub_cancel]; exact Nat.mod_eq_of_lt (Fin.isLt _)
      rw [ite_eq_right (by rw [hret]; omega), hport, readVal_eq w e lab hD B t ht i hg]
      refine ⟨?_, ?_⟩
      · simp only [tStepTo, hpos, tgt]; exact w.G.rev_spec _ _ hg.1
      · rw [S_succ]
        by_cases hgot : got w e lab hD B (t / 2) i
        · rw [ite_eq_left hgot, ite_eq_left hgot, ite_eq_right (by omega), Nat.add_sub_cancel,
            unpack_pack hB _ (S_lt w e lab hD B hlabB i _)]
          rfl
        · rw [ite_eq_right hgot, ite_eq_right hgot, ite_eq_left rfl]
          rfl
    · have hpos : posF w e lab hD B t i = e i := by simp [posF, hg]
      have hret : retF w e lab hD B t i = 0 := by simp [retF, hg]
      have hng : ¬ got w e lab hD B (t / 2) i := fun h => hg h.1
      rw [ite_eq_left hret, hpos, S_succ, ite_eq_right hng]
      exact ⟨rfl, rfl⟩

theorem reg_bound (w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance) {k : ℕ} (e : Fin k ≃ Fin w.n) (lab : Fin k → ℕ) (hD : 0 < w.D) (B : ℕ) (hB : 0 < B) (hlabB : ∀ j, lab j < 2 ^ B) (hB6 : B ≤ 6 * Nat.log2 w.n)
    (t : ℕ) (ht : t ≤ 4 * (w.D * B)) (i : Fin k) :
    Nat.size (LF w e lab hD B t i).reg ≤ 192 * (w.D * Nat.log2 w.n) + 192 := by
  have hDB : w.D * B ≤ w.D * (6 * Nat.log2 w.n) := Nat.mul_le_mul_left _ hB6
  have hDB' : w.D * (6 * Nat.log2 w.n) = 6 * (w.D * Nat.log2 w.n) := by ring
  have hB1 : B ≤ w.D * B := Nat.le_mul_of_pos_left B hD
  have hD1 : w.D ≤ w.D * B := Nat.le_mul_of_pos_right _ hB
  rcases Nat.eq_zero_or_pos t with rfl | htp
  · simp only [LF, ite_true, phaseLight]
    calc Nat.size B ≤ B := Nat.size_le.mpr Nat.lt_two_pow_self
      _ ≤ _ := by omega
  · have hlt : ∀ x, x ≤ 4 * (w.D * B) → x < 2 ^ (4 * (w.D * B)) :=
      fun x hx => lt_of_le_of_lt hx Nat.lt_two_pow_self
    have hcard := S_card w e lab hD B i (t / 2)
    have hpk : B * ((S w e lab hD B i (t / 2)).card + 1) ≤ 4 * (w.D * B) := by
      have : B * ((S w e lab hD B i (t / 2)).card + 1) ≤ B * (w.D + 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have : B * (w.D + 1) = w.D * B + B := by ring
      omega
    have hpack : packLabels B (S w e lab hD B i (t / 2)) < 2 ^ (4 * (w.D * B)) :=
      lt_of_lt_of_le (pack_lt hB _ (S_lt w e lab hD B hlabB i _))
        (Nat.pow_le_pow_right (by norm_num) hpk)
    have hret : retF w e lab hD B t i ≤ 4 * (w.D * B) := by
      unfold retF; split_ifs
      · have := (w.G.rev (e i) (portF w hD B (t / 2))).isLt; omega
      · exact Nat.zero_le _
    have hup : ∀ {x m m'}, x < 2 ^ m → m ≤ m' → x < 2 ^ m' :=
      fun hx hm => lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hm)
    have h1 := pair_lt_two_pow hpack (hlt _ hret)
    have h2 := pair_lt_two_pow (hup (hlt B (by omega)) (by omega : 4 * (w.D * B) ≤ 2 * (4 * (w.D * B))))
      h1
    have h3 := pair_lt_two_pow (hup (hlt t ht)
      (by omega : 4 * (w.D * B) ≤ 2 * (2 * (4 * (w.D * B))))) h2
    simp only [LF, htp.ne', ite_false, mkL]
    have := Nat.size_le.mpr h3
    unfold enc
    omega

theorem D_pos (w : MobilityMatters.Assemble.GraphAgents.GraphAgentInstance) (hc : w.H.Connected) (hn : 2 ≤ w.n) : 0 < w.D := by
  have hwalk : ∀ x y : Fin w.n, w.H.Walk x y → x ≠ y → ∃ z, w.H.Adj x z := by
    intro x y q hxy
    cases q with
    | nil => exact absurd rfl hxy
    | cons h _ => exact ⟨_, h⟩
  obtain ⟨q⟩ := hc.preconnected (⟨0, by omega⟩ : Fin w.n) ⟨1, by omega⟩
  obtain ⟨z, hz⟩ := hwalk _ _ q (by simp [Fin.ext_iff])
  obtain ⟨p, -, -⟩ := (w.compat _ _).mp hz
  exact Nat.lt_of_le_of_lt (Nat.zero_le _) p.isLt

theorem exists_discovery :
    ∃ (rule : TRule 1) (ready : ∀ D, TMem 1 D → Option (ℕ × ℕ)) (C : ℕ),
      DiscoveryCert rule ready C := by
  refine ⟨discRule, discReady, 192, ?_⟩
  intro w k R B hn hW hbij h0
  obtain ⟨hB, hB6, hsz⟩ := hW
  have hlabB : ∀ j, R.lab j < 2 ^ B := fun j => Nat.size_le.mp (hsz j)
  have hD : 0 < w.D := D_pos w R.hconn hn
  let e : Fin k ≃ Fin w.n := Equiv.ofBijective (R.pos 0) hbij
  have hDB : 0 < w.D * B := Nat.mul_pos hD hB
  have inv : ∀ t ≤ 4 * (w.D * B), (∀ i, R.pos t i = posF w e R.lab hD B t i) ∧
      (∀ i, R.lt t i = LF w e R.lab hD B t i) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨fun i => ?_, fun i => ?_⟩
      · simp [posF]; rfl
      · rw [h0 i]; simp [LF]
    | succ t ih =>
      intro ht
      obtain ⟨hp, hl⟩ := ih (by omega)
      have hpf : R.pos t = posF w e R.lab hD B t := funext hp
      have hlf : R.lt t = LF w e R.lab hD B t := funext hl
      have key : ∀ i, discRule w.D (w.G.degree (R.pos t i)) (w.G.rev (R.pos t i)) (R.lt t i)
          (tCoLights (R.pos t) (R.lt t) i) =
          core w.D hD (w.G.degree (posF w e R.lab hD B t i)) (w.G.rev (posF w e R.lab hD B t i))
            (some (R.lab i)) (tCoLights (posF w e R.lab hD B t) (LF w e R.lab hD B t) i)
            t B (packLabels B (S w e R.lab hD B i (t / 2))) (retF w e R.lab hD B t i) := by
        intro i
        rw [hpf, hlf]
        simp only [discRule, hD, ↓reduceDIte, st_LF, label_LF]
        rw [ite_eq_right (by omega)]
      have hok := core_ok w e R.lab hD B hB hlabB t
      refine ⟨fun i => ?_, fun i => ?_⟩
      · rw [(R.hstep t i).1, key, hp]; exact (hok i).1
      · rw [(R.hstep t i).2, key, hl, label_LF]; exact (hok i).2
  have hTi := inv _ le_rfl
  have fr : ∀ m, 4 * (w.D * B) ≤ m → (∀ i, R.pos m i = R.pos (4 * (w.D * B)) i) ∧
      ∀ i, R.lt m i = R.lt (4 * (w.D * B)) i := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | succ m hm ih =>
      have hfz : ∀ i, discRule w.D (w.G.degree (R.pos m i)) (w.G.rev (R.pos m i)) (R.lt m i)
          (tCoLights (R.pos m) (R.lt m) i) = (R.lt m i, .stay) := by
        intro i
        have hst : st (R.lt m i) = st (LF w e R.lab hD B (4 * (w.D * B)) i) := by
          rw [ih.2 i, hTi.2 i]
        rw [st_LF] at hst
        simp only [discRule, hD, ↓reduceDIte, hst, le_refl, ite_true]
      refine ⟨fun i => ?_, fun i => ?_⟩
      · rw [(R.hstep m i).1, hfz]; exact ih.1 i
      · rw [(R.hstep m i).2, hfz]; exact ih.2 i
  refine ⟨?_, 4 * (w.D * B), ?_, ?_, ?_⟩
  · intro t i
    rcases le_total t (4 * (w.D * B)) with h | h
    · rw [(inv t h).2 i]; exact reg_bound w e R.lab hD B hB hlabB hB6 t h i
    · rw [(fr t h).2 i, hTi.2 i]; exact reg_bound w e R.lab hD B hB hlabB hB6 _ le_rfl i
  · have : w.D * B ≤ w.D * (6 * Nat.log2 w.n) := Nat.mul_le_mul_left _ hB6
    have : w.D * (6 * Nat.log2 w.n) = 6 * (w.D * Nat.log2 w.n) := by ring
    omega
  · intro t ht i
    rw [(inv t ht.le).2 i]
    simp only [discReady, st_LF]
    rw [ite_eq_right (by omega)]
  · intro i
    refine ⟨?_, ?_⟩
    · rw [hTi.1 i]
      have : 4 * (w.D * B) % 2 = 0 := by omega
      simp [posF, this]; rfl
    · rw [hTi.2 i]
      simp only [discReady, st_LF, ite_true]
      rw [show 4 * (w.D * B) / 2 = 2 * (w.D * B) by omega,
        S_full w e R.lab hD B hlabB R.hlab i]
      rfl

end MobilityMatters.Survey.SubgraphCountingAgents.TriangleDiscovery
